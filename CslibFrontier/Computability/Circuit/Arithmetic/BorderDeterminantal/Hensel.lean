/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.DualNumber
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring

/-!
# Dual-Number Calculus, Jacobi's Formula, Hensel Lifting, and Zariski Specialization

Algebraic perturbation machinery for determinantal varieties: first-order dual-number Taylor
expansion of multivariate polynomials, Jacobi's trace-adjugate derivative formula for affine
matrix pencils, multivariate formal power series and `AdicCompletion` Hensel lifting, and an
algebraic Zariski-closure specialization theorem lifting isolated nondegenerate critical-flag
zeros to an exact determinantal representation over a characteristic-zero extension field.

## Main results

* `mvPoly_aeval_dualNumber`: first-order Taylor expansion in `DualNumber R`.
* `pderiv_evalPoly_eq_trace_adjugate`: Jacobi's formula `∂_k det(B(x)) = tr(adj(B(x)) B_k)`.
* `hensel_lift_mvPoly`, `adicCompletion_hensel_lift_mvPoly`: multivariate Hensel lifting over
  formal power series and `I`-adic completions.
* `exists_field_exactRep_and_lifts_of_zariskiClosure`: algebraic specialization from a Zariski
  limit to an exact size-`r` (or symmetric size-`r`) pencil over a characteristic-zero field.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix TensorProduct

/-! ## 1. DualNumber Polynomial Calculus and Jacobi's Formula -/

/-- Evaluation of `MvPolynomial` commutes with ring homomorphisms. -/
theorem ringHom_eval_mvPoly {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}
    (φ : R →+* S) (u : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval u P) = MvPolynomial.eval (φ ∘ u) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg => simp [ihf, ihg]
  | mul_X f i ihf => simp [ihf]

/-- Exact first-order Taylor expansion of any `f: MvPolynomial σ R` in `DualNumber R`:
`f(x + ε • dx) = f(x) + ε • ∑_i (∂_i f)(x) * dx_i`. -/
theorem mvPoly_aeval_dualNumber {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) (x dx : σ → R) :
    MvPolynomial.aeval (fun i ↦ algebraMap R (DualNumber R) (x i) +
        DualNumber.eps * algebraMap R (DualNumber R) (dx i)) f =
      algebraMap R (DualNumber R) (MvPolynomial.eval x f) +
        DualNumber.eps * algebraMap R (DualNumber R)
          (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dx i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp
  | add f g ihf ihg =>
    simp only [map_add, ihf, ihg, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i ihp =>
    rw [map_mul, ihp, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_mul]
    have heps_sq : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    have hpderiv :
        ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dx j =
        (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j) * x i +
          MvPolynomial.eval x p * dx i := by
      simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.eval_add,
        MvPolynomial.eval_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ j : σ, MvPolynomial.eval x p *
          MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dx j) =
          MvPolynomial.eval x p * dx i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      have h2 : (∑ j : σ, x i * MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j) =
          (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j) * x i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      ring
    rw [hpderiv, map_add, map_mul, map_mul]
    calc
      (algebraMap R (DualNumber R) (MvPolynomial.eval x p) +
          DualNumber.eps * algebraMap R (DualNumber R)
            (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j)) *
        (algebraMap R (DualNumber R) (x i) + DualNumber.eps * algebraMap R (DualNumber R) (dx i))
        = algebraMap R (DualNumber R) (MvPolynomial.eval x p) * algebraMap R (DualNumber R) (x i) +
            DualNumber.eps *
              (algebraMap R (DualNumber R)
                (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j) *
                algebraMap R (DualNumber R) (x i) +
                algebraMap R (DualNumber R) (MvPolynomial.eval x p) *
                  algebraMap R (DualNumber R) (dx i)) +
            (DualNumber.eps * DualNumber.eps) *
              (algebraMap R (DualNumber R)
                (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dx j) *
                algebraMap R (DualNumber R) (dx i)) := by ring
      _ = _ := by rw [heps_sq, zero_mul, add_zero]

/-- Product of `a i + ε b i` in `DualNumber R` has `snd` equal to
`∑ j, b j * ∏ k ≠ j, a k`. -/
private theorem snd_prod_dualNumber {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (a b : α → R) :
    (∏ i ∈ s, (algebraMap R (DualNumber R) (a i) +
        DualNumber.eps * algebraMap R (DualNumber R) (b i))) =
      algebraMap R (DualNumber R) (∏ i ∈ s, a i) +
        DualNumber.eps * algebraMap R (DualNumber R)
          (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.prod_insert hx, Finset.sum_insert hx]
    have hrest : (∑ j ∈ s, b j * ∏ k ∈ (insert x s).erase j, a k) =
        a x * ∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hxj : x ≠ j := fun h ↦ hx (h ▸ hj)
      rw [Finset.erase_insert_of_ne hxj, Finset.prod_insert (Finset.notMem_erase j s |>
        fun _ h ↦ hx (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.erase_insert hx, hrest, map_mul, map_add, map_mul, map_mul]
    have heps : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    calc
      (algebraMap R (DualNumber R) (a x) + DualNumber.eps * algebraMap R (DualNumber R) (b x)) *
          (algebraMap R (DualNumber R) (∏ i ∈ s, a i) +
            DualNumber.eps * algebraMap R (DualNumber R)
              (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k))
        = algebraMap R (DualNumber R) (a x) * algebraMap R (DualNumber R) (∏ i ∈ s, a i) +
            DualNumber.eps *
              (algebraMap R (DualNumber R) (b x) * algebraMap R (DualNumber R) (∏ i ∈ s, a i) +
                algebraMap R (DualNumber R) (a x) *
                  algebraMap R (DualNumber R) (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k)) +
            (DualNumber.eps * DualNumber.eps) *
              (algebraMap R (DualNumber R) (b x) *
                algebraMap R (DualNumber R) (∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k)) := by ring
      _ = _ := by rw [heps, zero_mul, add_zero]

/-- **Jacobi's Formula**:
For any affine matrix pencil `B: AffineMatrixPencil R n r`, the partial derivative of `B.evalPoly`
in coordinate `k` at `x` equals `tr(adj(B(x)) * B.varMat k)`. -/
theorem pderiv_evalPoly_eq_trace_adjugate {R : Type*} [CommRing R] {n r : ℕ}
    (B : AffineMatrixPencil R n r) (x : Fin n → R) (k : Fin n) :
    MvPolynomial.eval x (MvPolynomial.pderiv k B.evalPoly) =
      Matrix.trace ((B.evalAt x).adjugate * B.varMat k) := by
  classical
  let dx : Fin n → R := Pi.single k 1
  have h1 := mvPoly_aeval_dualNumber B.evalPoly x dx
  have hsum_dx : (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i B.evalPoly) * dx i) =
      MvPolynomial.eval x (MvPolynomial.pderiv k B.evalPoly) := by
    rw [Finset.sum_eq_single k]
    · simp [dx]
    · intro i _ hik; simp [dx, Pi.single_eq_of_ne hik]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  rw [hsum_dx] at h1
  let ι := algebraMap R (DualNumber R)
  have hmat :
      (B.toPolyMatrix.map (MvPolynomial.aeval (fun i ↦ ι (x i) + DualNumber.eps * ι (dx i)))) =
      (B.evalAt x).map ι + (DualNumber.eps : DualNumber R) • (B.varMat k).map ι := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [AffineMatrixPencil.toPolyMatrix, AffineMatrixPencil.evalAt, Matrix.map_apply,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ι]
    have hsum : (∑ i : Fin n, (algebraMap R (DualNumber R) (x i) +
        DualNumber.eps * algebraMap R (DualNumber R) (dx i)) *
        algebraMap R (DualNumber R) (B.varMat i a b)) =
        (∑ i : Fin n, algebraMap R (DualNumber R) (x i) *
          algebraMap R (DualNumber R) (B.varMat i a b)) +
        DualNumber.eps * algebraMap R (DualNumber R) (B.varMat k a b) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [dx]
      · intro i _ hik; simp [dx, Pi.single_eq_of_ne hik]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
    rw [hsum]
    ring
  have hdet_eq : MvPolynomial.aeval (fun i ↦ ι (x i) + DualNumber.eps * ι (dx i)) B.evalPoly =
      ((B.evalAt x).map ι + (DualNumber.eps : DualNumber R) • (B.varMat k).map ι).det := by
    unfold AffineMatrixPencil.evalPoly
    rw [← hmat]
    exact RingHom.map_det
      (MvPolynomial.aeval (fun i ↦ ι (x i) + DualNumber.eps * ι (dx i))).toRingHom B.toPolyMatrix
  rw [hdet_eq, Matrix.det_apply'] at h1
  have hdet_exp : (∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) : DualNumber R) *
        ∏ i : Fin r,
          ((B.evalAt x).map ι + (DualNumber.eps : DualNumber R) • (B.varMat k).map ι) (σ i) i) =
      ι (B.evalAt x).det +
        DualNumber.eps * ι (Matrix.trace ((B.evalAt x).adjugate * B.varMat k)) := by
    have hterm : ∀ σ : Equiv.Perm (Fin r),
        ∏ i : Fin r,
          ((B.evalAt x).map ι + (DualNumber.eps : DualNumber R) • (B.varMat k).map ι) (σ i) i =
          ι (∏ i : Fin r, B.evalAt x (σ i) i) +
            DualNumber.eps * ι (∑ j : Fin r,
              B.varMat k (σ j) j * ∏ t ∈ Finset.univ.erase j, B.evalAt x (σ t) t) := by
      intro σ
      simpa only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ι] using
        snd_prod_dualNumber Finset.univ (fun i ↦ B.evalAt x (σ i) i) (fun i ↦ B.varMat k (σ i) i)
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : DualNumber R) * ι (∏ i : Fin r, B.evalAt x (σ i) i)) =
        ι (B.evalAt x).det := by
      rw [Matrix.det_apply', map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_mul, map_intCast]
    have hsecond : (∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : DualNumber R) *
          (DualNumber.eps * ι (∑ j : Fin r,
            B.varMat k (σ j) j * ∏ t ∈ Finset.univ.erase j, B.evalAt x (σ t) t))) =
        DualNumber.eps * ι (Matrix.trace ((B.evalAt x).adjugate * B.varMat k)) := by
      have hpull : (∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : DualNumber R) *
            (DualNumber.eps * ι (∑ j : Fin r,
              B.varMat k (σ j) j * ∏ t ∈ Finset.univ.erase j, B.evalAt x (σ t) t))) =
          DualNumber.eps * ι (∑ σ : Equiv.Perm (Fin r),
            ((Equiv.Perm.sign σ : ℤ) : R) *
              ∑ j : Fin r, B.varMat k (σ j) j * ∏ t ∈ Finset.univ.erase j, B.evalAt x (σ t) t) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_mul, map_intCast]; ring
      rw [hpull]
      congr 2
      have htr : Matrix.trace ((B.evalAt x).adjugate * B.varMat k) =
          ∑ j : Fin r, ((B.evalAt x).updateCol j (fun a ↦ B.varMat k a j)).det := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
      rw [htr]
      simp_rw [Matrix.det_apply', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hupd_j : (B.evalAt x).updateCol j (fun a ↦ B.varMat k a j) (σ j) j =
          B.varMat k (σ j) j := Matrix.updateCol_self ..
      have hupd_rest : ∏ t ∈ Finset.univ.erase j,
          (B.evalAt x).updateCol j (fun a ↦ B.varMat k a j) (σ t) t =
          ∏ t ∈ Finset.univ.erase j, B.evalAt x (σ t) t := by
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        exact Matrix.updateCol_ne (Finset.mem_erase.mp ht).1 ..
      rw [hupd_j, hupd_rest]
    rw [hfirst, hsecond]
  rw [hdet_exp] at h1
  have hsnd_form : ∀ a b : R,
      TrivSqZeroExt.snd (ι a + (DualNumber.eps : DualNumber R) * ι b) = b := by
    intro a b
    dsimp only [ι]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps,
      smul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, zero_add]
  have hsnd := congrArg TrivSqZeroExt.snd h1
  rw [hsnd_form, hsnd_form] at hsnd
  exact hsnd.symm

/-! ## 2. Multivariate Formal Power Series Hensel Lifting -/

/-- Two power series agree on coefficients `< M` iff their difference is divisible by `X^M`. -/
theorem coeff_lt_eq_of_sub_eq_X_pow_mul {R : Type*} [CommRing R] {M : ℕ}
    {a b q : PowerSeries R} (h : a - b = PowerSeries.X ^ M * q) {k : ℕ} (hk : k < M) :
    PowerSeries.coeff k a = PowerSeries.coeff k b := by
  have hsub : PowerSeries.coeff k (a - b) = 0 := by
    rw [h, PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right (by omega)
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub

/-- Linearized perturbation of a multivariate polynomial over `PowerSeries R` by `X^(m+1) • c`:
coefficients `≤ m` are unchanged, and coefficient `m + 1` shifts by `∑_i ∂_i H_0(p_0) * c_i`. -/
theorem mvPoly_powerSeries_step {R : Type*} [CommRing R] {D : ℕ}
    (H : MvPolynomial (Fin D) (PowerSeries R))
    (u : Fin D → PowerSeries R) (c : Fin D → R) (m : ℕ) :
    let u' : Fin D → PowerSeries R :=
      fun i ↦ u i + PowerSeries.X ^ (m + 1) * PowerSeries.C (c i)
    (∀ k ≤ m, PowerSeries.coeff k (MvPolynomial.eval u' H) =
        PowerSeries.coeff k (MvPolynomial.eval u H)) ∧
      PowerSeries.coeff (m + 1) (MvPolynomial.eval u' H) =
        PowerSeries.coeff (m + 1) (MvPolynomial.eval u H) +
          ∑ i : Fin D,
            PowerSeries.constantCoeff (MvPolynomial.eval u (MvPolynomial.pderiv i H)) * c i := by
  intro u'
  suffices hdiff : ∃ rem : PowerSeries R,
      MvPolynomial.eval u' H - MvPolynomial.eval u H =
        PowerSeries.X ^ (m + 1) *
          (PowerSeries.C
            (∑ i : Fin D,
              PowerSeries.constantCoeff (MvPolynomial.eval u (MvPolynomial.pderiv i H)) * c i) +
            PowerSeries.X * rem) by
    rcases hdiff with ⟨rem, hrem⟩
    refine ⟨fun k hk ↦ coeff_lt_eq_of_sub_eq_X_pow_mul hrem (by omega), ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff (m + 1) : PowerSeries R →ₗ[R] R) hrem
    rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self, map_add,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        map_mul, PowerSeries.constantCoeff_X,
        zero_mul, add_zero, sub_eq_iff_eq_add'] at hcoeff
    exact hcoeff
  induction H using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, by simp⟩
  | add f g ihf ihg =>
    rcases ihf with ⟨rf, hrf⟩
    rcases ihg with ⟨rg, hrg⟩
    refine ⟨rf + rg, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    calc
      (MvPolynomial.eval u' f + MvPolynomial.eval u' g) -
          (MvPolynomial.eval u f + MvPolynomial.eval u g)
        = (MvPolynomial.eval u' f - MvPolynomial.eval u f) +
            (MvPolynomial.eval u' g - MvPolynomial.eval u g) := by ring
      _ = _ := by rw [hrf, hrg]; ring
  | mul_X p i ihp =>
    rcases ihp with ⟨rp, hrp⟩
    let Lp : R := ∑ j : Fin D,
      PowerSeries.constantCoeff (MvPolynomial.eval u (MvPolynomial.pderiv j p)) * c j
    let δp : PowerSeries R := PowerSeries.C Lp + PowerSeries.X * rp
    have hp_eq : MvPolynomial.eval u' p = MvPolynomial.eval u p + PowerSeries.X ^ (m + 1) * δp := by
      rw [← hrp]; ring
    have hu_decomp : ∀ s : PowerSeries R,
        s = PowerSeries.C (PowerSeries.constantCoeff s) +
          PowerSeries.X * PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) s) := by
      intro s
      ext k
      cases k with
      | zero => simp
      | succ k =>
        rw [map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), zero_add,
            show PowerSeries.X * PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) s) =
              PowerSeries.X ^ 1 * PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) s) by
              rw [pow_one],
            PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), PowerSeries.coeff_mk]
        congr 2
    let tail_ui := PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) (u i))
    let tail_ep := PowerSeries.mk (fun k ↦ PowerSeries.coeff (k + 1) (MvPolynomial.eval u p))
    have hui_eq := hu_decomp (u i)
    have hep_eq := hu_decomp (MvPolynomial.eval u p)
    have hpderiv_sum : (∑ j : Fin D,
        PowerSeries.constantCoeff
          (MvPolynomial.eval u (MvPolynomial.pderiv j (p * MvPolynomial.X i))) * c j) =
        Lp * PowerSeries.constantCoeff (u i) +
          PowerSeries.constantCoeff (MvPolynomial.eval u p) * c i := by
      simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.eval_X, map_add, map_mul, add_mul,
        Finset.sum_add_distrib]
      have h1 : (∑ j : Fin D,
          PowerSeries.constantCoeff (MvPolynomial.eval u p) *
            PowerSeries.constantCoeff
              (MvPolynomial.eval u (MvPolynomial.pderiv j (MvPolynomial.X i))) *
              c j) =
          PowerSeries.constantCoeff (MvPolynomial.eval u p) * c i := by
        rw [Finset.sum_eq_single i]
        · simp [MvPolynomial.pderiv_X]
        · intro j _ hji; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      have h2 : (∑ j : Fin D,
          PowerSeries.constantCoeff (u i) *
            PowerSeries.constantCoeff (MvPolynomial.eval u (MvPolynomial.pderiv j p)) * c j) =
          Lp * PowerSeries.constantCoeff (u i) := by
        dsimp only [Lp]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]
      ring
    rw [hpderiv_sum]
    refine ⟨rp * PowerSeries.C (PowerSeries.constantCoeff (u i)) +
        δp * tail_ui + tail_ep * PowerSeries.C (c i) +
        PowerSeries.X ^ m * (δp * PowerSeries.C (c i)), ?_⟩
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    have hu'_i : u' i = u i + PowerSeries.X ^ (m + 1) * PowerSeries.C (c i) := rfl
    rw [hp_eq, hu'_i, map_add, map_mul, map_mul]
    calc
      (MvPolynomial.eval u p + PowerSeries.X ^ (m + 1) * δp) *
          (u i + PowerSeries.X ^ (m + 1) * PowerSeries.C (c i)) -
        MvPolynomial.eval u p * u i
        = PowerSeries.X ^ (m + 1) *
            (δp * u i + MvPolynomial.eval u p * PowerSeries.C (c i) +
              PowerSeries.X ^ (m + 1) * (δp * PowerSeries.C (c i))) := by ring
      _ = _ := by
        conv_lhs => rw [hui_eq, hep_eq]
        dsimp only [δp, tail_ui, tail_ep]
        rw [pow_succ' PowerSeries.X m]
        ring

/-- **Multivariate Formal Power Series Hensel Lemma (`hensel_lift_mvPoly`)**:
Given `D` polynomials `H_0,..., H_{D-1} ∈ F[[X]][z_0,..., z_{D-1}]` over a field `F`, and a
point `p₀ ∈ F^D` at which the reduced system `H_j mod X` vanishes with invertible Jacobian
`J₀ = polyJacobian (H mod X) p₀`, there exists `pHat: Fin D → PowerSeries F` with constant
term `p₀` satisfying `H_j(pHat) = 0` in `PowerSeries F` for all `j: Fin D`. -/
theorem hensel_lift_mvPoly {F : Type*} [Field F] {D : ℕ}
    (H : Fin D → MvPolynomial (Fin D) (PowerSeries F))
    (p₀ : Fin D → F)
    (hroot : ∀ j : Fin D,
      MvPolynomial.eval p₀
        (MvPolynomial.map (PowerSeries.constantCoeff : PowerSeries F →+* F) (H j)) = 0)
    (hjac : (polyJacobian
      (fun j ↦ MvPolynomial.map (PowerSeries.constantCoeff : PowerSeries F →+* F) (H j)) p₀).det
        ≠ 0) :
    ∃ pHat : Fin D → PowerSeries F,
      (∀ i : Fin D, PowerSeries.constantCoeff (pHat i) = p₀ i) ∧
      (∀ j : Fin D, MvPolynomial.eval pHat (H j) = 0) := by
  let cc : PowerSeries F →+* F := PowerSeries.constantCoeff
  let H₀ : Fin D → MvPolynomial (Fin D) F :=
    fun j ↦ MvPolynomial.map cc (H j)
  let J₀ : Matrix (Fin D) (Fin D) F := polyJacobian H₀ p₀
  have hJ_unit : IsUnit J₀.det := Ne.isUnit hjac
  let nextApprox : ℕ → (Fin D → PowerSeries F) → (Fin D → PowerSeries F) :=
    fun m u ↦
      let err : Fin D → F := fun j ↦ PowerSeries.coeff (m + 1) (MvPolynomial.eval u (H j))
      let corr : Fin D → F := -(J₀⁻¹ *ᵥ err)
      fun i ↦ u i + PowerSeries.X ^ (m + 1) * PowerSeries.C (corr i)
  let uSeq : ℕ → (Fin D → PowerSeries F) :=
    Nat.rec (fun i ↦ PowerSeries.C (p₀ i)) nextApprox
  have hu_const : ∀ (m : ℕ) (i : Fin D), PowerSeries.constantCoeff (uSeq m i) = p₀ i := by
    intro m
    induction m with
    | zero => intro i; simp [uSeq]
    | succ m ih =>
      intro i
      change PowerSeries.constantCoeff (nextApprox m (uSeq m) i) = p₀ i
      dsimp only [nextApprox]
      rw [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
          zero_mul, add_zero, ih i]
  have hpderiv_const : ∀ (m : ℕ) (j i : Fin D),
      PowerSeries.constantCoeff (MvPolynomial.eval (uSeq m) (MvPolynomial.pderiv i (H j))) =
        J₀ j i := by
    intro m j i
    have heval := ringHom_eval_mvPoly cc (uSeq m) (MvPolynomial.pderiv i (H j))
    have hu0 : (cc ∘ uSeq m) = p₀ := funext (hu_const m)
    have hmap_pderiv : MvPolynomial.map cc (MvPolynomial.pderiv i (H j)) =
        MvPolynomial.pderiv i (H₀ j) :=
      MvPolynomial.pderiv_map.symm
    change cc (MvPolynomial.eval (uSeq m) (MvPolynomial.pderiv i (H j))) =
      MvPolynomial.eval p₀ (MvPolynomial.pderiv i (H₀ j))
    rw [heval, hu0, hmap_pderiv]
  have hu_zero : ∀ (m : ℕ) (j : Fin D) (k : ℕ), k ≤ m →
      PowerSeries.coeff k (MvPolynomial.eval (uSeq m) (H j)) = 0 := by
    intro m
    induction m with
    | zero =>
      intro j k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      have heval := ringHom_eval_mvPoly cc (uSeq 0) (H j)
      have hu0 : (cc ∘ uSeq 0) = p₀ := funext (hu_const 0)
      change cc (MvPolynomial.eval (uSeq 0) (H j)) = 0
      rw [heval, hu0]
      exact hroot j
    | succ m ih =>
      intro j k hk
      let err : Fin D → F := fun l ↦ PowerSeries.coeff (m + 1) (MvPolynomial.eval (uSeq m) (H l))
      let corr : Fin D → F := -(J₀⁻¹ *ᵥ err)
      have hstep := mvPoly_powerSeries_step (H j) (uSeq m) corr m
      change PowerSeries.coeff k (MvPolynomial.eval (nextApprox m (uSeq m)) (H j)) = 0
      by_cases hkm : k ≤ m
      · rw [hstep.1 k hkm]
        exact ih j k hkm
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        rw [hstep.2]
        have hsum_eq : (∑ i : Fin D,
            PowerSeries.constantCoeff
              (MvPolynomial.eval (uSeq m) (MvPolynomial.pderiv i (H j))) * corr i) =
            (J₀ *ᵥ corr) j := by
          simp only [hpderiv_const m j, Matrix.mulVec, dotProduct]
        rw [hsum_eq]
        have hmul : J₀ *ᵥ corr = -err := by
          dsimp only [corr]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J₀ hJ_unit,
              Matrix.one_mulVec]
        change err j + (J₀ *ᵥ corr) j = 0
        rw [hmul, Pi.neg_apply, add_neg_cancel]
  let pHat : Fin D → PowerSeries F :=
    fun i ↦ PowerSeries.mk (fun k ↦ PowerSeries.coeff k (uSeq k i))
  have hpHat_diff : ∀ (m : ℕ) (i : Fin D), ∃ q : PowerSeries F,
      pHat i - uSeq m i = PowerSeries.X ^ (m + 1) * q := by
    intro m i
    have hcoeff_eq : ∀ k ≤ m, PowerSeries.coeff k (uSeq k i) =
        PowerSeries.coeff k (uSeq m i) := by
      intro k hk
      have hstep_u : ∀ t : ℕ, k ≤ t →
          PowerSeries.coeff k (uSeq (t + 1) i) = PowerSeries.coeff k (uSeq t i) := by
        intro t hkt
        change PowerSeries.coeff k (nextApprox t (uSeq t) i) = _
        dsimp only [nextApprox]
        rw [map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = k + d := ⟨m - k, by omega⟩
      induction d with
      | zero => rfl
      | succ d ihd =>
        rw [show k + (d + 1) = (k + d) + 1 by omega, hstep_u (k + d) (by omega)]
        exact ihd (by omega)
    refine ⟨PowerSeries.mk (fun n ↦ PowerSeries.coeff (m + 1 + n) (pHat i - uSeq m i)), ?_⟩
    ext n
    by_cases hnm : n ≤ m
    · rw [map_sub, PowerSeries.coeff_mk, hcoeff_eq n hnm, sub_self,
          PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), PowerSeries.coeff_mk]
      congr 2
      omega
  refine ⟨pHat, ?_, ?_⟩
  · intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_eq_constantCoeff]
    exact hu_const 0 i
  · intro j
    ext m
    rw [map_zero]
    have heval_mod : ∀ P : MvPolynomial (Fin D) (PowerSeries F), ∃ q : PowerSeries F,
        MvPolynomial.eval pHat P - MvPolynomial.eval (uSeq m) P =
          PowerSeries.X ^ (m + 1) * q := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => exact ⟨0, by simp⟩
      | add f g ihf ihg =>
        rcases ihf with ⟨qf, hqf⟩
        rcases ihg with ⟨qg, hqg⟩
        refine ⟨qf + qg, ?_⟩
        simp only [MvPolynomial.eval_add]
        calc
          (MvPolynomial.eval pHat f + MvPolynomial.eval pHat g) -
              (MvPolynomial.eval (uSeq m) f + MvPolynomial.eval (uSeq m) g)
            = (MvPolynomial.eval pHat f - MvPolynomial.eval (uSeq m) f) +
                (MvPolynomial.eval pHat g - MvPolynomial.eval (uSeq m) g) := by ring
          _ = _ := by rw [hqf, hqg]; ring
      | mul_X f i ihf =>
        rcases ihf with ⟨qf, hqf⟩
        rcases hpHat_diff m i with ⟨qi, hqi⟩
        refine ⟨qf * pHat i + MvPolynomial.eval (uSeq m) f * qi, ?_⟩
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
        calc
          MvPolynomial.eval pHat f * pHat i - MvPolynomial.eval (uSeq m) f * uSeq m i
            = (MvPolynomial.eval pHat f - MvPolynomial.eval (uSeq m) f) * pHat i +
                MvPolynomial.eval (uSeq m) f * (pHat i - uSeq m i) := by ring
          _ = _ := by rw [hqf, hqi]; ring
    rcases heval_mod (H j) with ⟨q, hq⟩
    rw [coeff_lt_eq_of_sub_eq_X_pow_mul hq (Nat.lt_succ_self m)]
    exact hu_zero m j m (le_refl m)

/-! ## 3. Ideal-Adic Multivariate Hensel Lifting and Zariski-Closure Specialization -/

/-- Congruence of `MvPolynomial.eval` modulo an ideal `I`. -/
private theorem eval_sub_mem_of_sub_mem {R : Type*} [CommRing R] {D : ℕ} {I : Ideal R}
    (P : MvPolynomial (Fin D) R) {a b : Fin D → R} (hab : ∀ i, a i - b i ∈ I) :
    MvPolynomial.eval a P - MvPolynomial.eval b P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    have heq : (MvPolynomial.eval a (f + g) - MvPolynomial.eval b (f + g)) =
        (MvPolynomial.eval a f - MvPolynomial.eval b f) +
          (MvPolynomial.eval a g - MvPolynomial.eval b g) := by
      simp only [map_add]; ring
    rw [heq]
    exact I.add_mem ihf ihg
  | mul_X f i ihf =>
    have heq : MvPolynomial.eval a (f * MvPolynomial.X i) -
          MvPolynomial.eval b (f * MvPolynomial.X i) =
        (MvPolynomial.eval a f - MvPolynomial.eval b f) * a i +
          MvPolynomial.eval b f * (a i - b i) := by
      simp only [map_mul, MvPolynomial.eval_X]; ring
    rw [heq]
    exact I.add_mem (I.mul_mem_right _ ihf) (I.mul_mem_left _ (hab i))

/-- Second-order ideal Taylor remainder for `MvPolynomial.eval`: if every coordinate increment
`δ i` lies in an ideal `I`, then `P(a + δ) - P(a) - ∑_i (∂_i P)(a) * δ i ∈ I ^ 2`. -/
private theorem eval_taylor_mem_sq {R : Type*} [CommRing R] {D : ℕ} {I : Ideal R}
    (P : MvPolynomial (Fin D) R) (a δ : Fin D → R) (hδ : ∀ i, δ i ∈ I) :
    MvPolynomial.eval (fun i ↦ a i + δ i) P - MvPolynomial.eval a P -
        ∑ i : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv i P) * δ i ∈ I ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    have heq : MvPolynomial.eval (fun i ↦ a i + δ i) (f + g) - MvPolynomial.eval a (f + g) -
          ∑ i : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv i (f + g)) * δ i =
        (MvPolynomial.eval (fun i ↦ a i + δ i) f - MvPolynomial.eval a f -
          ∑ i : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv i f) * δ i) +
        (MvPolynomial.eval (fun i ↦ a i + δ i) g - MvPolynomial.eval a g -
          ∑ i : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv i g) * δ i) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]
    exact (I ^ 2).add_mem ihf ihg
  | mul_X f i ihf =>
    let rf := MvPolynomial.eval (fun j ↦ a j + δ j) f - MvPolynomial.eval a f -
      ∑ j : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv j f) * δ j
    let Lf := ∑ j : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv j f) * δ j
    have hLf_mem : Lf ∈ I := I.sum_mem fun j _ ↦ I.mul_mem_left _ (hδ j)
    have hpd :
        ∑ j : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv j (f * MvPolynomial.X i)) * δ j =
        Lf * a i + MvPolynomial.eval a f * δ i := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib]
      have h1 : (∑ j : Fin D, MvPolynomial.eval a f *
          MvPolynomial.eval a (MvPolynomial.pderiv j (MvPolynomial.X i)) * δ j) =
          MvPolynomial.eval a f * δ i := by
        rw [Finset.sum_eq_single i]
        · simp [MvPolynomial.pderiv_X]
        · intro j _ hji; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      have h2 : (∑ j : Fin D, a i * MvPolynomial.eval a (MvPolynomial.pderiv j f) * δ j) =
          Lf * a i := by
        dsimp only [Lf]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring
    have hf_eq : MvPolynomial.eval (fun j ↦ a j + δ j) f = MvPolynomial.eval a f + Lf + rf := by
      dsimp only [rf, Lf]; ring
    have heq : MvPolynomial.eval (fun j ↦ a j + δ j) (f * MvPolynomial.X i) -
          MvPolynomial.eval a (f * MvPolynomial.X i) -
          ∑ j : Fin D, MvPolynomial.eval a (MvPolynomial.pderiv j (f * MvPolynomial.X i)) * δ j =
        rf * a i + Lf * δ i + rf * δ i := by
      rw [hpd]
      simp only [map_mul, MvPolynomial.eval_X]
      rw [hf_eq]
      ring
    rw [heq, sq]
    refine (I * I).add_mem ((I * I).add_mem ?_ ?_) ?_
    · rw [← sq]; exact (I ^ 2).mul_mem_right _ ihf
    · exact Ideal.mul_mem_mul hLf_mem (hδ i)
    · rw [← sq]; exact (I ^ 2).mul_mem_right _ ihf

/-- Element-wise geometric-series inverse in `AdicCompletion mIdeal A` if `π₀(x mod m) ≠ 0`. -/
private theorem adicCompletion_isUnit_of_pi_ne_zero {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] (π₀ : A →ₐ[K] K)
    (x : AdicCompletion (RingHom.ker π₀.toRingHom) A)
    (hx : π₀ (Quotient.out (AdicCompletion.evalₐ (RingHom.ker π₀.toRingHom) 1 x)) ≠ 0) :
    IsUnit x := by
  let mIdeal : Ideal A := RingHom.ker π₀.toRingHom
  let c : K := π₀ (Quotient.out (AdicCompletion.evalₐ mIdeal 1 x))
  have hc_ne : c ≠ 0 := hx
  let y : AdicCompletion mIdeal A := algebraMap K (AdicCompletion mIdeal A) c⁻¹ * x
  let z : AdicCompletion mIdeal A := 1 - y
  have hmem1 : ∀ {a : A}, a ∈ mIdeal ^ 1 ↔ a ∈ mIdeal := fun {_} ↦ by rw [pow_one]
  have hz1 : AdicCompletion.evalₐ mIdeal 1 z = 0 := by
    have hker : ∀ q : A ⧸ mIdeal ^ 1, π₀ (Quotient.out q) = 0 → q = 0 := by
      intro q hq
      rw [← Ideal.Quotient.mk_out q, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem1.mpr hq
    apply hker
    have hy1 : AdicCompletion.evalₐ mIdeal 1 y = 1 := by
      have hsub : AdicCompletion.evalₐ mIdeal 1 y - 1 = 0 := by
        apply hker
        have hm1 : ∀ a b : A,
            Ideal.Quotient.mk (mIdeal ^ 1) a = Ideal.Quotient.mk (mIdeal ^ 1) b →
            π₀ a = π₀ b := by
          intro a b hab
          have hmem : a - b ∈ mIdeal := hmem1.mp (Ideal.Quotient.eq.mp hab)
          exact sub_eq_zero.mp (by simpa [mIdeal] using hmem)
        have hq : Ideal.Quotient.mk (mIdeal ^ 1)
            (Quotient.out (AdicCompletion.evalₐ mIdeal 1 y - 1)) =
            Ideal.Quotient.mk (mIdeal ^ 1)
              (algebraMap K A c⁻¹ * Quotient.out (AdicCompletion.evalₐ mIdeal 1 x) - 1) := by
          rw [Ideal.Quotient.mk_out, map_sub, map_one,
            map_mul (Ideal.Quotient.mk (mIdeal ^ 1)), Ideal.Quotient.mk_out]
          dsimp only [y]
          rw [map_mul, IsScalarTower.algebraMap_apply K A (AdicCompletion mIdeal A),
            AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
          rfl
        rw [hm1 _ _ hq, map_sub, map_mul, map_one, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply, inv_mul_cancel₀ hc_ne, sub_self]
      exact sub_eq_zero.mp hsub
    have hq : Ideal.Quotient.mk (mIdeal ^ 1) (Quotient.out (AdicCompletion.evalₐ mIdeal 1 z)) =
        Ideal.Quotient.mk (mIdeal ^ 1) 0 := by
      rw [Ideal.Quotient.mk_out, map_zero]
      dsimp only [z]
      rw [map_sub, map_one, hy1, sub_self]
    have hmem : Quotient.out (AdicCompletion.evalₐ mIdeal 1 z) - 0 ∈ mIdeal :=
      hmem1.mp (Ideal.Quotient.eq.mp hq)
    rw [sub_zero] at hmem
    exact hmem
  have hz_pow : ∀ k : ℕ, (z.val k) ^ k = 0 := by
    intro k
    cases k with
    | zero =>
      have htop : (mIdeal ^ 0 • ⊤ : Submodule A A) = ⊤ := by simp
      have hsub : Subsingleton (A ⧸ (mIdeal ^ 0 • ⊤ : Submodule A A)) := by
        rw [htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Subsingleton.elim _ _
    | succ k =>
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z.val (k + 1))
      have ha1 : AdicCompletion.evalₐ mIdeal 1 (AdicCompletion.of mIdeal A a) = 0 := by
        have htrans := z.property (Nat.succ_le_succ (Nat.zero_le k))
        rw [← ha] at htrans
        change Submodule.Quotient.mk a = z.val 1 at htrans
        have heq : AdicCompletion.evalₐ mIdeal 1 (AdicCompletion.of mIdeal A a) =
            Ideal.Quotient.mk (mIdeal ^ 1) a := AdicCompletion.evalₐ_of mIdeal 1 a
        have hfac := AdicCompletion.factor_evalₐ_eq_eval mIdeal (n := 1) z (by simp)
        have hz1_0 : z.val 1 = 0 := by
          have : AdicCompletion.eval mIdeal A 1 z = 0 := by rw [← hfac, hz1, map_zero]
          exact this
        rw [hz1_0] at htrans
        rw [heq, Ideal.Quotient.eq_zero_iff_mem]
        have hmem : a ∈ (mIdeal ^ 1 • ⊤ : Submodule A A) :=
          (Submodule.Quotient.mk_eq_zero _).mp htrans
        simpa using hmem
      have ha_mem : a ∈ mIdeal := by
        rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem] at ha1
        exact hmem1.mp ha1
      have hapow : a ^ (k + 1) ∈ (mIdeal ^ (k + 1) • ⊤ : Ideal A) := by
        have h1 : a ^ (k + 1) ∈ mIdeal ^ (k + 1) := Ideal.pow_mem_pow ha_mem (k + 1)
        simpa using h1
      rw [← ha]
      change (Ideal.Quotient.mk (mIdeal ^ (k + 1) • ⊤ : Ideal A) a) ^ (k + 1) = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hapow
  let w : AdicCompletion mIdeal A :=
    ⟨fun k ↦ ∑ j ∈ Finset.range k, (z.val k) ^ j, by
      intro p q hpq
      change AdicCompletion.transitionMapₐ mIdeal hpq (∑ j ∈ Finset.range q, (z.val q) ^ j) =
        ∑ j ∈ Finset.range p, (z.val p) ^ j
      rw [map_sum]
      have hterm : ∀ j : ℕ, AdicCompletion.transitionMapₐ mIdeal hpq ((z.val q) ^ j) =
          (z.val p) ^ j := by
        intro j
        rw [map_pow]
        congr 1
        exact z.property hpq
      simp_rw [hterm]
      symm
      refine Finset.sum_subset (Finset.range_mono hpq) fun j _ hjp ↦ ?_
      have hp_le : p ≤ j := by
        have : ¬(j < p) := fun h ↦ hjp (Finset.mem_range.mpr h)
        omega
      obtain ⟨d, rfl⟩ : ∃ d, j = p + d := ⟨j - p, by omega⟩
      rw [pow_add, hz_pow p, zero_mul]⟩
  have hyw : y * w = 1 := by
    ext k
    rw [AdicCompletion.val_mul, AdicCompletion.val_one]
    have hy_eq : y.val k = 1 - z.val k := by
      have : y = 1 - z := by dsimp only [z]; ring
      rw [this]; rfl
    rw [hy_eq]
    change (1 - z.val k) * (∑ j ∈ Finset.range k, (z.val k) ^ j) = 1
    have hgeom : ∀ t : ℕ, (1 - z.val k) * (∑ j ∈ Finset.range t, (z.val k) ^ j) =
        1 - (z.val k) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, mul_add, iht, pow_succ]
        ring
    rw [hgeom k, hz_pow k, sub_zero]
  have hy_unit : IsUnit y := ⟨⟨y, w, hyw, mul_comm y w ▸ hyw⟩, rfl⟩
  have hx_eq : x = algebraMap K (AdicCompletion mIdeal A) c * y := by
    dsimp only [y]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
  rw [hx_eq]
  exact ((IsUnit.mk0 c hc_ne).map (algebraMap K (AdicCompletion mIdeal A))).mul hy_unit

/-- Multivariate Hensel lifting in `AdicCompletion (RingHom.ker π₀) A` via Newton iteration. -/
private theorem adicCompletion_hensel_lift_mvPoly {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {D : ℕ} (π₀ : A →ₐ[K] K)
    (H : Fin D → MvPolynomial (Fin D) A)
    (p₀ : Fin D → K)
    (hroot : ∀ j : Fin D, MvPolynomial.eval p₀ (MvPolynomial.map π₀.toRingHom (H j)) = 0)
    (hjac : (polyJacobian (fun j ↦ MvPolynomial.map π₀.toRingHom (H j)) p₀).det ≠ 0) :
    let mIdeal : Ideal A := RingHom.ker π₀.toRingHom
    let ιA : A →+* AdicCompletion mIdeal A := algebraMap A (AdicCompletion mIdeal A)
    ∃ uHat : Fin D → AdicCompletion mIdeal A,
      (∀ i : Fin D, AdicCompletion.evalₐ mIdeal 1 (uHat i) =
        Ideal.Quotient.mk (mIdeal ^ 1) (algebraMap K A (p₀ i))) ∧
      (∀ j : Fin D, MvPolynomial.eval uHat (MvPolynomial.map ιA (H j)) = 0) := by
  intro mIdeal ιA
  let H₀ : Fin D → MvPolynomial (Fin D) K := fun j ↦ MvPolynomial.map π₀.toRingHom (H j)
  let J₀ : Matrix (Fin D) (Fin D) K := polyJacobian H₀ p₀
  have hJ_unit : IsUnit J₀.det := Ne.isUnit hjac
  let J₀_invA : Matrix (Fin D) (Fin D) A := J₀⁻¹.map (algebraMap K A)
  let nextU : (Fin D → A) → (Fin D → A) := fun u i ↦
    u i - ∑ j : Fin D, J₀_invA i j * MvPolynomial.eval u (H j)
  let uSeq : ℕ → Fin D → A := Nat.rec (fun i ↦ algebraMap K A (p₀ i)) (fun _ u ↦ nextU u)
  have hu_inv : ∀ k : ℕ,
      (∀ i : Fin D, uSeq k i - uSeq 0 i ∈ mIdeal) ∧
      (∀ j : Fin D, MvPolynomial.eval (uSeq k) (H j) ∈ mIdeal ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i ↦ by simp, fun j ↦ ?_⟩
      rw [pow_one]
      change π₀.toRingHom (MvPolynomial.eval (uSeq 0) (H j)) = 0
      rw [ringHom_eval_mvPoly π₀.toRingHom (uSeq 0) (H j)]
      have hcomp : π₀.toRingHom ∘ uSeq 0 = p₀ := by
        funext i; change π₀ (algebraMap K A (p₀ i)) = p₀ i; simp
      rw [hcomp]
      exact hroot j
    | succ k ih =>
      rcases ih with ⟨ih_mod, ih_err⟩
      let err : Fin D → A := fun j ↦ MvPolynomial.eval (uSeq k) (H j)
      let δ : Fin D → A := fun i ↦ -(∑ j : Fin D, J₀_invA i j * err j)
      have hδ_mem : ∀ i : Fin D, δ i ∈ mIdeal ^ (k + 1) := fun i ↦
        (mIdeal ^ (k + 1)).neg_mem ((mIdeal ^ (k + 1)).sum_mem fun j _ ↦
          (mIdeal ^ (k + 1)).mul_mem_left _ (ih_err j))
      have hδ_m : ∀ i : Fin D, δ i ∈ mIdeal := fun i ↦
        Ideal.pow_le_self (Nat.succ_ne_zero k) (hδ_mem i)
      have hu_next : uSeq (k + 1) = fun i ↦ uSeq k i + δ i := by
        funext i; change nextU (uSeq k) i = _; dsimp only [nextU, δ, err]; ring
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hu_next]
        have heq : (uSeq k i + δ i) - uSeq 0 i = (uSeq k i - uSeq 0 i) + δ i := by ring
        rw [heq]
        exact mIdeal.add_mem (ih_mod i) (hδ_m i)
      · rw [hu_next]
        have htay := eval_taylor_mem_sq (H j) (uSeq k) δ hδ_mem
        have hsq_le : (mIdeal ^ (k + 1)) ^ 2 ≤ mIdeal ^ (k + 2) := by
          rw [← pow_mul]
          exact Ideal.pow_le_pow_right (by omega)
        have hrem_mem : MvPolynomial.eval (fun i ↦ uSeq k i + δ i) (H j) - err j -
            ∑ i : Fin D, MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) * δ i ∈
            mIdeal ^ (k + 2) := hsq_le htay
        have hpd_diff : ∀ i : Fin D,
            MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) -
              algebraMap K A (J₀ j i) ∈ mIdeal := by
          intro i
          have h1 := eval_sub_mem_of_sub_mem (MvPolynomial.pderiv i (H j)) ih_mod
          have h2 : MvPolynomial.eval (uSeq 0) (MvPolynomial.pderiv i (H j)) -
              algebraMap K A (J₀ j i) ∈ mIdeal := by
            change π₀.toRingHom (MvPolynomial.eval (uSeq 0) (MvPolynomial.pderiv i (H j)) -
              algebraMap K A (J₀ j i)) = 0
            rw [map_sub, ringHom_eval_mvPoly π₀.toRingHom (uSeq 0)]
            have hcomp : π₀.toRingHom ∘ uSeq 0 = p₀ := by
              funext l; change π₀ (algebraMap K A (p₀ l)) = p₀ l; simp
            have halg : π₀.toRingHom (algebraMap K A (J₀ j i)) = J₀ j i := by
              change π₀ (algebraMap K A (J₀ j i)) = J₀ j i; simp
            rw [hcomp, halg, ← MvPolynomial.pderiv_map]
            exact sub_self _
          have heq : MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) -
              algebraMap K A (J₀ j i) =
              (MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) -
                MvPolynomial.eval (uSeq 0) (MvPolynomial.pderiv i (H j))) +
              (MvPolynomial.eval (uSeq 0) (MvPolynomial.pderiv i (H j)) -
                algebraMap K A (J₀ j i)) := by ring
          rw [heq]
          exact mIdeal.add_mem h1 h2
        have hlin_diff :
            (∑ i : Fin D, MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) * δ i) -
              (∑ i : Fin D, algebraMap K A (J₀ j i) * δ i) ∈ mIdeal ^ (k + 2) := by
          rw [← Finset.sum_sub_distrib, show k + 2 = 1 + (k + 1) by omega, pow_add, pow_one]
          refine (mIdeal * mIdeal ^ (k + 1)).sum_mem fun i _ ↦ ?_
          rw [← sub_mul]
          exact Ideal.mul_mem_mul (hpd_diff i) (hδ_mem i)
        have hcancel : err j + ∑ i : Fin D, algebraMap K A (J₀ j i) * δ i = 0 := by
          have hsum_j : (∑ i : Fin D, algebraMap K A (J₀ j i) * δ i) = -err j := by
            simp only [δ, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hinner : ∀ l : Fin D,
                (∑ i : Fin D, algebraMap K A (J₀ j i) * (J₀_invA i l * err l)) =
                  (if j = l then 1 else 0) * err l := by
              intro l
              have hfactor : (∑ i : Fin D, algebraMap K A (J₀ j i) * (J₀_invA i l * err l)) =
                  (algebraMap K A ((J₀ * J₀⁻¹) j l)) * err l := by
                rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [J₀_invA, Matrix.map_apply, map_mul]; ring
              rw [hfactor, Matrix.mul_nonsing_inv J₀ hJ_unit, Matrix.one_apply]
              split_ifs <;> simp
            simp_rw [hinner]
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [Ne.symm hlj]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
          rw [hsum_j, add_neg_cancel]
        have htot : MvPolynomial.eval (fun i ↦ uSeq k i + δ i) (H j) =
            (MvPolynomial.eval (fun i ↦ uSeq k i + δ i) (H j) - err j -
              ∑ i : Fin D, MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) * δ i) +
            ((∑ i : Fin D, MvPolynomial.eval (uSeq k) (MvPolynomial.pderiv i (H j)) * δ i) -
              (∑ i : Fin D, algebraMap K A (J₀ j i) * δ i)) +
            (err j + ∑ i : Fin D, algebraMap K A (J₀ j i) * δ i) := by ring
        rw [htot, hcancel, add_zero]
        exact (mIdeal ^ (k + 2)).add_mem hrem_mem hlin_diff
  have hu_step : ∀ (k : ℕ) (i : Fin D), uSeq (k + 1) i - uSeq k i ∈ mIdeal ^ (k + 1) := by
    intro k i
    have hdiff : uSeq (k + 1) i - uSeq k i =
        -(∑ j : Fin D, J₀_invA i j * MvPolynomial.eval (uSeq k) (H j)) := by
      change nextU (uSeq k) i - uSeq k i = _
      dsimp only [nextU]; ring
    rw [hdiff]
    exact (mIdeal ^ (k + 1)).neg_mem ((mIdeal ^ (k + 1)).sum_mem fun j _ ↦
      (mIdeal ^ (k + 1)).mul_mem_left _ ((hu_inv k).2 j))
  have hu_compat : ∀ {p q : ℕ}, p ≤ q → ∀ i : Fin D, uSeq q i - uSeq p i ∈ mIdeal ^ p := by
    intro p q hpq i
    obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
    clear hpq
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [← Nat.add_assoc]
      have heq : uSeq (p + d + 1) i - uSeq p i =
          (uSeq (p + d + 1) i - uSeq (p + d) i) + (uSeq (p + d) i - uSeq p i) := by ring
      rw [heq]
      refine (mIdeal ^ p).add_mem ?_ ihd
      exact Ideal.pow_le_pow_right (by omega) (hu_step (p + d) i)
  let uHat : Fin D → AdicCompletion mIdeal A := fun i ↦
    ⟨fun k ↦ Ideal.Quotient.mk (mIdeal ^ k • ⊤ : Ideal A) (uSeq k i), by
      intro p q hpq
      change Ideal.Quotient.mk (mIdeal ^ p • ⊤ : Ideal A) (uSeq q i) =
        Ideal.Quotient.mk (mIdeal ^ p • ⊤ : Ideal A) (uSeq p i)
      rw [Ideal.Quotient.eq]
      have hmem := hu_compat hpq i
      simpa using hmem⟩
  refine ⟨uHat, ?_, ?_⟩
  · intro i
    have h1 : AdicCompletion.evalₐ mIdeal 1 (uHat i) =
        Ideal.Quotient.mk (mIdeal ^ 1) (uSeq 1 i) := by
      have hfac := AdicCompletion.factor_eval_eq_evalₐ mIdeal (n := 1) (uHat i) (by simp)
      rw [← hfac]
      rfl
    rw [h1, Ideal.Quotient.eq, pow_one]
    exact (hu_inv 1).1 i
  · intro j
    ext k
    rw [AdicCompletion.val_zero_apply]
    let mkK : A →+* A ⧸ (mIdeal ^ k • ⊤ : Ideal A) := Ideal.Quotient.mk (mIdeal ^ k • ⊤ : Ideal A)
    let evK : AdicCompletion mIdeal A →+* A ⧸ (mIdeal ^ k • ⊤ : Ideal A) :=
      { toFun := fun x ↦ x.val k
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change evK (MvPolynomial.eval uHat (MvPolynomial.map ιA (H j))) = 0
    rw [ringHom_eval_mvPoly evK uHat (MvPolynomial.map ιA (H j)), MvPolynomial.map_map]
    have hcomp1 : evK.comp ιA = mkK := by ext a; rfl
    have hcomp2 : evK ∘ uHat = mkK ∘ uSeq k := by funext i; rfl
    rw [hcomp1, hcomp2, ← ringHom_eval_mvPoly mkK (uSeq k) (H j)]
    change Ideal.Quotient.mk (mIdeal ^ k • ⊤ : Ideal A) (MvPolynomial.eval (uSeq k) (H j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmem : MvPolynomial.eval (uSeq k) (H j) ∈ mIdeal ^ k :=
      Ideal.pow_le_pow_right (Nat.le_succ k) ((hu_inv k).2 j)
    simpa using hmem

/-- Parameter index type for an `r × r` affine matrix pencil in `m` variables. -/
private abbrev PencilParam (m r : ℕ) : Type :=
  (Fin r × Fin r) ⊕ (Fin m × Fin r × Fin r)

/-- Canonical unordered matrix index pair `(min a b, max a b)` for symmetric pencils. -/
private def symPair {r : ℕ} (a b : Fin r) : Fin r × Fin r :=
  if a.val ≤ b.val then (a, b) else (b, a)

private theorem symPair_comm {r : ℕ} (a b : Fin r) : symPair a b = symPair b a := by
  dsimp only [symPair]
  by_cases h1 : a.val ≤ b.val <;> by_cases h2 : b.val ≤ a.val
  · have hab : a = b := Fin.ext (le_antisymm h1 h2)
    subst hab; simp
  · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left h2]
  · omega

/-- Generic `r × r` affine matrix pencil (ordinary if `sym = false`, symmetric if `sym = true`). -/
private noncomputable def genericPencil (K : Type*) [CommRing K] (m r : ℕ) (sym : Bool) :
    AffineMatrixPencil (MvPolynomial (PencilParam m r) K) m r where
  constMat := Matrix.of fun a b ↦
    MvPolynomial.X (Sum.inl (if sym then symPair a b else (a, b)))
  varMat i := Matrix.of fun a b ↦
    MvPolynomial.X (Sum.inr (i, if sym then symPair a b else (a, b)))

private theorem genericPencil_isSymmetric (K : Type*) [CommRing K] (m r : ℕ) :
    (genericPencil K m r true).IsSymmetric := by
  refine ⟨?_, fun i ↦ ?_⟩
  · refine Matrix.ext fun a b ↦ ?_
    change MvPolynomial.X (Sum.inl (symPair b a)) = MvPolynomial.X (Sum.inl (symPair a b))
    rw [symPair_comm]
  · refine Matrix.ext fun a b ↦ ?_
    change MvPolynomial.X (Sum.inr (i, symPair b a)) = MvPolynomial.X (Sum.inr (i, symPair a b))
    rw [symPair_comm]

private def pencilVal {K : Type*} {m r : ℕ} (P : AffineMatrixPencil K m r) :
    PencilParam m r → K
  | Sum.inl (a, b) => P.constMat a b
  | Sum.inr (i, a, b) => P.varMat i a b

private theorem map_genericPencil_eq {K : Type*} [CommRing K] {m r : ℕ} (sym : Bool)
    (P : AffineMatrixPencil K m r) (hsym : sym = true → P.IsSymmetric) :
    (genericPencil K m r sym).map (MvPolynomial.aeval (pencilVal P)).toRingHom = P := by
  refine AffineMatrixPencil.ext (Matrix.ext fun a b ↦ ?_) (funext fun i ↦ Matrix.ext fun a b ↦ ?_)
  · change MvPolynomial.aeval (pencilVal P)
      (MvPolynomial.X (Sum.inl (if sym then symPair a b else (a, b)))) = P.constMat a b
    rw [MvPolynomial.aeval_X]
    cases sym with
    | false => rfl
    | true =>
      simp only [↓reduceIte, symPair]
      split_ifs
      · rfl
      · exact (hsym rfl).1.apply a b
  · change MvPolynomial.aeval (pencilVal P)
      (MvPolynomial.X (Sum.inr (i, if sym then symPair a b else (a, b)))) = P.varMat i a b
    rw [MvPolynomial.aeval_X]
    cases sym with
    | false => rfl
    | true =>
      simp only [↓reduceIte, symPair]
      split_ifs
      · rfl
      · exact ((hsym rfl).2 i).apply a b

/-- Amalgamation of two field extensions `E / K₀` and `F / K₀` into a common field `L` via a
maximal ideal of the nontrivial tensor product `E ⊗[K₀] F`. -/
private theorem exists_composite_field.{u} {K₀ E F : Type u} [Field K₀] [Field E] [Field F]
    [Algebra K₀ E] [Algebra K₀ F] :
    ∃ (L : Type u) (_ : Field L) (φE : E →+* L) (φF : F →+* L),
      φE.comp (algebraMap K₀ E) = φF.comp (algebraMap K₀ F) := by
  classical
  let T : Type u := E ⊗[K₀] F
  have : Nontrivial T := by
    let bE := Module.Basis.ofVectorSpace K₀ E
    let bF := Module.Basis.ofVectorSpace K₀ F
    have h1E : bE.repr (1 : E) ≠ 0 := by
      intro h0
      simp at h0
    have h1F : bF.repr (1 : F) ≠ 0 := by
      intro h0
      simp at h0
    obtain ⟨iE, hiE⟩ : ∃ i, bE.repr (1 : E) i ≠ 0 := by
      by_contra hall; push Not at hall; exact h1E (Finsupp.ext hall)
    obtain ⟨iF, hiF⟩ : ∃ j, bF.repr (1 : F) j ≠ 0 := by
      by_contra hall; push Not at hall; exact h1F (Finsupp.ext hall)
    refine ⟨⟨1 ⊗ₜ[K₀] 1, 0, fun h0 ↦ ?_⟩⟩
    have hcoord := congrArg (fun t ↦ (bE.tensorProduct bF).repr t (iE, iF)) h0
    rw [Module.Basis.tensorProduct_repr_tmul_apply, LinearEquiv.map_zero, Finsupp.coe_zero,
      Pi.zero_apply, smul_eq_mul] at hcoord
    exact mul_ne_zero hiF hiE hcoord
  obtain ⟨M_T, hM_T⟩ := Ideal.exists_maximal T
  let L : Type u := T ⧸ M_T
  let : Field L := Ideal.Quotient.field M_T
  let qL : T →+* L := Ideal.Quotient.mk M_T
  let φE : E →+* L := qL.comp Algebra.TensorProduct.includeLeftRingHom
  let φF : F →+* L := qL.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨L, inferInstance, φE, φF, ?_⟩
  ext c
  change qL ((algebraMap K₀ E c) ⊗ₜ[K₀] 1) = qL (1 ⊗ₜ[K₀] (algebraMap K₀ F c))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul]

/-- **Algebraic Zariski-Closure Specialization Theorem**:
Let `K` be a characteristic-zero field, `f ∈ K[x_0,..., x_{m-1}]` (`3 ≤ m`, `1 ≤ r`) lie in the
Zariski closure `InZariskiClosureDetRep K f r` (if `sym = false`) or `InZariskiClosureSymDetRep`
(if `sym = true`). Given `K_pts` distinct nondegenerate critical-flag zeros of `sliceLastOneHom f`
over `K`, there exists a characteristic-zero field `L`, an exact size-`r` affine matrix pencil
`B_L` in `m - 1` variables over `L` (symmetric when `sym = true`), polar scalars `c_L`, and `K_pts`
distinct nondegenerate critical-flag zeros of `B_L.evalPoly` over `L`. -/
theorem exists_field_exactRep_and_lifts_of_zariskiClosure.{u} {K : Type u} [Field K] [CharZero K]
    {m r K_pts : ℕ} (hm : 3 ≤ m) (sym : Bool)
    {f : MvPolynomial (Fin m) K}
    (hzar : if sym then InZariskiClosureSymDetRep K f r else InZariskiClosureDetRep K f r)
    (c₀ : Fin (m - 2) → K)
    (y₀ : Fin K_pts → Fin (m - 1) → K)
    (hy₀_inj : Function.Injective y₀)
    (hy₀_root : ∀ (α : Fin K_pts) (j : Fin (m - 1)),
      MvPolynomial.eval (y₀ α) (critFlagSys hm (sliceLastOneHom K m f) c₀ j) = 0)
    (hy₀_pderiv : ∀ α : Fin K_pts,
      MvPolynomial.eval (y₀ α)
        (MvPolynomial.pderiv ⟨m - 2, by omega⟩ (sliceLastOneHom K m f)) ≠ 0)
    (hy₀_jac : ∀ α : Fin K_pts,
      (polyJacobian (critFlagSys hm (sliceLastOneHom K m f) c₀) (y₀ α)).det ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L)
      (B_L : AffineMatrixPencil L (m - 1) r)
      (c_L : Fin (m - 2) → L)
      (y_L : Fin K_pts → Fin (m - 1) → L),
      (sym = true → B_L.IsSymmetric) ∧
      Function.Injective y_L ∧
      (∀ (α : Fin K_pts) (j : Fin (m - 1)),
        MvPolynomial.eval (y_L α) (critFlagSys hm B_L.evalPoly c_L j) = 0) ∧
      (∀ α : Fin K_pts,
        MvPolynomial.eval (y_L α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B_L.evalPoly) ≠ 0) ∧
      (∀ α : Fin K_pts,
        (polyJacobian (critFlagSys hm B_L.evalPoly c_L) (y_L α)).det ≠ 0) := by
  classical
  have : Finite (MonomsLE m r) := finite_monomsLE m r
  let : Fintype (MonomsLE m r) := Fintype.ofFinite (MonomsLE m r)
  have hf_deg : f.totalDegree ≤ r := by cases sym <;> exact hzar.1
  let detHom : MvPolynomial (MonomsLE m r) K →ₐ[K] MvPolynomial (PencilParam m r) K :=
    MvPolynomial.aeval (fun α : MonomsLE m r ↦ (genericPencil K m r sym).evalPoly.coeff α.1)
  let p : Ideal (MvPolynomial (MonomsLE m r) K) := RingHom.ker detHom.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime detHom.toRingHom
  have : IsNoetherianRing (MvPolynomial (MonomsLE m r) K) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin (Fintype.card (MonomsLE m r))) K)
      (MvPolynomial.renameEquiv K (Fintype.equivFin (MonomsLE m r)).symm).toRingEquiv
  let A : Type u := MvPolynomial (MonomsLE m r) K ⧸ p
  have : IsDomain A := Ideal.Quotient.isDomain p
  have : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing p
  have hp_det : ∀ a ∈ p, detHom.toRingHom a = 0 := fun _ ha ↦ ha
  let ιDet : A →ₐ[K] MvPolynomial (PencilParam m r) K :=
    { Ideal.Quotient.lift p detHom.toRingHom hp_det with
      commutes' := fun c ↦ by
        change Ideal.Quotient.lift p detHom.toRingHom hp_det
          (Ideal.Quotient.mk p (algebraMap K _ c)) = _
        rw [Ideal.Quotient.lift_mk]
        exact detHom.commutes c }
  have hιDet_inj : Function.Injective ιDet :=
    RingHom.lift_injective_of_ker_le_ideal p hp_det le_rfl
  have hp_le : p ≤ RingHom.ker (MvPolynomial.aeval (coeffVecLE r f)).toRingHom := by
    intro Q hQ
    have hQ0 : detHom Q = 0 := hQ
    have hvan : ∀ v ∈ (if sym then exactSymDetCoeffSet K m r else exactDetCoeffSet K m r),
        MvPolynomial.aeval v Q = 0 := by
      intro v hv
      have hP_eval : ∀ (P : AffineMatrixPencil K m r), (sym = true → P.IsSymmetric) →
          MvPolynomial.aeval (coeffVecLE r P.evalPoly) Q = 0 := by
        intro P hsym
        have h1 := MvPolynomial.comp_aeval_apply
          (f := fun α : MonomsLE m r ↦ (genericPencil K m r sym).evalPoly.coeff α.1)
          (MvPolynomial.aeval (pencilVal P)) Q
        rw [show (detHom Q) = 0 from hQ0, map_zero] at h1
        have hvec : (fun α : MonomsLE m r ↦
            MvPolynomial.aeval (pencilVal P) ((genericPencil K m r sym).evalPoly.coeff α.1)) =
            coeffVecLE r P.evalPoly := by
          funext α
          dsimp only [coeffVecLE]
          change (MvPolynomial.aeval (pencilVal P)).toRingHom
            ((genericPencil K m r sym).evalPoly.coeff α.1) = P.evalPoly.coeff α.1
          rw [← MvPolynomial.coeff_map, ← AffineMatrixPencil.evalPoly_map,
            map_genericPencil_eq sym P hsym]
        rw [hvec] at h1
        exact h1.symm
      cases sym with
      | false =>
        rcases hv with ⟨P, rfl⟩
        exact hP_eval P (fun h ↦ Bool.noConfusion h)
      | true =>
        rcases hv with ⟨P, hsym, rfl⟩
        exact hP_eval P (fun _ ↦ hsym)
    cases sym with
    | false => exact (mem_zariskiClosure_iff.mp hzar.2) Q hvan
    | true => exact (mem_zariskiClosure_iff.mp hzar.2) Q hvan
  have hp_ev : ∀ a ∈ p, (MvPolynomial.aeval (coeffVecLE r f)).toRingHom a = 0 :=
    fun _ ha ↦ hp_le ha
  let π₀ : A →ₐ[K] K :=
    { Ideal.Quotient.lift p (MvPolynomial.aeval (coeffVecLE r f)).toRingHom hp_ev with
      commutes' := fun c ↦ by
        change Ideal.Quotient.lift p (MvPolynomial.aeval (coeffVecLE r f)).toRingHom hp_ev
          (Ideal.Quotient.mk p (algebraMap K _ c)) = _
        rw [Ideal.Quotient.lift_mk]
        exact (MvPolynomial.aeval (coeffVecLE r f)).commutes c }
  let mIdeal : Ideal A := RingHom.ker π₀.toRingHom
  have hmIdeal_ne_top : mIdeal ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ mIdeal := htop ▸ Submodule.mem_top
    have : π₀ 1 = 0 := h1
    rw [map_one] at this
    exact one_ne_zero this
  have hkrull : (⨅ k : ℕ, mIdeal ^ k) = ⊥ :=
    mIdeal.iInf_pow_eq_bot_of_isDomain hmIdeal_ne_top
  let Ahat : Type u := AdicCompletion mIdeal A
  let ιA : A →+* Ahat := algebraMap A Ahat
  have hιA_inj : Function.Injective ιA := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ ⨅ k : ℕ, mIdeal ^ k := by
      rw [Ideal.mem_iInf]
      intro k
      have hk : AdicCompletion.evalₐ mIdeal k (ιA a) = 0 := by rw [ha, map_zero]
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
        Ideal.Quotient.eq_zero_iff_mem] at hk
      exact hk
    rw [hkrull, Ideal.mem_bot] at hmem
    exact hmem
  -- Universal degree-`≤ r` polynomial `G_A ∈ A[X_0,..., X_{m-1}]`:
  let G_A : MvPolynomial (Fin m) A :=
    ∑ α : MonomsLE m r, MvPolynomial.monomial α.1 (Ideal.Quotient.mk p (MvPolynomial.X α))
  have hG_coeff : ∀ α : MonomsLE m r,
      G_A.coeff α.1 = Ideal.Quotient.mk p (MvPolynomial.X α) := by
    intro α
    dsimp only [G_A]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; rw [ite_eq_right (fun h ↦ hβα (Subtype.ext h))]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ α))
  have hG_coeff_gt : ∀ d : Fin m →₀ ℕ, r < d.sum (fun _ k ↦ k) → G_A.coeff d = 0 := by
    intro d hd
    dsimp only [G_A]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro h; rw [← h] at hd; have := α.2; omega
  have hG_pi0 : MvPolynomial.map π₀.toRingHom G_A = f := by
    refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [MvPolynomial.coeff_map]
    by_cases hd : d.sum (fun _ k ↦ k) ≤ r
    · let α : MonomsLE m r := ⟨d, hd⟩
      change π₀ (G_A.coeff α.1) = f.coeff d
      rw [hG_coeff α]
      change Ideal.Quotient.lift p (MvPolynomial.aeval (coeffVecLE r f)).toRingHom hp_ev
        (Ideal.Quotient.mk p (MvPolynomial.X α)) = f.coeff d
      rw [Ideal.Quotient.lift_mk]
      simp [coeffVecLE, α]
    · push Not at hd
      rw [hG_coeff_gt d hd, map_zero]
      symm
      by_contra hne
      have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := le_trans (MvPolynomial.le_totalDegree hmem) hf_deg
      omega
  have hG_det : MvPolynomial.map ιDet.toRingHom G_A = (genericPencil K m r sym).evalPoly := by
    refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [MvPolynomial.coeff_map]
    by_cases hd : d.sum (fun _ k ↦ k) ≤ r
    · let α : MonomsLE m r := ⟨d, hd⟩
      change ιDet (G_A.coeff α.1) = (genericPencil K m r sym).evalPoly.coeff d
      rw [hG_coeff α]
      change Ideal.Quotient.lift p detHom.toRingHom hp_det
        (Ideal.Quotient.mk p (MvPolynomial.X α)) = _
      rw [Ideal.Quotient.lift_mk]
      simp [detHom, α]
    · push Not at hd
      rw [hG_coeff_gt d hd, map_zero]
      symm
      by_contra hne
      have hmem : d ∈ (genericPencil K m r sym).evalPoly.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := le_trans (MvPolynomial.le_totalDegree hmem)
        (genericPencil K m r sym).totalDegree_evalPoly_le
      omega
  -- Hensel-lift all `K_pts` zeros into `Ahat = AdicCompletion mIdeal A`:
  let G_slice : MvPolynomial (Fin (m - 1)) A := sliceLastOneHom A m G_A
  let cA : Fin (m - 2) → A := fun t ↦ algebraMap K A (c₀ t)
  let H_A : Fin (m - 1) → MvPolynomial (Fin (m - 1)) A := critFlagSys hm G_slice cA
  have hH_pi0 : (fun j ↦ MvPolynomial.map π₀.toRingHom (H_A j)) =
      critFlagSys hm (sliceLastOneHom K m f) c₀ := by
    funext j
    dsimp only [H_A, G_slice, cA]
    unfold critFlagSys
    split_ifs with hj
    · rw [map_sub, map_mul, MvPolynomial.map_C, ← MvPolynomial.pderiv_map,
        ← MvPolynomial.pderiv_map, sliceLastOneHom_map, hG_pi0]
      simp
    · rw [sliceLastOneHom_map, hG_pi0]
  choose yHat hyHat using fun α : Fin K_pts ↦
    adicCompletion_hensel_lift_mvPoly π₀ H_A (y₀ α)
      (fun j ↦ by rw [congrFun hH_pi0 j]; exact hy₀_root α j)
      (by rw [hH_pi0]; exact hy₀_jac α)
  -- Pick a prime ideal `q ⊂ Ahat` disjoint from `ιA(A \ {0})`:
  let S : Submonoid Ahat := (nonZeroDivisors A).map ιA.toMonoidHom
  have h0_notMem_S : (0 : Ahat) ∉ S := by
    rintro ⟨a, ha, ha0⟩
    have ha_eq0 : a = 0 := hιA_inj (by simpa using ha0)
    rw [ha_eq0] at ha
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) rfl
  have : Nontrivial (Localization S) := ⟨⟨1, 0, fun h10 ↦ by
    have h10' : algebraMap Ahat (Localization S) 1 = algebraMap Ahat (Localization S) 0 := by
      simpa using h10
    obtain ⟨⟨s, hs⟩, hseq⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h10'
    rw [mul_one, mul_zero] at hseq
    exact h0_notMem_S (hseq ▸ hs)⟩⟩
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (Localization S)
  let q : Ideal Ahat := Ideal.comap (algebraMap Ahat (Localization S)) M₀
  have : q.IsPrime := hM₀.isPrime.comap _
  have hq_ne_top : q ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have hq_disj : ∀ a : A, ιA a ∈ q → a = 0 := by
    intro a ha
    by_contra hne
    have haS : ιA a ∈ S := ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
    have hunit : IsUnit (algebraMap Ahat (Localization S) (ιA a)) :=
      IsLocalization.map_units (Localization S) ⟨ιA a, haS⟩
    exact hM₀.ne_top (Ideal.eq_top_of_isUnit_mem M₀ ha hunit)
  have hq_pi : ∀ x : Ahat, π₀ (Quotient.out (AdicCompletion.evalₐ mIdeal 1 x)) ≠ 0 → x ∉ q := by
    intro x hx hmem
    exact hq_ne_top
      (Ideal.eq_top_of_isUnit_mem q hmem (adicCompletion_isUnit_of_pi_ne_zero π₀ x hx))
  -- Build the composite field `L` over `FractionRing A`:
  let Rq : Type u := Ahat ⧸ q
  have : IsDomain Rq := Ideal.Quotient.isDomain q
  let F : Type u := FractionRing Rq
  let K₀ : Type u := FractionRing A
  let E : Type u := FractionRing (MvPolynomial (PencilParam m r) K)
  let toRq : A →+* Rq := (Ideal.Quotient.mk q).comp ιA
  have htoRq_inj : Function.Injective toRq := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hq_disj a ((Ideal.Quotient.eq_zero_iff_mem).mp ha)
  let toF : A →+* F := (algebraMap Rq F).comp toRq
  have htoF_inj : Function.Injective toF :=
    (IsFractionRing.injective Rq F).comp htoRq_inj
  let toE : A →+* E := (algebraMap (MvPolynomial (PencilParam m r) K) E).comp ιDet.toRingHom
  have htoE_inj : Function.Injective toE :=
    (IsFractionRing.injective _ E).comp hιDet_inj
  let fK0F : K₀ →+* F := IsFractionRing.lift htoF_inj
  let fK0E : K₀ →+* E := IsFractionRing.lift htoE_inj
  let algE : Algebra K₀ E := fK0E.toAlgebra
  let algF : Algebra K₀ F := fK0F.toAlgebra
  obtain ⟨L, _, φE, φF, hφEF⟩ := exists_composite_field (K₀ := K₀) (E := E) (F := F)
  let ψHat : Ahat →+* L := φF.comp ((algebraMap Rq F).comp (Ideal.Quotient.mk q))
  let ψPoly : MvPolynomial (PencilParam m r) K →+* L :=
    φE.comp (algebraMap (MvPolynomial (PencilParam m r) K) E)
  have hcommA : ψHat.comp ιA = ψPoly.comp ιDet.toRingHom := by
    refine RingHom.ext fun a ↦ ?_
    change φF (toF a) = φE (toE a)
    have hF : toF a = fK0F (algebraMap A K₀ a) := (IsFractionRing.lift_algebraMap htoF_inj a).symm
    have hE : toE a = fK0E (algebraMap A K₀ a) := (IsFractionRing.lift_algebraMap htoE_inj a).symm
    rw [hF, hE]
    exact (RingHom.congr_fun hφEF (algebraMap A K₀ a)).symm
  have hψK_inj : Function.Injective (ψHat.comp (ιA.comp (algebraMap K A))) :=
    RingHom.injective _
  have : CharZero L := by
    refine ⟨fun a b hab ↦ ?_⟩
    apply Nat.cast_injective (R := K)
    apply hψK_inj
    simpa only [map_natCast] using hab
  have hm1 : 1 ≤ m := by omega
  let P_mL : AffineMatrixPencil L m r := (genericPencil K m r sym).map ψPoly
  let B_L : AffineMatrixPencil L (m - 1) r := P_mL.sliceLastOne hm1
  have hB_sym : sym = true → B_L.IsSymmetric := by
    intro hs
    subst hs
    exact P_mL.isSymmetric_sliceLastOne hm1
      (AffineMatrixPencil.isSymmetric_map ψPoly (genericPencil_isSymmetric K m r))
  have hB_poly : B_L.evalPoly = MvPolynomial.map (ψHat.comp ιA) G_slice := by
    dsimp only [B_L, P_mL, G_slice]
    rw [AffineMatrixPencil.evalPoly_sliceLastOne, AffineMatrixPencil.evalPoly_map, ← hG_det,
      MvPolynomial.map_map, ← hcommA, sliceLastOneHom_map]
  let c_L : Fin (m - 2) → L := fun t ↦ ψHat (ιA (cA t))
  let y_L : Fin K_pts → Fin (m - 1) → L := fun α ↦ ψHat ∘ yHat α
  have hψHat_nz : ∀ x : Ahat, π₀ (Quotient.out (AdicCompletion.evalₐ mIdeal 1 x)) ≠ 0 →
      ψHat x ≠ 0 := by
    intro x hx h0
    have hF0 : (algebraMap Rq F (Ideal.Quotient.mk q x)) = 0 :=
      (RingHom.injective φF) (h0.trans (map_zero φF).symm)
    have hRq0 : Ideal.Quotient.mk q x = 0 :=
      (IsFractionRing.injective Rq F) (hF0.trans (map_zero _).symm)
    exact hq_pi x hx (Ideal.Quotient.eq_zero_iff_mem.mp hRq0)
  have hπ_out_mk : ∀ a : A, π₀ (Quotient.out (Ideal.Quotient.mk (mIdeal ^ 1) a)) = π₀ a := by
    intro a
    have hmem : Quotient.out (Ideal.Quotient.mk (mIdeal ^ 1) a) - a ∈ mIdeal ^ 1 :=
      Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)
    have hmem' : Quotient.out (Ideal.Quotient.mk (mIdeal ^ 1) a) - a ∈ mIdeal :=
      Ideal.pow_le_self (by omega) hmem
    exact sub_eq_zero.mp (by simpa [mIdeal] using hmem')
  have hπ_eval_poly : ∀ (α : Fin K_pts) (P : MvPolynomial (Fin (m - 1)) A),
      π₀ (Quotient.out (AdicCompletion.evalₐ mIdeal 1
        (MvPolynomial.eval (yHat α) (MvPolynomial.map ιA P)))) =
      MvPolynomial.eval (y₀ α) (MvPolynomial.map π₀.toRingHom P) := by
    intro α P
    have h1 : AdicCompletion.evalₐ mIdeal 1
        (MvPolynomial.eval (yHat α) (MvPolynomial.map ιA P)) =
        Ideal.Quotient.mk (mIdeal ^ 1) (MvPolynomial.eval (fun i ↦ algebraMap K A (y₀ α i)) P) := by
      change (AdicCompletion.evalₐ mIdeal 1).toRingHom
        (MvPolynomial.eval (yHat α) (MvPolynomial.map ιA P)) = _
      rw [ringHom_eval_mvPoly (AdicCompletion.evalₐ mIdeal 1).toRingHom (yHat α),
        MvPolynomial.map_map]
      have hcomp1 : (AdicCompletion.evalₐ mIdeal 1).toRingHom.comp ιA =
          Ideal.Quotient.mk (mIdeal ^ 1) :=
        RingHom.ext fun a ↦ AdicCompletion.evalₐ_of mIdeal 1 a
      have hcomp2 : (AdicCompletion.evalₐ mIdeal 1).toRingHom ∘ yHat α =
          Ideal.Quotient.mk (mIdeal ^ 1) ∘ (fun i ↦ algebraMap K A (y₀ α i)) := by
        funext i; exact (hyHat α).1 i
      rw [hcomp1, hcomp2, ← ringHom_eval_mvPoly (Ideal.Quotient.mk (mIdeal ^ 1))]
    rw [h1, hπ_out_mk]
    change π₀.toRingHom (MvPolynomial.eval (fun i ↦ algebraMap K A (y₀ α i)) P) = _
    rw [ringHom_eval_mvPoly π₀.toRingHom]
    have hcomp : π₀.toRingHom ∘ (fun i ↦ algebraMap K A (y₀ α i)) = y₀ α := by
      funext i; change π₀ (algebraMap K A (y₀ α i)) = y₀ α i; simp
    rw [hcomp]
  have hH_L : ∀ j : Fin (m - 1),
      MvPolynomial.map (ψHat.comp ιA) (H_A j) = critFlagSys hm B_L.evalPoly c_L j := by
    intro j
    dsimp only [H_A, c_L]
    unfold critFlagSys
    split_ifs with hj
    · rw [map_sub, map_mul, MvPolynomial.map_C, ← MvPolynomial.pderiv_map,
        ← MvPolynomial.pderiv_map, hB_poly]
      rfl
    · exact hB_poly.symm
  refine ⟨L, inferInstance, inferInstance, B_L, c_L, y_L, hB_sym, ?_, ?_, ?_, ?_⟩
  · intro α₁ α₂ heq
    by_contra hne
    have hy_ne : y₀ α₁ ≠ y₀ α₂ := fun h ↦ hne (hy₀_inj h)
    obtain ⟨i, hi⟩ : ∃ i, y₀ α₁ i ≠ y₀ α₂ i := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    have hdiff0 : ψHat (yHat α₁ i - yHat α₂ i) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrFun heq i
    apply hψHat_nz (yHat α₁ i - yHat α₂ i) _ hdiff0
    have h1 : AdicCompletion.evalₐ mIdeal 1 (yHat α₁ i - yHat α₂ i) =
        Ideal.Quotient.mk (mIdeal ^ 1) (algebraMap K A (y₀ α₁ i - y₀ α₂ i)) := by
      rw [map_sub, (hyHat α₁).1 i, (hyHat α₂).1 i, ← map_sub, ← map_sub]
    rw [h1, hπ_out_mk]
    simpa using sub_ne_zero.mpr hi
  · intro α j
    change MvPolynomial.eval (ψHat ∘ yHat α) (critFlagSys hm B_L.evalPoly c_L j) = 0
    rw [← hH_L j, ← MvPolynomial.map_map, ← ringHom_eval_mvPoly ψHat (yHat α), (hyHat α).2 j,
      map_zero]
  · intro α
    change MvPolynomial.eval (ψHat ∘ yHat α)
      (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B_L.evalPoly) ≠ 0
    rw [hB_poly, MvPolynomial.pderiv_map, ← MvPolynomial.map_map,
      ← ringHom_eval_mvPoly ψHat (yHat α)]
    apply hψHat_nz
    rw [hπ_eval_poly α, ← MvPolynomial.pderiv_map, sliceLastOneHom_map, hG_pi0]
    exact hy₀_pderiv α
  · intro α
    let J_hat : Matrix (Fin (m - 1)) (Fin (m - 1)) Ahat :=
      polyJacobian (fun j ↦ MvPolynomial.map ιA (H_A j)) (yHat α)
    have hJ_L : polyJacobian (critFlagSys hm B_L.evalPoly c_L) (y_L α) = ψHat.mapMatrix J_hat := by
      refine Matrix.ext fun j i ↦ ?_
      change MvPolynomial.eval (ψHat ∘ yHat α)
          (MvPolynomial.pderiv i (critFlagSys hm B_L.evalPoly c_L j)) =
        ψHat (MvPolynomial.eval (yHat α) (MvPolynomial.pderiv i (MvPolynomial.map ιA (H_A j))))
      rw [← hH_L j, MvPolynomial.pderiv_map, ← MvPolynomial.map_map, MvPolynomial.pderiv_map,
        ringHom_eval_mvPoly ψHat (yHat α)]
    rw [hJ_L, ← RingHom.map_det]
    apply hψHat_nz
    have hdet_eval : AdicCompletion.evalₐ mIdeal 1 J_hat.det =
        Ideal.Quotient.mk (mIdeal ^ 1)
          (polyJacobian H_A (fun i ↦ algebraMap K A (y₀ α i))).det := by
      change (AdicCompletion.evalₐ mIdeal 1).toRingHom J_hat.det = _
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      refine Matrix.ext fun j i ↦ ?_
      change (AdicCompletion.evalₐ mIdeal 1).toRingHom
        (MvPolynomial.eval (yHat α) (MvPolynomial.pderiv i (MvPolynomial.map ιA (H_A j)))) =
        Ideal.Quotient.mk (mIdeal ^ 1)
          (MvPolynomial.eval (fun l ↦ algebraMap K A (y₀ α l)) (MvPolynomial.pderiv i (H_A j)))
      rw [MvPolynomial.pderiv_map, ringHom_eval_mvPoly (AdicCompletion.evalₐ mIdeal 1).toRingHom,
        MvPolynomial.map_map]
      have hcomp1 : (AdicCompletion.evalₐ mIdeal 1).toRingHom.comp ιA =
          Ideal.Quotient.mk (mIdeal ^ 1) :=
        RingHom.ext fun a ↦ AdicCompletion.evalₐ_of mIdeal 1 a
      have hcomp2 : (AdicCompletion.evalₐ mIdeal 1).toRingHom ∘ yHat α =
          Ideal.Quotient.mk (mIdeal ^ 1) ∘ (fun l ↦ algebraMap K A (y₀ α l)) := by
        funext l; exact (hyHat α).1 l
      rw [hcomp1, hcomp2, ← ringHom_eval_mvPoly (Ideal.Quotient.mk (mIdeal ^ 1))]
    rw [hdet_eval, hπ_out_mk]
    change π₀.toRingHom (polyJacobian H_A (fun i ↦ algebraMap K A (y₀ α i))).det ≠ 0
    rw [RingHom.map_det]
    have hmat0 : π₀.toRingHom.mapMatrix (polyJacobian H_A (fun i ↦ algebraMap K A (y₀ α i))) =
        polyJacobian (critFlagSys hm (sliceLastOneHom K m f) c₀) (y₀ α) := by
      refine Matrix.ext fun j i ↦ ?_
      change π₀.toRingHom (MvPolynomial.eval (fun l ↦ algebraMap K A (y₀ α l))
        (MvPolynomial.pderiv i (H_A j))) =
        MvPolynomial.eval (y₀ α)
          (MvPolynomial.pderiv i (critFlagSys hm (sliceLastOneHom K m f) c₀ j))
      rw [ringHom_eval_mvPoly π₀.toRingHom]
      have hcomp : π₀.toRingHom ∘ (fun l ↦ algebraMap K A (y₀ α l)) = y₀ α := by
        funext l; change π₀ (algebraMap K A (y₀ α l)) = y₀ α l; simp
      rw [hcomp, ← MvPolynomial.pderiv_map, congrFun hH_pi0 j]
    rw [hmat0]
    exact hy₀_jac α

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
