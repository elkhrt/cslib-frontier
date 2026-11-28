/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiagClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Read-once oblivious algebraic branching programs, duality, and de-bordering

This module formalizes read-once oblivious algebraic branching programs (`ROABP`), any-order
ROABPs (`HasARO`), their border closure (`HasBorderARO`), the truncated-exponential duality
decomposition of powers of affine linear forms into sums of variable-separated univariate
products, and full de-bordering of any-order ROABPs via prefix-suffix Hankel matrices:

* `ROABP`, `ROABP.maxLayerDeg`, `ROABP.evalPoly`, `HasARO`, and `HasBorderARO` define the
  algebraic branching program model and its exact and border complexity classes.
* `prod_vars_hasARO_width1` witnesses that the multilinear product `∏ i, X_i` has width-`1`,
  degree-`1` any-order ROABP complexity.
* `truncExpPoly` and `affine_pow_duality_decomp` decompose `(L.evalPoly) ^ d` over any
  characteristic-zero field as an `F`-linear combination of `(n + 1) * d + 1` variable-separated
  univariate products of individual degree at most `d`.
* `hankelCutMatrix` and `hasBorderARO_iff_hasARO` prove that border any-order ROABP complexity
  collapses completely to exact any-order ROABP complexity over every field (`HasBorderARO ↔
  HasARO`).

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.ROABP`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.HasARO`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.HasBorderARO`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.truncExpPoly`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.hankelCutMatrix`

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.prod_vars_hasARO_width1`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.affine_pow_duality_decomp`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.hasBorderARO_iff_hasARO`
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

open scoped Matrix

/-! ## 1. Read-Once Oblivious Algebraic Branching Programs (`ROABP` / `ARO`) -/

/-- Read-once oblivious algebraic branching program (`ROABP`) of width `w` on `n` variables:
`n` layers of `w × w` univariate polynomial transition matrices together with boundary vectors. -/
structure ROABP (R : Type*) [Semiring R] (n w : ℕ) : Type _ where
  /-- Source boundary vector. -/
  srcVec : Fin w → R
  /-- Layer transition matrices of univariate polynomials. -/
  layer : Fin n → Matrix (Fin w) (Fin w) (Polynomial R)
  /-- Sink boundary vector. -/
  sinkVec : Fin w → R

/-- Maximum univariate polynomial degree across all `n * w * w` edge labels of `B : ROABP R n w`. -/
def ROABP.maxLayerDeg {R : Type*} [Semiring R] {n w : ℕ} (B : ROABP R n w) : ℕ :=
  Finset.univ.sup fun i : Fin n =>
    Finset.univ.sup fun a : Fin w =>
      Finset.univ.sup fun b : Fin w => ((B.layer i) a b).natDegree

/-- Formal polynomial computed by `B : ROABP R n w` in variable order
`perm : Equiv.Perm (Fin n)`. -/
noncomputable def ROABP.evalPoly {R : Type*} [CommSemiring R] {n w : ℕ}
    (perm : Equiv.Perm (Fin n)) (B : ROABP R n w) : MvPolynomial (Fin n) R :=
  let M_prod : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R) :=
    (List.ofFn fun i : Fin n =>
      Matrix.of fun a b : Fin w =>
        Polynomial.aeval (MvPolynomial.X (perm i)) ((B.layer i) a b)).prod
  ∑ a : Fin w, ∑ b : Fin w,
    MvPolynomial.C (B.srcVec a) * M_prod a b * MvPolynomial.C (B.sinkVec b)

/-- Any-order ROABP predicate: in every variable order `perm`, `f` is computed by a width-`w`,
degree-`≤ d` `ROABP`. -/
def HasARO (F : Type*) [CommSemiring F] (n w d : ℕ) (f : MvPolynomial (Fin n) F) : Prop :=
  ∀ perm : Equiv.Perm (Fin n),
    ∃ B : ROABP F n w, B.maxLayerDeg ≤ d ∧ B.evalPoly perm = f

/-- Border any-order ROABP predicate: in every variable order `perm`, `f` is `ε`-approximated by
a width-`w`, degree-`≤ d` `ROABP` over `F[ε]`. -/
def HasBorderARO (F : Type*) [CommSemiring F] (n w d : ℕ) (f : MvPolynomial (Fin n) F) : Prop :=
  ∀ perm : Equiv.Perm (Fin n),
    ∃ (M : ℕ) (B : ROABP (Polynomial F) n w),
      B.maxLayerDeg ≤ d ∧ BorderApproximatesAt (B.evalPoly perm) f M

/-- The pure multilinear monomial `∏ i : Fin n, X_i` has width-`1`, degree-`1` any-order ROABP
complexity (`HasARO F n 1 1`). -/
theorem prod_vars_hasARO_width1 (F : Type*) [CommSemiring F] (n : ℕ) :
    HasARO F n 1 1 (∏ i : Fin n, MvPolynomial.X i) := by
  intro perm
  let B : ROABP F n 1 :=
    { srcVec := fun _ => 1
      layer := fun _ => Matrix.of fun _ _ => Polynomial.X
      sinkVec := fun _ => 1 }
  refine ⟨B, ?_, ?_⟩
  · unfold ROABP.maxLayerDeg
    rw [Finset.sup_le_iff]; intro _ _
    rw [Finset.sup_le_iff]; intro _ _
    rw [Finset.sup_le_iff]; intro _ _
    dsimp [B]
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_X, ite_eq_right (by omega)]
  · unfold ROABP.evalPoly
    dsimp only [B]
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [map_one, one_mul, mul_one, Matrix.of_apply, Polynomial.aeval_X]
    have h1x1 : ∀ {m : ℕ} (g : Fin m → MvPolynomial (Fin n) F),
        ((List.ofFn fun i : Fin m => Matrix.of fun (_ _ : Fin 1) => g i).prod) 0 0 =
          ∏ i : Fin m, g i := by
      intro m
      induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, ih (fun i => g i.succ), Fin.prod_univ_succ]
    rw [h1x1]
    exact Equiv.prod_comp perm (fun i => MvPolynomial.X i)

/-! ## 2. Truncated-Exponential Duality Decomposition -/

/-- Truncated exponential polynomial `E_d(T) = ∑_{m = 0}^d (m!⁻¹) * T^m`. -/
noncomputable def truncExpPoly (F : Type*) [Field F] (d : ℕ) : Polynomial F :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C ((m.factorial : F)⁻¹) * Polynomial.X ^ m

/-- **Duality Decomposition for Powers of Affine Forms**:
Over any characteristic-zero field `F`, for any `n`-variate affine form `L : AffineForm F n` and
exponent `d : ℕ`, `L.evalPoly ^ d` equals an `F`-linear combination of `(n + 1) * d + 1`
variable-separated univariate products `∏_{i < n} f_{j, i}(X_i)` with `(f_{j, i}).natDegree ≤ d`. -/
theorem affine_pow_duality_decomp {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (L : AffineForm F n) (d : ℕ) :
    ∃ (c : Fin ((n + 1) * d + 1) → F)
      (uni : Fin ((n + 1) * d + 1) → Fin n → Polynomial F),
      (∀ j i, (uni j i).natDegree ≤ d) ∧
      L.evalPoly ^ d =
        ∑ j : Fin ((n + 1) * d + 1),
          c j • ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (uni j i) := by
  let edEval : MvPolynomial (Fin n) F → Polynomial (MvPolynomial (Fin n) F) := fun u =>
    ∑ m ∈ Finset.range (d + 1),
      Polynomial.C (((m.factorial : F)⁻¹) • (u ^ m)) * Polynomial.X ^ m
  have hed_deg : ∀ u, (edEval u).natDegree ≤ d := by
    intro u
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    exact hm_le
  have hed_coeff : ∀ u k, k ≤ d →
      (edEval u).coeff k = ((k.factorial : F)⁻¹) • (u ^ k) := by
    intro u k hk
    dsimp only [edEval]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; exact ite_eq_right hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  have hed_mul : ∀ (P : Polynomial (MvPolynomial (Fin n) F)) (u v : MvPolynomial (Fin n) F),
      (∀ k ≤ d, P.coeff k = ((k.factorial : F)⁻¹) • (u ^ k)) →
      ∀ k ≤ d, (P * edEval v).coeff k = ((k.factorial : F)⁻¹) • ((u + v) ^ k) := by
    intro P u v hP k hk
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterms : ∀ i ∈ Finset.range (k + 1),
        P.coeff i * (edEval v).coeff (k - i) =
          (((k.factorial : F)⁻¹ * (k.choose i : F))) • (u ^ i * v ^ (k - i)) := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hP i (le_trans hi_le hk), hed_coeff v (k - i) (by omega)]
      rw [Algebra.smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hch_eq : (k.choose i : F) * (i.factorial : F) * ((k - i).factorial : F) =
          (k.factorial : F) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
      have hfac_i : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfac_ki : ((k - i).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_k : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ (mul_ne_zero hfac_k (mul_ne_zero hfac_i hfac_ki))
      calc
        (k.factorial : F) * ((i.factorial : F) * ((k - i).factorial : F)) *
            ((i.factorial : F)⁻¹ * ((k - i).factorial : F)⁻¹)
          = (k.factorial : F) * ((i.factorial : F) * (i.factorial : F)⁻¹) *
              (((k - i).factorial : F) * ((k - i).factorial : F)⁻¹) := by ring
        _ = (k.factorial : F) := by rw [mul_inv_cancel₀ hfac_i, mul_inv_cancel₀ hfac_ki]; ring
        _ = (k.choose i : F) * (i.factorial : F) * ((k - i).factorial : F) := hch_eq.symm
        _ = ((k.factorial : F) * (k.factorial : F)⁻¹) * (k.choose i : F) *
              ((i.factorial : F) * ((k - i).factorial : F)) := by rw [mul_inv_cancel₀ hfac_k]; ring
        _ = (k.factorial : F) * ((i.factorial : F) * ((k - i).factorial : F)) *
              ((k.factorial : F)⁻¹ * (k.choose i : F)) := by ring
    rw [Finset.sum_congr rfl hterms]
    simp_rw [← smul_smul, ← Finset.smul_sum]
    congr 1
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_natCast]
    ring
  let G_poly : Polynomial (MvPolynomial (Fin n) F) :=
    edEval (MvPolynomial.C L.constCoeff) *
      ∏ i : Fin n, edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)
  have hG_coeff : ∀ k ≤ d, G_poly.coeff k = ((k.factorial : F)⁻¹) • (L.evalPoly ^ k) := by
    have hprod_ind : ∀ (S : Finset (Fin n)),
        ∀ k ≤ d,
          (edEval (MvPolynomial.C L.constCoeff) *
            ∏ i ∈ S, edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)).coeff k =
          ((k.factorial : F)⁻¹) •
            ((MvPolynomial.C L.constCoeff +
              ∑ i ∈ S, MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i) ^ k) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro k hk; simp [hed_coeff _ k hk]
      | @insert a S ha ih =>
        intro k hk
        rw [Finset.prod_insert ha, ← mul_assoc]
        rw [show edEval (MvPolynomial.C L.constCoeff) *
              edEval (MvPolynomial.C (L.linCoeff a) * MvPolynomial.X a) *
              (∏ i ∈ S, edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)) =
            (edEval (MvPolynomial.C L.constCoeff) *
              ∏ i ∈ S, edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)) *
              edEval (MvPolynomial.C (L.linCoeff a) * MvPolynomial.X a) by ring]
        rw [hed_mul _ _ _ ih k hk, Finset.sum_insert ha]
        congr 2; ring
    intro k hk
    simpa [G_poly, AffineForm.evalPoly] using hprod_ind Finset.univ k hk
  have hG_deg : G_poly.natDegree ≤ (n + 1) * d := by
    dsimp only [G_poly]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hprod_deg : ∀ (S : Finset (Fin n)),
        (∏ i ∈ S, edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)).natDegree ≤
          S.card * d := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
        exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hed_deg _) ih)
    have h1 := hed_deg (MvPolynomial.C L.constCoeff)
    have h2 := hprod_deg Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [Nat.succ_mul, add_comm]
    omega
  let N_duality := (n + 1) * d
  let c0_eval : Fin (N_duality + 1) → F := fun j =>
    ∑ m ∈ Finset.range (d + 1),
      (m.factorial : F)⁻¹ * L.constCoeff ^ m * (j.val : F) ^ m
  let uni : Fin (N_duality + 1) → Fin n → Polynomial F := fun j i =>
    ∑ m ∈ Finset.range (d + 1),
      Polynomial.C ((m.factorial : F)⁻¹ * L.linCoeff i ^ m * (j.val : F) ^ m) * Polynomial.X ^ m
  let c_wt : Fin (N_duality + 1) → F := fun j =>
    (d.factorial : F) * (lagrangeBasis F N_duality j).coeff d * c0_eval j
  refine ⟨c_wt, uni, ?_, ?_⟩
  · intro j i
    dsimp only [uni]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
    exact hm_le
  · have hev_G : ∀ j : Fin (N_duality + 1),
        G_poly.eval (MvPolynomial.C (j.val : F)) =
          c0_eval j • ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (uni j i) := by
      intro j
      dsimp only [G_poly]
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hev_c0 : (edEval (MvPolynomial.C L.constCoeff)).eval (MvPolynomial.C (j.val : F)) =
          MvPolynomial.C (c0_eval j) := by
        dsimp only [edEval, c0_eval]
        rw [Polynomial.eval_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Algebra.smul_def]
        have halg : ∀ x : F, algebraMap F (MvPolynomial (Fin n) F) x = MvPolynomial.C x :=
          fun _ => rfl
        rw [halg, ← map_pow, ← map_pow, MvPolynomial.C_mul, MvPolynomial.C_mul]
      have hev_xi : ∀ i : Fin n,
          (edEval (MvPolynomial.C (L.linCoeff i) * MvPolynomial.X i)).eval
              (MvPolynomial.C (j.val : F)) =
            Polynomial.aeval (MvPolynomial.X i) (uni j i) := by
        intro i
        dsimp only [edEval, uni]
        rw [Polynomial.eval_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def, mul_pow]
        have halg : ∀ x : F, algebraMap F (MvPolynomial (Fin n) F) x = MvPolynomial.C x :=
          fun _ => rfl
        simp only [halg, ← map_pow]
        ring
      rw [hev_c0, Finset.prod_congr rfl fun i _ => hev_xi i]
      rw [Algebra.smul_def]
      rfl
    have hLagG : G_poly.coeff d =
        ∑ j : Fin (N_duality + 1),
          ((lagrangeBasis F N_duality j).coeff d) • G_poly.eval (MvPolynomial.C (j.val : F)) := by
      have hG_expand : G_poly =
          ∑ m ∈ Finset.range (N_duality + 1),
            Polynomial.C (G_poly.coeff m) * Polynomial.X ^ m := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro k
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k ≤ N_duality
        · rw [Finset.sum_eq_single k]
          · simp
          · intro m _ hne; exact ite_eq_right hne.symm
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        · rw [Finset.sum_eq_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt hG_deg (Nat.lt_of_not_le hk))
          · intro m hm
            have hle : m ≤ N_duality := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact ite_eq_right (by omega)
      have hev_m : ∀ j : Fin (N_duality + 1),
          G_poly.eval (MvPolynomial.C (j.val : F)) =
            ∑ m ∈ Finset.range (N_duality + 1), ((j.val : F) ^ m) • G_poly.coeff m := by
        intro j
        conv_lhs => rw [hG_expand]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          ← map_pow, Algebra.smul_def]
        have halg : ∀ x : F, algebraMap F (MvPolynomial (Fin n) F) x = MvPolynomial.C x :=
          fun _ => rfl
        rw [halg, mul_comm]
      simp_rw [hev_m, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.range (N_duality + 1),
          (∑ j : Fin (N_duality + 1),
            ((lagrangeBasis F N_duality j).coeff d) • (((j.val : F) ^ m) • G_poly.coeff m)) =
          if m = d then G_poly.coeff d else 0 := by
        intro m hm
        have hm_le : m ≤ N_duality := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp_rw [smul_smul, mul_comm ((lagrangeBasis F N_duality _).coeff d), ← Finset.sum_smul,
          lagrange_coeff_orthogonality F hm_le d]
        by_cases hmd : m = d
        · subst hmd; simp
        · simp [hmd]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (N_duality + 1)) d]
      have hd_le : d ≤ N_duality := by
        dsimp [N_duality]; exact Nat.le_mul_of_pos_left d (Nat.succ_pos n)
      rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le))]
    have hGd := hG_coeff d le_rfl
    rw [hLagG] at hGd
    have hfac_ne : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hmul := congrArg (fun x => (d.factorial : F) • x) hGd.symm
    rw [smul_inv_smul₀ hfac_ne, Finset.smul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hev_G j, smul_smul, smul_smul]

/-! ## 3. Hankel Matrix Characterization and De-Bordering of Any-Order ROABPs -/

/-- Prefix-suffix Hankel (communication) matrix of `f` at cut `k ≤ n` in variable order `perm`
with individual degree cap `d`. -/
noncomputable def hankelCutMatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (perm : Equiv.Perm (Fin n)) (d : ℕ) (k : Fin (n + 1))
    (f : MvPolynomial (Fin n) R) :
    Matrix (Fin k.val → Fin (d + 1)) ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) R :=
  Matrix.of fun pref suff =>
    let expFn : Fin n → ℕ := fun u =>
      let idx := perm.symm u
      if hlt : idx.val < k.val then (pref ⟨idx.val, hlt⟩).val
      else (suff ⟨idx, Nat.le_of_not_lt hlt⟩).val
    f.coeff (Finsupp.equivFunOnFinite.symm expFn)

/-- **Full De-Bordering of Any-Order ROABPs**:
Over every field `F`, border any-order ROABP complexity equals exact any-order ROABP complexity:
`HasBorderARO F n w d f ↔ HasARO F n w d f`. The proof factors each prefix-suffix Hankel matrix
of the approximating ROABP through `Fin w`, shows all `(w + 1) × (w + 1)` Hankel minors of `f`
vanish by taking the leading `ε`-term, and reconstructs an exact width-`w`, degree-`≤ d` ROABP
from the row spaces of the cut matrices. -/
theorem hasBorderARO_iff_hasARO {F : Type*} [Field F] {n w d : ℕ}
    (f : MvPolynomial (Fin n) F) :
    HasBorderARO F n w d f ↔ HasARO F n w d f := by
  classical
  constructor
  · intro hBorder perm
    rcases hBorder perm with ⟨M, B, hBdeg, hApprox⟩
    have hf_eps : epsCoeff M (B.evalPoly perm) = f :=
      ((borderApproximatesAt_iff_epsCoeff (B.evalPoly perm) f M).mp hApprox).2
    have hf_van : ∀ j < M, epsCoeff j (B.evalPoly perm) = 0 :=
      ((borderApproximatesAt_iff_epsCoeff (B.evalPoly perm) f M).mp hApprox).1
    let f_ord : MvPolynomial (Fin n) F := MvPolynomial.rename perm.symm f
    let B_id : ROABP (Polynomial F) n w := B
    have hBid_eq : MvPolynomial.rename perm.symm (B.evalPoly perm) =
        B_id.evalPoly (Equiv.refl (Fin n)) := by
      let P_list := List.ofFn fun i : Fin n =>
        Matrix.of fun x y : Fin w =>
          Polynomial.aeval (MvPolynomial.X (perm i) : MvPolynomial (Fin n) (Polynomial F))
            ((B.layer i) x y)
      let Q_list := List.ofFn fun i : Fin n =>
        Matrix.of fun x y : Fin w =>
          Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial F))
            ((B.layer i) x y)
      have hmap_prod :
          ∀ (L : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (Polynomial F)))),
          L.prod.map (MvPolynomial.rename perm.symm).toRingHom =
            (L.map fun M => M.map (MvPolynomial.rename perm.symm).toRingHom).prod := by
        intro L
        induction L with
        | nil =>
          refine Matrix.ext fun x y => ?_
          simp only [List.prod_nil, List.map_nil, Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        | cons M_hd tl ih =>
          rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
          refine Matrix.ext fun x y => ?_
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      have hlist_eq :
          P_list.map (fun M => M.map (MvPolynomial.rename perm.symm).toRingHom) = Q_list := by
        dsimp only [P_list, Q_list]
        rw [List.map_ofFn, Function.comp_def]
        congr 1; funext i
        refine Matrix.ext fun x y => ?_
        simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.of_apply]
        induction ((B.layer i) x y) using Polynomial.induction_on' with
        | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
        | monomial m c =>
          simp [Polynomial.aeval_monomial]
      have hprod_entry : ∀ a b : Fin w,
          MvPolynomial.rename perm.symm (P_list.prod a b) = Q_list.prod a b := by
        intro a b
        have hentry := congrArg (fun M => M a b) (hmap_prod P_list)
        rw [hlist_eq] at hentry
        exact hentry
      unfold ROABP.evalPoly
      simp only [map_sum, map_mul, MvPolynomial.rename_C]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      change MvPolynomial.C (B.srcVec a) * MvPolynomial.rename perm.symm (P_list.prod a b) *
          MvPolynomial.C (B.sinkVec b) =
        MvPolynomial.C (B_id.srcVec a) * Q_list.prod a b * MvPolynomial.C (B_id.sinkVec b)
      rw [hprod_entry a b]
    have heps_rename : ∀ (e : Equiv.Perm (Fin n)) (j : ℕ)
        (Q : MvPolynomial (Fin n) (Polynomial F)),
        epsCoeff j (MvPolynomial.rename e Q) = MvPolynomial.rename e (epsCoeff j Q) := by
      intro e j Q
      have hepsC : ∀ q : Polynomial F,
          epsCoeff j (MvPolynomial.C q : MvPolynomial (Fin n) (Polynomial F)) =
            MvPolynomial.C (q.coeff j) := by
        intro q; ext1 α
        rw [coeff_epsCoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
        split_ifs <;> simp
      have hepsX : ∀ (R_p : MvPolynomial (Fin n) (Polynomial F)) (v : Fin n),
          epsCoeff j (R_p * MvPolynomial.X v) = epsCoeff j R_p * MvPolynomial.X v := by
        intro R_p v; ext1 α
        rw [coeff_epsCoeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
          Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [coeff_epsCoeff, MvPolynomial.X, MvPolynomial.coeff_monomial]
        split_ifs <;> simp
      induction Q using MvPolynomial.induction_on with
      | C p =>
        rw [MvPolynomial.rename_C, hepsC, MvPolynomial.rename_C]
      | add p q ihp ihq =>
        rw [map_add, epsCoeff_add, ihp, ihq, epsCoeff_add, map_add]
      | mul_X p u ihp =>
        rw [map_mul (MvPolynomial.rename e), MvPolynomial.rename_X, hepsX, ihp,
          hepsX, map_mul (MvPolynomial.rename e), MvPolynomial.rename_X]
    have hford_eps : epsCoeff M (B_id.evalPoly (Equiv.refl (Fin n))) = f_ord := by
      dsimp only [f_ord, B_id]
      rw [← hBid_eq, heps_rename, hf_eps]
    have hford_van : ∀ j < M, epsCoeff j (B_id.evalPoly (Equiv.refl (Fin n))) = 0 := by
      intro j hj
      dsimp only [B_id]
      rw [← hBid_eq, heps_rename, hf_van j hj, map_zero]
    have hofFn_finRange : ∀ {α_t : Type _} (g : Fin n → α_t),
        List.ofFn g = (List.finRange n).map g :=
      fun g => List.ext_getElem (by simp) (fun _ _ _ => by simp)
    have hIndDeg : ∀ α ∈ f_ord.support, ∀ i : Fin n, α i ≤ d := by
      have hLayerDeg : ∀ (i : Fin n) (a b : Fin w), ((B.layer i) a b).natDegree ≤ d := by
        intro i a b
        have h1 : ((B.layer i) a b).natDegree ≤
            Finset.univ.sup fun b' : Fin w => ((B.layer i) a b').natDegree :=
          Finset.le_sup (f := fun b' : Fin w => ((B.layer i) a b').natDegree) (Finset.mem_univ b)
        have h2 : (Finset.univ.sup fun b' : Fin w => ((B.layer i) a b').natDegree) ≤
            Finset.univ.sup fun a' : Fin w =>
              Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree :=
          Finset.le_sup
            (f := fun a' : Fin w =>
              Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree)
            (Finset.mem_univ a)
        have h3 : (Finset.univ.sup fun a' : Fin w =>
              Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree) ≤
            B.maxLayerDeg :=
          Finset.le_sup
            (f := fun i' : Fin n => Finset.univ.sup fun a' : Fin w =>
              Finset.univ.sup fun b' : Fin w => ((B.layer i') a' b').natDegree)
            (Finset.mem_univ i)
        exact le_trans h1 (le_trans h2 (le_trans h3 hBdeg))
      have hListDeg : ∀ (S : List (Fin n)), S.Nodup →
          ∀ (a b : Fin w) (α : Fin n →₀ ℕ),
            α ∈ (((S.map fun i : Fin n =>
              Matrix.of fun x y : Fin w =>
                Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial F))
                  ((B.layer i) x y)).prod) a b).support →
            (∀ i ∉ S, α i = 0) ∧ (∀ i ∈ S, α i ≤ d) := by
        intro S
        induction S with
        | nil =>
          intro _ a b α hα
          simp only [List.map_nil, List.prod_nil] at hα
          by_cases hab : a = b
          · subst hab
            rw [Matrix.one_apply_eq, MvPolynomial.mem_support_iff] at hα
            have h0 : α = 0 := by
              by_contra hne
              rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)] at hα
              exact hα rfl
            subst h0; simp
          · rw [Matrix.one_apply_ne hab] at hα
            exact False.elim (Finset.notMem_empty _ hα)
        | cons hd tl ih =>
          intro hnd a b α hα
          rcases List.nodup_cons.mp hnd with ⟨hhd_not, hnd_tl⟩
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Matrix.of_apply] at hα
          obtain ⟨mid, _, hα_prod⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
          obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα_prod)
          have huni : α₁ hd ≤ d ∧ ∀ j : Fin n, j ≠ hd → α₁ j = 0 := by
            have hcoeff_ne := MvPolynomial.mem_support_iff.mp hα₁
            have hp_eq :
                Polynomial.aeval (MvPolynomial.X hd : MvPolynomial (Fin n) (Polynomial F))
                  ((B.layer hd) a mid) =
                ∑ k ∈ Finset.range (((B.layer hd) a mid).natDegree + 1),
                  MvPolynomial.monomial (Finsupp.single hd k) (((B.layer hd) a mid).coeff k) := by
              conv_lhs => rw [Polynomial.as_sum_range ((B.layer hd) a mid)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
            rw [hp_eq, MvPolynomial.coeff_sum] at hcoeff_ne
            obtain ⟨k, hk_mem, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
            rw [MvPolynomial.coeff_monomial] at hk_ne
            have hsingle : Finsupp.single hd k = α₁ := by
              by_contra hne; rw [ite_eq_right hne] at hk_ne; exact hk_ne rfl
            subst hsingle
            refine ⟨?_, fun j hj => Finsupp.single_eq_of_ne hj⟩
            rw [Finsupp.single_eq_same]
            have hk_lt := Finset.mem_range.mp hk_mem
            have hdeg := hLayerDeg hd a mid
            omega
          rcases ih hnd_tl mid b α₂ hα₂ with ⟨hα₂_out, hα₂_in⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rw [List.mem_cons, not_or] at hi
            rw [Finsupp.add_apply, huni.2 i hi.1, hα₂_out i hi.2]
          · rw [List.mem_cons] at hi
            rcases hi with rfl | hi_tl
            · rw [Finsupp.add_apply, hα₂_out i hhd_not, add_zero]; exact huni.1
            · have hne : i ≠ hd := fun h => hhd_not (h ▸ hi_tl)
              rw [Finsupp.add_apply, huni.2 i hne, zero_add]; exact hα₂_in i hi_tl
      intro α hα i
      have hα_B : α ∈ (B_id.evalPoly (Equiv.refl (Fin n))).support := by
        rw [← hford_eps] at hα
        rw [MvPolynomial.mem_support_iff] at hα ⊢
        rw [coeff_epsCoeff] at hα
        intro h0; rw [h0, Polynomial.coeff_zero] at hα; exact hα rfl
      unfold ROABP.evalPoly at hα_B
      obtain ⟨a, _, hα_a⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα_B)
      obtain ⟨b, _, hα_b⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα_a)
      obtain ⟨α_l, hα_l, α_r, hα_r, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα_b)
      obtain ⟨α_c, hα_c, α_m, hα_m, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα_l)
      have hc0 : α_c = 0 := by
        by_contra hne
        have hc := MvPolynomial.mem_support_iff.mp hα_c
        rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at hc; exact hc rfl
      have hr0 : α_r = 0 := by
        by_contra hne
        have hc := MvPolynomial.mem_support_iff.mp hα_r
        rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at hc; exact hc rfl
      subst hc0; subst hr0
      simp only [zero_add, add_zero]
      have hofFn_map : (List.ofFn fun j : Fin n =>
          Matrix.of fun x y : Fin w =>
            Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial F))
              ((B_id.layer j) x y)) =
          (List.finRange n).map fun j : Fin n =>
            Matrix.of fun x y : Fin w =>
              Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial F))
                ((B_id.layer j) x y) :=
        hofFn_finRange _
      dsimp only [Equiv.refl_apply] at hα_m
      rw [hofFn_map] at hα_m
      exact (hListDeg (List.finRange n) (List.nodup_finRange n) a b α_m hα_m).2 i
        (List.mem_finRange i)
    have hHankelFactor : ∀ (k : Fin (n + 1)),
        ∃ (L_mat : Matrix (Fin k.val → Fin (d + 1)) (Fin w) (Polynomial F))
          (R_mat : Matrix (Fin w) ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) (Polynomial F)),
          hankelCutMatrix (Equiv.refl (Fin n)) d k (B_id.evalPoly (Equiv.refl (Fin n))) =
            L_mat * R_mat := by
      intro k
      let M_fn : Fin n → Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (Polynomial F)) :=
        fun i =>
          Matrix.of fun x y : Fin w => Polynomial.aeval (MvPolynomial.X i) ((B_id.layer i) x y)
      let P_left : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (Polynomial F)) :=
        ((List.finRange n).take k.val |>.map M_fn).prod
      let P_right : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (Polynomial F)) :=
        ((List.finRange n).drop k.val |>.map M_fn).prod
      have hsplit_prod : (List.ofFn M_fn).prod = P_left * P_right := by
        have h1 : List.ofFn M_fn = (List.finRange n).map M_fn := hofFn_finRange M_fn
        rw [h1, ← List.take_append_drop k.val (List.finRange n), List.map_append, List.prod_append]
      have hSuppSub : ∀ (S : List (Fin n)) (x y : Fin w) (α : Fin n →₀ ℕ),
          α ∈ ((S.map M_fn).prod x y).support → ∀ u ∉ S, α u = 0 := by
        intro S
        induction S with
        | nil =>
          intro x y α hα u _
          simp only [List.map_nil, List.prod_nil] at hα
          by_cases hxy : x = y
          · subst hxy
            have h0 : α = 0 := by
              by_contra hne
              have hc := MvPolynomial.mem_support_iff.mp hα
              rw [Matrix.one_apply_eq, MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)] at hc
              exact hc rfl
            subst h0; rfl
          · rw [Matrix.one_apply_ne hxy] at hα; exact False.elim (Finset.notMem_empty _ hα)
        | cons hd tl ih =>
          intro x y α hα u hu
          rw [List.mem_cons, not_or] at hu
          simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hα
          obtain ⟨mid, _, hα_p⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
          obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα_p)
          have hα₁_u : α₁ u = 0 := by
            have hc := MvPolynomial.mem_support_iff.mp hα₁
            dsimp only [M_fn, Matrix.of_apply] at hc
            have hp_eq :
                Polynomial.aeval (MvPolynomial.X hd : MvPolynomial (Fin n) (Polynomial F))
                  ((B_id.layer hd) x mid) =
                ∑ m ∈ Finset.range (((B_id.layer hd) x mid).natDegree + 1),
                  MvPolynomial.monomial (Finsupp.single hd m)
                    (((B_id.layer hd) x mid).coeff m) := by
              conv_lhs => rw [Polynomial.as_sum_range ((B_id.layer hd) x mid)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
            rw [hp_eq, MvPolynomial.coeff_sum] at hc
            obtain ⟨m, _, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
            rw [MvPolynomial.coeff_monomial] at hm_ne
            have hs : Finsupp.single hd m = α₁ := by
              by_contra hne; rw [ite_eq_right hne] at hm_ne; exact hm_ne rfl
            subst hs; exact Finsupp.single_eq_of_ne hu.1
          rw [Finsupp.add_apply, hα₁_u, ih mid y α₂ hα₂ u hu.2]
      let prefFinsupp : (Fin k.val → Fin (d + 1)) → (Fin n →₀ ℕ) := fun pref =>
        Finsupp.equivFunOnFinite.symm fun u : Fin n =>
          if hlt : u.val < k.val then (pref ⟨u.val, hlt⟩).val else 0
      let suffFinsupp : ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → (Fin n →₀ ℕ) :=
        fun suff =>
        Finsupp.equivFunOnFinite.symm fun u : Fin n =>
          if hlt : u.val < k.val then 0 else (suff ⟨u, Nat.le_of_not_lt hlt⟩).val
      let L_mat : Matrix (Fin k.val → Fin (d + 1)) (Fin w) (Polynomial F) :=
        Matrix.of fun pref mid =>
          ∑ a : Fin w, B_id.srcVec a * (P_left a mid).coeff (prefFinsupp pref)
      let R_mat : Matrix (Fin w) ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) (Polynomial F) :=
        Matrix.of fun mid suff =>
          ∑ b : Fin w, (P_right mid b).coeff (suffFinsupp suff) * B_id.sinkVec b
      refine ⟨L_mat, R_mat, Matrix.ext fun pref suff => ?_⟩
      unfold hankelCutMatrix ROABP.evalPoly
      dsimp only [Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply, L_mat, R_mat]
      change (∑ a : Fin w, ∑ b : Fin w,
            MvPolynomial.C (B_id.srcVec a) * ((List.ofFn M_fn).prod a b) *
              MvPolynomial.C (B_id.sinkVec b)).coeff _ =
        ∑ mid : Fin w,
          (∑ a : Fin w, B_id.srcVec a * (P_left a mid).coeff (prefFinsupp pref)) *
          (∑ b : Fin w, (P_right mid b).coeff (suffFinsupp suff) * B_id.sinkVec b)
      rw [hsplit_prod]
      have hexp_split : (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
          if hlt : u.val < k.val then (pref ⟨u.val, hlt⟩).val
          else (suff ⟨u, Nat.le_of_not_lt hlt⟩).val) =
          prefFinsupp pref + suffFinsupp suff := by
        ext u
        simp only [Finsupp.add_apply, prefFinsupp, suffFinsupp, equivFunOnFinite_symm_apply_fin]
        split_ifs <;> omega
      rw [hexp_split, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_sum, Matrix.mul_apply]
      have hlhs_ab : ∀ (a b : Fin w),
          (MvPolynomial.C (B_id.srcVec a) * (∑ mid : Fin w, P_left a mid * P_right mid b) *
              MvPolynomial.C (B_id.sinkVec b)).coeff (prefFinsupp pref + suffFinsupp suff) =
          ∑ mid : Fin w,
            B_id.srcVec a * (P_left a mid).coeff (prefFinsupp pref) *
              ((P_right mid b).coeff (suffFinsupp suff) * B_id.sinkVec b) := by
        intro a b
        rw [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun mid _ => ?_
        have hFourR : ∀ (R_t : Type _) [CommRing R_t] (s p k : R_t),
            s * p * k = (s * k) * p := fun _ _ _ _ _ => by ring
        rw [hFourR (MvPolynomial (Fin n) (Polynomial F)) (MvPolynomial.C (B_id.srcVec a))
              (P_left a mid * P_right mid b) (MvPolynomial.C (B_id.sinkVec b)),
            ← MvPolynomial.C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul]
        have hanti :
            (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (prefFinsupp pref + suffFinsupp suff),
              (P_left a mid).coeff x.1 * (P_right mid b).coeff x.2) =
            (P_left a mid).coeff (prefFinsupp pref) *
              (P_right mid b).coeff (suffFinsupp suff) := by
          rw [Finset.sum_eq_single (prefFinsupp pref, suffFinsupp suff)]
          · intro ⟨β₁, β₂⟩ hmem hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
            by_cases hc1 : (P_left a mid).coeff β₁ = 0
            · rw [hc1, zero_mul]
            · by_cases hc2 : (P_right mid b).coeff β₂ = 0
              · rw [hc2, mul_zero]
              · exfalso; apply hne
                have hβ₁_ge : ∀ u : Fin n, k.val ≤ u.val → β₁ u = 0 := by
                  intro u hu
                  have hnot : u ∉ (List.finRange n).take k.val := by
                    intro hm
                    rcases List.mem_take_iff_getElem.mp hm with ⟨idx, hidx, heq_u⟩
                    have hv := congrArg Fin.val heq_u
                    simp only [List.getElem_finRange, Fin.val_cast, List.length_finRange,
                      Nat.lt_min] at hv hidx
                    omega
                  exact hSuppSub _ a mid β₁ (MvPolynomial.mem_support_iff.mpr hc1) u hnot
                have hβ₂_lt : ∀ u : Fin n, u.val < k.val → β₂ u = 0 := by
                  intro u hu
                  have hnot : u ∉ (List.finRange n).drop k.val := by
                    intro hm
                    rw [List.mem_iff_getElem] at hm
                    rcases hm with ⟨idx, hidx, heq_u⟩
                    rw [List.getElem_drop, List.getElem_finRange] at heq_u
                    have hv := congrArg Fin.val heq_u
                    dsimp at hv; omega
                  exact hSuppSub _ mid b β₂ (MvPolynomial.mem_support_iff.mpr hc2) u hnot
                have heq1 : β₁ = prefFinsupp pref := by
                  ext u
                  have hu_sum := congrArg (fun f : Fin n →₀ ℕ => f u) hmem
                  simp only [Finsupp.add_apply, prefFinsupp, suffFinsupp,
                    equivFunOnFinite_symm_apply_fin] at hu_sum ⊢
                  by_cases hlt : u.val < k.val
                  · simp only [hlt, ↓reduceDIte, hβ₂_lt u hlt, add_zero] at hu_sum ⊢
                    exact hu_sum
                  · simp only [hlt, ↓reduceDIte]
                    exact hβ₁_ge u (Nat.le_of_not_lt hlt)
                have heq2 : β₂ = suffFinsupp suff := by
                  ext u
                  have hu_sum := congrArg (fun f : Fin n →₀ ℕ => f u) hmem
                  simp only [Finsupp.add_apply, prefFinsupp, suffFinsupp,
                    equivFunOnFinite_symm_apply_fin] at hu_sum ⊢
                  by_cases hlt : u.val < k.val
                  · simp only [hlt, ↓reduceDIte]
                    exact hβ₂_lt u hlt
                  · have hβ1 := hβ₁_ge u (Nat.le_of_not_lt hlt)
                    simp only [hlt, ↓reduceDIte, hβ1, zero_add] at hu_sum ⊢
                    exact hu_sum
                exact Prod.ext heq1 heq2
          · intro hnot
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hnot
            exact False.elim (hnot rfl)
        have hFourP : ∀ (R_t : Type _) [CommRing R_t] (s k c₁ c₂ : R_t),
            (s * k) * (c₁ * c₂) = s * c₁ * (c₂ * k) := fun _ _ _ _ _ _ => by ring
        rw [hanti]
        exact hFourP (Polynomial F) _ _ _ _
      simp_rw [hlhs_ab]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
    have hMinorZero : ∀ (k : Fin (n + 1))
        (rMap : Fin (w + 1) → (Fin k.val → Fin (d + 1)))
        (cMap : Fin (w + 1) → ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1))),
        ((hankelCutMatrix (Equiv.refl (Fin n)) d k f_ord).submatrix rMap cMap).det = 0 := by
      intro k rMap cMap
      rcases hHankelFactor k with ⟨L_mat, R_mat, hLR⟩
      let K_frac := FractionRing (Polynomial F)
      let ιK : Polynomial F →+* K_frac := algebraMap (Polynomial F) K_frac
      have hInjK : Function.Injective ιK := IsFractionRing.injective (Polynomial F) K_frac
      have hDetPoly0 : ((hankelCutMatrix (Equiv.refl (Fin n)) d k
          (B_id.evalPoly (Equiv.refl (Fin n)))).submatrix rMap cMap).det = 0 := by
        apply hInjK
        rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply]
        have hSubMul : (((hankelCutMatrix (Equiv.refl (Fin n)) d k
            (B_id.evalPoly (Equiv.refl (Fin n)))).submatrix rMap cMap).map ιK) =
            ((L_mat.submatrix rMap id).map ιK) * ((R_mat.submatrix id cMap).map ιK) := by
          rw [hLR]
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply, map_sum, map_mul]
          rfl
        rw [hSubMul]
        let A_k := (L_mat.submatrix rMap id).map ιK
        let B_k := (R_mat.submatrix id cMap).map ιK
        by_contra hDetNe
        have hUnit : IsUnit (A_k * B_k).det := isUnit_iff_ne_zero.mpr hDetNe
        let C_right : Matrix (Fin w) (Fin (w + 1)) K_frac := B_k * (A_k * B_k)⁻¹
        have hLeftInv : A_k * C_right = 1 := by
          dsimp only [C_right]
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (A_k * B_k) hUnit]
        have hLinInj : Function.Injective (Matrix.mulVecLin C_right) := by
          intro v₁ v₂ hv
          have h1 := congrArg (Matrix.mulVecLin A_k) hv
          simp only [Matrix.mulVecLin_apply] at h1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLeftInv,
            Matrix.one_mulVec, Matrix.one_mulVec] at h1
          exact h1
        have hle := LinearMap.finrank_le_finrank_of_injective hLinInj
        rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
        omega
      let H_eps := (hankelCutMatrix (Equiv.refl (Fin n)) d k
        (B_id.evalPoly (Equiv.refl (Fin n)))).submatrix rMap cMap
      let H_f := (hankelCutMatrix (Equiv.refl (Fin n)) d k f_ord).submatrix rMap cMap
      have hEntry : ∀ i j : Fin (w + 1),
          (∀ u < M, (H_eps i j).coeff u = 0) ∧ (H_eps i j).coeff M = H_f i j := by
        intro i j
        refine ⟨fun u hu => ?_, ?_⟩
        · dsimp [H_eps, hankelCutMatrix]
          rw [← coeff_epsCoeff, hford_van u hu]
          simp
        · dsimp [H_eps, H_f, hankelCutMatrix]
          rw [← coeff_epsCoeff, hford_eps]
      have hShiftMat : ∃ H_shift : Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial F),
          H_eps = (Polynomial.X ^ M : Polynomial F) • H_shift ∧
          H_shift.map Polynomial.constantCoeff = H_f := by
        refine ⟨Matrix.of fun i j => polyShiftDown M (H_eps i j), Matrix.ext fun i j => ?_,
          Matrix.ext fun i j => ?_⟩
        · dsimp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          exact (X_pow_mul_polyShiftDown (hEntry i j).1).symm
        · dsimp only [Matrix.map_apply, Matrix.of_apply]
          rw [Polynomial.constantCoeff_apply, coeff_polyShiftDown, Nat.add_zero, (hEntry i j).2]
      rcases hShiftMat with ⟨H_shift, hHeq, hH0⟩
      have hDetShift : H_eps.det = Polynomial.X ^ ((w + 1) * M) * H_shift.det := by
        rw [hHeq, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm M (w + 1)]
      rw [hDetPoly0] at hDetShift
      have hShiftDet0 : H_shift.det = 0 :=
        (mul_eq_zero.mp hDetShift.symm).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
      change H_f.det = 0
      rw [← hH0, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hShiftDet0, map_zero]
    by_cases hw0 : w = 0
    · subst hw0
      have hf_ord0 : f_ord = 0 := by
        ext α
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_contra hc
        have hα_mem : α ∈ f_ord.support := MvPolynomial.mem_support_iff.mpr hc
        let suff_α : ({ i : Fin n // 0 ≤ i.val } → Fin (d + 1)) :=
          fun ⟨i, _⟩ => ⟨α i, Nat.lt_succ_of_le (hIndDeg α hα_mem i)⟩
        have h1x1 := hMinorZero ⟨0, Nat.zero_lt_succ n⟩ (fun _ => Fin.elim0) (fun _ => suff_α)
        rw [Matrix.det_fin_one, Matrix.submatrix_apply] at h1x1
        simp only [hankelCutMatrix, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
          Nat.not_lt_zero, ↓reduceDIte] at h1x1
        have hexp_eq : (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
            (suff_α ⟨u, Nat.zero_le u.val⟩).val) = α := by
          ext u
          simp [suff_α]
        rw [hexp_eq] at h1x1
        exact hc h1x1
      have hf0 : f = 0 := by
        have h1 := congrArg (MvPolynomial.rename perm) hf_ord0
        simp only [f_ord, MvPolynomial.rename_rename, map_zero] at h1
        have hcomp : (perm ∘ perm.symm) = id := funext fun x => perm.apply_symm_apply x
        rwa [hcomp, MvPolynomial.rename_id] at h1
      refine ⟨{ srcVec := Fin.elim0, layer := fun _ => Matrix.of Fin.elim0, sinkVec := Fin.elim0 },
        ?_, ?_⟩
      · simp [ROABP.maxLayerDeg]
      · rw [hf0]; unfold ROABP.evalPoly; simp
    let H_cut : (k : Fin (n + 1)) →
        Matrix (Fin k.val → Fin (d + 1)) ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) F :=
      fun k => hankelCutMatrix (Equiv.refl (Fin n)) d k f_ord
    let V_cut : (k : Fin (n + 1)) →
        Submodule F (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F) :=
      fun k => Submodule.span F (Set.range (H_cut k))
    have hSpanW : ∀ k : Fin (n + 1),
        ∃ b_k : Fin w → (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F),
          (∀ a : Fin w, b_k a ∈ V_cut k) ∧
          ∀ v ∈ V_cut k, ∃ coeff_v : Fin w → F, v = ∑ a : Fin w, coeff_v a • b_k a := by
      intro k
      let er_tot := Fintype.equivFin (Fin k.val → Fin (d + 1))
      let ec_tot := Fintype.equivFin ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1))
      let H_fin := (H_cut k).submatrix er_tot.symm ec_tot.symm
      have hrank_le : H_fin.rank ≤ w := by
        by_contra hgt
        have hge : w + 1 ≤ H_fin.rank := by omega
        obtain ⟨rowIdx, colIdx, hdet_ne⟩ :=
          exists_submatrix_det_ne_zero_of_rank_ge H_fin hge
        exact hdet_ne (hMinorZero k (er_tot.symm ∘ rowIdx) (ec_tot.symm ∘ colIdx))
      let φ_col : (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F) →ₗ[F]
          (Fin (Fintype.card ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1))) → F) :=
        { toFun := fun g j => g (ec_tot.symm j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let φ_V := φ_col.domRestrict (V_cut k)
      have hinj_V : Function.Injective φ_V := by
        intro x₁ x₂ h
        apply Subtype.ext; funext s
        have hs := congrFun h (ec_tot s)
        dsimp [φ_V, φ_col] at hs
        rwa [ec_tot.symm_apply_apply] at hs
      have hrange_le : LinearMap.range φ_V ≤ LinearMap.range (Matrix.mulVecLin H_finᵀ) := by
        rintro _ ⟨⟨v, hv⟩, rfl⟩
        change φ_col v ∈ LinearMap.range (Matrix.mulVecLin H_finᵀ)
        refine Submodule.span_induction
          (p := fun g _ => φ_col g ∈ LinearMap.range (Matrix.mulVecLin H_finᵀ))
          (fun g hg => ?_)
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
        rcases hg with ⟨pref, rfl⟩
        refine ⟨Pi.single (er_tot pref) 1, funext fun j => ?_⟩
        simp [φ_col, H_fin, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
      have hfinrank_le : Module.finrank F (V_cut k) ≤ w := by
        calc
          Module.finrank F (V_cut k)
            = Module.finrank F (LinearMap.range φ_V) :=
                (LinearMap.finrank_range_of_inj hinj_V).symm
          _ ≤ Module.finrank F (LinearMap.range (Matrix.mulVecLin H_finᵀ)) :=
              Submodule.finrank_mono hrange_le
          _ = H_finᵀ.rank := rfl
          _ = H_fin.rank := Matrix.rank_transpose H_fin
          _ ≤ w := hrank_le
      let r_dim := Module.finrank F (V_cut k)
      let bas := Module.finBasis F (V_cut k)
      let b_k : Fin w → (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F) := fun a =>
        if ha : a.val < r_dim then (bas ⟨a.val, ha⟩).val else 0
      refine ⟨b_k, fun a => ?_, fun v hv => ?_⟩
      · dsimp [b_k]
        split_ifs with ha
        · exact (bas ⟨a.val, ha⟩).property
        · exact (V_cut k).zero_mem
      · let c_bas := bas.repr ⟨v, hv⟩
        refine ⟨fun a => if ha : a.val < r_dim then c_bas ⟨a.val, ha⟩ else 0, ?_⟩
        have hv_eq := congrArg Subtype.val (bas.sum_repr ⟨v, hv⟩).symm
        rw [AddSubmonoidClass.coe_finsetSum] at hv_eq
        dsimp only at hv_eq
        rw [hv_eq]
        have hdisj : Disjoint (Finset.univ.filter fun a : Fin w => a.val < r_dim)
            (Finset.univ.filter fun a : Fin w => ¬a.val < r_dim) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have huniv : (Finset.univ : Finset (Fin w)) =
            (Finset.univ.filter fun a : Fin w => a.val < r_dim) ∪
              (Finset.univ.filter fun a : Fin w => ¬a.val < r_dim) := by
          ext a
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact em _
        conv_rhs => rw [huniv, Finset.sum_union hdisj]
        have hzero : (∑ x ∈ Finset.univ.filter (fun a : Fin w => ¬a.val < r_dim),
            (if ha : x.val < r_dim then c_bas ⟨x.val, ha⟩ else 0) • b_k x) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [dite_eq_right (Finset.mem_filter.mp hx).2, zero_smul]
        rw [hzero, add_zero]
        let emb : Fin r_dim ↪ Fin w :=
          ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hfinrank_le⟩,
           fun i₁ i₂ h => Fin.ext (congrArg (Fin.val : Fin w → ℕ) h)⟩
        have hmap_eq : (Finset.univ.filter fun a : Fin w => a.val < r_dim) =
            Finset.univ.map emb := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun h => ⟨⟨a.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
        conv_rhs => rw [hmap_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b_k]
        have hi_lt : (emb i).val < r_dim := i.isLt
        rw [dite_eq_left hi_lt, dite_eq_left hi_lt]
        have hi_eq : (⟨(emb i).val, hi_lt⟩ : Fin r_dim) = i := Fin.ext rfl
        rw [hi_eq]
        rfl
    let b_cut : (k : Fin (n + 1)) → Fin w →
        (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F) :=
      fun k => Classical.choose (hSpanW k)
    have hb_mem : ∀ k a, b_cut k a ∈ V_cut k :=
      fun k a => (Classical.choose_spec (hSpanW k)).1 a
    have hb_span : ∀ k v, v ∈ V_cut k → ∃ c : Fin w → F, v = ∑ a : Fin w, c a • b_cut k a :=
      fun k v hv => (Classical.choose_spec (hSpanW k)).2 v hv
    let consSuff : (k : Fin n) → Fin (d + 1) →
        ({ i : Fin n // k.val + 1 ≤ i.val } → Fin (d + 1)) →
        ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) :=
      fun k m suff' ⟨i, hi⟩ =>
        if heq : i.val = k.val then m else suff' ⟨i, by omega⟩
    have hSliceMem : ∀ (k : Fin n) (m : Fin (d + 1))
        (v : ({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F),
        v ∈ V_cut ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ →
        (fun suff' => v (consSuff k m suff')) ∈ V_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
      intro k m v hv
      let sliceMap : (({ i : Fin n // k.val ≤ i.val } → Fin (d + 1)) → F) →ₗ[F]
          (({ i : Fin n // k.val + 1 ≤ i.val } → Fin (d + 1)) → F) :=
        { toFun := fun g suff' => g (consSuff k m suff')
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change sliceMap v ∈ V_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      refine Submodule.span_induction
        (p := fun g _ => sliceMap g ∈ V_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (fun g hg => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rcases hg with ⟨pref, rfl⟩
      let pref' : Fin (k.val + 1) → Fin (d + 1) := fun j =>
        if hj : j.val < k.val then pref ⟨j.val, hj⟩ else m
      have hGenEq : sliceMap (H_cut ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ pref) =
          H_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ pref' := by
        funext suff'
        dsimp [sliceMap, H_cut, hankelCutMatrix, consSuff, pref']
        congr 1; ext u
        simp only [equivFunOnFinite_symm_apply_fin]
        by_cases hlt : u.val < k.val
        · have hlt1 : u.val < k.val + 1 := by omega
          simp [hlt, hlt1]
        · by_cases heq : u.val = k.val
          · simp [heq]
          · have hnlt1 : ¬(u.val < k.val + 1) := by omega
            simp [hlt, heq, hnlt1]
      rw [hGenEq]
      exact Submodule.subset_span ⟨pref', rfl⟩
    have hSrcEx : ∃ srcVec : Fin w → F,
        H_cut ⟨0, Nat.zero_lt_succ n⟩ Fin.elim0 =
          ∑ a : Fin w, srcVec a • b_cut ⟨0, Nat.zero_lt_succ n⟩ a :=
      hb_span ⟨0, Nat.zero_lt_succ n⟩ _ (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
    let srcVec := Classical.choose hSrcEx
    have hSrcSpec := Classical.choose_spec hSrcEx
    have hStepEx : ∀ (k : Fin n) (m : Fin (d + 1)) (a : Fin w),
        ∃ coeff_step : Fin w → F,
          (fun suff' => b_cut ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ a (consSuff k m suff')) =
            ∑ b : Fin w, coeff_step b • b_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ b :=
      fun k m a => hb_span ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ _
        (hSliceMem k m _ (hb_mem ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ a))
    let stepCoeff : (k : Fin n) → Fin (d + 1) → Fin w → Fin w → F :=
      fun k m a => Classical.choose (hStepEx k m a)
    have hStepSpec : ∀ k m a,
        (fun suff' => b_cut ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ a (consSuff k m suff')) =
          ∑ b : Fin w, stepCoeff k m a b • b_cut ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ b :=
      fun k m a => Classical.choose_spec (hStepEx k m a)
    let emptySuff : { i : Fin n // n ≤ i.val } → Fin (d + 1) :=
      fun ⟨i, hi⟩ => False.elim (Nat.not_lt_of_ge hi i.isLt)
    let sinkVec : Fin w → F := fun b => b_cut ⟨n, Nat.lt_succ_self n⟩ b emptySuff
    let B_exact : ROABP F n w :=
      { srcVec := srcVec
        layer := fun k => Matrix.of fun a b =>
          ∑ m : Fin (d + 1), Polynomial.C (stepCoeff k m a b) * Polynomial.X ^ m.val
        sinkVec := sinkVec }
    refine ⟨B_exact, ?_, ?_⟩
    · unfold ROABP.maxLayerDeg
      rw [Finset.sup_le_iff]; intro k _
      rw [Finset.sup_le_iff]; intro a _
      rw [Finset.sup_le_iff]; intro b _
      dsimp only [B_exact, Matrix.of_apply]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      exact Nat.le_of_lt_succ m.isLt
    · suffices hIdEval : B_exact.evalPoly (Equiv.refl (Fin n)) = f_ord by
        have hren : MvPolynomial.rename perm (B_exact.evalPoly (Equiv.refl (Fin n))) =
            B_exact.evalPoly perm := by
          let L₁ := List.ofFn fun i : Fin n =>
            Matrix.of fun x y : Fin w =>
              Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) F) ((B_exact.layer i) x y)
          let L₂ := List.ofFn fun i : Fin n =>
            Matrix.of fun x y : Fin w =>
              Polynomial.aeval (MvPolynomial.X (perm i) : MvPolynomial (Fin n) F)
                ((B_exact.layer i) x y)
          have hmp : ∀ (L : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F))),
              L.prod.map (MvPolynomial.rename perm).toRingHom =
                (L.map fun M => M.map (MvPolynomial.rename perm).toRingHom).prod := by
            intro L; induction L with
            | nil =>
              refine Matrix.ext fun x y => ?_
              simp only [List.prod_nil, List.map_nil, Matrix.map_apply, Matrix.one_apply]
              split_ifs <;> simp
            | cons M_hd tl ih =>
              rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
              refine Matrix.ext fun x y => ?_
              simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
          have hle : L₁.map (fun M => M.map (MvPolynomial.rename perm).toRingHom) = L₂ := by
            dsimp [L₁, L₂]; rw [List.map_ofFn, Function.comp_def]; congr 1; funext i
            refine Matrix.ext fun x y => ?_
            simp only [Matrix.map_apply, Matrix.of_apply]
            induction ((B_exact.layer i) x y) using Polynomial.induction_on' with
            | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
            | monomial m c =>
              simp [Polynomial.aeval_monomial]
          have hprod_entry : ∀ a b : Fin w,
              MvPolynomial.rename perm (L₁.prod a b) = L₂.prod a b := by
            intro a b
            have hent := congrArg (fun M => M a b) (hmp L₁)
            rw [hle] at hent
            exact hent
          unfold ROABP.evalPoly
          simp only [map_sum, map_mul, MvPolynomial.rename_C]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          change MvPolynomial.C (B_exact.srcVec a) * MvPolynomial.rename perm (L₁.prod a b) *
              MvPolynomial.C (B_exact.sinkVec b) =
            MvPolynomial.C (B_exact.srcVec a) * L₂.prod a b * MvPolynomial.C (B_exact.sinkVec b)
          rw [hprod_entry a b]
        rw [← hren, hIdEval]
        dsimp [f_ord]
        rw [MvPolynomial.rename_rename]
        have hcomp : (perm ∘ perm.symm) = id := funext fun x => perm.apply_symm_apply x
        rw [hcomp, MvPolynomial.rename_id]
        rfl
      let suffPoly : (t : ℕ) → (ht : t ≤ n) → Fin w → MvPolynomial (Fin n) F := fun t ht a =>
        ∑ suff : ({ i : Fin n // t ≤ i.val } → Fin (d + 1)),
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
              if hge : t ≤ u.val then (suff ⟨u, hge⟩).val else 0)
            (b_cut ⟨t, Nat.lt_succ_of_le ht⟩ a suff)
      let M_ex : Fin n → Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) :=
        fun k => Matrix.of fun a b => Polynomial.aeval (MvPolynomial.X k) ((B_exact.layer k) a b)
      have hBack : ∀ (rem : ℕ) (hrem : rem ≤ n) (a : Fin w),
          suffPoly (n - rem) (by omega) a =
            ∑ b : Fin w, (((List.finRange n).drop (n - rem) |>.map M_ex).prod a b) *
              MvPolynomial.C (sinkVec b) := by
        intro rem
        induction rem with
        | zero =>
          intro hrem a
          simp only [Nat.sub_zero]
          have hdrop_n : (List.finRange n).drop n = [] := by simp
          rw [hdrop_n, List.map_nil, List.prod_nil]
          rw [Finset.sum_eq_single a]
          · rw [Matrix.one_apply_eq, one_mul]
            dsimp [suffPoly, sinkVec]
            have huniv_s :
                (Finset.univ : Finset ({ i : Fin n // n ≤ i.val } → Fin (d + 1))) =
                  {emptySuff} := by
              ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              funext ⟨i, hi⟩; exact False.elim (Nat.not_lt_of_ge hi i.isLt)
            rw [huniv_s, Finset.sum_singleton]
            have h0exp : (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
                if hge : n ≤ u.val then (emptySuff ⟨u, hge⟩).val else 0) = 0 := by
              ext u; simp [Nat.not_le_of_gt u.isLt]
            rw [h0exp]; rfl
          · intro b _ hne; rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
        | succ r' ih =>
          intro hrem a
          let k_idx : Fin n := ⟨n - (r' + 1), by omega⟩
          have hk_succ : k_idx.val + 1 = n - r' := by dsimp [k_idx]; omega
          have hdrop_cons : (List.finRange n).drop k_idx.val =
              k_idx :: (List.finRange n).drop (n - r') := by
            have hlen : k_idx.val < (List.finRange n).length := by simp [k_idx.isLt]
            have h1 :
                (List.finRange n)[k_idx.val] :: (List.finRange n).drop (k_idx.val + 1) =
                  (List.finRange n).drop k_idx.val :=
              List.cons_getElem_drop_succ (h := hlen)
            simp only [List.getElem_finRange, hk_succ] at h1
            exact h1.symm
          change suffPoly k_idx.val (Nat.le_of_lt k_idx.isLt) a =
            ∑ b : Fin w, (((List.finRange n).drop k_idx.val |>.map M_ex).prod a b) *
              MvPolynomial.C (sinkVec b)
          rw [hdrop_cons, List.map_cons, List.prod_cons]
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← ih (by omega)]
          let eSplitSuff : (Fin (d + 1) × ({ i : Fin n // n - r' ≤ i.val } → Fin (d + 1))) ≃
              ({ i : Fin n // k_idx.val ≤ i.val } → Fin (d + 1)) :=
            { toFun := fun ⟨m, s'⟩ => consSuff k_idx m (fun ⟨i, hi⟩ => s' ⟨i, by omega⟩)
              invFun := fun s => (s ⟨k_idx, le_rfl⟩, fun ⟨i, hi⟩ => s ⟨i, by omega⟩)
              left_inv := fun ⟨m, s'⟩ => by
                ext
                · dsimp [consSuff]; simp
                · rename_i x
                  dsimp [consSuff]
                  have hne : x.val ≠ k_idx.val := by have := x.property; omega
                  rw [dite_eq_right hne]
              right_inv := fun s => by
                funext ⟨i, hi⟩
                dsimp [consSuff]
                by_cases heq : i.val = k_idx.val
                · rw [dite_eq_left heq]; congr 1; exact Subtype.ext (Fin.ext heq.symm)
                · rw [dite_eq_right heq] }
          dsimp only [suffPoly]
          rw [← Equiv.sum_comp eSplitSuff, Fintype.sum_prod_type]
          have hb_cast : ∀ (t₁ t₂ : ℕ) (ht : t₁ = t₂) (h₁ : t₁ < n + 1) (h₂ : t₂ < n + 1)
              (mid : Fin w) (g₂ : { i : Fin n // t₂ ≤ i.val } → Fin (d + 1)),
              b_cut ⟨t₁, h₁⟩ mid (fun x => g₂ ⟨x.1, ht ▸ x.2⟩) = b_cut ⟨t₂, h₂⟩ mid g₂ := by
            intro t₁ t₂ ht h₁ h₂ mid g₂
            subst ht
            rfl
          have hEntryStep :
              ∀ (m : Fin (d + 1)) (s' : { i : Fin n // n - r' ≤ i.val } → Fin (d + 1)),
              b_cut ⟨k_idx.val, Nat.lt_succ_of_le (Nat.le_of_lt k_idx.isLt)⟩ a
                  (eSplitSuff (m, s')) =
                ∑ mid : Fin w, stepCoeff k_idx m a mid * b_cut ⟨n - r', by omega⟩ mid s' := by
            intro m s'
            have hs_eq := congrFun (hStepSpec k_idx m a) (fun ⟨i, hi⟩ => s' ⟨i, by omega⟩)
            change b_cut ⟨k_idx.val, Nat.lt_succ_of_le (Nat.le_of_lt k_idx.isLt)⟩ a
                (consSuff k_idx m (fun ⟨i, hi⟩ => s' ⟨i, by omega⟩)) = _
            rw [hs_eq]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun mid _ => ?_
            refine congrArg₂ (· * ·) rfl ?_
            rw [← hb_cast (k_idx.val + 1) (n - r') hk_succ (Nat.succ_lt_succ k_idx.isLt)
              (by omega) mid s']
          have hMonSplit :
              ∀ (m : Fin (d + 1)) (s' : { i : Fin n // n - r' ≤ i.val } → Fin (d + 1)),
              (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
                if hge : k_idx.val ≤ u.val then (eSplitSuff (m, s') ⟨u, hge⟩).val else 0) =
              Finsupp.single k_idx m.val +
                (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
                  if hge : n - r' ≤ u.val then (s' ⟨u, hge⟩).val else 0) := by
            intro m s'
            ext u
            simp only [Finsupp.add_apply, equivFunOnFinite_symm_apply_fin]
            by_cases heq : u = k_idx
            · subst heq
              have hn_le : ¬(n - r' ≤ k_idx.val) := by omega
              rw [Finsupp.single_eq_same, dite_eq_left le_rfl, dite_eq_right hn_le, add_zero]
              change (consSuff k_idx m (fun ⟨i, hi⟩ => s' ⟨i, by omega⟩) ⟨k_idx, le_rfl⟩).val =
                m.val
              dsimp only [consSuff]
              rw [dite_eq_left rfl]
            · have hne_val : u.val ≠ k_idx.val := fun h => heq (Fin.ext h)
              rw [Finsupp.single_eq_of_ne heq, zero_add]
              by_cases hge : k_idx.val ≤ u.val
              · have hge' : n - r' ≤ u.val := by omega
                rw [dite_eq_left hge, dite_eq_left hge']
                change (consSuff k_idx m (fun ⟨i, hi⟩ => s' ⟨i, by omega⟩) ⟨u, hge⟩).val =
                  (s' ⟨u, hge'⟩).val
                dsimp only [consSuff]
                rw [dite_eq_right hne_val]
              · have hnge' : ¬(n - r' ≤ u.val) := by omega
                rw [dite_eq_right hge, dite_eq_right hnge']
          have hMex_eval : ∀ mid : Fin w,
              M_ex k_idx a mid =
                ∑ m : Fin (d + 1),
                  MvPolynomial.monomial (Finsupp.single k_idx m.val) (stepCoeff k_idx m a mid) := by
            intro mid
            dsimp only [M_ex, B_exact, Matrix.of_apply]
            rw [map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
          have hmon_sum : ∀ (deg : Fin n →₀ ℕ) (g : Fin w → F),
              MvPolynomial.monomial deg (∑ mid : Fin w, g mid) =
                ∑ mid : Fin w, MvPolynomial.monomial deg (g mid) :=
            fun deg g => map_sum (MvPolynomial.monomial deg) g Finset.univ
          simp_rw [hEntryStep, hMonSplit, hmon_sum, hMex_eval,
            Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
          conv_lhs =>
            enter [2, m]
            rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
      have h0 := fun a => hBack n le_rfl a
      simp only [Nat.sub_self, List.drop_zero] at h0
      unfold ROABP.evalPoly
      simp only [Equiv.refl_apply]
      change (∑ a : Fin w, ∑ b : Fin w,
          MvPolynomial.C (srcVec a) * ((List.ofFn M_ex).prod a b) *
            MvPolynomial.C (sinkVec b)) = f_ord
      have hofFn_ex : List.ofFn M_ex = (List.finRange n).map M_ex := hofFn_finRange M_ex
      rw [hofFn_ex]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← h0]
      dsimp only [suffPoly]
      simp_rw [Finset.mul_sum, MvPolynomial.C_mul_monomial]
      rw [Finset.sum_comm]
      have hCoeffAt : ∀ suff : ({ i : Fin n // 0 ≤ i.val } → Fin (d + 1)),
          (∑ a : Fin w, srcVec a * b_cut ⟨0, Nat.zero_lt_succ n⟩ a suff) =
            f_ord.coeff
              (Finsupp.equivFunOnFinite.symm fun u : Fin n => (suff ⟨u, Nat.zero_le _⟩).val) := by
        intro suff
        have hs := congrFun hSrcSpec suff
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
        dsimp only [srcVec]
        rw [← hs]
        simp only [H_cut, hankelCutMatrix, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
          Nat.not_lt_zero, ↓reduceDIte]
      have hTermEq : ∀ suff : ({ i : Fin n // 0 ≤ i.val } → Fin (d + 1)),
          (∑ a : Fin w,
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
                if hge : 0 ≤ u.val then (suff ⟨u, hge⟩).val else 0)
              (srcVec a * b_cut ⟨0, Nat.zero_lt_succ n⟩ a suff)) =
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun u : Fin n => (suff ⟨u, Nat.zero_le _⟩).val)
            (f_ord.coeff
              (Finsupp.equivFunOnFinite.symm fun u : Fin n => (suff ⟨u, Nat.zero_le _⟩).val)) := by
        intro suff
        rw [← map_sum (MvPolynomial.monomial _) _ Finset.univ]
        have hIf0 : (Finsupp.equivFunOnFinite.symm fun u : Fin n =>
            if hge : 0 ≤ u.val then (suff ⟨u, hge⟩).val else 0) =
          (Finsupp.equivFunOnFinite.symm fun u : Fin n => (suff ⟨u, Nat.zero_le _⟩).val) := rfl
        rw [hIf0, hCoeffAt suff]
      rw [Finset.sum_congr rfl fun suff _ => hTermEq suff]
      ext α
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hα_deg : ∀ u : Fin n, α u ≤ d
      · let s_α : { i : Fin n // 0 ≤ i.val } → Fin (d + 1) :=
          fun ⟨u, _⟩ => ⟨α u, Nat.lt_succ_of_le (hα_deg u)⟩
        have hs_eq :
            (Finsupp.equivFunOnFinite.symm fun u : Fin n => (s_α ⟨u, Nat.zero_le _⟩).val) = α := by
          ext u; simp [s_α]
        rw [Finset.sum_eq_single s_α]
        · rw [ite_eq_left hs_eq, hs_eq]
        · intro s' _ hne
          refine ite_eq_right fun heq => hne ?_
          funext ⟨u, _⟩
          have hu := congrArg (fun f : Fin n →₀ ℕ => f u) heq
          simp only [equivFunOnFinite_symm_apply_fin] at hu
          exact Fin.ext hu
        · intro hnot; exact absurd (Finset.mem_univ s_α) hnot
      · rw [Finset.sum_eq_zero]
        · by_contra hc
          exact hα_deg (hIndDeg α (MvPolynomial.mem_support_iff.mpr (Ne.symm hc)))
        · intro s' _
          refine ite_eq_right fun heq => hα_deg fun u => ?_
          have hu := congrArg (fun f : Fin n →₀ ℕ => f u) heq.symm
          simp only [equivFunOnFinite_symm_apply_fin] at hu
          rw [hu]; exact Nat.le_of_lt_succ (s' ⟨u, Nat.zero_le _⟩).isLt
  · intro hExact perm
    rcases hExact perm with ⟨B, hBdeg, hBeval⟩
    let B_eps : ROABP (Polynomial F) n w :=
      { srcVec := fun a => Polynomial.C (B.srcVec a)
        layer := fun i => Matrix.of fun a b => ((B.layer i) a b).map Polynomial.C
        sinkVec := fun b => Polynomial.C (B.sinkVec b) }
    refine ⟨0, B_eps, ?_, ?_⟩
    · unfold ROABP.maxLayerDeg at hBdeg ⊢
      rw [Finset.sup_le_iff]; intro i _
      rw [Finset.sup_le_iff]; intro a _
      rw [Finset.sup_le_iff]; intro b _
      dsimp [B_eps]
      refine le_trans Polynomial.natDegree_map_le ?_
      have h1 : ((B.layer i) a b).natDegree ≤
          Finset.univ.sup fun b' : Fin w => ((B.layer i) a b').natDegree :=
        Finset.le_sup (f := fun b' : Fin w => ((B.layer i) a b').natDegree) (Finset.mem_univ b)
      have h2 : (Finset.univ.sup fun b' : Fin w => ((B.layer i) a b').natDegree) ≤
          Finset.univ.sup fun a' : Fin w =>
            Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree :=
        Finset.le_sup
          (f := fun a' : Fin w => Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree)
          (Finset.mem_univ a)
      have h3 : (Finset.univ.sup fun a' : Fin w =>
            Finset.univ.sup fun b' : Fin w => ((B.layer i) a' b').natDegree) ≤
          B.maxLayerDeg :=
        Finset.le_sup
          (f := fun i' : Fin n => Finset.univ.sup fun a' : Fin w =>
            Finset.univ.sup fun b' : Fin w => ((B.layer i') a' b').natDegree)
          (Finset.mem_univ i)
      exact le_trans h1 (le_trans h2 (le_trans h3 hBdeg))
    · have hEvalLift : B_eps.evalPoly perm = liftEps f := by
        rw [← hBeval]
        let L_F := List.ofFn fun i : Fin n =>
          Matrix.of fun x y : Fin w =>
            Polynomial.aeval (MvPolynomial.X (perm i) : MvPolynomial (Fin n) F) ((B.layer i) x y)
        let L_E := List.ofFn fun i : Fin n =>
          Matrix.of fun x y : Fin w =>
            Polynomial.aeval (MvPolynomial.X (perm i) : MvPolynomial (Fin n) (Polynomial F))
              (((B.layer i) x y).map Polynomial.C)
        have hmp : ∀ (L : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F))),
            L.prod.map (MvPolynomial.map Polynomial.C) =
              (L.map fun M => M.map (MvPolynomial.map Polynomial.C)).prod := by
          intro L; induction L with
          | nil =>
            refine Matrix.ext fun x y => ?_
            simp only [List.prod_nil, List.map_nil, Matrix.map_apply, Matrix.one_apply]
            split_ifs <;> simp
          | cons M_hd tl ih =>
            rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
            refine Matrix.ext fun x y => ?_
            simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
        have hle : L_E = L_F.map fun M => M.map (MvPolynomial.map Polynomial.C) := by
          dsimp [L_E, L_F]; rw [List.map_ofFn, Function.comp_def]; congr 1; funext i
          refine Matrix.ext fun x y => ?_
          simp only [Matrix.map_apply, Matrix.of_apply]
          induction ((B.layer i) x y) using Polynomial.induction_on' with
          | add p q ihp ihq => rw [Polynomial.map_add, map_add, ihp, ihq, map_add, map_add]
          | monomial m c =>
            simp [Polynomial.map_monomial, Polynomial.aeval_monomial]
        have hprod_entry : ∀ a b : Fin w,
            L_E.prod a b = MvPolynomial.map Polynomial.C (L_F.prod a b) := by
          intro a b
          rw [hle]
          exact (congrArg (fun M => M a b) (hmp L_F)).symm
        unfold ROABP.evalPoly liftEps
        simp only [B_eps, map_sum, map_mul, MvPolynomial.map_C]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        change MvPolynomial.C (Polynomial.C (B.srcVec a)) * L_E.prod a b *
            MvPolynomial.C (Polynomial.C (B.sinkVec b)) =
          MvPolynomial.C (Polynomial.C (B.srcVec a)) *
            MvPolynomial.map Polynomial.C (L_F.prod a b) *
            MvPolynomial.C (Polynomial.C (B.sinkVec b))
        rw [hprod_entry a b]
      rw [hEvalLift]
      exact borderZeroApprox_liftEps f

end Cslib.Circuits.Arithmetic.BorderDepthThree
