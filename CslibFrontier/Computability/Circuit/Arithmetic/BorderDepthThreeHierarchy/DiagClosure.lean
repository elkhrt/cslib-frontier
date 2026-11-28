/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.SumProduct
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure properties of diagonal circuits and border diagonal circuits

This module establishes the algebraic and differential closure properties of depth-three diagonal
circuits (`Σ∧Σ`) and their border closure (`HasBorderDiag`) over characteristic-zero fields:

* `lagrangeBasis`, `lagrange_pow_interp`, and `lagrange_power_product_identity`: Lagrange
  interpolation on `{0, ..., N}` yields a universal identity expressing any product of powers
  `u^{e₁} * v^{e₂}` as an `F`-linear combination of `e₁ + e₂ + 1` powers `(u + j • v)^{e₁ + e₂}`.
* `DiagCircuit.mulCirc` and `DiagCircuit.mulCirc_spec`: closure of diagonal circuits under
  multiplication with size `s₁ * s₂ * (E₁ + E₂ + 1)` and exponent bound `E₁ + E₂`.
* `DiagRatio.addRatio` and `DiagRatio.addRatio_spec`: exact cross-multiplied addition of ratios
  of diagonal circuits.
* `DiagCircuit.extractZCoeff` and `DiagCircuit.extractZCoeff_spec`: univariate coefficient
  extraction via Lagrange interpolation along the parameter grid.
* `DiagCircuit.derivY`, `derivZPoly`, `DiagCircuit.derivZ`, and `DiagCircuit.deriv_spec`: closure
  of diagonal circuits under variable and parameter differentiation.
* `hasBorderDiag_closure_rules`: closure of `HasBorderDiag` under constants, variables, scalar
  multiples, addition, subtraction, multiplication, and partial derivatives.
* `mvPolyEpsOrder` and `border_diag_ratio_distributes`: leading-order stripping and distribution
  of border limits across diagonal circuit ratios.

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.lagrangeBasis`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.mulCirc`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagRatio.addRatio`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.extractZCoeff`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.derivY`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.derivZ`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.mvPolyEpsOrder`

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.lagrange_power_product_identity`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.mulCirc_spec`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.extractZCoeff_spec`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DiagCircuit.deriv_spec`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.hasBorderDiag_closure_rules`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.border_diag_ratio_distributes`
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

/-! ## 1. Lagrange Grid Interpolation and Power-Product Identity -/

/-- Univariate Lagrange basis polynomial `∏_{u ≠ j} ((j - u)⁻¹ * (X - u))` on `{0, ..., N}`. -/
noncomputable def lagrangeBasis (F : Type*) [Field F] (N : ℕ) (j : Fin (N + 1)) : Polynomial F :=
  ∏ u ∈ (Finset.univ : Finset (Fin (N + 1))).erase j,
    Polynomial.C (((j.val : F) - (u.val : F))⁻¹) * (Polynomial.X - Polynomial.C (u.val : F))

/-- Degree bound `(lagrangeBasis F N j).natDegree ≤ N`. -/
theorem lagrangeBasis_natDegree_le (F : Type*) [Field F] (N : ℕ) (j : Fin (N + 1)) :
    (lagrangeBasis F N j).natDegree ≤ N := by
  unfold lagrangeBasis
  have hprod : ∀ (S : Finset (Fin (N + 1))),
      (∏ u ∈ S, (Polynomial.C (((j.val : F) - (u.val : F))⁻¹) *
        (Polynomial.X - Polynomial.C (u.val : F)))).natDegree ≤ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine le_trans Polynomial.natDegree_mul_le ?_
      have hlin : (Polynomial.C (((j.val : F) - (a.val : F))⁻¹) *
          (Polynomial.X - Polynomial.C (a.val : F))).natDegree ≤ 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
      omega
  have hcard : ((Finset.univ : Finset (Fin (N + 1))).erase j).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  exact (hprod _).trans hcard.le

/-- `lagrangeBasis F N j` evaluates to `1` at `(j.val : F)` in characteristic zero. -/
theorem lagrangeBasis_eval_self (F : Type*) [Field F] [CharZero F] (N : ℕ) (j : Fin (N + 1)) :
    (lagrangeBasis F N j).eval (j.val : F) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun u hu => ?_
  have hne : j ≠ u := (Finset.ne_of_mem_erase hu).symm
  have hsub_ne : (j.val : F) - (u.val : F) ≠ 0 := by
    intro h0
    have heq : (j.val : F) = (u.val : F) := sub_eq_zero.mp h0
    exact hne (Fin.ext (Nat.cast_injective heq))
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact inv_mul_cancel₀ hsub_ne

/-- `lagrangeBasis F N j` evaluates to `0` at `(u.val : F)` whenever `u ≠ j`. -/
theorem lagrangeBasis_eval_ne (F : Type*) [Field F] (N : ℕ) {j u : Fin (N + 1)} (hne : u ≠ j) :
    (lagrangeBasis F N j).eval (u.val : F) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩) ?_
  simp

/-- Exact Lagrange expansion of `X ^ m` (`m ≤ N`) on `{0, 1, ..., N}` in characteristic zero. -/
theorem lagrange_pow_interp (F : Type*) [Field F] [CharZero F] {N m : ℕ} (hm : m ≤ N) :
    (Polynomial.X : Polynomial F) ^ m =
      ∑ j : Fin (N + 1), Polynomial.C ((j.val : F) ^ m) * lagrangeBasis F N j := by
  classical
  let LHS : Polynomial F := Polynomial.X ^ m
  let RHS : Polynomial F :=
    ∑ j : Fin (N + 1), Polynomial.C ((j.val : F) ^ m) * lagrangeBasis F N j
  have hLHS_deg : LHS.natDegree ≤ N := by
    dsimp [LHS]; rw [Polynomial.natDegree_X_pow]; exact hm
  have hRHS_deg : RHS.natDegree ≤ N := by
    dsimp [RHS]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact lagrangeBasis_natDegree_le F N j
  have hEvalEq : ∀ u : Fin (N + 1), LHS.eval (u.val : F) = RHS.eval (u.val : F) := by
    intro u
    dsimp [LHS, RHS]
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single u]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_self F N u, mul_one]
    · intro j _ hjne
      rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval_ne F N hjne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  by_contra hNe
  let pts : Finset F := Finset.univ.image fun u : Fin (N + 1) => (u.val : F)
  have hpts_card : pts.card = N + 1 := by
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => Fin.ext (Nat.cast_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hsub : pts ⊆ (LHS - RHS).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hNe),
      Polynomial.IsRoot.def, Polynomial.eval_sub, hEvalEq u, sub_self]
  have hdeg_diff : (LHS - RHS).natDegree ≤ N :=
    le_trans (Polynomial.natDegree_sub_le LHS RHS) (max_le hLHS_deg hRHS_deg)
  have hcard_le : pts.card ≤ N :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hdeg_diff))
  omega

/-- Coefficient orthogonality of `lagrangeBasis F N j`:
`∑_{j ≤ N} (j : F)^m * (lagrangeBasis F N j).coeff e = δ_{m, e}` for all `m ≤ N`. -/
theorem lagrange_coeff_orthogonality (F : Type*) [Field F] [CharZero F]
    {N m : ℕ} (hm : m ≤ N) (e : ℕ) :
    (∑ j : Fin (N + 1), (j.val : F) ^ m * (lagrangeBasis F N j).coeff e) =
      if m = e then 1 else 0 := by
  have h := congrArg (fun p : Polynomial F => p.coeff e) (lagrange_pow_interp F hm)
  rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff] at h
  have hsum : (∑ b : Fin (N + 1), (Polynomial.C ((b.val : F) ^ m) * lagrangeBasis F N b).coeff e) =
      ∑ j : Fin (N + 1), (j.val : F) ^ m * (lagrangeBasis F N j).coeff e :=
    Finset.sum_congr rfl fun j _ => Polynomial.coeff_C_mul _
  rw [hsum] at h
  by_cases hme : m = e
  · subst hme; simpa using h.symm
  · rw [ite_eq_right (Ne.symm hme)] at h; rw [ite_eq_right hme]; exact h.symm

/-- **Universal Bivariate Power-Product Identity**:
Over a characteristic-zero field `F` and any commutative `F`-algebra `B`, every product of powers
`u^{e₁} * v^{e₂}` equals an explicit `F`-linear combination of `e₁ + e₂ + 1` powers
`(u + j • v)^{e₁ + e₂}`. -/
theorem lagrange_power_product_identity {F B : Type*} [Field F] [CharZero F]
    [CommRing B] [Algebra F B] (e₁ e₂ : ℕ) (u v : B) :
    u ^ e₁ * v ^ e₂ =
      ∑ j : Fin (e₁ + e₂ + 1),
        (((lagrangeBasis F (e₁ + e₂) j).coeff e₂ * (((e₁ + e₂).choose e₂ : F)⁻¹))) •
          (u + (j.val : F) • v) ^ (e₁ + e₂) := by
  let N := e₁ + e₂
  have hsum : (∑ j : Fin (N + 1),
      ((lagrangeBasis F N j).coeff e₂) • (u + (j.val : F) • v) ^ N) =
      ((N.choose e₂ : ℕ) : F) • (u ^ e₁ * v ^ e₂) := by
    have hexp : ∀ j : Fin (N + 1),
        (u + (j.val : F) • v) ^ N =
          ∑ m ∈ Finset.range (N + 1),
            (((j.val : F) ^ m * (N.choose m : F))) • (u ^ (N - m) * v ^ m) := by
      intro j
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Algebra.smul_def, mul_pow, map_mul, map_pow, map_natCast]
      ring
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (N + 1),
        (∑ j : Fin (N + 1),
          ((lagrangeBasis F N j).coeff e₂) •
            ((((j.val : F) ^ m * (N.choose m : F))) • (u ^ (N - m) * v ^ m))) =
        (if m = e₂ then ((N.choose e₂ : ℕ) : F) • (u ^ e₁ * v ^ e₂) else 0) := by
      intro m hm
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp_rw [smul_smul]
      have hfactor : (∑ j : Fin (N + 1),
          ((lagrangeBasis F N j).coeff e₂ * ((j.val : F) ^ m * (N.choose m : F))) •
            (u ^ (N - m) * v ^ m)) =
          ((∑ j : Fin (N + 1), (j.val : F) ^ m * (lagrangeBasis F N j).coeff e₂) *
            (N.choose m : F)) • (u ^ (N - m) * v ^ m) := by
        rw [Finset.sum_mul, ← Finset.sum_smul]
        refine congrArg (· • _) (Finset.sum_congr rfl fun j _ => by ring)
      rw [hfactor, lagrange_coeff_orthogonality F hm_le e₂]
      by_cases hme : m = e₂
      · subst hme
        have hsub : N - m = e₁ := by dsimp [N]; omega
        rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, hsub]
      · rw [ite_eq_right hme, ite_eq_right hme, zero_mul, zero_smul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (N + 1)) e₂]
    have he₂_mem : e₂ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by dsimp [N]; omega)
    rw [ite_eq_left he₂_mem]
  have hch_pos : 0 < N.choose e₂ := Nat.choose_pos (by dsimp [N]; omega)
  have hch_ne : ((N.choose e₂ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)
  have hmul := congrArg (fun x : B => (((N.choose e₂ : ℕ) : F)⁻¹) • x) hsum
  rw [Finset.smul_sum, inv_smul_smul₀ hch_ne] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

/-! ## 2. Basic Constructors and Algebraic Closure of `DiagCircuit` -/

/-- Constant `0` `DiagCircuit` of size `0`. -/
def DiagCircuit.zeroCirc (R : Type*) (n : ℕ) : DiagCircuit R n 0 where
  terms := Fin.elim0

/-- Constant `c : R` `DiagCircuit` of size `1` and `maxExp = 0`. -/
def DiagCircuit.constCirc {R : Type*} [Zero R] (n : ℕ) (c : R) : DiagCircuit R n 1 where
  terms := fun _ => { coeff := c, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } }

/-- Constant `1` `DiagCircuit` of size `1` and `maxExp = 0`. -/
def DiagCircuit.oneCirc (R : Type*) [Zero R] [One R] (n : ℕ) : DiagCircuit R n 1 :=
  DiagCircuit.constCirc n 1

/-- Single variable `X_v` as a `DiagCircuit` of size `1` and `maxExp = 1`. -/
def DiagCircuit.varCirc (R : Type*) [Zero R] [One R] (n : ℕ) (v : Fin n) : DiagCircuit R n 1 where
  terms := fun _ =>
    { coeff := 1
      exp := 1
      base := { constCoeff := 0, linCoeff := fun w => if w = v then 1 else 0 } }

/-- Basic evaluation and exponent specifications of `zeroCirc`, `constCirc`, and `oneCirc`. -/
theorem DiagCircuit.basic_circ_specs {R : Type*} [CommSemiring R] (n : ℕ) (c : R) :
    (DiagCircuit.zeroCirc R n).evalPoly = 0 ∧
    (DiagCircuit.constCirc n c).evalPoly = MvPolynomial.C c ∧
    (DiagCircuit.constCirc n c).maxExp = 0 ∧
    (DiagCircuit.oneCirc R n).evalPoly = 1 ∧
    (DiagCircuit.oneCirc R n).maxExp = 0 := by
  refine ⟨by simp [DiagCircuit.zeroCirc, DiagCircuit.evalPoly], ?_, ?_, ?_, ?_⟩
  · simp [DiagCircuit.constCirc, DiagCircuit.evalPoly, DiagTerm.evalPoly]
  · simp [DiagCircuit.constCirc, DiagCircuit.maxExp]
  · simp [DiagCircuit.oneCirc, DiagCircuit.constCirc, DiagCircuit.evalPoly, DiagTerm.evalPoly]
  · simp [DiagCircuit.oneCirc, DiagCircuit.constCirc, DiagCircuit.maxExp]

/-- Evaluation and exponent specification of `DiagCircuit.varCirc`. -/
theorem DiagCircuit.varCirc_spec {R : Type*} [CommSemiring R] {n : ℕ} (v : Fin n) :
    (DiagCircuit.varCirc R n v).evalPoly = MvPolynomial.X v ∧
    (DiagCircuit.varCirc R n v).maxExp = 1 := by
  refine ⟨?_, by simp [DiagCircuit.varCirc, DiagCircuit.maxExp]⟩
  unfold DiagCircuit.varCirc DiagCircuit.evalPoly DiagTerm.evalPoly AffineForm.evalPoly
  rw [Fin.sum_univ_one]
  dsimp only
  rw [pow_one, map_one, one_mul, map_zero, zero_add, Finset.sum_eq_single v]
  · simp
  · intro w _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ v) hnot

/-- Multiply every term coefficient of `D : DiagCircuit R n s` by a scalar `c : R`. -/
def DiagCircuit.scaleScalar {R : Type*} [Mul R] {n s : ℕ}
    (c : R) (D : DiagCircuit R n s) : DiagCircuit R n s where
  terms := fun i => { (D.terms i) with coeff := c * (D.terms i).coeff }

/-- `DiagCircuit.scaleScalar` preserves `maxExp` and scales `evalPoly` by `MvPolynomial.C c`. -/
theorem DiagCircuit.scaleScalar_spec {R : Type*} [CommSemiring R] {n s : ℕ}
    (c : R) (D : DiagCircuit R n s) :
    (D.scaleScalar c).maxExp = D.maxExp ∧
    (D.scaleScalar c).evalPoly = MvPolynomial.C c * D.evalPoly := by
  refine ⟨rfl, ?_⟩
  unfold DiagCircuit.scaleScalar DiagCircuit.evalPoly DiagTerm.evalPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [MvPolynomial.C_mul, mul_assoc]

/-- Direct sum `D₁ + D₂` of two `DiagCircuit`s of sizes `s₁` and `s₂`. -/
def DiagCircuit.addCirc {R : Type*} {n s₁ s₂ : ℕ}
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂) : DiagCircuit R n (s₁ + s₂) where
  terms := Fin.append D₁.terms D₂.terms

/-- `DiagCircuit.addCirc` computes `D₁.evalPoly + D₂.evalPoly` with
`maxExp ≤ max D₁.maxExp D₂.maxExp`. -/
theorem DiagCircuit.addCirc_spec {R : Type*} [CommSemiring R] {n s₁ s₂ : ℕ}
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂) :
    (D₁.addCirc D₂).evalPoly = D₁.evalPoly + D₂.evalPoly ∧
    (D₁.addCirc D₂).maxExp ≤ max D₁.maxExp D₂.maxExp := by
  refine ⟨?_, ?_⟩
  · unfold DiagCircuit.addCirc DiagCircuit.evalPoly
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · unfold DiagCircuit.addCirc DiagCircuit.maxExp
    rw [Finset.sup_le_iff]
    intro idx _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [Fin.append_left]
      exact le_max_of_le_left
        (Finset.le_sup (f := fun i : Fin s₁ => (D₁.terms i).exp) (Finset.mem_univ i))
    · simp only [Fin.append_right]
      exact le_max_of_le_right
        (Finset.le_sup (f := fun j : Fin s₂ => (D₂.terms j).exp) (Finset.mem_univ j))

/-- Subtraction `D₁ - D₂` of two `DiagCircuit`s over a commutative ring. -/
def DiagCircuit.subCirc {R : Type*} [CommRing R] {n s₁ s₂ : ℕ}
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂) : DiagCircuit R n (s₁ + s₂) :=
  D₁.addCirc (D₂.scaleScalar (-1))

/-- `DiagCircuit.subCirc` computes `D₁.evalPoly - D₂.evalPoly` with
`maxExp ≤ max D₁.maxExp D₂.maxExp`. -/
theorem DiagCircuit.subCirc_spec {R : Type*} [CommRing R] {n s₁ s₂ : ℕ}
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂) :
    (D₁.subCirc D₂).evalPoly = D₁.evalPoly - D₂.evalPoly ∧
    (D₁.subCirc D₂).maxExp ≤ max D₁.maxExp D₂.maxExp := by
  unfold DiagCircuit.subCirc
  rcases D₁.addCirc_spec (D₂.scaleScalar (-1)) with ⟨hE, hM⟩
  rcases D₂.scaleScalar_spec (-1) with ⟨hSM, hSE⟩
  rw [hSM] at hM
  refine ⟨?_, hM⟩
  rw [hE, hSE, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

/-- Pad `D : DiagCircuit R n m₁` to size `m₂` with zero terms. -/
def DiagCircuit.padTo {R : Type*} [Zero R] {n m₁ : ℕ} (m₂ : ℕ)
    (D : DiagCircuit R n m₁) : DiagCircuit R n m₂ where
  terms := fun idx =>
    if h : idx.val < m₁ then D.terms ⟨idx.val, h⟩
    else { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } }

/-- Specification of `DiagCircuit.padTo` when `m₁ ≤ m₂`: preserves `evalPoly` and `maxExp ≤ E`. -/
theorem DiagCircuit.padTo_spec {R : Type*} [CommSemiring R] {n m₁ m₂ E : ℕ}
    (hm : m₁ ≤ m₂) (D : DiagCircuit R n m₁) (hExp : D.maxExp ≤ E) :
    (D.padTo m₂).evalPoly = D.evalPoly ∧ (D.padTo m₂).maxExp ≤ E := by
  refine ⟨?_, ?_⟩
  · unfold DiagCircuit.padTo DiagCircuit.evalPoly
    have hdisj : Disjoint (Finset.univ.filter fun idx : Fin m₂ => idx.val < m₁)
        (Finset.univ.filter fun idx : Fin m₂ => ¬idx.val < m₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have huniv : (Finset.univ : Finset (Fin m₂)) =
        (Finset.univ.filter fun idx : Fin m₂ => idx.val < m₁) ∪
          (Finset.univ.filter fun idx : Fin m₂ => ¬idx.val < m₁) := by
      ext idx; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    rw [huniv, Finset.sum_union hdisj]
    have hz0 : (∑ x ∈ Finset.univ.filter (fun idx : Fin m₂ => ¬idx.val < m₁),
        (if h : x.val < m₁ then D.terms ⟨x.val, h⟩
         else { coeff := 0, exp := 0,
                base := { constCoeff := 0, linCoeff := fun _ => 0 } }).evalPoly) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [dite_eq_right (Finset.mem_filter.mp hx).2]; simp [DiagTerm.evalPoly]
    rw [hz0, add_zero]
    let emb : Fin m₁ ↪ Fin m₂ :=
      ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩,
       fun i₁ i₂ h => Fin.ext (congrArg (Fin.val : Fin m₂ → ℕ) h)⟩
    have hmap_eq : (Finset.univ.filter fun idx : Fin m₂ => idx.val < m₁) =
        Finset.univ.map emb := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨idx.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
    rw [hmap_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hemb : (emb i).val = i.val := rfl
    simp only [hemb, i.isLt, ↓reduceDIte]
  · unfold DiagCircuit.padTo DiagCircuit.maxExp
    rw [Finset.sup_le_iff]; intro idx _; dsimp only
    split_ifs with h
    · exact le_trans
        (Finset.le_sup (f := fun i : Fin m₁ => (D.terms i).exp)
          (Finset.mem_univ (⟨idx.val, h⟩ : Fin m₁))) hExp
    · exact Nat.zero_le _

/-- Fold `m` `DiagCircuit R n s` circuits into a flat `DiagCircuit R n (m * s)`. -/
def DiagCircuit.sumFin {R : Type*} {n s m : ℕ}
    (Ds : Fin m → DiagCircuit R n s) : DiagCircuit R n (m * s) where
  terms := fun idx =>
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 => by
      have hlt := idx.isLt; simp [hs0] at hlt
    (Ds ⟨idx.val / s, (Nat.div_lt_iff_lt_mul hs).mpr idx.isLt⟩).terms
      ⟨idx.val % s, Nat.mod_lt idx.val hs⟩

/-- Specification of `DiagCircuit.sumFin`: computes `∑ j : Fin m, (Ds j).evalPoly` and preserves
`maxExp ≤ E`. -/
theorem DiagCircuit.sumFin_spec {R : Type*} [CommSemiring R] {n s m E : ℕ}
    (Ds : Fin m → DiagCircuit R n s) (hExp : ∀ j : Fin m, (Ds j).maxExp ≤ E) :
    (DiagCircuit.sumFin Ds).evalPoly = ∑ j : Fin m, (Ds j).evalPoly ∧
    (DiagCircuit.sumFin Ds).maxExp ≤ E := by
  refine ⟨?_, ?_⟩
  · by_cases hs0 : s = 0
    · subst hs0
      have hEmp : IsEmpty (Fin (m * 0)) := ⟨fun idx => by have h := idx.isLt; simp at h⟩
      simp [DiagCircuit.evalPoly]
    · have hs : 0 < s := Nat.pos_of_ne_zero hs0
      let ePair : (Fin m × Fin s) ≃ Fin (m * s) :=
        { toFun := fun ⟨j, i⟩ => ⟨j.val * s + i.val, by
            have h1 : j.val * s + i.val < (j.val + 1) * s := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right s j.isLt)⟩
          invFun := fun idx =>
            (⟨idx.val / s, (Nat.div_lt_iff_lt_mul hs).mpr idx.isLt⟩,
             ⟨idx.val % s, Nat.mod_lt idx.val hs⟩)
          left_inv := fun ⟨j, i⟩ => by
            have hd : (j.val * s + i.val) / s = j.val := by
              rw [show j.val * s = s * j.val by ring, Nat.mul_add_div hs,
                Nat.div_eq_of_lt i.isLt, add_zero]
            have hm : (j.val * s + i.val) % s = i.val := by
              rw [show j.val * s = s * j.val by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            ext <;> dsimp <;> simp [hd, hm]
          right_inv := fun idx => by
            ext; dsimp
            have h := Nat.div_add_mod idx.val s
            linarith }
      unfold DiagCircuit.evalPoly
      change (∑ idx : Fin (m * s), ((DiagCircuit.sumFin Ds).terms idx).evalPoly) = _
      rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hinv : ePair.symm (ePair (j, i)) = (j, i) := ePair.symm_apply_apply _
      have hd : (⟨(ePair (j, i)).val / s,
          (Nat.div_lt_iff_lt_mul hs).mpr (ePair (j, i)).isLt⟩ : Fin m) = j :=
        congrArg Prod.fst hinv
      have hm : (⟨(ePair (j, i)).val % s, Nat.mod_lt (ePair (j, i)).val hs⟩ : Fin s) = i :=
        congrArg Prod.snd hinv
      unfold DiagCircuit.sumFin
      dsimp only
      rw [hd, hm]
  · unfold DiagCircuit.sumFin DiagCircuit.maxExp
    rw [Finset.sup_le_iff]; intro idx _; dsimp only
    exact le_trans
      (Finset.le_sup (f := fun i : Fin s => ((Ds _).terms i).exp) (Finset.mem_univ _)) (hExp _)

/-- Multiply `D₁ : DiagCircuit R n s₁` (`maxExp ≤ E₁`) and `D₂ : DiagCircuit R n s₂` (`maxExp ≤ E₂`)
into a `DiagCircuit R n (s₁ * s₂ * (E₁ + E₂ + 1))` using `lagrange_power_product_identity`. -/
noncomputable def DiagCircuit.mulCirc (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s₁ s₂ : ℕ} (E₁ E₂ : ℕ)
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂) :
    DiagCircuit R n (s₁ * s₂ * (E₁ + E₂ + 1)) where
  terms := fun idx =>
    let K := E₁ + E₂ + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero fun hs₂0 => by
      have hidx := idx.isLt; simp [hs₂0] at hidx
    have hs₂K_pos : 0 < s₂ * K := Nat.mul_pos hs₂_pos hK_pos
    let i₁ : Fin s₁ := ⟨idx.val / (s₂ * K), by
      have hidx := idx.isLt
      rw [Nat.div_lt_iff_lt_mul hs₂K_pos]
      simpa [Nat.mul_assoc] using hidx⟩
    let rem := idx.val % (s₂ * K)
    let i₂ : Fin s₂ := ⟨rem / K, by
      have hrem : rem < s₂ * K := Nat.mod_lt _ hs₂K_pos
      rwa [Nat.div_lt_iff_lt_mul hK_pos]⟩
    let jVal := rem % K
    let T₁ := D₁.terms i₁
    let T₂ := D₂.terms i₂
    let N_pair := T₁.exp + T₂.exp
    if hj : jVal ≤ N_pair then
      let w_F : F :=
        (lagrangeBasis F N_pair ⟨jVal, Nat.lt_succ_of_le hj⟩).coeff T₂.exp *
          ((N_pair.choose T₂.exp : F)⁻¹)
      { coeff := algebraMap F R w_F * (T₁.coeff * T₂.coeff)
        exp := N_pair
        base := T₁.base.addScale (jVal : F) T₂.base }
    else
      { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } }

/-- **Diagonal Circuit Multiplication**:
Whenever `D₁.maxExp ≤ E₁` and `D₂.maxExp ≤ E₂`, `D₁.mulCirc F E₁ E₂ D₂` has size
`s₁ * s₂ * (E₁ + E₂ + 1)`, `maxExp ≤ E₁ + E₂`, and computes `D₁.evalPoly * D₂.evalPoly`. -/
theorem DiagCircuit.mulCirc_spec (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s₁ s₂ E₁ E₂ : ℕ}
    (D₁ : DiagCircuit R n s₁) (D₂ : DiagCircuit R n s₂)
    (hE₁ : D₁.maxExp ≤ E₁) (hE₂ : D₂.maxExp ≤ E₂) :
    (D₁.mulCirc F E₁ E₂ D₂).evalPoly = D₁.evalPoly * D₂.evalPoly ∧
    (D₁.mulCirc F E₁ E₂ D₂).maxExp ≤ E₁ + E₂ := by
  have hexp₁ : ∀ i₁ : Fin s₁, (D₁.terms i₁).exp ≤ E₁ := fun i₁ =>
    le_trans (Finset.le_sup (f := fun i : Fin s₁ => (D₁.terms i).exp) (Finset.mem_univ i₁)) hE₁
  have hexp₂ : ∀ i₂ : Fin s₂, (D₂.terms i₂).exp ≤ E₂ := fun i₂ =>
    le_trans (Finset.le_sup (f := fun i : Fin s₂ => (D₂.terms i).exp) (Finset.mem_univ i₂)) hE₂
  refine ⟨?_, ?_⟩
  · by_cases hs₂0 : s₂ = 0
    · subst hs₂0
      have hEmp : IsEmpty (Fin (s₁ * 0 * (E₁ + E₂ + 1))) :=
        ⟨fun idx => by have h := idx.isLt; simp at h⟩
      simp [DiagCircuit.evalPoly]
    have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero hs₂0
    let K := E₁ + E₂ + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hs₂K_pos : 0 < s₂ * K := Nat.mul_pos hs₂_pos hK_pos
    let eTriple : (Fin s₁ × Fin s₂ × Fin K) ≃ Fin (s₁ * s₂ * K) :=
      { toFun := fun ⟨i₁, i₂, j⟩ =>
          ⟨i₁.val * (s₂ * K) + (i₂.val * K + j.val), by
            have h1 : i₂.val * K + j.val < s₂ * K := by
              have ha : i₂.val * K + j.val < (i₂.val + 1) * K := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right K i₂.isLt)
            have h2 : i₁.val * (s₂ * K) + (i₂.val * K + j.val) < (i₁.val + 1) * (s₂ * K) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h3 := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right (s₂ * K) i₁.isLt)
            simpa [Nat.mul_assoc] using h3⟩
        invFun := fun idx =>
          (⟨idx.val / (s₂ * K), by
              rw [Nat.div_lt_iff_lt_mul hs₂K_pos]
              simpa [Nat.mul_assoc] using idx.isLt⟩,
           ⟨(idx.val % (s₂ * K)) / K, by
              rw [Nat.div_lt_iff_lt_mul hK_pos]
              exact Nat.mod_lt _ hs₂K_pos⟩,
           ⟨(idx.val % (s₂ * K)) % K, Nat.mod_lt _ hK_pos⟩)
        left_inv := fun ⟨i₁, i₂, j⟩ => by
          have h1 : i₂.val * K + j.val < s₂ * K := by
            have ha : i₂.val * K + j.val < (i₂.val + 1) * K := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right K i₂.isLt)
          have hd1 : (i₁.val * (s₂ * K) + (i₂.val * K + j.val)) / (s₂ * K) = i₁.val := by
            rw [show i₁.val * (s₂ * K) = (s₂ * K) * i₁.val by ring, Nat.mul_add_div hs₂K_pos,
              Nat.div_eq_of_lt h1, add_zero]
          have hm1 :
              (i₁.val * (s₂ * K) + (i₂.val * K + j.val)) % (s₂ * K) = i₂.val * K + j.val := by
            rw [show i₁.val * (s₂ * K) = (s₂ * K) * i₁.val by ring, Nat.mul_add_mod,
              Nat.mod_eq_of_lt h1]
          have hd2 : (i₂.val * K + j.val) / K = i₂.val := by
            rw [show i₂.val * K = K * i₂.val by ring, Nat.mul_add_div hK_pos,
              Nat.div_eq_of_lt j.isLt, add_zero]
          have hm2 : (i₂.val * K + j.val) % K = j.val := by
            rw [show i₂.val * K = K * i₂.val by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          ext <;> dsimp <;> simp [hd1, hm1, hd2, hm2]
        right_inv := fun idx => by
          ext
          dsimp
          have hrem := Nat.div_add_mod (idx.val % (s₂ * K)) K
          have hfull := Nat.div_add_mod idx.val (s₂ * K)
          linarith }
    unfold DiagCircuit.evalPoly
    change (∑ idx : Fin (s₁ * s₂ * K), ((D₁.mulCirc F E₁ E₂ D₂).terms idx).evalPoly) = _
    rw [← Equiv.sum_comp eTriple, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    let T₁ := D₁.terms i₁
    let T₂ := D₂.terms i₂
    let N_pair := T₁.exp + T₂.exp
    have hN_le : N_pair ≤ E₁ + E₂ := Nat.add_le_add (hexp₁ i₁) (hexp₂ i₂)
    have hterm_eq : ∀ j : Fin K,
        ((D₁.mulCirc F E₁ E₂ D₂).terms (eTriple (i₁, i₂, j))).evalPoly =
          if hj : j.val ≤ N_pair then
            MvPolynomial.C (T₁.coeff * T₂.coeff) *
              ((((lagrangeBasis F N_pair ⟨j.val, Nat.lt_succ_of_le hj⟩).coeff T₂.exp *
                  ((N_pair.choose T₂.exp : F)⁻¹))) •
                (T₁.base.evalPoly + (j.val : F) • T₂.base.evalPoly) ^ N_pair)
          else 0 := by
      intro j
      have h_inv : eTriple.symm (eTriple (i₁, i₂, j)) = (i₁, i₂, j) := eTriple.symm_apply_apply _
      have hd1 : (⟨(eTriple (i₁, i₂, j)).val / (s₂ * (E₁ + E₂ + 1)),
          (Nat.div_lt_iff_lt_mul hs₂K_pos).mpr
            (Nat.lt_of_lt_of_eq (eTriple (i₁, i₂, j)).isLt
              (Nat.mul_assoc s₁ s₂ K))⟩ : Fin s₁) = i₁ :=
        congrArg (fun p => p.1) h_inv
      have hd2 : (⟨((eTriple (i₁, i₂, j)).val % (s₂ * (E₁ + E₂ + 1))) / (E₁ + E₂ + 1),
          (Nat.div_lt_iff_lt_mul hK_pos).mpr (Nat.mod_lt _ hs₂K_pos)⟩ : Fin s₂) = i₂ :=
        congrArg (fun p => p.2.1) h_inv
      have hm2 : ((eTriple (i₁, i₂, j)).val % (s₂ * (E₁ + E₂ + 1))) % (E₁ + E₂ + 1) = j.val :=
        congrArg (fun p => p.2.2.val) h_inv
      unfold DiagCircuit.mulCirc
      dsimp only
      rw [hd1, hd2]
      generalize ((eTriple (i₁, i₂, j)).val % (s₂ * (E₁ + E₂ + 1))) % (E₁ + E₂ + 1) = jv at hm2 ⊢
      subst hm2
      by_cases hj : j.val ≤ N_pair
      · rw [dite_eq_left hj, dite_eq_left hj]
        unfold DiagTerm.evalPoly
        dsimp only [T₁, T₂, N_pair]
        have hsmul_F : ∀ (c : F) (P : MvPolynomial (Fin n) R),
            c • P = MvPolynomial.C (algebraMap F R c) * P := by
          intro c P; rw [Algebra.smul_def]; rfl
        rw [AffineForm.evalPoly_addScale, mul_comm (algebraMap F R _) _,
          MvPolynomial.C_mul, mul_assoc, hsmul_F _ (_ ^ _)]
      · rw [dite_eq_right hj, dite_eq_right hj]
        simp [DiagTerm.evalPoly]
    simp_rw [hterm_eq]
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin K => j.val ≤ N_pair)
        (Finset.univ.filter fun j : Fin K => ¬j.val ≤ N_pair) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have huniv : (Finset.univ : Finset (Fin K)) =
        (Finset.univ.filter fun j : Fin K => j.val ≤ N_pair) ∪
          (Finset.univ.filter fun j : Fin K => ¬j.val ≤ N_pair) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    rw [huniv, Finset.sum_union hdisj]
    have hhigh0 : (∑ x ∈ Finset.univ.filter (fun j : Fin K => ¬j.val ≤ N_pair),
        if hj : x.val ≤ N_pair then
          MvPolynomial.C (T₁.coeff * T₂.coeff) *
            ((((lagrangeBasis F N_pair ⟨x.val, Nat.lt_succ_of_le hj⟩).coeff T₂.exp *
                ((N_pair.choose T₂.exp : F)⁻¹))) •
              (T₁.base.evalPoly + (x.val : F) • T₂.base.evalPoly) ^ N_pair)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [dite_eq_right (Finset.mem_filter.mp hx).2]
    rw [hhigh0, add_zero]
    have hbij : (∑ x ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ N_pair),
        if hj : x.val ≤ N_pair then
          MvPolynomial.C (T₁.coeff * T₂.coeff) *
            ((((lagrangeBasis F N_pair ⟨x.val, Nat.lt_succ_of_le hj⟩).coeff T₂.exp *
                ((N_pair.choose T₂.exp : F)⁻¹))) •
              (T₁.base.evalPoly + (x.val : F) • T₂.base.evalPoly) ^ N_pair)
        else 0) =
        MvPolynomial.C (T₁.coeff * T₂.coeff) *
          ∑ j' : Fin (N_pair + 1),
            ((((lagrangeBasis F N_pair j').coeff T₂.exp * ((N_pair.choose T₂.exp : F)⁻¹))) •
              (T₁.base.evalPoly + (j'.val : F) • T₂.base.evalPoly) ^ N_pair) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun (x : Fin K) (hx : x ∈ Finset.univ.filter fun j : Fin K => j.val ≤ N_pair) =>
          (⟨x.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2⟩ : Fin (N_pair + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ heq => Fin.ext (congrArg (Fin.val : Fin (N_pair + 1) → ℕ) heq))
        (fun j' _ => ⟨⟨j'.val, by dsimp [K]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j'.isLt⟩, rfl⟩)
        (fun x hx => by rw [dite_eq_left (Finset.mem_filter.mp hx).2])
    rw [hbij,
      ← lagrange_power_product_identity (F := F) T₁.exp T₂.exp T₁.base.evalPoly T₂.base.evalPoly]
    unfold DiagTerm.evalPoly
    dsimp [T₁, T₂]
    rw [MvPolynomial.C_mul]
    ring
  · unfold DiagCircuit.maxExp DiagCircuit.mulCirc
    rw [Finset.sup_le_iff]
    intro idx _
    dsimp only
    split_ifs with hj
    · dsimp only
      exact Nat.add_le_add (hexp₁ _) (hexp₂ _)
    · exact Nat.zero_le _

/-- Cross-multiplied addition `(P₁ / Q₁) + (P₂ / Q₂) = (P₁ Q₂ + P₂ Q₁) / (Q₁ Q₂)` of
`DiagRatio`s. -/
noncomputable def DiagRatio.addRatio (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n sP₁ sQ₁ sP₂ sQ₂ : ℕ}
    (EP₁ EQ₁ EP₂ EQ₂ : ℕ)
    (R₁ : DiagRatio R n sP₁ sQ₁) (R₂ : DiagRatio R n sP₂ sQ₂) :
    DiagRatio R n
      (sP₁ * sQ₂ * (EP₁ + EQ₂ + 1) + sP₂ * sQ₁ * (EP₂ + EQ₁ + 1))
      (sQ₁ * sQ₂ * (EQ₁ + EQ₂ + 1)) where
  num := (R₁.num.mulCirc F EP₁ EQ₂ R₂.den).addCirc (R₂.num.mulCirc F EP₂ EQ₁ R₁.den)
  den := R₁.den.mulCirc F EQ₁ EQ₂ R₂.den

/-- Exact cross-multiplied faithfulness and exponent bound of `DiagRatio.addRatio`. -/
theorem DiagRatio.addRatio_spec (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n sP₁ sQ₁ sP₂ sQ₂ EP₁ EQ₁ EP₂ EQ₂ : ℕ}
    (R₁ : DiagRatio R n sP₁ sQ₁) (R₂ : DiagRatio R n sP₂ sQ₂)
    (hEP₁ : R₁.num.maxExp ≤ EP₁) (hEQ₁ : R₁.den.maxExp ≤ EQ₁)
    (hEP₂ : R₂.num.maxExp ≤ EP₂) (hEQ₂ : R₂.den.maxExp ≤ EQ₂) :
    let Rsum := R₁.addRatio F EP₁ EQ₁ EP₂ EQ₂ R₂
    Rsum.num.evalPoly = R₁.num.evalPoly * R₂.den.evalPoly + R₂.num.evalPoly * R₁.den.evalPoly ∧
    Rsum.den.evalPoly = R₁.den.evalPoly * R₂.den.evalPoly ∧
    Rsum.num.maxExp ≤ max (EP₁ + EQ₂) (EP₂ + EQ₁) ∧
    Rsum.den.maxExp ≤ EQ₁ + EQ₂ := by
  dsimp only [DiagRatio.addRatio]
  rcases DiagCircuit.mulCirc_spec F R₁.num R₂.den hEP₁ hEQ₂ with ⟨hE1, hM1⟩
  rcases DiagCircuit.mulCirc_spec F R₂.num R₁.den hEP₂ hEQ₁ with ⟨hE2, hM2⟩
  rcases DiagCircuit.mulCirc_spec F R₁.den R₂.den hEQ₁ hEQ₂ with ⟨hEd, hMd⟩
  rcases (R₁.num.mulCirc F EP₁ EQ₂ R₂.den).addCirc_spec
      (R₂.num.mulCirc F EP₂ EQ₁ R₁.den) with ⟨haE, haM⟩
  exact ⟨by rw [haE, hE1, hE2], hEd, le_trans haM (max_le_max hM1 hM2), hMd⟩

/-! ## 3. Parameter-Degree Bounds, Coefficient Extraction, and Differentiation -/

/-- Syntactic parameter-degree bound on `D : DiagCircuit (Polynomial R) n s`:
every `coeff` has degree `≤ C_z` and every `base` affine form has degree `≤ B_z`. -/
def DiagCircuit.HasZDegBound {R : Type*} [Semiring R] {n s : ℕ}
    (C_z B_z : ℕ) (D : DiagCircuit (Polynomial R) n s) : Prop :=
  ∀ i : Fin s,
    (D.terms i).coeff.natDegree ≤ C_z ∧
    (D.terms i).base.constCoeff.natDegree ≤ B_z ∧
    ∀ w : Fin n, ((D.terms i).base.linCoeff w).natDegree ≤ B_z

/-- Any `D : DiagCircuit (Polynomial R) n s` with `D.maxExp ≤ E` and `D.HasZDegBound C_z B_z`
computes a polynomial whose univariate coefficient degree in every monomial is at most
`C_z + E * B_z`. -/
theorem DiagCircuit.natDegree_coeff_evalPoly_le {R : Type*} [CommRing R] {n s E C_z B_z : ℕ}
    {D : DiagCircuit (Polynomial R) n s} (hExp : D.maxExp ≤ E)
    (hZ : D.HasZDegBound C_z B_z) (α : Fin n →₀ ℕ) :
    (D.evalPoly.coeff α).natDegree ≤ C_z + E * B_z := by
  have hPolyZ : ∀ {P Q : MvPolynomial (Fin n) (Polynomial R)} {d₁ d₂ : ℕ},
      (∀ β, (P.coeff β).natDegree ≤ d₁) →
      (∀ β, (Q.coeff β).natDegree ≤ d₂) →
      ∀ β, ((P * Q).coeff β).natDegree ≤ d₁ + d₂ := by
    intro P Q d₁ d₂ hP hQ β
    classical
    rw [MvPolynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hP p.1) (hQ p.2))
  have hBaseZ : ∀ (L : AffineForm (Polynomial R) n),
      L.constCoeff.natDegree ≤ B_z →
      (∀ w, (L.linCoeff w).natDegree ≤ B_z) →
      ∀ β, (L.evalPoly.coeff β).natDegree ≤ B_z := by
    intro L hc hl β
    classical
    unfold AffineForm.evalPoly
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · split_ifs <;> [exact hc; simp]
    · rw [MvPolynomial.coeff_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
        mul_ite, mul_one, mul_zero]
      split_ifs <;> [exact hl w; simp]
  have hPowZ : ∀ (L : AffineForm (Polynomial R) n) (m : ℕ),
      L.constCoeff.natDegree ≤ B_z →
      (∀ w, (L.linCoeff w).natDegree ≤ B_z) →
      ∀ β, ((L.evalPoly ^ m).coeff β).natDegree ≤ m * B_z := by
    intro L m hc hl
    induction m with
    | zero =>
      intro β; rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro β; rw [pow_succ, Nat.succ_mul]
      exact hPolyZ ih (hBaseZ L hc hl) β
  unfold DiagCircuit.evalPoly
  rw [MvPolynomial.coeff_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rcases hZ i with ⟨hci, hbc, hbl⟩
  have hei : (D.terms i).exp ≤ E :=
    le_trans (Finset.le_sup (f := fun j : Fin s => (D.terms j).exp) (Finset.mem_univ i)) hExp
  unfold DiagTerm.evalPoly
  rw [MvPolynomial.coeff_C_mul]
  refine le_trans Polynomial.natDegree_mul_le ?_
  have hp := hPowZ (D.terms i).base (D.terms i).exp hbc hbl α
  have hm : (D.terms i).exp * B_z ≤ E * B_z := Nat.mul_le_mul_right B_z hei
  omega

/-- Extract the `e`-th parameter coefficient of `D : DiagCircuit (Polynomial R) n s` into a
parameter-free `DiagCircuit R n ((N_z + 1) * s)` by Lagrange interpolation on `{0, ..., N_z}`. -/
noncomputable def DiagCircuit.extractZCoeff (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s : ℕ}
    (N_z e : ℕ) (D : DiagCircuit (Polynomial R) n s) :
    DiagCircuit R n ((N_z + 1) * s) :=
  DiagCircuit.sumFin fun j : Fin (N_z + 1) =>
    let evZ : Polynomial R →+* R :=
      Polynomial.eval₂RingHom (RingHom.id R) (algebraMap F R (j.val : F))
    (D.mapRing evZ).scaleScalar (algebraMap F R ((lagrangeBasis F N_z j).coeff e))

/-- **Parameter Coefficient Extraction for Diagonal Circuits**:
Whenever `D.maxExp ≤ E` and `D.HasZDegBound C_z B_z` with `C_z + E * B_z ≤ N_z`,
`D.extractZCoeff F N_z e` has size `(N_z + 1) * s`, `maxExp ≤ E`, and computes
`epsCoeff e D.evalPoly`. -/
theorem DiagCircuit.extractZCoeff_spec (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s E C_z B_z N_z : ℕ}
    (D : DiagCircuit (Polynomial R) n s) (hExp : D.maxExp ≤ E)
    (hZ : D.HasZDegBound C_z B_z) (hN_z : C_z + E * B_z ≤ N_z) (e : ℕ) :
    (D.extractZCoeff F N_z e).evalPoly = epsCoeff e D.evalPoly ∧
    (D.extractZCoeff F N_z e).maxExp ≤ E := by
  unfold DiagCircuit.extractZCoeff
  have hpiece_exp : ∀ j : Fin (N_z + 1),
      ((D.mapRing (Polynomial.eval₂RingHom (RingHom.id R) (algebraMap F R (j.val : F)))).scaleScalar
        (algebraMap F R ((lagrangeBasis F N_z j).coeff e))).maxExp ≤ E := by
    intro j
    rw [((D.mapRing _).scaleScalar_spec _).1, (D.evalPoly_mapRing _).1]
    exact hExp
  rcases DiagCircuit.sumFin_spec _ hpiece_exp with ⟨hSumE, hSumM⟩
  refine ⟨?_, hSumM⟩
  rw [hSumE]
  ext1 α
  rw [MvPolynomial.coeff_sum, coeff_epsCoeff]
  let p : Polynomial R := D.evalPoly.coeff α
  have hp_deg : p.natDegree ≤ N_z :=
    le_trans (D.natDegree_coeff_evalPoly_le hExp hZ α) hN_z
  have hterm : ∀ j : Fin (N_z + 1),
      (((D.mapRing
          (Polynomial.eval₂RingHom (RingHom.id R) (algebraMap F R (j.val : F)))).scaleScalar
        (algebraMap F R ((lagrangeBasis F N_z j).coeff e))).evalPoly).coeff α =
      algebraMap F R ((lagrangeBasis F N_z j).coeff e) *
        p.eval₂ (RingHom.id R) (algebraMap F R (j.val : F)) := by
    intro j
    rw [((D.mapRing _).scaleScalar_spec _).2, (D.evalPoly_mapRing _).2,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    rfl
  simp_rw [hterm]
  have hp_sum : p = ∑ m ∈ Finset.range (N_z + 1), Polynomial.C (p.coeff m) * Polynomial.X ^ m := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k ≤ N_z
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hne; exact ite_eq_right hne.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg (Nat.lt_of_not_le hk))
      · intro m hm
        have hlt : m ≤ N_z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact ite_eq_right (by omega)
  have hev : ∀ j : Fin (N_z + 1),
      p.eval₂ (RingHom.id R) (algebraMap F R (j.val : F)) =
        ∑ m ∈ Finset.range (N_z + 1), p.coeff m * algebraMap F R ((j.val : F) ^ m) := by
    intro j
    conv_lhs => rw [hp_sum]
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_pow]
  simp_rw [hev, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (N_z + 1),
      (∑ j : Fin (N_z + 1),
        algebraMap F R ((lagrangeBasis F N_z j).coeff e) *
          (p.coeff m * algebraMap F R ((j.val : F) ^ m))) =
      if m = e then p.coeff e else 0 := by
    intro m hm
    have hm_le : m ≤ N_z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpull : (∑ j : Fin (N_z + 1),
        algebraMap F R ((lagrangeBasis F N_z j).coeff e) *
          (p.coeff m * algebraMap F R ((j.val : F) ^ m))) =
        p.coeff m * algebraMap F R
          (∑ j : Fin (N_z + 1), (j.val : F) ^ m * (lagrangeBasis F N_z j).coeff e) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [hpull, lagrange_coeff_orthogonality F hm_le e]
    by_cases hme : m = e
    · subst hme; simp
    · simp [hme]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (N_z + 1)) e]
  by_cases he_le : e ≤ N_z
  · rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le he_le))]
  · rw [ite_eq_right (by rw [Finset.mem_range]; omega)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt hp_deg (Nat.lt_of_not_le he_le))).symm

/-- Differentiate `D : DiagCircuit S n s` with respect to variable `X_v` in size `s`. -/
def DiagCircuit.derivY {S : Type*} [CommSemiring S] {n s : ℕ}
    (v : Fin n) (D : DiagCircuit S n s) : DiagCircuit S n s where
  terms := fun i =>
    let T := D.terms i
    match T.exp with
    | 0 => { coeff := 0, exp := 0, base := T.base }
    | e' + 1 =>
      { coeff := T.coeff * ((e' + 1 : ℕ) : S) * T.base.linCoeff v
        exp := e'
        base := T.base }

/-- Formal parameter derivation on `MvPolynomial (Fin n) (Polynomial R)`, differentiating every
coefficient polynomial via `Polynomial.derivative`. -/
noncomputable def derivZPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin n) (Polynomial R)) : MvPolynomial (Fin n) (Polynomial R) :=
  ∑ α ∈ P.support, MvPolynomial.monomial α (Polynomial.derivative (P.coeff α))

/-- Coefficient formula and Leibniz derivation rules for `derivZPoly`. -/
theorem derivZPoly_rules {R : Type*} [CommRing R] {n : ℕ} :
    (∀ (P : MvPolynomial (Fin n) (Polynomial R)) (α : Fin n →₀ ℕ),
      (derivZPoly P).coeff α = Polynomial.derivative (P.coeff α)) ∧
    (∀ p : Polynomial R, derivZPoly (MvPolynomial.C p : MvPolynomial (Fin n) (Polynomial R)) =
      MvPolynomial.C (Polynomial.derivative p)) ∧
    (∀ w : Fin n, derivZPoly (MvPolynomial.X w : MvPolynomial (Fin n) (Polynomial R)) = 0) ∧
    (∀ P Q : MvPolynomial (Fin n) (Polynomial R),
      derivZPoly (P + Q) = derivZPoly P + derivZPoly Q) ∧
    (∀ P Q : MvPolynomial (Fin n) (Polynomial R),
      derivZPoly (P * Q) = derivZPoly P * Q + P * derivZPoly Q) := by
  classical
  have hcoeff : ∀ (P : MvPolynomial (Fin n) (Polynomial R)) (α : Fin n →₀ ℕ),
      (derivZPoly P).coeff α = Polynomial.derivative (P.coeff α) := by
    intro P α
    unfold derivZPoly
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ P.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hα, Polynomial.derivative_zero]
      · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
  refine ⟨hcoeff, ?_, ?_, ?_, ?_⟩
  · intro p; ext1 α
    rw [hcoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp
  · intro w; ext1 α
    rw [hcoeff, MvPolynomial.X, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  · intro P Q; ext1 α
    rw [hcoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff, hcoeff, map_add]
  · intro P Q; ext1 α
    rw [hcoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.derivative_mul, hcoeff, hcoeff]

/-- Differentiate an `AffineForm (Polynomial R) n` coefficient-wise with respect to the
univariate parameter. -/
noncomputable def AffineForm.derivZ {R : Type*} [CommSemiring R] {n : ℕ}
    (L : AffineForm (Polynomial R) n) : AffineForm (Polynomial R) n where
  constCoeff := Polynomial.derivative L.constCoeff
  linCoeff := fun w => Polynomial.derivative (L.linCoeff w)

/-- Differentiate `D : DiagCircuit (Polynomial R) n s` (`maxExp ≤ E`) with respect to the
univariate parameter in size `s * (E + 2)`. -/
noncomputable def DiagCircuit.derivZ (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s : ℕ} (E : ℕ)
    (D : DiagCircuit (Polynomial R) n s) : DiagCircuit (Polynomial R) n (s * (E + 2)) :=
  DiagCircuit.sumFin fun i : Fin s =>
    let T := D.terms i
    let head : DiagCircuit (Polynomial R) n 1 :=
      { terms := fun _ => { coeff := Polynomial.derivative T.coeff, exp := T.exp, base := T.base } }
    match T.exp with
    | 0 => head.padTo (E + 2)
    | e' + 1 =>
      let dBase : DiagCircuit (Polynomial R) n 1 :=
        { terms := fun _ =>
            { coeff := T.coeff * ((e' + 1 : ℕ) : Polynomial R)
              exp := 1
              base := T.base.derivZ } }
      let pBase : DiagCircuit (Polynomial R) n 1 :=
        { terms := fun _ => { coeff := 1, exp := e', base := T.base } }
      if 1 ≤ E then
        (head.addCirc (dBase.mulCirc F 1 (E - 1) pBase)).padTo (E + 2)
      else
        head.padTo (E + 2)

/-- **Differentiation of Diagonal Circuits**:
1. `(D.derivY v).evalPoly = MvPolynomial.pderiv v D.evalPoly`, `(D.derivY v).maxExp ≤ D.maxExp`,
   and `derivY` preserves base parameter-degree `B_z` while increasing coefficient degree by
   at most `B_z`.
2. Whenever `D.maxExp ≤ E`, `(D.derivZ F E).evalPoly = derivZPoly D.evalPoly`,
   `(D.derivZ F E).maxExp ≤ E`, and `derivZ` preserves `HasZDegBound C_z B_z`. -/
theorem DiagCircuit.deriv_spec (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s E C_z B_z : ℕ}
    (D_any : DiagCircuit R n s)
    (D_z : DiagCircuit (Polynomial R) n s) (hExp : D_z.maxExp ≤ E) :
    (∀ v : Fin n,
      (D_any.derivY v).evalPoly = MvPolynomial.pderiv v D_any.evalPoly ∧
      (D_any.derivY v).maxExp ≤ D_any.maxExp ∧
      (D_z.HasZDegBound C_z B_z → (D_z.derivY v).HasZDegBound (C_z + B_z) B_z)) ∧
    ((D_z.derivZ F E).evalPoly = derivZPoly D_z.evalPoly ∧
     (D_z.derivZ F E).maxExp ≤ E ∧
     (D_z.HasZDegBound C_z B_z → (D_z.derivZ F E).HasZDegBound C_z B_z)) := by
  have hpderiv_pow : ∀ (v : Fin n) (L : AffineForm R n) (m : ℕ),
      MvPolynomial.pderiv v (L.evalPoly ^ m) =
        match m with
        | 0 => 0
        | e' + 1 =>
          MvPolynomial.C (((e' + 1 : ℕ) : R) * L.linCoeff v) * L.evalPoly ^ e' := by
    intro v L m
    induction m with
    | zero => simp
    | succ e' ih =>
      rw [pow_succ, Derivation.leibniz]
      cases e' with
      | zero =>
        rw [AffineForm.pderiv_evalPoly]
        simp
      | succ e'' =>
        rw [ih, AffineForm.pderiv_evalPoly]
        simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, MvPolynomial.C_add, MvPolynomial.C_mul,
          map_one, pow_succ]
        ring
  have hderivZ_both : (D_z.derivZ F E).evalPoly = derivZPoly D_z.evalPoly ∧
      (D_z.derivZ F E).maxExp ≤ E := by
    rcases derivZPoly_rules (R := R) (n := n) with ⟨_, hdC, hdX, hdAdd, hdMul⟩
    have hd1 : derivZPoly (1 : MvPolynomial (Fin n) (Polynomial R)) = 0 := by
      simpa using hdC 1
    have hdAff : ∀ L : AffineForm (Polynomial R) n,
        derivZPoly L.evalPoly = L.derivZ.evalPoly := by
      intro L
      unfold AffineForm.evalPoly AffineForm.derivZ
      rw [hdAdd, hdC]
      congr 1
      have hsum : ∀ (S : Finset (Fin n)),
          derivZPoly (∑ w ∈ S, MvPolynomial.C (L.linCoeff w) * MvPolynomial.X w) =
            ∑ w ∈ S, MvPolynomial.C (Polynomial.derivative (L.linCoeff w)) * MvPolynomial.X w := by
        intro S
        induction S using Finset.induction_on with
        | empty => ext1 α; rw [(derivZPoly_rules (R := R) (n := n)).1]; simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hdAdd, ih, hdMul, hdC, hdX,
            mul_zero, add_zero]
      exact hsum Finset.univ
    have hdPow : ∀ (L : AffineForm (Polynomial R) n) (m : ℕ),
        derivZPoly (L.evalPoly ^ m) =
          match m with
          | 0 => 0
          | e' + 1 =>
            MvPolynomial.C ((e' + 1 : ℕ) : Polynomial R) *
              L.derivZ.evalPoly * L.evalPoly ^ e' := by
      intro L m
      induction m with
      | zero => rw [pow_zero, hd1]
      | succ e' ih =>
        rw [pow_succ, hdMul, hdAff]
        cases e' with
        | zero => simp [hd1]
        | succ e'' =>
          rw [ih]
          simp only [Nat.cast_add, Nat.cast_one, MvPolynomial.C_add, map_one, pow_succ]
          ring
    let singleFn : Fin s → DiagCircuit (Polynomial R) n (E + 2) := fun i =>
      let T := D_z.terms i
      let head : DiagCircuit (Polynomial R) n 1 :=
        { terms := fun _ =>
            { coeff := Polynomial.derivative T.coeff, exp := T.exp, base := T.base } }
      match T.exp with
      | 0 => head.padTo (E + 2)
      | e' + 1 =>
        let dBase : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ =>
              { coeff := T.coeff * ((e' + 1 : ℕ) : Polynomial R)
                exp := 1
                base := T.base.derivZ } }
        let pBase : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ => { coeff := 1, exp := e', base := T.base } }
        if 1 ≤ E then
          (head.addCirc (dBase.mulCirc F 1 (E - 1) pBase)).padTo (E + 2)
        else
          head.padTo (E + 2)
    have hsingle : ∀ i : Fin s,
        (singleFn i).evalPoly = derivZPoly (D_z.terms i).evalPoly ∧
        (singleFn i).maxExp ≤ E := by
      intro i
      have hei : (D_z.terms i).exp ≤ E :=
        le_trans (Finset.le_sup (f := fun j : Fin s => (D_z.terms j).exp) (Finset.mem_univ i)) hExp
      dsimp only [singleFn]
      cases hm : (D_z.terms i).exp with
      | zero =>
        let head0 : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ =>
              { coeff := Polynomial.derivative (D_z.terms i).coeff
                exp := 0
                base := (D_z.terms i).base } }
        have hh0_M : head0.maxExp ≤ E := by simp [head0, DiagCircuit.maxExp]
        rcases head0.padTo_spec (m₂ := E + 2) (by omega) hh0_M with ⟨hpE, hpM⟩
        refine ⟨?_, hpM⟩
        rw [hpE]
        unfold DiagTerm.evalPoly
        rw [hm, pow_zero, mul_one, hdC]
        simp [head0, DiagCircuit.evalPoly, DiagTerm.evalPoly]
      | succ e' =>
        rw [hm] at hei
        have hE_pos : 1 ≤ E := by omega
        have he'_le : e' ≤ E - 1 := by omega
        dsimp only
        rw [ite_eq_left hE_pos]
        let head1 : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ =>
              { coeff := Polynomial.derivative (D_z.terms i).coeff
                exp := e' + 1
                base := (D_z.terms i).base } }
        let dBase : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ =>
              { coeff := (D_z.terms i).coeff * ((e' + 1 : ℕ) : Polynomial R)
                exp := 1
                base := (D_z.terms i).base.derivZ } }
        let pBase : DiagCircuit (Polynomial R) n 1 :=
          { terms := fun _ => { coeff := 1, exp := e', base := (D_z.terms i).base } }
        have hdB_exp : dBase.maxExp ≤ 1 := by simp [dBase, DiagCircuit.maxExp]
        have hpB_exp : pBase.maxExp ≤ E - 1 := by
          simpa [pBase, DiagCircuit.maxExp] using he'_le
        rcases DiagCircuit.mulCirc_spec F dBase pBase hdB_exp hpB_exp with ⟨hmE, hmM⟩
        rcases head1.addCirc_spec (dBase.mulCirc F 1 (E - 1) pBase) with ⟨haE, haM⟩
        have hcombM : (head1.addCirc (dBase.mulCirc F 1 (E - 1) pBase)).maxExp ≤ E := by
          refine le_trans haM (max_le ?_ (by omega))
          simpa [head1, DiagCircuit.maxExp] using hei
        rcases (head1.addCirc (dBase.mulCirc F 1 (E - 1) pBase)).padTo_spec
          (m₂ := E + 2) (by omega) hcombM with ⟨hpE, hpM⟩
        refine ⟨?_, hpM⟩
        rw [hpE, haE, hmE]
        unfold DiagTerm.evalPoly
        rw [hm, hdMul, hdC, hdPow]
        simp only [DiagCircuit.evalPoly, Fin.sum_univ_one, DiagTerm.evalPoly, head1, dBase, pBase,
          pow_one, map_one, one_mul, MvPolynomial.C_mul]
        ring
    have hsum_deriv : derivZPoly D_z.evalPoly = ∑ i : Fin s, derivZPoly (D_z.terms i).evalPoly := by
      unfold DiagCircuit.evalPoly
      have hfin : ∀ (S : Finset (Fin s)),
          derivZPoly (∑ i ∈ S, (D_z.terms i).evalPoly) =
            ∑ i ∈ S, derivZPoly (D_z.terms i).evalPoly := by
        intro S
        induction S using Finset.induction_on with
        | empty => ext1 α; rw [(derivZPoly_rules (R := R) (n := n)).1]; simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hdAdd, ih]
      exact hfin Finset.univ
    rcases DiagCircuit.sumFin_spec singleFn (fun i => (hsingle i).2) with ⟨hsE, hsM⟩
    change (DiagCircuit.sumFin singleFn).evalPoly = derivZPoly D_z.evalPoly ∧
      (DiagCircuit.sumFin singleFn).maxExp ≤ E
    refine ⟨?_, hsM⟩
    rw [hsE, hsum_deriv]
    exact Finset.sum_congr rfl fun i _ => (hsingle i).1
  refine ⟨fun v => ⟨?_, ?_, ?_⟩, hderivZ_both.1, hderivZ_both.2, ?_⟩
  · unfold DiagCircuit.derivY DiagCircuit.evalPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rcases hexp : (D_any.terms i).exp with _ | e'
    · simp only [hexp, DiagTerm.evalPoly, pow_zero, mul_one, MvPolynomial.pderiv_C, map_zero]
    · simp only [hexp, DiagTerm.evalPoly]
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
        hpderiv_pow v (D_any.terms i).base (e' + 1)]
      dsimp only
      simp only [MvPolynomial.C_mul, Nat.cast_add, Nat.cast_one]
      ring
  · rw [DiagCircuit.maxExp, Finset.sup_le_iff]
    intro i _
    have hi : (D_any.terms i).exp ≤ D_any.maxExp :=
      Finset.le_sup (f := fun j : Fin s => (D_any.terms j).exp) (Finset.mem_univ i)
    unfold DiagCircuit.derivY
    dsimp only
    rcases hexp : (D_any.terms i).exp with _ | e'
    · simp
    · dsimp only; simp only [hexp] at hi; omega
  · intro hZ i
    rcases hZ i with ⟨hci, hbc, hbl⟩
    unfold DiagCircuit.derivY
    dsimp only
    rcases hexp : (D_z.terms i).exp with _ | e'
    · exact ⟨by simp, hbc, hbl⟩
    · refine ⟨?_, hbc, hbl⟩
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : ((D_z.terms i).coeff * ((e' + 1 : ℕ) : Polynomial R)).natDegree ≤ C_z := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hnat : (((e' + 1 : ℕ) : Polynomial R)).natDegree = 0 := Polynomial.natDegree_natCast _
        omega
      exact Nat.add_le_add h1 (hbl v)
  · intro hZ idx
    have hpadZ : ∀ {a b : ℕ} (C₀ : DiagCircuit (Polynomial R) n a),
        C₀.HasZDegBound C_z B_z → (C₀.padTo b).HasZDegBound C_z B_z := by
      intro a b C₀ h idx'
      unfold DiagCircuit.padTo; dsimp only
      split_ifs with hlt
      · exact h ⟨idx'.val, hlt⟩
      · simp
    have haddZ : ∀ {a b : ℕ}
        (C₁ : DiagCircuit (Polynomial R) n a) (C₂ : DiagCircuit (Polynomial R) n b),
        C₁.HasZDegBound C_z B_z → C₂.HasZDegBound C_z B_z →
        (C₁.addCirc C₂).HasZDegBound C_z B_z := by
      intro a b C₁ C₂ h₁ h₂ idx'
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx'
      · simpa [DiagCircuit.addCirc, Fin.append_left] using h₁ i
      · simpa [DiagCircuit.addCirc, Fin.append_right] using h₂ j
    have hderiv_le : ∀ {p : Polynomial R} {m : ℕ},
        p.natDegree ≤ m → (Polynomial.derivative p).natDegree ≤ m :=
      fun hp => le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) hp)
    have hsingleZ : ∀ i : Fin s,
        (let T := D_z.terms i
         let head : DiagCircuit (Polynomial R) n 1 :=
           { terms := fun _ =>
               { coeff := Polynomial.derivative T.coeff, exp := T.exp, base := T.base } }
         match T.exp with
         | 0 => head.padTo (E + 2)
         | e' + 1 =>
           let dBase : DiagCircuit (Polynomial R) n 1 :=
             { terms := fun _ =>
                 { coeff := T.coeff * ((e' + 1 : ℕ) : Polynomial R)
                   exp := 1
                   base := T.base.derivZ } }
           let pBase : DiagCircuit (Polynomial R) n 1 :=
             { terms := fun _ => { coeff := 1, exp := e', base := T.base } }
           if 1 ≤ E then
             (head.addCirc (dBase.mulCirc F 1 (E - 1) pBase)).padTo (E + 2)
           else
             head.padTo (E + 2)).HasZDegBound C_z B_z := by
      intro i
      rcases hZ i with ⟨hci, hbc, hbl⟩
      dsimp only
      cases hm : (D_z.terms i).exp with
      | zero =>
        exact hpadZ _ fun _ => ⟨hderiv_le hci, hbc, hbl⟩
      | succ e' =>
        dsimp only
        split_ifs with hE_pos
        · refine hpadZ _ (haddZ _ _ (fun _ => ⟨hderiv_le hci, hbc, hbl⟩) fun idx' => ?_)
          unfold DiagCircuit.mulCirc
          dsimp only
          split_ifs with hj
          · have halg_deg : ∀ c : F, (algebraMap F (Polynomial R) c).natDegree = 0 := by
              intro c
              have heq : algebraMap F (Polynomial R) c = Polynomial.C (algebraMap F R c) := rfl
              rw [heq, Polynomial.natDegree_C]
            refine ⟨?_, ?_, fun w => ?_⟩
            · refine le_trans Polynomial.natDegree_mul_le ?_
              rw [halg_deg, zero_add, mul_one]
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_natCast, add_zero]; exact hci
            · unfold AffineForm.addScale AffineForm.derivZ; dsimp only
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (hderiv_le hbc) ?_)
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [halg_deg, zero_add]; exact hbc
            · unfold AffineForm.addScale AffineForm.derivZ; dsimp only
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (hderiv_le (hbl w)) ?_)
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [halg_deg, zero_add]; exact hbl w
          · simp
        · exact hpadZ _ fun _ => ⟨hderiv_le hci, hbc, hbl⟩
    unfold DiagCircuit.derivZ DiagCircuit.sumFin
    exact hsingleZ _ _

/-- `DiagCircuit.mulCirc` preserves `HasZDegBound`, adding coefficient degrees and preserving
the base degree bound `B`. -/
theorem DiagCircuit.mulCirc_hasZDegBound (F : Type*) [Field F] [CharZero F]
    {R : Type*} [CommRing R] [Algebra F R] {n s₁ s₂ E₁ E₂ C₁ C₂ B : ℕ}
    {D₁ : DiagCircuit (Polynomial R) n s₁} {D₂ : DiagCircuit (Polynomial R) n s₂}
    (hZ₁ : D₁.HasZDegBound C₁ B) (hZ₂ : D₂.HasZDegBound C₂ B) :
    (D₁.mulCirc F E₁ E₂ D₂).HasZDegBound (C₁ + C₂) B := by
  intro idx
  unfold DiagCircuit.mulCirc
  dsimp only
  have h0 : ∀ c : F, (algebraMap F (Polynomial R) c).natDegree = 0 := by
    intro c
    have heq : algebraMap F (Polynomial R) c = Polynomial.C (algebraMap F R c) := rfl
    rw [heq, Polynomial.natDegree_C]
  split_ifs with hj
  · rcases hZ₁ _ with ⟨hc₁, hbc₁, hbl₁⟩
    rcases hZ₂ _ with ⟨hc₂, hbc₂, hbl₂⟩
    refine ⟨?_, ?_, fun w => ?_⟩
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [h0, zero_add]
      exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hc₁ hc₂)
    · unfold AffineForm.addScale; dsimp only
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hbc₁ ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [h0, zero_add]; exact hbc₂
    · unfold AffineForm.addScale; dsimp only
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (hbl₁ w) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [h0, zero_add]; exact hbl₂ w
  · simp

/-! ## 4. Differential-Algebra Closure and Ratio Distribution for `HasBorderDiag` -/

/-- Differential-algebra closure of `HasBorderDiag` over a characteristic-zero field:
closed under constants, variables, scalar multiples, `+`, `-`, `*`, and `MvPolynomial.pderiv v`. -/
theorem hasBorderDiag_closure_rules {F : Type*} [Field F] [CharZero F] {n : ℕ} :
    (∀ c : F, HasBorderDiag F n 1 0 (MvPolynomial.C c)) ∧
    (∀ v : Fin n, HasBorderDiag F n 1 1 (MvPolynomial.X v)) ∧
    (∀ {s E : ℕ} (c : F) {P : MvPolynomial (Fin n) F},
      HasBorderDiag F n s E P → HasBorderDiag F n s E (MvPolynomial.C c * P)) ∧
    (∀ {s₁ s₂ E₁ E₂ : ℕ} {P₁ P₂ : MvPolynomial (Fin n) F},
      HasBorderDiag F n s₁ E₁ P₁ → HasBorderDiag F n s₂ E₂ P₂ →
      HasBorderDiag F n (s₁ + s₂) (max E₁ E₂) (P₁ + P₂) ∧
      HasBorderDiag F n (s₁ + s₂) (max E₁ E₂) (P₁ - P₂)) ∧
    (∀ {s₁ s₂ E₁ E₂ : ℕ} {P₁ P₂ : MvPolynomial (Fin n) F},
      HasBorderDiag F n s₁ E₁ P₁ → HasBorderDiag F n s₂ E₂ P₂ →
      HasBorderDiag F n (s₁ * s₂ * (E₁ + E₂ + 1)) (E₁ + E₂) (P₁ * P₂)) ∧
    (∀ {s E : ℕ} (v : Fin n) {P : MvPolynomial (Fin n) F},
      HasBorderDiag F n s E P → HasBorderDiag F n s E (MvPolynomial.pderiv v P)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨0, DiagCircuit.constCirc n (Polynomial.C c), ?_, ?_⟩
    · rw [(DiagCircuit.basic_circ_specs n (Polynomial.C c)).2.2.1]
    · rw [(DiagCircuit.basic_circ_specs n (Polynomial.C c)).2.1]
      simpa [BorderZeroApprox, liftEps] using
        borderZeroApprox_liftEps (MvPolynomial.C c : MvPolynomial (Fin n) F)
  · intro v
    refine ⟨0, DiagCircuit.varCirc (Polynomial F) n v, ?_, ?_⟩
    · rw [(DiagCircuit.varCirc_spec v).2]
    · rw [(DiagCircuit.varCirc_spec v).1]
      simpa [BorderZeroApprox, liftEps] using
        borderZeroApprox_liftEps (MvPolynomial.X v : MvPolynomial (Fin n) F)
  · intro s E c P ⟨M, D, hE, g, hg⟩
    refine ⟨M, D.scaleScalar (Polynomial.C c), ?_, MvPolynomial.C (Polynomial.C c) * g, ?_⟩
    · rw [(D.scaleScalar_spec _).1]; exact hE
    · rw [(D.scaleScalar_spec _).2, hg]
      simp only [liftEps, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]
      ring
  · intro s₁ s₂ E₁ E₂ P₁ P₂ ⟨M₁, D₁, hE₁, g₁, hg₁⟩ ⟨M₂, D₂, hE₂, g₂, hg₂⟩
    let D₁' := D₁.scaleScalar (Polynomial.X ^ M₂)
    let D₂' := D₂.scaleScalar (Polynomial.X ^ M₁)
    have hM₁' : D₁'.maxExp ≤ E₁ := by rw [(D₁.scaleScalar_spec _).1]; exact hE₁
    have hM₂' : D₂'.maxExp ≤ E₂ := by rw [(D₂.scaleScalar_spec _).1]; exact hE₂
    constructor
    · refine ⟨M₁ + M₂, D₁'.addCirc D₂',
        le_trans (D₁'.addCirc_spec D₂').2 (max_le_max hM₁' hM₂'),
        g₁ + g₂, ?_⟩
      rw [(D₁'.addCirc_spec D₂').1, (D₁.scaleScalar_spec _).2, (D₂.scaleScalar_spec _).2,
        hg₁, hg₂]
      simp only [liftEps, map_add, MvPolynomial.smul_eq_C_mul, pow_add, pow_one, MvPolynomial.C_mul]
      ring
    · refine ⟨M₁ + M₂, D₁'.subCirc D₂',
        le_trans (D₁'.subCirc_spec D₂').2 (max_le_max hM₁' hM₂'),
        g₁ - g₂, ?_⟩
      rw [(D₁'.subCirc_spec D₂').1, (D₁.scaleScalar_spec _).2, (D₂.scaleScalar_spec _).2,
        hg₁, hg₂]
      simp only [liftEps, map_sub, MvPolynomial.smul_eq_C_mul, pow_add, pow_one, MvPolynomial.C_mul]
      ring
  · intro s₁ s₂ E₁ E₂ P₁ P₂ ⟨M₁, D₁, hE₁, g₁, hg₁⟩ ⟨M₂, D₂, hE₂, g₂, hg₂⟩
    rcases DiagCircuit.mulCirc_spec F D₁ D₂ hE₁ hE₂ with ⟨hmE, hmM⟩
    refine ⟨M₁ + M₂, D₁.mulCirc F E₁ E₂ D₂, hmM,
      liftEps P₁ * g₂ + g₁ * liftEps P₂ + (Polynomial.X : Polynomial F) • (g₁ * g₂), ?_⟩
    rw [hmE, hg₁, hg₂]
    simp only [liftEps, map_mul, MvPolynomial.smul_eq_C_mul, pow_add, pow_one]
    ring
  · intro s E v P ⟨M, D, hE, g, hg⟩
    let D_dummy : DiagCircuit (Polynomial (Polynomial F)) n s :=
      { terms := fun _ =>
          { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } } }
    rcases (DiagCircuit.deriv_spec (E := 0) (C_z := 0) (B_z := 0) F D D_dummy
      (by simp [D_dummy, DiagCircuit.maxExp])).1 v with ⟨hdE, hdM, _⟩
    refine ⟨M, D.derivY v, le_trans hdM hE, MvPolynomial.pderiv v g, ?_⟩
    rw [hdE, hg, map_add]
    have hsmul_pderiv : ∀ (p : Polynomial F) (Q : MvPolynomial (Fin n) (Polynomial F)),
        MvPolynomial.pderiv v (p • Q) = p • MvPolynomial.pderiv v Q := by
      intro p Q
      rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
        smul_zero, add_zero, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul]
    have hlift_pderiv : ∀ Q : MvPolynomial (Fin n) F,
        MvPolynomial.pderiv v (liftEps Q) = liftEps (MvPolynomial.pderiv v Q) := by
      intro Q
      unfold liftEps
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add, map_add]
      | mul_X p w ihp =>
        rw [map_mul (MvPolynomial.map Polynomial.C), MvPolynomial.map_X,
          Derivation.leibniz, Derivation.leibniz, ihp, map_add]
        simp only [smul_eq_mul, map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_X]
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [Pi.single_eq_of_ne hwv]
    rw [hsmul_pderiv, hsmul_pderiv, hlift_pderiv P]

open scoped Classical in
/-- Minimum `ε`-order of a nonzero multivariate polynomial `P : MvPolynomial σ (Polynomial R)`. -/
noncomputable def mvPolyEpsOrder {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ (Polynomial R)) : ℕ :=
  let S_supp := (P.support.filter fun α => P.coeff α ≠ 0).image
    fun α => epsOrder (P.coeff α)
  if h : S_supp.Nonempty then S_supp.min' h else 0

/-- Decomposition `P = X^(mvPolyEpsOrder P) • P_tilde` with
`epsCoeff 0 P_tilde = epsCoeff (mvPolyEpsOrder P) P ≠ 0` and
`BorderApproximatesAt P (epsCoeff (mvPolyEpsOrder P) P) (mvPolyEpsOrder P)`. -/
theorem mvPolyEpsOrder_spec {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ (Polynomial R)} (hP : P ≠ 0) :
    let a := mvPolyEpsOrder P
    (∀ j < a, epsCoeff j P = 0) ∧
    epsCoeff a P ≠ 0 ∧
    BorderApproximatesAt P (epsCoeff a P) a ∧
    ∃ P_tilde : MvPolynomial σ (Polynomial R),
      P = (Polynomial.X ^ a : Polynomial R) • P_tilde ∧
      epsCoeff 0 P_tilde = epsCoeff a P := by
  classical
  let S_supp := (P.support.filter fun α => P.coeff α ≠ 0).image
    fun α => epsOrder (P.coeff α)
  have hNe : S_supp.Nonempty := by
    obtain ⟨α, hα⟩ : P.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hP; ext1 β
      by_contra hc
      have hmem : β ∈ P.support := MvPolynomial.mem_support_iff.mpr (by simpa using hc)
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    exact ⟨epsOrder (P.coeff α),
      Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, MvPolynomial.mem_support_iff.mp hα⟩, rfl⟩⟩
  have ha_def : mvPolyEpsOrder P = S_supp.min' hNe := by
    unfold mvPolyEpsOrder; exact dite_eq_left hNe
  dsimp only
  generalize ha_gen : mvPolyEpsOrder P = a
  rw [ha_gen] at ha_def
  have hvan : ∀ j < a, epsCoeff j P = 0 := by
    intro j hj
    ext1 α
    rw [coeff_epsCoeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hc0 : P.coeff α = 0
    · rw [hc0, Polynomial.coeff_zero]
    · have hmem : epsOrder (P.coeff α) ∈ S_supp :=
        Finset.mem_image.mpr
          ⟨α, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hc0, hc0⟩, rfl⟩
      have ha_le : a ≤ epsOrder (P.coeff α) := by
        rw [ha_def]; exact Finset.min'_le S_supp _ hmem
      have hspec := (epsOrder_spec hc0).1
      have hce := congrArg (fun p => p.coeff j) hspec
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at hce
      exact hce
  have hlead_ne : epsCoeff a P ≠ 0 := by
    have hmem : a ∈ S_supp := by rw [ha_def]; exact Finset.min'_mem S_supp hNe
    rcases Finset.mem_image.mp hmem with ⟨α, hαf, ha_α⟩
    have hc0 : P.coeff α ≠ 0 := (Finset.mem_filter.mp hαf).2
    intro h0
    have hc_eq : (epsCoeff a P).coeff α = 0 := by rw [h0]; simp
    rw [coeff_epsCoeff, ← ha_α] at hc_eq
    have hspec := epsOrder_spec hc0
    have hce := congrArg (fun p => p.coeff (epsOrder (P.coeff α))) hspec.1
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hce
    exact hspec.2 (hce.symm.trans hc_eq)
  have hB : BorderApproximatesAt P (epsCoeff a P) a :=
    (borderApproximatesAt_iff_epsCoeff P (epsCoeff a P) a).mpr ⟨hvan, rfl⟩
  let P_tilde : MvPolynomial σ (Polynomial R) :=
    ∑ α ∈ P.support, MvPolynomial.monomial α (polyShiftDown a (P.coeff α))
  refine ⟨hvan, hlead_ne, hB, P_tilde, ?_, ?_⟩
  · ext α j
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, P_tilde, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Polynomial.coeff_X_pow_mul']
    have hsum_α : (∑ x ∈ P.support,
        if x = α then polyShiftDown a (P.coeff x) else 0) =
        polyShiftDown a (P.coeff α) := by
      by_cases hα : α ∈ P.support
      · rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne; exact ite_eq_right hne
        · intro hnot; exact absurd hα hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hα]; simp [polyShiftDown]
        · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
    rw [hsum_α]
    by_cases hle : a ≤ j
    · rw [ite_eq_left hle, coeff_polyShiftDown, Nat.add_sub_of_le hle]
    · rw [ite_eq_right hle]
      have hj0 := congrArg (fun q : MvPolynomial σ R => q.coeff α) (hvan j (by omega))
      simpa using hj0
  · ext1 α
    simp only [coeff_epsCoeff, P_tilde, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ P.support
    · rw [Finset.sum_eq_single α]
      · simp [coeff_polyShiftDown]
      · intro β _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hα, Polynomial.coeff_zero, Polynomial.coeff_zero]
      · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))

/-- **Border Limit Distribution for Diagonal Circuit Ratios**:
If `D₁ : DiagCircuit (Polynomial F) n s₁` (`maxExp ≤ E₁`) and `D₂ : DiagCircuit (Polynomial F) n s₂`
(`maxExp ≤ E₂`) with `D₂.evalPoly ≠ 0` satisfy `den_rem * D₁.evalPoly = D₂.evalPoly * (den_rem *
liftEps f + ε • num_rem)` with `epsCoeff 0 den_rem ≠ 0`, then there exist `P_lim, Q_lim` with
`Q_lim ≠ 0`, `HasBorderDiag F n s₁ E₁ P_lim`, `HasBorderDiag F n s₂ E₂ Q_lim`, and
`P_lim = Q_lim * f`. -/
theorem border_diag_ratio_distributes {F : Type*} [Field F] {n s₁ s₂ E₁ E₂ : ℕ}
    (D₁ : DiagCircuit (Polynomial F) n s₁) (D₂ : DiagCircuit (Polynomial F) n s₂)
    (hE₁ : D₁.maxExp ≤ E₁) (hE₂ : D₂.maxExp ≤ E₂) (hD₂_ne : D₂.evalPoly ≠ 0)
    {den_rem num_rem : MvPolynomial (Fin n) (Polynomial F)} {f : MvPolynomial (Fin n) F}
    (hden0 : epsCoeff 0 den_rem ≠ 0)
    (hEq : den_rem * D₁.evalPoly =
      D₂.evalPoly * (den_rem * liftEps f + (Polynomial.X : Polynomial F) • num_rem)) :
    ∃ (P_lim Q_lim : MvPolynomial (Fin n) F),
      Q_lim ≠ 0 ∧
      HasBorderDiag F n s₁ E₁ P_lim ∧
      HasBorderDiag F n s₂ E₂ Q_lim ∧
      P_lim = Q_lim * f := by
  have heps0_hom : ∀ A B : MvPolynomial (Fin n) (Polynomial F),
      epsCoeff 0 (A * B) = epsCoeff 0 A * epsCoeff 0 B := by
    have hmap : ∀ Q : MvPolynomial (Fin n) (Polynomial F),
        epsCoeff 0 Q = MvPolynomial.map Polynomial.constantCoeff Q := by
      intro Q; ext1 α; rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.constantCoeff_apply]
    intro A B; rw [hmap, hmap, hmap, map_mul]
  rcases mvPolyEpsOrder_spec hD₂_ne with ⟨_, hQ_ne, hQ_B, Q_tilde, hQ_eq, hQ_t0⟩
  let a := mvPolyEpsOrder D₂.evalPoly
  have hQ_border : HasBorderDiag F n s₂ E₂ (epsCoeff a D₂.evalPoly) := ⟨a, D₂, hE₂, hQ_B⟩
  have hP_van : ∀ j < a, epsCoeff j D₁.evalPoly = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj_lt
      have hrhs_zero : epsCoeff j
          (D₂.evalPoly * (den_rem * liftEps f + (Polynomial.X : Polynomial F) • num_rem)) = 0 := by
        rw [hQ_eq, smul_mul_assoc]
        ext1 α
        rw [coeff_epsCoeff, MvPolynomial.coeff_smul, smul_eq_mul,
          Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
        simp
      have hlhs_zero : epsCoeff j (den_rem * D₁.evalPoly) = 0 := by rw [hEq, hrhs_zero]
      have hconv2 : epsCoeff j (den_rem * D₁.evalPoly) =
          ∑ u ∈ Finset.range (j + 1), epsCoeff u den_rem * epsCoeff (j - u) D₁.evalPoly := by
        classical
        ext1 α
        rw [coeff_epsCoeff, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_comm, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [coeff_epsCoeff, coeff_epsCoeff]
      rw [hconv2, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos j))] at hlhs_zero
      have herase0 : (∑ u ∈ (Finset.range (j + 1)).erase 0,
          epsCoeff u den_rem * epsCoeff (j - u) D₁.evalPoly) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases Finset.mem_erase.mp hu with ⟨hu0, hur⟩
        have hlt_u : j - u < j := by have := Finset.mem_range.mp hur; omega
        rw [ih (j - u) hlt_u (lt_trans hlt_u hj_lt), mul_zero]
      rw [herase0, add_zero, Nat.sub_zero] at hlhs_zero
      exact (mul_eq_zero.mp hlhs_zero).resolve_left hden0
  have hP_B : BorderApproximatesAt D₁.evalPoly (epsCoeff a D₁.evalPoly) a :=
    (borderApproximatesAt_iff_epsCoeff D₁.evalPoly (epsCoeff a D₁.evalPoly) a).mpr ⟨hP_van, rfl⟩
  let P_tilde : MvPolynomial (Fin n) (Polynomial F) :=
    ∑ α ∈ D₁.evalPoly.support,
      MvPolynomial.monomial α (polyShiftDown a (D₁.evalPoly.coeff α))
  have hP_eq : D₁.evalPoly = (Polynomial.X ^ a : Polynomial F) • P_tilde := by
    ext α k
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, P_tilde, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Polynomial.coeff_X_pow_mul']
    have hsum_α : (∑ x ∈ D₁.evalPoly.support,
        if x = α then polyShiftDown a (D₁.evalPoly.coeff x) else 0) =
        polyShiftDown a (D₁.evalPoly.coeff α) := by
      classical
      by_cases hα : α ∈ D₁.evalPoly.support
      · rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hne; exact ite_eq_right hne
        · intro hnot; exact absurd hα hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hα]; simp [polyShiftDown]
        · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
    rw [hsum_α]
    by_cases hle : a ≤ k
    · rw [ite_eq_left hle, coeff_polyShiftDown, Nat.add_sub_of_le hle]
    · rw [ite_eq_right hle]
      simpa using congrArg (fun q : MvPolynomial (Fin n) F => q.coeff α) (hP_van k (by omega))
  have hP_t0 : epsCoeff 0 P_tilde = epsCoeff a D₁.evalPoly := by
    ext1 α
    simp only [coeff_epsCoeff, P_tilde, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    classical
    by_cases hα : α ∈ D₁.evalPoly.support
    · rw [Finset.sum_eq_single α]
      · simp [coeff_polyShiftDown]
      · intro β _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hα, Polynomial.coeff_zero, Polynomial.coeff_zero]
      · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
  have hCancel : den_rem * P_tilde =
      Q_tilde * (den_rem * liftEps f + (Polynomial.X : Polynomial F) • num_rem) := by
    have hEq' := hEq
    rw [hP_eq, hQ_eq, mul_smul_comm, smul_mul_assoc] at hEq'
    ext α k
    have hc := congrArg (fun R => (R.coeff α).coeff (a + k)) hEq'
    simpa [a, MvPolynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow_mul'] using hc
  have h0Eq := congrArg (epsCoeff 0) hCancel
  rw [heps0_hom, heps0_hom, epsCoeff_add, heps0_hom, epsCoeff_liftEps, ite_eq_left rfl] at h0Eq
  have hXnum0 : epsCoeff 0 ((Polynomial.X : Polynomial F) • num_rem) = 0 := by
    ext1 α; simp [coeff_epsCoeff, smul_eq_mul]
  rw [hXnum0, add_zero, hP_t0, hQ_t0] at h0Eq
  have hFinal : epsCoeff a D₁.evalPoly = epsCoeff a D₂.evalPoly * f := by
    apply mul_left_cancel₀ hden0
    rw [h0Eq]; ring
  exact ⟨epsCoeff a D₁.evalPoly, epsCoeff a D₂.evalPoly, hQ_ne,
    ⟨a, D₁, hE₁, hP_B⟩, hQ_border, hFinal⟩

end Cslib.Circuits.Arithmetic.BorderDepthThree
