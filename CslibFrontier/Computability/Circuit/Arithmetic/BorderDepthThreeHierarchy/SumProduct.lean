/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-of-products polynomials, sharpness upper bounds, and non-homogeneous reduction

This module defines the multilinear sum-of-products family
`P_{r, d}(X) = ∑_{i < r} ∏_{j < d} X_{i, j}` (`sumProdPoly`) and the trace of iterated matrix
multiplication (`trIMMPoly`), together with:

1. **Linear projection from `trIMMPoly`**: specializing off-diagonal entries to `0` maps
   `trIMMPoly R r d` onto `sumProdPoly R r d`, transferring border `Σ^{[k]}ΠΣ` lower bounds.
2. **Upper bounds and sharpness witnesses**:
   * exact size-`r · d` `Σ^{[r]}ΠΣ` representation (`sumProdExactCircuit_spec`);
   * quadratic (`d = 2`) inner-product border collapse into top fan-in `2` with linear size `3 r`
     (`innerProduct_border_fanin2_linear_size`);
   * centered-difference sum-of-powers identity (`centered_diff_pow_succ_succ`,
     `prod_eq_sum_powers`) and universal top-fan-in-`2` exponential border upper bound
     `O((k + 1) d · 2^{d-1})` over algebraically closed characteristic-zero fields
     (`sumProdPoly_border_fanin2_exp_upper_bound`).
3. **Inductive linear-ideal elimination** (`allNonHomog_border_reduction`): any border
   `Σ^{[k]}ΠΣ` circuit reduces, after eliminating `t ≤ k - m` linear forms, to `m ≤ k`
   all-non-homogeneous product gates on `n - t` variables.
4. **Pure-monomial isolation and homogeneous impossibility**: untouched-block pigeonhole
   (`exists_untouched_block_of_basisIdx`), weighted `z`-scaling (`phiSplitMap`,
   `phiSplit_sumProdPoly_isolates_pure_monomial`), and impossibility of homogeneous border
   `Σ^{[k]}ΠΣ` approximation of `sumProdPoly F (k + 1) d` for `k < d`
   (`homog_border_sigmaPiSigma_impossible`).

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.sumProdPoly`: multilinear sum-of-products family.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.trIMMPoly`: trace of iterated matrix multiplication.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.compHomogLinear`: homogeneous linear substitution.
* `Cslib.Circuits.Arithmetic.BorderDepthThree.phiSplitMap`: weighted monomial-isolating map.

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.sumProdPoly_border_of_trIMMPoly_border`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.sumProdPoly_hasBorderSigmaPiSigma_succ`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.innerProduct_border_fanin2_linear_size`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.prod_eq_sum_powers`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.sumProdPoly_border_fanin2_exp_upper_bound`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.allNonHomog_border_reduction`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.phiSplit_sumProdPoly_isolates_pure_monomial`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.homog_border_sigmaPiSigma_impossible`
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

open scoped BigOperators Matrix
open MvPolynomial

/-! ## 1. Sum-of-Products Polynomial Family and Trace of Iterated Matrix Multiplication -/

/-- Variable index `(i, j) ↦ i · d + j` in `Fin (r * d)` for block `i : Fin r`,
factor `j : Fin d`. -/
def varIdx (r d : ℕ) (i : Fin r) (j : Fin d) : Fin (r * d) :=
  ⟨i.val * d + j.val, by
    have h1 : i.val * d + j.val < (i.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d i.isLt)⟩

/-- `varIdx r d` is injective in both arguments. -/
theorem varIdx_injective (r d : ℕ) {i₁ i₂ : Fin r} {j₁ j₂ : Fin d}
    (h : varIdx r d i₁ j₁ = varIdx r d i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  dsimp only [varIdx] at hv
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hv' : d * i₁.val + j₁.val = d * i₂.val + j₂.val := by linarith
  have hdiv := congrArg (· / d) hv'
  have hmod := congrArg (· % d) hv'
  rw [Nat.mul_add_div hd, Nat.mul_add_div hd, Nat.div_eq_of_lt j₁.isLt,
    Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.isLt,
    Nat.mod_eq_of_lt j₂.isLt] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- The `i`-th multilinear degree-`d` block monomial `∏_{j < d} X_{varIdx r d i j}`. -/
noncomputable def blockMonomial (R : Type*) [CommSemiring R] (r d : ℕ) (i : Fin r) :
    MvPolynomial (Fin (r * d)) R :=
  ∏ j : Fin d, MvPolynomial.X (varIdx r d i j)

/-- The multilinear sum-of-products polynomial
`∑_{i < r} ∏_{j < d} X_{i · d + j} ∈ R[X_0, ..., X_{r d - 1}]`. -/
noncomputable def sumProdPoly (R : Type*) [CommSemiring R] (r d : ℕ) :
    MvPolynomial (Fin (r * d)) R :=
  ∑ i : Fin r, blockMonomial R r d i

/-- `sumProdPoly R r d` is homogeneous of degree `d` over every `CommSemiring R`. -/
theorem sumProdPoly_isHomogeneous (R : Type*) [CommSemiring R] (r d : ℕ) :
    MvPolynomial.IsHomogeneous (sumProdPoly R r d) d := by
  unfold sumProdPoly blockMonomial
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun i _ => ?_
  have hprod : ∀ (s : Finset (Fin d)),
      MvPolynomial.IsHomogeneous
        (∏ j ∈ s, (MvPolynomial.X (varIdx r d i j) : MvPolynomial (Fin (r * d)) R)) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact MvPolynomial.isHomogeneous_one _ _
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm]
      exact (MvPolynomial.isHomogeneous_X R (varIdx r d i j)).mul ih
  simpa using hprod Finset.univ

/-- Whenever `1 ≤ r` and `1 ≤ d` over a nontrivial commutative semiring, `sumProdPoly R r d ≠ 0`
and has exact total degree `d`. -/
theorem sumProdPoly_ne_zero_and_totalDegree (R : Type*) [CommSemiring R] [Nontrivial R]
    {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    sumProdPoly R r d ≠ 0 ∧ (sumProdPoly R r d).totalDegree = d := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  let pt : Fin (r * d) → R := fun v =>
    if ∃ j : Fin d, v = varIdx r d i₀ j then 1 else 0
  have hev : MvPolynomial.eval pt (sumProdPoly R r d) = 1 := by
    unfold sumProdPoly blockMonomial
    rw [map_sum, Finset.sum_eq_single i₀]
    · rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [MvPolynomial.eval_X]
      exact ite_eq_left ⟨j, rfl⟩
    · intro i _ hne
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
      rw [MvPolynomial.eval_X]
      refine ite_eq_right ?_
      rintro ⟨j, hj⟩
      exact hne (varIdx_injective r d hj).1
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hne : sumProdPoly R r d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hev
    exact zero_ne_one hev
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [totalDegree_le_iff_exponentWeight]
    intro α hα
    have hc : (sumProdPoly R r d).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    have hhom := sumProdPoly_isHomogeneous R r d hc
    have hwt : exponentWeight α = d := by
      rw [← finsupp_degree_eq_exponentWeight]
      change Finsupp.degree α = d
      rw [Finsupp.degree_eq_weight_one]
      exact hhom
    exact hwt.le
  · have hsupp : (sumProdPoly R r d).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext α
      by_contra hc
      have : α ∈ (sumProdPoly R r d).support := MvPolynomial.mem_support_iff.mpr hc
      rw [hemp] at this; exact Finset.notMem_empty α this
    rcases hsupp with ⟨α, hα⟩
    have hc : (sumProdPoly R r d).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    have hhom := sumProdPoly_isHomogeneous R r d hc
    have hle := exponentWeight_le_totalDegree hα
    have hwt : exponentWeight α = d := by
      rw [← finsupp_degree_eq_exponentWeight]
      change Finsupp.degree α = d
      rw [Finsupp.degree_eq_weight_one]
      exact hhom
    omega

/-- Variable index `(s, a, b) ↦ s · r² + a · r + b` for entry `(a, b)` of the `s`-th symbolic
`r × r` matrix in `trIMMPoly R r d`. -/
def immVarIdx (r d : ℕ) (s : Fin d) (a b : Fin r) : Fin (d * (r * r)) :=
  ⟨s.val * (r * r) + (a.val * r + b.val), by
    have h_ab : a.val * r + b.val < r * r := by
      have h1 : a.val * r + b.val < (a.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right r a.isLt)
    have h2 : s.val * (r * r) + (a.val * r + b.val) < (s.val + 1) * (r * r) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right (r * r) s.isLt)⟩

/-- Injectivity of `immVarIdx r d`. -/
theorem immVarIdx_injective (r d : ℕ) {s₁ s₂ : Fin d} {a₁ a₂ b₁ b₂ : Fin r}
    (h : immVarIdx r d s₁ a₁ b₁ = immVarIdx r d s₂ a₂ b₂) :
    s₁ = s₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp only [immVarIdx] at hv
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
  have hrr : 0 < r * r := Nat.mul_pos hr hr
  have hab1 : a₁.val * r + b₁.val < r * r := by
    have h1 : a₁.val * r + b₁.val < (a₁.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right r a₁.isLt)
  have hab2 : a₂.val * r + b₂.val < r * r := by
    have h1 : a₂.val * r + b₂.val < (a₂.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right r a₂.isLt)
  have hv_s : (r * r) * s₁.val + (a₁.val * r + b₁.val) =
      (r * r) * s₂.val + (a₂.val * r + b₂.val) := by linarith
  have hs_eq := congrArg (· / (r * r)) hv_s
  have hrem := congrArg (· % (r * r)) hv_s
  rw [Nat.mul_add_div hrr, Nat.mul_add_div hrr, Nat.div_eq_of_lt hab1,
    Nat.div_eq_of_lt hab2, add_zero, add_zero] at hs_eq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hab1,
    Nat.mod_eq_of_lt hab2] at hrem
  have hv_a : r * a₁.val + b₁.val = r * a₂.val + b₂.val := by linarith
  have ha_eq := congrArg (· / r) hv_a
  have hb_eq := congrArg (· % r) hv_a
  rw [Nat.mul_add_div hr, Nat.mul_add_div hr, Nat.div_eq_of_lt b₁.isLt,
    Nat.div_eq_of_lt b₂.isLt, add_zero, add_zero] at ha_eq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.isLt,
    Nat.mod_eq_of_lt b₂.isLt] at hb_eq
  exact ⟨Fin.ext hs_eq, Fin.ext ha_eq, Fin.ext hb_eq⟩

/-- Trace of the product of `d` generic `r × r` symbolic matrices:
`tr(X^{(0)} X^{(1)} ⋯ X^{(d-1)})`. -/
noncomputable def trIMMPoly (R : Type*) [CommSemiring R] (r d : ℕ) :
    MvPolynomial (Fin (d * (r * r))) R :=
  Matrix.trace ((List.ofFn fun s : Fin d =>
    Matrix.of fun a b : Fin r => MvPolynomial.X (immVarIdx r d s a b)).prod)

/-- Linear projection matrix mapping `X^{(s)}_{a, a} ↦ X_{varIdx r d a s}` and off-diagonals
to `0`. -/
def immDiagProj (R : Type*) [Zero R] [One R] (r d : ℕ)
    (u : Fin (d * (r * r))) (v : Fin (r * d)) : R :=
  if 0 < r then
    let sVal := u.val / (r * r)
    let rem := u.val % (r * r)
    let aVal := rem / r
    let bVal := rem % r
    if aVal = bVal ∧ v.val = aVal * d + sVal then 1 else 0
  else 0

/-- Diagonal specialization of `trIMMPoly R r d` yields `sumProdPoly R r d`. -/
theorem trIMMPoly_diag_eq_sumProdPoly (R : Type*) [CommSemiring R] (r d : ℕ) :
    MvPolynomial.aeval
      (fun u : Fin (d * (r * r)) =>
        ∑ v : Fin (r * d), MvPolynomial.C (immDiagProj R r d u v) * MvPolynomial.X v)
      (trIMMPoly R r d) = sumProdPoly R r d := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [trIMMPoly, sumProdPoly, Matrix.trace]
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  have hrr : 0 < r * r := Nat.mul_pos hr hr
  let φ : MvPolynomial (Fin (d * (r * r))) R →ₐ[R] MvPolynomial (Fin (r * d)) R :=
    MvPolynomial.aeval
      (fun u : Fin (d * (r * r)) =>
        ∑ v : Fin (r * d), MvPolynomial.C (immDiagProj R r d u v) * MvPolynomial.X v)
  have hentry : ∀ (s : Fin d) (a b : Fin r),
      φ (MvPolynomial.X (immVarIdx r d s a b)) =
        if a = b then MvPolynomial.X (varIdx r d a s) else 0 := by
    intro s a b
    simp only [φ, MvPolynomial.aeval_X]
    have hab : a.val * r + b.val < r * r := by
      have h1 : a.val * r + b.val < (a.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right r a.isLt)
    have hs_div : (immVarIdx r d s a b).val / (r * r) = s.val := by
      dsimp only [immVarIdx]
      rw [show s.val * (r * r) = (r * r) * s.val by ring, Nat.mul_add_div hrr,
        Nat.div_eq_of_lt hab, add_zero]
    have hs_mod : (immVarIdx r d s a b).val % (r * r) = a.val * r + b.val := by
      dsimp only [immVarIdx]
      rw [show s.val * (r * r) = (r * r) * s.val by ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hab]
    have ha_div : (a.val * r + b.val) / r = a.val := by
      rw [show a.val * r = r * a.val by ring, Nat.mul_add_div hr,
        Nat.div_eq_of_lt b.isLt, add_zero]
    have hb_mod : (a.val * r + b.val) % r = b.val := by
      rw [show a.val * r = r * a.val by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    by_cases heq : a = b
    · subst heq
      rw [ite_eq_left rfl, Finset.sum_eq_single (varIdx r d a s)]
      · simp [immDiagProj, hr, hs_div, hs_mod, ha_div, hb_mod, varIdx]
      · intro v _ hne
        have hvne : v.val ≠ a.val * d + s.val := fun hv => hne (Fin.ext hv)
        simp [immDiagProj, hr, hs_div, hs_mod, ha_div, hb_mod, hvne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne_val : a.val ≠ b.val := fun hv => heq (Fin.ext hv)
      simp [immDiagProj, hr, hs_div, hs_mod, ha_div, hb_mod, hne_val]
  unfold trIMMPoly
  have htr : φ (Matrix.trace ((List.ofFn fun s : Fin d =>
      Matrix.of fun a b : Fin r => MvPolynomial.X (immVarIdx r d s a b)).prod)) =
      Matrix.trace (((List.ofFn fun s : Fin d =>
        Matrix.of fun a b : Fin r => MvPolynomial.X (immVarIdx r d s a b)).prod).map φ) := by
    simp [Matrix.trace, map_sum]
  rw [htr]
  have hlist_prod : ∀ (L : List (Matrix (Fin r) (Fin r) (MvPolynomial (Fin (d * (r * r))) R))),
      L.prod.map φ.toRingHom = (L.map fun M => M.map φ.toRingHom).prod := by
    intro L
    induction L with
    | nil =>
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    | cons M tl ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, map_sum, map_mul]
  change Matrix.trace (((List.ofFn fun s : Fin d =>
      Matrix.of fun a b : Fin r => MvPolynomial.X (immVarIdx r d s a b)).prod).map φ.toRingHom) = _
  rw [hlist_prod, List.map_ofFn]
  have hdiag_mat : (fun s : Fin d => (Matrix.of fun a b : Fin r =>
      MvPolynomial.X (immVarIdx r d s a b)).map φ.toRingHom) =
      (fun s : Fin d => Matrix.diagonal fun a : Fin r => MvPolynomial.X (varIdx r d a s)) := by
    funext s
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Matrix.of_apply,
      hentry, Matrix.diagonal_apply]
  rw [Function.comp_def, hdiag_mat]
  have hdiag_prod : ∀ {m : ℕ} (f : Fin m → Fin r → MvPolynomial (Fin (r * d)) R),
      (List.ofFn fun s : Fin m => Matrix.diagonal (f s)).prod =
        Matrix.diagonal fun a : Fin r => ∏ s : Fin m, f s a := by
    intro m
    induction m with
    | zero =>
      intro f
      rw [List.ofFn_zero, List.prod_nil]
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, ih (fun s => f s.succ), Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab; simp [Fin.prod_univ_succ]
      · simp [Matrix.diagonal_apply_ne _ hab]
  rw [hdiag_prod]
  simp [Matrix.trace, sumProdPoly, blockMonomial]

/-- Any border `Σ^{[k]}ΠΣ` circuit of size `s` for `trIMMPoly F r d` induces a border `Σ^{[k]}ΠΣ`
circuit of size `s` for `sumProdPoly F r d`. -/
theorem sumProdPoly_border_of_trIMMPoly_border {F : Type*} [CommRing F] {r d k s : ℕ}
    (h : HasBorderSigmaPiSigma F (d * (r * r)) k s (trIMMPoly F r d)) :
    HasBorderSigmaPiSigma F (r * d) k s (sumProdPoly F r d) := by
  rcases h with ⟨M, C, hCsize, g, hg⟩
  let M_eps : Fin (d * (r * r)) → Fin (r * d) → Polynomial F :=
    fun u v => Polynomial.C (immDiagProj F r d u v)
  let C_proj : SigmaPiSigmaCircuit (Polynomial F) (r * d) k :=
    { terms := fun i => (C.terms i).compLinear M_eps }
  have hSize : C_proj.size = C.size := rfl
  let ψ : MvPolynomial (Fin (d * (r * r))) (Polynomial F) →ₐ[Polynomial F]
      MvPolynomial (Fin (r * d)) (Polynomial F) :=
    MvPolynomial.aeval (fun u : Fin (d * (r * r)) =>
      ∑ v : Fin (r * d), MvPolynomial.C (M_eps u v) * MvPolynomial.X v)
  have hEvalC : C_proj.evalPoly = ψ C.evalPoly := by
    simp [SigmaPiSigmaCircuit.evalPoly, C_proj, PiSigmaGate.evalPoly_compLinear, ψ, map_sum]
  have hLift : ψ (liftEps (trIMMPoly F r d)) = liftEps (sumProdPoly F r d) := by
    rw [← trIMMPoly_diag_eq_sumProdPoly F r d]
    have hLiftGen : ∀ g : MvPolynomial (Fin (d * (r * r))) F,
        ψ (liftEps g) =
          liftEps (MvPolynomial.aeval
            (fun u : Fin (d * (r * r)) =>
              ∑ v : Fin (r * d), MvPolynomial.C (immDiagProj F r d u v) * MvPolynomial.X v) g) := by
      intro g
      unfold liftEps ψ
      induction g using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      | add p q ihp ihq =>
        rw [map_add, map_add, ihp, ihq, map_add, map_add]
      | mul_X p u ihp =>
        rw [map_mul, MvPolynomial.map_X, map_mul, ihp, MvPolynomial.aeval_X,
          map_mul, map_mul, MvPolynomial.aeval_X, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, M_eps]
    exact hLiftGen (trIMMPoly F r d)
  refine ⟨M, C_proj, hSize.trans_le hCsize, ψ g, ?_⟩
  rw [hEvalC, hg, map_add]
  have hsmul : ∀ (p : Polynomial F) (P : MvPolynomial (Fin (d * (r * r))) (Polynomial F)),
      ψ (p • P) = p • ψ P := fun p P => map_smul ψ p P
  rw [hsmul, hsmul, hLift]

/-! ## 2. Exact Upper Bound and Sharpness Witnesses (`d = 2` and Top Fan-In `2`) -/

/-- Explicit exact `Σ^{[r]}ΠΣ` circuit of size `r · d` computing `sumProdPoly R r d`. -/
def sumProdExactCircuit (R : Type*) [Zero R] [One R] (r d : ℕ) :
    SigmaPiSigmaCircuit R (r * d) r where
  terms := fun i =>
    { scale := 1
      fanin := d
      factors := fun j =>
        { constCoeff := 0
          linCoeff := fun v => if v = varIdx r d i j then 1 else 0 } }

/-- `sumProdExactCircuit R r d` has size `r * d` and computes `sumProdPoly R r d` exactly. -/
theorem sumProdExactCircuit_spec (R : Type*) [CommSemiring R] (r d : ℕ) :
    (sumProdExactCircuit R r d).size = r * d ∧
    (sumProdExactCircuit R r d).evalPoly = sumProdPoly R r d := by
  refine ⟨by simp [sumProdExactCircuit, SigmaPiSigmaCircuit.size], ?_⟩
  unfold SigmaPiSigmaCircuit.evalPoly sumProdExactCircuit sumProdPoly blockMonomial
    PiSigmaGate.evalPoly
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_one, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold AffineForm.evalPoly
  simp only [map_zero, zero_add]
  rw [Finset.sum_eq_single (varIdx r d i j)]
  · simp
  · intro v _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- `sumProdPoly F (k + 1) d` has a linear-size border `Σ^{[k+1]}ΠΣ` circuit of size
`(k + 1) * d`. -/
theorem sumProdPoly_hasBorderSigmaPiSigma_succ (F : Type*) [CommSemiring F] (k d : ℕ) :
    HasBorderSigmaPiSigma F ((k + 1) * d) (k + 1) ((k + 1) * d) (sumProdPoly F (k + 1) d) := by
  rcases sumProdExactCircuit_spec F (k + 1) d with ⟨hSz, hEv⟩
  rw [← hEv]
  exact exact_sigmaPiSigma_imp_border (sumProdExactCircuit F (k + 1) d) hSz.le

/-- Top-fan-in-`2` border circuit of linear size `3 * r` approximating the inner-product polynomial
`sumProdPoly R r 2` at `ε`-order `2`:
`∏_{i < r} (1 + ε X_{i, 0})(1 + ε X_{i, 1}) - ∏_{i < r} (1 + ε (X_{i, 0} + X_{i, 1}))`. -/
noncomputable def ipBorderFanin2Circuit (R : Type*) [CommRing R] (r : ℕ) :
    SigmaPiSigmaCircuit (Polynomial R) (r * 2) 2 where
  terms := fun t =>
    if t.val = 0 then
      { scale := 1
        fanin := 2 * r
        factors := fun j =>
          let i : Fin r := ⟨j.val / 2, by have hj := j.isLt; omega⟩
          let bit : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
          { constCoeff := 1
            linCoeff := fun v => if v = varIdx r 2 i bit then Polynomial.X else 0 } }
    else
      { scale := -1
        fanin := r
        factors := fun i =>
          { constCoeff := 1
            linCoeff := fun v =>
              if v = varIdx r 2 i 0 ∨ v = varIdx r 2 i 1 then Polynomial.X else 0 } }

/-- Quadratic sharpness witness: at degree `d = 2`, the inner-product polynomial
`sumProdPoly R r 2` lies in top-fan-in-`2` border depth-three complexity of linear size `3 * r`
over every commutative ring `R`, showing `k < d` is sharp at `k = 2`. -/
theorem innerProduct_border_fanin2_linear_size (R : Type*) [CommRing R] (r : ℕ) :
    (ipBorderFanin2Circuit R r).size = 3 * r ∧
    BorderApproximatesAt (ipBorderFanin2Circuit R r).evalPoly (sumProdPoly R r 2) 2 ∧
    HasBorderSigmaPiSigma R (r * 2) 2 (3 * r) (sumProdPoly R r 2) := by
  have hSz : (ipBorderFanin2Circuit R r).size = 3 * r := by
    unfold ipBorderFanin2Circuit SigmaPiSigmaCircuit.size
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    omega
  let εC : MvPolynomial (Fin (r * 2)) (Polynomial R) := MvPolynomial.C Polynomial.X
  have hTele : ∀ {m : ℕ} (u w : Fin m → MvPolynomial (Fin (r * 2)) R),
      ∃ (Q rem : MvPolynomial (Fin (r * 2)) (Polynomial R)),
        (∏ i : Fin m, (1 + εC * (liftEps (u i) + liftEps (w i)))) = 1 + εC * Q ∧
        (∏ i : Fin m, ((1 + εC * liftEps (u i)) * (1 + εC * liftEps (w i)))) -
          (∏ i : Fin m, (1 + εC * (liftEps (u i) + liftEps (w i)))) =
          εC ^ 2 * liftEps (∑ i : Fin m, u i * w i) + εC ^ 3 * rem := by
    intro m
    induction m with
    | zero =>
      intro u w
      refine ⟨0, 0, by simp, by simp [liftEps]⟩
    | succ m ih =>
      intro u w
      rcases ih (fun i => u i.succ) (fun i => w i.succ) with ⟨Q, rem, hB_tl, hDiff_tl⟩
      let u0 := liftEps (u 0)
      let w0 := liftEps (w 0)
      let B0 := 1 + εC * (u0 + w0)
      let P_B := ∏ i : Fin m, (1 + εC * (liftEps (u i.succ) + liftEps (w i.succ)))
      let P_A := ∏ i : Fin m, ((1 + εC * liftEps (u i.succ)) * (1 + εC * liftEps (w i.succ)))
      have hB_eq : P_B = 1 + εC * Q := hB_tl
      have hA0 : (1 + εC * u0) * (1 + εC * w0) = B0 + εC ^ 2 * (u0 * w0) := by
        dsimp only [B0]; ring
      have hPA_eq : P_A =
          P_B + εC ^ 2 * liftEps (∑ i : Fin m, u i.succ * w i.succ) + εC ^ 3 * rem := by
        dsimp only [P_A, P_B] at hDiff_tl ⊢
        calc
          P_A = P_B + (P_A - P_B) := by ring
          _ = _ := by rw [hDiff_tl]; ring
      refine ⟨(u0 + w0) + Q + εC * (u0 + w0) * Q,
        (u0 + w0) * liftEps (∑ i : Fin m, u i.succ * w i.succ) + B0 * rem + u0 * w0 * Q +
          εC * (u0 * w0) * liftEps (∑ i : Fin m, u i.succ * w i.succ) +
          εC ^ 2 * (u0 * w0) * rem,
        ?_, ?_⟩
      · rw [Fin.prod_univ_succ]
        change B0 * P_B = _
        rw [hB_eq]
        dsimp only [B0]
        ring
      · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
        change ((1 + εC * u0) * (1 + εC * w0)) * P_A - B0 * P_B = _
        have h_sum_lift : liftEps (u 0 * w 0 + ∑ i : Fin m, u i.succ * w i.succ) =
            u0 * w0 + liftEps (∑ i : Fin m, u i.succ * w i.succ) := by
          simp only [u0, w0, liftEps, map_add, map_mul]
        rw [h_sum_lift, hA0, hPA_eq, hB_eq]
        dsimp only [B0]
        ring
  rcases hTele (fun i => MvPolynomial.X (varIdx r 2 i 0))
    (fun i => MvPolynomial.X (varIdx r 2 i 1)) with ⟨_, rem, _, hMain⟩
  have hCircEval : (ipBorderFanin2Circuit R r).evalPoly =
      (∏ i : Fin r,
        ((1 + εC * liftEps (MvPolynomial.X (varIdx r 2 i 0))) *
         (1 + εC * liftEps (MvPolynomial.X (varIdx r 2 i 1))))) -
      (∏ i : Fin r,
        (1 + εC * (liftEps (MvPolynomial.X (varIdx r 2 i 0)) +
                   liftEps (MvPolynomial.X (varIdx r 2 i 1))))) := by
    unfold ipBorderFanin2Circuit SigmaPiSigmaCircuit.evalPoly
    rw [Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    unfold PiSigmaGate.evalPoly
    dsimp only
    have hSub1 : ∀ a b : MvPolynomial (Fin (r * 2)) (Polynomial R),
        MvPolynomial.C 1 * a + MvPolynomial.C (-1) * b = a - b :=
      fun _ _ => by rw [map_one, map_neg, map_one]; ring
    rw [hSub1]
    congr 1
    · let ePair : (Fin r × Fin 2) ≃ Fin (2 * r) :=
        { toFun := fun p =>
            ⟨2 * p.1.val + p.2.val, by have hp1 := p.1.isLt; have hp2 := p.2.isLt; omega⟩
          invFun := fun j =>
            (⟨j.val / 2, by have hj := j.isLt; omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨i, b⟩ => by
            ext
            · dsimp; have hb := b.isLt; omega
            · dsimp; have hb := b.isLt; omega
          right_inv := fun j => by ext; dsimp; omega }
      rw [← Equiv.prod_comp ePair, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      have hfac : ∀ bit : Fin 2,
          (AffineForm.mk (1 : Polynomial R) fun v =>
            if v = varIdx r 2 i bit then Polynomial.X else 0).evalPoly =
          1 + εC * liftEps (MvPolynomial.X (varIdx r 2 i bit)) := by
        intro bit
        unfold AffineForm.evalPoly liftEps
        rw [map_one, Finset.sum_eq_single (varIdx r 2 i bit)]
        · simp [εC]
        · intro v _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      dsimp only [ePair, Equiv.coe_fn_mk]
      have hd0 : (2 * i.val + 0) / 2 = i.val := by omega
      have hm0 : (2 * i.val + 0) % 2 = 0 := by omega
      have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
      have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [Fin.val_zero, Fin.val_one, hd0, hm0, hd1, hm1]
      exact congrArg₂ (· * ·) (hfac 0) (hfac 1)
    · refine Finset.prod_congr rfl fun i _ => ?_
      unfold AffineForm.evalPoly liftEps
      have hne01 : varIdx r 2 i 0 ≠ varIdx r 2 i 1 := fun h => by
        have := (varIdx_injective r 2 h).2; exact absurd this (by decide)
      rw [map_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ (varIdx r 2 i 0)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ (varIdx r 2 i 1)⟩)]
      have hrest0 : ∑ x ∈ (Finset.univ.erase (varIdx r 2 i 0)).erase (varIdx r 2 i 1),
          MvPolynomial.C
            (if x = varIdx r 2 i 0 ∨ x = varIdx r 2 i 1 then (Polynomial.X : Polynomial R) else 0) *
            MvPolynomial.X x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
        have hx0' : x ≠ varIdx r 2 i 0 := Finset.ne_of_mem_erase hx0
        simp [hx0', hx1]
      rw [hrest0, add_zero]
      simp only [true_or, or_true, ↓reduceIte, MvPolynomial.map_X, εC]
      ring
  have hSum2 : (∑ i : Fin r,
      (MvPolynomial.X (varIdx r 2 i 0) : MvPolynomial (Fin (r * 2)) R) *
        MvPolynomial.X (varIdx r 2 i 1)) = sumProdPoly R r 2 := by
    unfold sumProdPoly blockMonomial
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two]
  have hApprox :
      BorderApproximatesAt (ipBorderFanin2Circuit R r).evalPoly (sumProdPoly R r 2) 2 := by
    refine ⟨rem, ?_⟩
    rw [hCircEval, hMain, hSum2]
    dsimp only [εC]
    simp only [MvPolynomial.smul_eq_C_mul, map_pow]
  exact ⟨hSz, hApprox, ⟨2, ipBorderFanin2Circuit R r, hSz.le, hApprox⟩⟩

/-- Iterated centered difference operator `Δ_{h_1} ⋯ Δ_{h_k} f(x)`. -/
def symDiffIter {A : Type*} [CommRing A] : List A → (A → A) → A → A
  | [], f, x => f x
  | h :: hs, f, x => symDiffIter hs (fun y => f (y + h) - f (y - h)) x

/-- Sign scalar `+1` (`true`) or `-1` (`false`) in any ring `A`. -/
def boolSign (A : Type*) [Ring A] (b : Bool) : A :=
  if b then 1 else -1

/-- Centered difference degree-jump identity: `(y + h)^{d+2} - (y - h)^{d+2}` cancels both
`y^{d+2}` and `y^d`, leaving `2(d+2) h y^{d+1}` plus lower powers `< d`. -/
theorem centered_diff_pow_succ_succ {A : Type*} [CommRing A] (y h : A) (d : ℕ) :
    (y + h) ^ (d + 2) - (y - h) ^ (d + 2) =
      (2 * ((d + 2 : ℕ) : A) * h) * y ^ (d + 1) +
      ∑ i ∈ Finset.range d,
        ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i := by
  have hp : (y + h) ^ (d + 2) =
      ∑ i ∈ Finset.range (d + 3), y ^ i * h ^ (d + 2 - i) * ((d + 2).choose i : A) :=
    add_pow y h (d + 2)
  have hm : (y - h) ^ (d + 2) =
      ∑ i ∈ Finset.range (d + 3), y ^ i * (-h) ^ (d + 2 - i) * ((d + 2).choose i : A) := by
    simpa [sub_eq_add_neg] using add_pow y (-h) (d + 2)
  rw [hp, hm, ← Finset.sum_sub_distrib]
  rw [show d + 3 = (d + 2) + 1 by omega, Finset.sum_range_succ]
  rw [show d + 2 = (d + 1) + 1 by omega, Finset.sum_range_succ]
  rw [Finset.sum_range_succ]
  have htop : y ^ (d + 2) * h ^ (d + 2 - (d + 2)) * ((d + 2).choose (d + 2) : A) -
      y ^ (d + 2) * (-h) ^ (d + 2 - (d + 2)) * ((d + 2).choose (d + 2) : A) = 0 := by simp
  have hmid : y ^ (d + 1) * h ^ (d + 2 - (d + 1)) * ((d + 2).choose (d + 1) : A) -
      y ^ (d + 1) * (-h) ^ (d + 2 - (d + 1)) * ((d + 2).choose (d + 1) : A) =
      (2 * ((d + 2 : ℕ) : A) * h) * y ^ (d + 1) := by
    have hsub1 : d + 2 - (d + 1) = 1 := by omega
    have hch1 : (d + 2).choose (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
    rw [hsub1, hch1]; push_cast; ring
  have heven : y ^ d * h ^ (d + 2 - d) * ((d + 2).choose d : A) -
      y ^ d * (-h) ^ (d + 2 - d) * ((d + 2).choose d : A) = 0 := by
    have hsub2 : d + 2 - d = 2 := by omega
    rw [hsub2]; ring
  rw [htop, hmid, heven, add_zero, add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Centered-difference sum-of-powers identity: over a characteristic-zero field `F` and any
commutative `F`-algebra `A`, a `D`-fold product (`D ≥ 1`) is a linear combination of `2^{D - 1}`
`D`-th powers of signed sums. -/
theorem prod_eq_sum_powers {F A : Type*} [Field F] [CharZero F]
    [CommRing A] [Algebra F A] {D : ℕ} (hD : 1 ≤ D) (g : Fin D → A) :
    (∏ j : Fin D, g j) =
      (((2 ^ (D - 1) * D.factorial : ℕ) : F)⁻¹) •
        ∑ ε : Fin (D - 1) → Bool,
          (∏ j : Fin (D - 1), boolSign A (ε j)) *
            (g ⟨0, hD⟩ + ∑ j : Fin (D - 1), boolSign A (ε j) * g ⟨j.1 + 1, by omega⟩) ^ D := by
  have hadd : ∀ (hs : List A) (f₁ f₂ : A → A) (x : A),
      symDiffIter hs (fun y => f₁ y + f₂ y) x = symDiffIter hs f₁ x + symDiffIter hs f₂ x := by
    intro hs; induction hs with
    | nil => intros; rfl
    | cons h tl ih =>
      intro f₁ f₂ x; simp only [symDiffIter]
      have hfn : (fun y => (f₁ (y + h) + f₂ (y + h)) - (f₁ (y - h) + f₂ (y - h))) =
          (fun y => (f₁ (y + h) - f₁ (y - h)) + (f₂ (y + h) - f₂ (y - h))) := by funext y; ring
      rw [hfn, ih]
  have hmul : ∀ (hs : List A) (c : A) (f : A → A) (x : A),
      symDiffIter hs (fun y => c * f y) x = c * symDiffIter hs f x := by
    intro hs; induction hs with
    | nil => intros; rfl
    | cons h tl ih =>
      intro c f x; simp only [symDiffIter]
      have hfn : (fun y => c * f (y + h) - c * f (y - h)) =
          (fun y => c * (f (y + h) - f (y - h))) := by funext y; ring
      rw [hfn, ih]
  have hsum : ∀ (hs : List A) (I : Finset ℕ) (f : ℕ → A → A) (x : A),
      symDiffIter hs (fun y => ∑ i ∈ I, f i y) x = ∑ i ∈ I, symDiffIter hs (f i) x := by
    intro hs I
    induction I using Finset.induction_on with
    | empty =>
      intro f x; simp only [Finset.sum_empty]
      induction hs generalizing x with
      | nil => rfl
      | cons h tl ih_ls => simp [symDiffIter, ih_ls]
    | @insert a s ha ih =>
      intro f x; simp only [Finset.sum_insert ha]; rw [hadd, ih]
  have hlt : ∀ (hs : List A) {m : ℕ}, m < hs.length → ∀ x : A,
      symDiffIter hs (fun y => y ^ m) x = 0 := by
    intro hs
    induction hs with
    | nil => intro m hm; simp at hm
    | cons h tl ih =>
      intro m hm x
      cases m with
      | zero =>
        simp only [symDiffIter, pow_zero, sub_self]
        have hz : ∀ (ls : List A) (z : A), symDiffIter ls (fun _ => (0 : A)) z = 0 := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons _ rs ihr => intro z; simp [symDiffIter, ihr]
        exact hz tl x
      | succ m' =>
        cases m' with
        | zero =>
          simp only [List.length_cons] at hm
          simp only [symDiffIter, zero_add, pow_one]
          have hfn : (fun y : A => (y + h) - (y - h)) = (fun y : A => (2 * h) * y ^ 0) := by
            funext y; ring
          rw [hfn, hmul, ih (by omega : 0 < tl.length) x, mul_zero]
        | succ d =>
          simp only [List.length_cons] at hm
          simp only [symDiffIter]
          have hfn : (fun y : A => (y + h) ^ (d + 2) - (y - h) ^ (d + 2)) =
              (fun y : A => (2 * ((d + 2 : ℕ) : A) * h) * y ^ (d + 1) +
                ∑ i ∈ Finset.range d,
                  ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i) :=
            funext fun y => centered_diff_pow_succ_succ y h d
          rw [hfn, hadd, hmul, ih (by omega : d + 1 < tl.length) x, mul_zero, zero_add,
            hsum tl (Finset.range d) (fun i y =>
              ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i) x]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hmul, ih (by omega : i < tl.length) x, mul_zero]
  have heq_len : ∀ (hs : List A) (x : A),
      symDiffIter hs (fun y => y ^ (hs.length + 1)) x =
        ((2 ^ hs.length * (hs.length + 1).factorial : ℕ) : A) * hs.prod * x := by
    intro hs
    induction hs with
    | nil => intro x; simp [symDiffIter]
    | cons h tl ih =>
      intro x
      simp only [List.length_cons, symDiffIter]
      let d := tl.length
      have hfn : (fun y : A => (y + h) ^ (d + 2) - (y - h) ^ (d + 2)) =
          (fun y : A => (2 * ((d + 2 : ℕ) : A) * h) * y ^ (d + 1) +
            ∑ i ∈ Finset.range d,
              ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i) :=
        funext fun y => centered_diff_pow_succ_succ y h d
      change symDiffIter tl (fun y => (y + h) ^ (d + 2) - (y - h) ^ (d + 2)) x = _
      rw [hfn, hadd, hmul, ih x,
        hsum tl (Finset.range d) (fun i y =>
          ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i) x]
      have hz : (∑ i ∈ Finset.range d,
          symDiffIter tl (fun y =>
            ((h ^ (d + 2 - i) - (-h) ^ (d + 2 - i)) * ((d + 2).choose i : A)) * y ^ i) x) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hmul, hlt tl hi x, mul_zero]
      rw [hz, add_zero, List.prod_cons]
      have hfac : 2 ^ (d + 1) * (d + 2).factorial =
          2 * (d + 2) * (2 ^ d * (d + 1).factorial) := by
        rw [pow_succ, Nat.factorial_succ (d + 1)]; ring
      dsimp only [d] at hfac ⊢
      rw [hfac]; push_cast; ring
  have hcube : ∀ {m : ℕ} (g' : Fin m → A) (f : A → A) (x : A),
      symDiffIter (List.ofFn g') f x =
        ∑ ε : Fin m → Bool,
          (∏ j : Fin m, boolSign A (ε j)) *
            f (x + ∑ j : Fin m, boolSign A (ε j) * g' j) := by
    intro m
    induction m with
    | zero =>
      intro g' f x
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext e; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [List.ofFn_zero, symDiffIter, huniv, Finset.sum_singleton]; simp
    | succ m ih =>
      intro g' f x
      rw [List.ofFn_succ, symDiffIter, ih (fun j => g' j.succ)]
      let eFin : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun ε => (ε 0, Fin.tail ε)
          left_inv := fun ⟨b, ε'⟩ => by simp
          right_inv := fun ε => by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
      rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type, Fintype.sum_bool,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      dsimp only [eFin, Equiv.coe_fn_mk]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, boolSign]
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have ha1 : x + ∑ j : Fin m, (if ε' j = true then 1 else -1) * g' j.succ + g' 0 =
          x + (g' 0 + ∑ j : Fin m, (if ε' j = true then 1 else -1) * g' j.succ) := by ring
      have ha2 : x + ∑ j : Fin m, (if ε' j = true then 1 else -1) * g' j.succ - g' 0 =
          x + (-g' 0 + ∑ j : Fin m, (if ε' j = true then 1 else -1) * g' j.succ) := by ring
      rw [ha1, ha2]; ring
  cases D with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one]
    let gTail : Fin m → A := fun j => g j.succ
    have h1 := heq_len (List.ofFn gTail) (g 0)
    have h2 := hcube gTail (fun y => y ^ (m + 1)) (g 0)
    rw [List.length_ofFn, List.prod_ofFn] at h1
    have hint : ((2 ^ m * (m + 1).factorial : ℕ) : A) * (∏ j : Fin (m + 1), g j) =
        ∑ ε : Fin m → Bool,
          (∏ j : Fin m, boolSign A (ε j)) *
            (g ⟨0, hD⟩ + ∑ j : Fin m, boolSign A (ε j) * g ⟨j.1 + 1, by omega⟩) ^ (m + 1) := by
      have hrhs : (∑ ε : Fin m → Bool,
            (∏ j : Fin m, boolSign A (ε j)) *
              (g ⟨0, hD⟩ + ∑ j : Fin m, boolSign A (ε j) * g ⟨j.1 + 1, by omega⟩) ^ (m + 1)) =
          (∑ ε : Fin m → Bool,
            (∏ j : Fin m, boolSign A (ε j)) *
              (g 0 + ∑ j : Fin m, boolSign A (ε j) * g j.succ) ^ (m + 1)) := rfl
      rw [hrhs, ← h2, h1, Fin.prod_univ_succ]; ring
    have hpos : 0 < 2 ^ m * (m + 1).factorial :=
      Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) (Nat.factorial_pos _)
    have hne : ((2 ^ m * (m + 1).factorial : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have halg : ((2 ^ m * (m + 1).factorial : ℕ) : A) * (∏ j : Fin (m + 1), g j) =
        ((2 ^ m * (m + 1).factorial : ℕ) : F) • (∏ j : Fin (m + 1), g j) := by
      rw [Algebra.smul_def, map_natCast]
    rw [← hint, halg, inv_smul_smul₀ hne]

/-- Over any algebraically closed field `F`, `1 - X ^ d` splits completely into `d` factors
`1 - γ_u X`. -/
theorem algClosed_one_sub_X_pow_factorization {F : Type*} [Field F] [IsAlgClosed F]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ γ : Fin d → F,
      (∏ u : Fin d, (1 - Polynomial.C (γ u) * Polynomial.X : Polynomial F)) =
        1 - Polynomial.X ^ d := by
  have hMonicFactor : ∀ (m : ℕ) (P : Polynomial F),
      P.Monic → P.natDegree = m →
      ∃ γ : Fin m → F, (∏ u : Fin m, (Polynomial.X - Polynomial.C (γ u))) = P := by
    intro m
    induction m with
    | zero =>
      intro P hM hD
      refine ⟨Fin.elim0, ?_⟩
      rw [Fin.prod_univ_zero]
      exact (Polynomial.eq_one_of_monic_natDegree_zero hM hD).symm
    | succ m ih =>
      intro P hM hD
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hM.ne_zero, hD]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hlin_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hQ_ne : Q ≠ 0 := by
        intro hQ0; rw [hQ0, mul_zero] at hPQ; exact hM.ne_zero hPQ
      have hQ_monic : Q.Monic := by
        have hlc : P.leadingCoeff =
            (Polynomial.X - Polynomial.C r).leadingCoeff * Q.leadingCoeff := by
          rw [hPQ, Polynomial.leadingCoeff_mul]
        rw [hM.leadingCoeff, hlin_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hQ_deg : Q.natDegree = m := by
        have hdeg_add : P.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
          rw [hPQ, Polynomial.natDegree_mul hlin_monic.ne_zero hQ_ne]
        rw [hD, Polynomial.natDegree_X_sub_C] at hdeg_add
        omega
      obtain ⟨γ_tl, hγ_tl⟩ := ih Q hQ_monic hQ_deg
      refine ⟨Fin.cons r γ_tl, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      change (Polynomial.X - Polynomial.C r) *
        (∏ i : Fin m, (Polynomial.X - Polynomial.C (γ_tl i))) = P
      rw [hγ_tl, ← hPQ]
  obtain ⟨γ, hRootProd⟩ := hMonicFactor d (Polynomial.X ^ d - 1)
    (Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hd))
    (by simpa using Polynomial.natDegree_X_pow_sub_C (n := d) (1 : F))
  refine ⟨γ, ?_⟩
  let LHS : Polynomial F := ∏ u : Fin d, (1 - Polynomial.C (γ u) * Polynomial.X)
  let RHS : Polynomial F := 1 - Polynomial.X ^ d
  suffices hEqEval : ∀ z : F, z ≠ 0 → LHS.eval z = RHS.eval z by
    classical
    by_contra hNe
    have hInf : Infinite F := IsAlgClosed.instInfinite
    obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq F (max LHS.natDegree RHS.natDegree + 2)
    have hSub : S.erase 0 ⊆ (LHS - RHS).roots.toFinset := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hz0, _⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hNe),
        Polynomial.IsRoot.def, Polynomial.eval_sub, hEqEval z hz0, sub_self]
    have hCardErase : max LHS.natDegree RHS.natDegree + 1 ≤ (S.erase 0).card := by
      have := Finset.card_erase_le (s := S) (a := 0)
      have := Finset.pred_card_le_card_erase (s := S) (a := 0)
      omega
    have hRootsBound : (LHS - RHS).roots.toFinset.card ≤ max LHS.natDegree RHS.natDegree :=
      le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' _) (Polynomial.natDegree_sub_le LHS RHS))
    have := Finset.card_le_card hSub
    omega
  intro z hz
  have hz_pow : z ^ d ≠ 0 := pow_ne_zero d hz
  have hev := congrArg (Polynomial.eval z⁻¹) hRootProd
  rw [Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one] at hev
  have hmul_z := congrArg (fun x => z ^ d * x) hev
  have hL : z ^ d * (∏ x : Fin d, (z⁻¹ - γ x)) = ∏ x : Fin d, (1 - γ x * z) := by
    have hzd : z ^ d = ∏ _x : Fin d, z := by simp
    rw [hzd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [mul_sub, mul_inv_cancel₀ hz]
    ring
  have hR : z ^ d * ((z⁻¹) ^ d - 1) = 1 - z ^ d := by
    rw [mul_sub, inv_pow, mul_inv_cancel₀ hz_pow, mul_one]
  rw [hL, hR] at hmul_z
  dsimp only [LHS, RHS]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  exact hmul_z

/-- Universal top-fan-in-`2` exponential border upper bound: over any algebraically closed
characteristic-zero field `F`, for every `k` and `d ≥ 1`, `sumProdPoly F (k + 1) d` has a
border `Σ^{[2]}ΠΣ` circuit of size `(k + 1) * d * 2 ^ (d - 1)`. -/
theorem sumProdPoly_border_fanin2_exp_upper_bound
    (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    HasBorderSigmaPiSigma F ((k + 1) * d) 2 ((k + 1) * d * 2 ^ (d - 1))
      (sumProdPoly F (k + 1) d) := by
  classical
  let M_cnt := (k + 1) * 2 ^ (d - 1)
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd
  have hroot : ∀ c : F, ∃ β : F, β ^ d = c := by
    intro c
    let Q : Polynomial F := Polynomial.X ^ d - Polynomial.C c
    have hQdeg : Q.degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hd c]
      exact Nat.cast_ne_zero.mpr hd_ne
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root Q hQdeg
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ
    exact ⟨β, hβ⟩
  let eqvIdx : (Fin (k + 1) × (Fin (d - 1) → Bool)) ≃ Fin M_cnt :=
    Fintype.equivFinOfCardEq (by simp [M_cnt, Fintype.card_prod])
  let cFisch : (Fin (d - 1) → Bool) → F := fun ε =>
    (((2 ^ (d - 1) * d.factorial : ℕ) : F)⁻¹) * ∏ j : Fin (d - 1), boolSign F (ε j)
  let rootFisch : (Fin (d - 1) → Bool) → F := fun ε => Classical.choose (hroot (cFisch ε))
  have hrootFisch_pow : ∀ ε, (rootFisch ε) ^ d = cFisch ε :=
    fun ε => Classical.choose_spec (hroot (cFisch ε))
  let L_waring : Fin M_cnt → AffineForm F ((k + 1) * d) := fun m =>
    let p := eqvIdx.symm m
    let i := p.1
    let ε := p.2
    let β := rootFisch ε
    { constCoeff := 0
      linCoeff := fun v =>
        if v = varIdx (k + 1) d i ⟨0, hd⟩ then β
        else ∑ j : Fin (d - 1),
          if v = varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩ then β * boolSign F (ε j) else 0 }
  have hWaringSum : (∑ m : Fin M_cnt, (L_waring m).evalPoly ^ d) = sumProdPoly F (k + 1) d := by
    rw [← Equiv.sum_comp eqvIdx, Fintype.sum_prod_type]
    unfold sumProdPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold blockMonomial
    rw [prod_eq_sum_powers (F := F) hd (fun j => MvPolynomial.X (varIdx (k + 1) d i j)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    dsimp only [L_waring]
    rw [Equiv.symm_apply_apply]
    let β := rootFisch ε
    have hLinEq : ({ constCoeff := (0 : F)
                     linCoeff := fun v =>
                       if v = varIdx (k + 1) d i ⟨0, hd⟩ then β
                       else ∑ j : Fin (d - 1),
                         if v = varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩ then β * boolSign F (ε j)
                         else 0 } : AffineForm F ((k + 1) * d)).evalPoly =
        MvPolynomial.C β *
          (MvPolynomial.X (varIdx (k + 1) d i ⟨0, hd⟩) +
            ∑ j : Fin (d - 1),
              boolSign (MvPolynomial (Fin ((k + 1) * d)) F) (ε j) *
                MvPolynomial.X (varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩)) := by
      unfold AffineForm.evalPoly
      rw [map_zero, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (varIdx (k + 1) d i ⟨0, hd⟩))]
      simp only [↓reduceIte, mul_add, Finset.mul_sum]
      congr 1
      have herase : ∀ v ∈ (Finset.univ : Finset (Fin ((k + 1) * d))).erase
            (varIdx (k + 1) d i ⟨0, hd⟩),
          MvPolynomial.C (if v = varIdx (k + 1) d i ⟨0, hd⟩ then β
            else ∑ j : Fin (d - 1),
              if v = varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩ then β * boolSign F (ε j) else 0) *
            MvPolynomial.X v =
          ∑ j : Fin (d - 1),
            (if v = varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩ then
              MvPolynomial.C (β * boolSign F (ε j)) * MvPolynomial.X v else 0) := by
        intro v hv
        have hne0 : v ≠ varIdx (k + 1) d i ⟨0, hd⟩ := Finset.ne_of_mem_erase hv
        rw [ite_eq_right hne0, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl herase, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let vj := varIdx (k + 1) d i ⟨j.1 + 1, by omega⟩
      have hvj_ne0 : vj ≠ varIdx (k + 1) d i ⟨0, hd⟩ := fun h => by
        have := congrArg Fin.val (varIdx_injective (k + 1) d h).2
        dsimp at this; omega
      rw [Finset.sum_eq_single vj]
      · simp only [↓reduceIte, vj, MvPolynomial.C_mul]
        have hbs : MvPolynomial.C (boolSign F (ε j)) =
            boolSign (MvPolynomial (Fin ((k + 1) * d)) F) (ε j) := by
          cases ε j <;> simp [boolSign]
        rw [hbs, mul_assoc]
      · intro v _ hvne; exact ite_eq_right hvne
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hvj_ne0, Finset.mem_univ vj⟩) hnot
    rw [hLinEq, mul_pow, ← MvPolynomial.C_pow, hrootFisch_pow]
    dsimp only [cFisch]
    rw [MvPolynomial.C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
    congr 1
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases ε j <;> simp [boolSign]
  obtain ⟨γ, hγ_prod⟩ := algClosed_one_sub_X_pow_factorization (F := F) hd
  have hFactorId : ∀ L : MvPolynomial (Fin ((k + 1) * d)) (Polynomial F),
      (∏ u : Fin d, (1 - MvPolynomial.C (Polynomial.C (γ u)) * L)) = 1 - L ^ d := by
    intro L
    let evL : Polynomial F →+* MvPolynomial (Fin ((k + 1) * d)) (Polynomial F) :=
      Polynomial.eval₂RingHom (MvPolynomial.C.comp Polynomial.C) L
    have h1 := congrArg evL hγ_prod
    rw [map_prod] at h1
    have hL_lhs : (∏ x : Fin d, evL (1 - Polynomial.C (γ x) * Polynomial.X)) =
        ∏ u : Fin d, (1 - MvPolynomial.C (Polynomial.C (γ u)) * L) := by
      refine Finset.prod_congr rfl fun u _ => ?_
      simp [evL, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hL_rhs : evL (1 - Polynomial.X ^ d) = 1 - L ^ d := by
      simp [evL, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
    rw [hL_lhs, hL_rhs] at h1
    exact h1
  let eqvFlat : (Fin M_cnt × Fin d) ≃ Fin ((k + 1) * d * 2 ^ (d - 1)) :=
    Fintype.equivFinOfCardEq (by simp [M_cnt, Fintype.card_prod]; ring)
  let C_kum : SigmaPiSigmaCircuit (Polynomial F) ((k + 1) * d) 2 :=
    { terms := fun t =>
        if t.val = 0 then
          { scale := 1, fanin := 0, factors := Fin.elim0 }
        else
          { scale := -1
            fanin := (k + 1) * d * 2 ^ (d - 1)
            factors := fun idx =>
              let p := eqvFlat.symm idx
              let m := p.1
              let u := p.2
              { constCoeff := 1
                linCoeff := fun v =>
                  -(Polynomial.C (γ u) * Polynomial.C ((L_waring m).linCoeff v) *
                    Polynomial.X) } } }
  have hSz : C_kum.size = (k + 1) * d * 2 ^ (d - 1) := by
    unfold C_kum SigmaPiSigmaCircuit.size
    rw [Fin.sum_univ_two]
    simp
  let εC : MvPolynomial (Fin ((k + 1) * d)) (Polynomial F) := MvPolynomial.C Polynomial.X
  have hEvalKum : C_kum.evalPoly =
      1 - ∏ m : Fin M_cnt, (1 - εC ^ d * liftEps ((L_waring m).evalPoly ^ d)) := by
    unfold C_kum SigmaPiSigmaCircuit.evalPoly
    rw [Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    unfold PiSigmaGate.evalPoly
    dsimp only
    have hSub1 : ∀ a b : MvPolynomial (Fin ((k + 1) * d)) (Polynomial F),
        MvPolynomial.C 1 * a + MvPolynomial.C (-1) * b = a - b :=
      fun _ _ => by rw [map_one, map_neg, map_one]; ring
    rw [Fin.prod_univ_zero, hSub1]
    congr 1
    rw [← Equiv.prod_comp eqvFlat, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hInner : (∏ x : Fin d,
        ({ constCoeff := (1 : Polynomial F)
           linCoeff := fun v =>
             -(Polynomial.C (γ (eqvFlat.symm (eqvFlat (m, x))).2) *
               Polynomial.C ((L_waring (eqvFlat.symm (eqvFlat (m, x))).1).linCoeff v) *
               Polynomial.X) } : AffineForm (Polynomial F) ((k + 1) * d)).evalPoly) =
        ∏ u : Fin d,
          (1 - MvPolynomial.C (Polynomial.C (γ u)) * (εC * liftEps (L_waring m).evalPoly)) := by
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Equiv.symm_apply_apply]
      unfold AffineForm.evalPoly liftEps
      have hconst0 : (L_waring m).constCoeff = 0 := rfl
      rw [hconst0, map_zero, zero_add, map_one, map_sum, Finset.mul_sum, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_neg, εC]
      ring
    rw [hInner, hFactorId (εC * liftEps (L_waring m).evalPoly), mul_pow]
    unfold liftEps
    rw [← map_pow, ← map_pow]
  have hTeleGen : ∀ (eA : MvPolynomial (Fin ((k + 1) * d)) (Polynomial F)) {s : ℕ}
      (P : Fin s → MvPolynomial (Fin ((k + 1) * d)) (Polynomial F)),
      ∃ rem : MvPolynomial (Fin ((k + 1) * d)) (Polynomial F),
        1 - (∏ m : Fin s, (1 - eA ^ d * P m)) =
          eA ^ d * (∑ m : Fin s, P m) + eA ^ (d + 1) * rem := by
    intro eA s
    induction s with
    | zero => intro P; exact ⟨0, by simp⟩
    | succ s ih =>
      intro P
      rcases ih (fun m => P m.succ) with ⟨rem, hrem⟩
      let S_tl := ∑ m : Fin s, P m.succ
      have hPs : (∏ m : Fin s, (1 - eA ^ d * P m.succ)) =
          1 - eA ^ d * S_tl - eA ^ (d + 1) * rem := by
        calc
          (∏ m : Fin s, (1 - eA ^ d * P m.succ))
            = 1 - (1 - ∏ m : Fin s, (1 - eA ^ d * P m.succ)) := by ring
          _ = 1 - eA ^ d * S_tl - eA ^ (d + 1) * rem := by rw [hrem]; ring
      have hd_split : eA ^ (2 * d) = eA ^ (d + 1) * eA ^ (d - 1) := by
        rw [← pow_add]; congr 1; omega
      refine ⟨rem - eA ^ (d - 1) * (P 0 * S_tl) - eA ^ d * (P 0 * rem), ?_⟩
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, hPs]
      change 1 - (1 - eA ^ d * P 0) * (1 - eA ^ d * S_tl - eA ^ (d + 1) * rem) =
        eA ^ d * (P 0 + S_tl) +
          eA ^ (d + 1) * (rem - eA ^ (d - 1) * (P 0 * S_tl) - eA ^ d * (P 0 * rem))
      calc
        1 - (1 - eA ^ d * P 0) * (1 - eA ^ d * S_tl - eA ^ (d + 1) * rem)
          = eA ^ d * (P 0 + S_tl) + eA ^ (d + 1) * rem -
              eA ^ (2 * d) * (P 0 * S_tl) - eA ^ (d + 1) * (eA ^ d * (P 0 * rem)) := by ring
        _ = _ := by rw [hd_split]; ring
  rcases hTeleGen εC (fun m : Fin M_cnt => liftEps ((L_waring m).evalPoly ^ d)) with ⟨rem, hRem⟩
  have hMapSum : (∑ m : Fin M_cnt, liftEps ((L_waring m).evalPoly ^ d)) =
      liftEps (sumProdPoly F (k + 1) d) := by
    rw [← hWaringSum]; simp [liftEps, map_sum]
  rw [hMapSum] at hRem
  refine ⟨d, C_kum, hSz.le, rem, ?_⟩
  rw [hEvalKum, hRem]
  dsimp only [εC]
  simp only [MvPolynomial.smul_eq_C_mul, map_pow]

/-! ## 3. All-Non-Homogeneous Reduction, Monomial Isolation, and Homogeneous Impossibility -/

open scoped Classical in
/-- Univariate `ε`-valuation (lowest nonzero coefficient index) of `p : Polynomial F`. -/
noncomputable def epsOrder {F : Type*} [Semiring F] (p : Polynomial F) : ℕ :=
  if h : ∃ k ≤ p.natDegree, p.coeff k ≠ 0 then Nat.find h else 0

/-- Decomposition `p = X^(epsOrder p) * polyShiftDown (epsOrder p) p` with nonzero constant term. -/
theorem epsOrder_spec {F : Type*} [CommSemiring F] {p : Polynomial F} (hp : p ≠ 0) :
    let v := epsOrder p
    p = Polynomial.X ^ v * polyShiftDown v p ∧ (polyShiftDown v p).coeff 0 ≠ 0 := by
  classical
  have hex : ∃ k ≤ p.natDegree, p.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp
    ext k
    by_cases hk : k ≤ p.natDegree
    · exact hall k hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hk)
  have hv_eq : epsOrder p = Nat.find hex := by
    unfold epsOrder
    exact dite_eq_left hex
  have hv_spec := Nat.find_spec hex
  have hv_min : ∀ j < epsOrder p, p.coeff j = 0 := by
    intro j hj
    rw [hv_eq] at hj
    have hnot := Nat.find_min hex hj
    by_contra hcj
    exact hnot ⟨le_trans (Nat.le_of_lt hj) hv_spec.1, hcj⟩
  dsimp only
  refine ⟨(X_pow_mul_polyShiftDown hv_min).symm, ?_⟩
  rw [coeff_polyShiftDown, Nat.add_zero, hv_eq]
  exact hv_spec.2

open scoped Classical in
/-- Minimum `ε`-order across all coefficients (`constCoeff` and `linCoeff i`) of an
`AffineForm (Polynomial F) r`. -/
noncomputable def affineFormEpsOrder {F : Type*} [CommSemiring F] {r : ℕ}
    (L : AffineForm (Polynomial F) r) : ℕ :=
  let active : Finset ℕ :=
    (if L.constCoeff ≠ 0 then {epsOrder L.constCoeff} else ∅) ∪
      ((Finset.univ.filter fun i : Fin r => L.linCoeff i ≠ 0).image
        fun i => epsOrder (L.linCoeff i))
  if h : active.Nonempty then active.min' h else 0

/-- Primitive `ε`-shifted `AffineForm` obtained by factoring out `X^(affineFormEpsOrder L)`. -/
noncomputable def affineFormStripEps {F : Type*} [CommSemiring F] {r : ℕ}
    (L : AffineForm (Polynomial F) r) : AffineForm (Polynomial F) r :=
  let m := affineFormEpsOrder L
  { constCoeff := polyShiftDown m L.constCoeff
    linCoeff := fun i => polyShiftDown m (L.linCoeff i) }

/-- Correctness of `affineFormStripEps`: when `L.evalPoly ≠ 0`, factoring out `X^m` leaves at
least one nonzero coefficient at `ε = 0`. -/
theorem affineFormStripEps_spec {F : Type*} [CommSemiring F] {r : ℕ}
    {L : AffineForm (Polynomial F) r} (hL : L.evalPoly ≠ 0) :
    let m := affineFormEpsOrder L
    let L' := affineFormStripEps L
    L.evalPoly = (Polynomial.X ^ m : Polynomial F) • L'.evalPoly ∧
    (L'.constCoeff.coeff 0 ≠ 0 ∨ ∃ i : Fin r, (L'.linCoeff i).coeff 0 ≠ 0) := by
  classical
  let active : Finset ℕ :=
    (if L.constCoeff ≠ 0 then {epsOrder L.constCoeff} else ∅) ∪
      ((Finset.univ.filter fun i : Fin r => L.linCoeff i ≠ 0).image
        fun i => epsOrder (L.linCoeff i))
  have hActNe : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hL
    have hc0 : L.constCoeff = 0 := by
      by_contra hne
      have : epsOrder L.constCoeff ∈ active :=
        Finset.mem_union_left _ (by simp [hne])
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hlin0 : ∀ i : Fin r, L.linCoeff i = 0 := by
      intro i
      by_contra hne
      have : epsOrder (L.linCoeff i) ∈ active :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩, rfl⟩)
      rw [hemp] at this; exact Finset.notMem_empty _ this
    simp [AffineForm.evalPoly, hc0, hlin0]
  have hm_def : affineFormEpsOrder L = active.min' hActNe := by
    unfold affineFormEpsOrder
    exact dite_eq_left hActNe
  dsimp only
  unfold affineFormStripEps
  dsimp only
  generalize hm_gen : affineFormEpsOrder L = m
  rw [hm_gen] at hm_def
  have hc_shift : Polynomial.X ^ m * polyShiftDown m L.constCoeff = L.constCoeff := by
    by_cases hc0 : L.constCoeff = 0
    · simp [hc0, polyShiftDown]
    · apply X_pow_mul_polyShiftDown
      intro j hj
      have hmem : epsOrder L.constCoeff ∈ active :=
        Finset.mem_union_left _ (by simp [hc0])
      have hm_le : m ≤ epsOrder L.constCoeff := by
        rw [hm_def]; exact Finset.min'_le active _ hmem
      have hspec := (epsOrder_spec hc0).1
      have hc_eq := congrArg (fun p => p.coeff j) hspec
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at hc_eq
      exact hc_eq
  have hl_shift : ∀ i : Fin r,
      Polynomial.X ^ m * polyShiftDown m (L.linCoeff i) = L.linCoeff i := by
    intro i
    by_cases hi0 : L.linCoeff i = 0
    · simp [hi0, polyShiftDown]
    · apply X_pow_mul_polyShiftDown
      intro j hj
      have hmem : epsOrder (L.linCoeff i) ∈ active :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩, rfl⟩)
      have hm_le : m ≤ epsOrder (L.linCoeff i) := by
        rw [hm_def]; exact Finset.min'_le active _ hmem
      have hspec := (epsOrder_spec hi0).1
      have hc_eq := congrArg (fun p => p.coeff j) hspec
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at hc_eq
      exact hc_eq
  refine ⟨?_, ?_⟩
  · unfold AffineForm.evalPoly
    dsimp only
    rw [MvPolynomial.smul_eq_C_mul, mul_add, ← MvPolynomial.C_mul, hc_shift, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← MvPolynomial.C_mul, hl_shift]
  · have hm_mem : m ∈ active := by rw [hm_def]; exact Finset.min'_mem active hActNe
    rcases Finset.mem_union.mp hm_mem with hm_c | hm_l
    · split_ifs at hm_c with hc0
      · rw [Finset.mem_singleton] at hm_c
        left
        rw [hm_c]
        exact (epsOrder_spec hc0).2
      · exact False.elim (Finset.notMem_empty _ hm_c)
    · rcases Finset.mem_image.mp hm_l with ⟨i, hi_f, hm_i⟩
      have hi0 : L.linCoeff i ≠ 0 := (Finset.mem_filter.mp hi_f).2
      right
      refine ⟨i, ?_⟩
      rw [← hm_i]
      exact (epsOrder_spec hi0).2

/-- Strip all `ε`-powers from a nonzero `PiSigmaGate (Polynomial F) r` into a valuation `v` and
a primitive gate whose scale and every factor are nonzero at `ε = 0`. -/
theorem piSigmaGate_strip_eps {F : Type*} [Field F] {r : ℕ}
    {G : PiSigmaGate (Polynomial F) r} (hG : G.evalPoly ≠ 0) :
    ∃ (v : ℕ) (G' : PiSigmaGate (Polynomial F) r),
      G'.fanin = G.fanin ∧
      G.evalPoly = (Polynomial.X ^ v : Polynomial F) • G'.evalPoly ∧
      G'.scale.coeff 0 ≠ 0 ∧
      ∀ j : Fin G'.fanin,
        (G'.factors j).constCoeff.coeff 0 ≠ 0 ∨
          ∃ i : Fin r, ((G'.factors j).linCoeff i).coeff 0 ≠ 0 := by
  have hsc : G.scale ≠ 0 := by
    intro h0; apply hG; simp [PiSigmaGate.evalPoly, h0]
  have hfac : ∀ j : Fin G.fanin, (G.factors j).evalPoly ≠ 0 := by
    intro j h0; apply hG
    unfold PiSigmaGate.evalPoly
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
  let v₀ := epsOrder G.scale
  let vj : Fin G.fanin → ℕ := fun j => affineFormEpsOrder (G.factors j)
  let G' : PiSigmaGate (Polynomial F) r :=
    { scale := polyShiftDown v₀ G.scale
      fanin := G.fanin
      factors := fun j => affineFormStripEps (G.factors j) }
  refine ⟨v₀ + ∑ j : Fin G.fanin, vj j, G', rfl, ?_, (epsOrder_spec hsc).2,
    fun j => (affineFormStripEps_spec (hfac j)).2⟩
  unfold PiSigmaGate.evalPoly
  have hsc_eq := (epsOrder_spec hsc).1
  have hprod_eq : (∏ j : Fin G.fanin, (G.factors j).evalPoly) =
      MvPolynomial.C (Polynomial.X ^ (∑ j : Fin G.fanin, vj j)) *
        ∏ j : Fin G.fanin, (G'.factors j).evalPoly := by
    have hl : ∀ j : Fin G.fanin, (G.factors j).evalPoly =
        MvPolynomial.C (Polynomial.X ^ vj j) * (G'.factors j).evalPoly := by
      intro j
      simpa [MvPolynomial.smul_eq_C_mul] using (affineFormStripEps_spec (hfac j)).1
    simp_rw [hl, Finset.prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  rw [hprod_eq, MvPolynomial.smul_eq_C_mul, pow_add, MvPolynomial.C_mul]
  calc
    MvPolynomial.C G.scale *
        (MvPolynomial.C (Polynomial.X ^ ∑ j : Fin G.fanin, vj j) *
          ∏ j : Fin G.fanin, (G'.factors j).evalPoly)
      = MvPolynomial.C (Polynomial.X ^ v₀ * G'.scale) *
          (MvPolynomial.C (Polynomial.X ^ ∑ j : Fin G.fanin, vj j) *
            ∏ j : Fin G.fanin, (G'.factors j).evalPoly) := by
          dsimp only [G', v₀]; rw [← hsc_eq]
    _ = MvPolynomial.C (Polynomial.X ^ v₀) *
          MvPolynomial.C (Polynomial.X ^ ∑ j : Fin G.fanin, vj j) *
          (MvPolynomial.C G'.scale * ∏ j : Fin G.fanin, (G'.factors j).evalPoly) := by
          rw [MvPolynomial.C_mul]; ring

/-- Compose an `n`-variate polynomial `f` with `n` homogeneous linear forms
`L : Fin n → Fin r → F`. -/
noncomputable def compHomogLinear {F : Type*} [CommSemiring F] {n r : ℕ}
    (L : Fin n → Fin r → F) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin r) F :=
  MvPolynomial.aeval (fun u : Fin n => ∑ w : Fin r, MvPolynomial.C (L u w) * MvPolynomial.X w) f

/-- Inductive reduction of border depth-three circuits to the all-non-homogeneous setting:
if `f ∈ F[X_0, ..., X_{n-1}]` lies in `HasBorderSigmaPiSigma F n k s`, then after eliminating
`t ≤ k - m` linear forms via a full-rank linear projection `L : Fin n → Fin (n - t) → F`
(witnessed by an injective `basisIdx`), the projected polynomial `compHomogLinear L f` is
border-approximated by `m ≤ k` product gates of total fan-in `≤ s` that are all-non-homogeneous
at `ε = 0`. -/
theorem allNonHomog_border_reduction {F : Type*} [Field F] {n k s : ℕ}
    {f : MvPolynomial (Fin n) F} (hBorder : HasBorderSigmaPiSigma F n k s f) :
    ∃ (m t : ℕ) (_hm : m ≤ k) (_ht_km : t ≤ k - m) (_ht_n : t ≤ n)
      (L : Fin n → Fin (n - t) → F) (basisIdx : Fin (n - t) → Fin n),
      Function.Injective basisIdx ∧
      (∀ w w' : Fin (n - t), L (basisIdx w) w' = if w = w' then 1 else 0) ∧
      ∃ (M : ℕ) (vEps : Fin m → ℕ) (G : Fin m → PiSigmaGate (Polynomial F) (n - t))
        (rem : MvPolynomial (Fin (n - t)) (Polynomial F)),
        (∑ i : Fin m, (G i).fanin) ≤ s ∧
        (∀ i : Fin m, vEps i ≤ M ∧ ((G i).mapRing Polynomial.constantCoeff).IsAllNonHomog) ∧
        (Polynomial.X ^ M : Polynomial F) • liftEps (compHomogLinear L f) +
            (Polynomial.X ^ (M + 1) : Polynomial F) • rem =
          ∑ i : Fin m, (Polynomial.X ^ vEps i : Polynomial F) • (G i).evalPoly := by
  classical
  rcases hBorder with ⟨M, C₀, hC₀_sz, hApprox₀⟩
  suffices hInd : ∀ (curK r_cur t : ℕ), r_cur + t = n →
      ∀ (L : Fin n → Fin r_cur → F) (basisIdx : Fin r_cur → Fin n),
      Function.Injective basisIdx →
      (∀ w w' : Fin r_cur, L (basisIdx w) w' = if w = w' then 1 else 0) →
      ∀ (C : SigmaPiSigmaCircuit (Polynomial F) r_cur curK),
        C.size ≤ s →
        BorderApproximatesAt C.evalPoly (compHomogLinear L f) M →
        ∃ (m r_out t_out : ℕ) (_hm : m ≤ curK) (_ht_out : t_out ≤ t + (curK - m))
          (_hr_out : r_out + t_out = n)
          (L' : Fin n → Fin r_out → F)
          (basisIdx' : Fin r_out → Fin n),
          Function.Injective basisIdx' ∧
          (∀ w w' : Fin r_out, L' (basisIdx' w) w' = if w = w' then 1 else 0) ∧
          ∃ (vEps : Fin m → ℕ) (G : Fin m → PiSigmaGate (Polynomial F) r_out)
            (rem : MvPolynomial (Fin r_out) (Polynomial F)),
            (∑ i : Fin m, (G i).fanin) ≤ s ∧
            (∀ i : Fin m, vEps i ≤ M ∧ ((G i).mapRing Polynomial.constantCoeff).IsAllNonHomog) ∧
            (Polynomial.X ^ M : Polynomial F) • liftEps (compHomogLinear L' f) +
                (Polynomial.X ^ (M + 1) : Polynomial F) • rem =
              ∑ i : Fin m, (Polynomial.X ^ vEps i : Polynomial F) • (G i).evalPoly by
    have hId : compHomogLinear (fun u w : Fin n => if u = w then (1 : F) else 0) f = f := by
      unfold compHomogLinear
      have hX : (fun u : Fin n => ∑ w : Fin n,
          MvPolynomial.C (if u = w then (1 : F) else 0) * MvPolynomial.X w) = MvPolynomial.X := by
        funext u
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
      rw [hX]
      exact DFunLike.congr_fun MvPolynomial.aeval_X_left f
    have hApproxId : BorderApproximatesAt C₀.evalPoly
        (compHomogLinear (fun u w : Fin n => if u = w then (1 : F) else 0) f) M := by
      rw [hId]; exact hApprox₀
    obtain ⟨m, r_out, t_out, hm, ht_out, hr_out, L', basisIdx', hinj', hbas', vEps, G, rem, hSz,
      hAll, hEq⟩ :=
      hInd k n 0 (Nat.add_zero n) (fun u w => if u = w then 1 else 0) id Function.injective_id
        (fun _ _ => rfl) C₀ hC₀_sz hApproxId
    have hr_sub : r_out = n - t_out := by omega
    subst hr_sub
    exact ⟨m, t_out, hm, by omega, by omega, L', basisIdx', hinj', hbas', M, vEps, G, rem, hSz,
      hAll, hEq⟩
  intro curK
  induction curK using Nat.strong_induction_on with
  | ind curK ih =>
    intro r_cur t hr_cur L basisIdx hInj hBas C hCsize hApprox
    by_cases hDrop : ∃ i₀ : Fin curK,
        (C.terms i₀).evalPoly = 0 ∨
          ∃ qPoly, (C.terms i₀).evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qPoly
    · rcases hDrop with ⟨i₀, hZeroOrHigh⟩
      have hi₀_lt : i₀.val < curK := i₀.isLt
      let k' := curK - 1
      let embSkip : Fin k' → Fin curK := fun j =>
        if j.val < i₀.val then ⟨j.val, by have hj := j.isLt; omega⟩
        else ⟨j.val + 1, by have hj := j.isLt; omega⟩
      have hemb_inj : Function.Injective embSkip := by
        intro j₁ j₂ heq
        have hj1 := j₁.isLt; have hj2 := j₂.isLt
        have hv := congrArg Fin.val heq
        dsimp only [embSkip] at hv
        split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
      have hemb_ne : ∀ j : Fin k', embSkip j ≠ i₀ := by
        intro j heq
        have hj := j.isLt
        have hv := congrArg Fin.val heq
        dsimp only [embSkip] at hv
        split_ifs at hv <;> dsimp at hv <;> omega
      let C' : SigmaPiSigmaCircuit (Polynomial F) r_cur k' :=
        { terms := fun j => C.terms (embSkip j) }
      have himg_eq : Finset.univ.image embSkip = (Finset.univ : Finset (Fin curK)).erase i₀ := by
        ext x
        have hx := x.isLt
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨hemb_ne j, trivial⟩
        · rintro ⟨hne, _⟩
          by_cases hlt : x.val < i₀.val
          · refine ⟨⟨x.val, by omega⟩, ?_⟩
            ext; simp [embSkip, hlt]
          · have hgt : i₀.val < x.val := by
              have : x.val ≠ i₀.val := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
            ext; dsimp only [embSkip]; rw [ite_eq_right (by omega)]; dsimp; omega
      have hC'_sz : C'.size ≤ s := by
        have hle : C'.size ≤ C.size := by
          unfold SigmaPiSigmaCircuit.size C'
          dsimp only
          rw [← Finset.sum_image (f := fun x : Fin curK => (C.terms x).fanin)
            (fun x _ y _ h => hemb_inj h), himg_eq]
          exact Finset.sum_le_sum_of_subset (f := fun x : Fin curK => (C.terms x).fanin)
            (Finset.erase_subset _ _)
        exact le_trans hle hCsize
      have hEvalSplit : C.evalPoly = (C.terms i₀).evalPoly + C'.evalPoly := by
        unfold SigmaPiSigmaCircuit.evalPoly C'
        dsimp only
        rw [← Finset.sum_image (f := fun x : Fin curK => (C.terms x).evalPoly)
          (fun x _ y _ h => hemb_inj h), himg_eq]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      have hApprox' : BorderApproximatesAt C'.evalPoly (compHomogLinear L f) M := by
        rcases hApprox with ⟨rem₀, hrem₀⟩
        rcases hZeroOrHigh with h0 | ⟨qPoly, hq⟩
        · refine ⟨rem₀, ?_⟩
          rw [hEvalSplit, h0, zero_add] at hrem₀
          exact hrem₀
        · refine ⟨rem₀ - qPoly, ?_⟩
          have h1 : C'.evalPoly = C.evalPoly - (C.terms i₀).evalPoly := by
            rw [hEvalSplit]; abel
          rw [h1, hrem₀, hq, smul_sub]
          abel
      obtain ⟨m, r_out, t_out, hm, ht_out, hr_out, L', basisIdx', hinj', hbas', vEps, G, rem,
        hSz, hAll, hEq⟩ :=
        ih k' (by omega) r_cur t hr_cur L basisIdx hInj hBas C' hC'_sz hApprox'
      exact ⟨m, r_out, t_out, by omega, by omega, hr_out, L', basisIdx', hinj', hbas', vEps, G,
        rem, hSz, hAll, hEq⟩
    · push Not at hDrop
      have hGateSpec : ∀ i : Fin curK,
          ∃ (v : ℕ) (G' : PiSigmaGate (Polynomial F) r_cur),
            v ≤ M ∧ G'.fanin = (C.terms i).fanin ∧
            (C.terms i).evalPoly = (Polynomial.X ^ v : Polynomial F) • G'.evalPoly ∧
            G'.scale.coeff 0 ≠ 0 ∧
            ∀ j : Fin G'.fanin,
              (G'.factors j).constCoeff.coeff 0 ≠ 0 ∨
                ∃ w : Fin r_cur, ((G'.factors j).linCoeff w).coeff 0 ≠ 0 := by
        intro i
        obtain ⟨v, G', hfan, hEqG, hsc0, hfac0⟩ := piSigmaGate_strip_eps (hDrop i).1
        have hv_le : v ≤ M := by
          by_contra hgt
          have hv_pow : (Polynomial.X : Polynomial F) ^ v =
              Polynomial.X ^ (M + 1) * Polynomial.X ^ (v - (M + 1)) := by
            rw [← pow_add]; congr 1; omega
          apply (hDrop i).2 ((Polynomial.X ^ (v - (M + 1)) : Polynomial F) • G'.evalPoly)
          rw [hEqG, hv_pow, mul_smul]
        exact ⟨v, G', hv_le, hfan, hEqG, hsc0, hfac0⟩
      let vCur : Fin curK → ℕ := fun i => Classical.choose (hGateSpec i)
      let GCur : Fin curK → PiSigmaGate (Polynomial F) r_cur :=
        fun i => Classical.choose (Classical.choose_spec (hGateSpec i))
      have hvCur_le : ∀ i, vCur i ≤ M :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hGateSpec i))).1
      have hGCur_fan : ∀ i, (GCur i).fanin = (C.terms i).fanin :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hGateSpec i))).2.1
      have hGCur_eq : ∀ i,
          (C.terms i).evalPoly = (Polynomial.X ^ vCur i : Polynomial F) • (GCur i).evalPoly :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hGateSpec i))).2.2.1
      have hGCur_sc : ∀ i, (GCur i).scale.coeff 0 ≠ 0 :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hGateSpec i))).2.2.2.1
      have hGCur_fac : ∀ i (j : Fin (GCur i).fanin),
          ((GCur i).factors j).constCoeff.coeff 0 ≠ 0 ∨
            ∃ w : Fin r_cur, (((GCur i).factors j).linCoeff w).coeff 0 ≠ 0 :=
        fun i j => (Classical.choose_spec (Classical.choose_spec (hGateSpec i))).2.2.2.2 j
      by_cases hHasHomog : ∃ (i₀ : Fin curK) (j₀ : Fin (GCur i₀).fanin),
          ((GCur i₀).factors j₀).constCoeff.coeff 0 = 0
      · rcases hHasHomog with ⟨i₀, j₀, hc0_zero⟩
        obtain ⟨w_star, hw_star⟩ := (hGCur_fac i₀ j₀).resolve_left (not_not.mpr hc0_zero)
        have hr_pos : 1 ≤ r_cur := Nat.lt_of_le_of_lt (Nat.zero_le _) w_star.isLt
        let r := r_cur - 1
        have hr_eq : r_cur = r + 1 := by omega
        let eCast : Fin (r + 1) ≃ Fin r_cur := (finCongr hr_eq).symm
        let w0 : Fin (r + 1) := eCast.symm w_star
        let σ : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap 0 w0
        let perm : Fin (r + 1) ≃ Fin r_cur := σ.trans eCast
        let fac₀ := (GCur i₀).factors j₀
        let a : Fin (r + 1) → F := fun u => (fac₀.linCoeff (perm u)).coeff 0
        have ha0 : a 0 ≠ 0 := by
          dsimp only [a, perm, w0, σ]
          simpa using hw_star
        let M_lin : Fin r_cur → Fin (r + 1) → F := fun w v =>
          let u := perm.symm w
          if u = 0 then
            if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v
          else
            if v = u then 1 else 0
        let M_lin_eps : Fin r_cur → Fin (r + 1) → Polynomial F :=
          fun w v => Polynomial.C (M_lin w v)
        let fac₁ := fac₀.compLinear M_lin_eps
        have hfac₁_c0 : fac₁.constCoeff.coeff 0 = 0 := hc0_zero
        have hfac₁_lin : ∀ v : Fin (r + 1),
            (fac₁.linCoeff v).coeff 0 = if v = 0 then 1 else 0 := by
          intro v
          dsimp only [fac₁, AffineForm.compLinear, M_lin_eps]
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_mul_C]
          rw [← Equiv.sum_comp perm]
          have hterm : ∀ u : Fin (r + 1),
              (fac₀.linCoeff (perm u)).coeff 0 * M_lin (perm u) v =
                a u * (if u = 0 then (if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v)
                       else (if v = u then 1 else 0)) := by
            intro u; dsimp only [M_lin, a]; rw [Equiv.symm_apply_apply]
          simp_rw [hterm]
          rw [Fin.sum_univ_succ]
          have htail_simp : ∀ x : Fin r,
              a x.succ * (if x.succ = 0 then (if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v)
                          else (if v = x.succ then 1 else 0)) =
              a x.succ * (if v = x.succ then 1 else 0) :=
            fun x => by rw [ite_eq_right (Fin.succ_ne_zero x)]
          simp_rw [htail_simp]
          by_cases hv0 : v = 0
          · subst hv0
            simp only [↓reduceIte, mul_inv_cancel₀ ha0]
            have hrest :
                (∑ x : Fin r, a x.succ * (if (0 : Fin (r + 1)) = x.succ then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (Fin.succ_ne_zero x).symm, mul_zero]
            rw [hrest, add_zero]
          · simp only [↓reduceIte, hv0]
            obtain ⟨v', rfl⟩ := Fin.eq_succ_of_ne_zero hv0
            rw [Finset.sum_eq_single v']
            · rw [ite_eq_left rfl, mul_one]
              calc
                a 0 * (-(a 0)⁻¹ * a v'.succ) + a v'.succ
                  = -(a 0 * (a 0)⁻¹) * a v'.succ + a v'.succ := by ring
                _ = 0 := by rw [mul_inv_cancel₀ ha0]; ring
            · intro x _ hxne
              have hne_s : v'.succ ≠ x.succ := fun h => hxne (Fin.succ_inj.mp h).symm
              rw [ite_eq_right hne_s, mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ v') hnot
        let c_rem : Polynomial F := polyShiftDown 1 fac₁.constCoeff
        let p_eps : Polynomial F := polyShiftDown 1 (fac₁.linCoeff 0 - 1)
        let r_eps : Fin r → Polynomial F := fun u => polyShiftDown 1 (fac₁.linCoeff u.succ)
        have hc_rem_eq : fac₁.constCoeff = Polynomial.X * c_rem := by
          simpa using (X_pow_mul_polyShiftDown (m := 1) (p := fac₁.constCoeff) fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; exact hfac₁_c0).symm
        have hp_eps_eq : fac₁.linCoeff 0 = 1 + Polynomial.X * p_eps := by
          have h1 : Polynomial.X ^ 1 * p_eps = fac₁.linCoeff 0 - 1 := by
            apply X_pow_mul_polyShiftDown
            intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            rw [Polynomial.coeff_sub, hfac₁_lin 0, ite_eq_left rfl,
              Polynomial.coeff_one, ite_eq_left rfl, sub_self]
          calc
            fac₁.linCoeff 0 = 1 + (fac₁.linCoeff 0 - 1) := by ring
            _ = 1 + Polynomial.X * p_eps := by rw [← h1, pow_one]
        have hr_eps_eq : ∀ u : Fin r, fac₁.linCoeff u.succ = Polynomial.X * r_eps u := by
          intro u
          simpa using (X_pow_mul_polyShiftDown (m := 1) (p := fac₁.linCoeff u.succ) fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; rw [hfac₁_lin u.succ, ite_eq_right (Fin.succ_ne_zero u)]).symm
        let q_eps : Polynomial F := ∑ d_u ∈ Finset.range (M + 1), (-Polynomial.X * p_eps) ^ d_u
        have hq_inv :
            (1 + Polynomial.X * p_eps) * q_eps = 1 - (-Polynomial.X * p_eps) ^ (M + 1) := by
          have h1 : 1 - (-Polynomial.X * p_eps) = 1 + Polynomial.X * p_eps := by ring
          rw [← h1, mul_comm]
          exact geom_sum_mul_neg (-Polynomial.X * p_eps) (M + 1)
        let R_tail : AffineForm (Polynomial F) r :=
          { constCoeff := c_rem, linCoeff := r_eps }
        let rep : AffineForm (Polynomial F) (r + 1) :=
          { constCoeff := -Polynomial.X * q_eps * c_rem
            linCoeff := Fin.cons 0 fun u => -Polynomial.X * q_eps * r_eps u }
        let dropZeroForm : AffineForm (Polynomial F) (r + 1) → AffineForm (Polynomial F) r :=
          fun L_f => { constCoeff := L_f.constCoeff, linCoeff := fun u => L_f.linCoeff u.succ }
        let dropZeroGate : PiSigmaGate (Polynomial F) (r + 1) → PiSigmaGate (Polynomial F) r :=
          fun G_f =>
            { scale := G_f.scale
              fanin := G_f.fanin
              factors := fun j => dropZeroForm (G_f.factors j) }
        let ψ_map : MvPolynomial (Fin (r + 1)) (Polynomial F) →ₐ[Polynomial F]
            MvPolynomial (Fin r) (Polynomial F) :=
          MvPolynomial.aeval (Fin.cons
            (MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly)
            fun u : Fin r => MvPolynomial.X u)
        have hψ_C : ∀ c : Polynomial F, ψ_map (MvPolynomial.C c) = MvPolynomial.C c := by
          intro c
          simp only [ψ_map, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            MvPolynomial.smul_eq_C_mul, mul_one]
        have hDropSubst_eval : ∀ L_f : AffineForm (Polynomial F) (r + 1),
            (dropZeroForm (L_f.substVar 0 rep)).evalPoly = ψ_map L_f.evalPoly := by
          intro L_f
          unfold dropZeroForm AffineForm.substVar AffineForm.evalPoly ψ_map
          simp only [Fin.succ_ne_zero, ↓reduceIte, map_add, MvPolynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, map_sum,
            map_mul, MvPolynomial.aeval_X]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          unfold AffineForm.evalPoly
          dsimp only [rep, R_tail]
          simp only [Fin.cons_succ, mul_add, Finset.mul_sum, MvPolynomial.C_mul]
          simp_rw [add_mul]
          rw [Finset.sum_add_distrib]
          simp only [mul_assoc]
          have hRearr : ∀ (a b s1 s2 : MvPolynomial (Fin r) (Polynomial F)),
              a + (b + (s1 + s2)) = a + (b + (s2 + s1)) := fun _ _ _ _ => by abel
          simp only [add_assoc]
          exact hRearr _ _ _ _
        have hfac₁_kill : ∃ qKill : MvPolynomial (Fin r) (Polynomial F),
            ψ_map fac₁.evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qKill := by
          have hev1 : ψ_map fac₁.evalPoly =
              MvPolynomial.C ((1 + Polynomial.X * p_eps) * (-Polynomial.X * q_eps) + Polynomial.X) *
                R_tail.evalPoly := by
            have hfac₁_split : fac₁.evalPoly =
                MvPolynomial.C (1 + Polynomial.X * p_eps) * MvPolynomial.X 0 +
                  MvPolynomial.C Polynomial.X *
                    (MvPolynomial.C c_rem +
                      ∑ u : Fin r, MvPolynomial.C (r_eps u) * MvPolynomial.X u.succ) := by
              unfold AffineForm.evalPoly
              rw [Fin.sum_univ_succ]
              simp only [hc_rem_eq, hp_eps_eq, hr_eps_eq, MvPolynomial.C_mul, mul_add,
                Finset.mul_sum, mul_assoc]
              have hAdd3 : ∀ (a b c : MvPolynomial (Fin (r + 1)) (Polynomial F)),
                  a + (b + c) = b + (a + c) := fun _ _ _ => by abel
              exact hAdd3 _ _ _
            have hψ_tail : ψ_map (MvPolynomial.C c_rem +
                ∑ u : Fin r, MvPolynomial.C (r_eps u) * MvPolynomial.X u.succ) =
                R_tail.evalPoly := by
              unfold AffineForm.evalPoly
              dsimp only [R_tail]
              rw [map_add, hψ_C, map_sum]
              congr 1
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [map_mul, hψ_C]
              simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_succ]
            have hψ_X0 : ψ_map (MvPolynomial.X 0) =
                MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly := by
              simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_zero]
            rw [hfac₁_split, map_add, map_mul, map_mul, hψ_C, hψ_C, hψ_X0, hψ_tail,
              ← mul_assoc, ← MvPolynomial.C_mul, ← add_mul, ← MvPolynomial.C_add]
          have hsc_kill : (1 + Polynomial.X * p_eps) * (-Polynomial.X * q_eps) + Polynomial.X =
              Polynomial.X ^ (M + 1) * (Polynomial.X * (-p_eps) ^ (M + 1)) := by
            have hGen : ∀ (x p q : Polynomial F),
                (1 + x * p) * q = 1 - (-x * p) ^ (M + 1) →
                (1 + x * p) * (-x * q) + x = x ^ (M + 1) * (x * (-p) ^ (M + 1)) := by
              intro x p q hq
              calc
                (1 + x * p) * (-x * q) + x
                  = -x * ((1 + x * p) * q) + x := by ring
                _ = -x * (1 - (-x * p) ^ (M + 1)) + x := by rw [hq]
                _ = x * ((-1 * p) * x) ^ (M + 1) := by ring
                _ = x ^ (M + 1) * (x * (-p) ^ (M + 1)) := by rw [mul_pow]; ring
            exact hGen Polynomial.X p_eps q_eps hq_inv
          rw [hev1, hsc_kill, MvPolynomial.C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
          exact ⟨MvPolynomial.C (Polynomial.X * (-p_eps) ^ (M + 1)) * R_tail.evalPoly, rfl⟩
        let φ_comp : MvPolynomial (Fin r_cur) (Polynomial F) →ₐ[Polynomial F]
            MvPolynomial (Fin (r + 1)) (Polynomial F) :=
          MvPolynomial.aeval (fun w : Fin r_cur =>
            ∑ v : Fin (r + 1), MvPolynomial.C (M_lin_eps w v) * MvPolynomial.X v)
        let Φ_step := ψ_map.comp φ_comp
        have hGateTrans : ∀ i : Fin curK,
            (dropZeroGate (((C.terms i).compLinear M_lin_eps).substVar 0 rep)).evalPoly =
              Φ_step (C.terms i).evalPoly := by
          intro i
          dsimp only [Φ_step, AlgHom.comp_apply]
          rw [← PiSigmaGate.evalPoly_compLinear]
          let G₁ := (C.terms i).compLinear M_lin_eps
          unfold dropZeroGate PiSigmaGate.substVar PiSigmaGate.evalPoly
          rw [map_mul, hψ_C, map_prod]
          congr 1
          exact Finset.prod_congr rfl fun j _ => hDropSubst_eval (G₁.factors j)
        have hi₀_kill : ∃ qGate : MvPolynomial (Fin r) (Polynomial F),
            Φ_step (C.terms i₀).evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qGate := by
          rcases hfac₁_kill with ⟨qKill, hqKill⟩
          rw [hGCur_eq i₀]
          have hsmul1 : Φ_step ((Polynomial.X ^ vCur i₀ : Polynomial F) • (GCur i₀).evalPoly) =
              (Polynomial.X ^ vCur i₀ : Polynomial F) • Φ_step (GCur i₀).evalPoly :=
            map_smul Φ_step _ _
          rw [hsmul1]
          have hG0_map : Φ_step (GCur i₀).evalPoly =
              MvPolynomial.C (GCur i₀).scale *
                ∏ j : Fin (GCur i₀).fanin,
                  ψ_map (((GCur i₀).factors j).compLinear M_lin_eps).evalPoly := by
            dsimp only [Φ_step, AlgHom.comp_apply]
            rw [← PiSigmaGate.evalPoly_compLinear]
            unfold PiSigmaGate.compLinear PiSigmaGate.evalPoly
            rw [map_mul, hψ_C, map_prod]
          rw [hG0_map, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            show ((GCur i₀).factors j₀).compLinear M_lin_eps = fac₁ from rfl, hqKill]
          simp only [MvPolynomial.smul_eq_C_mul]
          have hMul5 : ∀ (a b c d e : MvPolynomial (Fin r) (Polynomial F)),
              a * (b * ((c * d) * e)) = c * (a * b * d * e) := fun _ _ _ _ _ => by ring
          exact ⟨_, hMul5 _ _ _ _ _⟩
        let L_next : Fin n → Fin r → F := fun u z =>
          ∑ w : Fin r_cur, L u w * M_lin w z.succ
        let basisIdx_next : Fin r → Fin n := fun z => basisIdx (perm z.succ)
        have hInj_next : Function.Injective basisIdx_next :=
          hInj.comp (perm.injective.comp (fun _ _ h => Fin.succ_inj.mp h))
        have hBas_next : ∀ z z' : Fin r,
            L_next (basisIdx_next z) z' = if z = z' then 1 else 0 := by
          intro z z'
          dsimp only [L_next, basisIdx_next]
          rw [Finset.sum_eq_single (perm z.succ)]
          · rw [hBas (perm z.succ) (perm z.succ), ite_eq_left rfl, one_mul]
            dsimp only [M_lin]
            rw [Equiv.symm_apply_apply, ite_eq_right (Fin.succ_ne_zero z)]
            by_cases hzz : z = z'
            · subst hzz; simp
            · have hne : z'.succ ≠ z.succ := fun h => hzz (Fin.succ_inj.mp h).symm
              rw [ite_eq_right hne, ite_eq_right hzz]
          · intro w _ hwne
            rw [hBas (perm z.succ) w, ite_eq_right hwne.symm, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hLHS_mod_X : ∃ Δf : MvPolynomial (Fin r) (Polynomial F),
            Φ_step (liftEps (compHomogLinear L f)) =
              liftEps (compHomogLinear L_next f) + (Polynomial.X : Polynomial F) • Δf := by
          have hcc_negX : Polynomial.constantCoeff (-Polynomial.X * q_eps) = 0 := by
            rw [map_mul, map_neg, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero,
              neg_zero, zero_mul]
          have hcc_C : ∀ a : F, Polynomial.constantCoeff (Polynomial.C a) = a := fun a => by
            rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
          have heps0_gen : ∀ g : MvPolynomial (Fin n) F,
              epsCoeff 0 (Φ_step (liftEps (compHomogLinear L g))) = compHomogLinear L_next g := by
            have hφ_C : ∀ c : Polynomial F, φ_comp (MvPolynomial.C c) = MvPolynomial.C c := by
              intro c
              simp only [φ_comp, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
                MvPolynomial.smul_eq_C_mul, mul_one]
            have hφ_X : ∀ w : Fin r_cur,
                φ_comp (MvPolynomial.X w) =
                  ∑ v : Fin (r + 1), MvPolynomial.C (M_lin_eps w v) * MvPolynomial.X v := by
              intro w
              simp only [φ_comp, MvPolynomial.aeval_X]
            have hψ_X0 : ψ_map (MvPolynomial.X 0) =
                MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly := by
              simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_zero]
            have hψ_Xsucc : ∀ z : Fin r, ψ_map (MvPolynomial.X z.succ) = MvPolynomial.X z := by
              intro z
              simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_succ]
            intro g
            have heval0 : ∀ Q : MvPolynomial (Fin r) (Polynomial F),
                epsCoeff 0 Q = MvPolynomial.map Polynomial.constantCoeff Q := by
              intro Q; ext α
              rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.constantCoeff_apply]
            rw [heval0]
            dsimp only [Φ_step, AlgHom.comp_apply, liftEps, compHomogLinear]
            induction g using MvPolynomial.induction_on with
            | C c =>
              simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
                MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.map_C, hφ_C, hψ_C, hcc_C]
            | add p₁ p₂ ih₁ ih₂ =>
              rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂, map_add]
            | mul_X p₁ u ih₁ =>
              rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih₁, MvPolynomial.aeval_X,
                map_mul, MvPolynomial.aeval_X]
              refine congrArg (_ * ·) ?_
              rw [map_sum, map_sum, map_sum, map_sum]
              have hTermW : ∀ w : Fin r_cur,
                  (MvPolynomial.map Polynomial.constantCoeff)
                    (ψ_map (φ_comp ((MvPolynomial.map Polynomial.C)
                      (MvPolynomial.C (L u w) * MvPolynomial.X w)))) =
                  ∑ z : Fin r, MvPolynomial.C (L u w * M_lin w z.succ) * MvPolynomial.X z := by
                intro w
                rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                  map_mul, hφ_C, hφ_X, Fin.sum_univ_succ,
                  map_mul, hψ_C, map_add,
                  map_mul, MvPolynomial.map_C, hcc_C, map_add,
                  map_mul, hψ_C, hψ_X0,
                  map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hcc_negX,
                  map_zero, zero_mul, mul_zero, zero_add,
                  map_sum, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_
                dsimp only [M_lin_eps]
                rw [map_mul, hψ_C, hψ_Xsucc, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                  hcc_C, ← mul_assoc, ← MvPolynomial.C_mul]
              rw [Finset.sum_congr rfl fun w _ => hTermW w, Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              dsimp only [L_next]
              rw [map_sum, Finset.sum_mul]
          have hB0 : BorderZeroApprox (Φ_step (liftEps (compHomogLinear L f)))
              (compHomogLinear L_next f) := by
            rw [BorderZeroApprox, borderApproximatesAt_iff_epsCoeff]
            exact ⟨fun j hj => by omega, heps0_gen f⟩
          rcases hB0 with ⟨Δf, hΔf⟩
          refine ⟨Δf, ?_⟩
          simpa [pow_zero, one_smul, pow_one] using hΔf
        have hi₀_lt : i₀.val < curK := i₀.isLt
        let k' := curK - 1
        let embSkip : Fin k' → Fin curK := fun j =>
          if j.val < i₀.val then ⟨j.val, by have hj := j.isLt; omega⟩
          else ⟨j.val + 1, by have hj := j.isLt; omega⟩
        have hemb_inj : Function.Injective embSkip := by
          intro j₁ j₂ heq
          have hj1 := j₁.isLt; have hj2 := j₂.isLt
          have hv := congrArg Fin.val heq
          dsimp only [embSkip] at hv
          split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
        have hemb_ne : ∀ j : Fin k', embSkip j ≠ i₀ := by
          intro j heq
          have hj := j.isLt
          have hv := congrArg Fin.val heq
          dsimp only [embSkip] at hv
          split_ifs at hv <;> dsimp at hv <;> omega
        have himg_eq : Finset.univ.image embSkip = (Finset.univ : Finset (Fin curK)).erase i₀ := by
          ext x
          have hx := x.isLt
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨hemb_ne j, trivial⟩
          · rintro ⟨hne, _⟩
            by_cases hlt : x.val < i₀.val
            · refine ⟨⟨x.val, by omega⟩, ?_⟩
              ext; simp [embSkip, hlt]
            · have hgt : i₀.val < x.val := by
                have : x.val ≠ i₀.val := fun h => hne (Fin.ext h)
                omega
              refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
              ext; dsimp only [embSkip]; rw [ite_eq_right (by omega)]; dsimp; omega
        let C_next : SigmaPiSigmaCircuit (Polynomial F) r k' :=
          { terms := fun j =>
              dropZeroGate (((C.terms (embSkip j)).compLinear M_lin_eps).substVar 0 rep) }
        have hC_next_sz : C_next.size ≤ s := by
          have hle : C_next.size ≤ C.size := by
            unfold SigmaPiSigmaCircuit.size C_next
            dsimp only
            have hfan_eq : ∀ j : Fin k',
                (dropZeroGate (((C.terms (embSkip j)).compLinear M_lin_eps).substVar 0 rep)).fanin =
                  (C.terms (embSkip j)).fanin := fun _ => rfl
            simp_rw [hfan_eq]
            rw [← Finset.sum_image (f := fun x : Fin curK => (C.terms x).fanin)
              (fun x _ y _ h => hemb_inj h), himg_eq]
            exact Finset.sum_le_sum_of_subset (f := fun x : Fin curK => (C.terms x).fanin)
              (Finset.erase_subset _ _)
          exact le_trans hle hCsize
        have hApprox_next : BorderApproximatesAt C_next.evalPoly (compHomogLinear L_next f) M := by
          rcases hApprox with ⟨rem₀, hrem₀⟩
          rcases hi₀_kill with ⟨qGate, hqGate⟩
          rcases hLHS_mod_X with ⟨Δf, hΔf⟩
          have hSumSplit : Φ_step C.evalPoly = Φ_step (C.terms i₀).evalPoly + C_next.evalPoly := by
            unfold SigmaPiSigmaCircuit.evalPoly C_next
            dsimp only
            rw [map_sum]
            simp_rw [hGateTrans]
            rw [← Finset.sum_image (f := fun x : Fin curK => Φ_step (C.terms x).evalPoly)
              (fun x _ y _ h => hemb_inj h), himg_eq]
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have hImgEq := congrArg Φ_step hrem₀
          rw [map_add, map_smul, map_smul, hΔf, hSumSplit, hqGate] at hImgEq
          refine ⟨Δf + Φ_step rem₀ - qGate, ?_⟩
          simp only [MvPolynomial.smul_eq_C_mul] at hImgEq ⊢
          have hSub : ∀ (a b c : MvPolynomial (Fin r) (Polynomial F)),
              b + c = a → c = a - b := fun _ _ _ h => by rw [← h]; abel
          have hRingNext : ∀ (xM x f0 df rem q : MvPolynomial (Fin r) (Polynomial F)),
              (xM * (f0 + x * df) + (xM * x) * rem) - (xM * x) * q =
                xM * f0 + (xM * x) * (df + rem - q) := fun _ _ _ _ _ _ => by ring
          rw [pow_succ, MvPolynomial.C_mul] at hImgEq ⊢
          rw [hSub _ _ _ hImgEq]
          exact hRingNext _ _ _ _ _ _
        obtain ⟨m, r_out, t_out, hm, ht_out, hr_out, L', basisIdx', hinj', hbas', vEps, G, rem,
          hSz, hAll, hEq⟩ :=
          ih k' (by omega) r (t + 1) (by omega) L_next basisIdx_next hInj_next hBas_next
            C_next hC_next_sz hApprox_next
        exact ⟨m, r_out, t_out, by omega, by omega, hr_out, L', basisIdx', hinj', hbas', vEps, G,
          rem, hSz, hAll, hEq⟩
      · push Not at hHasHomog
        rcases hApprox with ⟨rem₀, hrem₀⟩
        refine ⟨curK, r_cur, t, le_rfl, by omega, hr_cur, L, basisIdx, hInj, hBas,
          vCur, GCur, rem₀, ?_, ?_, ?_⟩
        · have hsum_fan : (∑ i : Fin curK, (GCur i).fanin) = C.size := by
            unfold SigmaPiSigmaCircuit.size
            exact Finset.sum_congr rfl fun i _ => hGCur_fan i
          rw [hsum_fan]; exact hCsize
        · intro i
          refine ⟨hvCur_le i, ?_, fun j => ?_⟩
          · dsimp only [PiSigmaGate.mapRing]
            rw [Polynomial.constantCoeff_apply]
            exact hGCur_sc i
          · dsimp only [PiSigmaGate.mapRing, AffineForm.mapRing]
            rw [Polynomial.constantCoeff_apply]
            exact hHasHomog i j
        · rw [← hrem₀]
          unfold SigmaPiSigmaCircuit.evalPoly
          exact Finset.sum_congr rfl fun i _ => hGCur_eq i

/-- Untouched-block pigeonhole lemma: given `t ≤ k` and an injective basis map
`basisIdx : Fin ((k + 1) * d - t) → Fin ((k + 1) * d)`, at least one of the `k + 1` disjoint
blocks lies completely inside `Set.range basisIdx`. -/
theorem exists_untouched_block_of_basisIdx {F : Type*} [Zero F] [One F] {k d t : ℕ}
    (ht_k : t ≤ k) (ht_n : t ≤ (k + 1) * d)
    (L : Fin ((k + 1) * d) → Fin ((k + 1) * d - t) → F)
    (basisIdx : Fin ((k + 1) * d - t) → Fin ((k + 1) * d))
    (hInj : Function.Injective basisIdx)
    (hBas : ∀ w w', L (basisIdx w) w' = if w = w' then 1 else 0) :
    ∃ (i_star : Fin (k + 1)) (blockVar : Fin d → Fin ((k + 1) * d - t)),
      Function.Injective blockVar ∧
      (∀ j : Fin d, basisIdx (blockVar j) = varIdx (k + 1) d i_star j) ∧
      (∀ j : Fin d, ∀ w, L (varIdx (k + 1) d i_star j) w = if blockVar j = w then 1 else 0) := by
  classical
  let S : Finset (Fin ((k + 1) * d)) := Finset.univ.image basisIdx
  have hS_card : S.card = (k + 1) * d - t := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  let complS : Finset (Fin ((k + 1) * d)) := Finset.univ \ S
  have hCompl_card : complS.card = t := by
    dsimp only [complS]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
    omega
  let B : Fin (k + 1) → Finset (Fin ((k + 1) * d)) :=
    fun i => Finset.univ.image (varIdx (k + 1) d i)
  have hDisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (fun i => B i ∩ complS) := by
    intro i₁ _ i₂ _ hne
    change Disjoint (B i₁ ∩ complS) (B i₂ ∩ complS)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv1).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv2).1 with ⟨j₂, _, heq⟩
    exact hne (varIdx_injective (k + 1) d heq.symm).1
  have hSumLe : (∑ i : Fin (k + 1), (B i ∩ complS).card) ≤ t := by
    rw [← Finset.card_biUnion hDisj, ← hCompl_card]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact (Finset.mem_inter.mp hvi).2
  have hExistsEmpty : ∃ i_star : Fin (k + 1), B i_star ∩ complS = ∅ := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ i : Fin (k + 1), 1 ≤ (B i ∩ complS).card :=
      fun i => Finset.card_pos.mpr (hall i)
    have hsum_ge : k + 1 ≤ ∑ i : Fin (k + 1), (B i ∩ complS).card := by
      calc
        k + 1 = ∑ _i : Fin (k + 1), 1 := by simp
        _ ≤ ∑ i : Fin (k + 1), (B i ∩ complS).card := Finset.sum_le_sum fun i _ => hge1 i
    omega
  rcases hExistsEmpty with ⟨i_star, hemp⟩
  have hAllInS : ∀ j : Fin d,
      ∃ w : Fin ((k + 1) * d - t), basisIdx w = varIdx (k + 1) d i_star j := by
    intro j
    have hmemB : varIdx (k + 1) d i_star j ∈ B i_star :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hmemS : varIdx (k + 1) d i_star j ∈ S := by
      by_contra hnotS
      have hmemInter : varIdx (k + 1) d i_star j ∈ B i_star ∩ complS :=
        Finset.mem_inter.mpr ⟨hmemB, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩
      rw [hemp] at hmemInter
      exact Finset.notMem_empty _ hmemInter
    rcases Finset.mem_image.mp hmemS with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  let blockVar : Fin d → Fin ((k + 1) * d - t) := fun j => Classical.choose (hAllInS j)
  have hbv_eq : ∀ j : Fin d, basisIdx (blockVar j) = varIdx (k + 1) d i_star j :=
    fun j => Classical.choose_spec (hAllInS j)
  have hbv_inj : Function.Injective blockVar := by
    intro j₁ j₂ heq
    have hb := congrArg basisIdx heq
    rw [hbv_eq j₁, hbv_eq j₂] at hb
    exact (varIdx_injective (k + 1) d hb).2
  refine ⟨i_star, blockVar, hbv_inj, hbv_eq, fun j w => ?_⟩
  rw [← hbv_eq j, hBas (blockVar j) w]

/-- Weighted `z`-scaling homomorphism `Y_w ↦ z · Y_w` on `w ∈ B_set` and `Y_w ↦ z^2 · Y_w` on
`w ∉ B_set`. -/
noncomputable def phiSplitMap {F : Type*} [CommSemiring F] {r : ℕ}
    (B_set : Finset (Fin r)) :
    MvPolynomial (Fin r) F →ₐ[F] Polynomial (MvPolynomial (Fin r) F) :=
  MvPolynomial.aeval fun w : Fin r =>
    if w ∈ B_set then
      Polynomial.C (MvPolynomial.X w) * Polynomial.X
    else
      Polynomial.C (MvPolynomial.X w) * Polynomial.X ^ 2

/-- Pure-monomial `z^d` isolation under `phiSplitMap`: for `k < d` and `t ≤ k`, the weighted
projection of `compHomogLinear L (sumProdPoly F (k + 1) d)` equals
`C (∏ w ∈ B_set, X w) * z^d + z^(d + 1) * rem_z` for a `d`-element set `B_set`, and in particular
`compHomogLinear L (sumProdPoly F (k + 1) d) ≠ 0`. -/
theorem phiSplit_sumProdPoly_isolates_pure_monomial {F : Type*} [Field F] {k d t : ℕ}
    (hk_lt_d : k < d) (ht_k : t ≤ k) (ht_n : t ≤ (k + 1) * d)
    (L : Fin ((k + 1) * d) → Fin ((k + 1) * d - t) → F)
    (basisIdx : Fin ((k + 1) * d - t) → Fin ((k + 1) * d))
    (hInj : Function.Injective basisIdx)
    (hBas : ∀ w w', L (basisIdx w) w' = if w = w' then 1 else 0) :
    ∃ (B_set : Finset (Fin ((k + 1) * d - t)))
      (rem_z : Polynomial (MvPolynomial (Fin ((k + 1) * d - t)) F)),
      B_set.card = d ∧
      phiSplitMap B_set (compHomogLinear L (sumProdPoly F (k + 1) d)) =
        Polynomial.C (∏ w ∈ B_set, MvPolynomial.X w) * Polynomial.X ^ d +
          Polynomial.X ^ (d + 1) * rem_z ∧
      compHomogLinear L (sumProdPoly F (k + 1) d) ≠ 0 := by
  classical
  obtain ⟨i_star, blockVar, hbv_inj, hbv_eq, hbv_L⟩ :=
    exists_untouched_block_of_basisIdx ht_k ht_n L basisIdx hInj hBas
  let r := (k + 1) * d - t
  let B_set : Finset (Fin r) := Finset.univ.image blockVar
  have hB_card : B_set.card = d := by
    rw [Finset.card_image_of_injective _ hbv_inj, Finset.card_univ, Fintype.card_fin]
  let linPoly : Fin ((k + 1) * d) → MvPolynomial (Fin r) F :=
    fun u => ∑ w : Fin r, MvPolynomial.C (L u w) * MvPolynomial.X w
  have hDivZ1 : ∀ u : Fin ((k + 1) * d),
      ∃ q : Polynomial (MvPolynomial (Fin r) F),
        phiSplitMap B_set (linPoly u) = Polynomial.X * q := by
    intro u
    refine ⟨∑ w : Fin r,
      Polynomial.C (MvPolynomial.C (L u w) * MvPolynomial.X w) *
        (if w ∈ B_set then 1 else Polynomial.X), ?_⟩
    dsimp only [linPoly, phiSplitMap]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have halg : ∀ c : F,
        (algebraMap F (Polynomial (MvPolynomial (Fin r) F)) c) =
          Polynomial.C (MvPolynomial.C c) := fun _ => rfl
    simp only [map_mul, MvPolynomial.aeval_C, halg, MvPolynomial.aeval_X]
    split_ifs <;> ring
  have hDivZ2_outside : ∀ w : Fin r, w ∉ B_set →
      phiSplitMap B_set (linPoly (basisIdx w)) =
        Polynomial.X ^ 2 * Polynomial.C (MvPolynomial.X w) := by
    intro w hw_not
    have hlin_w : linPoly (basisIdx w) = MvPolynomial.X w := by
      dsimp only [linPoly]
      rw [Finset.sum_eq_single w]
      · rw [hBas w w, ite_eq_left rfl, map_one, one_mul]
      · intro w' _ hne; rw [hBas w w', ite_eq_right (Ne.symm hne), map_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ w) hnot
    rw [hlin_w]
    dsimp only [phiSplitMap]
    rw [MvPolynomial.aeval_X, ite_eq_right hw_not, mul_comm]
  have hBlockStar : (∏ j : Fin d, phiSplitMap B_set (linPoly (varIdx (k + 1) d i_star j))) =
      Polynomial.C (∏ w ∈ B_set, MvPolynomial.X w) * Polynomial.X ^ d := by
    have hlin_star : ∀ j : Fin d,
        phiSplitMap B_set (linPoly (varIdx (k + 1) d i_star j)) =
          Polynomial.C (MvPolynomial.X (blockVar j)) * Polynomial.X := by
      intro j
      have hl : linPoly (varIdx (k + 1) d i_star j) = MvPolynomial.X (blockVar j) := by
        dsimp only [linPoly]
        rw [Finset.sum_eq_single (blockVar j)]
        · rw [hbv_L j (blockVar j), ite_eq_left rfl, map_one, one_mul]
        · intro w _ hne; rw [hbv_L j w, ite_eq_right (Ne.symm hne), map_zero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hl]
      dsimp only [phiSplitMap]
      rw [MvPolynomial.aeval_X, ite_eq_left (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)]
    simp_rw [hlin_star, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← map_prod]
    dsimp only [B_set]
    rw [Finset.prod_image (fun x _ y _ h => hbv_inj h)]
  have hBlockOther : ∀ i : Fin (k + 1), i ≠ i_star →
      ∃ rem_i : Polynomial (MvPolynomial (Fin r) F),
        (∏ j : Fin d, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j))) =
          Polynomial.X ^ (d + 1) * rem_i := by
    intro i hi_ne
    let S_all : Finset (Fin ((k + 1) * d)) := Finset.univ.image basisIdx
    let J_in : Finset (Fin d) :=
      Finset.univ.filter fun j : Fin d => varIdx (k + 1) d i j ∈ S_all
    let J_out : Finset (Fin d) :=
      Finset.univ.filter fun j : Fin d => varIdx (k + 1) d i j ∉ S_all
    have hJ_out_le : J_out.card ≤ k := by
      have hinj_v : Function.Injective (varIdx (k + 1) d i) :=
        fun j₁ j₂ h => (varIdx_injective (k + 1) d h).2
      have hsub : J_out.image (varIdx (k + 1) d i) ⊆ Finset.univ \ S_all := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hcard_img : (J_out.image (varIdx (k + 1) d i)).card = J_out.card :=
        Finset.card_image_of_injective _ hinj_v
      have hcard_sdiff : (Finset.univ \ S_all).card = t := by
        have hS_c : S_all.card = (k + 1) * d - t := by
          rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_c]
        omega
      have := Finset.card_le_card hsub
      omega
    have hJ_part : J_in ∪ J_out = Finset.univ ∧ Disjoint J_in J_out :=
      ⟨by
        ext j
        simp only [J_in, J_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact em _,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1⟩
    have hJ_cards : J_in.card + J_out.card = d := by
      rw [← Finset.card_union_of_disjoint hJ_part.2, hJ_part.1, Finset.card_univ, Fintype.card_fin]
    have hIn_div2 : ∀ j ∈ J_in,
        ∃ q₂ : Polynomial (MvPolynomial (Fin r) F),
          phiSplitMap B_set (linPoly (varIdx (k + 1) d i j)) = Polynomial.X ^ 2 * q₂ := by
      intro j hj
      have hmem : varIdx (k + 1) d i j ∈ S_all := (Finset.mem_filter.mp hj).2
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw_eq⟩
      have hw_notB : w ∉ B_set := by
        intro hwB
        rcases Finset.mem_image.mp hwB with ⟨j', _, rfl⟩
        rw [hbv_eq j'] at hw_eq
        exact hi_ne (varIdx_injective (k + 1) d hw_eq.symm).1
      rw [← hw_eq, hDivZ2_outside w hw_notB]
      exact ⟨Polynomial.C (MvPolynomial.X w), rfl⟩
    have hProdIn : ∃ Q_in : Polynomial (MvPolynomial (Fin r) F),
        (∏ j ∈ J_in, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j))) =
          Polynomial.X ^ (2 * J_in.card) * Q_in := by
      have hgen : ∀ (T : Finset (Fin d)), T ⊆ J_in →
          ∃ Q_T, (∏ j ∈ T, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j))) =
            Polynomial.X ^ (2 * T.card) * Q_T := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact ⟨1, by simp⟩
        | @insert a T ha ih =>
          intro hsub
          rcases hIn_div2 a (hsub (Finset.mem_insert_self a T)) with ⟨qa, hqa⟩
          rcases ih (Finset.Subset.trans (Finset.subset_insert a T) hsub) with ⟨QT, hQT⟩
          refine ⟨qa * QT, ?_⟩
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hqa, hQT,
            Nat.mul_add, Nat.mul_one, pow_add]
          ring
      exact hgen J_in Finset.Subset.rfl
    have hProdOut : ∃ Q_out : Polynomial (MvPolynomial (Fin r) F),
        (∏ j ∈ J_out, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j))) =
          Polynomial.X ^ J_out.card * Q_out := by
      have hgen : ∀ (T : Finset (Fin d)),
          ∃ Q_T, (∏ j ∈ T, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j))) =
            Polynomial.X ^ T.card * Q_T := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ⟨1, by simp⟩
        | @insert a T ha ih =>
          rcases hDivZ1 (varIdx (k + 1) d i a) with ⟨qa, hqa⟩
          rcases ih with ⟨QT, hQT⟩
          refine ⟨qa * QT, ?_⟩
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hqa, hQT, pow_add, pow_one]
          ring
      exact hgen J_out
    rcases hProdIn with ⟨Q_in, hQin⟩
    rcases hProdOut with ⟨Q_out, hQout⟩
    have hexp_sub : ∃ e_rem : ℕ, 2 * J_in.card + J_out.card = (d + 1) + e_rem :=
      ⟨2 * J_in.card + J_out.card - (d + 1), by omega⟩
    rcases hexp_sub with ⟨e_rem, he_rem⟩
    refine ⟨Polynomial.X ^ e_rem * (Q_in * Q_out), ?_⟩
    rw [← hJ_part.1, Finset.prod_union hJ_part.2, hQin, hQout]
    calc
      (Polynomial.X ^ (2 * J_in.card) * Q_in) * (Polynomial.X ^ J_out.card * Q_out)
        = Polynomial.X ^ (2 * J_in.card + J_out.card) * (Q_in * Q_out) := by rw [pow_add]; ring
      _ = Polynomial.X ^ (d + 1) * (Polynomial.X ^ e_rem * (Q_in * Q_out)) := by
          rw [he_rem, pow_add]; ring
  have hCompEval : phiSplitMap B_set (compHomogLinear L (sumProdPoly F (k + 1) d)) =
      ∑ i : Fin (k + 1), ∏ j : Fin d, phiSplitMap B_set (linPoly (varIdx (k + 1) d i j)) := by
    unfold compHomogLinear sumProdPoly blockMonomial
    simp [map_sum, map_prod, linPoly]
  let rem_fn : Fin (k + 1) → Polynomial (MvPolynomial (Fin r) F) := fun i =>
    if hi : i = i_star then 0 else Classical.choose (hBlockOther i hi)
  refine ⟨B_set, ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase i_star, rem_fn i,
    hB_card, ?_, ?_⟩
  · rw [hCompEval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star), hBlockStar, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i_star := Finset.ne_of_mem_erase hi
    dsimp only [rem_fn]
    rw [dite_eq_right hne]
    exact Classical.choose_spec (hBlockOther i hne)
  · intro hZero
    have hImg0 : phiSplitMap B_set (compHomogLinear L (sumProdPoly F (k + 1) d)) = 0 := by
      rw [hZero, map_zero]
    rw [hCompEval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star), hBlockStar] at hImg0
    have hCoeffD := congrArg (fun p => p.coeff d) hImg0
    have hRestCoeff0 : (∑ x ∈ (Finset.univ : Finset (Fin (k + 1))).erase i_star,
        ∏ j : Fin d, phiSplitMap B_set (linPoly (varIdx (k + 1) d x j))).coeff d = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases hBlockOther i (Finset.ne_of_mem_erase hi) with ⟨rem_i, hrem_i⟩
      rw [hrem_i, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [Polynomial.coeff_add, hRestCoeff0, add_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, Polynomial.coeff_zero] at hCoeffD
    have hev1 := congrArg (MvPolynomial.eval (fun _ : Fin r => (1 : F))) hCoeffD
    simp at hev1

/-- Homogeneous border impossibility: over any field `F`, whenever `k < d`,
`sumProdPoly F (k + 1) d` has no homogeneous border `Σ^{[k]}ΠΣ` circuit of any size `s`. -/
theorem homog_border_sigmaPiSigma_impossible {F : Type*} [Field F]
    {k d : ℕ} (hk_lt_d : k < d) (s : ℕ) :
    ¬HasHomogBorderSigmaPiSigma F ((k + 1) * d) k s (sumProdPoly F (k + 1) d) := by
  classical
  rintro ⟨M, C, _hSz, hHomog, hApprox⟩
  suffices hHomogElim : ∀ (curK t : ℕ) (ht_k : t ≤ k) (ht_n : t ≤ (k + 1) * d)
      (L : Fin ((k + 1) * d) → Fin ((k + 1) * d - t) → F)
      (basisIdx : Fin ((k + 1) * d - t) → Fin ((k + 1) * d)),
      Function.Injective basisIdx →
      (∀ w w', L (basisIdx w) w' = if w = w' then 1 else 0) →
      t + curK ≤ k →
      ∀ (Ch : SigmaPiSigmaCircuit (Polynomial F) ((k + 1) * d - t) curK),
        Ch.IsHomogeneousCircuit →
        BorderApproximatesAt Ch.evalPoly (compHomogLinear L (sumProdPoly F (k + 1) d)) M →
        False by
    have hId : compHomogLinear (fun u w : Fin ((k + 1) * d) => if u = w then (1 : F) else 0)
        (sumProdPoly F (k + 1) d) = sumProdPoly F (k + 1) d := by
      unfold compHomogLinear
      have hX : (fun u : Fin ((k + 1) * d) => ∑ w : Fin ((k + 1) * d),
          MvPolynomial.C (if u = w then (1 : F) else 0) * MvPolynomial.X w) = MvPolynomial.X := by
        funext u
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
      rw [hX]; exact DFunLike.congr_fun MvPolynomial.aeval_X_left _
    have hApproxId : BorderApproximatesAt C.evalPoly
        (compHomogLinear (fun u w : Fin ((k + 1) * d) => if u = w then (1 : F) else 0)
          (sumProdPoly F (k + 1) d)) M := by
      rw [hId]; exact hApprox
    exact hHomogElim k 0 (Nat.zero_le k) (Nat.zero_le _)
      (fun u w => if u = w then 1 else 0) id Function.injective_id
      (fun _ _ => rfl) (by omega) C hHomog hApproxId
  intro curK
  induction curK with
  | zero =>
    intro t ht_k ht_n L basisIdx hInj hBas _ Ch _ hApprox
    have hCh0 : Ch.evalPoly = 0 := by simp [SigmaPiSigmaCircuit.evalPoly]
    rw [hCh0, borderApproximatesAt_iff_epsCoeff] at hApprox
    have hf0 : compHomogLinear L (sumProdPoly F (k + 1) d) = 0 := by
      rw [← hApprox.2, epsCoeff_zero]
    obtain ⟨_, _, _, _, hNe0⟩ :=
      phiSplit_sumProdPoly_isolates_pure_monomial hk_lt_d ht_k ht_n L basisIdx hInj hBas
    exact hNe0 hf0
  | succ k' ih =>
    intro t ht_k ht_n L basisIdx hInj hBas htk_sum Ch hChHom hApprox
    by_cases h0_drop : (Ch.terms 0).evalPoly = 0 ∨
        ∃ qPoly, (Ch.terms 0).evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qPoly
    · let Ch_tl : SigmaPiSigmaCircuit (Polynomial F) ((k + 1) * d - t) k' :=
        { terms := fun j => Ch.terms j.succ }
      have hHom_tl : Ch_tl.IsHomogeneousCircuit := fun j => hChHom j.succ
      have hEv : Ch.evalPoly = (Ch.terms 0).evalPoly + Ch_tl.evalPoly := by
        simp [SigmaPiSigmaCircuit.evalPoly, Fin.sum_univ_succ, Ch_tl]
      have hApp_tl : BorderApproximatesAt Ch_tl.evalPoly
          (compHomogLinear L (sumProdPoly F (k + 1) d)) M := by
        rcases hApprox with ⟨rem₀, hrem₀⟩
        rcases h0_drop with h0 | ⟨qPoly, hq⟩
        · refine ⟨rem₀, ?_⟩; rw [hEv, h0, zero_add] at hrem₀; exact hrem₀
        · refine ⟨rem₀ - qPoly, ?_⟩
          have h1 : Ch_tl.evalPoly = Ch.evalPoly - (Ch.terms 0).evalPoly := by rw [hEv]; abel
          rw [h1, hrem₀, hq, smul_sub]; abel
      exact ih t ht_k ht_n L basisIdx hInj hBas (by omega) Ch_tl hHom_tl hApp_tl
    · push Not at h0_drop
      have hsc_ne : (Ch.terms 0).scale ≠ 0 := by
        intro h0; apply h0_drop.1; simp [PiSigmaGate.evalPoly, h0]
      rcases (hChHom 0).resolve_left hsc_ne with ⟨hfan1, hhg0⟩
      let j₀ : Fin (Ch.terms 0).fanin := ⟨0, hfan1⟩
      let origFac := (Ch.terms 0).factors j₀
      have horig_ne : origFac.evalPoly ≠ 0 := by
        intro h0; apply h0_drop.1
        unfold PiSigmaGate.evalPoly
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]
      have horig_c0 : origFac.constCoeff = 0 := hhg0 j₀
      let m_ord := affineFormEpsOrder origFac
      let fac₀ := affineFormStripEps origFac
      have hfac₀_spec := affineFormStripEps_spec horig_ne
      have hfac₀_c0 : fac₀.constCoeff = 0 := by
        dsimp only [fac₀, affineFormStripEps]; simp [horig_c0, polyShiftDown]
      have hfac₀_c0_coeff : fac₀.constCoeff.coeff 0 = 0 := by rw [hfac₀_c0, Polynomial.coeff_zero]
      obtain ⟨w_star, hw_star⟩ := hfac₀_spec.2.resolve_left (not_not.mpr hfac₀_c0_coeff)
      have hr_pos : 1 ≤ (k + 1) * d - t := Nat.lt_of_le_of_lt (Nat.zero_le _) w_star.isLt
      have ht1_le_n : t + 1 ≤ (k + 1) * d := by omega
      let r := (k + 1) * d - (t + 1)
      have hr_eq : (k + 1) * d - t = r + 1 := by omega
      let eCast : Fin (r + 1) ≃ Fin ((k + 1) * d - t) := (finCongr hr_eq).symm
      let w0 : Fin (r + 1) := eCast.symm w_star
      let σ : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap 0 w0
      let perm : Fin (r + 1) ≃ Fin ((k + 1) * d - t) := σ.trans eCast
      let a : Fin (r + 1) → F := fun u => (fac₀.linCoeff (perm u)).coeff 0
      have ha0 : a 0 ≠ 0 := by dsimp only [a, perm, w0, σ]; simpa using hw_star
      let M_lin : Fin ((k + 1) * d - t) → Fin (r + 1) → F := fun w v =>
        let u := perm.symm w
        if u = 0 then (if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v) else (if v = u then 1 else 0)
      let M_lin_eps : Fin ((k + 1) * d - t) → Fin (r + 1) → Polynomial F :=
        fun w v => Polynomial.C (M_lin w v)
      let fac₁ := fac₀.compLinear M_lin_eps
      have hfac₁_c0 : fac₁.constCoeff = 0 := hfac₀_c0
      have hfac₁_lin : ∀ v : Fin (r + 1),
          (fac₁.linCoeff v).coeff 0 = if v = 0 then 1 else 0 := by
        intro v
        dsimp only [fac₁, AffineForm.compLinear, M_lin_eps]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_mul_C]
        rw [← Equiv.sum_comp perm]
        have hterm : ∀ u : Fin (r + 1),
            (fac₀.linCoeff (perm u)).coeff 0 * M_lin (perm u) v =
              a u * (if u = 0 then (if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v)
                     else (if v = u then 1 else 0)) := by
          intro u; dsimp only [M_lin, a]; rw [Equiv.symm_apply_apply]
        simp_rw [hterm]
        rw [Fin.sum_univ_succ]
        have htail_simp : ∀ x : Fin r,
            a x.succ * (if x.succ = 0 then (if v = 0 then (a 0)⁻¹ else -(a 0)⁻¹ * a v)
                        else (if v = x.succ then 1 else 0)) =
            a x.succ * (if v = x.succ then 1 else 0) :=
          fun x => by rw [ite_eq_right (Fin.succ_ne_zero x)]
        simp_rw [htail_simp]
        by_cases hv0 : v = 0
        · subst hv0
          simp only [↓reduceIte, mul_inv_cancel₀ ha0]
          have hrest :
              (∑ x : Fin r, a x.succ * (if (0 : Fin (r + 1)) = x.succ then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [ite_eq_right (Fin.succ_ne_zero x).symm, mul_zero]
          rw [hrest, add_zero]
        · simp only [↓reduceIte, hv0]
          obtain ⟨v', rfl⟩ := Fin.eq_succ_of_ne_zero hv0
          rw [Finset.sum_eq_single v']
          · rw [ite_eq_left rfl, mul_one]
            calc
              a 0 * (-(a 0)⁻¹ * a v'.succ) + a v'.succ
                = -(a 0 * (a 0)⁻¹) * a v'.succ + a v'.succ := by ring
              _ = 0 := by rw [mul_inv_cancel₀ ha0]; ring
          · intro x _ hxne
            have hne_s : v'.succ ≠ x.succ := fun h => hxne (Fin.succ_inj.mp h).symm
            rw [ite_eq_right hne_s, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ v') hnot
      let p_eps : Polynomial F := polyShiftDown 1 (fac₁.linCoeff 0 - 1)
      let r_eps : Fin r → Polynomial F := fun u => polyShiftDown 1 (fac₁.linCoeff u.succ)
      have hp_eps_eq : fac₁.linCoeff 0 = 1 + Polynomial.X * p_eps := by
        have h1 : Polynomial.X ^ 1 * p_eps = fac₁.linCoeff 0 - 1 := by
          apply X_pow_mul_polyShiftDown
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          rw [Polynomial.coeff_sub, hfac₁_lin 0, ite_eq_left rfl,
            Polynomial.coeff_one, ite_eq_left rfl, sub_self]
        calc
          fac₁.linCoeff 0 = 1 + (fac₁.linCoeff 0 - 1) := by ring
          _ = 1 + Polynomial.X * p_eps := by rw [← h1, pow_one]
      have hr_eps_eq : ∀ u : Fin r, fac₁.linCoeff u.succ = Polynomial.X * r_eps u := by
        intro u
        simpa using (X_pow_mul_polyShiftDown (m := 1) (p := fac₁.linCoeff u.succ) fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0; rw [hfac₁_lin u.succ, ite_eq_right (Fin.succ_ne_zero u)]).symm
      let q_eps : Polynomial F := ∑ d_u ∈ Finset.range (M + 1), (-Polynomial.X * p_eps) ^ d_u
      have hq_inv :
          (1 + Polynomial.X * p_eps) * q_eps = 1 - (-Polynomial.X * p_eps) ^ (M + 1) := by
        have h1 : 1 - (-Polynomial.X * p_eps) = 1 + Polynomial.X * p_eps := by ring
        rw [← h1, mul_comm]
        exact geom_sum_mul_neg (-Polynomial.X * p_eps) (M + 1)
      let R_tail : AffineForm (Polynomial F) r := { constCoeff := 0, linCoeff := r_eps }
      let rep : AffineForm (Polynomial F) (r + 1) :=
        { constCoeff := 0, linCoeff := Fin.cons 0 fun u => -Polynomial.X * q_eps * r_eps u }
      let dropZeroForm : AffineForm (Polynomial F) (r + 1) → AffineForm (Polynomial F) r :=
        fun L_f => { constCoeff := L_f.constCoeff, linCoeff := fun u => L_f.linCoeff u.succ }
      let dropZeroGate : PiSigmaGate (Polynomial F) (r + 1) → PiSigmaGate (Polynomial F) r :=
        fun G_f =>
          { scale := G_f.scale, fanin := G_f.fanin
            factors := fun j => dropZeroForm (G_f.factors j) }
      let ψ_map : MvPolynomial (Fin (r + 1)) (Polynomial F) →ₐ[Polynomial F]
          MvPolynomial (Fin r) (Polynomial F) :=
        MvPolynomial.aeval (Fin.cons
          (MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly)
          fun u : Fin r => MvPolynomial.X u)
      have hψ_C : ∀ c : Polynomial F, ψ_map (MvPolynomial.C c) = MvPolynomial.C c := by
        intro c
        simp only [ψ_map, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one]
      have hDropSubst_eval : ∀ L_f : AffineForm (Polynomial F) (r + 1),
          (dropZeroForm (L_f.substVar 0 rep)).evalPoly = ψ_map L_f.evalPoly := by
        intro L_f
        unfold dropZeroForm AffineForm.substVar AffineForm.evalPoly ψ_map
        simp only [Fin.succ_ne_zero, ↓reduceIte, map_add, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, map_sum,
          map_mul, MvPolynomial.aeval_X]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        unfold AffineForm.evalPoly
        dsimp only [rep, R_tail]
        simp only [Fin.cons_succ, mul_zero, add_zero, map_zero, zero_add, Finset.mul_sum,
          MvPolynomial.C_mul]
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [add_mul, add_comm]
        congr 1
        simp only [mul_assoc]
      let φ_comp : MvPolynomial (Fin ((k + 1) * d - t)) (Polynomial F) →ₐ[Polynomial F]
          MvPolynomial (Fin (r + 1)) (Polynomial F) :=
        MvPolynomial.aeval (fun w : Fin ((k + 1) * d - t) =>
          ∑ v : Fin (r + 1), MvPolynomial.C (M_lin_eps w v) * MvPolynomial.X v)
      let Φ_step := ψ_map.comp φ_comp
      have hGateTrans : ∀ i : Fin (k' + 1),
          (dropZeroGate (((Ch.terms i).compLinear M_lin_eps).substVar 0 rep)).evalPoly =
            Φ_step (Ch.terms i).evalPoly := by
        intro i
        dsimp only [Φ_step, AlgHom.comp_apply]
        rw [← PiSigmaGate.evalPoly_compLinear]
        let G₁ := (Ch.terms i).compLinear M_lin_eps
        unfold dropZeroGate PiSigmaGate.substVar PiSigmaGate.evalPoly
        rw [map_mul, hψ_C, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun j _ => hDropSubst_eval (G₁.factors j)
      have hfac₁_kill : ∃ qKill : MvPolynomial (Fin r) (Polynomial F),
          ψ_map fac₁.evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qKill := by
        have hev1 : ψ_map fac₁.evalPoly =
            MvPolynomial.C ((1 + Polynomial.X * p_eps) * (-Polynomial.X * q_eps) + Polynomial.X) *
              R_tail.evalPoly := by
          have hfac₁_split : fac₁.evalPoly =
              MvPolynomial.C (1 + Polynomial.X * p_eps) * MvPolynomial.X 0 +
                MvPolynomial.C Polynomial.X *
                  (MvPolynomial.C 0 +
                    ∑ u : Fin r, MvPolynomial.C (r_eps u) * MvPolynomial.X u.succ) := by
            unfold AffineForm.evalPoly
            rw [Fin.sum_univ_succ]
            simp only [hfac₁_c0, map_zero, zero_add, hp_eps_eq, hr_eps_eq, MvPolynomial.C_mul,
              Finset.mul_sum, mul_assoc]
          have hψ_tail : ψ_map (MvPolynomial.C 0 +
              ∑ u : Fin r, MvPolynomial.C (r_eps u) * MvPolynomial.X u.succ) =
              R_tail.evalPoly := by
            unfold AffineForm.evalPoly
            dsimp only [R_tail]
            rw [map_add, hψ_C, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [map_mul, hψ_C]
            simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_succ]
          have hψ_X0 : ψ_map (MvPolynomial.X 0) =
              MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly := by
            simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_zero]
          rw [hfac₁_split, map_add, map_mul, map_mul, hψ_C, hψ_C, hψ_X0, hψ_tail,
            ← mul_assoc, ← MvPolynomial.C_mul, ← add_mul, ← MvPolynomial.C_add]
        have hsc_kill : (1 + Polynomial.X * p_eps) * (-Polynomial.X * q_eps) + Polynomial.X =
            Polynomial.X ^ (M + 1) * (Polynomial.X * (-p_eps) ^ (M + 1)) := by
          have hGen : ∀ (x p q : Polynomial F),
              (1 + x * p) * q = 1 - (-x * p) ^ (M + 1) →
              (1 + x * p) * (-x * q) + x = x ^ (M + 1) * (x * (-p) ^ (M + 1)) := by
            intro x p q hq
            calc
              (1 + x * p) * (-x * q) + x
                = -x * ((1 + x * p) * q) + x := by ring
              _ = -x * (1 - (-x * p) ^ (M + 1)) + x := by rw [hq]
              _ = x * ((-1 * p) * x) ^ (M + 1) := by ring
              _ = x ^ (M + 1) * (x * (-p) ^ (M + 1)) := by rw [mul_pow]; ring
          exact hGen Polynomial.X p_eps q_eps hq_inv
        rw [hev1, hsc_kill, MvPolynomial.C_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul]
        exact ⟨MvPolynomial.C (Polynomial.X * (-p_eps) ^ (M + 1)) * R_tail.evalPoly, rfl⟩
      have h0_kill : ∃ qGate : MvPolynomial (Fin r) (Polynomial F),
          Φ_step (Ch.terms 0).evalPoly = (Polynomial.X ^ (M + 1) : Polynomial F) • qGate := by
        rcases hfac₁_kill with ⟨qKill, hqKill⟩
        unfold PiSigmaGate.evalPoly
        rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        have horig_img : Φ_step origFac.evalPoly =
            (Polynomial.X ^ m_ord : Polynomial F) • ψ_map fac₁.evalPoly := by
          rw [hfac₀_spec.1, map_smul]
          dsimp only [Φ_step, AlgHom.comp_apply, fac₁]
          rw [AffineForm.evalPoly_compLinear]
        rw [show (Ch.terms 0).factors j₀ = origFac from rfl, horig_img, hqKill]
        simp only [MvPolynomial.smul_eq_C_mul]
        have hMul5 : ∀ (a b c d e : MvPolynomial (Fin r) (Polynomial F)),
            a * ((b * (c * d)) * e) = c * (a * b * d * e) := fun _ _ _ _ _ => by ring
        exact ⟨_, hMul5 _ _ _ _ _⟩
      let L_next : Fin ((k + 1) * d) → Fin r → F := fun u z =>
        ∑ w : Fin ((k + 1) * d - t), L u w * M_lin w z.succ
      let basisIdx_next : Fin r → Fin ((k + 1) * d) := fun z => basisIdx (perm z.succ)
      have hInj_next : Function.Injective basisIdx_next :=
        hInj.comp (perm.injective.comp (fun _ _ h => Fin.succ_inj.mp h))
      have hBas_next : ∀ z z' : Fin r,
          L_next (basisIdx_next z) z' = if z = z' then 1 else 0 := by
        intro z z'
        dsimp only [L_next, basisIdx_next]
        rw [Finset.sum_eq_single (perm z.succ)]
        · rw [hBas (perm z.succ) (perm z.succ), ite_eq_left rfl, one_mul]
          dsimp only [M_lin]
          rw [Equiv.symm_apply_apply, ite_eq_right (Fin.succ_ne_zero z)]
          by_cases hzz : z = z'
          · subst hzz; simp
          · have hne : z'.succ ≠ z.succ := fun h => hzz (Fin.succ_inj.mp h).symm
            rw [ite_eq_right hne, ite_eq_right hzz]
        · intro w _ hwne; rw [hBas (perm z.succ) w, ite_eq_right hwne.symm, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hLHS_mod_X : ∃ Δf : MvPolynomial (Fin r) (Polynomial F),
          Φ_step (liftEps (compHomogLinear L (sumProdPoly F (k + 1) d))) =
            liftEps (compHomogLinear L_next (sumProdPoly F (k + 1) d)) +
              (Polynomial.X : Polynomial F) • Δf := by
        have hcc_negX : Polynomial.constantCoeff (-Polynomial.X * q_eps) = 0 := by
          rw [map_mul, map_neg, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero,
            neg_zero, zero_mul]
        have hcc_C : ∀ a : F, Polynomial.constantCoeff (Polynomial.C a) = a := fun a => by
          rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
        have heps0_gen : ∀ g : MvPolynomial (Fin ((k + 1) * d)) F,
            epsCoeff 0 (Φ_step (liftEps (compHomogLinear L g))) = compHomogLinear L_next g := by
          have hφ_C : ∀ c : Polynomial F, φ_comp (MvPolynomial.C c) = MvPolynomial.C c := by
            intro c
            simp only [φ_comp, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
              MvPolynomial.smul_eq_C_mul, mul_one]
          have hφ_X : ∀ w : Fin ((k + 1) * d - t),
              φ_comp (MvPolynomial.X w) =
                ∑ v : Fin (r + 1), MvPolynomial.C (M_lin_eps w v) * MvPolynomial.X v := by
            intro w
            simp only [φ_comp, MvPolynomial.aeval_X]
          have hψ_X0 : ψ_map (MvPolynomial.X 0) =
              MvPolynomial.C (-Polynomial.X * q_eps) * R_tail.evalPoly := by
            simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_zero]
          have hψ_Xsucc : ∀ z : Fin r, ψ_map (MvPolynomial.X z.succ) = MvPolynomial.X z := by
            intro z
            simp only [ψ_map, MvPolynomial.aeval_X, Fin.cons_succ]
          intro g
          have heval0 : ∀ Q : MvPolynomial (Fin r) (Polynomial F),
              epsCoeff 0 Q = MvPolynomial.map Polynomial.constantCoeff Q := by
            intro Q; ext α
            rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.constantCoeff_apply]
          rw [heval0]
          dsimp only [Φ_step, AlgHom.comp_apply, liftEps, compHomogLinear]
          induction g using MvPolynomial.induction_on with
          | C c =>
            simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
              MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.map_C, hφ_C, hψ_C, hcc_C]
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂, map_add]
          | mul_X p₁ u ih₁ =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih₁, MvPolynomial.aeval_X,
              map_mul, MvPolynomial.aeval_X]
            refine congrArg (_ * ·) ?_
            rw [map_sum, map_sum, map_sum, map_sum]
            have hTermW : ∀ w : Fin ((k + 1) * d - t),
                (MvPolynomial.map Polynomial.constantCoeff)
                  (ψ_map (φ_comp ((MvPolynomial.map Polynomial.C)
                    (MvPolynomial.C (L u w) * MvPolynomial.X w)))) =
                ∑ z : Fin r, MvPolynomial.C (L u w * M_lin w z.succ) * MvPolynomial.X z := by
              intro w
              rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                map_mul, hφ_C, hφ_X, Fin.sum_univ_succ,
                map_mul, hψ_C, map_add,
                map_mul, MvPolynomial.map_C, hcc_C, map_add,
                map_mul, hψ_C, hψ_X0,
                map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hcc_negX,
                map_zero, zero_mul, mul_zero, zero_add,
                map_sum, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              dsimp only [M_lin_eps]
              rw [map_mul, hψ_C, hψ_Xsucc, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                hcc_C, ← mul_assoc, ← MvPolynomial.C_mul]
            rw [Finset.sum_congr rfl fun w _ => hTermW w, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            dsimp only [L_next]
            rw [map_sum, Finset.sum_mul]
        have hB0 : ∀ (P : MvPolynomial (Fin r) (Polynomial F)) (g₀ : MvPolynomial (Fin r) F),
            epsCoeff 0 P = g₀ → ∃ Δf, P = liftEps g₀ + (Polynomial.X : Polynomial F) • Δf := by
          intro P g₀ hg₀
          have h1 : BorderZeroApprox P g₀ := by
            rw [BorderZeroApprox, borderApproximatesAt_iff_epsCoeff]
            exact ⟨fun j hj => by omega, hg₀⟩
          rcases h1 with ⟨Δf, hΔf⟩
          refine ⟨Δf, ?_⟩
          simpa [pow_zero, one_smul, pow_one] using hΔf
        exact hB0 _ _ (heps0_gen (sumProdPoly F (k + 1) d))
      let Ch_next : SigmaPiSigmaCircuit (Polynomial F) r k' :=
        { terms := fun j =>
            dropZeroGate (((Ch.terms j.succ).compLinear M_lin_eps).substVar 0 rep) }
      have hHom_next : Ch_next.IsHomogeneousCircuit := by
        intro j
        rcases hChHom j.succ with hsc0 | ⟨hf1, hhg⟩
        · left; exact hsc0
        · right
          refine ⟨hf1, fun u => ?_⟩
          dsimp only [Ch_next, dropZeroGate, dropZeroForm, AffineForm.substVar,
            PiSigmaGate.substVar, PiSigmaGate.compLinear, AffineForm.compLinear,
            AffineForm.IsHomogeneousForm, rep]
          rw [hhg u, mul_zero, add_zero]
      have hApprox_next : BorderApproximatesAt Ch_next.evalPoly
          (compHomogLinear L_next (sumProdPoly F (k + 1) d)) M := by
        rcases hApprox with ⟨rem₀, hrem₀⟩
        rcases h0_kill with ⟨qGate, hqGate⟩
        rcases hLHS_mod_X with ⟨Δf, hΔf⟩
        have hSumSplit : Φ_step Ch.evalPoly = Φ_step (Ch.terms 0).evalPoly + Ch_next.evalPoly := by
          unfold SigmaPiSigmaCircuit.evalPoly Ch_next
          rw [map_sum, Fin.sum_univ_succ]
          simp_rw [hGateTrans]
        have hImgEq := congrArg Φ_step hrem₀
        rw [map_add, map_smul, map_smul, hΔf, hSumSplit, hqGate] at hImgEq
        refine ⟨Δf + Φ_step rem₀ - qGate, ?_⟩
        simp only [MvPolynomial.smul_eq_C_mul] at hImgEq ⊢
        have hSub : ∀ (a b c : MvPolynomial (Fin r) (Polynomial F)),
            b + c = a → c = a - b := fun _ _ _ h => by rw [← h]; abel
        have hRingNext : ∀ (xM x f0 df rem q : MvPolynomial (Fin r) (Polynomial F)),
            (xM * (f0 + x * df) + (xM * x) * rem) - (xM * x) * q =
              xM * f0 + (xM * x) * (df + rem - q) := fun _ _ _ _ _ _ => by ring
        rw [pow_succ, MvPolynomial.C_mul] at hImgEq ⊢
        rw [hSub _ _ _ hImgEq]
        exact hRingNext _ _ _ _ _ _
      exact ih (t + 1) (by omega) ht1_le_n L_next basisIdx_next hInj_next hBas_next
        (by omega) Ch_next hHom_next hApprox_next

end Cslib.Circuits.Arithmetic.BorderDepthThree
