/-
Copyright (c) 2026 The PanMath contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PanMath contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Splits

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnivariateInterlacing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Stable Multivariate Polynomials and the Multivariate Barrier Method

This module establishes real-stability and barrier-function machinery for multivariate
determinantal polynomials under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Real-stable multivariate polynomials**: `IsRealStable`, real stability of
   positive-semidefinite determinantal polynomials (`detPoly_isRealStable`), preservation under
   `1 - ∂_k` (`isRealStable_sub_pderiv`), and real-rootedness of coordinate restrictions
   (`isRealStable_linePolyReal_splits`).
2. **Herglotz partial-fraction representation and barrier-shift inequality**: for any real-stable
   polynomial `P` and real threshold `z` above its roots (`IsAboveRoots`), the univariate barrier
   `t ↦ Φ_P^i(z + t e_j)` admits a nonnegative simple-pole expansion `b₀ + ∑ a_μ / (t - μ)`
   (`a_μ ≥ 0`, `μ < 0`), yielding monotonicity and the discrete barrier-shift bound
   (`isAboveRoots_and_upperBarrier_step`).

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.IsRealStable`: absence of zeros in the open
  upper half-plane `{Im > 0}^m`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.IsAboveRoots`: nonvanishing of a real
  polynomial on the orthant `{y ≥ z}`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.upperBarrier`: multivariate logarithmic
  derivative `Φ_P^i(z) = ∂_i P(z) / P(z)`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.linePoly`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.linePolyReal`: single-coordinate
  specializations.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.detPoly_isRealStable`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.isRealStable_sub_pderiv`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.isRealStable_linePolyReal_splits`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.exists_upperBarrier_herglotz`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.upperBarrier_anti`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.isAboveRoots_and_upperBarrier_step`.
-/

public section

open Filter Finset Polynomial Topology
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

/-! ### 1. Real-Stable Polynomials and Determinantal Real Stability -/

section RealStability

/-- A multivariate real polynomial `P : MvPolynomial (Fin m) ℝ` is **real-stable** if it has no
zeros in the open upper half-plane `{z : Fin m → ℂ | ∀ i, 0 < (z i).im}`. -/
def IsRealStable {m : ℕ} (P : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ (algebraMap ℝ ℂ) z P ≠ 0

/-- A real point `z : Fin m → ℝ` is **above the roots** of `P` if `P` does not vanish at any
coordinatewise larger point `y ≥ z`. -/
@[expose] def IsAboveRoots {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (z : Fin m → ℝ) : Prop :=
  ∀ y : Fin m → ℝ, (∀ i, z i ≤ y i) → MvPolynomial.eval y P ≠ 0

/-- The `i`-th upper barrier function `Φ_P^i(z) = (∂_i P)(z) / P(z)`. -/
@[expose] noncomputable def upperBarrier {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (i : Fin m)
    (z : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval z (MvPolynomial.pderiv i P) / MvPolynomial.eval z P

/-- Single-coordinate complex specialization of `P : MvPolynomial (Fin m) ℝ` along coordinate `k`.
-/
noncomputable def linePoly {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (k : Fin m) (z : Fin m → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
    (Function.update (fun i ↦ Polynomial.C (z i)) k Polynomial.X) P

/-- Single-coordinate real specialization of `P : MvPolynomial (Fin m) ℝ` along coordinate `k`. -/
noncomputable def linePolyReal {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (k : Fin m) (x : Fin m → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (Function.update (fun i ↦ Polynomial.C (x i)) k Polynomial.X) P

theorem linePoly_eval {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m)
    (z : Fin m → ℂ) (w : ℂ) :
    (linePoly P k z).eval w = MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Function.update z k w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q ihp ihq =>
    simp only [linePoly, MvPolynomial.eval₂_add, Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    simp only [linePoly, MvPolynomial.eval₂_mul, Polynomial.eval_mul,
      MvPolynomial.eval₂_X] at ih ⊢
    rw [ih]; congr 1
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]

theorem linePolyReal_eval {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m)
    (x : Fin m → ℝ) (t : ℝ) :
    (linePolyReal P k x).eval t = MvPolynomial.eval (Function.update x k t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePolyReal]
  | add p q ihp ihq =>
    simp only [linePolyReal, MvPolynomial.eval₂_add, Polynomial.eval_add, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    simp only [linePolyReal, MvPolynomial.eval₂_mul, Polynomial.eval_mul, MvPolynomial.eval₂_X,
      map_mul, MvPolynomial.eval_X] at ih ⊢
    rw [ih]; congr 1
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]

theorem linePolyReal_map_complex {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m)
    (x : Fin m → ℝ) :
    (linePolyReal P k x).map (algebraMap ℝ ℂ) = linePoly P k (fun i ↦ (x i : ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePolyReal, linePoly]
  | add p q ihp ihq =>
    simp only [linePolyReal, linePoly, MvPolynomial.eval₂_add, Polynomial.map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p j ih =>
    simp only [linePolyReal, linePoly, MvPolynomial.eval₂_mul, Polynomial.map_mul,
      MvPolynomial.eval₂_X] at ih ⊢
    rw [ih]; congr 1
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]

theorem linePoly_derivative {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m)
    (z : Fin m → ℂ) :
    (linePoly P k z).derivative = linePoly (MvPolynomial.pderiv k P) k z := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q ihp ihq =>
    simp only [linePoly, MvPolynomial.eval₂_add, Polynomial.derivative_add] at ihp ihq ⊢
    rw [map_add, MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [linePoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Polynomial.derivative_mul, MvPolynomial.eval₂_X] at ih ⊢
    rw [ih]
    by_cases hjk : j = k
    · subst hjk; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hjk]
      simp [Function.update_of_ne hjk]

theorem linePolyReal_derivative {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m)
    (x : Fin m → ℝ) :
    (linePolyReal P k x).derivative = linePolyReal (MvPolynomial.pderiv k P) k x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePolyReal]
  | add p q ihp ihq =>
    simp only [linePolyReal, MvPolynomial.eval₂_add, Polynomial.derivative_add] at ihp ihq ⊢
    rw [map_add, MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [linePolyReal, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Polynomial.derivative_mul,
      MvPolynomial.eval₂_X] at ih ⊢
    rw [ih]
    by_cases hjk : j = k
    · subst hjk; simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hjk]
      simp [Function.update_of_ne hjk]

private lemma linePoly_natDegree_le_bound {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m) :
    ∃ D : ℕ, ∀ z : Fin m → ℂ, (linePoly P k z).natDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun z ↦ by simp [linePoly]⟩
  | add p q ihp ihq =>
    obtain ⟨Dp, hDp⟩ := ihp; obtain ⟨Dq, hDq⟩ := ihq
    refine ⟨max Dp Dq, fun z ↦ ?_⟩
    rw [show linePoly (p + q) k z = linePoly p k z + linePoly q k z by
      simp [linePoly, MvPolynomial.eval₂_add]]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((hDp z).trans (le_max_left _ _)) ((hDq z).trans (le_max_right _ _)))
  | mul_X p j ih =>
    obtain ⟨Dp, hDp⟩ := ih
    refine ⟨Dp + 1, fun z ↦ ?_⟩
    rw [show linePoly (p * MvPolynomial.X j) k z =
        linePoly p k z * Function.update (fun i ↦ Polynomial.C (z i)) k Polynomial.X j from by
      simp [linePoly, MvPolynomial.eval₂_mul]]
    refine (Polynomial.natDegree_mul_le).trans (add_le_add (hDp z) ?_)
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk]

private lemma linePoly_coeff_continuous {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (k : Fin m) (r : ℕ) :
    Continuous (fun z : Fin m → ℂ ↦ (linePoly P k z).coeff r) := by
  induction P using MvPolynomial.induction_on generalizing r with
  | C a =>
    simp only [linePoly, MvPolynomial.eval₂_C, RingHom.comp_apply]
    exact continuous_const
  | add p q ihp ihq =>
    have hadd : ∀ z, (linePoly (p + q) k z).coeff r =
        (linePoly p k z).coeff r + (linePoly q k z).coeff r := fun z ↦ by
      rw [show linePoly (p + q) k z = linePoly p k z + linePoly q k z by
        simp [linePoly, MvPolynomial.eval₂_add], Polynomial.coeff_add]
    simp_rw [hadd]
    exact (ihp r).add (ihq r)
  | mul_X p j ih =>
    have hmul : ∀ z, linePoly (p * MvPolynomial.X j) k z =
        linePoly p k z * Function.update (fun i ↦ Polynomial.C (z i)) k Polynomial.X j := fun z ↦ by
      simp [linePoly, MvPolynomial.eval₂_mul]
    simp_rw [hmul]
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self]
      cases r with
      | zero => simpa using continuous_const
      | succ r' => simpa [Polynomial.coeff_mul_X] using ih r'
    · simp only [Function.update_of_ne hjk, Polynomial.coeff_mul_C]
      exact (ih r).mul (continuous_apply j)

private lemma complex_im_multiset_sum (s : Multiset ℂ) :
    s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma complex_ofReal_multiset_sum (s : Multiset ℝ) :
    ((s.sum : ℝ) : ℂ) = (s.map Complex.ofReal).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma eval_map_ofReal (p : Polynomial ℝ) (t : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma logDeriv_eq_sum_inv_roots {q : Polynomial ℂ} (hq : q ≠ 0) {w : ℂ}
    (hw : q.eval w ≠ 0) :
    q.derivative.eval w / q.eval w = (q.roots.map fun r ↦ (w - r)⁻¹).sum := by
  have haux : ∀ (s : Multiset ℂ) (c : ℂ), c ≠ 0 → (∀ r ∈ s, w ≠ r) →
      (Polynomial.C c * (s.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod).derivative.eval w /
        (Polynomial.C c * (s.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod).eval w =
        (s.map fun r ↦ (w - r)⁻¹).sum := by
    intro s c hc
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hne
      have hwa : w - a ≠ 0 := sub_ne_zero.mpr (hne a (Multiset.mem_cons_self a s))
      set g : Polynomial ℂ := Polynomial.C c * (s.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod
      have hg_ne : g.eval w ≠ 0 := by
        dsimp only [g]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X]
        refine mul_ne_zero hc (Multiset.prod_ne_zero fun h0 ↦ ?_)
        obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
        exact sub_ne_zero.mpr (hne r (Multiset.mem_cons_of_mem hr)) hr0
      have heq : Polynomial.C c * ((a ::ₘ s).map (fun r ↦ Polynomial.X - Polynomial.C r)).prod =
          (Polynomial.X - Polynomial.C a) * g := by
        dsimp only [g]; rw [Multiset.map_cons, Multiset.prod_cons]; ring
      have hih : g.derivative.eval w / g.eval w = (s.map fun r ↦ (w - r)⁻¹).sum :=
        ih (fun r hr ↦ hne r (Multiset.mem_cons_of_mem hr))
      rw [heq, Multiset.map_cons, Multiset.sum_cons, ← hih]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hwa, hg_ne]
  have hne : ∀ r ∈ q.roots, w ≠ r := fun r hr heq ↦ by
    subst heq; exact hw ((Polynomial.mem_roots hq).mp hr)
  conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
  exact haux q.roots q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq) hne

private lemma im_logDeriv_nonpos_of_roots_im_nonpos {q : Polynomial ℂ} (hq : q ≠ 0)
    (hroots : ∀ r ∈ q.roots, r.im ≤ 0) {w : ℂ} (hw_im : 0 < w.im) :
    q.eval w ≠ 0 ∧ (q.derivative.eval w / q.eval w).im ≤ 0 ∧
      (q.roots ≠ 0 → (q.derivative.eval w / q.eval w).im < 0) := by
  have hw_ne : q.eval w ≠ 0 := fun h0 ↦ by
    linarith [hroots w ((Polynomial.mem_roots hq).mpr h0)]
  have hterm : ∀ r ∈ q.roots, ((w - r)⁻¹).im < 0 := fun r hr ↦ by
    rw [Complex.inv_im, Complex.sub_im]
    have hpos : 0 < w.im - r.im := by linarith [hroots r hr]
    have hns : 0 < Complex.normSq (w - r) :=
      Complex.normSq_pos.mpr fun h0 ↦ by
        have : (w - r).im = 0 := by rw [h0]; rfl
        rw [Complex.sub_im] at this; linarith
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hns
  have hsum_nonpos : ∀ s : Multiset ℝ, (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs; rw [Multiset.sum_cons]
      linarith [hs a (Multiset.mem_cons_self a s), ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
  refine ⟨hw_ne, ?_, ?_⟩
  · rw [logDeriv_eq_sum_inv_roots hq hw_ne, complex_im_multiset_sum]
    have hle := hsum_nonpos ((q.roots.map fun r ↦ (w - r)⁻¹).map Complex.im) fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
      exact (hterm r hr).le
    exact hle
  · intro hne
    rw [logDeriv_eq_sum_inv_roots hq hw_ne, complex_im_multiset_sum]
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne
    have hcons : q.roots = r₀ ::ₘ q.roots.erase r₀ := (Multiset.cons_erase hr₀).symm
    have hnonpos := hsum_nonpos ((q.roots.erase r₀).map fun r ↦ ((w - r)⁻¹).im) fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact (hterm r (Multiset.mem_of_mem_erase hr)).le
    have hsum_eq : (Multiset.map Complex.im (q.roots.map fun r ↦ (w - r)⁻¹)).sum =
        ((w - r₀)⁻¹).im + ((q.roots.erase r₀).map fun r ↦ ((w - r)⁻¹).im).sum := by
      rw [Multiset.map_map, hcons, Multiset.map_cons, Multiset.sum_cons]; simp
    rw [hsum_eq]; linarith [hterm r₀ hr₀]

/-- The differential operator `1 - ∂_k` preserves real stability. -/
theorem isRealStable_sub_pderiv {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) (k : Fin m) :
    IsRealStable (P - MvPolynomial.pderiv k P) := by
  intro z hz
  let q : Polynomial ℂ := linePoly P k z
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 : q.eval (z k) = 0 := by simp [h0]
    rw [linePoly_eval, Function.update_eq_self] at h1
    exact hP z hz h1
  have hroots : ∀ r ∈ q.roots, r.im ≤ 0 := fun r hr ↦ by
    by_contra hpos; push Not at hpos
    have h0 : q.eval r = 0 := (Polynomial.mem_roots hq_ne).mp hr
    rw [linePoly_eval] at h0
    refine hP (Function.update z k r) (fun i ↦ ?_) h0
    by_cases hik : i = k
    · subst hik; simpa using hpos
    · simpa [Function.update_of_ne hik] using hz i
  have heval_eq : MvPolynomial.eval₂ (algebraMap ℝ ℂ) z (P - MvPolynomial.pderiv k P) =
      q.eval (z k) - q.derivative.eval (z k) := by
    change MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z (P - MvPolynomial.pderiv k P) = _
    rw [map_sub]
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) z P -
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) z (MvPolynomial.pderiv k P) = _
    rw [linePoly_derivative, linePoly_eval, linePoly_eval, Function.update_eq_self]
  rw [heval_eq]
  obtain ⟨hw_ne, -, hlt⟩ := im_logDeriv_nonpos_of_roots_im_nonpos hq_ne hroots (hz k)
  by_cases hr0 : q.roots = 0
  · have hdeg0 : q.natDegree = 0 := by
      rw [(IsAlgClosed.splits q).natDegree_eq_card_roots, hr0]; simp
    have hderiv0 : q.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
    rw [hderiv0, Polynomial.eval_zero, sub_zero]
    exact hw_ne
  · intro hsub
    have hdiv : q.derivative.eval (z k) / q.eval (z k) = 1 :=
      (div_eq_one_iff_eq hw_ne).mpr (sub_eq_zero.mp hsub).symm
    have hlt1 := hlt hr0
    rw [hdiv, Complex.one_im] at hlt1
    exact lt_irrefl 0 hlt1

/-- Determinantal polynomials `det(B + ∑ z_i A_i)` with PSD `B, A_i` and PD `B + ∑ A_i` are
real-stable. -/
theorem detPoly_isRealStable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (B : _root_.Matrix d d ℝ) (A : Fin m → _root_.Matrix d d ℝ)
    (hB : B.PosSemidef) (hA : ∀ i, (A i).PosSemidef)
    (hpd : (B + ∑ i : Fin m, A i).PosDef) :
    IsRealStable
      ((B.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
        ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
          (A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).det) := by
  intro z hz h0
  let φ : MvPolynomial (Fin m) ℝ →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z
  have hdet0 :
      (B.map (algebraMap ℝ ℂ) + ∑ i : Fin m, z i • (A i).map (algebraMap ℝ ℂ)).det = 0 := by
    have hmap := RingHom.map_det φ
      (B.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
        ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
          (A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ))
    change φ _ = 0 at h0
    rw [hmap] at h0
    convert h0 using 2
    ext a b
    simp [φ, _root_.Matrix.add_apply, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply]
  obtain ⟨w, hw0, hMw⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : d → ℝ := fun k ↦ (w k).re
  let v : d → ℝ := fun k ↦ (w k).im
  have hquad_real : ∀ M : _root_.Matrix d d ℝ, M.IsHermitian →
      (star w ⬝ᵥ M.map (algebraMap ℝ ℂ) *ᵥ w) =
        ((u ⬝ᵥ M *ᵥ u + v ⬝ᵥ M *ᵥ v : ℝ) : ℂ) := by
    intro M hMh
    have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
      simpa [_root_.Matrix.conjTranspose_apply] using congrFun₂ hMh.eq b a
    have hcross : ∑ a : d, ∑ b : d, M a b * (u a * v b - v a * u b) = 0 := by
      have h1 : ∑ a : d, ∑ b : d, M a b * (u a * v b) =
          ∑ a : d, ∑ b : d, M a b * (v a * u b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [hsym b a]; ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
    apply Complex.ext
    · simp only [dotProduct, _root_.Matrix.mulVec, Pi.star_apply, _root_.Matrix.map_apply,
        Finset.mul_sum]
      simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero, neg_mul, sub_neg_eq_add, u, v]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    · simp only [dotProduct, _root_.Matrix.mulVec, Pi.star_apply, _root_.Matrix.map_apply,
        Finset.mul_sum]
      simp only [Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero, neg_mul, u, v]
      convert hcross using 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hzero_dot : star w ⬝ᵥ
      ((B.map (algebraMap ℝ ℂ) + ∑ i : Fin m, z i • (A i).map (algebraMap ℝ ℂ)) *ᵥ w) = 0 := by
    rw [hMw, dotProduct_zero]
  rw [_root_.Matrix.add_mulVec, dotProduct_add, _root_.Matrix.sum_mulVec,
    dotProduct_sum] at hzero_dot
  have him0 : (star w ⬝ᵥ B.map (algebraMap ℝ ℂ) *ᵥ w +
      ∑ i : Fin m, star w ⬝ᵥ (z i • (A i).map (algebraMap ℝ ℂ)) *ᵥ w).im = 0 := by
    rw [hzero_dot]; simp
  rw [Complex.add_im, hquad_real B hB.isHermitian, Complex.ofReal_im, zero_add,
    Complex.im_sum] at him0
  have hterm_im : ∀ i : Fin m,
      (star w ⬝ᵥ (z i • (A i).map (algebraMap ℝ ℂ)) *ᵥ w).im =
        (z i).im * (u ⬝ᵥ A i *ᵥ u + v ⬝ᵥ A i *ᵥ v) := fun i ↦ by
    rw [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad_real (A i) (hA i).isHermitian]
    simp
  simp_rw [hterm_im] at him0
  have hAi_nn : ∀ i : Fin m, 0 ≤ u ⬝ᵥ A i *ᵥ u + v ⬝ᵥ A i *ᵥ v := fun i ↦
    add_nonneg (by simpa using (hA i).dotProduct_mulVec_nonneg u)
      (by simpa using (hA i).dotProduct_mulVec_nonneg v)
  have hAi_zero : ∀ i : Fin m, u ⬝ᵥ A i *ᵥ u + v ⬝ᵥ A i *ᵥ v = 0 := fun i ↦ by
    have hprod_le : (z i).im * (u ⬝ᵥ A i *ᵥ u + v ⬝ᵥ A i *ᵥ v) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun j ↦ (z j).im * (u ⬝ᵥ A j *ᵥ u + v ⬝ᵥ A j *ᵥ v))
        (fun j _ ↦ mul_nonneg (hz j).le (hAi_nn j)) (Finset.mem_univ i)
      linarith
    exact (mul_eq_zero.mp (le_antisymm hprod_le (mul_nonneg (hz i).le (hAi_nn i)))).resolve_left
      (hz i).ne'
  have hB_zero : u ⬝ᵥ B *ᵥ u + v ⬝ᵥ B *ᵥ v = 0 := by
    have hre0 : (star w ⬝ᵥ B.map (algebraMap ℝ ℂ) *ᵥ w +
        ∑ i : Fin m, star w ⬝ᵥ (z i • (A i).map (algebraMap ℝ ℂ)) *ᵥ w).re = 0 := by
      rw [hzero_dot]; simp
    rw [Complex.add_re, hquad_real B hB.isHermitian, Complex.ofReal_re, Complex.re_sum] at hre0
    have hterm_re : ∀ i : Fin m,
        (star w ⬝ᵥ (z i • (A i).map (algebraMap ℝ ℂ)) *ᵥ w).re = 0 := fun i ↦ by
      rw [_root_.Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hquad_real (A i) (hA i).isHermitian, hAi_zero i]; simp
    simp_rw [hterm_re, Finset.sum_const_zero, add_zero] at hre0
    exact hre0
  have hsum_zero : u ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ u + v ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ v = 0 := by
    simp only [_root_.Matrix.add_mulVec, _root_.Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
    have h1 : (∑ i : Fin m, u ⬝ᵥ A i *ᵥ u) + (∑ i : Fin m, v ⬝ᵥ A i *ᵥ v) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ hAi_zero i
    linarith
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hw0 (funext fun k ↦ Complex.ext (congrFun hboth.1 k) (congrFun hboth.2 k))
  rcases huv_ne with hu | hv
  · have hpos : 0 < u ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ u := by simpa using hpd.dotProduct_mulVec_pos hu
    have hnn : 0 ≤ v ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ v := by
      simpa using hpd.posSemidef.dotProduct_mulVec_nonneg v
    linarith
  · have hpos : 0 < v ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ v := by simpa using hpd.dotProduct_mulVec_pos hv
    have hnn : 0 ≤ u ⬝ᵥ (B + ∑ i : Fin m, A i) *ᵥ u := by
      simpa using hpd.posSemidef.dotProduct_mulVec_nonneg u
    linarith

/-- Any nonzero complex specialization `linePoly P k z` at a point `z` with `∀ i ≠ k, 0 ≤ (z i).im`
has all roots in `{Im ≤ 0}`. -/
theorem linePoly_eval_ne_zero_of_im_nonneg {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) (k : Fin m) (z : Fin m → ℂ) (hz : ∀ i, i ≠ k → 0 ≤ (z i).im)
    (hne : linePoly P k z ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (linePoly P k z).eval w ≠ 0 := by
  obtain ⟨D, hD⟩ := linePoly_natDegree_le_bound P k
  let zSeq : ℕ → Fin m → ℂ := fun n i ↦ z i + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  let pSeq : ℕ → Polynomial ℂ := fun n ↦ linePoly P k (zSeq n)
  have hzSeq_im : ∀ n i, i ≠ k → 0 < (zSeq n i).im := fun n i hik ↦ by
    have h1 : (zSeq n i).im = (z i).im + 1 / ((n : ℝ) + 1) := by
      dsimp only [zSeq]
      rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [h1]; linarith [hz i hik, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hp_ne : ∀ n, pSeq n ≠ 0 := fun n h0 ↦ by
    have h1 : (pSeq n).eval Complex.I = 0 := by simp [h0]
    rw [linePoly_eval] at h1
    refine hP (Function.update (zSeq n) k Complex.I) (fun i ↦ ?_) h1
    by_cases hik : i = k
    · subst hik; simp
    · simpa [Function.update_of_ne hik] using hzSeq_im n i hik
  have hp_im : ∀ n, ∀ r ∈ (pSeq n).roots, r.im ≤ 0 := fun n r hr ↦ by
    by_contra hpos; push Not at hpos
    have h0 : (pSeq n).eval r = 0 := (Polynomial.mem_roots (hp_ne n)).mp hr
    rw [linePoly_eval] at h0
    refine hP (Function.update (zSeq n) k r) (fun i ↦ ?_) h0
    by_cases hik : i = k
    · subst hik; simpa using hpos
    · simpa [Function.update_of_ne hik] using hzSeq_im n i hik
  have hz_tend : Tendsto zSeq atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
    simpa [zSeq] using tendsto_const_nhds.add h0
  have hcoeff_tend : ∀ r, Tendsto (fun n ↦ (pSeq n).coeff r) atTop (𝓝 ((linePoly P k z).coeff r)) :=
    fun r ↦ (linePoly_coeff_continuous P k r).continuousAt.tendsto.comp hz_tend
  exact eval_ne_zero_of_tendsto_im_nonpos hp_ne (fun n ↦ hD (zSeq n)) hne (hD z) hcoeff_tend
    hp_im hw

/-- Every nonzero real single-coordinate specialization of a real-stable polynomial splits over
`ℝ`. -/
theorem isRealStable_linePolyReal_splits {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) (k : Fin m) (x : Fin m → ℝ)
    (hne : linePolyReal P k x ≠ 0) :
    (linePolyReal P k x).Splits := by
  rw [splits_real_iff_forall_complex_im_zero hne]
  intro w hw
  have hneC : linePoly P k (fun i ↦ (x i : ℂ)) ≠ 0 := by
    rw [← linePolyReal_map_complex]
    intro h0
    exact hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa using h0))
  have hno_pos : ∀ z : ℂ, 0 < z.im → ((linePolyReal P k x).map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
    fun z hz ↦ by
      rw [linePolyReal_map_complex]
      exact linePoly_eval_ne_zero_of_im_nonneg hP k (fun i ↦ (x i : ℂ))
        (fun _ _ ↦ by simp) hneC hz
  by_contra him_ne
  rcases lt_or_gt_of_ne him_ne with hlt | hgt
  · have hconj : ((linePolyReal P k x).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) = 0 := by
      have h1 := Polynomial.eval_map (algebraMap ℝ ℂ) (starRingEnd ℂ w) (p := linePolyReal P k x)
      have h2 := Polynomial.eval_map (algebraMap ℝ ℂ) w (p := linePolyReal P k x)
      rw [Polynomial.eval₂_eq_sum_range] at h1 h2
      have h3 : starRingEnd ℂ (((linePolyReal P k x).map (algebraMap ℝ ℂ)).eval w) =
          ((linePolyReal P k x).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ w) := by
        rw [h1, h2, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [← h3, hw, map_zero]
    exact hno_pos (starRingEnd ℂ w) (by simp [hlt]) hconj
  · exact hno_pos w hgt hw

end RealStability

/-! ### 3. Herglotz Partial-Fraction Representation and Barrier Monotonicity -/

section BarrierMethod

private lemma exists_poly_shift_expansion (μ₀ : ℝ) :
    ∀ (k : ℕ) (f : Polynomial ℝ),
      ∃ (h : Polynomial ℝ) (d : ℕ → ℝ),
        f = h * (Polynomial.X - Polynomial.C μ₀) ^ k +
          ∑ s ∈ Finset.Icc 1 k, Polynomial.C (d s) * (Polynomial.X - Polynomial.C μ₀) ^ (k - s)
  | 0, f => ⟨f, fun _ ↦ 0, by simp⟩
  | k + 1, f => by
    let r : ℝ := f.eval μ₀
    have hdvd : Polynomial.X - Polynomial.C μ₀ ∣ f - Polynomial.C r :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [r])
    obtain ⟨f₁, hf₁⟩ := hdvd
    obtain ⟨h, d, hdecomp⟩ := exists_poly_shift_expansion μ₀ k f₁
    let d' : ℕ → ℝ := fun s ↦ if s = k + 1 then r else d s
    refine ⟨h, d', ?_⟩
    have hf_eq : f = (Polynomial.X - Polynomial.C μ₀) * f₁ + Polynomial.C r := by
      linear_combination hf₁
    have hsum_eq : ∑ s ∈ Finset.Icc 1 (k + 1),
        Polynomial.C (d' s) * (Polynomial.X - Polynomial.C μ₀) ^ (k + 1 - s) =
        (∑ s ∈ Finset.Icc 1 k,
          Polynomial.C (d s) * (Polynomial.X - Polynomial.C μ₀) ^ (k - s)) *
          (Polynomial.X - Polynomial.C μ₀) + Polynomial.C r := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one]
      have hd_top : d' (k + 1) = r := by simp [d']
      rw [hd_top, add_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ k := (Finset.mem_Icc.mp hs).2
      have hd_s : d' s = d s := by simp [d', show s ≠ k + 1 by omega]
      rw [hd_s, mul_assoc, ← pow_succ, show k - s + 1 = k + 1 - s by omega]
    rw [hf_eq, hdecomp, hsum_eq]
    ring

private lemma exists_partial_fraction_real (S : Finset ℝ) (m : ℝ → ℕ) :
    ∀ (p : Polynomial ℝ), ∃ (g : Polynomial ℝ) (c : ℝ → ℕ → ℝ),
      ∀ w : ℂ, (∀ μ ∈ S, w ≠ (μ : ℂ)) →
        (p.map (algebraMap ℝ ℂ)).eval w /
          (∏ μ ∈ S, (w - (μ : ℂ)) ^ (m μ)) =
          (g.map (algebraMap ℝ ℂ)).eval w +
            ∑ μ ∈ S, ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w - (μ : ℂ)) ^ s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p
    exact ⟨p, fun _ _ ↦ 0, fun w _ ↦ by simp⟩
  | @insert μ₀ S' hμ₀ ih =>
    intro p
    let Q₁ : Polynomial ℝ := (Polynomial.X - Polynomial.C μ₀) ^ (m μ₀)
    let Q₂ : Polynomial ℝ := ∏ μ ∈ S', (Polynomial.X - Polynomial.C μ) ^ (m μ)
    have hcop : IsCoprime Q₁ Q₂ := by
      refine IsCoprime.prod_right fun μ hμ ↦ ?_
      have hne : μ₀ - μ ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hμ₀ (hEq ▸ hμ)
      have hc := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)
      exact hc.pow_left.pow_right
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨h₁, d₁, hh₁⟩ := exists_poly_shift_expansion μ₀ (m μ₀) (p * v)
    obtain ⟨g₂, c₂, hg₂⟩ := ih (p * u)
    let c : ℝ → ℕ → ℝ := fun μ s ↦ if μ = μ₀ then d₁ s else c₂ μ s
    refine ⟨h₁ + g₂, c, fun w hw ↦ ?_⟩
    have hw₀ : w - (μ₀ : ℂ) ≠ 0 := sub_ne_zero.mpr (hw μ₀ (Finset.mem_insert_self μ₀ S'))
    have hwS' : ∀ μ ∈ S', w ≠ (μ : ℂ) := fun μ hμ ↦ hw μ (Finset.mem_insert_of_mem hμ)
    have hQ₂_ne : (∏ μ ∈ S', (w - (μ : ℂ)) ^ (m μ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hwS' μ hμ))
    have hQ₁_eval : (Q₁.map (algebraMap ℝ ℂ)).eval w = (w - (μ₀ : ℂ)) ^ (m μ₀) := by
      simp [Q₁]
    have hQ₂_eval : (Q₂.map (algebraMap ℝ ℂ)).eval w = ∏ μ ∈ S', (w - (μ : ℂ)) ^ (m μ) := by
      simp [Q₂]
    have hsplit_p : (p.map (algebraMap ℝ ℂ)).eval w =
        ((p * v).map (algebraMap ℝ ℂ)).eval w * (Q₂.map (algebraMap ℝ ℂ)).eval w +
        ((p * u).map (algebraMap ℝ ℂ)).eval w * (Q₁.map (algebraMap ℝ ℂ)).eval w := by
      have hp_eq : p = (p * v) * Q₂ + (p * u) * Q₁ := by
        calc p = p * (u * Q₁ + v * Q₂) := by rw [huv, mul_one]
          _ = (p * v) * Q₂ + (p * u) * Q₁ := by ring
      conv_lhs => rw [hp_eq]
      simp [Polynomial.map_add, Polynomial.map_mul]
    have hterm₁ : ((p * v).map (algebraMap ℝ ℂ)).eval w / (w - (μ₀ : ℂ)) ^ (m μ₀) =
        (h₁.map (algebraMap ℝ ℂ)).eval w +
          ∑ s ∈ Finset.Icc 1 (m μ₀), (d₁ s : ℂ) / (w - (μ₀ : ℂ)) ^ s := by
      have hmap_h1 : ((p * v).map (algebraMap ℝ ℂ)).eval w =
          (h₁.map (algebraMap ℝ ℂ)).eval w * (w - (μ₀ : ℂ)) ^ (m μ₀) +
            ∑ s ∈ Finset.Icc 1 (m μ₀), (d₁ s : ℂ) * (w - (μ₀ : ℂ)) ^ (m μ₀ - s) := by
        conv_lhs => rw [hh₁]
        rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul, Polynomial.eval_mul,
          Polynomial.map_pow, Polynomial.eval_pow, Polynomial.map_sub, Polynomial.eval_sub,
          Polynomial.map_X, Polynomial.eval_X, Polynomial.map_C, Polynomial.eval_C,
          Complex.coe_algebraMap, Polynomial.map_sum]
        congr 1
        change (Polynomial.evalRingHom w) (∑ s ∈ Finset.Icc 1 (m μ₀), _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [Complex.coe_algebraMap]
      rw [hmap_h1, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hw₀), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ m μ₀ := (Finset.mem_Icc.mp hs).2
      have hpow : (w - (μ₀ : ℂ)) ^ (m μ₀) = (w - (μ₀ : ℂ)) ^ (m μ₀ - s) * (w - (μ₀ : ℂ)) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hs_le]
      rw [hpow]
      field_simp [hw₀]
    rw [Finset.prod_insert hμ₀, hsplit_p, hQ₁_eval, hQ₂_eval, add_div,
      mul_div_mul_right _ _ hQ₂_ne,
      mul_comm (((p * u).map (algebraMap ℝ ℂ)).eval w),
      mul_div_mul_left _ _ (pow_ne_zero _ hw₀),
      hterm₁, hg₂ w hwS', Polynomial.map_add, Polynomial.eval_add, Finset.sum_insert hμ₀]
    have hsum_c : ∑ μ ∈ S', ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w - (μ : ℂ)) ^ s =
        ∑ μ ∈ S', ∑ s ∈ Finset.Icc 1 (m μ), (c₂ μ s : ℂ) / (w - (μ : ℂ)) ^ s := by
      refine Finset.sum_congr rfl fun μ hμ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hne : μ ≠ μ₀ := fun hEq ↦ hμ₀ (hEq ▸ hμ)
      simp [c, hne]
    rw [hsum_c]
    simp only [c, ↓reduceIte]
    ring

private lemma herglotz_partial_fraction {p q : Polynomial ℝ} (hq_ne : q ≠ 0) (hq_splits : q.Splits)
    (hroots_neg : ∀ μ ∈ q.roots, μ < 0)
    (hherg : ∀ w : ℂ, 0 < w.im →
      ((p.map (algebraMap ℝ ℂ)).eval w / (q.map (algebraMap ℝ ℂ)).eval w).im ≤ 0)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t / q.eval t) :
    ∃ (b₀ : ℝ) (a : ℝ → ℝ), (∀ μ ∈ q.roots.toFinset, 0 ≤ a μ) ∧
      ∀ t : ℝ, 0 ≤ t → p.eval t / q.eval t = b₀ + ∑ μ ∈ q.roots.toFinset, a μ / (t - μ) := by
  classical
  let S : Finset ℝ := q.roots.toFinset
  let m : ℝ → ℕ := fun μ ↦ q.roots.count μ
  have hq_lc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hq_prod : ∀ w : ℂ, (q.map (algebraMap ℝ ℂ)).eval w =
      (q.leadingCoeff : ℂ) * ∏ μ ∈ S, (w - (μ : ℂ)) ^ (m μ) := by
    intro w
    have h1 := congrArg (fun f : Polynomial ℝ ↦ (f.map (algebraMap ℝ ℂ)).eval w)
      hq_splits.eq_prod_roots
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Complex.coe_algebraMap] at h1
    rw [h1]
    congr 1
    rw [← Finset.prod_multiset_map_count q.roots (fun μ ↦ w - (μ : ℂ))]
  obtain ⟨g, c, hpf⟩ := exists_partial_fraction_real S m (Polynomial.C q.leadingCoeff⁻¹ * p)
  have hf_eq : ∀ w : ℂ, (∀ μ ∈ S, w ≠ (μ : ℂ)) →
      (p.map (algebraMap ℝ ℂ)).eval w / (q.map (algebraMap ℝ ℂ)).eval w =
        (g.map (algebraMap ℝ ℂ)).eval w +
          ∑ μ ∈ S, ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w - (μ : ℂ)) ^ s := by
    intro w hw
    have h1 := hpf w hw
    rw [hq_prod w]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Complex.coe_algebraMap] at h1
    rw [← h1]
    have hlcC : (q.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_lc
    have hprod_ne : (∏ μ ∈ S, (w - (μ : ℂ)) ^ (m μ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun μ hμ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hw μ hμ))
    rw [Complex.ofReal_inv]
    field_simp [hlcC, hprod_ne]
  -- Step 1: Kill all higher poles `s ≥ 2` and show `c μ 1 ≥ 0` for each `μ ∈ S`.
  have hpole : ∀ μ₀ ∈ S, (∀ s ∈ Finset.Icc 2 (m μ₀), c μ₀ s = 0) ∧ 0 ≤ c μ₀ 1 := by
    intro μ₀ hμ₀
    have hlimit : ∀ (sStar : ℕ), 1 ≤ sStar → sStar ≤ m μ₀ →
        (∀ s ∈ Finset.Icc (sStar + 1) (m μ₀), c μ₀ s = 0) →
        ∀ θ : ℝ, 0 < θ → θ < Real.pi →
          -c μ₀ sStar * Real.sin ((sStar : ℝ) * θ) ≤ 0 := by
      intro sStar hsStar1 hsStar_le hhi θ hθ0 hθpi
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hu_im : 0 < u.im := by
        dsimp only [u]; rw [Complex.exp_ofReal_mul_I_im]; exact hsin_pos
      have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
      let w : ℝ → ℂ := fun ε ↦ (μ₀ : ℂ) + (ε : ℂ) * u
      have hw_im : ∀ ε : ℝ, 0 < ε → 0 < (w ε).im := fun ε hε ↦ by
        simp only [w, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero]
        exact mul_pos hε hu_im
      have h0C : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hw_tend : Tendsto w (𝓝[>] 0) (𝓝 (μ₀ : ℂ)) := by
        simpa [w] using tendsto_const_nhds.add (h0C.mul_const u)
      have hw_avoid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ μ ∈ S, w ε ≠ (μ : ℂ) := by
        have hS' : ∀ μ ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ≠ (μ : ℂ) := fun μ _ ↦ by
          by_cases hEq : μ = μ₀
          · subst hEq
            filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            intro h0
            have h1 : (ε : ℂ) * u = 0 := by simpa [w] using h0
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') hu_ne h1
          · exact hw_tend.eventually_ne (Complex.ofReal_injective.ne (Ne.symm hEq))
        exact Filter.eventually_all_finset S |>.mpr hS'
      let F : ℝ → ℂ := fun ε ↦
        (ε : ℂ) ^ sStar *
          ((p.map (algebraMap ℝ ℂ)).eval (w ε) / (q.map (algebraMap ℝ ℂ)).eval (w ε))
      have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 ((c μ₀ sStar : ℂ) * u⁻¹ ^ sStar)) := by
        have hG_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar * (g.map (algebraMap ℝ ℂ)).eval (w ε))
            (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar) (𝓝[>] 0) (𝓝 0) := by
            simpa [zero_pow (by omega : sStar ≠ 0)] using h0C.pow sStar
          have h2 : Tendsto (fun ε : ℝ ↦ (g.map (algebraMap ℝ ℂ)).eval (w ε)) (𝓝[>] 0)
              (𝓝 ((g.map (algebraMap ℝ ℂ)).eval (μ₀ : ℂ))) :=
            (g.map (algebraMap ℝ ℂ)).continuous.continuousAt.tendsto.comp hw_tend
          simpa using h1.mul h2
        have hother_tend : ∀ μ ∈ S.erase μ₀,
            Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar *
              ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w ε - (μ : ℂ)) ^ s) (𝓝[>] 0) (𝓝 0) := by
          intro μ hμ
          have hne : (μ₀ : ℂ) - (μ : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (Complex.ofReal_injective.ne (Finset.ne_of_mem_erase hμ).symm)
          have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar) (𝓝[>] 0) (𝓝 0) := by
            simpa [zero_pow (by omega : sStar ≠ 0)] using h0C.pow sStar
          have h2 : Tendsto (fun ε : ℝ ↦
              ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w ε - (μ : ℂ)) ^ s) (𝓝[>] 0)
              (𝓝 (∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / ((μ₀ : ℂ) - (μ : ℂ)) ^ s)) :=
            tendsto_finsetSum _ fun s _ ↦
              tendsto_const_nhds.div ((hw_tend.sub tendsto_const_nhds).pow s) (pow_ne_zero s hne)
          simpa using h1.mul h2
        have hself_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar *
            ∑ s ∈ Finset.Icc 1 (m μ₀), (c μ₀ s : ℂ) / (w ε - (μ₀ : ℂ)) ^ s)
            (𝓝[>] 0) (𝓝 ((c μ₀ sStar : ℂ) * u⁻¹ ^ sStar)) := by
          have hterm_tend : ∀ s ∈ Finset.Icc 1 (m μ₀),
              Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ sStar * ((c μ₀ s : ℂ) / (w ε - (μ₀ : ℂ)) ^ s))
                (𝓝[>] 0) (𝓝 (if s = sStar then (c μ₀ sStar : ℂ) * u⁻¹ ^ sStar else 0)) := by
            intro s hs
            by_cases hEq : s = sStar
            · subst hEq
              simp only [↓reduceIte]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
              have hwsub : w ε - (μ₀ : ℂ) = (ε : ℂ) * u := by simp [w]
              rw [hwsub, mul_pow, inv_pow]
              field_simp [hεC, hu_ne]
            · simp only [hEq, ↓reduceIte]
              rcases lt_or_gt_of_ne hEq with hlt | hgt
              · have hpow_tend : Tendsto (fun ε : ℝ ↦
                    (ε : ℂ) ^ (sStar - s) * ((c μ₀ s : ℂ) / u ^ s)) (𝓝[>] 0) (𝓝 0) := by
                  have h1 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (sStar - s)) (𝓝[>] 0) (𝓝 0) := by
                    simpa [zero_pow (by omega : sStar - s ≠ 0)] using h0C.pow (sStar - s)
                  simpa using h1.mul_const _
                refine hpow_tend.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
                have hwsub : w ε - (μ₀ : ℂ) = (ε : ℂ) * u := by simp [w]
                have hpow : (ε : ℂ) ^ sStar = (ε : ℂ) ^ (sStar - s) * (ε : ℂ) ^ s := by
                  rw [← pow_add, Nat.sub_add_cancel hlt.le]
                rw [hwsub, mul_pow, hpow]; field_simp [hεC, hu_ne]
              · have hc0 : c μ₀ s = 0 :=
                  hhi s (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hs).2⟩)
                simp [hc0]
          have hsum := tendsto_finsetSum (Finset.Icc 1 (m μ₀)) hterm_tend
          rw [Finset.sum_ite_eq' _ sStar,
            ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Icc.mpr ⟨hsStar1, hsStar_le⟩)).elim] at hsum
          refine hsum.congr fun ε ↦ (Finset.mul_sum _ _ _).symm
        have htot : Tendsto (fun ε : ℝ ↦
            (ε : ℂ) ^ sStar * (g.map (algebraMap ℝ ℂ)).eval (w ε) +
            ((ε : ℂ) ^ sStar * ∑ s ∈ Finset.Icc 1 (m μ₀), (c μ₀ s : ℂ) / (w ε - (μ₀ : ℂ)) ^ s +
              ∑ μ ∈ S.erase μ₀, (ε : ℂ) ^ sStar *
                ∑ s ∈ Finset.Icc 1 (m μ), (c μ s : ℂ) / (w ε - (μ : ℂ)) ^ s))
            (𝓝[>] 0) (𝓝 ((c μ₀ sStar : ℂ) * u⁻¹ ^ sStar)) := by
          simpa using hG_tend.add (hself_tend.add (tendsto_finsetSum _ hother_tend))
        refine htot.congr' ?_
        filter_upwards [hw_avoid] with ε hε
        dsimp only [F]
        rw [hf_eq (w ε) hε, mul_add, ← Finset.add_sum_erase _ _ hμ₀, mul_add]
        congr 2
        exact (Finset.mul_sum _ _ _).symm
      have hF_im_nonpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (F ε).im ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have heq : (F ε).im = ε ^ sStar *
            ((p.map (algebraMap ℝ ℂ)).eval (w ε) / (q.map (algebraMap ℝ ℂ)).eval (w ε)).im := by
          dsimp only [F]
          rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε.le _) (hherg (w ε) (hw_im ε hε))
      have hlim_im : ((c μ₀ sStar : ℂ) * u⁻¹ ^ sStar).im ≤ 0 :=
        le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hF_tend) hF_im_nonpos
      have hu_inv : u⁻¹ ^ sStar = Complex.exp ((-(sStar : ℝ) * θ : ℝ) * Complex.I) := by
        dsimp only [u]
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hu_inv, Complex.mul_im] at hlim_im
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, neg_mul, Real.sin_neg] at hlim_im
      linarith
    have hkill : ∀ k : ℕ, k ≤ m μ₀ → 2 ≤ m μ₀ - k →
        (∀ s ∈ Finset.Icc (m μ₀ - k) (m μ₀), c μ₀ s = 0) := by
      intro k
      induction k with
      | zero =>
        intro _ hge2 s hs
        have hs_eq : s = m μ₀ := by
          have := Finset.mem_Icc.mp hs; omega
        subst hs_eq
        have hm_pos : (0 : ℝ) < m μ₀ := by exact_mod_cast (by omega : 0 < m μ₀)
        have h1 := hlimit (m μ₀) (by omega) le_rfl (fun r hr ↦ by
          have := Finset.mem_Icc.mp hr; omega) (Real.pi / (2 * (m μ₀ : ℝ)))
          (by positivity) (by
            have h2 : (2 : ℝ) ≤ m μ₀ := by exact_mod_cast (by omega : 2 ≤ m μ₀)
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
        have h2 := hlimit (m μ₀) (by omega) le_rfl (fun r hr ↦ by
          have := Finset.mem_Icc.mp hr; omega) (3 * Real.pi / (2 * (m μ₀ : ℝ)))
          (by positivity) (by
            have h2 : (2 : ℝ) ≤ m μ₀ := by exact_mod_cast (by omega : 2 ≤ m μ₀)
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
        have hm_ne : (m μ₀ : ℝ) ≠ 0 := hm_pos.ne'
        rw [show (m μ₀ : ℝ) * (Real.pi / (2 * (m μ₀ : ℝ))) = Real.pi / 2 by field_simp [hm_ne],
          Real.sin_pi_div_two] at h1
        rw [show (m μ₀ : ℝ) * (3 * Real.pi / (2 * (m μ₀ : ℝ))) = Real.pi / 2 + Real.pi by
          field_simp [hm_ne]; ring, Real.sin_add_pi, Real.sin_pi_div_two] at h2
        linarith
      | succ k ih =>
        intro hk hge2 s hs
        have hhi : ∀ r ∈ Finset.Icc (m μ₀ - (k + 1) + 1) (m μ₀), c μ₀ r = 0 := by
          intro r hr
          refine ih (by omega) (by omega) r ?_
          have := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        by_cases hEq : s = m μ₀ - (k + 1)
        · subst hEq
          set d := m μ₀ - (k + 1)
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have h1 := hlimit d (by omega) (by omega) hhi (Real.pi / (2 * (d : ℝ)))
            (by positivity) (by
              have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hge2
              rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
          have h2 := hlimit d (by omega) (by omega) hhi (3 * Real.pi / (2 * (d : ℝ)))
            (by positivity) (by
              have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hge2
              rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          rw [show (d : ℝ) * (Real.pi / (2 * (d : ℝ))) = Real.pi / 2 by field_simp [hd_ne],
            Real.sin_pi_div_two] at h1
          rw [show (d : ℝ) * (3 * Real.pi / (2 * (d : ℝ))) = Real.pi / 2 + Real.pi by
            field_simp [hd_ne]; ring, Real.sin_add_pi, Real.sin_pi_div_two] at h2
          linarith
        · exact hhi s (Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hs; omega,
            (Finset.mem_Icc.mp hs).2⟩)
    have hhi2 : ∀ s ∈ Finset.Icc 2 (m μ₀), c μ₀ s = 0 := fun s hs ↦ by
      have := Finset.mem_Icc.mp hs
      exact hkill (m μ₀ - 2) (by omega) (by omega) s (Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
    have hm1 : 1 ≤ m μ₀ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ₀)
    have hc1_nn : 0 ≤ c μ₀ 1 := by
      have h1 := hlimit 1 le_rfl hm1 hhi2 (Real.pi / 2) (by positivity)
        (by linarith [Real.pi_pos])
      simp only [Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h1
      linarith
    exact ⟨hhi2, hc1_nn⟩
  -- Simplify the partial-fraction expansion to simple poles.
  have hf_simple : ∀ w : ℂ, (∀ μ ∈ S, w ≠ (μ : ℂ)) →
      (p.map (algebraMap ℝ ℂ)).eval w / (q.map (algebraMap ℝ ℂ)).eval w =
        (g.map (algebraMap ℝ ℂ)).eval w + ∑ μ ∈ S, (c μ 1 : ℂ) / (w - (μ : ℂ)) := by
    intro w hw
    rw [hf_eq w hw]
    congr 1
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hm1 : 1 ≤ m μ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ)
    rw [Finset.sum_eq_single 1]
    · simp
    · intro s hs hs1
      have hs2 : s ∈ Finset.Icc 2 (m μ) := Finset.mem_Icc.mpr
        ⟨by have := Finset.mem_Icc.mp hs; omega, (Finset.mem_Icc.mp hs).2⟩
      rw [(hpole μ hμ).1 s hs2]; simp
    · intro h1; exact (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)).elim
  -- Step 2: Prove `g` is constant (`g.natDegree = 0`).
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hd_ne
    have hg_ne : g ≠ 0 := fun h0 ↦ hd_ne (by simp [h0])
    set d := g.natDegree
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd_ne
    have hinf_lim : ∀ θ : ℝ, 0 < θ → θ < Real.pi →
        g.leadingCoeff * Real.sin ((d : ℝ) * θ) ≤ 0 := by
      intro θ hθ0 hθpi
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hu_im : 0 < u.im := by
        dsimp only [u]; rw [Complex.exp_ofReal_mul_I_im]; exact hsin_pos
      let w : ℝ → ℂ := fun R ↦ (R : ℂ) * u
      have hw_im : ∀ R : ℝ, 0 < R → 0 < (w R).im := fun R hR ↦ by
        simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hR hu_im
      have hw_avoid : ∀ᶠ R : ℝ in atTop, ∀ μ ∈ S, w R ≠ (μ : ℂ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR μ _ h0
        have him0 := congrArg Complex.im h0
        simp only [Complex.ofReal_im] at him0
        linarith [hw_im R hR]
      have hG_tend : Tendsto (fun R : ℝ ↦
          ((R : ℂ) ^ d)⁻¹ * (g.map (algebraMap ℝ ℂ)).eval (w R)) atTop
          (𝓝 ((g.leadingCoeff : ℂ) * u ^ d)) := by
        have hterm : ∀ k ∈ Finset.range (d + 1),
            Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ d)⁻¹ * ((g.coeff k : ℂ) * (w R) ^ k)) atTop
              (𝓝 (if k = d then (g.leadingCoeff : ℂ) * u ^ d else 0)) := by
          intro k hk
          by_cases hEq : k = d
          · subst hEq
            simp only [↓reduceIte, Polynomial.leadingCoeff, d]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            simp only [w, mul_pow]
            field_simp [hRC]
          · simp only [hEq, ↓reduceIte]
            have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hEq
            have h0 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (d - k))⁻¹ * ((g.coeff k : ℂ) * u ^ k))
                atTop (𝓝 0) := by
              have hinv : Tendsto (fun R : ℝ ↦ (R ^ (d - k))⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : d - k ≠ 0))
              have hinvC : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (d - k))⁻¹) atTop (𝓝 0) := by
                simpa [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_inv] using
                  (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hinv
              simpa using hinvC.mul_const _
            refine h0.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            have hpow : (R : ℂ) ^ d = (R : ℂ) ^ (d - k) * (R : ℂ) ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hlt.le]
            simp only [w, mul_pow, hpow]
            field_simp [hRC]
        have hsum := tendsto_finsetSum (Finset.range (d + 1)) hterm
        rw [Finset.sum_ite_eq' _ d,
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim] at hsum
        refine hsum.congr fun R ↦ ?_
        rw [Polynomial.eval_eq_sum_range,
          Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coeff_map]
      have hpoles_tend : Tendsto (fun R : ℝ ↦
          ((R : ℂ) ^ d)⁻¹ * ∑ μ ∈ S, (c μ 1 : ℂ) / (w R - (μ : ℂ))) atTop (𝓝 0) := by
        have hterm : ∀ μ ∈ S, Tendsto
            (fun R : ℝ ↦ ((R : ℂ) ^ d)⁻¹ * ((c μ 1 : ℂ) / (w R - (μ : ℂ)))) atTop (𝓝 0) := by
          intro μ _
          have h1 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ d)⁻¹) atTop (𝓝 0) := by
            simpa [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_inv] using
              (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
                (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : d ≠ 0)))
          have h2 : Tendsto (fun R : ℝ ↦ (c μ 1 : ℂ) / (w R - (μ : ℂ))) atTop (𝓝 0) := by
            have hnorm_inf : Tendsto (fun R : ℝ ↦ ‖w R - (μ : ℂ)‖) atTop atTop := by
              refine tendsto_atTop_mono' atTop ?_ (show Tendsto (fun R : ℝ ↦ R - |μ|) atTop atTop by
                simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -|μ|)))
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
              have hnorm_w : ‖w R‖ = R := by
                dsimp only [w, u]
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              have htri := norm_sub_norm_le (w R) (μ : ℂ)
              rw [hnorm_w, Complex.norm_real, Real.norm_eq_abs] at htri; exact htri
            have hinv : Tendsto (fun R : ℝ ↦ (w R - (μ : ℂ))⁻¹) atTop (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mpr (by
                simpa only [Function.comp_def, norm_inv] using
                  tendsto_inv_atTop_zero.comp hnorm_inf)
            simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
          simpa using h1.mul h2
        simpa [Finset.mul_sum] using tendsto_finsetSum S hterm
      have hF_tend : Tendsto (fun R : ℝ ↦
          ((R : ℂ) ^ d)⁻¹ *
            ((p.map (algebraMap ℝ ℂ)).eval (w R) / (q.map (algebraMap ℝ ℂ)).eval (w R)))
          atTop (𝓝 ((g.leadingCoeff : ℂ) * u ^ d)) := by
        refine (by simpa using hG_tend.add hpoles_tend :
          Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ d)⁻¹ * (g.map (algebraMap ℝ ℂ)).eval (w R) +
            ((R : ℂ) ^ d)⁻¹ * ∑ μ ∈ S, (c μ 1 : ℂ) / (w R - (μ : ℂ))) atTop _).congr' ?_
        filter_upwards [hw_avoid] with R hR; rw [hf_simple (w R) hR, mul_add]
      have hF_im_le : ∀ᶠ R : ℝ in atTop, (((R : ℂ) ^ d)⁻¹ *
          ((p.map (algebraMap ℝ ℂ)).eval (w R) /
            (q.map (algebraMap ℝ ℂ)).eval (w R))).im ≤ 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have heq : (((R : ℂ) ^ d)⁻¹ *
            ((p.map (algebraMap ℝ ℂ)).eval (w R) / (q.map (algebraMap ℝ ℂ)).eval (w R))).im =
            (R ^ d)⁻¹ *
              ((p.map (algebraMap ℝ ℂ)).eval (w R) / (q.map (algebraMap ℝ ℂ)).eval (w R)).im := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg hR.le _))
          (hherg (w R) (hw_im R hR))
      have hlim := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hF_tend) hF_im_le
      have hu_pow : u ^ d = Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I) := by
        dsimp only [u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hu_pow, Complex.mul_im, Complex.exp_ofReal_mul_I_im] at hlim
      simpa using hlim
    by_cases hd2 : 2 ≤ d
    · have h1 := hinf_lim (Real.pi / (2 * (d : ℝ))) (by positivity) (by
        have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      have h2 := hinf_lim (3 * Real.pi / (2 * (d : ℝ))) (by positivity) (by
        have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      have hdR_ne : (d : ℝ) ≠ 0 := by positivity
      rw [show (d : ℝ) * (Real.pi / (2 * (d : ℝ))) = Real.pi / 2 by field_simp [hdR_ne],
        Real.sin_pi_div_two, mul_one] at h1
      rw [show (d : ℝ) * (3 * Real.pi / (2 * (d : ℝ))) = Real.pi / 2 + Real.pi by
        field_simp [hdR_ne]; ring, Real.sin_add_pi, Real.sin_pi_div_two] at h2
      exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne (by linarith)
    · have hd1 : d = 1 := by omega
      have hle0 : g.leadingCoeff ≤ 0 := by
        have h1 := hinf_lim (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
        rw [hd1, Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one] at h1
        exact h1
      -- On the positive real axis `t → +∞`, `p(t)/q(t) ≥ 0` forces `g.leadingCoeff ≥ 0`.
      have hge0 : 0 ≤ g.leadingCoeff := by
        have hreal : ∀ t : ℝ, 0 ≤ t → p.eval t / q.eval t =
            g.eval t + ∑ μ ∈ S, c μ 1 / (t - μ) := fun t ht ↦ by
          have hw : ∀ μ ∈ S, (t : ℂ) ≠ (μ : ℂ) := fun μ hμ hEq ↦ by
            have hμ_neg : μ < 0 := hroots_neg μ (Multiset.mem_toFinset.mp hμ)
            have htμ : t = μ := Complex.ofReal_injective hEq
            linarith
          have hC := hf_simple (t : ℂ) hw
          have hlhs : ((p.eval t / q.eval t : ℝ) : ℂ) =
              (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) / (q.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
            rw [Complex.ofReal_div, eval_map_ofReal, eval_map_ofReal]
          have hrhs : ((g.eval t + ∑ μ ∈ S, c μ 1 / (t - μ) : ℝ) : ℂ) =
              (g.map (algebraMap ℝ ℂ)).eval (t : ℂ) +
                ∑ μ ∈ S, (c μ 1 : ℂ) / ((t : ℂ) - (μ : ℂ)) := by
            rw [Complex.ofReal_add, eval_map_ofReal, Complex.ofReal_sum]
            congr 1; refine Finset.sum_congr rfl fun μ _ ↦ by simp
          exact Complex.ofReal_injective (by rw [hlhs, hC, hrhs])
        have hg_lin : ∀ t : ℝ, g.eval t = g.coeff 0 + g.leadingCoeff * t := fun t ↦ by
          rw [Polynomial.eval_eq_sum_range, show g.natDegree = 1 from hd1, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp [Polynomial.leadingCoeff, show g.natDegree = 1 from hd1]
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (p.eval t / q.eval t)) atTop
            (𝓝 g.leadingCoeff) := by
          have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * g.eval t) atTop (𝓝 g.leadingCoeff) := by
            have hrew : ∀ᶠ t : ℝ in atTop,
                t⁻¹ * g.eval t = t⁻¹ * g.coeff 0 + g.leadingCoeff := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              rw [hg_lin t]; field_simp [ht.ne']
            have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * g.coeff 0 + g.leadingCoeff) atTop
                (𝓝 g.leadingCoeff) := by
              simpa using (tendsto_inv_atTop_zero.mul_const (g.coeff 0)).add tendsto_const_nhds
            exact hlim.congr' (hrew.mono fun _ h ↦ h.symm)
          have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ * ∑ μ ∈ S, c μ 1 / (t - μ)) atTop (𝓝 0) := by
            have hterm : ∀ μ ∈ S, Tendsto (fun t : ℝ ↦ t⁻¹ * (c μ 1 / (t - μ))) atTop (𝓝 0) :=
              fun μ _ ↦ by
                have hinv : Tendsto (fun t : ℝ ↦ (t - μ)⁻¹) atTop (𝓝 0) :=
                  tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
                simpa [div_eq_mul_inv] using
                  tendsto_inv_atTop_zero.mul (tendsto_const_nhds.mul hinv)
            simpa [Finset.mul_sum] using tendsto_finsetSum S hterm
          refine (by simpa using h1.add h2 :
            Tendsto (fun t : ℝ ↦ t⁻¹ * g.eval t + t⁻¹ * ∑ μ ∈ S, c μ 1 / (t - μ)) atTop _).congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [hreal t ht, mul_add]
        exact ge_of_tendsto htend (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (inv_nonneg.mpr ht) (hnonneg t ht))
      exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne (le_antisymm hle0 hge0)
  -- Assemble the real simple-pole formula.
  refine ⟨g.coeff 0, fun μ ↦ c μ 1, fun μ hμ ↦ (hpole μ hμ).2, fun t ht ↦ ?_⟩
  have hw : ∀ μ ∈ S, (t : ℂ) ≠ (μ : ℂ) := fun μ hμ hEq ↦ by
    linarith [hroots_neg μ (Multiset.mem_toFinset.mp hμ), Complex.ofReal_injective hEq]
  have hC := hf_simple (t : ℂ) hw
  have hg_const : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  rw [hg_const, Polynomial.map_C, Polynomial.eval_C, Complex.coe_algebraMap] at hC
  have hlhs : ((p.eval t / q.eval t : ℝ) : ℂ) =
      (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) / (q.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
    rw [Complex.ofReal_div, eval_map_ofReal, eval_map_ofReal]
  have hrhs : ((g.coeff 0 + ∑ μ ∈ S, c μ 1 / (t - μ) : ℝ) : ℂ) =
      (g.coeff 0 : ℂ) + ∑ μ ∈ S, (c μ 1 : ℂ) / ((t : ℂ) - (μ : ℂ)) := by
    simp
  exact Complex.ofReal_injective (by rw [hlhs, hC, hrhs])

/-- Nonnegativity of `upperBarrier P i z` when `P` is real-stable and `z` is above the roots of
`P`. -/
theorem upperBarrier_nonneg {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) {z : Fin m → ℝ} (hz : IsAboveRoots P z) (i : Fin m) :
    0 ≤ upperBarrier P i z := by
  let q : Polynomial ℝ := linePolyReal P i z
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 : q.eval (z i) = 0 := by simp [h0]
    rw [linePolyReal_eval, Function.update_eq_self] at h1
    exact hz z (fun _ ↦ le_rfl) h1
  have hq_splits : q.Splits := isRealStable_linePolyReal_splits hP i z hq_ne
  have hroots_lt : ∀ r ∈ q.roots, r < z i := fun r hr ↦ by
    by_contra hge; push Not at hge
    have h0 : q.eval r = 0 := (Polynomial.mem_roots hq_ne).mp hr
    rw [linePolyReal_eval] at h0
    refine hz (Function.update z i r) (fun k ↦ ?_) h0
    by_cases hik : k = i
    · subst hik; simpa using hge
    · simp [Function.update_of_ne hik]
  have hq_eval_ne : q.eval (z i) ≠ 0 := by
    rw [linePolyReal_eval, Function.update_eq_self]; exact hz z (fun _ ↦ le_rfl)
  have hbar : upperBarrier P i z = q.derivative.eval (z i) / q.eval (z i) := by
    dsimp only [upperBarrier, q]
    rw [linePolyReal_derivative, linePolyReal_eval, linePolyReal_eval, Function.update_eq_self]
  rw [hbar]
  have hC := logDeriv_eq_sum_inv_roots (q := q.map (algebraMap ℝ ℂ)) (w := (z i : ℂ))
    (fun h0 ↦ hq_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa using h0)))
    (by rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hq_eval_ne)
  rw [hq_splits.roots_map_of_injective Complex.ofReal_injective, Multiset.map_map] at hC
  have hreal_eq : q.derivative.eval (z i) / q.eval (z i) =
      (q.roots.map fun r ↦ (z i - r)⁻¹).sum := by
    apply Complex.ofReal_injective
    have hlhs : ((q.derivative.eval (z i) / q.eval (z i) : ℝ) : ℂ) =
        (q.map (algebraMap ℝ ℂ)).derivative.eval (z i : ℂ) /
          (q.map (algebraMap ℝ ℂ)).eval (z i : ℂ) := by
      rw [Polynomial.derivative_map, Complex.ofReal_div, eval_map_ofReal, eval_map_ofReal]
    rw [hlhs, hC, complex_ofReal_multiset_sum, Multiset.map_map]
    congr 1; ext r; simp
  rw [hreal_eq]
  have haux : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 ≤ x) → 0 ≤ s.sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs; rw [Multiset.sum_cons]
      linarith [hs a (Multiset.mem_cons_self a s), ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
  refine haux _ fun x hx ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact inv_nonneg.mpr (sub_nonneg.mpr (hroots_lt r hr).le)

/-- Herglotz representation of the univariate barrier `t ↦ Φ_P^i(z + t e_j)` for `t ≥ 0`:
there exist `b₀ : ℝ` and a finset `S` of negative poles with nonnegative weights `a μ ≥ 0`
representing `upperBarrier P i (Function.update z j (z j + t))`. -/
theorem exists_upperBarrier_herglotz {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) {z : Fin m → ℝ} (hz : IsAboveRoots P z) (i j : Fin m) :
    ∃ (b₀ : ℝ) (S : Finset ℝ) (a : ℝ → ℝ),
      (∀ μ ∈ S, μ < 0 ∧ 0 ≤ a μ) ∧
      ∀ t : ℝ, 0 ≤ t →
        upperBarrier P i (Function.update z j (z j + t)) =
          b₀ + ∑ μ ∈ S, a μ / (t - μ) := by
  let q₀ : Polynomial ℝ := linePolyReal P j z
  let p₀ : Polynomial ℝ := linePolyReal (MvPolynomial.pderiv i P) j z
  let q : Polynomial ℝ := q₀.comp (Polynomial.X + Polynomial.C (z j))
  let p : Polynomial ℝ := p₀.comp (Polynomial.X + Polynomial.C (z j))
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update z j (z j + t)) P :=
    fun t ↦ by simp [q, q₀, Polynomial.eval_comp, linePolyReal_eval, add_comm]
  have hp_eval : ∀ t : ℝ, p.eval t =
      MvPolynomial.eval (Function.update z j (z j + t)) (MvPolynomial.pderiv i P) :=
    fun t ↦ by simp [p, p₀, Polynomial.eval_comp, linePolyReal_eval, add_comm]
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by
    have h1 : q₀.eval (z j) = 0 := by simp [h0]
    rw [linePolyReal_eval, Function.update_eq_self] at h1
    exact hz z (fun _ ↦ le_rfl) h1
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 := hq_eval 0
    rw [h0, Polynomial.eval_zero, add_zero, Function.update_eq_self] at h1
    exact hz z (fun _ ↦ le_rfl) h1.symm
  have hq₀_splits : q₀.Splits := isRealStable_linePolyReal_splits hP j z hq₀_ne
  have hq_splits : q.Splits := by
    rw [splits_real_iff_forall_complex_im_zero hq_ne]
    intro w hw
    have hw' : (q₀.map (algebraMap ℝ ℂ)).eval (w + (z j : ℂ)) = 0 := by
      simpa [q, Polynomial.map_comp, Polynomial.eval_comp] using hw
    have him := (splits_real_iff_forall_complex_im_zero hq₀_ne).mp hq₀_splits (w + (z j : ℂ)) hw'
    simpa using him
  have hroots_neg : ∀ μ ∈ q.roots, μ < 0 := fun μ hμ ↦ by
    by_contra hge; push Not at hge
    have h0 : q.eval μ = 0 := (Polynomial.mem_roots hq_ne).mp hμ
    rw [hq_eval μ] at h0
    refine hz (Function.update z j (z j + μ)) (fun k ↦ ?_) h0
    by_cases hkj : k = j
    · subst hkj; simp [hge]
    · simp [Function.update_of_ne hkj]
  have hherg : ∀ w : ℂ, 0 < w.im →
      ((p.map (algebraMap ℝ ℂ)).eval w / (q.map (algebraMap ℝ ℂ)).eval w).im ≤ 0 := by
    intro w hw
    let z' : Fin m → ℂ := Function.update (fun k ↦ (z k : ℂ)) j (w + (z j : ℂ))
    have hq_w : (q.map (algebraMap ℝ ℂ)).eval w = MvPolynomial.eval₂ (algebraMap ℝ ℂ) z' P := by
      simp only [q, q₀, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        linePolyReal_map_complex, linePoly_eval, Complex.coe_algebraMap]
      rfl
    have hp_w : (p.map (algebraMap ℝ ℂ)).eval w =
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) z' (MvPolynomial.pderiv i P) := by
      simp only [p, p₀, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        linePolyReal_map_complex, linePoly_eval, Complex.coe_algebraMap]
      rfl
    rw [hp_w, hq_w]
    let rPoly : Polynomial ℂ := linePoly P i z'
    have hr_eval : rPoly.eval (z' i) = MvPolynomial.eval₂ (algebraMap ℝ ℂ) z' P := by
      rw [linePoly_eval, Function.update_eq_self]
    have hr_deriv : rPoly.derivative.eval (z' i) =
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) z' (MvPolynomial.pderiv i P) := by
      rw [linePoly_derivative, linePoly_eval, Function.update_eq_self]
    rw [← hr_deriv, ← hr_eval]
    by_cases hij : i = j
    · subst hij
      have hqC_ne : linePoly P i (fun k ↦ (z k : ℂ)) ≠ 0 := by
        rw [← linePolyReal_map_complex]
        intro h0
        exact hq₀_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (by simpa using h0))
      have hr_eq : rPoly = linePoly P i (fun k ↦ (z k : ℂ)) := by
        have : ∀ u : ℂ, rPoly.eval u = (linePoly P i (fun k ↦ (z k : ℂ))).eval u := fun u ↦ by
          simp [rPoly, linePoly_eval, z']
        exact Polynomial.funext this
      have hroots_im : ∀ r ∈ rPoly.roots, r.im ≤ 0 := fun r hr ↦ by
        by_contra hpos; push Not at hpos
        have h0 : rPoly.eval r = 0 := (Polynomial.mem_roots (hr_eq ▸ hqC_ne)).mp hr
        rw [hr_eq] at h0
        exact linePoly_eval_ne_zero_of_im_nonneg hP i (fun k ↦ (z k : ℂ)) (fun _ _ ↦ by simp)
          hqC_ne hpos h0
      have hzi_im : 0 < (z' i).im := by simp [z', hw]
      exact (im_logDeriv_nonpos_of_roots_im_nonpos (hr_eq ▸ hqC_ne) hroots_im hzi_im).2.1
    · have hz'_nonneg : ∀ k, k ≠ i → 0 ≤ (z' k).im := fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [z', hw.le]
        · simp [z', Function.update_of_ne hkj]
      have hzi_real : (z' i).im = 0 := by simp [z', Function.update_of_ne hij]
      have hr_ne : rPoly ≠ 0 := fun h0 ↦ by
        have h1 : (q.map (algebraMap ℝ ℂ)).eval w = 0 := by
          rw [hq_w, ← hr_eval, h0, Polynomial.eval_zero]
        have hw0 := (splits_real_iff_forall_complex_im_zero hq_ne).mp hq_splits w h1
        linarith
      have hroots_im : ∀ r ∈ rPoly.roots, r.im ≤ 0 := fun r hr ↦ by
        by_contra hpos; push Not at hpos
        exact linePoly_eval_ne_zero_of_im_nonneg hP i z' hz'_nonneg hr_ne hpos
          ((Polynomial.mem_roots hr_ne).mp hr)
      have hr_eval_ne : rPoly.eval (z' i) ≠ 0 := by
        rw [hr_eval, ← hq_w]
        intro h0
        have hw0 := (splits_real_iff_forall_complex_im_zero hq_ne).mp hq_splits w h0
        linarith
      rw [logDeriv_eq_sum_inv_roots hr_ne hr_eval_ne, complex_im_multiset_sum]
      have haux : ∀ s : Multiset ℝ, (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 := fun s ↦ by
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs; rw [Multiset.sum_cons]
          linarith [hs a (Multiset.mem_cons_self a s),
            ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
      have hle := haux ((rPoly.roots.map fun r ↦ (z' i - r)⁻¹).map Complex.im) fun x hx ↦ by
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hζ
        rw [Complex.inv_im, Complex.sub_im, hzi_real, zero_sub, neg_neg]
        exact div_nonpos_of_nonpos_of_nonneg (hroots_im r hr) (Complex.normSq_nonneg _)
      exact hle
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t / q.eval t := fun t ht ↦ by
    rw [hp_eval t, hq_eval t]
    exact upperBarrier_nonneg hP (fun y hy ↦ hz y fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; have := hy k; simp at this; linarith
      · have := hy k; simpa [Function.update_of_ne hkj] using this) i
  obtain ⟨b₀, a, ha, hrep⟩ := herglotz_partial_fraction hq_ne hq_splits hroots_neg hherg hnonneg
  refine ⟨b₀, q.roots.toFinset, a, fun μ hμ ↦ ⟨hroots_neg μ (Multiset.mem_toFinset.mp hμ), ha μ hμ⟩,
    fun t ht ↦ ?_⟩
  rw [upperBarrier, ← hp_eval t, ← hq_eval t, hrep t ht]

/-- Monotonicity of `upperBarrier P i` along every coordinate: `z ≤ y → Φ_P^i(y) ≤ Φ_P^i(z)`. -/
theorem upperBarrier_anti {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) {z y : Fin m → ℝ} (hz : IsAboveRoots P z) (hzy : ∀ k, z k ≤ y k)
    (i : Fin m) :
    upperBarrier P i y ≤ upperBarrier P i z := by
  have hstep : ∀ (w : Fin m → ℝ) (j : Fin m) (t : ℝ), IsAboveRoots P w → 0 ≤ t →
      upperBarrier P i (Function.update w j (w j + t)) ≤ upperBarrier P i w := by
    intro w j t hw ht
    obtain ⟨b₀, S, a, hS, hrep⟩ := exists_upperBarrier_herglotz hP hw i j
    have h0 := hrep 0 le_rfl
    rw [add_zero, Function.update_eq_self] at h0
    rw [hrep t ht, h0]
    refine add_le_add le_rfl (Finset.sum_le_sum fun μ hμ ↦ ?_)
    obtain ⟨hμ_neg, ha_nn⟩ := hS μ hμ
    have hpos0 : 0 < 0 - μ := by linarith
    exact div_le_div_of_nonneg_left ha_nn hpos0 (by linarith)
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      let w : Fin m → ℝ := fun r ↦ if r.1 < k then y r else z r
      IsAboveRoots P w ∧ upperBarrier P i w ≤ upperBarrier P i z := by
    intro k
    induction k with
    | zero =>
      intro _
      have hw : (fun r : Fin m ↦ if r.1 < 0 then y r else z r) = z := by ext r; simp
      exact ⟨hw ▸ hz, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hwk, hle⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin m := ⟨k, hk⟩
      let wk : Fin m → ℝ := fun r ↦ if r.1 < k then y r else z r
      have hupd : (fun r : Fin m ↦ if r.1 < k + 1 then y r else z r) =
          Function.update wk j (wk j + (y j - z j)) := by
        ext r
        by_cases hrj : r = j
        · subst hrj; simp [wk, j]
        · rw [Function.update_of_ne hrj]
          have hne : r.1 ≠ k := fun h ↦ hrj (Fin.ext h)
          have hiff : r.1 < k + 1 ↔ r.1 < k := by omega
          simp [wk, hiff]
      rw [hupd]
      refine ⟨fun u hu ↦ hwk u fun r ↦ ?_,
        (hstep wk j (y j - z j) hwk (sub_nonneg.mpr (hzy j))).trans hle⟩
      by_cases hrj : r = j
      · subst hrj; have := hu j; simp only [Function.update_self] at this
        linarith [hzy j]
      · simpa [Function.update_of_ne hrj] using hu r
  have hm := hind m le_rfl
  have heq : (fun r : Fin m ↦ if r.1 < m then y r else z r) = y := by ext r; simp [r.2]
  simpa only [heq] using hm.2

/-- **Discrete multivariate barrier-shift theorem**: if `P` is
real-stable, `z` is above the roots of `P`, `δ > 0`, and `Φ_P^j(z) + δ⁻¹ ≤ 1`, then
`z + δ e_j` is above the roots of `(1 - ∂_j) P` and `Φ_{(1 - ∂_j) P}^i(z + δ e_j) ≤ Φ_P^i(z)` for
every coordinate `i`. -/
theorem isAboveRoots_and_upperBarrier_step {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP : IsRealStable P) {z : Fin m → ℝ} (hz : IsAboveRoots P z) (j : Fin m)
    {δ : ℝ} (hδ : 0 < δ) (hcond : upperBarrier P j z + δ⁻¹ ≤ 1) :
    IsRealStable (P - MvPolynomial.pderiv j P) ∧
      IsAboveRoots (P - MvPolynomial.pderiv j P) (Function.update z j (z j + δ)) ∧
      ∀ i : Fin m, upperBarrier (P - MvPolynomial.pderiv j P) i (Function.update z j (z j + δ)) ≤
        upperBarrier P i z := by
  have hP' : IsRealStable (P - MvPolynomial.pderiv j P) := isRealStable_sub_pderiv hP j
  have hbar_lt : upperBarrier P j z < 1 := by linarith [inv_pos.mpr hδ]
  have habove_z : IsAboveRoots (P - MvPolynomial.pderiv j P) z := by
    intro y hy h0
    have hPy : MvPolynomial.eval y P ≠ 0 := hz y hy
    have hbar_y : upperBarrier P j y ≤ upperBarrier P j z := upperBarrier_anti hP hz hy j
    have hsub : MvPolynomial.eval y (P - MvPolynomial.pderiv j P) =
        MvPolynomial.eval y P * (1 - upperBarrier P j y) := by
      rw [map_sub, upperBarrier]; field_simp [hPy]
    rw [hsub] at h0
    exact (mul_ne_zero hPy (by linarith)) h0
  let z' : Fin m → ℝ := Function.update z j (z j + δ)
  have habove_z' : IsAboveRoots (P - MvPolynomial.pderiv j P) z' := by
    intro y hy
    refine habove_z y fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; have := hy k; simp only [z', Function.update_self] at this; linarith
    · simpa [z', Function.update_of_ne hkj] using hy k
  refine ⟨hP', habove_z', fun i ↦ ?_⟩
  obtain ⟨b₀, S, a, hS, hrep⟩ := exists_upperBarrier_herglotz hP hz i j
  have h0 : upperBarrier P i z = b₀ + ∑ μ ∈ S, a μ / (0 - μ) := by
    simpa [Function.update_eq_self] using hrep 0 le_rfl
  have hδ_val : upperBarrier P i z' = b₀ + ∑ μ ∈ S, a μ / (δ - μ) := hrep δ hδ.le
  -- Compute the derivative of `t ↦ upperBarrier P i (Function.update z j (z j + t))` at `t = δ`
  -- in two ways: from the polynomial quotient and from the Herglotz partial-fraction expansion.
  let f₁ : ℝ → ℝ :=
    fun t ↦ MvPolynomial.eval (Function.update z j (z j + t)) (MvPolynomial.pderiv i P)
  let f₂ : ℝ → ℝ := fun t ↦ MvPolynomial.eval (Function.update z j (z j + t)) P
  have hf₁_eq : f₁ = fun t ↦ (linePolyReal (MvPolynomial.pderiv i P) j z).eval (z j + t) := by
    ext t; simp [f₁, linePolyReal_eval]
  have hf₂_eq : f₂ = fun t ↦ (linePolyReal P j z).eval (z j + t) := by
    ext t; simp [f₂, linePolyReal_eval]
  have hf₁_deriv : HasDerivAt f₁
      (MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) δ := by
    rw [hf₁_eq]
    have h1 : HasDerivAt (fun t ↦ (linePolyReal (MvPolynomial.pderiv i P) j z).eval (z j + t))
        ((linePolyReal (MvPolynomial.pderiv i P) j z).derivative.eval (z j + δ) * 1) δ :=
      ((linePolyReal (MvPolynomial.pderiv i P) j z).hasDerivAt (z j + δ)).comp δ
        ((hasDerivAt_id δ).const_add (z j))
    rw [mul_one, linePolyReal_derivative, linePolyReal_eval] at h1
    exact h1
  have hf₂_deriv : HasDerivAt f₂ (MvPolynomial.eval z' (MvPolynomial.pderiv j P)) δ := by
    rw [hf₂_eq]
    have h1 : HasDerivAt (fun t ↦ (linePolyReal P j z).eval (z j + t))
        ((linePolyReal P j z).derivative.eval (z j + δ) * 1) δ :=
      ((linePolyReal P j z).hasDerivAt (z j + δ)).comp δ ((hasDerivAt_id δ).const_add (z j))
    rw [mul_one, linePolyReal_derivative, linePolyReal_eval] at h1
    exact h1
  have hPz'_ne : MvPolynomial.eval z' P ≠ 0 := hz z' fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [z', hδ.le]
    · simp [z', Function.update_of_ne hkj]
  have hquot_deriv : HasDerivAt (fun t ↦ f₁ t / f₂ t)
      ((MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) *
          MvPolynomial.eval z' P -
        MvPolynomial.eval z' (MvPolynomial.pderiv i P) *
          MvPolynomial.eval z' (MvPolynomial.pderiv j P)) /
        (MvPolynomial.eval z' P) ^ 2) δ :=
    hf₁_deriv.div hf₂_deriv hPz'_ne
  have hsum_deriv : HasDerivAt (fun t ↦ b₀ + ∑ μ ∈ S, a μ / (t - μ))
      (-(∑ μ ∈ S, a μ / (δ - μ) ^ 2)) δ := by
    have hterm : ∀ μ ∈ S, HasDerivAt (fun t : ℝ ↦ a μ / (t - μ)) (-(a μ / (δ - μ) ^ 2)) δ := by
      intro μ hμ
      have hne : δ - μ ≠ 0 := by linarith [(hS μ hμ).1]
      have h1 := (hasDerivAt_const δ (a μ)).fun_div ((hasDerivAt_id' δ).sub_const μ) hne
      have hval : (0 * (δ - μ) - a μ * 1) / (δ - μ) ^ 2 = -(a μ / (δ - μ) ^ 2) := by ring
      simpa only [hval] using h1
    have hsum := HasDerivAt.fun_sum hterm
    have htot := (hasDerivAt_const δ b₀).add hsum
    rwa [zero_add, Finset.sum_neg_distrib] at htot
  have heq_nhds : (fun t ↦ f₁ t / f₂ t) =ᶠ[𝓝 δ] (fun t ↦ b₀ + ∑ μ ∈ S, a μ / (t - μ)) := by
    filter_upwards [Ioi_mem_nhds hδ] with t (ht : 0 < t)
    exact hrep t ht.le
  have hderiv_eq : (MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) *
        MvPolynomial.eval z' P -
      MvPolynomial.eval z' (MvPolynomial.pderiv i P) *
        MvPolynomial.eval z' (MvPolynomial.pderiv j P)) / (MvPolynomial.eval z' P) ^ 2 =
      -(∑ μ ∈ S, a μ / (δ - μ) ^ 2) :=
    (hquot_deriv.congr_of_eventuallyEq heq_nhds.symm).unique hsum_deriv
  -- Algebraic identity expressing `upperBarrier (P - ∂_j P) i z'`.
  have hPz'_sub_ne : MvPolynomial.eval z' (P - MvPolynomial.pderiv j P) ≠ 0 :=
    habove_z' z' fun _ ↦ le_rfl
  have h1_sub_bar_pos : 0 < 1 - upperBarrier P j z' := by
    have hle : upperBarrier P j z' ≤ upperBarrier P j z := upperBarrier_anti hP hz (fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [z', hδ.le]
      · simp [z', Function.update_of_ne hkj]) j
    linarith
  have hbar_next : upperBarrier (P - MvPolynomial.pderiv j P) i z' =
      upperBarrier P i z' + (∑ μ ∈ S, a μ / (δ - μ) ^ 2) / (1 - upperBarrier P j z') := by
    have hcomm : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
        MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := MvPolynomial.pderiv_comm i j P
    have hnum : MvPolynomial.eval z' (MvPolynomial.pderiv i (P - MvPolynomial.pderiv j P)) =
        MvPolynomial.eval z' (MvPolynomial.pderiv i P) -
          MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
      rw [map_sub, map_sub, hcomm]
    have hden : MvPolynomial.eval z' (P - MvPolynomial.pderiv j P) =
        MvPolynomial.eval z' P * (1 - upperBarrier P j z') := by
      rw [map_sub, upperBarrier]; field_simp [hPz'_ne]
    rw [upperBarrier, hnum, hden]
    have hneg_sum : ∑ μ ∈ S, a μ / (δ - μ) ^ 2 =
        (MvPolynomial.eval z' (MvPolynomial.pderiv i P) *
            MvPolynomial.eval z' (MvPolynomial.pderiv j P) -
          MvPolynomial.eval z' (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) *
            MvPolynomial.eval z' P) / (MvPolynomial.eval z' P) ^ 2 := by
      rw [← neg_neg (∑ μ ∈ S, a μ / (δ - μ) ^ 2), ← hderiv_eq]; ring
    rw [hneg_sum, upperBarrier, upperBarrier]
    have hsub_ne : MvPolynomial.eval z' P - MvPolynomial.eval z' (MvPolynomial.pderiv j P) ≠ 0 := by
      rw [← map_sub]; exact hPz'_sub_ne
    have h1sub : 1 - MvPolynomial.eval z' (MvPolynomial.pderiv j P) / MvPolynomial.eval z' P ≠ 0 :=
      h1_sub_bar_pos.ne'
    field_simp [hPz'_ne, hsub_ne, h1sub]
    ring
  -- Partial-fraction bound: `δ * ∑ a_μ / (δ - μ)² ≤ upperBarrier P i z - upperBarrier P i z'`.
  have hdiff_ge : δ * ∑ μ ∈ S, a μ / (δ - μ) ^ 2 ≤ upperBarrier P i z - upperBarrier P i z' := by
    rw [h0, hδ_val, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ ↦ ?_
    obtain ⟨hμ_neg, ha_nn⟩ := hS μ hμ
    have hpos0 : 0 < -μ := by linarith
    have hposδ : 0 < δ - μ := by linarith
    have hμ_ne : μ ≠ 0 := hμ_neg.ne
    have hid : a μ / (0 - μ) - a μ / (δ - μ) = δ * (a μ / ((-μ) * (δ - μ))) := by
      rw [zero_sub]; field_simp [hμ_ne, hposδ.ne']; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    refine div_le_div_of_nonneg_left ha_nn (mul_pos hpos0 hposδ) ?_
    nlinarith
  have hden_ge : δ⁻¹ ≤ 1 - upperBarrier P j z' := by
    have hle : upperBarrier P j z' ≤ upperBarrier P j z := upperBarrier_anti hP hz (fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [z', hδ.le]
      · simp [z', Function.update_of_ne hkj]) j
    linarith
  have hquot_le : (∑ μ ∈ S, a μ / (δ - μ) ^ 2) / (1 - upperBarrier P j z') ≤
      upperBarrier P i z - upperBarrier P i z' := by
    have hsum_nn : 0 ≤ ∑ μ ∈ S, a μ / (δ - μ) ^ 2 :=
      Finset.sum_nonneg fun μ hμ ↦ div_nonneg (hS μ hμ).2 (sq_nonneg _)
    calc (∑ μ ∈ S, a μ / (δ - μ) ^ 2) / (1 - upperBarrier P j z')
        ≤ (∑ μ ∈ S, a μ / (δ - μ) ^ 2) / δ⁻¹ :=
          div_le_div_of_nonneg_left hsum_nn (inv_pos.mpr hδ) hden_ge
      _ = δ * ∑ μ ∈ S, a μ / (δ - μ) ^ 2 := by rw [div_inv_eq_mul, mul_comm]
      _ ≤ upperBarrier P i z - upperBarrier P i z' := hdiff_ge
  linarith

end BarrierMethod

end CslibFrontier.Foundations.LinearAlgebra.Matrix
