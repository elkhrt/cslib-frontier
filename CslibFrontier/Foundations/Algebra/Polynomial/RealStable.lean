/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRooted

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Stable Multivariate Polynomials

This module formalizes real-stable multivariate polynomials `P : MvPolynomial σ ℝ` and their
closure properties:

1. **Definition and 1D test** (`IsRealStable`, `lineRestrictMv`,
   `isRealStable_iff_lineRestrictMv`): `P` has no roots in the open upper half-plane `{Im > 0}^σ`
   iff every strictly positive-direction 1D restriction `t ↦ P(a t + b)` (`a_i > 0`) is
   real-rooted.
2. **Nonnegative affine composition & real specialization** (`isRealStable_comp_nonneg_affine`,
   `isRealStable_real_subst`, `isRealStable_eval_partial_real`): via `polynomial_hurwitz`,
   substituting variables by nonnegative affine combinations (including real specializations,
   positive scalings, real shifts, and variable identifications) preserves real-stability whenever
   the resulting polynomial is nonzero.
3. **Differential operators** (`isRealStable_add_mul_pderiv`, `isRealStable_one_sub_mul_sq_pderiv`,
   `isRealStable_pderiv`, `isRealStable_sr_convex_branch`): `1 + α ∂_i`, `1 - c ∂_i²` (`c ≥ 0`),
   and `∂_i` preserve real-stability, as does convex branching of multiaffine real-stable
   polynomials.
-/

namespace CslibFrontier

open scoped BigOperators Topology
open MvPolynomial Filter Set

private theorem exists_eval_ne_zero_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : P ≠ 0) : ∃ u : σ → ℝ, MvPolynomial.eval u P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (MvPolynomial.funext fun u => by simp [h u])

private lemma aeval_complex_eq_eval_of_real {σ : Type*} (u : σ → ℝ)
    (P : MvPolynomial σ ℝ) :
    MvPolynomial.aeval (fun i => (u i : ℂ)) P = ((MvPolynomial.eval u P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma aeval_update_eq_eval_coordPoly {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (z : σ → ℂ) (i : σ) (w : ℂ) :
    MvPolynomial.aeval (Function.update z i w) P =
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) P).eval w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, hp]
    congr 1
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private lemma aeval_pderiv_eq_eval_deriv_coordPoly {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (z : σ → ℂ) (i : σ) (w : ℂ) :
    MvPolynomial.aeval (Function.update z i w) (MvPolynomial.pderiv i P) =
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) P).derivative.eval w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, aeval_X,
      MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hp]
    by_cases hj : j = i
    · subst hj
      simp [aeval_update_eq_eval_coordPoly]
    · simp [hj]

private lemma tendsto_coeff_prod_finset {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → Polynomial ℂ) (G : ι → Polynomial ℂ)
    (hconv : ∀ j ∈ s, ∀ n, Tendsto (fun k => (F j k).coeff n) atTop (𝓝 ((G j).coeff n))) :
    ∀ n, Tendsto (fun k => (∏ j ∈ s, F j k).coeff n) atTop
      (𝓝 ((∏ j ∈ s, G j).coeff n)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n
    simp
  | insert a s ha ih =>
    intro n
    simp only [Finset.prod_insert ha, Polynomial.coeff_mul]
    apply tendsto_finsetSum
    intro p _
    exact (hconv a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun j hj => hconv j (Finset.mem_insert_of_mem hj)) p.2)

private lemma tendsto_coeff_pow {F : ℕ → Polynomial ℂ} {G : Polynomial ℂ}
    (hconv : ∀ n, Tendsto (fun k => (F k).coeff n) atTop (𝓝 (G.coeff n))) (m : ℕ) :
    ∀ n, Tendsto (fun k => ((F k) ^ m).coeff n) atTop (𝓝 ((G ^ m).coeff n)) := by
  induction m with
  | zero =>
    intro n
    simp
  | succ m ih =>
    intro n
    simp only [pow_succ, Polynomial.coeff_mul]
    apply tendsto_finsetSum
    intro p _
    exact (ih p.1).mul (hconv p.2)

private lemma aeval_eq_sum_support {σ : Type*} (P : MvPolynomial σ ℝ) (w : σ → ℂ) :
    MvPolynomial.aeval w P =
      ∑ m ∈ P.support, (P.coeff m : ℂ) * ∏ i ∈ m.support, (w i) ^ (m i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  simp only [map_pow, aeval_X]
  rfl

public section

/-- A multivariate real polynomial `P : MvPolynomial σ ℝ` is real-stable if it has no zeros
in the open upper half-plane `{z : σ → ℂ | ∀ i, 0 < (z i).im}`. -/
@[expose] public def IsRealStable {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z P ≠ 0

theorem IsRealStable.ne_zero {σ : Type*} {P : MvPolynomial σ ℝ} (hP : IsRealStable P) :
    P ≠ 0 := by
  intro h0
  have h := hP (fun _ => Complex.I) (fun _ => by simp)
  rw [h0, map_zero] at h
  exact h rfl

theorem isRealStable_C {σ : Type*} {c : ℝ} (hc : c ≠ 0) :
    IsRealStable (C c : MvPolynomial σ ℝ) := by
  intro z _
  simpa using hc

theorem isRealStable_X {σ : Type*} (i : σ) :
    IsRealStable (X i : MvPolynomial σ ℝ) := by
  intro z hz h0
  simp only [aeval_X] at h0
  have hi := hz i
  rw [h0, Complex.zero_im] at hi
  exact lt_irrefl 0 hi

theorem IsRealStable.mul {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (hQ : IsRealStable Q) : IsRealStable (P * Q) := by
  intro z hz
  rw [map_mul]
  exact mul_ne_zero (hP z hz) (hQ z hz)

theorem IsRealStable.pow {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (n : ℕ) : IsRealStable (P ^ n) := by
  intro z hz
  rw [map_pow]
  exact pow_ne_zero n (hP z hz)

theorem IsRealStable.smul {σ : Type*} {c : ℝ} (hc : c ≠ 0) {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) : IsRealStable (c • P) := by
  rw [smul_eq_C_mul]
  exact (isRealStable_C hc).mul hP

/-- The univariate polynomial restriction `t ↦ P(a t + b)` along line `(a, b)`. -/
public noncomputable def lineRestrictMv {σ : Type*} (P : MvPolynomial σ ℝ)
    (a b : σ → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) P

theorem eval_lineRestrictMv {σ : Type*} (P : MvPolynomial σ ℝ) (a b : σ → ℝ) (t : ℝ) :
    (lineRestrictMv P a b).eval t = MvPolynomial.eval (fun i => a i * t + b i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineRestrictMv]
  | add p q hp hq =>
    simp only [lineRestrictMv, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [lineRestrictMv] at hp ⊢
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    simp

theorem eval_map_lineRestrictMv {σ : Type*} (P : MvPolynomial σ ℝ) (a b : σ → ℝ) (t : ℂ) :
    ((lineRestrictMv P a b).map (algebraMap ℝ ℂ)).eval t =
      MvPolynomial.aeval (fun i => (a i : ℂ) * t + (b i : ℂ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineRestrictMv]
  | add p q hp hq =>
    simp only [lineRestrictMv, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [lineRestrictMv] at hp ⊢
    rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hp,
      map_mul, aeval_X]
    simp

/-- **1D line test for real-stability**: `P` is real-stable iff for every strictly positive
direction `a : σ → ℝ` (`∀ i, 0 < a i`) and basepoint `b : σ → ℝ`, the univariate restriction
`t ↦ P(a t + b)` is real-rooted. -/
theorem isRealStable_iff_lineRestrictMv {σ : Type*} (P : MvPolynomial σ ℝ) :
    IsRealStable P ↔
      ∀ a b : σ → ℝ, (∀ i, 0 < a i) → IsRealRooted (lineRestrictMv P a b) := by
  constructor
  · intro hP a b ha
    have hI : ((lineRestrictMv P a b).map (algebraMap ℝ ℂ)).eval Complex.I ≠ 0 := by
      rw [eval_map_lineRestrictMv]
      apply hP
      intro i
      simpa using ha i
    have hne : lineRestrictMv P a b ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at hI
      exact hI rfl
    refine ⟨hne, (splits_iff_no_upperHalfPlane_root hne).mpr fun t ht => ?_⟩
    rw [eval_map_lineRestrictMv]
    apply hP
    intro i
    have him : ((a i : ℂ) * t + (b i : ℂ)).im = a i * t.im := by simp
    rw [him]
    exact mul_pos (ha i) ht
  · intro h1d z hz
    let a : σ → ℝ := fun i => (z i).im
    let b : σ → ℝ := fun i => (z i).re
    have ha : ∀ i, 0 < a i := fun i => hz i
    obtain ⟨hne, hsp⟩ := h1d a b ha
    have hno := (splits_iff_no_upperHalfPlane_root hne).mp hsp Complex.I (by simp)
    rw [eval_map_lineRestrictMv] at hno
    have hz_eq : (fun i => (a i : ℂ) * Complex.I + (b i : ℂ)) = z := by
      funext i
      exact Complex.ext (by simp [b]) (by simp [a])
    rwa [hz_eq] at hno

/-- A univariate real-rooted polynomial embedded into `MvPolynomial σ ℝ` at variable `i` is
real-stable. -/
theorem isRealStable_of_realRooted {σ : Type*} (i : σ) {p : Polynomial ℝ} (hp : IsRealRooted p) :
    IsRealStable (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) p) := by
  intro z hz
  have hev : ∀ q : Polynomial ℝ, MvPolynomial.aeval z
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) q) =
      (q.map (algebraMap ℝ ℂ)).eval (z i) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 =>
      rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, h1, h2]
    | monomial n a =>
      simp [Polynomial.eval₂RingHom, Polynomial.eval₂_monomial]
  rw [hev p]
  exact (splits_iff_no_upperHalfPlane_root hp.1).mp hp.2 (z i) (hz i)

/-- **Nonnegative affine composition theorem**: if `P : MvPolynomial σ ℝ` is real-stable,
`f i = C (b i) + ∑ j ∈ s i, C (a i j) * X j` has nonnegative linear coefficients `0 ≤ a i j`,
and `Q = MvPolynomial.eval₂Hom C f P` is nonzero, then `Q` is real-stable. -/
theorem isRealStable_comp_nonneg_affine {σ τ : Type*}
    {P : MvPolynomial σ ℝ} (hP : IsRealStable P)
    {b : σ → ℝ} {s : σ → Finset τ} {a : σ → τ → ℝ}
    (ha : ∀ i, ∀ j ∈ s i, 0 ≤ a i j)
    (hQ0 : MvPolynomial.eval₂Hom C
      (fun i => C (b i) + ∑ j ∈ s i, C (a i j) * X j) P ≠ 0) :
    IsRealStable (MvPolynomial.eval₂Hom C
      (fun i => C (b i) + ∑ j ∈ s i, C (a i j) * X j) P) := by
  classical
  let f : σ → MvPolynomial τ ℝ := fun i => C (b i) + ∑ j ∈ s i, C (a i j) * X j
  let Q : MvPolynomial τ ℝ := MvPolynomial.eval₂Hom C f P
  change IsRealStable Q
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_ne_zero hQ0
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      MvPolynomial.aeval (fun j => (u j : ℂ) + (ε : ℂ) * Complex.I) Q ≠ 0 := by
    let mkPoly (R : MvPolynomial τ ℝ) : Polynomial ℂ :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun j => Polynomial.C (u j : ℂ) + Polynomial.X * Polynomial.C Complex.I) R
    have hp_eval : ∀ (R : MvPolynomial τ ℝ) (ζ : ℂ), (mkPoly R).eval ζ =
        MvPolynomial.aeval (fun j => (u j : ℂ) + ζ * Complex.I) R := by
      intro R ζ
      induction R using MvPolynomial.induction_on with
      | C c => simp [mkPoly]
      | add p q h1 h2 =>
        simp only [mkPoly, map_add, Polynomial.eval_add] at h1 h2 ⊢
        rw [h1, h2]
      | mul_X p j h1 =>
        simp only [mkPoly] at h1 ⊢
        rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, aeval_X]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    let p_u : Polynomial ℂ := mkPoly Q
    have hp0 : p_u.eval 0 ≠ 0 := by
      change (mkPoly Q).eval 0 ≠ 0
      rw [hp_eval Q 0]
      have h0eq : (fun j => (u j : ℂ) + 0 * Complex.I) = fun j => (u j : ℂ) := by
        funext j; simp
      rw [h0eq, aeval_complex_eq_eval_of_real]
      exact Complex.ofReal_ne_zero.mpr hu
    have hcont : ContinuousAt (fun t : ℝ => p_u.eval (t : ℂ)) 0 :=
      (p_u.continuous.comp Complex.continuous_ofReal).continuousAt
    have hnb : ∀ᶠ t : ℝ in 𝓝 0, p_u.eval (t : ℂ) ≠ 0 :=
      hcont.eventually (isOpen_ne.mem_nhds hp0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnb
    refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
    rw [← hp_eval Q]
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨ε, hε_pos, hz₁_ne⟩ := hex_eps
  let z₁ : τ → ℂ := fun j => (u j : ℂ) + (ε : ℂ) * Complex.I
  intro z hz
  let V : Finset τ := P.vars.biUnion s
  let w : ℂ → τ → ℂ := fun ζ j => (1 - ζ) * z j + ζ * z₁ j
  let U : Set ℂ := {ζ : ℂ | ∀ j ∈ V, 0 < (w ζ j).im}
  have hU_open : IsOpen U := by
    have hset : U = ⋂ j ∈ V, {ζ : ℂ | 0 < (w ζ j).im} := by
      ext ζ; simp [U]
    rw [hset]
    apply isOpen_biInter_finset
    intro j _
    have hcont : Continuous fun ζ : ℂ => (w ζ j).im :=
      Complex.continuous_im.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    exact isOpen_lt continuous_const hcont
  have h0U : (0 : ℂ) ∈ U := by
    intro j _
    simpa [w] using hz j
  have h1U : (1 : ℂ) ∈ U := by
    intro j _
    simpa [w, z₁] using hε_pos
  let L_k (k : ℕ) (i : σ) : Polynomial ℂ :=
    Polynomial.C ((b i : ℂ) + (((k + 1 : ℕ) : ℂ))⁻¹ * Complex.I) +
      ∑ j ∈ s i, Polynomial.C (a i j : ℂ) *
        ((1 - Polynomial.X) * Polynomial.C (z j) + Polynomial.X * Polynomial.C (z₁ j))
  let L_inf (i : σ) : Polynomial ℂ :=
    Polynomial.C (b i : ℂ) +
      ∑ j ∈ s i, Polynomial.C (a i j : ℂ) *
        ((1 - Polynomial.X) * Polynomial.C (z j) + Polynomial.X * Polynomial.C (z₁ j))
  let G_k (k : ℕ) : Polynomial ℂ :=
    ∑ m ∈ P.support, Polynomial.C (P.coeff m : ℂ) * ∏ i ∈ m.support, (L_k k i) ^ (m i)
  let G_inf : Polynomial ℂ :=
    ∑ m ∈ P.support, Polynomial.C (P.coeff m : ℂ) * ∏ i ∈ m.support, (L_inf i) ^ (m i)
  have hLk_deg : ∀ k i, (L_k k i).natDegree ≤ 1 := by
    intro k i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      change Finset.sup (s i) (fun j =>
        (Polynomial.C (a i j : ℂ) *
          ((1 - Polynomial.X) * Polynomial.C (z j) + Polynomial.X * Polynomial.C (z₁ j))).natDegree)
        ≤ 1
      rw [Finset.sup_le_iff]
      intro j _
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        simpa using this
      · refine Polynomial.natDegree_mul_le.trans ?_
        simp only [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_le
  have hLinf_deg : ∀ i, (L_inf i).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change Finset.sup (s i) (fun j =>
      (Polynomial.C (a i j : ℂ) *
        ((1 - Polynomial.X) * Polynomial.C (z j) + Polynomial.X * Polynomial.C (z₁ j))).natDegree)
      ≤ 1
    rw [Finset.sup_le_iff]
    intro j _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      simpa using this
    · refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_C, add_zero]
      exact Polynomial.natDegree_X_le
  have hGk_deg : ∀ k, (G_k k).natDegree ≤ P.totalDegree := by
    intro k
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change Finset.sup P.support (fun m =>
      (Polynomial.C (P.coeff m : ℂ) * ∏ i ∈ m.support, (L_k k i) ^ (m i)).natDegree) ≤
      P.totalDegree
    rw [Finset.sup_le_iff]
    intro m hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ m.support, ((L_k k i) ^ (m i)).natDegree
        ≤ ∑ i ∈ m.support, m i * (L_k k i).natDegree := by
          apply Finset.sum_le_sum
          intro i _
          exact Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ m.support, m i := by
          apply Finset.sum_le_sum
          intro i _
          exact (Nat.mul_le_mul_left (m i) (hLk_deg k i)).trans (mul_one _).le
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have hGinf_deg : G_inf.natDegree ≤ P.totalDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change Finset.sup P.support (fun m =>
      (Polynomial.C (P.coeff m : ℂ) * ∏ i ∈ m.support, (L_inf i) ^ (m i)).natDegree) ≤
      P.totalDegree
    rw [Finset.sup_le_iff]
    intro m hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ m.support, ((L_inf i) ^ (m i)).natDegree
        ≤ ∑ i ∈ m.support, m i * (L_inf i).natDegree := by
          apply Finset.sum_le_sum
          intro i _
          exact Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ m.support, m i := by
          apply Finset.sum_le_sum
          intro i _
          exact (Nat.mul_le_mul_left (m i) (hLinf_deg i)).trans (mul_one _).le
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have hGk_ne : ∀ k, ∀ ζ ∈ U, (G_k k).eval ζ ≠ 0 := by
    intro k ζ hζ
    let y : σ → ℂ := fun i =>
      if i ∈ P.vars then (L_k k i).eval ζ else Complex.I
    have hy_pos : ∀ i, 0 < (y i).im := by
      intro i
      by_cases hi : i ∈ P.vars
      · simp only [y, hi, ↓reduceIte, L_k, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X]
        have hsum_nn : 0 ≤ ∑ j ∈ s i,
            ((a i j : ℂ) * ((1 - ζ) * z j + ζ * z₁ j)).im := by
          apply Finset.sum_nonneg
          intro j hj
          have him : ((a i j : ℂ) * ((1 - ζ) * z j + ζ * z₁ j)).im =
              a i j * (w ζ j).im := by simp [w]
          rw [him]
          have hjV : j ∈ V := Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
          exact mul_nonneg (ha i j hj) (hζ j hjV).le
        have hpos_k : 0 < (((((k + 1 : ℕ) : ℂ))⁻¹ * Complex.I)).im := by
          have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          have : (((k + 1 : ℕ) : ℂ))⁻¹ * Complex.I =
              (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I := by simp
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
          exact inv_pos.mpr hkpos
        have him_eq : ((b i : ℂ) + (((k + 1 : ℕ) : ℂ))⁻¹ * Complex.I +
            ∑ j ∈ s i, (a i j : ℂ) * ((1 - ζ) * z j + ζ * z₁ j)).im =
            ((((k + 1 : ℕ) : ℂ))⁻¹ * Complex.I).im +
            ∑ j ∈ s i, ((a i j : ℂ) * ((1 - ζ) * z j + ζ * z₁ j)).im := by
          simp [Complex.im_sum]
        rw [him_eq]
        linarith
      · simp [y, hi]
    have hGeval : (G_k k).eval ζ = MvPolynomial.aeval y P := by
      rw [aeval_eq_sum_support]
      simp only [G_k, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_pow]
      apply Finset.sum_congr rfl
      intro m hm
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hiV : i ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
      simp [y, hiV]
    rw [hGeval]
    exact hP y hy_pos
  have hconv : ∀ n ≤ P.totalDegree,
      Tendsto (fun k => (G_k k).coeff n) atTop (𝓝 (G_inf.coeff n)) := by
    intro n _
    simp only [G_k, G_inf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    apply tendsto_finsetSum
    intro m _
    apply Tendsto.const_mul
    apply tendsto_coeff_prod_finset
    intro i _
    apply tendsto_coeff_pow
    intro d
    simp only [L_k, L_inf, Polynomial.coeff_add, Polynomial.coeff_C]
    apply Tendsto.add _ tendsto_const_nhds
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte]
      have h0 : Tendsto (fun k : ℕ => ((((k + 1 : ℕ) : ℂ))⁻¹ : ℂ) * Complex.I)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa using h2.mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add h0
    · simp [hd]
  have hGinf_eval : ∀ ζ : ℂ, G_inf.eval ζ = MvPolynomial.aeval (w ζ) Q := by
    intro ζ
    have hL : ∀ i, (L_inf i).eval ζ = MvPolynomial.aeval (w ζ) (f i) := by
      intro i
      simp only [L_inf, f, w, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        map_add, map_sum, map_mul, aeval_C, aeval_X]
      rfl
    have h1 : G_inf.eval ζ = MvPolynomial.aeval (fun i => MvPolynomial.aeval (w ζ) (f i)) P := by
      rw [aeval_eq_sum_support]
      simp only [G_inf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_pow]
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hL i]
    have h2 : ∀ R : MvPolynomial σ ℝ, MvPolynomial.aeval (w ζ) (MvPolynomial.eval₂Hom C f R) =
        MvPolynomial.aeval (fun i => MvPolynomial.aeval (w ζ) (f i)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂Hom_X', aeval_X, hp]
    exact h1.trans (h2 P).symm
  have hGinf_ne : G_inf ≠ 0 := by
    intro h0
    have h1 := hGinf_eval 1
    rw [h0, Polynomial.eval_zero] at h1
    have hw1 : w 1 = z₁ := by funext j; simp [w]
    rw [hw1] at h1
    exact hz₁_ne h1.symm
  have h0_ne := polynomial_hurwitz hU_open hGk_deg hconv hGinf_deg hGinf_ne hGk_ne 0 h0U
  rw [hGinf_eval 0] at h0_ne
  have hw0 : w 0 = z := by funext j; simp [w]
  rwa [hw0] at h0_ne

/-- Substituting any subset of variables with real constants preserves real-stability, whenever
the resulting polynomial is nonzero. -/
theorem isRealStable_real_subst {σ τ : Type*} {P : MvPolynomial σ ℝ} (hP : IsRealStable P)
    (g : σ → Sum τ ℝ)
    (hQ0 : MvPolynomial.eval₂Hom C
      (fun i => match g i with | .inl j => X j | .inr r => C r) P ≠ 0) :
    IsRealStable
      (MvPolynomial.eval₂Hom C
        (fun i => match g i with | .inl j => X j | .inr r => C r) P) := by
  classical
  let b : σ → ℝ := fun i => match g i with | .inl _ => 0 | .inr r => r
  let s : σ → Finset τ := fun i => match g i with | .inl j => {j} | .inr _ => ∅
  let a : σ → τ → ℝ := fun _ _ => 1
  have hfg : (fun i => C (b i) + ∑ j ∈ s i, C (a i j) * X j) =
      (fun i => match g i with | .inl j => X j | .inr r => C r) := by
    funext i
    cases h : g i <;> simp [b, s, a, h]
  rw [← hfg] at hQ0 ⊢
  exact isRealStable_comp_nonneg_affine hP (fun _ _ _ => zero_le_one) hQ0

/-- Specializing all variables outside a subset `S` to real values preserves real-stability,
whenever the resulting polynomial is nonzero. -/
theorem isRealStable_eval_partial_real {σ : Type*} {P : MvPolynomial σ ℝ} (hP : IsRealStable P)
    (S : Set σ) [DecidablePred (· ∈ S)] (v : σ → ℝ)
    (hQ0 : MvPolynomial.eval₂Hom C (fun i => if i ∈ S then X i else C (v i)) P ≠ 0) :
    IsRealStable (MvPolynomial.eval₂Hom C (fun i => if i ∈ S then X i else C (v i)) P) := by
  classical
  let b : σ → ℝ := fun i => if i ∈ S then 0 else v i
  let s : σ → Finset σ := fun i => if i ∈ S then {i} else ∅
  let a : σ → σ → ℝ := fun _ _ => 1
  have hfg : (fun i => C (b i) + ∑ j ∈ s i, C (a i j) * X j) =
      (fun i => if i ∈ S then X i else C (v i)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [b, s, a, hi]
  rw [← hfg] at hQ0 ⊢
  exact isRealStable_comp_nonneg_affine hP (fun _ _ _ => zero_le_one) hQ0

/-- Restricting a real-stable polynomial to a single variable `i` by fixing all `j ≠ i` to real
values `v j` produces a real-rooted polynomial whenever it is nonzero. -/
theorem isRealStable_univariate_eval {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ ℝ} (hP : IsRealStable P) (v : σ → ℝ) (i : σ)
    (hp0 : MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = i then Polynomial.X else Polynomial.C (v j)) P ≠ 0) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = i then Polynomial.X else Polynomial.C (v j)) P).Splits := by
  let mkPoly (R : MvPolynomial σ ℝ) : Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = i then Polynomial.X else Polynomial.C (v j)) R
  let mkMv (R : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
    MvPolynomial.eval₂Hom C (fun j => if j = i then X i else C (v j)) R
  have hp_eq : ∀ (R : MvPolynomial σ ℝ) (ζ : ℂ), ((mkPoly R).map (algebraMap ℝ ℂ)).eval ζ =
      MvPolynomial.aeval (fun j => if j = i then ζ else (v j : ℂ)) R := by
    intro R ζ
    induction R using MvPolynomial.induction_on with
    | C c => simp [mkPoly]
    | add p₁ p₂ h1 h2 =>
      simp only [mkPoly, map_add, Polynomial.map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p₁ j h1 =>
      simp only [mkPoly] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.eval_mul, h1,
        map_mul, aeval_X]
      by_cases hj : j = i <;> simp [hj]
  have hQ_eval : ∀ (R : MvPolynomial σ ℝ) (z : σ → ℂ), MvPolynomial.aeval z (mkMv R) =
      MvPolynomial.aeval (fun j => if j = i then z i else (v j : ℂ)) R := by
    intro R z
    induction R using MvPolynomial.induction_on with
    | C c => simp [mkMv]
    | add p₁ p₂ h1 h2 =>
      simp only [mkMv, map_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p₁ j h1 =>
      simp only [mkMv] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, h1, map_mul, aeval_X]
      by_cases hj : j = i <;> simp [hj]
  have hQ_real : ∀ (R : MvPolynomial σ ℝ) (t : ℝ),
      MvPolynomial.eval (fun _ => t) (mkMv R) = (mkPoly R).eval t := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c => simp [mkMv, mkPoly]
    | add p₁ p₂ h1 h2 =>
      simp only [mkMv, mkPoly, map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p₁ j h1 =>
      simp only [mkMv, mkPoly] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, h1, map_mul, MvPolynomial.eval₂Hom_X',
        Polynomial.eval_mul]
      by_cases hj : j = i <;> simp [hj]
  let p : Polynomial ℝ := mkPoly P
  let Q : MvPolynomial σ ℝ := mkMv P
  change p.Splits
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hp0
    apply Polynomial.funext
    intro t
    have h1 := congrArg (MvPolynomial.eval (fun _ => t)) h0
    rw [hQ_real P t, map_zero] at h1
    rw [Polynomial.eval_zero]
    exact h1
  have hQ_eq : Q = MvPolynomial.eval₂Hom C
      (fun j => if j ∈ ({i} : Set σ) then X j else C (v j)) P := by
    change mkMv P = _
    dsimp [mkMv]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hQ_st : IsRealStable Q := by
    rw [hQ_eq]
    apply isRealStable_eval_partial_real hP {i} v
    rwa [← hQ_eq]
  rw [splits_iff_no_upperHalfPlane_root hp0]
  intro ζ hζ
  change (p.map (algebraMap ℝ ℂ)).eval ζ ≠ 0
  rw [hp_eq P ζ]
  have h := hQ_st (fun _ => ζ) (fun _ => hζ)
  rwa [hQ_eval P] at h

/-- **Linear differential operator `(1 + α ∂_i)` preserves real-stability** for every `α : ℝ`. -/
theorem isRealStable_add_mul_pderiv {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (i : σ) (α : ℝ) :
    IsRealStable (P + C α * MvPolynomial.pderiv i P) := by
  classical
  by_cases hα : α = 0
  · subst hα; simpa using hP
  intro z hz hev
  let q : Polynomial ℂ := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun j => if j = i then Polynomial.X else Polynomial.C (z j)) P
  have hq_ne0 : q ≠ 0 := by
    intro h0
    have h1 := aeval_update_eq_eval_coordPoly P z i (z i)
    change MvPolynomial.aeval (Function.update z i (z i)) P = q.eval (z i) at h1
    rw [Function.update_eq_self, h0, Polynomial.eval_zero] at h1
    exact hP z hz h1
  have hq_no_uhp : ∀ r ∈ q.roots, r.im ≤ 0 := by
    intro r hr
    by_contra hpos
    push Not at hpos
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hq_ne0).mp hr
    rw [← aeval_update_eq_eval_coordPoly] at hr0
    apply hP (Function.update z i r) _ hr0
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hpos
    · simpa [hj] using hz j
  have hq_sp : q.Splits := IsAlgClosed.splits q
  have hlog : q.derivative.eval (z i) =
      q.eval (z i) * (q.roots.map fun r => (z i - r)⁻¹).sum := by
    have hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, z i - r ≠ 0) →
        (s.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval (z i) =
        (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval (z i) *
          (s.map fun r => (z i - r)⁻¹).sum := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        intro hne
        have ha : z i - a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
        have hs : ∀ r ∈ s, z i - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
          Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [ih hs]
        field_simp [ha]
    have hne : ∀ r ∈ q.roots, z i - r ≠ 0 := fun r hr hsub => by
      have hz_eq : z i = r := sub_eq_zero.mp hsub
      linarith [hz i, hq_no_uhp r hr, congrArg Complex.im hz_eq]
    have h1 : q.derivative.eval (z i) =
        q.leadingCoeff * (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval
          (z i) := by
      conv_lhs => rw [hq_sp.eq_prod_roots]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have h2 : q.eval (z i) =
        q.leadingCoeff * (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval (z i) := by
      conv_lhs => rw [hq_sp.eq_prod_roots]
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [h1, hgen q.roots hne, h2]
    ring
  have hqzi : q.eval (z i) = MvPolynomial.aeval z P := by
    simpa [q] using (aeval_update_eq_eval_coordPoly P z i (z i)).symm
  have hqd_zi : q.derivative.eval (z i) = MvPolynomial.aeval z (MvPolynomial.pderiv i P) := by
    simpa [q] using (aeval_pderiv_eq_eval_deriv_coordPoly P z i (z i)).symm
  simp only [map_add, map_mul, aeval_C] at hev
  rw [← hqzi, ← hqd_zi, hlog] at hev
  have hqz_ne : q.eval (z i) ≠ 0 := by rw [hqzi]; exact hP z hz
  have hfac0 : 1 + (α : ℂ) * (q.roots.map fun r => (z i - r)⁻¹).sum = 0 := by
    have : q.eval (z i) * (1 + (α : ℂ) * (q.roots.map fun r => (z i - r)⁻¹).sum) = 0 := by
      calc q.eval (z i) * (1 + (α : ℂ) * (q.roots.map fun r => (z i - r)⁻¹).sum)
          = q.eval (z i) + (α : ℂ) * (q.eval (z i) * (q.roots.map fun r => (z i - r)⁻¹).sum) := by
            ring
        _ = 0 := hev
    exact (mul_eq_zero.mp this).resolve_left hqz_ne
  by_cases h0 : q.roots = 0
  · simp [h0] at hfac0
  · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero h0
    have hterm_neg : ∀ r ∈ q.roots, ((z i - r)⁻¹).im < 0 := by
      intro r hr
      have him_pos : 0 < (z i - r).im := by
        simp only [Complex.sub_im]
        linarith [hz i, hq_no_uhp r hr]
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos him_pos)
        (Complex.normSq_pos.mpr fun h0' => by rw [h0', Complex.zero_im] at him_pos; linarith)
    have hsum_neg : ((q.roots.map fun r => (z i - r)⁻¹).sum).im < 0 := by
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hr₀
      rw [hrest, Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      have h1 : ((z i - r₀)⁻¹).im < 0 := hterm_neg r₀ hr₀
      have h2 : ((rest.map fun r => (z i - r)⁻¹).sum).im ≤ 0 := by
        have hsub : ∀ r ∈ rest, r ∈ q.roots := fun r hr => by
          rw [hrest]; exact Multiset.mem_cons_of_mem hr
        clear h1 hrest
        induction rest using Multiset.induction with
        | empty => simp
        | cons b rest' ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
          have hb : ((z i - b)⁻¹).im ≤ 0 := (hterm_neg b (hsub b (Multiset.mem_cons_self _ _))).le
          have hr' := ih (fun r hr => hsub r (Multiset.mem_cons_of_mem hr))
          linarith
      linarith
    have him0 := congrArg Complex.im hfac0
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him0
    have : α * ((q.roots.map fun r => (z i - r)⁻¹).sum).im ≠ 0 :=
      mul_ne_zero hα hsum_neg.ne
    exact this him0

/-- **Second-order operator `(1 - c ∂_i²)` preserves real-stability** for every `c ≥ 0`. -/
theorem isRealStable_one_sub_mul_sq_pderiv {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (i : σ) {c : ℝ} (hc : 0 ≤ c) :
    IsRealStable (P - C c * MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
  let s : ℝ := Real.sqrt c
  have hs2 : s * s = c := Real.mul_self_sqrt hc
  have h1 : IsRealStable (P + C s * MvPolynomial.pderiv i P) :=
    isRealStable_add_mul_pderiv hP i s
  have h2 : IsRealStable ((P + C s * MvPolynomial.pderiv i P) +
      C (-s) * MvPolynomial.pderiv i (P + C s * MvPolynomial.pderiv i P)) :=
    isRealStable_add_mul_pderiv h1 i (-s)
  have heq : (P + C s * MvPolynomial.pderiv i P) +
      C (-s) * MvPolynomial.pderiv i (P + C s * MvPolynomial.pderiv i P) =
      P - C c * MvPolynomial.pderiv i (MvPolynomial.pderiv i P) := by
    simp only [map_add, MvPolynomial.pderiv_C_mul]
    calc P + C s * pderiv i P + C (-s) * (pderiv i P + C s * pderiv i (pderiv i P))
        = P - C (s * s) * pderiv i (pderiv i P) := by
          rw [map_neg, C_mul]
          ring
      _ = P - C c * pderiv i (pderiv i P) := by rw [hs2]
  rwa [← heq]

/-- **Partial differentiation preserves real-stability**, whenever `∂_i P ≠ 0`. -/
theorem isRealStable_pderiv {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (i : σ) (hd0 : MvPolynomial.pderiv i P ≠ 0) :
    IsRealStable (MvPolynomial.pderiv i P) := by
  classical
  let Q : MvPolynomial σ ℝ := MvPolynomial.pderiv i P
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_ne_zero hd0
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      MvPolynomial.aeval (fun j => (u j : ℂ) + (ε : ℂ) * Complex.I) Q ≠ 0 := by
    let mkPoly (R : MvPolynomial σ ℝ) : Polynomial ℂ :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun j => Polynomial.C (u j : ℂ) + Polynomial.X * Polynomial.C Complex.I) R
    have hp_eval : ∀ R (ζ : ℂ), (mkPoly R).eval ζ =
        MvPolynomial.aeval (fun j => (u j : ℂ) + ζ * Complex.I) R := by
      intro R ζ
      induction R using MvPolynomial.induction_on with
      | C c => simp [mkPoly]
      | add p q h1 h2 =>
        simp only [mkPoly, map_add, Polynomial.eval_add] at h1 h2 ⊢
        rw [h1, h2]
      | mul_X p j h1 =>
        simp only [mkPoly] at h1 ⊢
        rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, aeval_X]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hp0 : (mkPoly Q).eval 0 ≠ 0 := by
      rw [hp_eval Q 0]
      have h0eq : (fun j => (u j : ℂ) + 0 * Complex.I) = fun j => (u j : ℂ) := by
        funext j; simp
      rw [h0eq, aeval_complex_eq_eval_of_real]
      exact Complex.ofReal_ne_zero.mpr hu
    have hcont : ContinuousAt (fun t : ℝ => (mkPoly Q).eval (t : ℂ)) 0 :=
      ((mkPoly Q).continuous.comp Complex.continuous_ofReal).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (isOpen_ne.mem_nhds hp0))
    refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
    rw [← hp_eval Q]
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨ε, hε_pos, hz₁_ne⟩ := hex_eps
  let z₁ : σ → ℂ := fun j => (u j : ℂ) + (ε : ℂ) * Complex.I
  intro z hz
  let w : ℂ → σ → ℂ := fun ζ j => (1 - ζ) * z j + ζ * z₁ j
  let V : Finset σ := P.vars ∪ Q.vars
  let U : Set ℂ := {ζ : ℂ | ∀ j ∈ V, 0 < (w ζ j).im}
  have hU_open : IsOpen U := by
    have hset : U = ⋂ j ∈ V, {ζ : ℂ | 0 < (w ζ j).im} := by ext ζ; simp [U]
    rw [hset]
    apply isOpen_biInter_finset
    intro j _
    exact isOpen_lt continuous_const (Complex.continuous_im.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)))
  have h0U : (0 : ℂ) ∈ U := fun j _ => by simpa [w] using hz j
  have h1U : (1 : ℂ) ∈ U := fun j _ => by simpa [w, z₁] using hε_pos
  let lin (j : σ) : Polynomial ℂ :=
    (1 - Polynomial.X) * Polynomial.C (z j) + Polynomial.X * Polynomial.C (z₁ j)
  let G_P : Polynomial ℂ := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ)) lin P
  let G_Q : Polynomial ℂ := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ)) lin Q
  let G_k (k : ℕ) : Polynomial ℂ := Polynomial.C (((k + 1 : ℕ) : ℂ)⁻¹) * G_P + G_Q
  let D := max P.totalDegree Q.totalDegree
  have hlin_deg : ∀ j, (lin j).natDegree ≤ 1 := fun j => by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      simpa using (Polynomial.natDegree_sub_le (1 : Polynomial ℂ) Polynomial.X).trans
        (max_le (by simp) Polynomial.natDegree_X_le)
    · refine Polynomial.natDegree_mul_le.trans ?_
      simp
  have hdeg_eval : ∀ R : MvPolynomial σ ℝ,
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ)) lin R).natDegree ≤
        R.totalDegree := by
    intro R
    have heq : MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ)) lin R =
        ∑ m ∈ R.support, Polynomial.C (R.coeff m : ℂ) * ∏ j ∈ m.support, (lin j) ^ (m j) := by
      conv_lhs => rw [R.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Finsupp.prod, map_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp
    rw [heq]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change Finset.sup R.support (fun m =>
      (Polynomial.C (R.coeff m : ℂ) * ∏ j ∈ m.support, (lin j) ^ (m j)).natDegree) ≤ R.totalDegree
    rw [Finset.sup_le_iff]
    intro m hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ m.support, ((lin j) ^ (m j)).natDegree
        ≤ ∑ j ∈ m.support, m j * (lin j).natDegree :=
          Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ j ∈ m.support, m j :=
          Finset.sum_le_sum fun j _ =>
            (Nat.mul_le_mul_left (m j) (hlin_deg j)).trans (mul_one _).le
      _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hm
  have hGk_deg : ∀ k, (G_k k).natDegree ≤ D := fun k => by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ ((hdeg_eval Q).trans (le_max_right _ _)))
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hdeg_eval P).trans (le_max_left _ _))
  have hGQ_deg : G_Q.natDegree ≤ D := (hdeg_eval Q).trans (le_max_right _ _)
  have hconv : ∀ d ≤ D, Tendsto (fun k => (G_k k).coeff d) atTop (𝓝 (G_Q.coeff d)) := by
    intro d _
    simp only [G_k, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun k : ℕ => ((((k + 1 : ℕ) : ℂ))⁻¹ * G_P.coeff d)) atTop (𝓝 0) := by
      have hc : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa using hc.mul tendsto_const_nhds
    simpa using h2.add tendsto_const_nhds
  have hGeval : ∀ (R : MvPolynomial σ ℝ) (ζ : ℂ),
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ)) lin R).eval ζ =
        MvPolynomial.aeval (w ζ) R := by
    intro R ζ
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q h1 h2 =>
      simp only [map_add, Polynomial.eval_add]
      rw [h1, h2]
    | mul_X p j h1 =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, map_mul, aeval_X, h1]
      simp only [lin, w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  have hGk_ne : ∀ k, ∀ ζ ∈ U, (G_k k).eval ζ ≠ 0 := by
    intro k ζ hζ
    have hst := (isRealStable_add_mul_pderiv hP i ((k + 1 : ℕ) : ℝ)).smul
      (inv_ne_zero (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0))
    have heqR : ((k + 1 : ℕ) : ℝ)⁻¹ • (P + C ((k + 1 : ℕ) : ℝ) * Q) =
        C (((k + 1 : ℕ) : ℝ)⁻¹) * P + Q := by
      rw [smul_eq_C_mul, mul_add, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), C_1, one_mul]
    rw [heqR] at hst
    let w' : σ → ℂ := fun j => if j ∈ V then w ζ j else Complex.I
    have hw'_pos : ∀ j, 0 < (w' j).im := fun j => by
      by_cases hj : j ∈ V
      · simp [w', hj, hζ j hj]
      · simp [w', hj]
    have hst_val := hst w' hw'_pos
    have hagree : ∀ (R : MvPolynomial σ ℝ), R.vars ⊆ V →
        MvPolynomial.aeval w' R = MvPolynomial.aeval (w ζ) R := by
      intro R hRV
      rw [aeval_eq_sum_support, aeval_eq_sum_support]
      apply Finset.sum_congr rfl
      intro m hm
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hjV : j ∈ V := hRV ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
      simp [w', hjV]
    simp only [G_k, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hGeval P ζ, hGeval Q ζ, ← hagree P Finset.subset_union_left,
      ← hagree Q Finset.subset_union_right]
    simpa [map_add, map_mul] using hst_val
  have hGQ_ne : G_Q ≠ 0 := by
    intro h0
    have h1 := hGeval Q 1
    change G_Q.eval 1 = MvPolynomial.aeval (w 1) Q at h1
    rw [h0, Polynomial.eval_zero] at h1
    have hw1 : w 1 = z₁ := by funext j; simp [w]
    rw [hw1] at h1
    exact hz₁_ne h1.symm
  have h0_ne := polynomial_hurwitz hU_open hGk_deg hconv hGQ_deg hGQ_ne hGk_ne 0 h0U
  change G_Q.eval 0 ≠ 0 at h0_ne
  rw [hGeval Q 0] at h0_ne
  have hw0 : w 0 = z := by funext j; simp [w]
  rwa [hw0] at h0_ne

/-- Decomposition `P = P|_{X_i = 0} + X_i * ∂_i P` for any polynomial of `degreeOf i P ≤ 1`. -/
theorem eq_subst_zero_add_X_mul_pderiv_of_degreeOf_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ ℝ} (i : σ) (hdeg : P.degreeOf i ≤ 1) :
    P = MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j) P +
      X i * MvPolynomial.pderiv i P := by
  let eval0 : MvPolynomial σ ℝ →+* MvPolynomial σ ℝ :=
    MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j)
  have heval0_C : ∀ a : ℝ, eval0 (C a) = C a := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have heval0_X : ∀ j : σ, eval0 (X j) = if j = i then 0 else X j := fun j =>
    MvPolynomial.eval₂Hom_X' _ _ _
  have heval0_mon : ∀ (n : σ →₀ ℕ) (a : ℝ),
      eval0 (monomial n a) = if n i = 0 then monomial n a else 0 := by
    intro n a
    rw [MvPolynomial.monomial_eq, map_mul, heval0_C, Finsupp.prod, map_prod]
    by_cases hni : n i = 0
    · simp only [hni, ↓reduceIte]
      have hprod : (∏ j ∈ n.support, eval0 (X j ^ n j)) =
          ∏ j ∈ n.support, X j ^ n j := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ i := fun hji => by subst hji; exact Finsupp.mem_support_iff.mp hj hni
        rw [map_pow, heval0_X]
        simp [hne]
      rw [hprod, ← Finsupp.prod, ← MvPolynomial.monomial_eq]
    · simp only [hni, ↓reduceIte]
      have hi_mem : i ∈ n.support := Finsupp.mem_support_iff.mpr hni
      rw [← Finset.mul_prod_erase _ _ hi_mem, map_pow, heval0_X]
      simp [zero_pow hni]
  have hcoeff_eval0 : ∀ (R : MvPolynomial σ ℝ) (m : σ →₀ ℕ),
      (eval0 R).coeff m = if m i = 0 then R.coeff m else 0 := by
    intro R m
    induction R using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      split_ifs <;> simp
    | monomial n a =>
      rw [heval0_mon]
      by_cases hmi : m i = 0
      · simp only [hmi, ↓reduceIte]
        by_cases hni : n i = 0
        · simp [hni]
        · simp only [hni, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
          symm
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hnm
          · subst hnm; exact absurd hmi hni
          · rfl
      · simp only [hmi, ↓reduceIte]
        by_cases hni : n i = 0
        · simp only [hni, ↓reduceIte, MvPolynomial.coeff_monomial]
          split_ifs with hnm
          · subst hnm; exact absurd hni hmi
          · rfl
        · simp [hni]
  have hcoeff_X_mul : ∀ (R : MvPolynomial σ ℝ) (m : σ →₀ ℕ),
      (X i * R).coeff m = if m i = 0 then 0 else R.coeff (m - Finsupp.single i 1) := by
    intro R m
    induction R using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      split_ifs <;> simp
    | monomial n a =>
      have hmul : (X i : MvPolynomial σ ℝ) * monomial n a =
          monomial (n + Finsupp.single i 1) a := by
        rw [X, monomial_mul_monomial, one_mul, add_comm]
      rw [hmul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hmi : m i = 0
      · simp only [hmi, ↓reduceIte]
        split_ifs with heq
        · have h1 := congrArg (fun f : σ →₀ ℕ => f i) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
          omega
        · rfl
      · simp only [hmi, ↓reduceIte]
        have hle1 : 1 ≤ m i := Nat.pos_of_ne_zero hmi
        have hiff : n + Finsupp.single i 1 = m ↔ n = m - Finsupp.single i 1 := by
          constructor
          · intro h; subst h; simp
          · intro h; subst h
            exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle1)
        simp only [hiff]
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hcoeff_eval0, hcoeff_X_mul, MvPolynomial.coeff_pderiv]
  by_cases hmi0 : m i = 0
  · simp [hmi0]
  · simp only [hmi0, ↓reduceIte, zero_add]
    have hle1 : 1 ≤ m i := Nat.pos_of_ne_zero hmi0
    have hsub_add : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hle1)
    rw [hsub_add]
    by_cases hmi1 : m i = 1
    · simp [hmi1]
    · have hge2 : 2 ≤ m i := by omega
      have hm0 : P.coeff m = 0 := by
        by_contra hne
        have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)
        omega
      simp [hm0]

/-- **Convex branching for multiaffine real-stable polynomials** (preserving strongly Rayleigh
generating polynomials along convex combinations of conditional subtrees). -/
theorem isRealStable_sr_convex_branch {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) (i : σ) (hdeg : P.degreeOf i ≤ 1)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hQ0 : C c₀ * MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j) P +
      C c₁ * X i * MvPolynomial.pderiv i P ≠ 0) :
    IsRealStable (C c₀ * MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j) P +
      C c₁ * X i * MvPolynomial.pderiv i P) := by
  let P₀ := MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j) P
  let P₁ := MvPolynomial.pderiv i P
  change IsRealStable (C c₀ * P₀ + C c₁ * X i * P₁)
  rcases eq_or_lt_of_le hc₀ with rfl | hc₀_pos
  · simp only [map_zero, zero_mul, zero_add] at hQ0 ⊢
    have hc₁0 : c₁ ≠ 0 := fun h => by subst h; simp at hQ0
    have hP₁0 : P₁ ≠ 0 := fun h => by apply hQ0; simp [P₁, h]
    rw [mul_assoc]
    exact (isRealStable_C hc₁0).mul ((isRealStable_X i).mul (isRealStable_pderiv hP i hP₁0))
  · rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
    · simp only [map_zero, zero_mul, add_zero] at hQ0 ⊢
      have hP₀0 : P₀ ≠ 0 := fun h => hQ0 (by change C c₀ * P₀ = 0; rw [h, mul_zero])
      have hmatch : (fun j => match (if j = i then Sum.inr (0 : ℝ) else Sum.inl j) with
          | .inl k => X k | .inr r => C r) = (fun j => if j = i then 0 else X j) := by
        funext j; split_ifs <;> simp
      have hst0 := isRealStable_real_subst hP
        (fun j => if j = i then .inr 0 else .inl j) (by rw [hmatch]; exact hP₀0)
      rw [hmatch] at hst0
      exact (isRealStable_C hc₀_pos.ne').mul hst0
    · let g : σ → MvPolynomial σ ℝ := fun j => if j = i then C (c₁ / c₀) * X i else X j
      let eval0 : MvPolynomial σ ℝ →+* MvPolynomial σ ℝ :=
        MvPolynomial.eval₂Hom C (fun j => if j = i then 0 else X j)
      have heval0_C : ∀ a : ℝ, eval0 (C a) = C a := fun a => MvPolynomial.eval₂Hom_C _ _ _
      have heval0_X : ∀ j : σ, eval0 (X j) = if j = i then 0 else X j := fun j =>
        MvPolynomial.eval₂Hom_X' _ _ _
      let evalg : MvPolynomial σ ℝ →+* MvPolynomial σ ℝ := MvPolynomial.eval₂Hom C g
      have hevalg_C : ∀ a : ℝ, evalg (C a) = C a := fun a => MvPolynomial.eval₂Hom_C _ _ _
      have hevalg_X : ∀ j : σ, evalg (X j) = g j := fun j => MvPolynomial.eval₂Hom_X' _ _ _
      have hvars0 : i ∉ P₀.vars := by
        intro hi
        obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
        have hcoeff : P₀.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hzero : P₀.coeff m = 0 := by
          change (eval0 P).coeff m = 0
          conv_lhs => rw [P.as_sum]
          rw [map_sum, MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero
          intro n _
          rw [MvPolynomial.monomial_eq, map_mul, heval0_C, Finsupp.prod, map_prod]
          by_cases hni : n i = 0
          · have hprod : (∏ j ∈ n.support, eval0 (X j ^ n j)) =
                ∏ j ∈ n.support, X j ^ n j := by
              apply Finset.prod_congr rfl
              intro j hj
              have hjne : j ≠ i := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj hni
              rw [map_pow, heval0_X]
              simp [hjne]
            rw [hprod, ← Finsupp.prod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
            split_ifs with hnm
            · subst hnm; exact absurd hni (Finsupp.mem_support_iff.mp hmi)
            · rfl
          · have hni_mem : i ∈ n.support := Finsupp.mem_support_iff.mpr hni
            rw [← Finset.mul_prod_erase _ _ hni_mem, map_pow, heval0_X]
            simp [zero_pow hni]
        exact hcoeff hzero
      have hvars1 : i ∉ P₁.vars := by
        intro hi
        obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
        have hmP : P₁.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        dsimp [P₁] at hmP
        rw [MvPolynomial.coeff_pderiv] at hmP
        have hne0 : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hmP
        have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne0)
        have hmi_pos : 1 ≤ m i :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi))
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have heq_no_var : ∀ R : MvPolynomial σ ℝ, i ∉ R.vars → evalg R = R := by
        intro R hRi
        conv_lhs => rw [R.as_sum]
        rw [map_sum]
        conv_rhs => rw [R.as_sum]
        apply Finset.sum_congr rfl
        intro m hm
        conv_lhs =>
          rw [MvPolynomial.monomial_eq, map_mul, hevalg_C, Finsupp.prod, map_prod]
        conv_rhs => rw [MvPolynomial.monomial_eq, Finsupp.prod]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hjne : j ≠ i := fun hji => by
          subst hji; exact hRi ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
        rw [map_pow, hevalg_X]
        simp [g, hjne]
      have heq : C c₀ * evalg P = C c₀ * P₀ + C c₁ * X i * P₁ := by
        conv_lhs => rw [eq_subst_zero_add_X_mul_pderiv_of_degreeOf_le_one i hdeg]
        rw [map_add, map_mul, heq_no_var P₀ hvars0, heq_no_var P₁ hvars1, hevalg_X]
        simp only [g, ↓reduceIte]
        have hmulc : C c₀ * (C (c₁ / c₀) * X i * P₁) = C c₁ * X i * P₁ := by
          rw [← mul_assoc (C c₀), ← mul_assoc (C c₀), ← C_mul,
            mul_div_cancel₀ _ hc₀_pos.ne']
        rw [mul_add, hmulc]
      have hne_g : MvPolynomial.eval₂Hom C g P ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at heq
        exact hQ0 heq.symm
      let b : σ → ℝ := fun _ => 0
      let s : σ → Finset σ := fun j => {j}
      let a : σ → σ → ℝ := fun j _ => if j = i then c₁ / c₀ else 1
      have ha : ∀ j, ∀ k ∈ s j, 0 ≤ a j k := fun j k _ => by
        dsimp [a]; split_ifs <;> positivity
      have hfg : (fun j => C (b j) + ∑ k ∈ s j, C (a j k) * X k) = g := by
        funext j
        by_cases hj : j = i <;> simp [b, s, a, g, hj]
      have hst_g : IsRealStable (MvPolynomial.eval₂Hom C g P) := by
        rw [← hfg] at hne_g ⊢
        exact isRealStable_comp_nonneg_affine hP ha hne_g
      rw [← heq]
      exact (isRealStable_C hc₀_pos.ne').mul hst_g

end

end CslibFrontier
