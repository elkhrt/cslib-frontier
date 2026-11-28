module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Resultant Variable Elimination and Multivariate Interpolation

This module develops algebraic elimination theory via Sylvester resultants together with dense
multivariate Lagrange interpolation and black-box first-order partial-derivative evaluation over
arbitrary fields.

## Main definitions

* `CslibFrontier.Foundations.Data.MvPolynomial.polyInFirst`: view an `(n + 1)`-variate polynomial
  as a univariate polynomial in its leading coordinate.
* `CslibFrontier.Foundations.Data.MvPolynomial.IsMonicInFirst`: predicate that a polynomial is
  monic in its leading coordinate.
* `CslibFrontier.Foundations.Data.MvPolynomial.elimResultant`: Sylvester resultant
  `Res_{x_0}(f_0, ∑_{i=0}^{m} u_i f_{i+1})` eliminating the first variable from a polynomial system.
* `CslibFrontier.Foundations.Data.MvPolynomial.mvLagrangeInterp`: tensor-product multivariate
  Lagrange interpolation over a product grid `pts^n`.
* `CslibFrontier.Foundations.Data.MvPolynomial.blackBoxPDerivEval`: `(d + 1)`-query black-box
  evaluator for first-order partial derivatives along coordinate lines.

## Main results

* `CslibFrontier.Foundations.Data.MvPolynomial.resultant_map_eq_prod_eval_roots`: for a monic
  polynomial splitting over a field `K` and any `K`-algebra `R`, `Res(p, G) = ∏_{r ∈ roots p} G(r)`.
* `CslibFrontier.Foundations.Data.MvPolynomial.elimination_iff`: over any algebraically closed
  extension `K / F`, when `f_0` is monic in `x_0`, a polynomial system `∀ i, f_i(x) = 0` has a
  solution in `K^{n+1}` if and only if the coefficients of `elimResultant f D` have a common zero
  in `K^n`.
* `CslibFrontier.Foundations.Data.MvPolynomial.totalDegree_coeff_elimResultant_le`: every
  eliminated equation has total degree at most `2 * d ^ 2`.
* `CslibFrontier.Foundations.Data.MvPolynomial.mvLagrangeInterp_eq`: exactness of multivariate
  Lagrange interpolation for polynomials of individual degree at most `d`.
* `CslibFrontier.Foundations.Data.MvPolynomial.blackBoxPDerivEval_eq`: exactness of `(d + 1)`-query
  black-box partial-derivative evaluation.
-/

public section

namespace CslibFrontier.Foundations.Data.MvPolynomial

open Finset _root_.MvPolynomial

section ResultantElimination

/-- For a monic polynomial `p ∈ K[X]` that splits over `K` and any polynomial `G ∈ R[X]` over a
`K`-algebra `R` with `G.natDegree ≤ D`, the Sylvester resultant `Res(p, G, p.natDegree, D)` equals
the product of `G(r)` over the roots `r` of `p`. -/
theorem resultant_map_eq_prod_eval_roots {K R : Type*} [Field K] [CommRing R] [Nontrivial R]
    [Algebra K R] {p : Polynomial K} (hp : p.Monic) (hsplit : p.Splits) {G : Polynomial R} {D : ℕ}
    (hG : G.natDegree ≤ D) :
    Polynomial.resultant (p.map (algebraMap K R)) G p.natDegree D =
      (p.roots.map fun r ↦ G.eval (algebraMap K R r)).prod := by
  have hprod : p = (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    hsplit.eq_prod_roots_of_monic hp
  have hcard : p.roots.card = p.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  have hdeg_prod : ∀ u : Multiset K,
      (u.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree = u.card := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons b v ihv =>
      have hmv : (v.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Monic :=
        Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
      rw [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C b).ne_zero hmv.ne_zero,
        Polynomial.natDegree_X_sub_C, ihv, Multiset.card_cons, add_comm]
  suffices ∀ (s : Multiset K),
      Polynomial.resultant ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map
        (algebraMap K R)) G s.card D =
      (s.map fun r ↦ G.eval (algebraMap K R r)).prod by
    have h := this p.roots
    rw [← hprod, hcard] at h
    exact h
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    have h1 : (Polynomial.X - Polynomial.C (algebraMap K R a)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    have hmonic_t : (t.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
    have hdeg_t : ((t.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map
        (algebraMap K R)).natDegree = t.card := by
      rw [hmonic_t.natDegree_map (algebraMap K R), hdeg_prod t]
    have hmul := Polynomial.resultant_mul_left
      (Polynomial.X - Polynomial.C (algebraMap K R a))
      ((t.map fun r ↦ Polynomial.X - Polynomial.C r).prod.map (algebraMap K R))
      G D hG
    rw [h1, hdeg_t, add_comm 1 t.card] at hmul
    rw [hmul, Polynomial.resultant_X_sub_C_left (r := algebraMap K R a) (hg := hG), ih]

variable {F : Type*} [CommRing F]

/-- View an `(n + 1)`-variate polynomial `f ∈ F[x_0, ..., x_n]` as a univariate polynomial in
`x_0` with coefficients in `F[x_1, ..., x_n]`. -/
noncomputable def polyInFirst {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F) :
    Polynomial (MvPolynomial (Fin n) F) :=
  MvPolynomial.finSuccEquiv F n f

/-- Predicate expressing that `f ∈ F[x_0, ..., x_n]` is monic in `x_0`. -/
def IsMonicInFirst {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F) : Prop :=
  (polyInFirst f).Monic

/-- The generic linear combination `∑_{i=0}^{m} u_i f_{i+1}(x_0, x')` in
`(F[x'][u_0, ..., u_m])[x_0]`. -/
noncomputable def genericLinearComb {n m : ℕ}
    (f : Fin (m + 2) → MvPolynomial (Fin (n + 1)) F) :
    Polynomial (MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin n) F)) :=
  ∑ i : Fin (m + 1),
    (polyInFirst (f i.succ)).map MvPolynomial.C * Polynomial.C (MvPolynomial.X i)

/-- The resultant `Res_{x_0}(f_0, u_0 f_1 + ⋯ + u_m f_{m+1})` of degree parameters `(d₀, D)`. -/
noncomputable def elimResultant {n m : ℕ}
    (f : Fin (m + 2) → MvPolynomial (Fin (n + 1)) F) (D : ℕ) :
    MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin n) F) :=
  Polynomial.resultant ((polyInFirst (f 0)).map MvPolynomial.C)
    (genericLinearComb f) (polyInFirst (f 0)).natDegree D

/-- Evaluating `f ∈ F[x_0, ..., x_n]` at `Fin.cons a c` equals evaluating `(polyInFirst f)`
mapped by `aeval c` at `a`. -/
theorem aeval_fin_cons_eq_eval_map_polyInFirst {K : Type*} [CommRing K] [Algebra F K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) F) (a : K) (c : Fin n → K) :
    MvPolynomial.aeval (Fin.cons a c) f =
      ((polyInFirst f).map (MvPolynomial.aeval c).toRingHom).eval a := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [polyInFirst, finSuccEquiv_apply]
  | add p q hp hq =>
    simp only [polyInFirst, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyInFirst, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [finSuccEquiv_X_zero]
    · intro j
      simp [finSuccEquiv_X_succ]

private theorem natDegree_genericLinearComb_le {n m : ℕ}
    (f : Fin (m + 2) → MvPolynomial (Fin (n + 1)) F) {D : ℕ}
    (hD : ∀ i : Fin (m + 1), (polyInFirst (f i.succ)).natDegree ≤ D) :
    (genericLinearComb f).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦ ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_map_le.trans (hD i)

/-- **Resultant Elimination Theorem**: Let `K` be an algebraically closed extension of `F`, and let
`f_0, ..., f_{m+1} ∈ F[x_0, ..., x_n]` with `f_0` monic in `x_0` and `deg_{x_0}(f_i) ≤ D` for
`i ≥ 1`. Then `∀ i, f_i(x) = 0` has a solution in `K^{n+1}` if and only if the `u`-coefficients of
`Res_{x_0}(f_0, ∑ u_i f_{i+1})` have a common zero in `K^n`. -/
theorem elimination_iff {K : Type*} [Field K] [IsAlgClosed K] [Algebra F K] {n m D : ℕ}
    (f : Fin (m + 2) → MvPolynomial (Fin (n + 1)) F)
    (hmonic : IsMonicInFirst (f 0))
    (hD : ∀ i : Fin (m + 1), (polyInFirst (f i.succ)).natDegree ≤ D) :
    (∃ x : Fin (n + 1) → K, ∀ i : Fin (m + 2), MvPolynomial.aeval x (f i) = 0) ↔
      ∃ c : Fin n → K, ∀ α : Fin (m + 1) →₀ ℕ,
        MvPolynomial.aeval c ((elimResultant f D).coeff α) = 0 := by
  have hiff_c (c : Fin n → K) :
      (∃ a : K, ∀ i : Fin (m + 2), MvPolynomial.aeval (Fin.cons a c) (f i) = 0) ↔
        ∀ α : Fin (m + 1) →₀ ℕ, MvPolynomial.aeval c ((elimResultant f D).coeff α) = 0 := by
    let φ : MvPolynomial (Fin n) F →+* K := (MvPolynomial.aeval c).toRingHom
    let Φ : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin n) F) →+*
        MvPolynomial (Fin (m + 1)) K := MvPolynomial.map φ
    have hcoeff_iff : (∀ α, MvPolynomial.aeval c ((elimResultant f D).coeff α) = 0) ↔
        Φ (elimResultant f D) = 0 := by
      rw [MvPolynomial.ext_iff]
      refine forall_congr' fun α ↦ ?_
      simp [Φ, φ, MvPolynomial.coeff_map]
    rw [hcoeff_iff]
    let p₀ : Polynomial K := (polyInFirst (f 0)).map φ
    have hp₀_monic : p₀.Monic := hmonic.map φ
    have hp₀_deg : p₀.natDegree = (polyInFirst (f 0)).natDegree :=
      hmonic.natDegree_map φ
    let G : Polynomial (MvPolynomial (Fin (m + 1)) K) := (genericLinearComb f).map Φ
    have hG_deg : G.natDegree ≤ D :=
      Polynomial.natDegree_map_le.trans (natDegree_genericLinearComb_le f hD)
    have hres_map : Φ (elimResultant f D) =
        Polynomial.resultant (p₀.map (algebraMap K (MvPolynomial (Fin (m + 1)) K)))
          G p₀.natDegree D := by
      rw [elimResultant, ← Polynomial.resultant_map_map (φ := Φ), hp₀_deg]
      congr 1
      rw [Polynomial.map_map]
      have hcomp : Φ.comp MvPolynomial.C =
          (algebraMap K (MvPolynomial (Fin (m + 1)) K)).comp φ :=
        RingHom.ext fun q ↦ by simp [Φ, MvPolynomial.algebraMap_eq]
      rw [hcomp, ← Polynomial.map_map]
    rw [hres_map, resultant_map_eq_prod_eval_roots hp₀_monic (IsAlgClosed.splits p₀) hG_deg]
    rw [Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map]
    have hG_eval (r : K) : G.eval (algebraMap K (MvPolynomial (Fin (m + 1)) K) r) =
        ∑ i : Fin (m + 1),
          MvPolynomial.C (((polyInFirst (f i.succ)).map φ).eval r) * MvPolynomial.X i := by
      simp only [G, genericLinearComb, Polynomial.map_sum]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.map_map]
      have hcomp : Φ.comp MvPolynomial.C =
          (algebraMap K (MvPolynomial (Fin (m + 1)) K)).comp φ :=
        RingHom.ext fun q ↦ by simp [Φ, MvPolynomial.algebraMap_eq]
      rw [hcomp, ← Polynomial.map_map]
      simp only [Φ, MvPolynomial.map_X, MvPolynomial.algebraMap_eq]
      rw [Polynomial.eval_map_apply]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_, ?_⟩
      · rw [Polynomial.mem_roots hp₀_monic.ne_zero, Polynomial.IsRoot.def]
        have h0 := ha 0
        rw [aeval_fin_cons_eq_eval_map_polyInFirst] at h0
        exact h0
      · rw [hG_eval a]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := ha i.succ
        rw [aeval_fin_cons_eq_eval_map_polyInFirst] at hi
        change MvPolynomial.C (((polyInFirst (f i.succ)).map (aeval c).toRingHom).eval a) *
            MvPolynomial.X i = 0
        rw [hi, map_zero, zero_mul]
    · rintro ⟨r, hr_mem, hr_eval⟩
      refine ⟨r, fun i ↦ ?_⟩
      rw [aeval_fin_cons_eq_eval_map_polyInFirst]
      refine Fin.cases ?_ ?_ i
      · exact (Polynomial.mem_roots hp₀_monic.ne_zero).mp hr_mem
      · intro j
        rw [hG_eval r] at hr_eval
        have hcoeff := congrArg (fun q : MvPolynomial (Fin (m + 1)) K ↦
          q.coeff (Finsupp.single j 1)) hr_eval
        classical
        have hcz : (0 : MvPolynomial (Fin (m + 1)) K).coeff (Finsupp.single j 1) = 0 := by
          simp only [← MvPolynomial.lcoeff_apply (R := K), map_zero]
        simp only [hcz, coeff_sum, coeff_C_mul, coeff_X] at hcoeff
        rw [Finset.sum_eq_single j] at hcoeff
        · simpa [φ] using hcoeff
        · intro k _ hkj
          have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := by
            intro heq
            have := congrArg (fun s : Fin (m + 1) →₀ ℕ ↦ s k) heq
            simp [hkj] at this
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ x j.succ, (hiff_c _).mp ⟨x 0, fun i ↦ ?_⟩⟩
    have hcons : Fin.cons (x 0) (fun j ↦ x j.succ) = x := Fin.cons_self_tail x
    rw [hcons]
    exact hx i
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := (hiff_c c).mpr hc
    exact ⟨Fin.cons a c, ha⟩

private theorem totalDegree_coeff_polyInFirst_le {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) F) (j : ℕ) :
    ((polyInFirst p).coeff j).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff] at hs
  have hcoeff : ((polyInFirst p).coeff j).coeff s = p.coeff (Finsupp.cons j s) := by
    rw [polyInFirst, MvPolynomial.finSuccEquiv_coeff_coeff]
  rw [hcoeff] at hs
  have hmem : Finsupp.cons j s ∈ p.support := MvPolynomial.mem_support_iff.mpr hs
  have hle := Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem
  refine le_trans ?_ hle
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ]
  omega

/-- Every eliminated equation extracted as a coefficient of `elimResultant f D` has total degree at
most `2 * d ^ 2` whenever every input polynomial `f_i` has total degree at most `d` and `D ≤ d`. -/
theorem totalDegree_coeff_elimResultant_le {n m d D : ℕ}
    (f : Fin (m + 2) → MvPolynomial (Fin (n + 1)) F)
    (hdeg : ∀ i : Fin (m + 2), (f i).totalDegree ≤ d)
    (hD : D ≤ d) (α : Fin (m + 1) →₀ ℕ) :
    ((elimResultant f D).coeff α).totalDegree ≤ 2 * d ^ 2 := by
  classical
  set d₀ := (polyInFirst (f 0)).natDegree
  have hd₀ : d₀ ≤ d := by
    have h0 := hdeg 0
    by_cases hzero : polyInFirst (f 0) = 0
    · simp [d₀, hzero]
    · have hne : (polyInFirst (f 0)).coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hzero
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
      rw [MvPolynomial.mem_support_iff, polyInFirst, MvPolynomial.finSuccEquiv_coeff_coeff] at hs
      have hmem : Finsupp.cons d₀ s ∈ (f 0).support := MvPolynomial.mem_support_iff.mpr hs
      have hle := Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
      have hle2 : d₀ ≤ (Finsupp.cons d₀ s).sum fun _ e ↦ e := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
        simp only [Finsupp.cons_zero]
        omega
      exact hle2.trans (hle.trans h0)
  have hEntry (i j : Fin (d₀ + D)) (β : Fin (m + 1) →₀ ℕ) :
      ((Polynomial.sylvester ((polyInFirst (f 0)).map MvPolynomial.C)
        (genericLinearComb f) d₀ D i j).coeff β).totalDegree ≤ d := by
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      simp only [Fin.addCases_left]
      split_ifs
      · simp only [genericLinearComb, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
          Polynomial.coeff_map, MvPolynomial.coeff_sum]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs
        · rw [mul_one]
          exact (totalDegree_coeff_polyInFirst_le (f r.succ) _).trans (hdeg r.succ)
        · simp
      · simp
    · intro j₁
      simp only [Fin.addCases_right]
      split_ifs
      · rw [Polynomial.coeff_map, MvPolynomial.coeff_C]
        split_ifs
        · exact (totalDegree_coeff_polyInFirst_le (f 0) _).trans (hdeg 0)
        · simp
      · simp
  have hDet : ∀ (M : Matrix (Fin (d₀ + D)) (Fin (d₀ + D))
      (MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin n) F))),
      (∀ i j β, ((M i j).coeff β).totalDegree ≤ d) →
      ∀ β, ((M.det).coeff β).totalDegree ≤ (d₀ + D) * d := by
    intro M hM β
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    have hsign : ((Equiv.Perm.sign σ • ∏ i : Fin (d₀ + D), M (σ i) i).coeff β).totalDegree ≤
        ((∏ i : Fin (d₀ + D), M (σ i) i).coeff β).totalDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simp [hs]
      · simp [hs, MvPolynomial.totalDegree_neg]
    refine hsign.trans ?_
    have hprod : ∀ (s : Finset (Fin (d₀ + D)))
        (g : Fin (d₀ + D) → MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin n) F)),
        (∀ i ∈ s, ∀ γ, ((g i).coeff γ).totalDegree ≤ d) →
        ∀ γ, ((∏ i ∈ s, g i).coeff γ).totalDegree ≤ s.card * d := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro g _ γ
        simp only [Finset.prod_empty, Finset.card_empty, zero_mul, MvPolynomial.coeff_one]
        split_ifs <;> simp
      | insert a s ha ih =>
        intro g hg γ
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul,
          add_comm (#s * d) d]
        rw [MvPolynomial.coeff_mul (g a) (∏ x ∈ s, g x) γ]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun pq _ ↦ ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        exact Nat.add_le_add (hg a (Finset.mem_insert_self a s) pq.1)
          (ih g (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) pq.2)
    have hcard := hprod Finset.univ (fun i ↦ M (σ i) i) (fun i _ γ ↦ hM (σ i) i γ) β
    simpa [Fintype.card_fin] using hcard
  have h1 := hDet _ hEntry α
  have h2 : (d₀ + D) * d ≤ 2 * d ^ 2 := by
    calc (d₀ + D) * d ≤ (d + d) * d := Nat.mul_le_mul_right d (Nat.add_le_add hd₀ hD)
      _ = 2 * d ^ 2 := by ring
  exact h1.trans h2

end ResultantElimination

section DenseInterpolation

variable {F : Type*} [Field F]

/-- Multivariate Lagrange basis polynomial `∏_{i : Fin n} L_{g i}(X_i)` for grid nodes
`pts : Fin (d + 1) → F` and grid index `g : Fin n → Fin (d + 1)`. -/
noncomputable def mvLagrangeBasis {n d : ℕ} (pts : Fin (d + 1) → F)
    (g : Fin n → Fin (d + 1)) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (Lagrange.basis Finset.univ pts (g i))

/-- Dense multivariate Lagrange interpolation recovering an `n`-variate polynomial of individual
degree at most `d` from its `(d + 1)^n` values `vals` on the grid `pts^n`. -/
noncomputable def mvLagrangeInterp {n d : ℕ} (pts : Fin (d + 1) → F)
    (vals : (Fin n → Fin (d + 1)) → F) : MvPolynomial (Fin n) F :=
  ∑ g : Fin n → Fin (d + 1), MvPolynomial.C (vals g) * mvLagrangeBasis pts g

theorem eval_mvLagrangeBasis {n d : ℕ} {pts : Fin (d + 1) → F}
    (hpts : Function.Injective pts) (g h : Fin n → Fin (d + 1)) :
    MvPolynomial.eval (fun i ↦ pts (h i)) (mvLagrangeBasis pts g) = if g = h then 1 else 0 := by
  classical
  simp only [mvLagrangeBasis, map_prod]
  have hfactor (i : Fin n) :
      MvPolynomial.eval (fun j ↦ pts (h j))
        (Polynomial.aeval (MvPolynomial.X i) (Lagrange.basis Finset.univ pts (g i))) =
      if g i = h i then 1 else 0 := by
    have heval : MvPolynomial.eval (fun j ↦ pts (h j))
        (Polynomial.aeval (MvPolynomial.X i) (Lagrange.basis Finset.univ pts (g i))) =
        (Lagrange.basis Finset.univ pts (g i)).eval (pts (h i)) := by
      have h1 := Polynomial.hom_eval₂ (Lagrange.basis Finset.univ pts (g i))
        (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (MvPolynomial.eval (fun j ↦ pts (h j))) (MvPolynomial.X i)
      have hcomp : (MvPolynomial.eval (fun j ↦ pts (h j))).comp
          (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) = RingHom.id F := by
        ext r; simp
      rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq, h1, hcomp, MvPolynomial.eval_X]
      rfl
    rw [heval]
    by_cases hgi : g i = h i
    · simp only [hgi, ↓reduceIte]
      exact Lagrange.eval_basis_self (hpts.injOn) (Finset.mem_univ _)
    · simp only [hgi, ↓reduceIte]
      exact Lagrange.eval_basis_of_ne hgi (Finset.mem_univ _)
  simp_rw [hfactor]
  by_cases hgh : g = h
  · subst hgh
    simp
  · simp only [hgh, ↓reduceIte]
    have hex : ∃ i : Fin n, g i ≠ h i := by
      by_contra hall
      push Not at hall
      exact hgh (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem degreeOf_mvLagrangeBasis_le {n d : ℕ} {pts : Fin (d + 1) → F}
    (hpts : Function.Injective pts) (g : Fin n → Fin (d + 1)) (i : Fin n) :
    (mvLagrangeBasis pts g).degreeOf i ≤ d := by
  classical
  rw [mvLagrangeBasis]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have hterm (j : Fin n) :
      ((Polynomial.aeval (MvPolynomial.X j)
        (Lagrange.basis Finset.univ pts (g j)) : MvPolynomial (Fin n) F)).degreeOf i ≤
        if j = i then d else 0 := by
    set q := Lagrange.basis Finset.univ pts (g j)
    have hq_deg : q.natDegree ≤ d := by
      have hnb : q.natDegree = #(Finset.univ : Finset (Fin (d + 1))) - 1 :=
        Lagrange.natDegree_basis (hpts.injOn) (Finset.mem_univ (g j))
      simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hnb
      omega
    rw [q.as_sum_range_C_mul_X_pow, map_sum]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, MvPolynomial.degreeOf_X_self_pow]
      omega
    · simp [hji, MvPolynomial.degreeOf_X_pow_of_ne k (Ne.symm hji)]
  calc ∑ j : Fin n, (Polynomial.aeval (MvPolynomial.X j)
          (Lagrange.basis Finset.univ pts (g j))).degreeOf i
      ≤ ∑ j : Fin n, (if j = i then d else 0) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = d := by simp

theorem eval_mvLagrangeInterp {n d : ℕ} {pts : Fin (d + 1) → F}
    (hpts : Function.Injective pts) (vals : (Fin n → Fin (d + 1)) → F)
    (h : Fin n → Fin (d + 1)) :
    MvPolynomial.eval (fun i ↦ pts (h i)) (mvLagrangeInterp pts vals) = vals h := by
  classical
  simp only [mvLagrangeInterp, map_sum, map_mul, eval_C, eval_mvLagrangeBasis hpts]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh; simp [hgh]
  · intro hh; exact absurd (Finset.mem_univ h) hh

/-- Exactness of dense multivariate Lagrange interpolation: any polynomial of individual degree
at most `d` in `n` variables is uniquely recovered from its `(d + 1)^n` grid values. -/
theorem mvLagrangeInterp_eq {n d : ℕ} {pts : Fin (d + 1) → F}
    (hpts : Function.Injective pts) {f : MvPolynomial (Fin n) F}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d) :
    mvLagrangeInterp pts (fun g ↦ MvPolynomial.eval (fun i ↦ pts (g i)) f) = f := by
  classical
  set p := mvLagrangeInterp pts (fun g ↦ MvPolynomial.eval (fun i ↦ pts (g i)) f)
  have hp_deg (i : Fin n) : p.degreeOf i ≤ d := by
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun g _ ↦ ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_mvLagrangeBasis_le hpts g i)
  have hdiff_deg (i : Fin n) : (p - f).degreeOf i ≤ d :=
    (MvPolynomial.degreeOf_sub_le i p f).trans (max_le (hp_deg i) (hf i))
  have hS_card : #(Finset.univ.image pts) = d + 1 := by
    rw [Finset.card_image_of_injective _ hpts, Finset.card_univ, Fintype.card_fin]
  have hzero : p - f = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (p - f)
      (fun _ ↦ Finset.univ.image pts)
      (fun i ↦ by rw [hS_card]; exact Nat.lt_succ_of_le (hdiff_deg i))
      fun x hx ↦ ?_
    have hx' : ∀ i, ∃ j : Fin (d + 1), pts j = x i := fun i ↦ by
      simpa using hx i
    choose h hh using hx'
    have hxeq : x = fun i ↦ pts (h i) := funext fun i ↦ (hh i).symm
    rw [hxeq, map_sub, eval_mvLagrangeInterp hpts, sub_self]
  exact sub_eq_zero.mp hzero

/-- Black-box evaluation of the first-order partial derivative `∂f/∂x_i` at `x` using `d + 1`
evaluations of `f` along the `i`-th coordinate line. -/
noncomputable def blackBoxPDerivEval {n d : ℕ} (pts : Fin (d + 1) → F)
    (oracle : (Fin n → F) → F) (i : Fin n) (x : Fin n → F) : F :=
  (Lagrange.interpolate Finset.univ pts
    (fun t : Fin (d + 1) ↦ oracle (Function.update x i (pts t)))).derivative.eval (x i)

/-- Univariate slice of `f` along coordinate `i` at `x`. -/
noncomputable def coordSlicePoly {n : ℕ} (f : MvPolynomial (Fin n) F) (i : Fin n)
    (x : Fin n → F) : Polynomial F :=
  MvPolynomial.aeval (fun j : Fin n ↦ if j = i then Polynomial.X else Polynomial.C (x j)) f

theorem eval_coordSlicePoly {n : ℕ} (f : MvPolynomial (Fin n) F) (i : Fin n)
    (x : Fin n → F) (t : F) :
    (coordSlicePoly f i x).eval t = MvPolynomial.eval (Function.update x i t) f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp [coordSlicePoly]
  | add p q hp hq =>
    simp only [coordSlicePoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [coordSlicePoly, map_mul, Polynomial.eval_mul, aeval_X] at hp ⊢
    rw [hp]
    congr 1
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

theorem derivative_coordSlicePoly {n : ℕ} (f : MvPolynomial (Fin n) F) (i : Fin n)
    (x : Fin n → F) :
    (coordSlicePoly f i x).derivative = coordSlicePoly (MvPolynomial.pderiv i f) i x := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp [coordSlicePoly]
  | add p q hp hq =>
    simp only [coordSlicePoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [coordSlicePoly, map_mul, Polynomial.derivative_mul, aeval_X,
      Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add] at hp ⊢
    rw [hp]
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
      ring
    · simp [hji]
      ring

theorem degree_coordSlicePoly_lt {n d : ℕ} {f : MvPolynomial (Fin n) F} {i : Fin n}
    (hf : f.degreeOf i ≤ d) (x : Fin n → F) :
    (coordSlicePoly f i x).degree < (d + 1 : ℕ) := by
  classical
  rw [f.as_sum, coordSlicePoly, map_sum]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro m hm
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have hprod_deg : (m.prod fun j k ↦ (if j = i then (Polynomial.X : Polynomial F)
      else Polynomial.C (x j)) ^ k).natDegree ≤ m i := by
    rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm (j : Fin n) :
        ((if j = i then (Polynomial.X : Polynomial F) else Polynomial.C (x j)) ^ m j).natDegree ≤
          if j = i then m i else 0 := by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    calc ∑ j ∈ m.support, ((if j = i then (Polynomial.X : Polynomial F)
            else Polynomial.C (x j)) ^ m j).natDegree
        ≤ ∑ j ∈ m.support, (if j = i then m i else 0) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ m i := by
        by_cases hi : i ∈ m.support
        · simp [hi]
        · simp [hi]
  have hmi : m i ≤ d := (MvPolynomial.monomial_le_degreeOf i hm).trans hf
  by_cases h0 : Polynomial.C (f.coeff m) *
      m.prod (fun j k ↦ (if j = i then (Polynomial.X : Polynomial F)
        else Polynomial.C (x j)) ^ k) = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    norm_cast
    exact Nat.lt_succ_of_le ((Polynomial.natDegree_C_mul_le _ _).trans (hprod_deg.trans hmi))

/-- Exactness of black-box partial-derivative evaluation: given `d + 1` distinct nodes `pts`,
`blackBoxPDerivEval pts (eval · f) i x` equals `eval x (pderiv i f)` for every polynomial `f`
with `f.degreeOf i ≤ d`. -/
theorem blackBoxPDerivEval_eq {n d : ℕ} {pts : Fin (d + 1) → F}
    (hpts : Function.Injective pts) {f : MvPolynomial (Fin n) F} {i : Fin n}
    (hf : f.degreeOf i ≤ d) (x : Fin n → F) :
    blackBoxPDerivEval pts (fun y ↦ MvPolynomial.eval y f) i x =
      MvPolynomial.eval x (MvPolynomial.pderiv i f) := by
  have hcard : #(Finset.univ : Finset (Fin (d + 1))) = d + 1 := by simp
  have hinterp : coordSlicePoly f i x =
      Lagrange.interpolate Finset.univ pts
        (fun t : Fin (d + 1) ↦ MvPolynomial.eval (Function.update x i (pts t)) f) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hpts.injOn ?_ fun t _ ↦ eval_coordSlicePoly f i x _
    rw [hcard]
    exact degree_coordSlicePoly_lt hf x
  rw [blackBoxPDerivEval, ← hinterp, derivative_coordSlicePoly, eval_coordSlicePoly,
    Function.update_eq_self]

end DenseInterpolation

end CslibFrontier.Foundations.Data.MvPolynomial
