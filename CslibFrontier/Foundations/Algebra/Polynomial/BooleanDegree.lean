module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Multilinearization and Boolean Hypercube Polynomial Degree Lower Bounds

This module develops multilinearization of multivariate polynomials on `{0, 1}`-valued inputs over
a commutative ring and establishes polynomial degree lower bounds on the Boolean hypercube:

* Every multivariate polynomial over a commutative ring agrees on `{0, 1}`-valued inputs with a
  multilinear polynomial of no larger total degree (`multilinearReduce`).
* Any multivariate polynomial over a commutative ring that is nonzero at `0` and vanishes on every
  nonempty `{0, 1}`-indicator vector has total degree at least the number of variables
  (`card_le_totalDegree_of_eval_indicator_zero`).
* Over `ZMod p` for prime `p`, any polynomial in `2 * p` variables that is nonzero at `0` and
  vanishes on every weight-`p` Boolean input has total degree at least `p`
  (`prime_le_totalDegree_of_eval_half_weight_zero`).

## Main declarations

* `CslibFrontier.Foundations.Algebra.Polynomial.indicatorVec`: the `{0, 1}`-indicator vector of a
  finite subset.
* `CslibFrontier.Foundations.Algebra.Polynomial.IsMultilinear`: predicate for multilinear
  polynomials.
* `CslibFrontier.Foundations.Algebra.Polynomial.multilinearReduce`: multilinear reduction map.
* `CslibFrontier.Foundations.Algebra.Polynomial.card_le_totalDegree_of_eval_indicator_zero`:
  full-dimension degree lower bound on the Boolean hypercube.
* `CslibFrontier.Foundations.Algebra.Polynomial.prime_le_totalDegree_of_eval_half_weight_zero`:
  prime-modulus degree lower bound for polynomials vanishing on the middle layer.
-/

public section

namespace CslibFrontier.Foundations.Algebra.Polynomial

open MvPolynomial Finset

section Multilinearization

variable {σ R : Type*} [CommRing R]

/-- The `{0, 1}`-valued indicator vector of a finite subset `X : Finset σ` in `σ → R`. -/
@[expose] def indicatorVec [DecidableEq σ] (X : Finset σ) : σ → R :=
  fun i => if i ∈ X then 1 else 0

/-- Evaluation of `indicatorVec X` at a coordinate `i`. -/
theorem indicatorVec_apply [DecidableEq σ] (X : Finset σ) (i : σ) :
    indicatorVec (R := R) X i = if i ∈ X then 1 else 0 := rfl

/-- A multivariate polynomial is multilinear if every variable appears with degree at most `1`
in every monomial in its support. -/
@[expose] def IsMultilinear (P : MvPolynomial σ R) : Prop :=
  ∀ d ∈ P.support, ∀ i, d i ≤ 1

/-- Reduce every positive exponent of a monomial exponent vector `d : σ →₀ ℕ` to `1`. -/
@[expose] noncomputable def multilinearExp (d : σ →₀ ℕ) : σ →₀ ℕ :=
  d.mapRange (fun n => if n = 0 then 0 else 1) (by simp)

/-- Multilinearization of a multivariate polynomial: replaces every positive exponent `x_i ^ k`
(`k ≥ 1`) with `x_i`. -/
@[expose] noncomputable def multilinearReduce (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ P.support, monomial (multilinearExp d) (P.coeff d)

lemma multilinearExp_apply (d : σ →₀ ℕ) (i : σ) :
    multilinearExp d i = if d i = 0 then 0 else 1 := by
  simp [multilinearExp]

lemma multilinearExp_le (d : σ →₀ ℕ) (i : σ) : multilinearExp d i ≤ d i := by
  rw [multilinearExp_apply]
  split_ifs with h
  · exact Nat.zero_le _
  · exact Nat.one_le_iff_ne_zero.mpr h

lemma multilinearExp_le_one (d : σ →₀ ℕ) (i : σ) : multilinearExp d i ≤ 1 := by
  rw [multilinearExp_apply]
  split_ifs <;> omega

lemma multilinearExp_sum_le (d : σ →₀ ℕ) :
    (multilinearExp d).sum (fun _ e => e) ≤ d.sum (fun _ e => e) := by
  have hsub : (multilinearExp d).support ⊆ d.support := by
    intro i hi
    simp only [Finsupp.mem_support_iff, multilinearExp_apply] at hi ⊢
    intro h0
    simp [h0] at hi
  rw [Finsupp.sum, Finsupp.sum]
  calc ∑ i ∈ (multilinearExp d).support, multilinearExp d i
      ≤ ∑ i ∈ d.support, multilinearExp d i :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum (fun i _ => multilinearExp_le d i)

/-- The multilinearization of any polynomial is multilinear. -/
theorem isMultilinear_multilinearReduce (P : MvPolynomial σ R) :
    IsMultilinear (multilinearReduce P) := by
  intro e he i
  classical
  have hex : ∃ d ∈ P.support, e ∈ (monomial (multilinearExp d) (P.coeff d)).support := by
    by_contra h
    push Not at h
    have hcoeff : (multilinearReduce P).coeff e = 0 := by
      rw [multilinearReduce, coeff_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne := h d hd
      rwa [mem_support_iff, not_not] at hne
    exact (mem_support_iff.mp he) hcoeff
  rcases hex with ⟨d, _, hde⟩
  have heq : e = multilinearExp d := by
    rw [mem_support_iff, coeff_monomial] at hde
    by_contra hne
    simp [Ne.symm hne] at hde
  rw [heq]
  exact multilinearExp_le_one d i

/-- Multilinearization does not increase the total degree. -/
theorem totalDegree_multilinearReduce_le (P : MvPolynomial σ R) :
    (multilinearReduce P).totalDegree ≤ P.totalDegree := by
  rw [multilinearReduce]
  refine (totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((multilinearExp_sum_le d).trans (le_totalDegree hd))

/-- Multilinearization preserves evaluation on every `{0, 1}`-valued vector. -/
theorem eval_multilinearReduce_of_zero_or_one (P : MvPolynomial σ R)
    {v : σ → R} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    eval v (multilinearReduce P) = eval v P := by
  rw [multilinearReduce, map_sum, eval_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial]
  congr 1
  have hsupp : (multilinearExp d).support = d.support := by
    ext i
    simp [Finsupp.mem_support_iff, multilinearExp_apply]
  rw [Finsupp.prod, hsupp]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [multilinearExp_apply, ite_eq_right (fun h => absurd h hdi), pow_one]
  rcases hv i with h0 | h1
  · rw [h0, zero_pow hdi]
  · rw [h1, one_pow]

/-- A multilinear polynomial over `R` that vanishes on every `{0, 1}`-indicator vector is zero. -/
theorem eq_zero_of_isMultilinear_of_eval_indicator_eq_zero [DecidableEq σ]
    {P : MvPolynomial σ R} (hP : IsMultilinear P)
    (hzero : ∀ X : Finset σ, eval (indicatorVec (R := R) X) P = 0) :
    P = 0 := by
  by_contra hne
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨d, hd, hmin⟩ := P.support.exists_min_image (fun e => e.support.card) hsupp
  have hev := hzero d.support
  rw [eval_eq] at hev
  have hterm : ∀ e ∈ P.support, e ≠ d →
      P.coeff e * ∏ i ∈ e.support, (indicatorVec (R := R) d.support i) ^ e i = 0 := by
    intro e he hed
    have hnot : ¬ e.support ⊆ d.support := by
      intro hsub
      have hcard_eq : e.support.card = d.support.card :=
        le_antisymm (Finset.card_le_card hsub) (hmin e he)
      have hsupp_eq : e.support = d.support :=
        Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      apply hed
      ext i
      by_cases hi : i ∈ d.support
      · have hie : i ∈ e.support := hsupp_eq ▸ hi
        have h1 := hP d hd i
        have h2 := hP e he i
        have hd0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have he0 : e i ≠ 0 := Finsupp.mem_support_iff.mp hie
        omega
      · have hie : i ∉ e.support := hsupp_eq ▸ hi
        rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hie]
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨i, hi_e, hi_not_d⟩
    have hprod0 : ∏ j ∈ e.support, (indicatorVec (R := R) d.support j) ^ e j = 0 := by
      refine Finset.prod_eq_zero hi_e ?_
      simp [indicatorVec, hi_not_d, zero_pow (Finsupp.mem_support_iff.mp hi_e)]
    rw [hprod0, mul_zero]
  have hsum :
      ∑ e ∈ P.support, P.coeff e * ∏ i ∈ e.support, (indicatorVec (R := R) d.support i) ^ e i =
        P.coeff d := by
    rw [Finset.sum_eq_single d (fun e he hed => hterm e he hed) (fun h => (h hd).elim)]
    have hprod1 : ∏ i ∈ d.support, (indicatorVec (R := R) d.support i) ^ d i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp [indicatorVec, hi]
    rw [hprod1, mul_one]
  rw [hsum] at hev
  exact (mem_support_iff.mp hd) hev

/-- Helper: expansion of `∏ i ∈ s, (1 - X i)` as an alternating sum of squarefree monomials. -/
private lemma prod_one_sub_X_eq (s : Finset σ) :
    (∏ i ∈ s, (1 - X i : MvPolynomial σ R)) =
      ∑ t ∈ s.powerset, monomial (Finsupp.indicator t (fun _ _ => 1)) ((-1 : R) ^ t.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero]
    have h0 : Finsupp.indicator (∅ : Finset σ) (fun _ _ => (1 : ℕ)) = 0 := by
      ext i; simp [Finsupp.indicator_apply]
    rw [h0, monomial_zero', map_one]
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      rcases ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) heq)]
    rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.card_insert_of_notMem hat, pow_succ, mul_neg_one]
    rw [show (X a : MvPolynomial σ R) = monomial (Finsupp.single a 1) 1 from rfl,
      monomial_mul_monomial, one_mul, ← map_neg]
    refine congrArg (fun d => monomial d (-(-1 : R) ^ t.card)) ?_
    ext i
    by_cases hia : i = a
    · subst hia
      simp [Finsupp.indicator_apply, hat]
    · simp [Finsupp.indicator_apply, hia]

private lemma isMultilinear_C_mul_prod_one_sub_X [Fintype σ] (α : R) :
    IsMultilinear (C α * ∏ i : σ, (1 - X i : MvPolynomial σ R)) := by
  classical
  rw [prod_one_sub_X_eq, Finset.mul_sum]
  intro d hd i
  have hex : ∃ t ∈ (Finset.univ : Finset σ).powerset,
      d ∈ (C α * monomial (Finsupp.indicator t (fun _ _ => 1)) ((-1 : R) ^ t.card)).support := by
    by_contra h
    push Not at h
    have hc : (∑ t ∈ (Finset.univ : Finset σ).powerset,
        C α * monomial (Finsupp.indicator t (fun _ _ => 1)) ((-1 : R) ^ t.card)).coeff d = 0 := by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne := h t ht
      rwa [mem_support_iff, not_not] at hne
    exact (mem_support_iff.mp hd) hc
  rcases hex with ⟨t, _, hdt⟩
  rw [C_mul_monomial, mem_support_iff, coeff_monomial] at hdt
  have hdeq : d = Finsupp.indicator t (fun _ _ => 1) := by
    by_contra hne
    simp [Ne.symm hne] at hdt
  rw [hdeq, Finsupp.indicator_apply]
  split_ifs <;> omega

private lemma coeff_top_C_mul_prod_one_sub_X [Fintype σ] (α : R) :
    (C α * ∏ i : σ, (1 - X i : MvPolynomial σ R)).coeff
      (Finsupp.indicator (Finset.univ : Finset σ) (fun _ _ => 1)) =
      α * (-1 : R) ^ Fintype.card σ := by
  classical
  rw [prod_one_sub_X_eq, Finset.mul_sum, coeff_sum]
  rw [Finset.sum_eq_single (Finset.univ : Finset σ)]
  · simp [C_mul_monomial, coeff_monomial]
  · intro t _ htu
    rw [C_mul_monomial, coeff_monomial, ite_eq_right]
    intro heq
    exfalso
    apply htu
    ext i
    have hi := congrArg (fun f : σ →₀ ℕ => f i) heq
    by_cases hit : i ∈ t <;> simp [Finsupp.indicator_apply, hit] at hi ⊢
  · intro h
    exact (h (Finset.mem_powerset.mpr subset_rfl)).elim

/-- **Indicator-at-zero degree lower bound**: any multivariate polynomial `P` in `σ` variables
over a commutative ring `R` that is nonzero at `0` and vanishes on every nonempty `{0, 1}`-input
has total degree at least `Fintype.card σ`. -/
theorem card_le_totalDegree_of_eval_indicator_zero [DecidableEq σ] [Fintype σ]
    {P : MvPolynomial σ R}
    (h0 : eval 0 P ≠ 0)
    (hvan : ∀ X : Finset σ, X.Nonempty → eval (indicatorVec (R := R) X) P = 0) :
    Fintype.card σ ≤ P.totalDegree := by
  let h := multilinearReduce P
  let α : R := eval 0 P
  let Q : MvPolynomial σ R := C α * ∏ i : σ, (1 - X i)
  have hdiff_ml : IsMultilinear (h - Q) := by
    intro d hd i
    have hmem : d ∈ h.support ∨ d ∈ Q.support := by
      rw [mem_support_iff, coeff_sub] at hd
      by_contra hnot
      push Not at hnot
      rw [mem_support_iff, not_not, mem_support_iff, not_not] at hnot
      simp [hnot.1, hnot.2] at hd
    rcases hmem with hh | hq
    · exact isMultilinear_multilinearReduce P d hh i
    · exact isMultilinear_C_mul_prod_one_sub_X α d hq i
  have hdiff_zero : ∀ X : Finset σ, eval (indicatorVec (R := R) X) (h - Q) = 0 := by
    intro X
    rw [map_sub]
    have hv : ∀ i, indicatorVec (R := R) X i = 0 ∨ indicatorVec (R := R) X i = 1 := by
      intro i; simp only [indicatorVec]; split_ifs <;> simp
    have hh : eval (indicatorVec (R := R) X) h = eval (indicatorVec (R := R) X) P :=
      eval_multilinearReduce_of_zero_or_one P hv
    rw [hh]
    by_cases hX : X.Nonempty
    · rw [hvan X hX, zero_sub, neg_eq_zero]
      rcases hX with ⟨i, hi⟩
      simp only [Q, map_mul, eval_C, map_prod, map_sub, map_one, eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [indicatorVec, hi]
    · rw [Finset.not_nonempty_iff_eq_empty] at hX
      subst hX
      have hind0 : indicatorVec (R := R) (∅ : Finset σ) = 0 := by
        ext i; simp [indicatorVec]
      rw [hind0]
      simp only [Q, map_mul, eval_C, map_prod, map_sub, map_one, eval_X, Pi.zero_apply,
        sub_zero, Finset.prod_const_one, mul_one, α, sub_self]
  have heq : h = Q :=
    sub_eq_zero.mp (eq_zero_of_isMultilinear_of_eval_indicator_eq_zero hdiff_ml hdiff_zero)
  let topExp : σ →₀ ℕ := Finsupp.indicator (Finset.univ : Finset σ) (fun _ _ => 1)
  have htop_coeff : h.coeff topExp ≠ 0 := by
    rw [heq, coeff_top_C_mul_prod_one_sub_X]
    intro hzero
    have hmul : α * (-1 : R) ^ Fintype.card σ * (-1 : R) ^ Fintype.card σ = 0 := by
      rw [hzero, zero_mul]
    rw [mul_assoc, ← mul_pow, show (-1 : R) * (-1) = 1 by ring, one_pow, mul_one] at hmul
    exact h0 hmul
  have htop_mem : topExp ∈ h.support := mem_support_iff.mpr htop_coeff
  have htop_sum : topExp.sum (fun _ e => e) = Fintype.card σ := by
    rw [Finsupp.sum]
    have hsupp : topExp.support = Finset.univ := by
      ext i; simp [topExp, Finsupp.mem_support_iff]
    rw [hsupp]
    simp [topExp]
  calc Fintype.card σ
      = topExp.sum (fun _ e => e) := htop_sum.symm
    _ ≤ h.totalDegree := le_totalDegree htop_mem
    _ ≤ P.totalDegree := totalDegree_multilinearReduce_le P

end Multilinearization

section PrimeModulusDegree

/-- Prime-modulus middle-layer degree lower bound:
Let `p` be prime and let `f` be a polynomial over `ZMod p` in `2 * p` variables. If `f` vanishes
on every `{0, 1}`-input with exactly `p` ones and `f(0, ..., 0) ≠ 0`, then `p ≤ f.totalDegree`. -/
theorem prime_le_totalDegree_of_eval_half_weight_zero {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin (2 * p)) (ZMod p))
    (h0 : eval 0 f ≠ 0)
    (hvan : ∀ X : Finset (Fin (2 * p)), X.card = p →
      eval (indicatorVec (R := ZMod p) X) f = 0) :
    p ≤ f.totalDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let x0 : Fin (2 * p) := ⟨0, by have := hp.pos; omega⟩
  let sumX : MvPolynomial (Fin (2 * p)) (ZMod p) := ∑ j : Fin (2 * p), X j
  let g : MvPolynomial (Fin (2 * p)) (ZMod p) :=
    (1 - X x0) * ∏ k ∈ Finset.Ico 1 p, (C (k : ZMod p) - sumX)
  have hdeg_sumX : sumX.totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    exact (totalDegree_X (R := ZMod p) j).le
  have hdeg_g : g.totalDegree ≤ p := by
    have h1 : (1 - X x0 : MvPolynomial (Fin (2 * p)) (ZMod p)).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_X (R := ZMod p) x0).le)
      rw [show (1 : MvPolynomial (Fin (2 * p)) (ZMod p)) = C 1 from rfl, totalDegree_C]
      exact Nat.zero_le 1
    have h2 : (∏ k ∈ Finset.Ico 1 p, (C (k : ZMod p) - sumX)).totalDegree ≤ p - 1 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ k ∈ Finset.Ico 1 p, (C (k : ZMod p) - sumX).totalDegree
          ≤ ∑ _k ∈ Finset.Ico 1 p, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (totalDegree_sub _ _).trans (max_le ?_ hdeg_sumX)
            rw [totalDegree_C]; exact Nat.zero_le 1
        _ = (Finset.Ico 1 p).card := by simp
        _ = p - 1 := by rw [Nat.card_Ico]
    have hpos : 1 ≤ p := hp.one_le
    calc g.totalDegree
        ≤ (1 - X x0 : MvPolynomial (Fin (2 * p)) (ZMod p)).totalDegree +
            (∏ k ∈ Finset.Ico 1 p, (C (k : ZMod p) - sumX)).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + (p - 1) := Nat.add_le_add h1 h2
      _ = p := by omega
  have hg0 : eval 0 g ≠ 0 := by
    simp only [g, sumX, map_mul, map_sub, map_one, eval_X, Pi.zero_apply, sub_zero, one_mul,
      map_prod, eval_C, map_sum, Finset.sum_const_zero]
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_Ico] at hk
    intro hkz
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hkz
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hfg0 : eval 0 (f * g) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h0 hg0
  have hfg_van : ∀ X : Finset (Fin (2 * p)), X.Nonempty →
      eval (indicatorVec (R := ZMod p) X) (f * g) = 0 := by
    intro X hX
    rw [map_mul]
    by_cases hXp : X.card = p
    · rw [hvan X hXp, zero_mul]
    · by_cases hX2p : X.card = 2 * p
      · have hXuniv : X = Finset.univ :=
          Finset.eq_univ_of_card X (by simpa using hX2p)
        have hgX : eval (indicatorVec (R := ZMod p) X) g = 0 := by
          simp only [g, map_mul, map_sub, map_one, eval_X, indicatorVec, hXuniv,
            Finset.mem_univ, ↓reduceIte, sub_self, zero_mul]
        rw [hgX, mul_zero]
      · have hcard_pos : 0 < X.card := hX.card_pos
        have hcard_le : X.card ≤ 2 * p := by
          simpa using Finset.card_le_univ X
        have hmod_ne : X.card % p ≠ 0 := by
          intro h0
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
          have hq_ne0 : q ≠ 0 := by
            intro hq0; subst hq0; omega
          have hq_ne1 : q ≠ 1 := by
            intro hq1; subst hq1; omega
          have hq_lt3 : q < 3 := by
            by_contra hq3
            have : 3 * p ≤ p * q := by
              rw [Nat.mul_comm p q]
              exact Nat.mul_le_mul_right p (by omega)
            omega
          have hq2 : q = 2 := by omega
          subst hq2
          omega
        have hmod_mem : X.card % p ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico]
          exact ⟨Nat.pos_of_ne_zero hmod_ne, Nat.mod_lt _ hp.pos⟩
        have hsum_eval : eval (indicatorVec (R := ZMod p) X) sumX = (X.card : ZMod p) := by
          simp only [sumX, map_sum, eval_X, indicatorVec, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hgX : eval (indicatorVec (R := ZMod p) X) g = 0 := by
          simp only [g, map_mul, map_prod]
          rw [Finset.prod_eq_zero hmod_mem, mul_zero]
          rw [map_sub, eval_C, hsum_eval, ZMod.natCast_mod, sub_self]
        rw [hgX, mul_zero]
  have hdeg_fg : 2 * p ≤ (f * g).totalDegree := by
    simpa using card_le_totalDegree_of_eval_indicator_zero hfg0 hfg_van
  have hmul_deg : (f * g).totalDegree ≤ f.totalDegree + g.totalDegree := totalDegree_mul f g
  omega

end PrimeModulusDegree

end CslibFrontier.Foundations.Algebra.Polynomial
