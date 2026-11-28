module

public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Pseudo-Quotients and Reduction from Polynomial Divisibility to Identity Testing

This module defines multivariate pseudo-quotients over a field via truncated formal geometric
series expansions and proves the algebraic equivalence reducing polynomial divisibility $g \mid f$
to polynomial identity testing of $f - g \cdot Q = 0$ whenever $g$ does not vanish at the origin
(or at a chosen translation point $\alpha$).

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.Divisibility.pseudoQuotient`: truncated geometric
  series approximation of $f / g$ up to total degree $\deg(f) - \deg(g)$ when $g(0) \neq 0$.
* `CslibFrontier.Computability.Circuit.Arithmetic.Divisibility.pseudoQuotientAt`: translated
  pseudo-quotient of $f(\mathbf{x} + \alpha)$ and $g(\mathbf{x} + \alpha)$.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.Divisibility.dvd_iff_sub_mul_pseudoQuotient`:
  for nonzero multivariate polynomials $f, g$ over a field with $g(0) \neq 0$, $g \mid f$ if and
  only if $f - g \cdot \mathrm{pseudoQuotient}\ f\ g = 0$.
* `CslibFrontier.Computability.Circuit.Arithmetic.Divisibility.dvd_iff_shift_pseudoQuotientAt`:
  translated divisibility equivalence at any point $\alpha$ with $g(\alpha) \neq 0$.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.Divisibility

open Finset MvPolynomial

/-- The pseudo-quotient of multivariate polynomials $f$ and $g$ over a field $K$:
$$\mathrm{Hom}_{\le \deg(f) - \deg(g)}\!\left(\frac{f}{\beta} \cdot
\sum_{i=0}^{\deg(f) - \deg(g)} \left(1 - \frac{g}{\beta}\right)^i\right)$$
where $\beta = g(0)$. -/
@[expose] noncomputable def pseudoQuotient {K : Type*} [Field K] {n : ℕ}
    (f g : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  let β := MvPolynomial.eval 0 g
  let m := f.totalDegree - g.totalDegree
  let gTilde := 1 - C β⁻¹ * g
  MvPolynomial.truncateTotalDegree m
    (C β⁻¹ * f * ∑ i ∈ Finset.range (m + 1), gTilde ^ i)

/-- The pseudo-quotient of $f$ and $g$ translated by $\alpha \in K^n$. -/
@[expose] noncomputable def pseudoQuotientAt {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (f g : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  pseudoQuotient (MvPolynomial.shift α f) (MvPolynomial.shift α g)

private theorem coeff_pow_eq_zero_of_eval_zero {K : Type*} [CommRing K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : MvPolynomial.eval 0 p = 0) :
    ∀ k : ℕ, ∀ s : Fin n →₀ ℕ, s.degree < k → (p ^ k).coeff s = 0 := by
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    have hdeg_add : ab.1.degree + ab.2.degree = s.degree := by
      rw [← hab, map_add]
    by_cases h2 : ab.2 = 0
    · rw [h2]
      have hp0 : p.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq]
        simpa using hp
      simp [hp0]
    · have h2pos : 1 ≤ ab.2.degree := by
        have hne : ab.2.support.Nonempty := Finsupp.support_nonempty_iff.mpr h2
        obtain ⟨i, hi⟩ := hne
        have : 1 ≤ ab.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact this.trans (Finset.single_le_sum (f := fun j => ab.2 j)
          (fun _ _ => Nat.zero_le _) hi)
      have h1lt : ab.1.degree < k := by omega
      rw [ih ab.1 h1lt, zero_mul]

private theorem truncateTotalDegree_sub {K : Type*} [CommRing K] {n : ℕ} (m : ℕ)
    (a b : MvPolynomial (Fin n) K) :
    truncateTotalDegree m (a - b) = truncateTotalDegree m a - truncateTotalDegree m b := by
  ext s
  simp only [coeff_truncateTotalDegree, coeff_sub]
  split_ifs <;> ring

/-- For nonzero multivariate polynomials $f, g$ over a field $K$ with $g(0) \neq 0$,
$g \mid f$ if and only if $f - g \cdot \mathrm{pseudoQuotient}\ f\ g = 0$. -/
theorem dvd_iff_sub_mul_pseudoQuotient {K : Type*} [Field K] {n : ℕ}
    {f g : MvPolynomial (Fin n) K} (hf : f ≠ 0) (hg : g ≠ 0) (hg0 : MvPolynomial.eval 0 g ≠ 0) :
    g ∣ f ↔ f - g * pseudoQuotient f g = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    have hh : h ≠ 0 := right_ne_zero_of_mul hf
    set β := MvPolynomial.eval 0 g
    set m := (g * h).totalDegree - g.totalDegree
    set gTilde := 1 - C β⁻¹ * g
    have hm_eq : h.totalDegree = m := by
      have hdeg_mul := MvPolynomial.totalDegree_mul_of_isDomain hg hh
      omega
    have hgeom : C β⁻¹ * g * ∑ i ∈ Finset.range (m + 1), gTilde ^ i = 1 - gTilde ^ (m + 1) := by
      have h1 : C β⁻¹ * g = 1 - gTilde := by simp [gTilde]
      rw [h1, mul_comm]
      exact geom_sum_mul_neg gTilde (m + 1)
    have hprod : C β⁻¹ * (g * h) * ∑ i ∈ Finset.range (m + 1), gTilde ^ i =
        h - h * gTilde ^ (m + 1) := by
      calc C β⁻¹ * (g * h) * ∑ i ∈ Finset.range (m + 1), gTilde ^ i
          = h * (C β⁻¹ * g * ∑ i ∈ Finset.range (m + 1), gTilde ^ i) := by ring
        _ = h * (1 - gTilde ^ (m + 1)) := by rw [hgeom]
        _ = h - h * gTilde ^ (m + 1) := by ring
    have hgt0 : MvPolynomial.eval 0 gTilde = 0 := by
      simp only [gTilde, map_sub, map_one, map_mul, eval_C]
      rw [inv_mul_cancel₀ hg0, sub_self]
    have htrunc_rem : truncateTotalDegree m (h * gTilde ^ (m + 1)) = 0 := by
      ext s
      rw [coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero]
      split_ifs with hs
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        have hdeg_add : ab.1.degree + ab.2.degree = s.degree := by
          rw [← hab, map_add]
        have h2lt : ab.2.degree < m + 1 := by omega
        rw [coeff_pow_eq_zero_of_eval_zero hgt0 (m + 1) ab.2 h2lt, mul_zero]
      · rfl
    have hQ : pseudoQuotient (g * h) g = h := by
      simp only [pseudoQuotient]
      change truncateTotalDegree m (C β⁻¹ * (g * h) * ∑ i ∈ Finset.range (m + 1), gTilde ^ i) = h
      rw [hprod, truncateTotalDegree_sub, htrunc_rem, sub_zero,
        MvPolynomial.truncateTotalDegree_eq_self (le_of_eq hm_eq)]
    rw [hQ, sub_self]
  · intro h0
    exact ⟨pseudoQuotient f g, sub_eq_zero.mp h0⟩

/-- Translated divisibility equivalence: for nonzero $f, g$ over a field $K$ and any
$\alpha \in K^n$ with $g(\alpha) \neq 0$, $g \mid f$ iff
$\mathrm{shift}\ \alpha\ f - \mathrm{shift}\ \alpha\ g \cdot Q_\alpha = 0$ where
$Q_\alpha = \mathrm{pseudoQuotientAt}\ \alpha\ f\ g$. -/
theorem dvd_iff_shift_pseudoQuotientAt {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) {f g : MvPolynomial (Fin n) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hgα : MvPolynomial.eval α g ≠ 0) :
    g ∣ f ↔
      MvPolynomial.shift α f - MvPolynomial.shift α g * pseudoQuotientAt α f g = 0 := by
  have hshift_inv : ∀ p : MvPolynomial (Fin n) K,
      MvPolynomial.shift (-α) (MvPolynomial.shift α p) = p := fun p => by
    have hcomp : (MvPolynomial.shift (-α)).toRingHom.comp (MvPolynomial.shift α).toRingHom =
        RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun r => by simp [MvPolynomial.shift]) fun i => by
        simp [MvPolynomial.shift]
    exact RingHom.congr_fun hcomp p
  have hshift_dvd : g ∣ f ↔ MvPolynomial.shift α g ∣ MvPolynomial.shift α f := by
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨MvPolynomial.shift α h, by rw [map_mul]⟩
    · rintro ⟨h, hh⟩
      refine ⟨MvPolynomial.shift (-α) h, ?_⟩
      have h1 := congrArg (MvPolynomial.shift (-α)) hh
      simpa only [map_mul, hshift_inv] using h1
  have hsf : MvPolynomial.shift α f ≠ 0 := fun h0 => hf (by
    have h1 := congrArg (MvPolynomial.shift (-α)) h0
    simpa only [map_zero, hshift_inv] using h1)
  have hsg : MvPolynomial.shift α g ≠ 0 := fun h0 => hg (by
    have h1 := congrArg (MvPolynomial.shift (-α)) h0
    simpa only [map_zero, hshift_inv] using h1)
  have hsg0 : MvPolynomial.eval 0 (MvPolynomial.shift α g) ≠ 0 := by
    rw [MvPolynomial.eval_shift]; simpa using hgα
  rw [hshift_dvd, pseudoQuotientAt]
  exact dvd_iff_sub_mul_pseudoQuotient hsf hsg hsg0

end CslibFrontier.Computability.Circuit.Arithmetic.Divisibility

end
