/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPiCombinators

/-!
# Kung--Sieveking Constant-Depth Monic Divisibility Testing

This module formalizes the constant-product-depth reduction from univariate monic polynomial
divisibility testing to polynomial identity testing in
`namespace CslibFrontier.Computability.Circuit.Arithmetic`:
reversing monic polynomials $A(y)$ of degree $d_1$ and $B(y)$ of degree $d_2$ at $z = y^{-1}$ and
truncating the geometric power-series inverse of $A_{\mathrm{rev}}(z)$ yields a candidate quotient
$Q_{\mathrm{cand}}(y)$ in product-depth $1$, so that the remainder polynomial
$B(y) - Q_{\mathrm{cand}}(y) A(y)$ has product-depth $2$ and vanishes identically if and only if
$A(y) \mid B(y)$.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.monicOfCoeffs`:
  monic polynomial $y^d + \sum_{i < d} c_i y^i$.
* `CslibFrontier.Computability.Circuit.Arithmetic.monicDivQuotRev`,
  `CslibFrontier.Computability.Circuit.Arithmetic.monicDivRemainderPoly`:
  reversed power-series quotient and exact divisibility-testing remainder polynomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.monicDivTestInputs`,
  `CslibFrontier.Computability.Circuit.Arithmetic.monicDivTestCost`,
  `CslibFrontier.Computability.Circuit.Arithmetic.monicDivTestUniversalFormula`,
  `CslibFrontier.Computability.Circuit.Arithmetic.monicDivTestFormula`,
  `CslibFrontier.Computability.Circuit.Arithmetic.monicDivTestCircuit`:
  universal and composed constant-depth divisibility-testing formulas and circuits.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.monic_monicOfCoeffs`,
  `CslibFrontier.Computability.Circuit.Arithmetic.natDegree_monicOfCoeffs`:
  monicity and exact degree.
* `CslibFrontier.Computability.Circuit.Arithmetic.monicDivRemainderPoly_eq_zero_iff_dvd`:
  exact equivalence `monicDivRemainderPoly a b = 0 ↔ monicOfCoeffs a ∣ monicOfCoeffs b` over
  arbitrary commutative rings.
* `CslibFrontier.Computability.Circuit.Arithmetic.polynomial_monicDivTestFormula`,
  `CslibFrontier.Computability.Circuit.Arithmetic.polynomial_monicDivTestCircuit`,
  `CslibFrontier.Computability.Circuit.Arithmetic.productDepth_monicDivTestFormula_le`,
  `CslibFrontier.Computability.Circuit.Arithmetic.nodeCount_monicDivTestFormula_le`,
  `CslibFrontier.Computability.Circuit.Arithmetic.productDepth_monicDivTestCircuit_le`,
  `CslibFrontier.Computability.Circuit.Arithmetic.depth_monicDivTestCircuit_le`,
  `CslibFrontier.Computability.Circuit.Arithmetic.wireSize_monicDivTestCircuit_le`:
  correctness and complexity bounds.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

/-- Monic univariate polynomial `X ^ d + ∑ i : Fin d, C (c i) * X ^ i`. -/
noncomputable def monicOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) : Polynomial R :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem monic_monicOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) :
    (monicOfCoeffs c).Monic := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [monicOfCoeffs]
  · refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    exact sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)

@[simp] theorem natDegree_monicOfCoeffs {R : Type*} [Semiring R] [Nontrivial R] {d : ℕ}
    (c : Fin d → R) :
    (monicOfCoeffs c).natDegree = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [monicOfCoeffs]
  · refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    refine Polynomial.degree_add_eq_left_of_degree_lt ?_ |>.trans (Polynomial.degree_X_pow d)
    rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    exact sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)

theorem coeff_monicOfCoeffs {R : Type*} [Semiring R] {d : ℕ} (c : Fin d → R) (m : ℕ) :
    (monicOfCoeffs c).coeff m =
      if hm : m < d then c ⟨m, hm⟩ else if m = d then 1 else 0 := by
  simp only [monicOfCoeffs, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
  by_cases hlt : m < d
  · rw [dite_eq_left hlt, ite_eq_right (by omega : m ≠ d), zero_add, sum_eq_single ⟨m, hlt⟩]
    · simp
    · intro i _ hne
      exact ite_eq_right fun hval => hne (Fin.ext hval.symm)
    · intro hnot
      exact False.elim (hnot (mem_univ _))
  · rw [dite_eq_right hlt]
    by_cases heq : m = d
    · rw [ite_eq_left heq, sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega), add_zero]
    · rw [ite_eq_right heq, zero_add]
      exact sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)

/-- Reversed power-series quotient polynomial `B_rev(z) * ∑_{ℓ=0}^{d₂ - d₁} E_A(z)^ℓ`. -/
noncomputable def monicDivQuotRev {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin d₁ → R) (b : Fin d₂ → R) : Polynomial R :=
  let k := d₂ - d₁
  let EA : Polynomial R := ∑ i : Fin d₁, Polynomial.C (-a i) * Polynomial.X ^ (d₁ - (i : ℕ))
  let Brev : Polynomial R :=
    1 + ∑ j : Fin d₂, Polynomial.C (b j) * Polynomial.X ^ (d₂ - (j : ℕ))
  Brev * ∑ ℓ ∈ range (k + 1), EA ^ ℓ

/-- Exact divisibility-testing remainder polynomial: equals `B(y) - Q_cand(y) * A(y)` when
`d₁ ≤ d₂`, and `B(y)` when `d₂ < d₁`. -/
noncomputable def monicDivRemainderPoly {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin d₁ → R) (b : Fin d₂ → R) : Polynomial R :=
  if d₁ ≤ d₂ then
    let k := d₂ - d₁
    let Qcand : Polynomial R :=
      ∑ s ∈ range (k + 1),
        Polynomial.C ((monicDivQuotRev a b).coeff s) * Polynomial.X ^ (k - s)
    monicOfCoeffs b - Qcand * monicOfCoeffs a
  else
    monicOfCoeffs b

private theorem coeff_pow_eq_zero_of_zero {R : Type*} [Semiring R] {E : Polynomial R}
    (hE0 : E.coeff 0 = 0) : ∀ (k r : ℕ), r < k → (E ^ k).coeff r = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, r, hr => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine sum_eq_zero fun uv huv => ?_
      have huv_eq := mem_antidiagonal.1 huv
      rcases eq_or_ne uv.2 0 with hv0 | hv0
      · rw [hv0, hE0, mul_zero]
      · rw [coeff_pow_eq_zero_of_zero hE0 k uv.1 (by omega), zero_mul]

/-- **Kung--Sieveking divisibility equivalence.** Over any commutative ring `R`,
`monicDivRemainderPoly a b = 0` if and only if `monicOfCoeffs a` divides `monicOfCoeffs b`. -/
theorem monicDivRemainderPoly_eq_zero_iff_dvd {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin d₁ → R) (b : Fin d₂ → R) :
    monicDivRemainderPoly a b = 0 ↔ monicOfCoeffs a ∣ monicOfCoeffs b := by
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  by_cases hd : d₁ ≤ d₂
  · rw [monicDivRemainderPoly, ite_eq_left hd]
    constructor
    · intro h0
      exact ⟨_, (sub_eq_zero.1 h0).trans (mul_comm _ _)⟩
    · rintro ⟨Q, hQ⟩
      have hA_mon := monic_monicOfCoeffs a
      have hB_mon := monic_monicOfCoeffs b
      have hQ_ne : Q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hQ
        exact hB_mon.ne_zero hQ
      have hdeg_eq : d₂ = d₁ + Q.natDegree := by
        have h1 := congrArg Polynomial.natDegree hQ
        rw [natDegree_monicOfCoeffs b, hA_mon.natDegree_mul' hQ_ne, natDegree_monicOfCoeffs a] at h1
        exact h1
      set k := d₂ - d₁
      have hQdeg : Q.natDegree = k := by omega
      set EA : Polynomial R :=
        ∑ i : Fin d₁, Polynomial.C (-a i) * Polynomial.X ^ (d₁ - (i : ℕ))
      set Arev : Polynomial R := 1 - EA
      set Brev : Polynomial R :=
        1 + ∑ j : Fin d₂, Polynomial.C (b j) * Polynomial.X ^ (d₂ - (j : ℕ))
      set Qrev : Polynomial R :=
        ∑ s ∈ range (k + 1), Polynomial.C (Q.coeff (k - s)) * Polynomial.X ^ s
      have hEA0 : EA.coeff 0 = 0 := by
        simp only [EA, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        exact sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)
      have hArev_coeff (r : ℕ) :
          Arev.coeff r = if r ≤ d₁ then (monicOfCoeffs a).coeff (d₁ - r) else 0 := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [Arev, hEA0, coeff_monicOfCoeffs]
        · rw [show Arev = 1 - EA from rfl, Polynomial.coeff_sub, Polynomial.coeff_one,
            ite_eq_right hr0, zero_sub]
          simp only [EA, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          split_ifs with hrd₁
          · have hlt : d₁ - r < d₁ := by omega
            rw [coeff_monicOfCoeffs, dite_eq_left hlt, sum_eq_single ⟨d₁ - r, hlt⟩]
            · simp [show d₁ - (d₁ - r) = r by omega]
            · intro i _ hne
              exact ite_eq_right fun hval => hne (Fin.ext (by dsimp; have := i.2; omega))
            · intro hnot
              exact False.elim (hnot (mem_univ _))
          · rw [sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega), neg_zero]
      have hBrev_coeff (m : ℕ) (hm : m ≤ d₂) :
          Brev.coeff m = (monicOfCoeffs b).coeff (d₂ - m) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [Brev, Polynomial.coeff_add, Polynomial.coeff_one, ↓reduceIte,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          rw [sum_eq_zero fun j _ => ite_eq_right (by have := j.2; omega),
            add_zero, Nat.sub_zero, coeff_monicOfCoeffs, dite_eq_right (lt_irrefl d₂),
            ite_eq_left rfl]
        · rw [show Brev = _ from rfl, Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right hm0,
            zero_add]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          have hlt : d₂ - m < d₂ := by omega
          rw [coeff_monicOfCoeffs, dite_eq_left hlt, sum_eq_single ⟨d₂ - m, hlt⟩]
          · simp [show d₂ - (d₂ - m) = m by omega]
          · intro j _ hne
            exact ite_eq_right fun hval => hne (Fin.ext (by dsimp; have := j.2; omega))
          · intro hnot
            exact False.elim (hnot (mem_univ _))
      have hQrev_coeff (s : ℕ) :
          Qrev.coeff s = if s ≤ k then Q.coeff (k - s) else 0 := by
        simp only [Qrev, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
        split_ifs with h1 h2 <;> first | rfl | omega
      have hBrev_eq_mul (s : ℕ) (hs : s ≤ k) :
          (Brev - Qrev * Arev).coeff s = 0 := by
        rw [Polynomial.coeff_sub, hBrev_coeff s (by omega), hQ, mul_comm (monicOfCoeffs a) Q,
          Polynomial.coeff_mul, Polynomial.coeff_mul, sub_eq_zero]
        have htrim1 : ∑ uv ∈ antidiagonal (d₂ - s), Q.coeff uv.1 * (monicOfCoeffs a).coeff uv.2 =
            ∑ uv ∈ antidiagonal (d₂ - s) with uv.1 ≤ k ∧ uv.2 ≤ d₁,
              Q.coeff uv.1 * (monicOfCoeffs a).coeff uv.2 := by
          symm
          refine sum_subset (filter_subset _ _) fun uv huv hnot => ?_
          rw [mem_filter] at hnot
          push Not at hnot
          by_cases h1 : uv.1 ≤ k
          · have h2 : d₁ < uv.2 := hnot huv h1
            rw [coeff_monicOfCoeffs, dite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        have htrim2 : ∑ pq ∈ antidiagonal s, Qrev.coeff pq.1 * Arev.coeff pq.2 =
            ∑ pq ∈ antidiagonal s with pq.2 ≤ d₁, Qrev.coeff pq.1 * Arev.coeff pq.2 := by
          symm
          refine sum_subset (filter_subset _ _) fun pq hpq hnot => ?_
          rw [mem_filter] at hnot
          have h2 : ¬ pq.2 ≤ d₁ := fun hle => hnot ⟨hpq, hle⟩
          rw [hArev_coeff pq.2, ite_eq_right h2, mul_zero]
        rw [htrim1, htrim2]
        symm
        refine sum_bij (fun pq _ => (k - pq.1, d₁ - pq.2)) ?_ ?_ ?_ ?_
        · intro pq hpq
          obtain ⟨hpq_eq, hpq2⟩ := mem_filter.1 hpq
          rw [mem_antidiagonal] at hpq_eq
          exact mem_filter.2 ⟨mem_antidiagonal.2 (by omega), by omega, by omega⟩
        · intro p1 hp1 p2 hp2 h
          obtain ⟨e1, h12⟩ := mem_filter.1 hp1
          obtain ⟨e2, h22⟩ := mem_filter.1 hp2
          rw [mem_antidiagonal] at e1 e2
          have c1 : k - p1.1 = k - p2.1 := (Prod.mk.inj h).1
          have c2 : d₁ - p1.2 = d₁ - p2.2 := (Prod.mk.inj h).2
          ext <;> omega
        · intro uv huv
          obtain ⟨huv_eq, huv1, huv2⟩ := mem_filter.1 huv
          rw [mem_antidiagonal] at huv_eq
          exact ⟨(k - uv.1, d₁ - uv.2),
            mem_filter.2 ⟨mem_antidiagonal.2 (by omega), by omega⟩,
            Prod.ext (by omega) (by omega)⟩
        · intro pq hpq
          obtain ⟨hpq_eq, hpq2⟩ := mem_filter.1 hpq
          rw [mem_antidiagonal] at hpq_eq
          rw [hQrev_coeff pq.1, ite_eq_left (by omega), hArev_coeff pq.2, ite_eq_left hpq2]
      set G : Polynomial R := ∑ ℓ ∈ range (k + 1), EA ^ ℓ
      have hcoeff_eq (s : ℕ) (hs : s ≤ k) :
          (monicDivQuotRev a b).coeff s = Q.coeff (k - s) := by
        have hzero : ((Brev - Qrev * Arev) * G).coeff s = 0 := by
          rw [Polynomial.coeff_mul]
          refine sum_eq_zero fun uv huv => ?_
          have huv_eq := mem_antidiagonal.1 huv
          rw [hBrev_eq_mul uv.1 (by omega), zero_mul]
        have hAG : Arev * G = 1 - EA ^ (k + 1) := by
          simpa [Arev, G, mul_comm] using mul_neg_geom_sum EA (k + 1)
        have hEAk : (Qrev * EA ^ (k + 1)).coeff s = 0 := by
          rw [Polynomial.coeff_mul]
          refine sum_eq_zero fun uv huv => ?_
          have huv_eq := mem_antidiagonal.1 huv
          rw [coeff_pow_eq_zero_of_zero hEA0 (k + 1) uv.2 (by omega), mul_zero]
        have h1 : (Brev * G - Qrev * (Arev * G)).coeff s = 0 := by
          simpa [sub_mul, mul_assoc] using hzero
        rw [hAG, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_sub, hEAk,
          sub_zero, sub_eq_zero] at h1
        change (Brev * G).coeff s = _
        rw [h1, hQrev_coeff s, ite_eq_left hs]
      have hQcand :
          (∑ s ∈ range (k + 1),
            Polynomial.C ((monicDivQuotRev a b).coeff s) * Polynomial.X ^ (k - s)) = Q := by
        have href :
            (∑ s ∈ range (k + 1),
              Polynomial.C ((monicDivQuotRev a b).coeff s) * Polynomial.X ^ (k - s)) =
              ∑ r ∈ range (k + 1), Polynomial.C (Q.coeff r) * Polynomial.X ^ r := by
          calc _ = ∑ s ∈ range (k + 1), Polynomial.C (Q.coeff (k - s)) * Polynomial.X ^ (k - s) :=
                sum_congr rfl fun s hs => by rw [hcoeff_eq s (mem_range_succ_iff.1 hs)]
            _ = ∑ r ∈ range (k + 1), Polynomial.C (Q.coeff r) * Polynomial.X ^ r :=
                sum_range_reflect (fun r => Polynomial.C (Q.coeff r) * Polynomial.X ^ r) (k + 1)
        rw [href]
        simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
        exact (Polynomial.as_sum_range' Q (k + 1) (by omega)).symm
      dsimp only
      rw [hQcand, hQ, mul_comm, sub_self]
  · rw [monicDivRemainderPoly, ite_eq_right hd]
    have hB_ne : monicOfCoeffs b ≠ 0 := (monic_monicOfCoeffs b).ne_zero
    refine ⟨fun h0 => absurd h0 hB_ne, fun ⟨Q, hQ⟩ => False.elim ?_⟩
    have hQ_ne : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hB_ne hQ
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [natDegree_monicOfCoeffs b, (monic_monicOfCoeffs a).natDegree_mul' hQ_ne,
      natDegree_monicOfCoeffs a] at hdeg
    omega

/-- Functoriality of `monicDivRemainderPoly` under any ring homomorphism. -/
theorem map_monicDivRemainderPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d₁ d₂ : ℕ} (a : Fin d₁ → R) (b : Fin d₂ → R) :
    (monicDivRemainderPoly a b).map φ = monicDivRemainderPoly (φ ∘ a) (φ ∘ b) := by
  have hmonA : (monicOfCoeffs a).map φ = monicOfCoeffs (φ ∘ a) := by
    simp [monicOfCoeffs, Polynomial.map_sum]
  have hmonB : (monicOfCoeffs b).map φ = monicOfCoeffs (φ ∘ b) := by
    simp [monicOfCoeffs, Polynomial.map_sum]
  have hquot : (monicDivQuotRev (d₁ := d₁) (d₂ := d₂) a b).map φ =
      monicDivQuotRev (φ ∘ a) (φ ∘ b) := by
    simp [monicDivQuotRev, Polynomial.map_sum]
  unfold monicDivRemainderPoly
  split_ifs with hd
  · dsimp only
    rw [Polynomial.map_sub, Polynomial.map_mul, hmonA, hmonB, ← hquot]
    congr 2
    simp [Polynomial.map_sum, Polynomial.coeff_map]
  · exact hmonB

theorem natDegree_monicDivRemainderPoly_le {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin d₁ → R) (b : Fin d₂ → R) :
    (monicDivRemainderPoly a b).natDegree ≤ d₂ := by
  unfold monicDivRemainderPoly
  split_ifs with h12
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
        rw [coeff_monicOfCoeffs, dite_eq_right (by omega), ite_eq_right (by omega)]
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hQ : (∑ s ∈ range (d₂ - d₁ + 1),
          Polynomial.C ((monicDivQuotRev a b).coeff s) * Polynomial.X ^ (d₂ - d₁ - s)).natDegree ≤
          d₂ - d₁ :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
      have hA : (monicOfCoeffs a).natDegree ≤ d₁ :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
          rw [coeff_monicOfCoeffs, dite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [coeff_monicOfCoeffs, dite_eq_right (by omega), ite_eq_right (by omega)]

theorem degreeOf_coeff_monicDivRemainderPoly_le {F : Type*} [CommRing F] {σ : Type*}
    (x : σ) {d₁ d₂ D : ℕ}
    {a : Fin d₁ → MvPolynomial σ F} {b : Fin d₂ → MvPolynomial σ F}
    (ha : ∀ i, (a i).degreeOf x ≤ D) (hb : ∀ j, (b j).degreeOf x ≤ D) (k : ℕ) :
    ((monicDivRemainderPoly a b).coeff k).degreeOf x ≤ ((d₂ - d₁) + 2) * D := by
  have hpoly_mul : ∀ (p q : Polynomial (MvPolynomial σ F)) (Bp Bq : ℕ),
      (∀ r, (p.coeff r).degreeOf x ≤ Bp) → (∀ r, (q.coeff r).degreeOf x ≤ Bq) →
      ∀ r, ((p * q).coeff r).degreeOf x ≤ Bp + Bq := by
    intro p q Bp Bq hp hq r
    rw [Polynomial.coeff_mul]
    refine (MvPolynomial.degreeOf_sum_le x _ _).trans (Finset.sup_le fun uv _ => ?_)
    exact (MvPolynomial.degreeOf_mul_le x (p.coeff uv.1) (q.coeff uv.2)).trans
      (Nat.add_le_add (hp uv.1) (hq uv.2))
  have hmon_le : ∀ {m : ℕ} {c : Fin m → MvPolynomial σ F}, (∀ i, (c i).degreeOf x ≤ D) →
      ∀ r, ((monicOfCoeffs c).coeff r).degreeOf x ≤ D := by
    intro m c hc r
    rw [coeff_monicOfCoeffs]
    split_ifs with h1 h2
    · exact hc ⟨r, h1⟩
    · simp
    · simp
  unfold monicDivRemainderPoly
  split_ifs with h12
  · rw [Polynomial.coeff_sub, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le x _ _).trans (max_le ?_ ?_)
    · exact (hmon_le hb k).trans (by nlinarith)
    · rw [MvPolynomial.degreeOf_neg]
      have hquot : ∀ s, ((monicDivQuotRev a b).coeff s).degreeOf x ≤ ((d₂ - d₁) + 1) * D := by
        intro s
        unfold monicDivQuotRev; dsimp only
        refine (hpoly_mul _ _ D ((d₂ - d₁) * D) (fun r => ?_) (fun r => ?_) s).trans_eq (by ring)
        · rw [Polynomial.coeff_add, Polynomial.coeff_one]
          refine (MvPolynomial.degreeOf_add_le x _ _).trans (max_le (by split_ifs <;> simp) ?_)
          rw [Polynomial.finsetSum_coeff]
          refine (MvPolynomial.degreeOf_sum_le x _ _).trans (Finset.sup_le fun j _ => ?_)
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          split_ifs
          · exact hb j
          · simp
        · rw [Polynomial.finsetSum_coeff]
          refine (MvPolynomial.degreeOf_sum_le x _ _).trans (Finset.sup_le fun ℓ hℓ => ?_)
          have hℓ_le : ℓ ≤ d₂ - d₁ := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
          have hEA : ∀ r, ((∑ i : Fin d₁,
              Polynomial.C (-a i) * Polynomial.X ^ (d₁ - (i : ℕ))).coeff r).degreeOf x ≤ D := by
            intro r
            rw [Polynomial.finsetSum_coeff]
            refine (MvPolynomial.degreeOf_sum_le x _ _).trans (Finset.sup_le fun i _ => ?_)
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            split_ifs
            · rw [MvPolynomial.degreeOf_neg]; exact ha i
            · simp
          have hpow : ∀ u r, (((∑ i : Fin d₁,
              Polynomial.C (-a i) * Polynomial.X ^ (d₁ - (i : ℕ))) ^ u).coeff r).degreeOf x ≤
              u * D := by
            intro u
            induction u with
            | zero => intro r; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
            | succ u ih =>
              intro r; rw [pow_succ]
              exact (hpoly_mul _ _ (u * D) D ih hEA r).trans_eq (by ring)
          exact (hpow ℓ r).trans (Nat.mul_le_mul_right D hℓ_le)
      refine (hpoly_mul _ _ (((d₂ - d₁) + 1) * D) D (fun r => ?_) (hmon_le ha) k).trans_eq
        (by ring)
      rw [Polynomial.finsetSum_coeff]
      refine (MvPolynomial.degreeOf_sum_le x _ _).trans (Finset.sup_le fun s _ => ?_)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs
      · exact hquot s
      · simp
  · exact (hmon_le hb k).trans (by nlinarith)

/-- Pack `(y, a, b)` into `Fin (d₁ + d₂ + 1)` with `y` as the last coordinate. -/
@[expose]
def monicDivTestInputs {α : Type*} {d₁ d₂ : ℕ} (y : α) (a : Fin d₁ → α) (b : Fin d₂ → α) :
    Fin (d₁ + d₂ + 1) → α :=
  Fin.lastCases y (Fin.append a b)

@[simp] theorem monicDivTestInputs_last {α : Type*} {d₁ d₂ : ℕ} (y : α) (a : Fin d₁ → α)
    (b : Fin d₂ → α) : monicDivTestInputs y a b (Fin.last (d₁ + d₂)) = y := by
  simp [monicDivTestInputs]

@[simp] theorem monicDivTestInputs_left {α : Type*} {d₁ d₂ : ℕ} (y : α) (a : Fin d₁ → α)
    (b : Fin d₂ → α) (i : Fin d₁) :
    monicDivTestInputs y a b (Fin.castAdd d₂ i).castSucc = a i := by
  simp [monicDivTestInputs]

@[simp] theorem monicDivTestInputs_right {α : Type*} {d₁ d₂ : ℕ} (y : α) (a : Fin d₁ → α)
    (b : Fin d₂ → α) (j : Fin d₂) :
    monicDivTestInputs y a b (Fin.natAdd d₁ j.castSucc) = b j := by
  rw [← Fin.castSucc_natAdd, monicDivTestInputs, Fin.lastCases_castSucc, Fin.append_right]

/-- Node-count upper bound for `monicDivTestUniversalFormula`. -/
@[expose] def monicDivTestCost (d₁ d₂ : ℕ) : ℕ :=
  (d₁ + d₂ + 3) ^ 8

theorem monicDivTestCost_le_pow {d₁ d₂ M : ℕ} (h : d₁ + d₂ + 3 ≤ M) :
    monicDivTestCost d₁ d₂ ≤ M ^ 8 :=
  Nat.pow_le_pow_left h 8

/-- Universal `SPFormula` on `d₁ + d₂ + 1` variables (`a_0, …, a_{d₁-1}, b_0, …, b_{d₂-1}, y`)
computing `monicDivRemainderPoly a b` evaluated at `y`. -/
noncomputable def monicDivTestUniversalFormula {F : Type*} [Field F] (d₁ d₂ : ℕ)
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1)) : SPFormula F (d₁ + d₂ + 1) :=
  let M_in := d₁ + d₂ + 1
  let yF : SPFormula F M_in := .input (Fin.last (d₁ + d₂))
  let aF (i : Fin d₁) : SPFormula F M_in := .input ((Fin.castAdd d₂ i).castSucc)
  let bF (j : Fin d₂) : SPFormula F M_in := .input ((Fin.natAdd d₁ j).castSucc)
  let yPow (r : ℕ) : SPFormula F M_in := SPFormula.prodOn (range r) fun _ => yF
  let AF : SPFormula F M_in :=
    SPFormula.add ![1, 1]
      ![yPow d₁,
        SPFormula.sumOn univ (fun _ : Fin d₁ => (1 : F)) fun i =>
          SPFormula.mul ![aF i, yPow (i : ℕ)]]
  let BF : SPFormula F M_in :=
    SPFormula.add ![1, 1]
      ![yPow d₂,
        SPFormula.sumOn univ (fun _ : Fin d₂ => (1 : F)) fun j =>
          SPFormula.mul ![bF j, yPow (j : ℕ)]]
  if d₁ ≤ d₂ then
    let k := d₂ - d₁
    let nodesZ := hchar.natNodes (r := d₂ + (d₂ - d₁) * d₁) (by omega)
    let qCoeffF (s : ℕ) : SPFormula F M_in :=
      interpScalarFormula nodesZ s fun ζ =>
        let EAt : SPFormula F M_in :=
          SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ))) aF
        let BAt : SPFormula F M_in :=
          SPFormula.add ![1, 1]
            ![SPFormula.const 1,
              SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ))) bF]
        let geomAt : SPFormula F M_in :=
          SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
            SPFormula.prodOn (range ℓ) fun _ => EAt
        SPFormula.mul ![BAt, geomAt]
    let QcandF : SPFormula F M_in :=
      SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun s =>
        SPFormula.mul ![qCoeffF s, yPow (k - s)]
    SPFormula.add ![1, -1] ![BF, SPFormula.mul ![QcandF, AF]]
  else
    BF

theorem polynomial_monicDivTestUniversalFormula {F : Type*} [Field F] (d₁ d₂ : ℕ)
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1)) :
    lastVariableEquiv F (d₁ + d₂) (monicDivTestUniversalFormula d₁ d₂ hchar).polynomial =
      monicDivRemainderPoly
        (fun i : Fin d₁ => X (Fin.castAdd d₂ i))
        (fun j : Fin d₂ => X (Fin.natAdd d₁ j)) := by
  let M_in := d₁ + d₂ + 1
  set aP : Fin d₁ → MvPolynomial (Fin M_in) F := fun i => X ((Fin.castAdd d₂ i).castSucc)
  set bP : Fin d₂ → MvPolynomial (Fin M_in) F := fun j => X ((Fin.natAdd d₁ j).castSucc)
  have hyPow (r : ℕ) :
      lastVariableEquiv F (d₁ + d₂)
        (SPFormula.prodOn (range r)
          fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F M_in)).polynomial =
        Polynomial.X ^ r := by
    simp [SPFormula.polynomial_prodOn, lastVariableEquiv_X_last]
  have hAF :
      lastVariableEquiv F (d₁ + d₂)
        (SPFormula.add ![1, 1]
          ![SPFormula.prodOn (range d₁) fun _ => .input (Fin.last (d₁ + d₂)),
            SPFormula.sumOn univ (fun _ : Fin d₁ => (1 : F)) fun i =>
              SPFormula.mul ![.input ((Fin.castAdd d₂ i).castSucc),
                SPFormula.prodOn (range (i : ℕ)) fun _ => .input (Fin.last (d₁ +
                  d₂))]]).polynomial =
        monicOfCoeffs (fun i : Fin d₁ => X (Fin.castAdd d₂ i)) := by
    simp only [SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, one_mul, SPFormula.polynomial_sumOn, SPFormula.polynomial_mul,
      Fin.prod_univ_two, SPFormula.polynomial_input, map_add, map_sum, map_mul, hyPow,
      lastVariableEquiv_X_castSucc, monicOfCoeffs]
  have hBF :
      lastVariableEquiv F (d₁ + d₂)
        (SPFormula.add ![1, 1]
          ![SPFormula.prodOn (range d₂) fun _ => .input (Fin.last (d₁ + d₂)),
            SPFormula.sumOn univ (fun _ : Fin d₂ => (1 : F)) fun j =>
              SPFormula.mul ![.input ((Fin.natAdd d₁ j).castSucc),
                SPFormula.prodOn (range (j : ℕ)) fun _ => .input (Fin.last (d₁ +
                  d₂))]]).polynomial =
        monicOfCoeffs (fun j : Fin d₂ => X (Fin.natAdd d₁ j)) := by
    simp only [SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, one_mul, SPFormula.polynomial_sumOn, SPFormula.polynomial_mul,
      Fin.prod_univ_two, SPFormula.polynomial_input, map_add, map_sum, map_mul, hyPow,
      lastVariableEquiv_X_castSucc, monicOfCoeffs]
  unfold monicDivTestUniversalFormula monicDivRemainderPoly
  dsimp only
  split_ifs with hd
  · let k := d₂ - d₁
    have hdeg_quot : (monicDivQuotRev aP bP).natDegree ≤ d₂ + (d₂ - d₁) * d₁ := by
      unfold monicDivQuotRev
      have hBdeg :
          (1 + ∑ j : Fin d₂, Polynomial.C (bP j) * Polynomial.X ^ (d₂ - (j : ℕ))).natDegree ≤
            d₂ := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hEAdeg :
          (∑ i : Fin d₁, Polynomial.C (-aP i) * Polynomial.X ^ (d₁ - (i : ℕ))).natDegree ≤ d₁ :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hGdeg :
          (∑ ℓ ∈ range (k + 1),
            (∑ i : Fin d₁, Polynomial.C (-aP i) *
              Polynomial.X ^ (d₁ - (i : ℕ))) ^ ℓ).natDegree ≤ (d₂ - d₁) * d₁ := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
        exact (Polynomial.natDegree_pow_le).trans
          (Nat.mul_le_mul (mem_range_succ_iff.1 hℓ) hEAdeg)
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hBdeg hGdeg)
    have hqCoeff (s : ℕ) :
        lastVariableEquiv F (d₁ + d₂)
          (interpScalarFormula
            (hchar.natNodes (r := d₂ + (d₂ - d₁) * d₁) (by omega)) s fun ζ =>
            SPFormula.mul
              ![SPFormula.add ![1, 1]
                  ![SPFormula.const 1,
                    SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                      fun j => .input ((Fin.natAdd d₁ j).castSucc)],
                SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
                  SPFormula.prodOn (range ℓ) fun _ =>
                    SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                      fun i => .input ((Fin.castAdd d₂ i).castSucc)]).polynomial =
          Polynomial.C ((monicDivQuotRev
            (fun i : Fin d₁ => X (Fin.castAdd d₂ i))
            (fun j : Fin d₂ => X (Fin.natAdd d₁ j))).coeff s) := by
      have hint :
          (interpScalarFormula
            (hchar.natNodes (r := d₂ + (d₂ - d₁) * d₁) (by omega)) s fun ζ =>
            SPFormula.mul
              ![SPFormula.add ![1, 1]
                  ![SPFormula.const 1,
                    SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                      fun j => .input ((Fin.natAdd d₁ j).castSucc)],
                SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
                  SPFormula.prodOn (range ℓ) fun _ =>
                    SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                      fun i => .input ((Fin.castAdd d₂ i).castSucc)]).polynomial =
            (monicDivQuotRev aP bP).coeff s := by
        refine polynomial_interpScalarFormula _ s hdeg_quot fun ζ => ?_
        simp only [monicDivQuotRev, SPFormula.polynomial_mul, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_add, Fin.sum_univ_two,
          SPFormula.polynomial_const, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn,
          SPFormula.polynomial_input, prod_const, card_range, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_one,
          one_mul, map_neg, map_pow, aP, bP]
        congr 1
        · congr 1
          exact sum_congr rfl fun j _ => mul_comm _ _
        · refine sum_congr rfl fun ℓ _ => ?_
          congr 1
          exact sum_congr rfl fun i _ => by ring
      rw [hint]
      have hlift : aP = (MvPolynomial.rename Fin.castSucc) ∘
          (fun i : Fin d₁ => X (Fin.castAdd d₂ i)) := by
        ext i; simp [aP]
      have hliftB : bP = (MvPolynomial.rename Fin.castSucc) ∘
          (fun j : Fin d₂ => X (Fin.natAdd d₁ j)) := by
        ext j; simp [bP]
      have hquot_map :
          monicDivQuotRev aP bP =
            (monicDivQuotRev
              (fun i : Fin d₁ => X (Fin.castAdd d₂ i))
              (fun j : Fin d₂ => X (Fin.natAdd d₁ j))).map
                (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin (d₁ +
                  d₂)) F →ₐ[F] _).toRingHom := by
        rw [hlift, hliftB]
        simp [monicDivQuotRev, Polynomial.map_sum]
      have hlast_rename (p : MvPolynomial (Fin (d₁ + d₂)) F) :
          lastVariableEquiv F (d₁ + d₂) (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
        have hhom :
            (lastVariableEquiv F (d₁ + d₂)).toRingHom.comp
              (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin (d₁ +
                d₂)) F →ₐ[F] _).toRingHom =
              Polynomial.C :=
          ringHom_ext (fun c => by simp) fun i => by simp [lastVariableEquiv_X_castSucc]
        simpa only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
          AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
          Function.comp_apply, RingHom.coe_coe] using RingHom.congr_fun hhom p
      rw [hquot_map, Polynomial.coeff_map]
      exact hlast_rename _
    have hsub_poly (f g : SPFormula F M_in) :
        (SPFormula.add ![1, -1] ![f, g]).polynomial = f.polynomial - g.polynomial := by
      simp [SPFormula.polynomial_add, Fin.sum_univ_two, sub_eq_add_neg]
    have hmul_poly (f g : SPFormula F M_in) :
        (SPFormula.mul ![f, g]).polynomial = f.polynomial * g.polynomial := by
      simp [SPFormula.polynomial_mul, Fin.prod_univ_two]
    rw [hsub_poly, map_sub, hBF, hmul_poly, map_mul, hAF, SPFormula.polynomial_sumOn, map_sum]
    congr 2
    refine sum_congr rfl fun s _ => ?_
    rw [map_one, one_mul, hmul_poly, map_mul, hqCoeff s, hyPow]
  · exact hBF

private noncomputable def monicPolyFormula {F : Type*} [One F] {d₁ d₂ d : ℕ}
    (f : Fin d → SPFormula F (d₁ + d₂ + 1)) : SPFormula F (d₁ + d₂ + 1) :=
  SPFormula.add ![1, 1]
    ![SPFormula.prodOn (range d) fun _ => .input (Fin.last (d₁ + d₂)),
      SPFormula.sumOn univ (fun _ : Fin d => (1 : F)) fun i =>
        SPFormula.mul ![f i,
          SPFormula.prodOn (range (i : ℕ)) fun _ => .input (Fin.last (d₁ + d₂))]]

private theorem productDepth_monicPolyFormula_le {F : Type*} [One F] {d₁ d₂ d : ℕ}
    (f : Fin d → SPFormula F (d₁ + d₂ + 1)) (hf : ∀ i, (f i).productDepth = 0) :
    (monicPolyFormula f).productDepth ≤ 2 := by
  have hyPow (r : ℕ) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).productDepth ≤ 1 :=
    SPFormula.productDepth_prodOn_le fun _ _ => le_rfl
  simp only [monicPolyFormula, SPFormula.productDepth_add, Finset.sup_le_iff, mem_univ,
    forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(hyPow d).trans (by omega), SPFormula.productDepth_sumOn_le _ fun i _ => ?_⟩
  rw [SPFormula.productDepth_mul]
  refine Nat.add_le_add_right ?_ 1
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by simp [hf i], hyPow i⟩

private theorem depth_monicPolyFormula_le {F : Type*} [One F] {d₁ d₂ d : ℕ}
    (f : Fin d → SPFormula F (d₁ + d₂ + 1)) (hf : ∀ i, (f i).depth = 0) :
    (monicPolyFormula f).depth ≤ 4 := by
  have hyPow (r : ℕ) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).depth ≤ 1 :=
    depth_prodOnFormula_le (D := 0) fun _ _ => le_rfl
  rw [monicPolyFormula, SPFormula.add, Formula.depth_gate]
  refine Nat.add_le_add_right ?_ 1
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(hyPow d).trans (by omega), depth_sumOnFormula_le _ (D := 2) fun i _ => ?_⟩
  rw [SPFormula.mul, Formula.depth_gate]
  refine Nat.add_le_add_right ?_ 1
  simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by simp [hf i], hyPow i⟩

theorem productDepth_monicDivTestUniversalFormula_le {F : Type*} [Field F] (d₁ d₂ : ℕ)
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1)) :
    (monicDivTestUniversalFormula d₁ d₂ hchar).productDepth ≤ 4 := by
  have hyPow (r : ℕ) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).productDepth ≤ 1 :=
    SPFormula.productDepth_prodOn_le fun _ _ => le_rfl
  unfold monicDivTestUniversalFormula
  dsimp only
  split_ifs with hd
  · rw [SPFormula.productDepth_add]
    refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (productDepth_monicPolyFormula_le (d := d₂)
        (fun j => .input ((Fin.natAdd d₁ j).castSucc)) fun _ => rfl).trans (by decide)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [SPFormula.productDepth_mul]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨SPFormula.productDepth_sumOn_le _ fun s _ => ?_,
        (productDepth_monicPolyFormula_le (d := d₁)
          (fun i => .input ((Fin.castAdd d₂ i).castSucc)) fun _ => rfl).trans (by decide)⟩
      rw [SPFormula.productDepth_mul]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨productDepth_interpScalarFormula_le _ s fun ζ => ?_,
        (hyPow (d₂ - d₁ - s)).trans (by omega)⟩
      rw [SPFormula.productDepth_mul]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_⟩
      · simp only [SPFormula.productDepth_add, Finset.sup_le_iff, mem_univ, forall_true_left,
          Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by simp,
          show _ ≤ 1 from Nat.le_trans (SPFormula.productDepth_sumOn_le _ fun _ _ => le_rfl)
            (by decide)⟩
      · refine SPFormula.productDepth_sumOn_le _ fun ℓ _ => ?_
        refine SPFormula.productDepth_prodOn_le (p := 0) fun _ _ => ?_
        exact SPFormula.productDepth_sumOn_le _ fun _ _ => le_rfl
  · exact (productDepth_monicPolyFormula_le (d := d₂)
      (fun j => .input ((Fin.natAdd d₁ j).castSucc)) fun _ => rfl).trans (by decide)

theorem depth_monicDivTestUniversalFormula_le {F : Type*} [Field F] (d₁ d₂ : ℕ)
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1)) :
    (monicDivTestUniversalFormula d₁ d₂ hchar).depth ≤ 9 := by
  have hyPow (r : ℕ) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).depth ≤ 1 :=
    depth_prodOnFormula_le (D := 0) fun _ _ => le_rfl
  unfold monicDivTestUniversalFormula
  dsimp only
  split_ifs with hd
  · rw [SPFormula.add, Formula.depth_gate]
    refine Nat.add_le_add_right ?_ 1
    simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨(depth_monicPolyFormula_le (d := d₂) _ fun _ => rfl).trans (by omega), ?_⟩
    rw [SPFormula.mul, Formula.depth_gate]
    refine Nat.add_le_add_right ?_ 1
    simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨depth_sumOnFormula_le _ (D := 6) fun s _ => ?_,
      (depth_monicPolyFormula_le (d := d₁) _ fun _ => rfl).trans (by omega)⟩
    rw [SPFormula.mul, Formula.depth_gate]
    refine Nat.add_le_add_right ?_ 1
    simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨depth_interpScalarFormula_le _ s (B := 4) fun ζ => ?_,
      (hyPow (d₂ - d₁ - s)).trans (by omega)⟩
    rw [SPFormula.mul, Formula.depth_gate]
    refine Nat.add_le_add_right ?_ 1
    simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_⟩
    · rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by simp [SPFormula.const, Formula.depth_gate],
        (depth_sumOnFormula_le _ (D := 0) fun _ _ => le_rfl).trans (by omega)⟩
    · refine depth_sumOnFormula_le _ (D := 2) fun ℓ _ => ?_
      refine depth_prodOnFormula_le (D := 1) fun _ _ => ?_
      exact depth_sumOnFormula_le _ (D := 0) fun _ _ => le_rfl
  · exact (depth_monicPolyFormula_le (d := d₂) _ fun _ => rfl).trans (by omega)

private theorem nodeCount_add_two {F : Type*} {N : ℕ} (c : Fin 2 → F)
    (f g : SPFormula F N) : (SPFormula.add c ![f, g]).nodeCount =
      f.nodeCount + g.nodeCount + 1 := by
  rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
  rfl

private theorem nodeCount_mul_two {F : Type*} {N : ℕ}
    (f g : SPFormula F N) : (SPFormula.mul ![f, g]).nodeCount = f.nodeCount + g.nodeCount + 1 := by
  rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
  rfl

private theorem nodeCount_monicPolyFormula_le {F : Type*} [One F] {d₁ d₂ d M : ℕ}
    (hdM : d + 2 ≤ M) (f : Fin d → SPFormula F (d₁ + d₂ + 1)) (hf : ∀ i, (f i).nodeCount = 1) :
    (monicPolyFormula f).nodeCount ≤ 2 * M ^ 2 := by
  have hyPow (r : ℕ) (hr : r ≤ M) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).nodeCount ≤ M + 1 := by
    rw [SPFormula.nodeCount_prodOn, Formula.nodeCount_input, sum_const, card_range,
      smul_eq_mul, mul_one]; omega
  rw [monicPolyFormula, nodeCount_add_two, SPFormula.nodeCount_sumOn]
  have h1 := hyPow d (by omega)
  have hsum : ∑ i : Fin d,
      (SPFormula.mul ![f i,
        SPFormula.prodOn (range (i : ℕ)) fun _ =>
          .input (Fin.last (d₁ + d₂))]).nodeCount ≤ d * (M + 3) := by
    calc _ ≤ ∑ _i : Fin d, (M + 3) := by
          refine sum_le_sum fun i _ => ?_
          rw [nodeCount_mul_two, hf i]
          have := hyPow i (by have := i.2; omega)
          omega
      _ = d * (M + 3) := by rw [sum_const, card_fin, smul_eq_mul]
  nlinarith

theorem nodeCount_monicDivTestUniversalFormula_le {F : Type*} [Field F] (d₁ d₂ : ℕ)
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1)) :
    (monicDivTestUniversalFormula d₁ d₂ hchar).nodeCount ≤ monicDivTestCost d₁ d₂ := by
  let M := d₁ + d₂ + 3
  have hMpos : 0 < M := by omega
  have hM3 : 3 ≤ M := by omega
  have hyPow (r : ℕ) (hr : r ≤ M) :
      (SPFormula.prodOn (range r)
        fun _ => (.input (Fin.last (d₁ + d₂)) : SPFormula F (d₁ + d₂ + 1))).nodeCount ≤ M + 1 := by
    rw [SPFormula.nodeCount_prodOn, Formula.nodeCount_input, sum_const, card_range,
      smul_eq_mul, mul_one]
    omega
  unfold monicDivTestUniversalFormula
  dsimp only
  split_ifs with hd
  · let k := d₂ - d₁
    rw [nodeCount_add_two, nodeCount_mul_two, SPFormula.nodeCount_sumOn]
    have hBF := nodeCount_monicPolyFormula_le (F := F) (d := d₂) (M := M) (by omega)
      (fun j => .input ((Fin.natAdd d₁ j).castSucc)) fun _ => rfl
    have hAF := nodeCount_monicPolyFormula_le (F := F) (d := d₁) (M := M) (by omega)
      (fun i => .input ((Fin.castAdd d₂ i).castSucc)) fun _ => rfl
    have hqCoeff (s : ℕ) :
        (interpScalarFormula
          (hchar.natNodes (r := d₂ + (d₂ - d₁) * d₁) (by omega)) s fun ζ =>
          SPFormula.mul
            ![SPFormula.add ![1, 1]
                ![SPFormula.const 1,
                  SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                    fun j => .input ((Fin.natAdd d₁ j).castSucc)],
              SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
                SPFormula.prodOn (range ℓ) fun _ =>
                  SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                    fun i => .input ((Fin.castAdd d₂ i).castSucc)]).nodeCount ≤ 2 * M ^ 5 := by
      have hbody : ∀ ζ : F,
          (SPFormula.mul
            ![SPFormula.add ![1, 1]
                ![SPFormula.const 1,
                  SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                    fun j => .input ((Fin.natAdd d₁ j).castSucc)],
              SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
                SPFormula.prodOn (range ℓ) fun _ =>
                  SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                    fun i => .input ((Fin.castAdd d₂ i).castSucc)]).nodeCount ≤ M ^ 3 + M := by
        intro ζ
        rw [nodeCount_mul_two]
        have hBAt :
            (SPFormula.add ![1, 1]
              ![SPFormula.const (1 : F),
                SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                  fun j => (.input ((Fin.natAdd d₁ j).castSucc) :
                    SPFormula F (d₁ + d₂ + 1))]).nodeCount = d₂ + 3 := by
          rw [nodeCount_add_two]
          simp [SPFormula.nodeCount_sumOn]
          omega
        have hEAt :
            (SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
              fun i => (.input ((Fin.castAdd d₂ i).castSucc) :
                SPFormula F (d₁ + d₂ + 1))).nodeCount = d₁ + 1 := by
          simp [SPFormula.nodeCount_sumOn]
        have hgeom :
            (SPFormula.sumOn (range (k + 1)) (fun _ => (1 : F)) fun ℓ =>
              SPFormula.prodOn (range ℓ) fun _ =>
                SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                  fun i => (.input ((Fin.castAdd d₂ i).castSucc) :
                    SPFormula F (d₁ + d₂ + 1))).nodeCount ≤ (k + 1) * (k * (d₁ + 1) + 1) + 1 := by
          rw [SPFormula.nodeCount_sumOn]
          have hterm : ∀ ℓ ∈ range (k + 1),
              (SPFormula.prodOn (range ℓ) fun _ =>
                SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                  fun i => (.input ((Fin.castAdd d₂ i).castSucc) :
                    SPFormula F (d₁ + d₂ + 1))).nodeCount ≤ k * (d₁ + 1) + 1 := by
            intro ℓ hℓ
            rw [SPFormula.nodeCount_prodOn, hEAt, sum_const, card_range, smul_eq_mul]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (mem_range_succ_iff.1 hℓ)) 1
          calc _ ≤ ∑ _ℓ ∈ range (k + 1), (k * (d₁ + 1) + 1) + 1 :=
                Nat.add_le_add_right (sum_le_sum hterm) 1
            _ = (k + 1) * (k * (d₁ + 1) + 1) + 1 := by
                rw [sum_const, card_range, smul_eq_mul]
        have hkd2 : k * (d₁ + 1) + 1 ≤ M ^ 2 := by
          have : k ≤ d₂ := Nat.sub_le d₂ d₁
          dsimp only [M]; nlinarith
        have hk3 : (k + 1) * (k * (d₁ + 1) + 1) ≤ (M - 2) * M ^ 2 :=
          Nat.mul_le_mul (by omega : k + 1 ≤ M - 2) hkd2
        have hM2_ge : 2 * M ^ 2 + M ^ 2 ≤ 3 * M ^ 2 := by omega
        have hcub : (M - 2) * M ^ 2 + 2 * M ^ 2 = M ^ 3 := by
          calc (M - 2) * M ^ 2 + 2 * M ^ 2 = (M - 2 + 2) * M ^ 2 := (Nat.add_mul _ _ _).symm
            _ = M * M ^ 2 := by rw [Nat.sub_add_cancel (by omega)]
            _ = M ^ 3 := by rw [← pow_succ']
        have hd₂_le : d₂ + 5 ≤ 2 * M ^ 2 := by dsimp only [M]; nlinarith
        omega
      have hnodes : d₂ + (d₂ - d₁) * d₁ + 1 ≤ M ^ 2 := by
        have : d₂ - d₁ ≤ d₂ := Nat.sub_le d₂ d₁
        dsimp only [M]; nlinarith
      calc _ ≤ (d₂ + (d₂ - d₁) * d₁ + 1) * (M ^ 3 + M) + 1 :=
            nodeCount_interpScalarFormula_le _ _ hbody
        _ ≤ M ^ 2 * (M ^ 3 + M) + 1 := by gcongr
        _ = M ^ 5 + M ^ 3 + 1 := by ring
        _ ≤ 2 * M ^ 5 := by
            have h35 : M ^ 3 + 1 ≤ M ^ 5 := by
              have h1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hMpos
              calc M ^ 3 + 1 ≤ 2 * M ^ 3 := by omega
                _ ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
                _ = M ^ 5 := by rw [← pow_add]
            omega
    have hQsum : ∑ s ∈ range (k + 1),
        (SPFormula.mul
          ![interpScalarFormula
              (hchar.natNodes (r := d₂ + (d₂ - d₁) * d₁) (by omega)) s fun ζ =>
              SPFormula.mul
                ![SPFormula.add ![1, 1]
                    ![SPFormula.const 1,
                      SPFormula.sumOn univ (fun j : Fin d₂ => ζ ^ (d₂ - (j : ℕ)))
                        fun j => .input ((Fin.natAdd d₁ j).castSucc)],
                  SPFormula.sumOn (range (k + 1)) (fun _ => 1) fun ℓ =>
                    SPFormula.prodOn (range ℓ) fun _ =>
                      SPFormula.sumOn univ (fun i : Fin d₁ => -ζ ^ (d₁ - (i : ℕ)))
                        fun i => .input ((Fin.castAdd d₂ i).castSucc)],
            SPFormula.prodOn (range (k - s))
              fun _ => .input (Fin.last (d₁ + d₂))]).nodeCount ≤ M * (2 * M ^ 5 + M + 2) := by
      calc _ ≤ ∑ _s ∈ range (k + 1), (2 * M ^ 5 + M + 2) := by
            refine sum_le_sum fun s _ => ?_
            rw [nodeCount_mul_two]
            have h1 := hqCoeff s
            have h2 := hyPow (k - s) (by omega)
            omega
        _ = (k + 1) * (2 * M ^ 5 + M + 2) := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ M * (2 * M ^ 5 + M + 2) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [k] at hQsum
    have hQsum' : M * (2 * M ^ 5 + M + 2) = 2 * M ^ 6 + M ^ 2 + 2 * M := by ring
    have hrem : 5 * M ^ 2 + 2 * M + 3 ≤ M ^ 4 := by
      have h1 : 5 * M ^ 2 + 2 * M + 3 ≤ 7 * M ^ 2 := by nlinarith
      calc 5 * M ^ 2 + 2 * M + 3 ≤ 7 * M ^ 2 := h1
        _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = M ^ 4 := by rw [← pow_add]
    have hM4_6 : M ^ 4 ≤ M ^ 6 := Nat.pow_le_pow_right hMpos (by omega)
    have h3_8 : 3 * M ^ 6 ≤ monicDivTestCost d₁ d₂ := by
      calc 3 * M ^ 6 ≤ M ^ 2 * M ^ 6 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = M ^ 8 := by rw [← pow_add]
        _ = monicDivTestCost d₁ d₂ := rfl
    dsimp only [monicPolyFormula] at hBF hAF
    linarith
  · calc _ ≤ 2 * M ^ 2 :=
          nodeCount_monicPolyFormula_le (F := F) (d := d₂) (M := M) (by omega)
            (fun j => .input ((Fin.natAdd d₁ j).castSucc)) fun _ => rfl
      _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = M ^ 3 := by ring
      _ ≤ monicDivTestCost d₁ d₂ := Nat.pow_le_pow_right hMpos (by omega : 3 ≤ 8)

/-- Composed `SPFormula` testing whether `monicOfCoeffs aF` divides `monicOfCoeffs bF` in the last
variable `y` of `MvPolynomial (Fin (N + 1)) F`. -/
noncomputable def monicDivTestFormula {F : Type*} [Field F] {N d₁ d₂ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    (aF : Fin d₁ → SPFormula F N) (bF : Fin d₂ → SPFormula F N) : SPFormula F (N + 1) :=
  let liftF (G : SPFormula F N) : SPFormula F (N + 1) :=
    SPFormula.substFormula (fun k => .input k.castSucc) G
  SPFormula.substFormula
    (monicDivTestInputs (.input (Fin.last N)) (liftF ∘ aF) (liftF ∘ bF))
    (monicDivTestUniversalFormula d₁ d₂ hchar)

/-- Composed `SPCircuit` testing whether `monicOfCoeffs aC` divides `monicOfCoeffs bC` in the last
variable `y` of `MvPolynomial (Fin (N + 1)) F` without unfolding DAG inputs. -/
noncomputable def monicDivTestCircuit {F : Type*} [Field F] {N d₁ d₂ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    (aC : Fin d₁ → SPCircuit F N) (bC : Fin d₂ → SPCircuit F N) : SPCircuit F (N + 1) :=
  let liftC (C : SPCircuit F N) : SPCircuit F (N + 1) :=
    substCircuit (fun k => inputCircuit k.castSucc) C
  substCircuit
    (monicDivTestInputs (inputCircuit (Fin.last N)) (liftC ∘ aC) (liftC ∘ bC))
    (monicDivTestUniversalFormula d₁ d₂ hchar).toCircuit

private theorem lastVariableEquiv_rename_castSucc {F : Type*} [CommSemiring F] {N : ℕ}
    (p : MvPolynomial (Fin N) F) :
    lastVariableEquiv F N (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  have hhom :
      (lastVariableEquiv F N).toRingHom.comp
        (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin N) F →ₐ[F] _).toRingHom =
        Polynomial.C :=
    ringHom_ext (fun c => by simp) fun i => by simp [lastVariableEquiv_X_castSucc]
  simpa only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
    AlgHom.toRingHom_eq_coe, RingHom.coe_comp,
    Function.comp_apply, RingHom.coe_coe] using RingHom.congr_fun hhom p

theorem polynomial_monicDivTestFormula {F : Type*} [Field F] {N d₁ d₂ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    (aF : Fin d₁ → SPFormula F N) (bF : Fin d₂ → SPFormula F N) :
    lastVariableEquiv F N (monicDivTestFormula hchar aF bF).polynomial =
      monicDivRemainderPoly (fun i => (aF i).polynomial) (fun j => (bF j).polynomial) := by
  let liftF (G : SPFormula F N) : SPFormula F (N + 1) :=
    SPFormula.substFormula (fun k => .input k.castSucc) G
  have hren (G : SPFormula F N) :
      (liftF G).polynomial = MvPolynomial.rename Fin.castSucc G.polynomial := by
    simp only [liftF, SPFormula.polynomial_substFormula, SPFormula.polynomial_input]
    rw [← aeval_X_left_apply (MvPolynomial.rename Fin.castSucc G.polynomial), aeval_rename]
    rfl
  let ψAlg : MvPolynomial (Fin (d₁ + d₂)) F →ₐ[F] MvPolynomial (Fin N) F :=
    aeval (Fin.append (fun i => (aF i).polynomial) (fun j => (bF j).polynomial))
  let φ : MvPolynomial (Fin (d₁ + d₂)) F →+* MvPolynomial (Fin N) F := ψAlg.toRingHom
  have hcomm :
      (lastVariableEquiv F N).toRingHom.comp
        (aeval (fun k =>
          (monicDivTestInputs (.input (Fin.last N))
            (liftF ∘ aF) (liftF ∘ bF) k).polynomial) :
          MvPolynomial (Fin (d₁ + d₂ + 1)) F →ₐ[F] MvPolynomial (Fin (N + 1)) F).toRingHom =
        (Polynomial.mapRingHom φ).comp (lastVariableEquiv F (d₁ + d₂)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
    · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, aeval_C, algebraMap_eq,
        lastVariableEquiv_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← algebraMap_eq]
      exact congrArg Polynomial.C (ψAlg.commutes c).symm
    · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, aeval_X,
        Polynomial.coe_mapRingHom]
      refine Fin.lastCases ?_ (fun ij => ?_) k
      · rw [monicDivTestInputs, Fin.lastCases_last]
        simp [lastVariableEquiv_X_last]
      · rw [monicDivTestInputs, Fin.lastCases_castSucc, lastVariableEquiv_X_castSucc,
          Polynomial.map_C]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) ij <;>
          simp [hren, lastVariableEquiv_rename_castSucc, φ, ψAlg]
  rw [monicDivTestFormula, SPFormula.polynomial_substFormula]
  have h1 := RingHom.congr_fun hcomm (monicDivTestUniversalFormula d₁ d₂ hchar).polynomial
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
    AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at h1
  rw [h1, polynomial_monicDivTestUniversalFormula, map_monicDivRemainderPoly]
  congr 1 <;> funext i <;> simp [φ, ψAlg]

theorem polynomial_monicDivTestCircuit {F : Type*} [Field F] {N d₁ d₂ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    (aC : Fin d₁ → SPCircuit F N) (bC : Fin d₂ → SPCircuit F N) :
    lastVariableEquiv F N (monicDivTestCircuit hchar aC bC).polynomial =
      monicDivRemainderPoly (fun i => (aC i).polynomial) (fun j => (bC j).polynomial) := by
  let liftC (C : SPCircuit F N) : SPCircuit F (N + 1) :=
    substCircuit (fun k => inputCircuit k.castSucc) C
  have hlift (C : SPCircuit F N) :
      (liftC C).polynomial = MvPolynomial.rename Fin.castSucc C.polynomial := by
    simp only [liftC, polynomial_substCircuit, polynomial_inputCircuit]
    rw [← aeval_X_left_apply (MvPolynomial.rename Fin.castSucc C.polynomial), aeval_rename]
    rfl
  let ψAlg : MvPolynomial (Fin (d₁ + d₂)) F →ₐ[F] MvPolynomial (Fin N) F :=
    aeval (Fin.append (fun i => (aC i).polynomial) (fun j => (bC j).polynomial))
  let φ : MvPolynomial (Fin (d₁ + d₂)) F →+* MvPolynomial (Fin N) F := ψAlg.toRingHom
  have hcomm :
      (lastVariableEquiv F N).toRingHom.comp
        (aeval (fun k =>
          (monicDivTestInputs (inputCircuit (Fin.last N))
            (liftC ∘ aC) (liftC ∘ bC) k).polynomial) :
          MvPolynomial (Fin (d₁ + d₂ + 1)) F →ₐ[F] MvPolynomial (Fin (N + 1)) F).toRingHom =
        (Polynomial.mapRingHom φ).comp (lastVariableEquiv F (d₁ + d₂)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun k => ?_
    · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, aeval_C, algebraMap_eq,
        lastVariableEquiv_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← algebraMap_eq]
      exact congrArg Polynomial.C (ψAlg.commutes c).symm
    · simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, aeval_X,
        Polynomial.coe_mapRingHom]
      refine Fin.lastCases ?_ (fun ij => ?_) k
      · rw [monicDivTestInputs, Fin.lastCases_last]
        simp [lastVariableEquiv_X_last]
      · rw [monicDivTestInputs, Fin.lastCases_castSucc, lastVariableEquiv_X_castSucc,
          Polynomial.map_C]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) ij <;>
          simp [hlift, lastVariableEquiv_rename_castSucc, φ, ψAlg]
  rw [monicDivTestCircuit, polynomial_substCircuit, SPCircuit.polynomial_toCircuit]
  have h1 := RingHom.congr_fun hcomm (monicDivTestUniversalFormula d₁ d₂ hchar).polynomial
  simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
    AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at h1
  rw [h1, polynomial_monicDivTestUniversalFormula, map_monicDivRemainderPoly]
  congr 1 <;> funext i <;> simp [φ, ψAlg]

theorem productDepth_monicDivTestFormula_le {F : Type*} [Field F] {N d₁ d₂ Δ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    {aF : Fin d₁ → SPFormula F N} {bF : Fin d₂ → SPFormula F N}
    (ha : ∀ i, (aF i).productDepth ≤ Δ) (hb : ∀ j, (bF j).productDepth ≤ Δ) :
    (monicDivTestFormula hchar aF bF).productDepth ≤ Δ + 4 := by
  let liftF (G : SPFormula F N) : SPFormula F (N + 1) :=
    SPFormula.substFormula (fun k => .input k.castSucc) G
  have hren (G : SPFormula F N) : (liftF G).productDepth ≤ G.productDepth :=
    (SPFormula.productDepth_substFormula_le (B := 0) (fun _ => le_rfl) G).trans_eq (add_zero _)
  have hsub : ∀ k, (monicDivTestInputs (.input (Fin.last N))
      (liftF ∘ aF) (liftF ∘ bF) k).productDepth ≤ Δ := by
    refine Fin.lastCases ?_ fun ij => ?_
    · rw [monicDivTestInputs, Fin.lastCases_last]
      exact Nat.zero_le Δ
    · rw [monicDivTestInputs, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ij
      · simpa using (hren _).trans (ha i)
      · simpa using (hren _).trans (hb j)
  refine (SPFormula.productDepth_substFormula_le hsub _).trans ?_
  have := productDepth_monicDivTestUniversalFormula_le d₁ d₂ hchar
  omega

theorem nodeCount_monicDivTestFormula_le {F : Type*} [Field F] {N d₁ d₂ S : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    {aF : Fin d₁ → SPFormula F N} {bF : Fin d₂ → SPFormula F N}
    (hS1 : 1 ≤ S) (ha : ∀ i, (aF i).nodeCount ≤ S) (hb : ∀ j, (bF j).nodeCount ≤ S) :
    (monicDivTestFormula hchar aF bF).nodeCount ≤ monicDivTestCost d₁ d₂ * S := by
  let liftF (G : SPFormula F N) : SPFormula F (N + 1) :=
    SPFormula.substFormula (fun k => .input k.castSucc) G
  have hren (G : SPFormula F N) : (liftF G).nodeCount ≤ G.nodeCount :=
    (SPFormula.nodeCount_substFormula_le (S := 1) (fun _ => le_rfl) le_rfl G).trans_eq (mul_one _)
  have hsub : ∀ k, (monicDivTestInputs (.input (Fin.last N))
      (liftF ∘ aF) (liftF ∘ bF) k).nodeCount ≤ S := by
    refine Fin.lastCases ?_ fun ij => ?_
    · rw [monicDivTestInputs, Fin.lastCases_last]
      exact hS1
    · rw [monicDivTestInputs, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ij
      · simpa using (hren _).trans (ha i)
      · simpa using (hren _).trans (hb j)
  exact (SPFormula.nodeCount_substFormula_le hsub hS1 _).trans
    (Nat.mul_le_mul_right S (nodeCount_monicDivTestUniversalFormula_le d₁ d₂ hchar))

theorem productDepth_monicDivTestCircuit_le {F : Type*} [Field F] {N d₁ d₂ Δ : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    {aC : Fin d₁ → SPCircuit F N} {bC : Fin d₂ → SPCircuit F N}
    (ha : ∀ i, (aC i).productDepth ≤ Δ) (hb : ∀ j, (bC j).productDepth ≤ Δ) :
    (monicDivTestCircuit hchar aC bC).productDepth ≤ Δ + 4 := by
  let liftC (C : SPCircuit F N) : SPCircuit F (N + 1) :=
    substCircuit (fun k => inputCircuit k.castSucc) C
  have hlift (C : SPCircuit F N) : (liftC C).productDepth ≤ C.productDepth :=
    (productDepth_substCircuit_le (B := 0) (fun _ => by simp) C).trans_eq (add_zero _)
  have hsub : ∀ k, (monicDivTestInputs (inputCircuit (Fin.last N))
      (liftC ∘ aC) (liftC ∘ bC) k).productDepth ≤ Δ := by
    refine Fin.lastCases ?_ fun ij => ?_
    · rw [monicDivTestInputs, Fin.lastCases_last]; simp
    · rw [monicDivTestInputs, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ij
      · simpa using (hlift _).trans (ha i)
      · simpa using (hlift _).trans (hb j)
  refine (productDepth_substCircuit_le hsub _).trans ?_
  have h1 := (SPCircuit.productDepth_toCircuit_le _).trans
    (productDepth_monicDivTestUniversalFormula_le d₁ d₂ hchar)
  omega

theorem depth_monicDivTestCircuit_le {F : Type*} [Field F] {N d₁ d₂ D : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    {aC : Fin d₁ → SPCircuit F N} {bC : Fin d₂ → SPCircuit F N}
    (ha : ∀ i, (aC i).depth ≤ D) (hb : ∀ j, (bC j).depth ≤ D) :
    (monicDivTestCircuit hchar aC bC).depth ≤ D + 9 := by
  let liftC (C : SPCircuit F N) : SPCircuit F (N + 1) :=
    substCircuit (fun k => inputCircuit k.castSucc) C
  have hlift (C : SPCircuit F N) : (liftC C).depth ≤ C.depth :=
    (depth_substCircuit_le (D := 0) (fun _ => by simp [depth_inputCircuit]) C).trans_eq (add_zero _)
  have hsub : ∀ k, (monicDivTestInputs (inputCircuit (Fin.last N))
      (liftC ∘ aC) (liftC ∘ bC) k).depth ≤ D := by
    refine Fin.lastCases ?_ fun ij => ?_
    · rw [monicDivTestInputs, Fin.lastCases_last, depth_inputCircuit]; exact Nat.zero_le D
    · rw [monicDivTestInputs, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ij
      · simpa using (hlift _).trans (ha i)
      · simpa using (hlift _).trans (hb j)
  refine (depth_substCircuit_le hsub _).trans ?_
  have h1 := (Formula.depth_toCircuit_le _).trans
    (depth_monicDivTestUniversalFormula_le d₁ d₂ hchar)
  omega

theorem wireSize_monicDivTestCircuit_le {F : Type*} [Field F] {N d₁ d₂ S : ℕ}
    (hchar : CharZeroOrGt F (d₂ + (d₂ - d₁) * d₁ + 1))
    {aC : Fin d₁ → SPCircuit F N} {bC : Fin d₂ → SPCircuit F N}
    (ha : ∀ i, wireSize (aC i) ≤ S) (hb : ∀ j, wireSize (bC j) ≤ S) :
    wireSize (monicDivTestCircuit hchar aC bC) ≤
      (d₁ + d₂ + 1) * (S + (N + 1) ^ 2) + 3 * monicDivTestCost d₁ d₂ + N + 1 := by
  let liftC (C : SPCircuit F N) : SPCircuit F (N + 1) :=
    substCircuit (fun k => inputCircuit k.castSucc) C
  have hlift (C : SPCircuit F N) (hC : wireSize C ≤ S) :
      wireSize (liftC C) ≤ S + (N + 1) ^ 2 := by
    refine (wireSize_substCircuit_le _ C).trans ?_
    have hin : ∑ k : Fin N, wireSize (inputCircuit (K := F) k.castSucc) = N * (N + 1) := by
      simp [wireSize_inputCircuit]
    rw [hin]
    nlinarith
  have hsub : ∀ k, wireSize (monicDivTestInputs (inputCircuit (Fin.last N))
      (liftC ∘ aC) (liftC ∘ bC) k) ≤ S + (N + 1) ^ 2 := by
    refine Fin.lastCases ?_ fun ij => ?_
    · rw [monicDivTestInputs, Fin.lastCases_last, wireSize_inputCircuit]
      nlinarith
    · rw [monicDivTestInputs, Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ij
      · simpa using hlift _ (ha i)
      · simpa using hlift _ (hb j)
  refine (wireSize_substCircuit_le _ _).trans ?_
  have hsum : ∑ k : Fin (d₁ + d₂ + 1),
      wireSize (monicDivTestInputs (inputCircuit (Fin.last N)) (liftC ∘ aC) (liftC ∘ bC) k) ≤
      (d₁ + d₂ + 1) * (S + (N + 1) ^ 2) := by
    calc _ ≤ ∑ _k : Fin (d₁ + d₂ + 1), (S + (N + 1) ^ 2) := sum_le_sum fun k _ => hsub k
      _ = (d₁ + d₂ + 1) * (S + (N + 1) ^ 2) := by rw [sum_const, card_fin, smul_eq_mul]
  dsimp only [liftC] at hsum
  have hU : wireSize (monicDivTestUniversalFormula d₁ d₂ hchar).toCircuit ≤
      3 * monicDivTestCost d₁ d₂ := by
    refine (wireSize_toCircuit_le _).trans ?_
    have hn := nodeCount_monicDivTestUniversalFormula_le d₁ d₂ hchar
    have hK : d₁ + d₂ + 1 ≤ monicDivTestCost d₁ d₂ := by
      unfold monicDivTestCost
      have hpos : 1 ≤ (d₁ + d₂ + 3) ^ 7 := Nat.one_le_pow 7 (d₁ + d₂ + 3) (by omega)
      calc d₁ + d₂ + 1 ≤ (d₁ + d₂ + 3) * 1 := by omega
        _ ≤ (d₁ + d₂ + 3) * (d₁ + d₂ + 3) ^ 7 := Nat.mul_le_mul_left _ hpos
        _ = (d₁ + d₂ + 3) ^ 8 := by ring
    omega
  omega

end CslibFrontier.Computability.Circuit.Arithmetic
