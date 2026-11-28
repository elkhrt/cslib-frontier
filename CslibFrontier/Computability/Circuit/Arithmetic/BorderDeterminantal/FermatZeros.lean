/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.ConormalSym
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.UpperBounds
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-!
# Critical-Flag Zeros of Power-Sum Hypersurfaces and Combinatorial Border Lower Bounds

Constructs `d * (d - 1)^(m - 2)` distinct Jacobian-nondegenerate critical-flag zeros of the
dehomogenized power-sum polynomial `∑_{i=0}^{m-2} X_i^d + 1` over any algebraically closed field
of characteristic zero, and combines this lower count with Zariski specialization, Laurent-series
Hensel lifting, and conormal critical-flag bounds to obtain combinatorial border determinantal
complexity lower bounds.

## Main results

* `exists_powerSum_critFlag_zeros`: explicit construction of `d * (d - 1)^(m - 2)` distinct
  nondegenerate critical-flag zeros.
* `inZariskiClosureDetRep_powerSum_combinatorial_lb`,
  `inZariskiClosureSymDetRep_powerSum_combinatorial_lb`: combinatorial Zariski-closure bounds.
* `hasLaurentBorderDetRep_powerSum_combinatorial_lb`,
  `hasLaurentBorderSymDetRep_powerSum_combinatorial_lb`: combinatorial Laurent-border bounds.
* `hasBorderDetRep_powerSum_combinatorial_lb`,
  `hasBorderSymDetRep_powerSum_combinatorial_lb`: combinatorial algebraic-border bounds.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-- Over an algebraically closed field `K`, every monic univariate polynomial `Q` of degree `n`
factors completely into `n` linear factors `∏ i: Fin n, (X - C (r i))`. -/
theorem monic_splits_into_linear {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (Q : Polynomial K), Q.Monic → Q.natDegree = n →
      ∃ r : Fin n → K, Q = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  intro n
  induction n with
  | zero =>
    intro Q hQ hdeg
    refine ⟨Fin.elim0, ?_⟩
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQ hdeg]
    simp
  | succ n ih =>
    intro Q hQ hdeg
    have hdeg_ne : Q.degree ≠ 0 := by
      intro h0
      have hnd : Q.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root Q hdeg_ne
    obtain ⟨Q₁, hQ_mul⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    have hlin_monic : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hQ₁_monic : Q₁.Monic := by
      have hlc : ((Polynomial.X - Polynomial.C a) * Q₁).leadingCoeff = 1 := by
        rw [← hQ_mul]; exact hQ.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQ₁_deg : Q₁.natDegree = n := by
      have hnd := hdeg
      rw [hQ_mul, Polynomial.natDegree_mul hlin_monic.ne_zero hQ₁_monic.ne_zero,
          Polynomial.natDegree_X_sub_C] at hnd
      omega
    obtain ⟨r₁, hr₁⟩ := ih Q₁ hQ₁_monic hQ₁_deg
    let r : Fin (n + 1) → K := Fin.cons a r₁
    refine ⟨r, ?_⟩
    rw [Fin.prod_univ_succ]
    have hhead : r 0 = a := by simp [r]
    have htail : (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i.succ))) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (r₁ i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ by simp [r]
    rw [hhead, htail, ← hr₁, hQ_mul]

/-- Over an algebraically closed field `K` of characteristic zero, for every `k ≥ 1` and nonzero
`a ∈ K`, `X^k - a` has `k` pairwise distinct roots `r: Fin k → K` satisfying `(r i)^k = a`. -/
theorem exists_k_distinct_kth_roots {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) {a : K} (ha : a ≠ 0) :
    ∃ r : Fin k → K, Function.Injective r ∧ ∀ i : Fin k, (r i) ^ k = a := by
  classical
  let Q : Polynomial K := Polynomial.X ^ k - Polynomial.C a
  have hdeg_lt : (Polynomial.C a).degree < (Polynomial.X ^ k : Polynomial K).degree := by
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have hQ_monic : Q.Monic := (Polynomial.monic_X_pow k).sub_of_left hdeg_lt
  have hQ_deg : Q.natDegree = k := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow k
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      exact hk
  obtain ⟨r, hQ_prod⟩ := monic_splits_into_linear k Q hQ_monic hQ_deg
  have hr_pow : ∀ i : Fin k, (r i) ^ k = a := by
    intro i
    have hev0 : Polynomial.eval (r i) Q = 0 := by
      rw [hQ_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hev1 : Polynomial.eval (r i) Q = (r i) ^ k - a := by simp [Q]
    rw [hev1] at hev0
    exact sub_eq_zero.mp hev0
  have hr_nz : ∀ i : Fin k, r i ≠ 0 := by
    intro i h0
    have hp := hr_pow i
    rw [h0, zero_pow (by omega)] at hp
    exact ha hp.symm
  refine ⟨r, ?_, hr_pow⟩
  intro i₁ i₂ heq
  by_contra hne
  have hne_symm : i₂ ≠ i₁ := Ne.symm hne
  let R_poly : Polynomial K :=
    ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (Polynomial.X - Polynomial.C (r i))
  have hQ_fac : Q =
      (Polynomial.X - Polynomial.C (r i₁)) *
        ((Polynomial.X - Polynomial.C (r i₁)) * R_poly) := by
    rw [hQ_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
          (Finset.mem_erase.mpr ⟨hne_symm, Finset.mem_univ i₂⟩),
        heq]
  have hderiv_eval0 : Polynomial.eval (r i₁) (Polynomial.derivative Q) = 0 := by
    rw [hQ_fac, Polynomial.derivative_mul]
    simp
  have hderiv_Q : Polynomial.derivative Q =
      Polynomial.C ((k : ℕ) : K) * Polynomial.X ^ (k - 1) := by
    dsimp only [Q]
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  rw [hderiv_Q] at hderiv_eval0
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hderiv_eval0
  have hk_nz : ((k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hk_nz (pow_ne_zero _ (hr_nz i₁)) hderiv_eval0

/-- Partial derivative of `(X j)^(k + 1)` with respect to `X i`. -/
theorem pderiv_X_pow_succ {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (k : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin n) R) ^ (k + 1)) =
      if j = i then MvPolynomial.C ((k + 1 : ℕ) : R) * (MvPolynomial.X j) ^ k else 0 := by
  induction k with
  | zero =>
    simp only [pow_one, pow_zero, Nat.zero_add, Nat.cast_one, map_one, mul_one,
      MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right hji, Pi.single_eq_of_ne hji]
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Pi.single_eq_same, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        map_add, map_one]
      rw [pow_succ]
      ring
    · simp [hji]

/-- Partial derivative of `powerSum R n d + 1` with respect to `X i`. -/
theorem pderiv_powerSum_add_one {R : Type*} [CommRing R] {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    MvPolynomial.pderiv i (powerSum R n d + 1) =
      MvPolynomial.C ((d : ℕ) : R) * (MvPolynomial.X i) ^ (d - 1) := by
  have hd_eq : d = (d - 1) + 1 := by omega
  unfold powerSum
  rw [map_add, MvPolynomial.pderiv_one, add_zero, map_sum, Finset.sum_eq_single i]
  · conv_lhs => rw [hd_eq]
    rw [pderiv_X_pow_succ, ite_eq_left rfl, ← hd_eq]
  · intro j _ hji
    conv_lhs => rw [hd_eq]
    rw [pderiv_X_pow_succ, ite_eq_right hji]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- **Explicit `d * (d - 1)^(m - 2)` Nondegenerate Critical-Flag Zeros of `powerSum`
**:
Over any algebraically closed field `K` of characteristic zero (`m ≥ 3`, `d ≥ 2`), the affine
Fermat hypersurface `f₀ = (∑_{i < m - 1} X_i^d) + 1 = 0` admits polar scalars
`c: Fin (m - 2) → K` and `d * (d - 1)^(m - 2)` pairwise distinct points `y₀` at which
`critFlagSys hm f₀ c` vanishes with `∂_{m - 2} f₀(y₀ α) ≠ 0` and invertible Jacobian. -/
theorem exists_powerSum_critFlag_zeros {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    ∃ (c : Fin (m - 2) → K)
      (y₀ : Fin (d * (d - 1) ^ (m - 2)) → Fin (m - 1) → K),
      Function.Injective y₀ ∧
      (∀ (α : Fin (d * (d - 1) ^ (m - 2))) (j : Fin (m - 1)),
        MvPolynomial.eval (y₀ α) (critFlagSys hm (powerSum K (m - 1) d + 1) c j) = 0) ∧
      (∀ α : Fin (d * (d - 1) ^ (m - 2)),
        MvPolynomial.eval (y₀ α)
          (MvPolynomial.pderiv ⟨m - 2, by omega⟩ (powerSum K (m - 1) d + 1)) ≠ 0) ∧
      (∀ α : Fin (d * (d - 1) ^ (m - 2)),
        (polyJacobian (critFlagSys hm (powerSum K (m - 1) d + 1) c) (y₀ α)).det ≠ 0) := by
  classical
  obtain ⟨ω, hω_inj, hω_pow⟩ :=
    exists_k_distinct_kth_roots (K := K) (by omega : 1 ≤ d - 1) (one_ne_zero : (1 : K) ≠ 0)
  have hω_nz : ∀ s : Fin (d - 1), ω s ≠ 0 := by
    intro s h0
    have hp := hω_pow s
    rw [h0, zero_pow (by omega)] at hp
    exact zero_ne_one hp
  let Tup := Fin (m - 2) → Fin (d - 1)
  let S_τ : Tup → K := fun τ ↦ ∑ t : Fin (m - 2), (ω (τ t)) ^ d
  let P_τ : Tup → Polynomial K := fun τ ↦ 1 + Polynomial.C (S_τ τ) * Polynomial.X ^ d
  have hP_nz : ∀ τ : Tup, P_τ τ ≠ 0 := by
    intro τ h0
    have hev := congrArg (Polynomial.eval (0 : K)) h0
    simp only [P_τ, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      zero_pow (by omega : d ≠ 0), mul_zero, add_zero] at hev
    exact one_ne_zero hev
  let badSet : Finset K :=
    insert (0 : K) (Finset.univ.biUnion fun τ : Tup ↦ (P_τ τ).roots.toFinset)
  let candSet : Finset K := (Finset.range (badSet.card + 1)).image fun n : ℕ ↦ ((n : ℕ) : K)
  have hcand_card : candSet.card = badSet.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨γ, _, hγ_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : badSet.card < candSet.card)
  have hγ_nz : γ ≠ 0 := fun h0 ↦ hγ_not_bad (by simp [badSet, h0])
  have hdenom_nz : ∀ τ : Tup, 1 + S_τ τ * γ ^ d ≠ 0 := by
    intro τ h0
    apply hγ_not_bad
    simp only [badSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right
    refine ⟨τ, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_nz τ), Polynomial.IsRoot]
    simpa [P_τ] using h0
  have ha_nz : ∀ τ : Tup, -(1 + S_τ τ * γ ^ d)⁻¹ ≠ 0 :=
    fun τ ↦ neg_ne_zero.mpr (inv_ne_zero (hdenom_nz τ))
  choose z_τ hz_τ using fun τ : Tup ↦
    exists_k_distinct_kth_roots (K := K) (by omega : 1 ≤ d) (ha_nz τ)
  have hz_nz : ∀ (τ : Tup) (s : Fin d), z_τ τ s ≠ 0 := by
    intro τ s h0
    have hp := (hz_τ τ).2 s
    rw [h0, zero_pow (by omega)] at hp
    exact ha_nz τ hp.symm
  let Idx := Fin d × Tup
  have hcard_idx : Fintype.card Idx = d * (d - 1) ^ (m - 2) := by
    simp [Idx, Tup, Fintype.card_prod]
  let eIdx : Fin (d * (d - 1) ^ (m - 2)) ≃ Idx :=
    ((Fintype.equivFin Idx).trans (finCongr hcard_idx)).symm
  let c : Fin (m - 2) → K := fun _ ↦ γ ^ (d - 1)
  let lastM : Fin (m - 1) := ⟨m - 2, by omega⟩
  let ptOf : Idx → Fin (m - 1) → K := fun p i ↦
    if hi : i.val < m - 2 then
      γ * ω (p.2 ⟨i.val, hi⟩) * z_τ p.2 p.1
    else
      z_τ p.2 p.1
  let f₀ : MvPolynomial (Fin (m - 1)) K := powerSum K (m - 1) d + 1
  have hpt_last : ∀ p : Idx, ptOf p lastM = z_τ p.2 p.1 := by
    intro p; dsimp only [ptOf, lastM]; rw [dite_eq_right (by omega)]
  have hpt_nz : ∀ (p : Idx) (i : Fin (m - 1)), ptOf p i ≠ 0 := by
    intro p i
    dsimp only [ptOf]
    split_ifs with hi
    · exact mul_ne_zero (mul_ne_zero hγ_nz (hω_nz _)) (hz_nz _ _)
    · exact hz_nz _ _
  have hpt_inj : Function.Injective ptOf := by
    intro ⟨s₁, τ₁⟩ ⟨s₂, τ₂⟩ heq
    have hz_eq : z_τ τ₁ s₁ = z_τ τ₂ s₂ := by
      have h := congrFun heq lastM
      rwa [hpt_last, hpt_last] at h
    have hτ_eq : τ₁ = τ₂ := by
      funext t
      have ht := congrFun heq ⟨t.val, by omega⟩
      dsimp only [ptOf] at ht
      rw [dite_eq_left t.2, dite_eq_left t.2, ← hz_eq] at ht
      have ht1 : γ * ω (τ₁ t) = γ * ω (τ₂ t) := mul_right_cancel₀ (hz_nz τ₁ s₁) ht
      exact hω_inj (mul_left_cancel₀ hγ_nz ht1)
    subst hτ_eq
    have hs_eq : s₁ = s₂ := (hz_τ τ₁).1 hz_eq
    subst hs_eq
    rfl
  have hpt_pow_sum : ∀ p : Idx, ∑ i : Fin (m - 1), (ptOf p i) ^ d = -1 := by
    intro ⟨s, τ⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastM)]
    have hrest : (∑ i ∈ Finset.univ.erase lastM, (ptOf (s, τ) i) ^ d) =
        ∑ t : Fin (m - 2), (γ * ω (τ t) * z_τ τ s) ^ d := by
      symm
      refine Finset.sum_bij
        (fun (t : Fin (m - 2)) _ ↦ (⟨t.val, by have := t.2; omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
      · intro t _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h; have hv := congrArg Fin.val h; dsimp [lastM] at hv; omega
      · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h)
      · intro i hi
        have hne : i ≠ lastM := (Finset.mem_erase.mp hi).1
        have hlt : i.val < m - 2 := by
          by_contra hge; apply hne; ext; dsimp [lastM]; omega
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro t _
        dsimp only [ptOf]
        rw [dite_eq_left t.2]
    rw [hpt_last, hrest]
    have hfactor : (z_τ τ s) ^ d + ∑ t : Fin (m - 2), (γ * ω (τ t) * z_τ τ s) ^ d =
        (z_τ τ s) ^ d * (1 + S_τ τ * γ ^ d) := by
      have hsum_eq : (∑ t : Fin (m - 2), (γ * ω (τ t) * z_τ τ s) ^ d) =
          (z_τ τ s) ^ d * (S_τ τ * γ ^ d) := by
        dsimp only [S_τ]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, mul_pow]; ring
      rw [hsum_eq]
      ring
    rw [hfactor, (hz_τ τ).2 s, neg_mul, inv_mul_cancel₀ (hdenom_nz τ)]
  have hpt_root : ∀ (p : Idx) (j : Fin (m - 1)),
      MvPolynomial.eval (ptOf p) (critFlagSys hm f₀ c j) = 0 := by
    intro ⟨s, τ⟩ j
    unfold critFlagSys
    split_ifs with hj
    · rw [map_sub, map_mul, MvPolynomial.eval_C,
          pderiv_powerSum_add_one (by omega : 1 ≤ d),
          pderiv_powerSum_add_one (by omega : 1 ≤ d)]
      simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, c]
      have hpj : ptOf (s, τ) j = γ * ω (τ ⟨j.val, hj⟩) * z_τ τ s := by
        dsimp only [ptOf]; rw [dite_eq_left hj]
      have hpl : ptOf (s, τ) lastM = z_τ τ s := hpt_last (s, τ)
      rw [hpj, hpl, mul_pow, mul_pow, hω_pow (τ ⟨j.val, hj⟩), mul_one]
      ring
    · dsimp only [f₀, powerSum]
      simp only [map_add, map_one, map_sum, map_pow, MvPolynomial.eval_X]
      rw [hpt_pow_sum (s, τ)]
      ring
  have hd_nz : ((d : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_nz : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt_pderiv : ∀ p : Idx,
      MvPolynomial.eval (ptOf p) (MvPolynomial.pderiv lastM f₀) ≠ 0 := by
    intro p
    rw [pderiv_powerSum_add_one (by omega : 1 ≤ d)]
    simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    exact mul_ne_zero hd_nz (pow_ne_zero _ (hpt_nz p lastM))
  have hpt_jac : ∀ p : Idx, (polyJacobian (critFlagSys hm f₀ c) (ptOf p)).det ≠ 0 := by
    intro p hdet0
    obtain ⟨δy, hδy_ne, hJδy⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero hdet0
    let z := z_τ p.2 p.1
    have hz_p : ptOf p lastM = z := hpt_last p
    have hd_sub : d - 1 = (d - 2) + 1 := by omega
    have hprop_coord : ∀ i : Fin (m - 1), z * δy i = ptOf p i * δy lastM := by
      intro i
      by_cases hi : i.val < m - 2
      · have hrow := congrFun hJδy i
        rw [Pi.zero_apply] at hrow
        simp only [polyJacobian, Matrix.mulVec, dotProduct] at hrow
        have hpderiv_row : ∀ k : Fin (m - 1),
            MvPolynomial.eval (ptOf p) (MvPolynomial.pderiv k (critFlagSys hm f₀ c i)) =
              (if i = k then ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * (ptOf p i) ^ (d - 2) else 0) -
                c ⟨i.val, hi⟩ *
                  (if lastM = k then ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * z ^ (d - 2) else 0) := by
          intro k
          unfold critFlagSys
          rw [dite_eq_left hi, map_sub, pderiv_C_mul_mvPoly,
              pderiv_powerSum_add_one (by omega : 1 ≤ d),
              pderiv_powerSum_add_one (by omega : 1 ≤ d),
              pderiv_C_mul_mvPoly, pderiv_C_mul_mvPoly]
          conv_lhs =>
            rw [hd_sub, pderiv_X_pow_succ k i (d - 2), pderiv_X_pow_succ k lastM (d - 2), ← hd_sub]
          by_cases hik : i = k <;> by_cases hlk : lastM = k
          · exfalso; subst hik; rw [← hlk] at hi; dsimp [lastM] at hi; omega
          · simp [hik, hlk, mul_assoc]
          · subst hlk; simp [hik, hz_p, mul_assoc]
          · simp [hik, hlk]
        simp only [hpderiv_row, sub_mul, Finset.sum_sub_distrib, mul_assoc] at hrow
        have hs1 : (∑ k : Fin (m - 1),
            (if i = k then ((d : ℕ) : K) * (((d - 1 : ℕ) : K) * (ptOf p i) ^ (d - 2)) else 0) *
              δy k) =
            ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * (ptOf p i) ^ (d - 2) * δy i := by
          rw [Finset.sum_eq_single i]
          · simp [mul_assoc]
          · intro k _ hki; simp [Ne.symm hki]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        have hs2 : (∑ k : Fin (m - 1),
            c ⟨i.val, hi⟩ *
              ((if lastM = k then ((d : ℕ) : K) * (((d - 1 : ℕ) : K) * z ^ (d - 2)) else 0) *
                δy k)) =
            γ ^ (d - 1) * ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * z ^ (d - 2) * δy lastM := by
          rw [Finset.sum_eq_single lastM]
          · simp only [↓reduceIte, c]; ring
          · intro k _ hkl; simp [Ne.symm hkl]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ lastM))
        rw [hs1, hs2, sub_eq_zero] at hrow
        have hp_pow : (ptOf p i) ^ (d - 2) * ptOf p i = γ ^ (d - 1) * z ^ (d - 1) := by
          rw [← pow_succ, ← hd_sub]
          have hpi : ptOf p i = γ * ω (p.2 ⟨i.val, hi⟩) * z := by
            dsimp only [ptOf]; rw [dite_eq_left hi]
          rw [hpi, mul_pow, mul_pow, hω_pow, mul_one]
        have hz_pow : z ^ (d - 2) * z = z ^ (d - 1) := by rw [← pow_succ, ← hd_sub]
        let κ : K := ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * γ ^ (d - 1) * z ^ (d - 1)
        have hκ_nz : κ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hd_nz hd1_nz) (pow_ne_zero _ hγ_nz))
            (pow_ne_zero _ (hz_nz p.2 p.1))
        apply mul_left_cancel₀ hκ_nz
        calc
          κ * (z * δy i)
            = (((d : ℕ) : K) * ((d - 1 : ℕ) : K) * ((ptOf p i) ^ (d - 2) * ptOf p i)) *
                (z * δy i) := by rw [hp_pow]; dsimp [κ]; ring
          _ = (((d : ℕ) : K) * ((d - 1 : ℕ) : K) * (ptOf p i) ^ (d - 2) * δy i) *
                (ptOf p i * z) := by ring
          _ = (γ ^ (d - 1) * ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * z ^ (d - 2) * δy lastM) *
                (ptOf p i * z) := by rw [hrow]
          _ = γ ^ (d - 1) * ((d : ℕ) : K) * ((d - 1 : ℕ) : K) * (z ^ (d - 2) * z) *
                (ptOf p i * δy lastM) := by ring
          _ = κ * (ptOf p i * δy lastM) := by rw [hz_pow]; dsimp [κ]; ring
      · have hi_eq : i = lastM := Fin.ext (by dsimp [lastM]; omega)
        rw [hi_eq, hz_p]
    have hrow_last := congrFun hJδy lastM
    rw [Pi.zero_apply] at hrow_last
    simp only [polyJacobian, Matrix.mulVec, dotProduct] at hrow_last
    have hpderiv_last : ∀ k : Fin (m - 1),
        MvPolynomial.eval (ptOf p) (MvPolynomial.pderiv k (critFlagSys hm f₀ c lastM)) =
          ((d : ℕ) : K) * (ptOf p k) ^ (d - 1) := by
      intro k
      have hcrit_l : critFlagSys hm f₀ c lastM = f₀ := by
        unfold critFlagSys; dsimp only [lastM]; rw [dite_eq_right (by omega)]
      rw [hcrit_l, pderiv_powerSum_add_one (by omega : 1 ≤ d)]
      simp
    simp only [hpderiv_last] at hrow_last
    have hz_mul_sum :
        z * (∑ k : Fin (m - 1), ((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * δy k) = 0 := by
      rw [hrow_last, mul_zero]
    have hsum_eval : z * (∑ k : Fin (m - 1), ((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * δy k) =
        -((d : ℕ) : K) * δy lastM := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : Fin (m - 1),
          z * (((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * δy k) =
            ((d : ℕ) : K) * (ptOf p k) ^ d * δy lastM := by
        intro k
        have h1 : z * (((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * δy k) =
            ((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * (z * δy k) := by ring
        have h2 : (ptOf p k) ^ (d - 1) * ptOf p k = (ptOf p k) ^ d := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        rw [h1, hprop_coord k]
        calc
          ((d : ℕ) : K) * (ptOf p k) ^ (d - 1) * (ptOf p k * δy lastM)
            = ((d : ℕ) : K) * ((ptOf p k) ^ (d - 1) * ptOf p k) * δy lastM := by ring
          _ = ((d : ℕ) : K) * (ptOf p k) ^ d * δy lastM := by rw [h2]
      simp only [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hpt_pow_sum p]
      ring
    rw [hsum_eval] at hz_mul_sum
    have hlast0 : δy lastM = 0 :=
      (mul_eq_zero.mp hz_mul_sum).resolve_left (neg_ne_zero.mpr hd_nz)
    apply hδy_ne
    funext i
    have hi0 := hprop_coord i
    rw [hlast0, mul_zero] at hi0
    exact (mul_eq_zero.mp hi0).resolve_left (hz_nz p.2 p.1)
  refine ⟨c, ptOf ∘ eIdx, hpt_inj.comp eIdx.injective, fun α j ↦ hpt_root (eIdx α) j,
    fun α ↦ hpt_pderiv (eIdx α), fun α ↦ hpt_jac (eIdx α)⟩

/-- `LaurentSeries K` has characteristic zero whenever `K` does. -/
theorem charZero_laurentSeries (K : Type*) [Field K] [CharZero K] :
    CharZero (LaurentSeries K) := by
  refine ⟨fun a b hab ↦ ?_⟩
  let φ : K →+* LaurentSeries K :=
    (algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.C : K →+* PowerSeries K)
  have hinj_C : Function.Injective (PowerSeries.C : K →+* PowerSeries K) :=
    fun x y h ↦ by simpa using congrArg PowerSeries.constantCoeff h
  have hinj : Function.Injective φ := HahnSeries.ofPowerSeries_injective.comp hinj_C
  apply Nat.cast_injective (R := K)
  apply hinj
  simpa only [map_natCast] using hab

/-- Slicing the last variable `X_{m - 1} ↦ 1` turns `powerSum R m d` into
`powerSum R (m - 1) d + 1`. -/
theorem sliceLastOneHom_powerSum (R : Type*) [CommRing R] {m d : ℕ} (hm : 1 ≤ m) :
    sliceLastOneHom R m (powerSum R m d) = powerSum R (m - 1) d + 1 := by
  unfold powerSum
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
  have hlast : sliceLastOneHom R m ((MvPolynomial.X lastIdx) ^ d) = 1 := by
    rw [map_pow]
    have hX : sliceLastOneHom R m (MvPolynomial.X lastIdx) = 1 := by
      simp only [sliceLastOneHom, MvPolynomial.eval₂Hom_X', lastIdx]
      rw [dite_eq_right (by omega)]
    rw [hX, one_pow]
  have hrest : (∑ i ∈ Finset.univ.erase lastIdx,
      sliceLastOneHom R m ((MvPolynomial.X i) ^ d)) =
      ∑ j : Fin (m - 1), (MvPolynomial.X j) ^ d := by
    symm
    refine Finset.sum_bij
      (fun (j : Fin (m - 1)) _ ↦ (⟨j.val, by have := j.2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; have hv := congrArg Fin.val h; dsimp [lastIdx] at hv; omega
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro i hi
      have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
      have hlt : i.val < m - 1 := by
        by_contra hge; apply hne; ext; dsimp [lastIdx]; omega
      exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      rw [map_pow]
      simp [sliceLastOneHom, j.2]
  rw [hlast, hrest, add_comm]

/-- Any algebraic border determinantal representation of `powerSum K m d` (`m ≥ 3`, `d ≥ 2`) over a
nontrivial commutative ring `K` has matrix size `2 ≤ r`. -/
theorem borderDetRep_powerSum_size_ge_two {K : Type*} [CommRing K] [Nontrivial K]
    {m d r : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderDetRep K (powerSum K m d) r) :
    2 ≤ r := by
  have hdeg_le : (powerSum K m d).totalDegree ≤ r := totalDegree_le_of_hasBorderDetRep hborder
  have hd_le : d ≤ (powerSum K m d).totalDegree := by
    let i₀ : Fin m := ⟨0, by omega⟩
    let mon : Fin m →₀ ℕ := Finsupp.single i₀ d
    have hcoeff : (powerSum K m d).coeff mon = 1 := by
      unfold powerSum
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀]
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro j _ hji
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        have hv := Finsupp.ext_iff.mp heq j
        rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hji.symm] at hv
        omega
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    have hmem : mon ∈ (powerSum K m d).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact one_ne_zero
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [mon, Finsupp.sum_single_index] using hle
  omega

/-- Any Laurent-series border determinantal representation of `powerSum K m d` (`m ≥ 3`, `d ≥ 2`)
over a nontrivial commutative ring `K` has matrix size `2 ≤ r`. -/
theorem laurentBorderDetRep_powerSum_size_ge_two {K : Type*} [CommRing K] [Nontrivial K]
    {m d r : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasLaurentBorderDetRep K (powerSum K m d) r) :
    2 ≤ r := by
  rcases hborder with ⟨B, happrox⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let mon : Fin m →₀ ℕ := Finsupp.single i₀ d
  have hcoeff_ps : (powerSum K m d).coeff mon = 1 := by
    unfold powerSum
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro j _ hji
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hv := Finsupp.ext_iff.mp heq j
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hji.symm] at hv
      omega
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  have hcoeff0 : (B.evalPoly.coeff mon).coeff 0 = 1 := by
    simpa [hcoeff_ps] using happrox mon 0 le_rfl
  have hne : B.evalPoly.coeff mon ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.coeff_zero] at hcoeff0
    exact zero_ne_one hcoeff0
  have hmem : mon ∈ B.evalPoly.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : d ≤ B.evalPoly.totalDegree := by
    simpa [mon, Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  have hle2 := le_trans hle B.totalDegree_evalPoly_le
  omega

/-- **Nonsymmetric Zariski-Closure Combinatorial Lower Bound for `powerSum`
**:
Over any algebraically closed field `K` of characteristic zero (`m ≥ 3`, `d ≥ 2`), if
`powerSum K m d ∈ \overline{D_r}^{Zar}`, then `2 ≤ r` and
`d * (d - 1)^(m - 2) ≤ conormalFlagBound r m`. -/
theorem inZariskiClosureDetRep_powerSum_combinatorial_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hzar : InZariskiClosureDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ conormalFlagBound r m := by
  have hr2 : 2 ≤ r := le_trans hd (degree_le_of_inZariskiClosureDetRep_powerSum (by omega) hzar)
  refine ⟨hr2, ?_⟩
  obtain ⟨c₀, y₀, hy₀_inj, hy₀_root, hy₀_pderiv, hy₀_jac⟩ :=
    exists_powerSum_critFlag_zeros (K := K) hm hd
  have hslice : sliceLastOneHom K m (powerSum K m d) = powerSum K (m - 1) d + 1 :=
    sliceLastOneHom_powerSum K (by omega)
  obtain ⟨L, _, _, B_L, c_L, y_L, _, hyL_inj, hyL_root, hyL_pderiv, hyL_jac⟩ :=
    exists_field_exactRep_and_lifts_of_zariskiClosure hm false hzar
      c₀ y₀ hy₀_inj
      (fun α j ↦ by rw [hslice]; exact hy₀_root α j)
      (fun α ↦ by rw [hslice]; exact hy₀_pderiv α)
      (fun α ↦ by rw [hslice]; exact hy₀_jac α)
  exact det_critical_flag_bound hm hr2 B_L c_L y_L hyL_inj hyL_root hyL_pderiv hyL_jac

/-- **Symmetric Zariski-Closure Combinatorial Lower Bound for `powerSum`
**:
Over any algebraically closed field `K` of characteristic zero (`m ≥ 3`, `d ≥ 2`), if
`powerSum K m d ∈ \overline{D_r^{sym}}^{Zar}`, then `2 ≤ r` and
`d * (d - 1)^(m - 2) ≤ 2^(m - 2) * r.choose (m - 1)`. -/
theorem inZariskiClosureSymDetRep_powerSum_combinatorial_lb.{u}
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hzar : InZariskiClosureSymDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ 2 ^ (m - 2) * r.choose (m - 1) := by
  have hzar_ns : InZariskiClosureDetRep K (powerSum K m d) r :=
    ⟨hzar.1, zariskiClosure_mono
      (show exactSymDetCoeffSet K m r ⊆ exactDetCoeffSet K m r from fun _ ⟨P, _, hP⟩ ↦ ⟨P, hP⟩)
      hzar.2⟩
  have hr2 : 2 ≤ r :=
    le_trans hd (degree_le_of_inZariskiClosureDetRep_powerSum (by omega) hzar_ns)
  refine ⟨hr2, ?_⟩
  obtain ⟨c₀, y₀, hy₀_inj, hy₀_root, hy₀_pderiv, hy₀_jac⟩ :=
    exists_powerSum_critFlag_zeros (K := K) hm hd
  have hslice : sliceLastOneHom K m (powerSum K m d) = powerSum K (m - 1) d + 1 :=
    sliceLastOneHom_powerSum K (by omega)
  obtain ⟨L, _, _, B_L, c_L, y_L, hsym_L, hyL_inj, hyL_root, hyL_pderiv, hyL_jac⟩ :=
    exists_field_exactRep_and_lifts_of_zariskiClosure hm true hzar
      c₀ y₀ hy₀_inj
      (fun α j ↦ by rw [hslice]; exact hy₀_root α j)
      (fun α ↦ by rw [hslice]; exact hy₀_pderiv α)
      (fun α ↦ by rw [hslice]; exact hy₀_jac α)
  exact sym_det_critical_flag_bound hm hr2 B_L (hsym_L rfl) c_L y_L
    hyL_inj hyL_root hyL_pderiv hyL_jac

/-- Helper lifting `exists_powerSum_critFlag_zeros` along a `PowerSeries K` family reducing to
`powerSum K m d`. -/
private theorem laurent_powerSum_critFlag_lifts
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (B_m : AffineMatrixPencil (LaurentSeries K) m r)
    (happrox : Cslib.Circuits.Arithmetic.Approximates B_m.evalPoly (powerSum K m d)) :
    let M_pts := d * (d - 1) ^ (m - 2)
    let B : AffineMatrixPencil (LaurentSeries K) (m - 1) r := B_m.sliceLastOne (by omega)
    ∃ (cL : Fin (m - 2) → LaurentSeries K)
      (yL : Fin M_pts → Fin (m - 1) → LaurentSeries K),
      Function.Injective yL ∧
      (∀ (α : Fin M_pts) (j : Fin (m - 1)),
        MvPolynomial.eval (yL α) (critFlagSys hm B.evalPoly cL j) = 0) ∧
      (∀ α : Fin M_pts,
        MvPolynomial.eval (yL α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B.evalPoly) ≠ 0) ∧
      (∀ α : Fin M_pts,
        (polyJacobian (critFlagSys hm B.evalPoly cL) (yL α)).det ≠ 0) := by
  intro M_pts B
  have hm1 : 1 ≤ m := by omega
  obtain ⟨G_m, hG_map, hG_mod_m⟩ := exists_powerSeries_lift_of_approximates happrox
  let ιPS : K →+* PowerSeries K := (PowerSeries.C : K →+* PowerSeries K)
  let ιL : PowerSeries K →+* LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K)
  let cc : PowerSeries K →+* K := (PowerSeries.constantCoeff : PowerSeries K →+* K)
  let f₀ : MvPolynomial (Fin (m - 1)) K := powerSum K (m - 1) d + 1
  let G_PS : MvPolynomial (Fin (m - 1)) (PowerSeries K) := sliceLastOneHom (PowerSeries K) m G_m
  have hB_poly : B.evalPoly = MvPolynomial.map ιL G_PS := by
    dsimp only [B, G_PS]
    rw [B_m.evalPoly_sliceLastOne hm1, hG_map, ← sliceLastOneHom_map m ιL]
  have hG_mod : MvPolynomial.map cc G_PS = f₀ := by
    dsimp only [G_PS, f₀]
    rw [sliceLastOneHom_map m cc, hG_mod_m, sliceLastOneHom_powerSum K hm1]
  obtain ⟨c₀, y₀, hy₀_inj, hy₀_root, hy₀_pderiv, hy₀_jac⟩ :=
    exists_powerSum_critFlag_zeros (K := K) hm hd
  let cPS : Fin (m - 2) → PowerSeries K := fun t ↦ ιPS (c₀ t)
  let cL : Fin (m - 2) → LaurentSeries K := fun t ↦ ιL (cPS t)
  let H_PS : Fin (m - 1) → MvPolynomial (Fin (m - 1)) (PowerSeries K) :=
    critFlagSys hm G_PS cPS
  have hH_mod : (fun j ↦ MvPolynomial.map cc (H_PS j)) = critFlagSys hm f₀ c₀ := by
    funext j
    dsimp only [H_PS]
    unfold critFlagSys
    split_ifs with hj
    · rw [map_sub, map_mul, MvPolynomial.map_C, ← MvPolynomial.pderiv_map,
          ← MvPolynomial.pderiv_map, hG_mod]
      have hcc_t : cc (cPS ⟨j.val, hj⟩) = c₀ ⟨j.val, hj⟩ := by simp [cc, cPS, ιPS]
      rw [hcc_t]
    · exact hG_mod
  have hH_laur : ∀ j : Fin (m - 1),
      MvPolynomial.map ιL (H_PS j) = critFlagSys hm B.evalPoly cL j := by
    intro j
    dsimp only [H_PS, cL]
    unfold critFlagSys
    split_ifs with hj
    · rw [map_sub, map_mul, MvPolynomial.map_C, ← MvPolynomial.pderiv_map,
          ← MvPolynomial.pderiv_map, hB_poly]
    · exact hB_poly.symm
  choose yPS hyPS using fun α : Fin M_pts ↦
    hensel_lift_mvPoly H_PS (y₀ α)
      (fun j ↦ by rw [congrFun hH_mod j]; exact hy₀_root α j)
      (by rw [hH_mod]; exact hy₀_jac α)
  let yL : Fin M_pts → Fin (m - 1) → LaurentSeries K := fun α ↦ ιL ∘ yPS α
  have hinj_L : Function.Injective ιL := HahnSeries.ofPowerSeries_injective
  have hyL_inj : Function.Injective yL := by
    intro α₁ α₂ heq
    apply hy₀_inj
    funext i
    have hps_eq : yPS α₁ i = yPS α₂ i := hinj_L (congrFun heq i)
    rw [← (hyPS α₁).1 i, ← (hyPS α₂).1 i, hps_eq]
  have hyL_root : ∀ (α : Fin M_pts) (j : Fin (m - 1)),
      MvPolynomial.eval (yL α) (critFlagSys hm B.evalPoly cL j) = 0 := by
    intro α j
    change MvPolynomial.eval (ιL ∘ yPS α) (critFlagSys hm B.evalPoly cL j) = 0
    rw [← hH_laur j, ← ringHom_eval_mvPoly ιL (yPS α) (H_PS j), (hyPS α).2 j, map_zero]
  have hyL_pderiv : ∀ α : Fin M_pts,
      MvPolynomial.eval (yL α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ B.evalPoly) ≠ 0 := by
    intro α h0
    change MvPolynomial.eval (ιL ∘ yPS α) _ = 0 at h0
    rw [hB_poly, MvPolynomial.pderiv_map, ← ringHom_eval_mvPoly ιL (yPS α)] at h0
    have hps0 : MvPolynomial.eval (yPS α) (MvPolynomial.pderiv ⟨m - 2, by omega⟩ G_PS) = 0 :=
      hinj_L (h0.trans (map_zero ιL).symm)
    have hcc0 := congrArg cc hps0
    rw [map_zero, ringHom_eval_mvPoly cc (yPS α)] at hcc0
    have hy0_eq : (cc ∘ yPS α) = y₀ α := funext ((hyPS α).1)
    rw [hy0_eq, ← MvPolynomial.pderiv_map, hG_mod] at hcc0
    exact hy₀_pderiv α hcc0
  have hyL_jac : ∀ α : Fin M_pts,
      (polyJacobian (critFlagSys hm B.evalPoly cL) (yL α)).det ≠ 0 := by
    intro α h0
    have hmat_L : polyJacobian (critFlagSys hm B.evalPoly cL) (yL α) =
        ιL.mapMatrix (polyJacobian H_PS (yPS α)) := by
      refine Matrix.ext fun j i ↦ ?_
      change MvPolynomial.eval (yL α) (MvPolynomial.pderiv i (critFlagSys hm B.evalPoly cL j)) =
        ιL (MvPolynomial.eval (yPS α) (MvPolynomial.pderiv i (H_PS j)))
      rw [← hH_laur j, MvPolynomial.pderiv_map, ringHom_eval_mvPoly ιL (yPS α)]
    rw [hmat_L, ← RingHom.map_det] at h0
    have hdet_ps0 : (polyJacobian H_PS (yPS α)).det = 0 :=
      hinj_L (h0.trans (map_zero ιL).symm)
    have hmat_cc : cc.mapMatrix (polyJacobian H_PS (yPS α)) =
        polyJacobian (critFlagSys hm f₀ c₀) (y₀ α) := by
      refine Matrix.ext fun j i ↦ ?_
      change cc (MvPolynomial.eval (yPS α) (MvPolynomial.pderiv i (H_PS j))) =
        MvPolynomial.eval (y₀ α) (MvPolynomial.pderiv i (critFlagSys hm f₀ c₀ j))
      rw [ringHom_eval_mvPoly cc (yPS α), show (cc ∘ yPS α) = y₀ α from funext ((hyPS α).1),
          ← MvPolynomial.pderiv_map, congrFun hH_mod j]
    have hdet_cc0 := congrArg cc hdet_ps0
    rw [map_zero, RingHom.map_det, hmat_cc] at hdet_cc0
    exact hy₀_jac α hdet_cc0
  exact ⟨cL, yL, hyL_inj, hyL_root, hyL_pderiv, hyL_jac⟩

/-- **Nonsymmetric Laurent-Series Border Combinatorial Lower Bound for `powerSum`**:
If `powerSum K m d` (`m ≥ 3`, `d ≥ 2`) admits a Laurent-series border representation
(`HasLaurentBorderDetRep`) of size `r`, then `2 ≤ r` and
`d * (d - 1)^(m - 2) ≤ conormalFlagBound r m`. -/
theorem hasLaurentBorderDetRep_powerSum_combinatorial_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasLaurentBorderDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ conormalFlagBound r m := by
  have hr2 : 2 ≤ r := laurentBorderDetRep_powerSum_size_ge_two hm hd hborder
  refine ⟨hr2, ?_⟩
  rcases hborder with ⟨B_m, happrox⟩
  obtain ⟨cL, yL, hyL_inj, hyL_root, hyL_pderiv, hyL_jac⟩ :=
    laurent_powerSum_critFlag_lifts hm hd B_m happrox
  exact @det_critical_flag_bound (LaurentSeries K) _ (charZero_laurentSeries K)
    m r (d * (d - 1) ^ (m - 2)) hm hr2 (B_m.sliceLastOne (by omega)) cL yL
    hyL_inj hyL_root hyL_pderiv hyL_jac

/-- **Symmetric Laurent-Series Border Combinatorial Lower Bound for `powerSum`**:
If `powerSum K m d` (`m ≥ 3`, `d ≥ 2`) admits a symmetric Laurent-series border representation
(`HasLaurentBorderSymDetRep`) of size `r`, then `2 ≤ r` and
`d * (d - 1)^(m - 2) ≤ 2^(m - 2) * r.choose (m - 1)`. -/
theorem hasLaurentBorderSymDetRep_powerSum_combinatorial_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasLaurentBorderSymDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ 2 ^ (m - 2) * r.choose (m - 1) := by
  have hr2 : 2 ≤ r :=
    laurentBorderDetRep_powerSum_size_ge_two hm hd
      (hasLaurentBorderSymDetRep_imp_hasLaurentBorderDetRep hborder)
  refine ⟨hr2, ?_⟩
  rcases hborder with ⟨B_m, hsym_m, happrox⟩
  obtain ⟨cL, yL, hyL_inj, hyL_root, hyL_pderiv, hyL_jac⟩ :=
    laurent_powerSum_critFlag_lifts hm hd B_m happrox
  exact @sym_det_critical_flag_bound (LaurentSeries K) _ (charZero_laurentSeries K)
    m r (d * (d - 1) ^ (m - 2)) hm hr2 (B_m.sliceLastOne (by omega))
    (B_m.isSymmetric_sliceLastOne (by omega) hsym_m) cL yL
    hyL_inj hyL_root hyL_pderiv hyL_jac

/-- **Nonsymmetric Algebraic-Border Combinatorial Lower Bound for `powerSum`**:
If `powerSum K m d` (`m ≥ 3`, `d ≥ 2`) admits an algebraic border determinantal representation
(`HasBorderDetRep`) of size `r`, then `2 ≤ r` and `d * (d - 1)^(m - 2) ≤ conormalFlagBound r m`. -/
theorem hasBorderDetRep_powerSum_combinatorial_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ conormalFlagBound r m := by
  have hr2 : 2 ≤ r := borderDetRep_powerSum_size_ge_two hm hd hborder
  exact inZariskiClosureDetRep_powerSum_combinatorial_lb hm hd
    (hasBorderDetRep_imp_inZariskiClosureDetRep (by omega) hborder)

/-- **Symmetric Algebraic-Border Combinatorial Lower Bound for `powerSum`**:
If `powerSum K m d` (`m ≥ 3`, `d ≥ 2`) admits a symmetric algebraic border determinantal
representation (`HasBorderSymDetRep`) of size `r`, then `2 ≤ r` and
`d * (d - 1)^(m - 2) ≤ 2^(m - 2) * r.choose (m - 1)`. -/
theorem hasBorderSymDetRep_powerSum_combinatorial_lb
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {m d r : ℕ}
    (hm : 3 ≤ m) (hd : 2 ≤ d)
    (hborder : HasBorderSymDetRep K (powerSum K m d) r) :
    2 ≤ r ∧ d * (d - 1) ^ (m - 2) ≤ 2 ^ (m - 2) * r.choose (m - 1) := by
  have hr2 : 2 ≤ r :=
    borderDetRep_powerSum_size_ge_two hm hd (hasBorderSymDetRep_imp_hasBorderDetRep hborder)
  exact inZariskiClosureSymDetRep_powerSum_combinatorial_lb hm hd
    (hasBorderSymDetRep_imp_inZariskiClosureSymDetRep (by omega) hborder)

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
