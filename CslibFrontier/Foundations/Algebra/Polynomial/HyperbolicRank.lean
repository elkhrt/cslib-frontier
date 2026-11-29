/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.HyperbolicCones
public import CslibFrontier.Foundations.Algebra.Polynomial.Barrier

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Hyperbolic Rank-One Vectors, Directional Derivatives, and Cone Barrier Bounds

This module proves the structural properties of hyperbolic trace, hyperbolic rank, and directional
derivatives needed for both the independent hyperbolic deviations theorem and the strongly Rayleigh
extension:

1. `hyperbolicTrace_nonneg_of_mem_closedCone`, `hyperbolicNorm_le_trace_of_mem_closedCone`, and
   `hyperbolicNorm_eq_trace_of_rank_le_one`.
2. `dirDeriv` algebraic rules (`dirDeriv_C`, `dirDeriv_add`, `dirDeriv_mul`, `dirDeriv_X`) and
   `pderiv_eval₂Hom_linear`: partial derivatives of `h(∑ z_j w_j)` equal directional derivatives.
3. `natDegree_lineRestrictAdd_le_one_of_rank_le_one`: when `hyperbolicRank h e v ≤ 1`, the map
   `t ↦ h(x + t v)` is affine (`natDegree ≤ 1`) for every `x : ι → ℝ`, yielding
   `eval_add_smul_of_rank_le_one` (`h(x + t v) = h(x) + t · (D_v h)(x)`) and
   `dirDeriv_dirDeriv_of_rank_le_one` (`D_v (D_v h) = 0`).
4. `dirDeriv_div_le_trace_div`: for `u, v ∈ closedCone h e` and `a > 0`,
   `(D_v h)(a • e + u) / h(a • e + u) ≤ tr_h[v] / a`, proved via `barrier_antitone` on the
   3-variable real-stable polynomial `(s, z, y) ↦ h(s • e + z • v + y • u)`.
-/

namespace CslibFrontier

open scoped BigOperators
open MvPolynomial

public section

theorem hyperbolicTrace_nonneg_of_mem_closedCone {ι : Type*} {h : MvPolynomial ι ℝ}
    {e x : ι → ℝ} (hx : x ∈ closedCone h e) :
    0 ≤ hyperbolicTrace h e x :=
  Multiset.sum_nonneg fun r hr => hx r hr

theorem hyperbolicNorm_le_trace_of_mem_closedCone {ι : Type*} {h : MvPolynomial ι ℝ}
    {e x : ι → ℝ} (hx : x ∈ closedCone h e) :
    hyperbolicNorm h e x ≤ hyperbolicTrace h e x := by
  rw [hyperbolicTrace_eq_roots_sum]
  refine (hyperbolicNorm_le_iff_abs_roots h e x
    (Multiset.sum_nonneg fun t ht => hx t ht)).mpr fun r hr => ?_
  rw [abs_of_nonneg (hx r hr)]
  exact Multiset.single_le_sum (fun t ht => hx t ht) r hr

theorem hyperbolicNorm_eq_trace_of_rank_le_one {ι : Type*} {h : MvPolynomial ι ℝ}
    {e x : ι → ℝ} (hx : x ∈ closedCone h e) (hrk : hyperbolicRank h e x ≤ 1) :
    hyperbolicNorm h e x = hyperbolicTrace h e x := by
  let roots := (lineRestrict h e x).roots
  let nz := roots.filter (fun r => decide (r ≠ 0))
  have hpart : nz + roots.filter (fun r => decide (r = 0)) = roots := by
    have hnot : (fun r : ℝ => !decide (r ≠ 0)) = fun r => decide (r = 0) := by
      funext r; simp
    simpa [nz, hnot] using Multiset.filter_add_not (fun r : ℝ => decide (r ≠ 0)) roots
  have hzero_sum : (roots.filter (fun r => decide (r = 0))).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro r hr
    simpa using (Multiset.mem_filter.mp hr).2
  have htr_eq : hyperbolicTrace h e x = nz.sum := by
    rw [hyperbolicTrace_eq_roots_sum]
    change roots.sum = nz.sum
    rw [← hpart, Multiset.sum_add, hzero_sum, add_zero]
  by_cases hnz0 : nz.card = 0
  · have hnz_empty : nz = 0 := Multiset.card_eq_zero.mp hnz0
    rw [htr_eq, hnz_empty, Multiset.sum_zero]
    have hall0 : ∀ r ∈ roots, r = 0 := by
      intro r hr
      by_contra hne
      have hmem : r ∈ nz := Multiset.mem_filter.mpr ⟨hr, by simp [hne]⟩
      rw [hnz_empty] at hmem
      simp at hmem
    exact le_antisymm
      ((hyperbolicNorm_le_iff_abs_roots h e x le_rfl).mpr fun r hr => by
        rw [hall0 r hr, abs_zero])
      (hyperbolicNorm_nonneg h e x)
  · have hnz1 : nz.card = 1 := le_antisymm hrk (Nat.one_le_iff_ne_zero.mpr hnz0)
    obtain ⟨r₀, hr₀_eq⟩ := Multiset.card_eq_one.mp hnz1
    have hr₀_mem : r₀ ∈ roots :=
      (Multiset.mem_filter.mp (hr₀_eq ▸ Multiset.mem_singleton_self r₀)).1
    have hr₀_nn : 0 ≤ r₀ := hx r₀ hr₀_mem
    have htr_r₀ : hyperbolicTrace h e x = r₀ := by
      rw [htr_eq, hr₀_eq, Multiset.sum_singleton]
    rw [htr_r₀]
    have hs : roots.toFinset.Nonempty := ⟨r₀, Multiset.mem_toFinset.mpr hr₀_mem⟩
    rw [hyperbolicNorm_eq_sup' hs]
    refine le_antisymm (Finset.sup'_le _ _ fun r hr => ?_) ?_
    · have hr_mem : r ∈ roots := Multiset.mem_toFinset.mp hr
      by_cases hr0 : r = 0
      · subst hr0; simpa using hr₀_nn
      · have hmem_nz : r ∈ nz := Multiset.mem_filter.mpr ⟨hr_mem, by simp [hr0]⟩
        rw [hr₀_eq, Multiset.mem_singleton] at hmem_nz
        subst hmem_nz
        rw [abs_of_nonneg hr₀_nn]
    · have := Finset.le_sup' abs (Multiset.mem_toFinset.mpr hr₀_mem)
      rwa [abs_of_nonneg hr₀_nn] at this

theorem dirDeriv_eq_sum_of_subset {ι : Type*} (R : MvPolynomial ι ℝ) (S : Finset ι)
    (hS : R.vars ⊆ S) (v : ι → ℝ) :
    dirDeriv R v = ∑ k ∈ S, C (v k) * MvPolynomial.pderiv k R := by
  classical
  rw [dirDeriv_eq_sum_vars]
  exact Finset.sum_subset (f := fun k => C (v k) * MvPolynomial.pderiv k R) hS
    fun k _ hkR => by rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hkR, mul_zero]

theorem dirDeriv_C {ι : Type*} (c : ℝ) (v : ι → ℝ) :
    dirDeriv (C c) v = 0 := by
  rw [dirDeriv_eq_sum_of_subset (C c) ∅ (by simp) v]
  simp

theorem dirDeriv_X {ι : Type*} (k : ι) (v : ι → ℝ) :
    dirDeriv (X k) v = C (v k) := by
  have hvx : (X k : MvPolynomial ι ℝ).vars ⊆ {k} := MvPolynomial.vars_X.le
  rw [dirDeriv_eq_sum_of_subset (X k) {k} hvx v]
  simp

theorem dirDeriv_add {ι : Type*} (p q : MvPolynomial ι ℝ) (v : ι → ℝ) :
    dirDeriv (p + q) v = dirDeriv p v + dirDeriv q v := by
  classical
  let S := p.vars ∪ q.vars
  have hpS : p.vars ⊆ S := Finset.subset_union_left
  have hqS : q.vars ⊆ S := Finset.subset_union_right
  have hpqS : (p + q).vars ⊆ S := MvPolynomial.vars_add_subset p q
  rw [dirDeriv_eq_sum_of_subset (p + q) S hpqS v, dirDeriv_eq_sum_of_subset p S hpS v,
    dirDeriv_eq_sum_of_subset q S hqS v, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_add, mul_add]

theorem dirDeriv_mul {ι : Type*} (p q : MvPolynomial ι ℝ) (v : ι → ℝ) :
    dirDeriv (p * q) v = dirDeriv p v * q + p * dirDeriv q v := by
  classical
  let S := p.vars ∪ q.vars
  have hpS : p.vars ⊆ S := Finset.subset_union_left
  have hqS : q.vars ⊆ S := Finset.subset_union_right
  have hpqS : (p * q).vars ⊆ S := MvPolynomial.vars_mul p q
  rw [dirDeriv_eq_sum_of_subset (p * q) S hpqS v, dirDeriv_eq_sum_of_subset p S hpS v,
    dirDeriv_eq_sum_of_subset q S hqS v, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Derivation.leibniz, smul_eq_mul]
  ring

theorem dirDeriv_C_mul {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) (v : ι → ℝ) :
    dirDeriv (C c * p) v = C c * dirDeriv p v := by
  rw [dirDeriv_mul, dirDeriv_C, zero_mul, zero_add]

theorem dirDeriv_sub {ι : Type*} (p q : MvPolynomial ι ℝ) (v : ι → ℝ) :
    dirDeriv (p - q) v = dirDeriv p v - dirDeriv q v := by
  have hpq : p - q = p + C (-1 : ℝ) * q := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  rw [hpq, dirDeriv_add, dirDeriv_C_mul, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

theorem pderiv_eval₂Hom_linear {ι σ : Type*} [Fintype σ]
    (R : MvPolynomial ι ℝ) (w : σ → ι → ℝ) (j : σ) :
    MvPolynomial.pderiv j (MvPolynomial.eval₂Hom C (fun k => ∑ i : σ, C (w i k) * X i) R) =
      MvPolynomial.eval₂Hom C (fun k => ∑ i : σ, C (w i k) * X i) (dirDeriv R (w j)) := by
  classical
  let φ := MvPolynomial.eval₂Hom C (fun k => ∑ i : σ, C (w i k) * X i)
  change MvPolynomial.pderiv j (φ R) = φ (dirDeriv R (w j))
  induction R using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, dirDeriv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, dirDeriv_add, map_add]
  | mul_X p k hp =>
    have hpd : MvPolynomial.pderiv j (∑ i : σ, C (w i k) * X i) = C (w j k) := by
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [MvPolynomial.pderiv_X, hij.symm]
      · intro hjn; exact absurd (Finset.mem_univ j) hjn
    dsimp only [φ]
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      MvPolynomial.eval₂Hom_X', hpd, dirDeriv_mul, dirDeriv_X, map_add, map_mul, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    ring

private lemma natDegree_bivar_lineRestrict_le {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e v x : ι → ℝ) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun j => Polynomial.C (Polynomial.C (e j)) * Polynomial.X -
        Polynomial.C (Polynomial.C (v j) -
          Polynomial.C (x j) * Polynomial.X)) h).natDegree ≤ d := by
  classical
  let φ := MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun j => Polynomial.C (Polynomial.C (e j)) * Polynomial.X -
      Polynomial.C (Polynomial.C (v j) - Polynomial.C (x j) * Polynomial.X))
  change (φ h).natDegree ≤ d
  rw [h.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hdegm : ∑ k ∈ m.support, m k = d := by
    have hw := hh (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← hdegm]
  apply Finset.sum_le_sum
  intro k _
  rw [map_pow, MvPolynomial.eval₂Hom_X']
  refine (Polynomial.natDegree_pow_le).trans ?_
  have hdeg1 : (Polynomial.C (Polynomial.C (e k)) * Polynomial.X -
      Polynomial.C (Polynomial.C (v k) - Polynomial.C (x k) * Polynomial.X)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
  exact (Nat.mul_le_mul_left (m k) hdeg1).trans_eq (mul_one _)

private lemma map_evalRingHom_bivar_lineRestrict {ι : Type*} (R : MvPolynomial ι ℝ)
    (e v x : ι → ℝ) (u : ℝ) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun j => Polynomial.C (Polynomial.C (e j)) * Polynomial.X -
        Polynomial.C (Polynomial.C (v j) - Polynomial.C (x j) * Polynomial.X)) R).map
      (Polynomial.evalRingHom u) = lineRestrict R e (v - u • x) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [lineRestrict_C]
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, hp, hq]
    simp [lineRestrict_add]
  | mul_X p k hp =>
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hp]
    simp only [lineRestrict_mul, lineRestrict_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_sub, map_mul]
    ring

/-- If `hyperbolicRank h e v ≤ 1`, then for every vector `x : ι → ℝ`, the affine line
restriction `t ↦ h(t • v + x)` has univariate degree at most `1`. -/
theorem natDegree_lineRestrictAdd_le_one_of_rank_le_one {ι : Type*} {h : MvPolynomial ι ℝ}
    {d : ℕ} {e v : ι → ℝ} (hh : IsHyperbolic h d e) (hrk : hyperbolicRank h e v ≤ 1)
    (x : ι → ℝ) :
    (lineRestrictAdd h v x).natDegree ≤ 1 := by
  by_cases hd1 : d ≤ 1
  · rw [lineRestrictAdd_eq_lineRestrict_neg]
    exact (natDegree_lineRestrict_le_and_coeff hh.1 v (-x)).1.trans hd1
  have hd2 : 2 ≤ d := by omega
  let p := lineRestrict h e v
  have hp0 : p ≠ 0 := lineRestrict_ne_zero hh.1 hh.2.1.ne' v
  have hsp : p.Splits := hh.2.2 v
  have hnd : p.natDegree = d := natDegree_lineRestrict_eq hh.1 hh.2.1.ne' v
  have hcard : p.roots.card = d := hsp.natDegree_eq_card_roots.symm.trans hnd
  let k := p.rootMultiplicity 0
  have hcnt : p.roots.count 0 = k := Polynomial.count_roots p
  have hk_ge : d - 1 ≤ k := by
    let nz := p.roots.filter (fun r => decide (r ≠ 0))
    have hpart : nz + p.roots.filter (fun r => decide (r = 0)) = p.roots := by
      have hnot : (fun r : ℝ => !decide (r ≠ 0)) = fun r => decide (r = 0) := by
        funext r; simp
      simpa [nz, hnot] using Multiset.filter_add_not (fun r : ℝ => decide (r ≠ 0)) p.roots
    have hcard_sum : nz.card + (p.roots.filter (fun r => decide (r = 0))).card = d := by
      rw [← Multiset.card_add, hpart, hcard]
    have hfilter_cnt : (p.roots.filter (fun r => decide (r = 0))).card = p.roots.count 0 := by
      rw [Multiset.count_eq_card_filter_eq]
      congr 1
      ext r
      simp [eq_comm]
    rw [hfilter_cnt, hcnt] at hcard_sum
    have hnz_le : nz.card ≤ 1 := hrk
    omega
  have hk_le : k ≤ d := hcnt ▸ (Multiset.count_le_card 0 p.roots).trans_eq hcard
  obtain ⟨q, hq_fac, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hq_fac hq_ndvd
  have hvan : ∀ i < k, p.coeff i = 0 := fun i hi => by
    rw [hq_fac, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hi))
  have hck : p.coeff k ≠ 0 := by
    rw [hq_fac, Polynomial.coeff_X_pow_mul',
      ite_eq_left_of_eq_true _ _ (eq_true (le_refl k)), Nat.sub_self]
    intro h0
    exact hq_ndvd (Polynomial.X_dvd_iff.mpr h0)
  let φ : Polynomial (Polynomial ℝ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun j => Polynomial.C (Polynomial.C (e j)) * Polynomial.X -
        Polynomial.C (Polynomial.C (v j) - Polynomial.C (x j) * Polynomial.X)) h
  have hφ_deg : φ.natDegree ≤ d := natDegree_bivar_lineRestrict_le hh.1 e v x
  let c : ℕ → Polynomial ℝ := fun i => φ.coeff i
  have hsplit : ∀ u : ℝ,
      (∑ i ∈ Finset.range (d + 1), Polynomial.C ((c i).eval u) * Polynomial.X ^ i).Splits ∧
      (∑ i ∈ Finset.range (d + 1), Polynomial.C ((c i).eval u) * Polynomial.X ^ i) ≠ 0 := by
    intro u
    have hsum_eq : ∑ i ∈ Finset.range (d + 1), Polynomial.C ((c i).eval u) * Polynomial.X ^ i =
        lineRestrict h e (v - u • x) := by
      have hdeg_map : (φ.map (Polynomial.evalRingHom u)).natDegree ≤ d :=
        (Polynomial.natDegree_map_le).trans hφ_deg
      rw [← map_evalRingHom_bivar_lineRestrict h e v x u,
        (φ.map (Polynomial.evalRingHom u)).as_sum_range' (d + 1) (Nat.lt_succ_of_le hdeg_map)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
      rfl
    rw [hsum_eq]
    exact ⟨hh.2.2 _, lineRestrict_ne_zero hh.1 hh.2.1.ne' _⟩
  have hc_eval0 : ∀ i, (c i).eval 0 = p.coeff i := by
    intro i
    have h0 := congrArg (fun R : Polynomial ℝ => R.coeff i)
      (map_evalRingHom_bivar_lineRestrict h e v x 0)
    rw [Polynomial.coeff_map, zero_smul, sub_zero] at h0
    exact h0
  have hc0_vanish := coeff_eq_zero_of_add_lt_rootMultiplicity hsplit hk_le
    (fun i hi => by rw [hc_eval0]; exact hvan i hi) (by rw [hc_eval0]; exact hck)
  have hc0_eq : c 0 = lineRestrict h x v := by
    apply Polynomial.funext
    intro u
    have h0 := congrArg (fun R : Polynomial ℝ => R.coeff 0)
      (map_evalRingHom_bivar_lineRestrict h e v x u)
    rw [Polynomial.coeff_map] at h0
    change (c 0).eval u = (lineRestrict h e (v - u • x)).coeff 0 at h0
    rw [h0, Polynomial.coeff_zero_eq_eval_zero, eval_lineRestrict, eval_lineRestrict]
    rw [show (fun k => (0 : ℝ) * e k - (v - u • x) k) = fun k => u * x k - v k from by
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_sub]
      ring]
  have hrev_van : ∀ j < d - 1, (lineRestrict h x v).coeff j = 0 := fun j hj => by
    rw [← hc0_eq]
    exact hc0_vanish 0 j (Nat.zero_le d) (by omega)
  let revPoly : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C ((lineRestrict h x v).coeff (d - k)) * Polynomial.X ^ k
  have hrev_eq : revPoly = lineRestrictAdd h (-v) x := by
    have hinf : ∀ s : ℝ, s ≠ 0 → revPoly.eval s = (lineRestrictAdd h (-v) x).eval s := by
      intro s hs
      rw [eval_lineRestrictAdd]
      simp only [revPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hdeg := (natDegree_lineRestrict_le_and_coeff hh.1 x v).1
      have hsp' := (lineRestrict h x v).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)
      have hhom : MvPolynomial.eval (fun k => s * (-v) k + x k) h =
          s ^ d * (lineRestrict h x v).eval s⁻¹ := by
        rw [eval_lineRestrict]
        have hsm : (fun k => s * (-v) k + x k) = s • (fun k => s⁻¹ * x k - v k) := by
          funext k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mul_sub]
          rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          ring
        rw [hsm, hh.1.eval_smul]
      rw [hhom, hsp', Nat.succ_eq_add_one, Finset.mul_sum, ← Finset.sum_range_reflect
        (fun k => s ^ d * ((lineRestrict h x v).coeff k * s⁻¹ ^ k)) (d + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, inv_pow]
      have hpow : s ^ d = s ^ (d - j) * s ^ j := by rw [← pow_add, Nat.sub_add_cancel hj_le]
      conv_rhs => rw [hpow]
      field_simp [pow_ne_zero (d - j) hs]
    by_contra hne
    have hdiff_ne : revPoly - lineRestrictAdd h (-v) x ≠ 0 := sub_ne_zero.mpr hne
    let big : ℝ := 1 + ∑ r ∈ (revPoly - lineRestrictAdd h (-v) x).roots.toFinset, |r|
    have hbig_pos : big ≠ 0 := by positivity
    have hbig_mem : big ∈ (revPoly - lineRestrictAdd h (-v) x).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr
        (by rw [Polynomial.IsRoot, Polynomial.eval_sub, hinf big hbig_pos, sub_self]))
    have hle : big ≤ ∑ r ∈ (revPoly - lineRestrictAdd h (-v) x).roots.toFinset, |r| :=
      (le_abs_self big).trans (Finset.single_le_sum (fun r _ => abs_nonneg r) hbig_mem)
    linarith
  have hrev_deg : revPoly.natDegree ≤ 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    by_cases hj1 : j ≤ 1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j).trans hj1)
    · have hj_lt : d - j < d - 1 := by omega
      rw [hrev_van (d - j) hj_lt, map_zero, zero_mul, Polynomial.natDegree_zero]
      exact Nat.zero_le 1
  have hneg_deg : (lineRestrictAdd h (-v) x).natDegree ≤ 1 := hrev_eq ▸ hrev_deg
  have hcomp : lineRestrictAdd h v x = (lineRestrictAdd h (-v) x).comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_comp, eval_lineRestrictAdd, eval_lineRestrictAdd]
    rw [show (fun k => t * v k + x k) =
        fun k => (-Polynomial.X).eval t * (-v) k + x k from by
      funext j
      simp only [Polynomial.eval_neg, Polynomial.eval_X, Pi.neg_apply]
      ring]
  rw [hcomp]
  exact (Polynomial.natDegree_comp_le).trans
    ((Nat.mul_le_mul hneg_deg (by simp)).trans_eq (one_mul 1))

theorem lineRestrictAdd_eq_eval_add_dirDeriv {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e v : ι → ℝ} (hh : IsHyperbolic h d e) (hrk : hyperbolicRank h e v ≤ 1)
    (x : ι → ℝ) :
    lineRestrictAdd h v x =
      Polynomial.C (MvPolynomial.eval x h) + Polynomial.C (MvPolynomial.eval x (dirDeriv h v)) *
        Polynomial.X := by
  have hdeg := natDegree_lineRestrictAdd_le_one_of_rank_le_one hh hrk x
  have hfun0 : (fun k => (0 : ℝ) * v k + x k) = x := by funext j; simp
  have hc0 : (lineRestrictAdd h v x).coeff 0 = MvPolynomial.eval x h := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_lineRestrictAdd, hfun0]
  have hc1 : (lineRestrictAdd h v x).coeff 1 = MvPolynomial.eval x (dirDeriv h v) := by
    have hd := Polynomial.coeff_derivative (lineRestrictAdd h v x) 0
    rw [zero_add, Nat.cast_zero, zero_add, mul_one, Polynomial.coeff_zero_eq_eval_zero,
      derivative_lineRestrictAdd, eval_lineRestrictAdd, hfun0] at hd
    exact hd.symm
  rw [(lineRestrictAdd h v x).as_sum_range' 2 (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
    Finset.sum_range_one, hc0, hc1, Polynomial.monomial_zero_left,
    ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

theorem eval_add_smul_of_rank_le_one {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e v : ι → ℝ} (hh : IsHyperbolic h d e) (hrk : hyperbolicRank h e v ≤ 1)
    (x : ι → ℝ) (t : ℝ) :
    MvPolynomial.eval (x + t • v) h =
      MvPolynomial.eval x h + t * MvPolynomial.eval x (dirDeriv h v) := by
  have h1 := congrArg (fun p : Polynomial ℝ => p.eval t)
    (lineRestrictAdd_eq_eval_add_dirDeriv hh hrk x)
  rw [eval_lineRestrictAdd, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at h1
  have hfun : (fun k => t * v k + x k) = x + t • v := by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← hfun, h1]
  ring

theorem dirDeriv_dirDeriv_of_rank_le_one {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e v : ι → ℝ} (hh : IsHyperbolic h d e) (hrk : hyperbolicRank h e v ≤ 1) :
    dirDeriv (dirDeriv h v) v = 0 := by
  apply MvPolynomial.funext
  intro x
  have h1 := congrArg Polynomial.derivative (lineRestrictAdd_eq_eval_add_dirDeriv hh hrk x)
  rw [derivative_lineRestrictAdd, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_C_mul_X] at h1
  have h2 := congrArg Polynomial.derivative h1
  rw [derivative_lineRestrictAdd, Polynomial.derivative_C] at h2
  have h3 := congrArg (fun p : Polynomial ℝ => p.eval 0) h2
  rw [eval_lineRestrictAdd, Polynomial.eval_zero] at h3
  have hfun : (fun k => (0 : ℝ) * v k + x k) = x := by funext k; simp
  simpa [hfun] using h3

/-- **Cone barrier upper bound**: if `u, v ∈ closedCone h e` and `0 < a`, then
`(D_v h)(a • e + u) / h(a • e + u) ≤ tr_h[v] / a`. -/
theorem dirDeriv_div_le_trace_div {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {u v : ι → ℝ} (hu : u ∈ closedCone h e)
    (hv : v ∈ closedCone h e) {a : ℝ} (ha : 0 < a) :
    MvPolynomial.eval (a • e + u) (dirDeriv h v) / MvPolynomial.eval (a • e + u) h ≤
      hyperbolicTrace h e v / a := by
  let w : Fin 3 → ι → ℝ := ![e, v, u]
  have hw_closed : ∀ j : Fin 3, w j ∈ closedCone h e := fun j => by
    fin_cases j
    · exact openCone_subset_closedCone h e (self_mem_openCone hh)
    · exact hv
    · exact hu
  have hw0_open : w 0 ∈ openCone h e := self_mem_openCone hh
  let P : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.eval₂Hom C (fun k => ∑ j : Fin 3, C (w j k) * X j) h
  have hP_st : IsRealStable P := isRealStable_hyperbolic_cone_sum hh w hw_closed hw0_open
  have heval_pt : ∀ (q : Fin 3 → ℝ) (R : MvPolynomial ι ℝ),
      MvPolynomial.eval q (MvPolynomial.eval₂Hom C (fun k => ∑ j : Fin 3, C (w j k) * X j) R) =
        MvPolynomial.eval (fun k => ∑ j : Fin 3, q j * w j k) R := by
    intro q R
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
    | mul_X p k h1 =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X', map_sum, MvPolynomial.eval_C,
        MvPolynomial.eval_X, h1]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  let pt₀ : Fin 3 → ℝ := ![a, 0, 0]
  let pt₁ : Fin 3 → ℝ := ![a, 0, 1]
  have h_above : AboveRoots P pt₀ := by
    intro q hq
    dsimp only [P]
    rw [heval_pt]
    have hq_open : (fun k => ∑ j : Fin 3, q j * w j k) ∈ openCone h e := by
      have hsplit : (fun k => ∑ j : Fin 3, q j * w j k) =
          q 0 • e + (q 1 • v + q 2 • u) := by
        funext k
        simp [Fin.sum_univ_three, w]
        ring
      rw [hsplit]
      have hq0 : 0 < q 0 := ha.trans_le (hq 0)
      have hq1 : 0 ≤ q 1 := hq 1
      have hq2 : 0 ≤ q 2 := hq 2
      exact openCone_add_closedCone hh (openCone_smul_pos hh (self_mem_openCone hh) hq0)
        (closedCone_add hh (closedCone_smul_nonneg hh hv hq1) (closedCone_smul_nonneg hh hu hq2))
    exact (eval_pos_of_mem_openCone hh hq_open).ne'
  have h_le : ∀ j : Fin 3, pt₀ j ≤ pt₁ j := fun j => by
    fin_cases j <;> simp [pt₀, pt₁]
  have h_ant := barrier_antitone hP_st h_above h_le 1
  have hvec1 : (fun k => ∑ j : Fin 3, pt₁ j * w j k) = a • e + u := by
    funext k
    simp [Fin.sum_univ_three, pt₁, w]
  have hvec0 : (fun k => ∑ j : Fin 3, pt₀ j * w j k) = a • e := by
    funext k
    simp [Fin.sum_univ_three, pt₀, w]
  have hbar1 : barrier P 1 pt₁ =
      MvPolynomial.eval (a • e + u) (dirDeriv h v) / MvPolynomial.eval (a • e + u) h := by
    dsimp only [P]
    rw [barrier_def, pderiv_eval₂Hom_linear, heval_pt, heval_pt, hvec1]
    simp [w]
  have hbar0 : barrier P 1 pt₀ = hyperbolicTrace h e v / a := by
    dsimp only [P]
    rw [barrier_def, pderiv_eval₂Hom_linear, heval_pt, heval_pt, hvec0]
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdir_hom := isHomogeneous_dirDeriv hh.1 v
    by_cases hd0 : d = 0
    · subst hd0
      rw [dirDeriv_zero_of_isHomogeneous_zero hh.1, map_zero, zero_div]
      have h0 : (lineRestrict h e v).roots = 0 := by
        have hnd := natDegree_lineRestrict_eq hh.1 hh.2.1.ne' v
        rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, Polynomial.roots_C]
      rw [hyperbolicTrace_eq_roots_sum, h0, Multiset.sum_zero, zero_div]
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    rw [hdir_hom.eval_smul, hh.1.eval_smul, hyperbolicTrace_eq_eval_dirDeriv_div hh]
    have hpow : a ^ d = a ^ (d - 1) * a := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_add, pow_one]
    rw [hpow]
    have ha_pow : a ^ (d - 1) ≠ 0 := pow_ne_zero _ ha.ne'
    have he0 : MvPolynomial.eval e h ≠ 0 := hh.2.1.ne'
    field_simp [ha.ne', ha_pow, he0]
  rw [hbar1, hbar0] at h_ant
  exact h_ant

end

end CslibFrontier
