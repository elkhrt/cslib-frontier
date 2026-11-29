/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact

/-!
# Real-Rooted Polynomials, Continuity of Roots, and Polynomial Hurwitz

This module develops foundational univariate real-rooted polynomial infrastructure:

1. **Sorted real roots and largest root** (`sortedRoots`, `maxRoot`): descending root ordering and
   factorization/sign properties for any `p : ℝ[X]` with `p.Splits`.
2. **Cauchy root bound and continuity of roots** (`abs_root_le_cauchy`,
   `splits_and_tendsto_sortedRoots`): fixed-degree coefficient-wise limits preserve splitting and
   have convergent sorted roots.
3. **Polynomial Hurwitz theorem over `ℂ`** (`polynomial_hurwitz`,
   `splits_iff_no_upperHalfPlane_root`, `splits_of_tendsto_coeffs`): degree-bounded limits of
   polynomials nonvanishing on an open set `U ⊆ ℂ` are either identically zero or nonvanishing on
   `U`.
4. **Order-of-vanishing lemma** (`coeff_eq_zero_of_add_lt_rootMultiplicity`): if a real-rooted
   bivariate polynomial family `r ↦ ∑ i ≤ d, (c i)(u) r^i` has a zero of multiplicity `k` at
   `(r, u) = (0, 0)`, then every nonzero coefficient `(c i).coeff j` satisfies `i + j ≥ k`.
-/

namespace CslibFrontier

open scoped BigOperators Topology
open Polynomial Filter Set

private theorem list_perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun a => !p a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, h, Bool.not_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons a ih

private theorem multiset_map_fin_univ {α : Type*} {d : ℕ} (f : Fin d → α) :
    Finset.univ.val.map f = ↑(List.ofFn f) := by
  have huniv : (Finset.univ : Finset (Fin d)).val = ↑(List.finRange d) := rfl
  rw [huniv, Multiset.map_coe, List.ofFn_eq_map]

public section

/-- A univariate real polynomial is real-rooted if it is nonzero and splits over `ℝ`. -/
@[expose] public def IsRealRooted (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits

/-- The largest real root of `p : ℝ[X]`, defaulting to `0` when `p` has no real roots. -/
public noncomputable def maxRoot (p : ℝ[X]) : ℝ :=
  if h : p.roots.toFinset.Nonempty then p.roots.toFinset.max' h else 0

/-- The descending sorted tuple of roots of a real-rooted polynomial `p : ℝ[X]` of degree `d`. -/
public noncomputable def sortedRoots (p : ℝ[X]) (d : ℕ) : Fin d → ℝ :=
  if h : p.roots.card = d then
    fun i => (p.roots.sort (· ≥ ·)).get ⟨i.1, by simp [h]⟩
  else
    fun _ => 0

theorem card_roots_of_splits {p : ℝ[X]} (hp : p.Splits) :
    p.roots.card = p.natDegree :=
  (Polynomial.Splits.natDegree_eq_card_roots hp).symm

theorem roots_toFinset_nonempty {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) :
    p.roots.toFinset.Nonempty := by
  have hcard : p.roots.card = p.natDegree := card_roots_of_splits hp
  have hne : p.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨r, Multiset.mem_toFinset.mpr hr⟩

theorem maxRoot_mem_roots {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) :
    maxRoot p ∈ p.roots := by
  have hne := roots_toFinset_nonempty hp hdeg
  simp only [maxRoot, hne, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)

theorem isRoot_maxRoot {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) :
    p.IsRoot (maxRoot p) :=
  (Polynomial.mem_roots (by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega)).mp (maxRoot_mem_roots hp hdeg)

theorem le_maxRoot {p : ℝ[X]} {r : ℝ} (hr : r ∈ p.roots) :
    r ≤ maxRoot p := by
  have hne : p.roots.toFinset.Nonempty := ⟨r, Multiset.mem_toFinset.mpr hr⟩
  simp only [maxRoot, hne, ↓reduceDIte]
  exact Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)

theorem maxRoot_le_iff {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) {M : ℝ} :
    maxRoot p ≤ M ↔ ∀ r ∈ p.roots, r ≤ M := by
  constructor
  · intro h r hr
    exact (le_maxRoot hr).trans h
  · intro h
    exact h (maxRoot p) (maxRoot_mem_roots hp hdeg)

theorem maxRoot_lt_iff {p : ℝ[X]} (hp : p.Splits) (hdeg : 0 < p.natDegree) {M : ℝ} :
    maxRoot p < M ↔ ∀ r ∈ p.roots, r < M := by
  constructor
  · intro h r hr
    exact (le_maxRoot hr).trans_lt h
  · intro h
    exact h (maxRoot p) (maxRoot_mem_roots hp hdeg)

theorem eval_eq_leadingCoeff_mul_prod_roots {p : ℝ[X]} (hp : p.Splits) (x : ℝ) :
    p.eval x = p.leadingCoeff * (p.roots.map fun r => x - r).prod :=
  hp.eval_eq_prod_roots x

theorem eval_pos_of_maxRoot_lt {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : maxRoot p < x) :
    0 < p.eval x := by
  rw [eval_eq_leadingCoeff_mul_prod_roots hp]
  apply mul_pos hlc
  apply Multiset.prod_pos
  intro y hy
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact sub_pos.mpr ((le_maxRoot hr).trans_lt hx)

theorem eval_nonneg_of_maxRoot_le {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : maxRoot p ≤ x) :
    0 ≤ p.eval x := by
  rw [eval_eq_leadingCoeff_mul_prod_roots hp]
  apply mul_nonneg hlc.le
  apply Multiset.prod_nonneg
  intro y hy
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact sub_nonneg.mpr ((le_maxRoot hr).trans hx)

theorem maxRoot_ge_of_eval_nonpos {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : p.eval x ≤ 0) :
    x ≤ maxRoot p := by
  by_contra hlt
  push Not at hlt
  linarith [eval_pos_of_maxRoot_lt hp hlc hlt]

theorem sortedRoots_antitone {p : ℝ[X]} (hp : p.Splits) {d : ℕ} (hd : p.natDegree = d) :
    Antitone (sortedRoots p d) := by
  have hcard : p.roots.card = d := by rw [card_roots_of_splits hp, hd]
  intro i j hij
  simp only [sortedRoots, hcard, ↓reduceDIte]
  have hpair := Multiset.pairwise_sort p.roots (· ≥ ·)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpair ⟨i.1, by simp [hcard]⟩ ⟨j.1, by simp [hcard]⟩ hlt

theorem sortedRoots_multiset_eq {p : ℝ[X]} (hp : p.Splits) {d : ℕ} (hd : p.natDegree = d) :
    (Finset.univ.val.map (sortedRoots p d)) = p.roots := by
  have hcard : p.roots.card = d := by rw [card_roots_of_splits hp, hd]
  have hlen : (p.roots.sort (· ≥ ·)).length = d := by simp [hcard]
  have hlist : List.ofFn (sortedRoots p d) = p.roots.sort (· ≥ ·) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [sortedRoots, hcard]
  rw [multiset_map_fin_univ, hlist, Multiset.sort_eq]

theorem sortedRoots_zero_eq_maxRoot {p : ℝ[X]} (hp : p.Splits) {d : ℕ}
    (hd : p.natDegree = d) (hd0 : 0 < d) :
    sortedRoots p d ⟨0, hd0⟩ = maxRoot p := by
  have hm := sortedRoots_multiset_eq hp hd
  have hmem : sortedRoots p d ⟨0, hd0⟩ ∈ p.roots := by
    rw [← hm]
    exact Multiset.mem_map.mpr ⟨⟨0, hd0⟩, Finset.mem_univ_val _, rfl⟩
  apply le_antisymm
  · exact le_maxRoot hmem
  · have hmax := maxRoot_mem_roots hp (by omega)
    rw [← hm] at hmax
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmax
    rw [← hj]
    exact sortedRoots_antitone hp hd (Nat.zero_le j.1)

theorem eval_eq_leadingCoeff_mul_prod_sortedRoots {p : ℝ[X]} (hp : p.Splits) {d : ℕ}
    (hd : p.natDegree = d) (x : ℝ) :
    p.eval x = p.leadingCoeff * ∏ i : Fin d, (x - sortedRoots p d i) := by
  rw [eval_eq_leadingCoeff_mul_prod_roots hp, ← sortedRoots_multiset_eq hp hd]
  congr 1
  rw [Multiset.map_map]
  rfl

/-- Cauchy bound: every root `r` of a nonzero polynomial `p` over `ℝ` satisfies
`|r| ≤ 1 + (∑ i < natDegree, |coeff i|) / |leadingCoeff|`. -/
theorem abs_root_le_cauchy {p : ℝ[X]} {r : ℝ} (hr : r ∈ p.roots) :
    |r| ≤ 1 + (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) / |p.leadingCoeff| := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, roots_zero] at hr; exact Multiset.notMem_zero r hr
  have hlc : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp0)
  by_cases hr1 : |r| ≤ 1
  · have hnonneg : 0 ≤ (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) / |p.leadingCoeff| :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hlc.le
    linarith
  · push Not at hr1
    have hroot : p.eval r = 0 := (mem_roots hp0).mp hr
    rw [eval_eq_sum_range, Finset.sum_range_succ] at hroot
    have hlead : p.leadingCoeff * r ^ p.natDegree =
        -(∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i) := by
      rw [← coeff_natDegree]
      linarith
    have h1 : |p.leadingCoeff| * |r| ^ p.natDegree ≤
        ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |r| ^ i := by
      calc |p.leadingCoeff| * |r| ^ p.natDegree
          = |p.leadingCoeff * r ^ p.natDegree| := by rw [abs_mul, abs_pow]
        _ = |∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i| := by
            rw [hlead, abs_neg]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i * r ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |r| ^ i := by
            congr 1; ext i; rw [abs_mul, abs_pow]
    have h2 : ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |r| ^ i ≤
        (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |r| ^ (p.natDegree - 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hilt : i < p.natDegree := Finset.mem_range.mp hi
      have hpow : |r| ^ i ≤ |r| ^ (p.natDegree - 1) :=
        pow_le_pow_right₀ hr1.le (by omega)
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    have hdeg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [hd0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty] at h1
      linarith
    have hpow_pos : 0 < |r| ^ (p.natDegree - 1) := pow_pos (by linarith) _
    have hsplit : |r| ^ p.natDegree = |r| * |r| ^ (p.natDegree - 1) := by
      conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hsplit] at h1
    have h3 : |p.leadingCoeff| * |r| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| := by
      nlinarith
    have h4 : |r| ≤ (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) / |p.leadingCoeff| :=
      (le_div_iff₀' hlc).mpr h3
    linarith

/-- Continuity of sorted roots for a sequence of fixed-degree real-rooted polynomials converging
coefficient-wise to a polynomial of the same degree. -/
theorem splits_and_tendsto_sortedRoots {d : ℕ} {f : ℕ → ℝ[X]} {g : ℝ[X]}
    (hf_splits : ∀ k, (f k).Splits)
    (hf_deg : ∀ k, (f k).natDegree = d)
    (hg_deg : g.natDegree = d)
    (hg_lc : g.leadingCoeff ≠ 0)
    (hconv : ∀ i ≤ d, Tendsto (fun k => (f k).coeff i) atTop (𝓝 (g.coeff i))) :
    g.Splits ∧ ∀ i : Fin d, Tendsto (fun k => sortedRoots (f k) d i) atTop
      (𝓝 (sortedRoots g d i)) := by
  have hlc_conv : Tendsto (fun k => (f k).leadingCoeff) atTop (𝓝 g.leadingCoeff) := by
    simpa [Polynomial.leadingCoeff, hf_deg, hg_deg] using hconv d le_rfl
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ i : Fin d, |sortedRoots (f k) d i| ≤ M := by
    have hlc_half : ∀ᶠ k in atTop, |g.leadingCoeff| / 2 < |(f k).leadingCoeff| := by
      have h1 : Tendsto (fun k => |(f k).leadingCoeff|) atTop (𝓝 |g.leadingCoeff|) :=
        hlc_conv.abs
      exact h1.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hg_lc)))
    have hsum_conv : Tendsto (fun k => ∑ i ∈ Finset.range d, |(f k).coeff i|) atTop
        (𝓝 (∑ i ∈ Finset.range d, |g.coeff i|)) := by
      apply tendsto_finsetSum
      intro i hi
      exact (hconv i (le_of_lt (Finset.mem_range.mp hi))).abs
    have hsum_bdd : ∀ᶠ k in atTop,
        ∑ i ∈ Finset.range d, |(f k).coeff i| < (∑ i ∈ Finset.range d, |g.coeff i|) + 1 :=
      hsum_conv.eventually (Iio_mem_nhds (lt_add_one _))
    refine ⟨1 + ((∑ i ∈ Finset.range d, |g.coeff i|) + 1) / (|g.leadingCoeff| / 2), ?_, ?_⟩
    · positivity
    · filter_upwards [hlc_half, hsum_bdd] with k hkl hks i
      have hmem : sortedRoots (f k) d i ∈ (f k).roots := by
        rw [← sortedRoots_multiset_eq (hf_splits k) (hf_deg k)]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
      have hcauchy := abs_root_le_cauchy hmem
      rw [hf_deg k] at hcauchy
      have hpos : 0 < |g.leadingCoeff| / 2 := half_pos (abs_pos.mpr hg_lc)
      have hdiv : (∑ j ∈ Finset.range d, |(f k).coeff j|) / |(f k).leadingCoeff| ≤
          ((∑ j ∈ Finset.range d, |g.coeff j|) + 1) / (|g.leadingCoeff| / 2) := by
        calc (∑ j ∈ Finset.range d, |(f k).coeff j|) / |(f k).leadingCoeff|
            ≤ ((∑ j ∈ Finset.range d, |g.coeff j|) + 1) / |(f k).leadingCoeff| :=
              div_le_div_of_nonneg_right hks.le (abs_nonneg _)
          _ ≤ ((∑ j ∈ Finset.range d, |g.coeff j|) + 1) / (|g.leadingCoeff| / 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos hkl.le
      linarith
  obtain ⟨M, _, hM⟩ := hbdd
  have hlimit_eq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (r : Fin d → ℝ),
      Tendsto (fun k => sortedRoots (f (φ k)) d) atTop (𝓝 r) →
      Antitone r ∧ g = C g.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
    intro φ hφ r hr
    have hr_anti : Antitone r := by
      intro i j hij
      exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hr) j) ((tendsto_pi_nhds.mp hr) i)
        (Eventually.of_forall fun k => sortedRoots_antitone (hf_splits (φ k)) (hf_deg (φ k)) hij)
    refine ⟨hr_anti, ?_⟩
    apply Polynomial.funext
    intro x
    have hLHS : Tendsto (fun k => (f (φ k)).eval x) atTop (𝓝 (g.eval x)) := by
      have hfeq : ∀ k, (f (φ k)).eval x = ∑ i ∈ Finset.range (d + 1), (f (φ k)).coeff i * x ^ i :=
        fun k => by rw [eval_eq_sum_range, hf_deg (φ k)]
      have hgeq : g.eval x = ∑ i ∈ Finset.range (d + 1), g.coeff i * x ^ i := by
        rw [eval_eq_sum_range, hg_deg]
      simp_rw [hfeq, hgeq]
      apply tendsto_finsetSum
      intro i hi
      have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ((hconv i hile).comp hφ.tendsto_atTop).mul_const _
    have hRHS : Tendsto (fun k => (f (φ k)).eval x) atTop
        (𝓝 ((C g.leadingCoeff * ∏ i : Fin d, (X - C (r i))).eval x)) := by
      simp_rw [fun k =>
        eval_eq_leadingCoeff_mul_prod_sortedRoots (hf_splits (φ k)) (hf_deg (φ k)) x]
      rw [eval_mul, eval_C, eval_prod]
      apply (hlc_conv.comp hφ.tendsto_atTop).mul
      apply tendsto_finsetProd
      intro i _
      simp only [eval_sub, eval_X, eval_C]
      exact tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr) i)
    exact tendsto_nhds_unique hLHS hRHS
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hM
  have hmem_shift : ∀ k, sortedRoots (f (k + N0)) d ∈
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-M) M := by
    intro k i _
    exact abs_le.mp (hN0 (k + N0) (Nat.le_add_left N0 k) i)
  obtain ⟨r0, _, ψ, hψ_mono, hr0⟩ := hK.tendsto_subseq hmem_shift
  have hφ0_mono : StrictMono (fun k => ψ k + N0) :=
    fun a b hab => Nat.add_lt_add_right (hψ_mono hab) _
  obtain ⟨_, hg_fac⟩ := hlimit_eq (fun k => ψ k + N0) hφ0_mono r0 hr0
  have hg_splits : g.Splits := by
    rw [hg_fac]
    exact (Splits.C _).mul (Splits.prod (fun i _ => Splits.X_sub_C _))
  have huniq : ∀ (r : Fin d → ℝ), Antitone r →
      g = C g.leadingCoeff * ∏ i : Fin d, (X - C (r i)) → r = sortedRoots g d := by
    intro r hr_anti hgr
    have hroots_r : g.roots = Finset.univ.val.map r := by
      rw [hgr, roots_C_mul _ hg_lc, roots_prod]
      · simp [roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    have hsort : List.ofFn r = g.roots.sort (· ≥ ·) := by
      have hperm : (List.ofFn r).Perm (g.roots.sort (· ≥ ·)) := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hroots_r, multiset_map_fin_univ]
      apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      · rw [List.pairwise_iff_get]
        intro i j hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact hr_anti (le_of_lt hij)
      · exact Multiset.pairwise_sort _ _
      · exact hperm
    have hsort2 : List.ofFn (sortedRoots g d) = g.roots.sort (· ≥ ·) := by
      have hcard : g.roots.card = d := by rw [card_roots_of_splits hg_splits, hg_deg]
      apply List.ext_getElem
      · simp [hcard]
      · intro i hi1 hi2
        simp [sortedRoots, hcard]
    funext i
    have hget := congrArg (fun l => l[i.1]?) (hsort.trans hsort2.symm)
    simpa using hget
  refine ⟨hg_splits, fun i => ?_⟩
  have htend : Tendsto (fun k => sortedRoots (f k) d) atTop (𝓝 (sortedRoots g d)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hfreq : ∃ᶠ k in atTop, N0 ≤ k ∧ ε ≤ dist (sortedRoots (f k) d) (sortedRoots g d) := by
      rw [Filter.frequently_atTop]
      intro m
      obtain ⟨k, hkm, hkd⟩ := hnot (max m N0)
      exact ⟨k, (le_max_left m N0).trans hkm, (le_max_right m N0).trans hkm, hkd⟩
    obtain ⟨seq, hseq_mono, hseq_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hseq_mem : ∀ k, sortedRoots (f (seq k)) d ∈
        Set.pi Set.univ fun _ : Fin d => Set.Icc (-M) M := by
      intro k j _
      exact abs_le.mp (hN0 _ (hseq_prop k).1 j)
    obtain ⟨r', _, χ, hχ_mono, hr'⟩ := hK.tendsto_subseq hseq_mem
    obtain ⟨hr'_anti, hgr'⟩ := hlimit_eq (seq ∘ χ) (hseq_mono.comp hχ_mono) r' hr'
    have hr'_eq : r' = sortedRoots g d := huniq r' hr'_anti hgr'
    rw [hr'_eq] at hr'
    obtain ⟨K, hK'⟩ := Metric.tendsto_atTop.mp hr' ε hε
    have h1 : dist (sortedRoots (f (seq (χ K))) d) (sortedRoots g d) < ε := hK' K le_rfl
    have h2 : ε ≤ dist (sortedRoots (f (seq (χ K))) d) (sortedRoots g d) := (hseq_prop (χ K)).2
    exact not_lt.mpr h2 h1
  exact (tendsto_pi_nhds.mp htend) i

/-- **Polynomial Hurwitz theorem over `ℂ`**: if a sequence of complex polynomials of uniformly
bounded degree `≤ D` converges coefficient-wise to a nonzero polynomial `g` and every polynomial
in the sequence has no zeros in an open set `U ⊆ ℂ`, then `g` has no zeros in `U`. -/
theorem polynomial_hurwitz {D : ℕ} {f : ℕ → ℂ[X]} {g : ℂ[X]} {U : Set ℂ}
    (hU : IsOpen U)
    (hf_deg : ∀ k, (f k).natDegree ≤ D)
    (hconv : ∀ i ≤ D, Tendsto (fun k => (f k).coeff i) atTop (𝓝 (g.coeff i)))
    (hg_deg : g.natDegree ≤ D)
    (hg_ne : g ≠ 0)
    (hf_ne : ∀ k, ∀ z ∈ U, (f k).eval z ≠ 0) :
    ∀ z ∈ U, g.eval z ≠ 0 := by
  intro z₀ hz₀ hgz₀
  set R : ℝ := ‖z₀‖ + 2
  have hR_pos : 0 < R := by positivity
  have hz₀_lt_R : ‖z₀‖ < R := by dsimp [R]; linarith
  have hf_ne0 : ∀ᶠ k in atTop, f k ≠ 0 := by
    have hlc := hconv g.natDegree hg_deg
    have h0 : g.coeff g.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
    filter_upwards [hlc.eventually (isOpen_ne.mem_nhds h0)] with k hk hfk
    rw [hfk, coeff_zero] at hk
    exact hk rfl
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hf_ne0
  let rootsList (k : ℕ) : List ℂ := (f (k + K0)).roots.toList
  let smallList (k : ℕ) : List ℂ := (rootsList k).filter (fun r => decide (‖r‖ ≤ R))
  let largeList (k : ℕ) : List ℂ := (rootsList k).filter (fun r => decide (R < ‖r‖))
  have hlen_le : ∀ k, (smallList k).length ≤ D ∧ (largeList k).length ≤ D := by
    intro k
    have h1 : (rootsList k).length ≤ D := by
      simp only [rootsList, Multiset.length_toList]
      exact (card_roots' _).trans (hf_deg _)
    exact ⟨(List.length_filter_le _ _).trans h1, (List.length_filter_le _ _).trans h1⟩
  have hpigeon : ∃ (m n : ℕ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, (smallList (φ k)).length = m ∧ (largeList (φ k)).length = n := by
    let pair (k : ℕ) : Fin (D + 1) × Fin (D + 1) :=
      (⟨(smallList k).length, Nat.lt_succ_of_le (hlen_le k).1⟩,
       ⟨(largeList k).length, Nat.lt_succ_of_le (hlen_le k).2⟩)
    obtain ⟨p, hp_inf⟩ := Finite.exists_infinite_fiber pair
    have hfreq : ∃ᶠ k in atTop, pair k = p := by
      rw [Filter.frequently_atTop]
      intro N
      by_contra h
      push Not at h
      have hsub : (pair ⁻¹' {p}) ⊆ Set.Iio N := by
        intro k hk
        by_contra hge
        exact h k (not_lt.mp hge) hk
      exact (Set.finite_Iio N |>.subset hsub).not_infinite (Set.infinite_coe_iff.mp hp_inf)
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    refine ⟨p.1.1, p.2.1, φ, hφ_mono, fun k => ?_⟩
    have h := hφ_eq k
    exact ⟨congrArg (fun x => x.1.1) h, congrArg (fun x => x.2.1) h⟩
  obtain ⟨m, n, φ, hφ_mono, hmn⟩ := hpigeon
  let sVec (k : ℕ) : Fin m → ℂ :=
    fun i => (smallList (φ k)).get ⟨i.1, by rw [(hmn k).1]; exact i.2⟩
  let lVec (k : ℕ) : Fin n → ℂ :=
    fun j => ((largeList (φ k)).get ⟨j.1, by rw [(hmn k).2]; exact j.2⟩)⁻¹
  have hs_mem : ∀ k, sVec k ∈ Set.pi Set.univ fun _ : Fin m => Metric.closedBall (0 : ℂ) R := by
    intro k i _
    simp only [Metric.mem_closedBall, dist_zero_right, sVec]
    have hmem : (smallList (φ k)).get ⟨i.1, by rw [(hmn k).1]; exact i.2⟩ ∈ smallList (φ k) :=
      List.get_mem _ _
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hl_mem : ∀ k, lVec k ∈ Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) R⁻¹ := by
    intro k j _
    simp only [Metric.mem_closedBall, dist_zero_right, lVec, norm_inv]
    have hmem : (largeList (φ k)).get ⟨j.1, by rw [(hmn k).2]; exact j.2⟩ ∈ largeList (φ k) :=
      List.get_mem _ _
    have hgt : R < ‖(largeList (φ k)).get ⟨j.1, by rw [(hmn k).2]; exact j.2⟩‖ :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    exact (inv_le_inv₀ (hR_pos.trans hgt) hR_pos).mpr hgt.le
  have hKs : IsCompact (Set.pi Set.univ fun _ : Fin m => Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hKl : IsCompact (Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) R⁻¹) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨sLim, _, ψ₁, hψ₁_mono, hsLim⟩ := hKs.tendsto_subseq hs_mem
  obtain ⟨lLim, hlLim_mem, ψ₂, hψ₂_mono, hlLim⟩ :=
    hKl.tendsto_subseq (fun k => hl_mem (ψ₁ k))
  let idx (k : ℕ) : ℕ := φ (ψ₁ (ψ₂ k)) + K0
  have hidx_mono : StrictMono idx := fun a b hab =>
    Nat.add_lt_add_right (hφ_mono (hψ₁_mono (hψ₂_mono hab))) K0
  have hsLim' : Tendsto (fun k => sVec (ψ₁ (ψ₂ k))) atTop (𝓝 sLim) :=
    hsLim.comp hψ₂_mono.tendsto_atTop
  let Q (k : ℕ) (z : ℂ) : ℂ :=
    (∏ i : Fin m, (z - sVec (ψ₁ (ψ₂ k)) i)) * (∏ j : Fin n, (1 - lVec (ψ₁ (ψ₂ k)) j * z))
  let QLim (z : ℂ) : ℂ :=
    (∏ i : Fin m, (z - sLim i)) * (∏ j : Fin n, (1 - lLim j * z))
  let Ck (k : ℕ) : ℂ :=
    (f (idx k)).leadingCoeff *
      ∏ j : Fin n, -((largeList (φ (ψ₁ (ψ₂ k)))).get ⟨j.1, by rw [(hmn _).2]; exact j.2⟩)
  have hfac_k : ∀ k (z : ℂ), (f (idx k)).eval z = Ck k * Q k z := by
    intro k z
    have hsp : (f (idx k)).Splits := IsAlgClosed.splits _
    have hprod : (f (idx k)).eval z =
        (f (idx k)).leadingCoeff * ((f (idx k)).roots.map fun r => z - r).prod :=
      hsp.eval_eq_prod_roots z
    rw [hprod]
    have hsplit_roots : (rootsList (φ (ψ₁ (ψ₂ k)))).Perm
        (smallList (φ (ψ₁ (ψ₂ k))) ++ largeList (φ (ψ₁ (ψ₂ k)))) := by
      have hpart : ∀ r : ℂ, decide (R < ‖r‖) = !decide (‖r‖ ≤ R) := by
        intro r; by_cases h : ‖r‖ ≤ R
        · simp [h]
        · have hgt : R < ‖r‖ := lt_of_not_ge h
          simp [h, hgt]
      simp only [smallList, largeList, hpart]
      exact list_perm_filter_append_filter_not _ _
    have hmult_eq : ((f (idx k)).roots.map fun r => z - r).prod =
        ((smallList (φ (ψ₁ (ψ₂ k)))).map fun r => z - r).prod *
        ((largeList (φ (ψ₁ (ψ₂ k)))).map fun r => z - r).prod := by
      have h1 : (f (idx k)).roots = ↑(rootsList (φ (ψ₁ (ψ₂ k)))) :=
        (Multiset.coe_toList _).symm
      rw [h1, Multiset.map_coe, Multiset.prod_coe,
        (hsplit_roots.map (fun r => z - r)).prod_eq, List.map_append, List.prod_append]
    rw [hmult_eq]
    have hsmall : ((smallList (φ (ψ₁ (ψ₂ k)))).map fun r => z - r).prod =
        ∏ i : Fin m, (z - sVec (ψ₁ (ψ₂ k)) i) := by
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [(hmn _).1]
      · intro i hi1 hi2
        simp [sVec]
    have hlarge : ((largeList (φ (ψ₁ (ψ₂ k)))).map fun r => z - r).prod =
        (∏ j : Fin n, -((largeList (φ (ψ₁ (ψ₂ k)))).get ⟨j.1, by rw [(hmn _).2]; exact j.2⟩)) *
        (∏ j : Fin n, (1 - lVec (ψ₁ (ψ₂ k)) j * z)) := by
      rw [← Finset.prod_mul_distrib]
      have haux : ((largeList (φ (ψ₁ (ψ₂ k)))).map fun r => z - r).prod =
          ∏ j : Fin n, (z - (largeList (φ (ψ₁ (ψ₂ k)))).get
            ⟨j.1, by rw [(hmn _).2]; exact j.2⟩) := by
        rw [← Fin.prod_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [(hmn _).2]
        · intro i hi1 hi2
          simp
      rw [haux]
      apply Finset.prod_congr rfl
      intro j _
      set r := (largeList (φ (ψ₁ (ψ₂ k)))).get ⟨j.1, by rw [(hmn _).2]; exact j.2⟩
      have hr_mem : r ∈ largeList (φ (ψ₁ (ψ₂ k))) := List.get_mem _ _
      have hr_norm : R < ‖r‖ := of_decide_eq_true (List.mem_filter.mp hr_mem).2
      have hr_ne : r ≠ 0 := norm_pos_iff.mp (hR_pos.trans hr_norm)
      have hl_eq : lVec (ψ₁ (ψ₂ k)) j = r⁻¹ := rfl
      rw [hl_eq]
      field_simp [hr_ne]
      ring
    rw [hsmall, hlarge]
    simp only [Ck, Q]
    ring
  have hQLim_z₀ : QLim z₀ ≠ 0 := by
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro i _ heq
      have hz_eq : z₀ = sLim i := sub_eq_zero.mp heq
      have hev : ∀ᶠ k in atTop, sVec (ψ₁ (ψ₂ k)) i ∈ U :=
        ((tendsto_pi_nhds.mp hsLim') i).eventually (hU.mem_nhds (hz_eq ▸ hz₀))
      obtain ⟨k, hk⟩ := hev.exists
      have hroot_mem : sVec (ψ₁ (ψ₂ k)) i ∈ (f (idx k)).roots := by
        have h1 : sVec (ψ₁ (ψ₂ k)) i ∈ smallList (φ (ψ₁ (ψ₂ k))) := List.get_mem _ _
        have h2 : sVec (ψ₁ (ψ₂ k)) i ∈ rootsList (φ (ψ₁ (ψ₂ k))) := (List.mem_filter.mp h1).1
        exact Multiset.mem_toList.mp h2
      have hval0 : (f (idx k)).eval (sVec (ψ₁ (ψ₂ k)) i) = 0 :=
        (mem_roots (hK0 _ (Nat.le_add_left K0 _))).mp hroot_mem
      exact hf_ne (idx k) _ hk hval0
    · rw [Finset.prod_ne_zero_iff]
      intro j _ heq
      have h1 : lLim j * z₀ = 1 := (sub_eq_zero.mp heq).symm
      have hle : ‖lLim j‖ ≤ R⁻¹ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hlLim_mem j (Set.mem_univ _)
      have hlt : ‖lLim j * z₀‖ < 1 := by
        rw [norm_mul]
        calc ‖lLim j‖ * ‖z₀‖ ≤ R⁻¹ * ‖z₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < R⁻¹ * R := mul_lt_mul_of_pos_left hz₀_lt_R (inv_pos.mpr hR_pos)
          _ = 1 := inv_mul_cancel₀ hR_pos.ne'
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have hex_w : ∃ w : ℂ, QLim w ≠ 0 ∧ g.eval w ≠ 0 := by
    let Qpoly : ℂ[X] := (∏ i : Fin m, (X - C (sLim i))) * (∏ j : Fin n, (1 - C (lLim j) * X))
    have hQpoly_eval : ∀ w, Qpoly.eval w = QLim w := by
      intro w
      simp [Qpoly, QLim, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    have hQpoly_ne : Qpoly ≠ 0 := by
      intro h0
      have := hQpoly_eval z₀
      rw [h0, eval_zero] at this
      exact hQLim_z₀ this.symm
    have hprod_ne : Qpoly * g ≠ 0 := mul_ne_zero hQpoly_ne hg_ne
    have hfin : ((Qpoly * g).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨w, hw⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    refine ⟨w, ?_, ?_⟩
    · intro hQw
      apply hw.2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hprod_ne, IsRoot.def,
        eval_mul, hQpoly_eval, hQw, zero_mul]
    · intro hgw
      apply hw.2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hprod_ne, IsRoot.def,
        eval_mul, hgw, mul_zero]
  obtain ⟨w, hQw, hgw⟩ := hex_w
  have hQ_conv : ∀ z : ℂ, Tendsto (fun k => Q k z) atTop (𝓝 (QLim z)) := by
    intro z
    apply Tendsto.mul
    · apply tendsto_finsetProd
      intro i _
      exact tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hsLim') i)
    · apply tendsto_finsetProd
      intro j _
      exact tendsto_const_nhds.sub (((tendsto_pi_nhds.mp hlLim) j).mul_const z)
  have hf_conv : ∀ z : ℂ, Tendsto (fun k => (f (idx k)).eval z) atTop (𝓝 (g.eval z)) := by
    intro z
    have hfeq : ∀ k, (f (idx k)).eval z =
        ∑ i ∈ Finset.range (D + 1), (f (idx k)).coeff i * z ^ i := by
      intro k
      exact eval_eq_sum_range' (Nat.lt_succ_of_le (hf_deg (idx k))) z
    have hgeq : g.eval z = ∑ i ∈ Finset.range (D + 1), g.coeff i * z ^ i :=
      eval_eq_sum_range' (Nat.lt_succ_of_le hg_deg) z
    simp_rw [hfeq, hgeq]
    apply tendsto_finsetSum
    intro i hi
    exact ((hconv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).comp
      hidx_mono.tendsto_atTop).mul_const _
  have hCk_conv : Tendsto Ck atTop (𝓝 (g.eval w / QLim w)) := by
    have h1 := (hf_conv w).div (hQ_conv w) hQw
    have heq : ∀ᶠ k in atTop, (f (idx k)).eval w / Q k w = Ck k := by
      filter_upwards [(hQ_conv w).eventually (isOpen_ne.mem_nhds hQw)] with k hk
      rw [hfac_k k w, mul_div_cancel_right₀ _ hk]
    exact h1.congr' heq
  have hlim_z₀ : g.eval z₀ = (g.eval w / QLim w) * QLim z₀ := by
    have h1 := hf_conv z₀
    have h2 : Tendsto (fun k => (f (idx k)).eval z₀) atTop
        (𝓝 ((g.eval w / QLim w) * QLim z₀)) := by
      simp_rw [fun k => hfac_k k z₀]
      exact hCk_conv.mul (hQ_conv z₀)
    exact tendsto_nhds_unique h1 h2
  rw [hgz₀] at hlim_z₀
  exact mul_ne_zero (div_ne_zero hgw hQw) hQLim_z₀ hlim_z₀.symm

/-- A univariate real polynomial `p ≠ 0` splits over `ℝ` iff its complexification has no roots in
the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem splits_iff_no_upperHalfPlane_root {p : ℝ[X]} (hp : p ≠ 0) :
    p.Splits ↔ ∀ z : ℂ, 0 < z.im → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  constructor
  · intro hsp z hz hev
    have hmap : p.map (algebraMap ℝ ℂ) =
        C (algebraMap ℝ ℂ p.leadingCoeff) *
          (p.roots.map fun r => X - C (algebraMap ℝ ℂ r)).prod := by
      conv_lhs => rw [hsp.eq_prod_roots]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1; congr 1; ext r; simp
    rw [hmap, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at hev
    have hlc : algebraMap ℝ ℂ p.leadingCoeff ≠ 0 := by
      simpa using leadingCoeff_ne_zero.mpr hp
    rcases mul_eq_zero.mp hev with h0 | hprod0
    · exact hlc h0
    · have h0mem : (0 : ℂ) ∈ p.roots.map (eval z ∘ fun r => X - C (algebraMap ℝ ℂ r)) :=
        Multiset.prod_eq_zero_iff.mp hprod0
      obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0mem
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hr0
      have hz_eq : z = (r : ℂ) := sub_eq_zero.mp hr0
      rw [hz_eq, Complex.ofReal_im] at hz
      exact lt_irrefl 0 hz
  · intro hno
    have hall_real : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im = 0 := by
      intro z hz
      have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp
      have hev : (p.map (algebraMap ℝ ℂ)).eval z = 0 := (mem_roots hpC).mp hz
      by_contra him
      rcases lt_or_gt_of_ne him with hneg | hpos
      · have hconj : (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
          have := congrArg (starRingEnd ℂ) hev
          rw [map_zero, Polynomial.eval_map] at this
          rw [Polynomial.eval_map]
          have hcomm : starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) z p) =
              Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) p := by
            rw [Polynomial.hom_eval₂]
            congr 1
            ext r
            simp
          rw [← hcomm, this]
        exact hno (starRingEnd ℂ z) (by simp [hneg]) hconj
      · exact hno z hpos hev
    have hspC : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    have hcard : (p.map (algebraMap ℝ ℂ)).roots.card = p.natDegree := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hspC,
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    have hroots_eq : p.roots.card = p.natDegree := by
      have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
      have hmap_roots : (p.roots.map (algebraMap ℝ ℂ)) = (p.map (algebraMap ℝ ℂ)).roots := by
        apply le_antisymm
        · rw [Multiset.le_iff_count]
          intro z
          by_cases hre : ∃ r : ℝ, algebraMap ℝ ℂ r = z
          · obtain ⟨r, rfl⟩ := hre
            rw [Multiset.count_map_eq_count' (algebraMap ℝ ℂ) _ hinj r,
              Polynomial.count_roots, Polynomial.count_roots,
              Polynomial.eq_rootMultiplicity_map hinj]
          · have h0 : Multiset.count z (p.roots.map (algebraMap ℝ ℂ)) = 0 := by
              rw [Multiset.count_eq_zero]
              intro hm
              obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hm
              exact hre ⟨r, hr⟩
            omega
        · rw [Multiset.le_iff_count]
          intro z
          by_cases hmem : z ∈ (p.map (algebraMap ℝ ℂ)).roots
          · have him0 : z.im = 0 := hall_real z hmem
            have hz_eq : algebraMap ℝ ℂ z.re = z := Complex.ext rfl (by simp [him0])
            rw [← hz_eq, Multiset.count_map_eq_count' (algebraMap ℝ ℂ) _ hinj z.re,
              Polynomial.count_roots, Polynomial.count_roots,
              Polynomial.eq_rootMultiplicity_map hinj]
          · rw [Multiset.count_eq_zero.mpr hmem]; omega
      rw [← Multiset.card_map (algebraMap ℝ ℂ), hmap_roots, hcard]
    exact Polynomial.splits_iff_card_roots.mpr hroots_eq

/-- Real-rooted limit theorem: a coefficient-wise limit of degree-bounded real-rooted polynomials
that is nonzero is again real-rooted. -/
theorem splits_of_tendsto_coeffs {D : ℕ} {f : ℕ → ℝ[X]} {g : ℝ[X]}
    (hf_splits : ∀ k, (f k).Splits)
    (hf_ne : ∀ k, f k ≠ 0)
    (hf_deg : ∀ k, (f k).natDegree ≤ D)
    (hconv : ∀ i ≤ D, Tendsto (fun k => (f k).coeff i) atTop (𝓝 (g.coeff i)))
    (hg_deg : g.natDegree ≤ D)
    (hg_ne : g ≠ 0) :
    g.Splits := by
  rw [splits_iff_no_upperHalfPlane_root hg_ne]
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine polynomial_hurwitz (D := D) (f := fun k => (f k).map (algebraMap ℝ ℂ))
    (g := g.map (algebraMap ℝ ℂ)) hU ?_ ?_ ?_ (Polynomial.map_ne_zero hg_ne) ?_
  · intro k
    exact Polynomial.natDegree_map_le.trans (hf_deg k)
  · intro i hi
    simp only [Polynomial.coeff_map]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hconv i hi)
  · exact Polynomial.natDegree_map_le.trans hg_deg
  · intro k z hz
    exact (splits_iff_no_upperHalfPlane_root (hf_ne k)).mp (hf_splits k) z hz

private theorem prod_X_sub_C_coeff_pred {k : ℕ} (r : Fin k → ℝ) (s : Finset (Fin k)) :
    (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) =
      if s.card = 0 then 1 else -(∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
    rw [sub_mul, coeff_sub, coeff_C_mul]
    by_cases hs : s.card = 0
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs_emp
      simp
    · have hdeg_s : (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
        rw [Polynomial.natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]; simp
      have hmon_s : (∏ i ∈ s, (X - C (r i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
      have hcs : (∏ i ∈ s, (X - C (r i))).coeff s.card = 1 := by
        rw [← hdeg_s]; exact hmon_s.leadingCoeff
      have hcs1 : (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) = -(∑ i ∈ s, r i) := by
        simpa [hs] using ih
      have hsub : (s.card - 1) + 1 = s.card := by omega
      have hmulX : (X * ∏ i ∈ s, (X - C (r i))).coeff s.card =
          (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) := by
        rw [← hsub, coeff_X_mul]
        simp
      rw [hmulX, hcs1, hcs, Finset.sum_insert ha]
      ring

private theorem prod_X_sub_C_coeff_sub_two {k : ℕ} (r : Fin k → ℝ) (s : Finset (Fin k))
    (hs2 : 2 ≤ s.card) :
    (∑ i ∈ s, r i) ^ 2 - ∑ i ∈ s, (r i) ^ 2 =
      2 * (∏ i ∈ s, (X - C (r i))).coeff (s.card - 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs2
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs2 ⊢
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hs1 : s.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs1
      simp only [Finset.card_singleton, Nat.reduceAdd, Nat.sub_self, Finset.prod_singleton,
        Finset.sum_singleton]
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C]
      ring
    · have hs2' : 2 ≤ s.card := by omega
      have hih := ih hs2'
      have hcs1 : (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) = -(∑ i ∈ s, r i) := by
        simpa [show s.card ≠ 0 by omega] using prod_X_sub_C_coeff_pred r s
      have hsub1 : s.card + 1 - 2 = s.card - 1 := by omega
      have hsub2 : (s.card - 2) + 1 = s.card - 1 := by omega
      rw [hsub1, sub_mul, coeff_sub, coeff_C_mul]
      have hmulX : (X * ∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) =
          (∏ i ∈ s, (X - C (r i))).coeff (s.card - 2) := by
        rw [← hsub2, coeff_X_mul]
      rw [hmulX, hcs1]
      linarith

/-- If a real-rooted polynomial `p` of degree `k` has `coeff (k - 1) = 0` and
`coeff (k - 2) = 0`, then `p = C p.leadingCoeff * X ^ k`. -/
theorem eq_leadingCoeff_mul_X_pow_of_coeff_zero {p : ℝ[X]} {k : ℕ}
    (hp : p.Splits) (hdeg : p.natDegree = k) (hp0 : p ≠ 0)
    (h1 : p.coeff (k - 1) = 0) (h2 : p.coeff (k - 2) = 0) :
    p = C p.leadingCoeff * X ^ k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero, mul_one, Polynomial.leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  by_cases hk1 : k = 1
  · subst hk1
    ext i
    match i with
    | 0 => simpa using h1
    | 1 => simp [Polynomial.leadingCoeff, hdeg]
    | i + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hk2 : 2 ≤ k := by omega
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  let r : Fin k → ℝ := sortedRoots p k
  have hfac_fin : p = C p.leadingCoeff * ∏ i : Fin k, (X - C (r i)) := by
    conv_lhs => rw [hp.eq_prod_roots]
    congr 1
    rw [← sortedRoots_multiset_eq hp hdeg, Multiset.map_map]
    rfl
  have hsum1 : ∑ i : Fin k, r i = 0 := by
    have hcoeff1 : (∏ i : Fin k, (X - C (r i))).coeff (k - 1) = -(∑ i : Fin k, r i) := by
      have := prod_X_sub_C_coeff_pred r Finset.univ
      simpa [Finset.card_univ, Fintype.card_fin, hk0] using this
    have hc : p.coeff (k - 1) = p.leadingCoeff * (∏ i : Fin k, (X - C (r i))).coeff (k - 1) := by
      conv_lhs => rw [hfac_fin]
      rw [coeff_C_mul]
    rw [h1, hcoeff1] at hc
    have h0 : -(∑ i : Fin k, r i) = 0 := (mul_eq_zero.mp hc.symm).resolve_left hlc
    linarith
  have hsum2 := prod_X_sub_C_coeff_sub_two r Finset.univ (by simpa using hk2)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum2
  have hc2 : p.coeff (k - 2) = p.leadingCoeff * (∏ i : Fin k, (X - C (r i))).coeff (k - 2) := by
    conv_lhs => rw [hfac_fin]
    rw [coeff_C_mul]
  rw [h2] at hc2
  have hprod_c2 : (∏ i : Fin k, (X - C (r i))).coeff (k - 2) = 0 :=
    (mul_eq_zero.mp hc2.symm).resolve_left hlc
  rw [hsum1, hprod_c2] at hsum2
  have hsq0 : ∑ i : Fin k, (r i) ^ 2 = 0 := by linarith
  have hall0 : ∀ i : Fin k, r i = 0 := by
    intro i
    have hle : (r i) ^ 2 ≤ 0 := by
      calc (r i) ^ 2 ≤ ∑ j : Fin k, (r j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ i)
        _ = 0 := hsq0
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  conv_lhs => rw [hfac_fin]
  congr 1
  simp [hall0]

/-- When a real-rooted polynomial `p` of degree `k ≥ 2` has `coeff (k - 1) = 0`, we have
`coeff (k - 2) / leadingCoeff ≤ 0`. -/
theorem coeff_sub_two_div_leadingCoeff_nonpos {p : ℝ[X]} {k : ℕ}
    (hp : p.Splits) (hdeg : p.natDegree = k) (hp0 : p ≠ 0) (hk2 : 2 ≤ k)
    (h1 : p.coeff (k - 1) = 0) :
    p.coeff (k - 2) / p.leadingCoeff ≤ 0 := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  let r : Fin k → ℝ := sortedRoots p k
  have hfac_fin : p = C p.leadingCoeff * ∏ i : Fin k, (X - C (r i)) := by
    conv_lhs => rw [hp.eq_prod_roots]
    congr 1
    rw [← sortedRoots_multiset_eq hp hdeg, Multiset.map_map]
    rfl
  have hsum1 : ∑ i : Fin k, r i = 0 := by
    have hc : p.coeff (k - 1) = p.leadingCoeff * (∏ i : Fin k, (X - C (r i))).coeff (k - 1) := by
      conv_lhs => rw [hfac_fin]
      rw [coeff_C_mul]
    have hcoeff1 : (∏ i : Fin k, (X - C (r i))).coeff (k - 1) = -(∑ i : Fin k, r i) := by
      have := prod_X_sub_C_coeff_pred r Finset.univ
      simpa [Finset.card_univ, Fintype.card_fin, show k ≠ 0 by omega] using this
    rw [h1, hcoeff1] at hc
    have h0 : -(∑ i : Fin k, r i) = 0 := (mul_eq_zero.mp hc.symm).resolve_left hlc
    linarith
  have hsum2 := prod_X_sub_C_coeff_sub_two r Finset.univ (by simpa using hk2)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum2
  rw [hsum1, zero_pow two_ne_zero, zero_sub] at hsum2
  have hc2 : p.coeff (k - 2) = p.leadingCoeff * (∏ i : Fin k, (X - C (r i))).coeff (k - 2) := by
    conv_lhs => rw [hfac_fin]
    rw [coeff_C_mul]
  rw [hc2, mul_div_cancel_left₀ _ hlc]
  have hnonneg : 0 ≤ ∑ i : Fin k, (r i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- **Order-of-vanishing lemma for real-rooted bivariate polynomial families**:
Suppose for every `u ∈ ℝ` the univariate polynomial `r ↦ ∑ i ≤ d, (c i).eval u * r^i` splits
over `ℝ` and is nonzero. If `0` is a root at `u = 0` of multiplicity `k` (meaning `(c i).eval 0 = 0`
for all `i < k` and `(c k).eval 0 ≠ 0`), then every nonzero coefficient `(c i).coeff j ≠ 0`
(`i ≤ d`) satisfies `i + j ≥ k`. In particular, `(c 0).coeff j = 0` for all `j < k`. -/
theorem coeff_eq_zero_of_add_lt_rootMultiplicity {d k : ℕ} {c : ℕ → ℝ[X]}
    (hsplit : ∀ u : ℝ, (∑ i ∈ Finset.range (d + 1), C ((c i).eval u) * X ^ i).Splits ∧
      (∑ i ∈ Finset.range (d + 1), C ((c i).eval u) * X ^ i) ≠ 0)
    (hk_le : k ≤ d)
    (hvan : ∀ i < k, (c i).eval 0 = 0)
    (hck : (c k).eval 0 ≠ 0) :
    ∀ i j : ℕ, i ≤ d → i + j < k → (c i).coeff j = 0 := by
  by_contra hbad
  push Not at hbad
  let M : ℕ := Finset.sup (Finset.range k) (fun i => (c i).natDegree + 1)
  let S : Finset (ℕ × ℕ) :=
    (Finset.range k ×ˢ Finset.range (M + 1)).filter fun ij => (c ij.1).coeff ij.2 ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, j, _, hij, hne⟩ := hbad
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr ?_⟩, hne⟩⟩
    have hj_le : j ≤ (c i).natDegree := Polynomial.le_natDegree_of_ne_zero hne
    have hsup : (c i).natDegree + 1 ≤ M :=
      Finset.le_sup (f := fun i => (c i).natDegree + 1) (Finset.mem_range.mpr (by omega))
    omega
  have hS_jpos : ∀ ij ∈ S, 1 ≤ ij.2 := by
    intro ⟨i, j⟩ hmem
    have hi : i < k := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
    have hne : (c i).coeff j ≠ 0 := (Finset.mem_filter.mp hmem).2
    by_contra hj0
    have hj : j = 0 := by omega
    subst hj
    have := hvan i hi
    rw [← Polynomial.coeff_zero_eq_eval_zero] at this
    exact hne this
  obtain ⟨⟨a₀, b₀⟩, hmem₀, hmin₀⟩ :=
    Finset.exists_min_image S (fun ij => (ij.2 : ℝ) / ((k - ij.1 : ℕ) : ℝ)) hS_ne
  have ha₀ : a₀ < k := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmem₀).1).1
  have hb₀_pos : 1 ≤ b₀ := hS_jpos (a₀, b₀) hmem₀
  have hc_a₀b₀ : (c a₀).coeff b₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  have hratio_lt : b₀ < k - a₀ := by
    obtain ⟨i, j, _, hij, hne⟩ := hbad
    have hmem_ij : (i, j) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr ?_⟩, hne⟩
      have hj_le : j ≤ (c i).natDegree := Polynomial.le_natDegree_of_ne_zero hne
      have hsup : (c i).natDegree + 1 ≤ M :=
        Finset.le_sup (f := fun i => (c i).natDegree + 1) (Finset.mem_range.mpr (by omega))
      omega
    have hle := hmin₀ (i, j) hmem_ij
    have h1 : (j : ℝ) / ((k - i : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (show 0 < k - i by omega))]
      exact_mod_cast (show j < k - i by omega)
    have h2 : (b₀ : ℝ) / ((k - a₀ : ℕ) : ℝ) < 1 := hle.trans_lt h1
    rw [div_lt_one (by exact_mod_cast (show 0 < k - a₀ by omega))] at h2
    exact_mod_cast h2
  set p : ℕ := b₀
  set q : ℕ := k - a₀
  have hp_pos : 0 < p := by omega
  have hpq : p < q := hratio_lt
  have hexp : ∀ i ≤ d, ∀ j, (c i).coeff j ≠ 0 → k * p ≤ i * p + j * q := by
    intro i _ j hne
    by_cases hik : k ≤ i
    · have : k * p ≤ i * p := Nat.mul_le_mul_right p hik
      omega
    · push Not at hik
      have hmem : (i, j) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hik,
          Finset.mem_range.mpr ?_⟩, hne⟩
        have hj_le : j ≤ (c i).natDegree := Polynomial.le_natDegree_of_ne_zero hne
        have hsup : (c i).natDegree + 1 ≤ M :=
          Finset.le_sup (f := fun i => (c i).natDegree + 1) (Finset.mem_range.mpr hik)
        omega
      have hle := hmin₀ (i, j) hmem
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hkipos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - i by omega)
      rw [div_le_div_iff₀ hqpos hkipos] at hle
      have hnat : p * (k - i) ≤ j * q := by exact_mod_cast hle
      have hmul : k * p = i * p + p * (k - i) := by
        rw [mul_comm p (k - i), ← add_mul, Nat.add_sub_of_le hik.le]
      omega
  let Gpoly (σ : ℝ) : ℝ[X] := ∑ i ∈ Finset.range (k + 1),
    C (∑ j ∈ Finset.range ((c i).natDegree + 1),
      if i * p + j * q = k * p then (c i).coeff j * σ ^ j else 0) * X ^ i
  have hGpoly_coeff : ∀ (σ : ℝ) (i : ℕ), (Gpoly σ).coeff i =
      if i ≤ k then
        ∑ j ∈ Finset.range ((c i).natDegree + 1),
          if i * p + j * q = k * p then (c i).coeff j * σ ^ j else 0
      else 0 := by
    intro σ i
    simp only [Gpoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi.symm]
      · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
    · simp only [hik, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hbi : i ≠ b := by have := Finset.mem_range.mp hb; omega
      simp [hbi]
  have hG : ∀ σ : ℝ, (Gpoly σ).Splits ∧ (Gpoly σ).natDegree = k ∧
      (Gpoly σ).leadingCoeff = (c k).eval 0 := by
    intro σ
    have hGk : (Gpoly σ).coeff k = (c k).eval 0 := by
      rw [hGpoly_coeff σ k]
      simp only [le_refl, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp [Polynomial.coeff_zero_eq_eval_zero]
      · intro j _ hj0
        have hne : k * p + j * q ≠ k * p := by
          have : 0 < j * q := Nat.mul_pos (Nat.pos_of_ne_zero hj0) (by omega)
          omega
        simp only [hne, ↓reduceIte]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    have hG_deg : (Gpoly σ).natDegree = k := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
        rw [hGpoly_coeff σ i]
        have hnot : ¬i ≤ k := by omega
        simp [hnot]
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hGk]; exact hck)
    have hG_lc : (Gpoly σ).leadingCoeff = (c k).eval 0 := by
      rw [Polynomial.leadingCoeff, hG_deg, hGk]
    let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
    have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
    have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let F (n : ℕ) : ℝ[X] :=
      ∑ i ∈ Finset.range (d + 1),
        C ((ε n) ^ (i * p) * (c i).eval (σ * (ε n) ^ q) / (ε n) ^ (k * p)) * X ^ i
    have hF_splits : ∀ n, (F n).Splits ∧ F n ≠ 0 := by
      intro n
      have hsp := hsplit (σ * (ε n) ^ q)
      set P₀ : ℝ[X] := ∑ i ∈ Finset.range (d + 1), C ((c i).eval (σ * (ε n) ^ q)) * X ^ i
      have hFeq : F n = C (((ε n) ^ (k * p))⁻¹) * P₀.comp (C ((ε n) ^ p) * X) := by
        simp only [F, P₀, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, ← C_pow, ← pow_mul, mul_comm p i]
        simp only [div_eq_mul_inv, C_mul]
        ring
      rw [hFeq]
      have hinv_ne : ((ε n) ^ (k * p))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (hε_pos n).ne')
      have hep_ne : (ε n) ^ p ≠ 0 := pow_ne_zero _ (hε_pos n).ne'
      constructor
      · apply (Splits.C _).mul
        have hcomp : P₀.comp (C ((ε n) ^ p) * X) =
            C P₀.leadingCoeff *
              (P₀.roots.map fun r => C ((ε n) ^ p) * X - C r).prod := by
          conv_lhs => rw [hsp.1.eq_prod_roots]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp,
            Multiset.map_map]
          congr 1; congr 1; ext r; simp
        rw [hcomp]
        apply (Splits.C _).mul
        apply Splits.multisetProd
        intro q_i hq_i
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq_i
        have : C ((ε n) ^ p) * X - C r = C ((ε n) ^ p) * (X - C (r / (ε n) ^ p)) := by
          rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hep_ne]
        rw [this]
        exact (Splits.C _).mul (Splits.X_sub_C _)
      · apply mul_ne_zero (C_ne_zero.mpr hinv_ne)
        intro h0
        have h1 : P₀ = 0 := by
          have := congrArg (fun Q => Q.comp (C (((ε n) ^ p)⁻¹) * X)) h0
          simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.X_comp, Polynomial.zero_comp] at this
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hep_ne, C_1, one_mul,
            Polynomial.comp_X] at this
          exact this
        exact hsp.2 h1
    have hF_conv : ∀ i ≤ d, Tendsto (fun n => (F n).coeff i) atTop (𝓝 ((Gpoly σ).coeff i)) := by
      intro i hid
      have hFi : ∀ n, (F n).coeff i =
          ∑ j ∈ Finset.range ((c i).natDegree + 1),
            (c i).coeff j * σ ^ j * (ε n) ^ (i * p + j * q) / (ε n) ^ (k * p) := by
        intro n
        simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one, Polynomial.eval_eq_sum_range, Finset.mul_sum,
            Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_pow, ← pow_mul, pow_add]
          ring
        · intro b _ hbi; simp [hbi.symm]
        · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
      have hGi : (Gpoly σ).coeff i = ∑ j ∈ Finset.range ((c i).natDegree + 1),
          if i * p + j * q = k * p then (c i).coeff j * σ ^ j else 0 := by
        rw [hGpoly_coeff σ i]
        by_cases hik : i ≤ k
        · simp [hik]
        · simp only [hik, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hgt : k * p < i * p + j * q := by
            have : k * p < i * p := Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
            omega
          simp [hgt.ne']
      simp_rw [hFi, hGi]
      apply tendsto_finsetSum
      intro j _
      by_cases hcj : (c i).coeff j = 0
      · simp [hcj]
      · have hge := hexp i hid j hcj
        by_cases heq : i * p + j * q = k * p
        · simp only [heq, ↓reduceIte]
          have hconst : ∀ n, (c i).coeff j * σ ^ j * (ε n) ^ (k * p) /
              (ε n) ^ (k * p) = (c i).coeff j * σ ^ j := fun n =>
            mul_div_cancel_right₀ _ (pow_ne_zero _ (hε_pos n).ne')
          simp_rw [hconst]
          exact tendsto_const_nhds
        · simp only [heq, ↓reduceIte]
          have hpos : 0 < i * p + j * q - k * p := by omega
          have hsimp : ∀ n, (c i).coeff j * σ ^ j * (ε n) ^ (i * p + j * q) /
              (ε n) ^ (k * p) =
              (c i).coeff j * σ ^ j * (ε n) ^ (i * p + j * q - k * p) := by
            intro n
            have hpow : (ε n) ^ (i * p + j * q) =
                (ε n) ^ (i * p + j * q - k * p) * (ε n) ^ (k * p) := by
              rw [← pow_add, Nat.sub_add_cancel hge]
            rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (hε_pos n).ne')]
          simp_rw [hsimp]
          have h0 : Tendsto (fun n => (ε n) ^ (i * p + j * q - k * p)) atTop (𝓝 0) := by
            simpa [zero_pow hpos.ne'] using hε_tend.pow (i * p + j * q - k * p)
          simpa using h0.const_mul ((c i).coeff j * σ ^ j)
    have hF_deg : ∀ n, (F n).natDegree ≤ d := by
      intro n
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      apply Finset.sum_eq_zero
      intro b hb
      have hbi : i ≠ b := by have := Finset.mem_range.mp hb; omega
      simp [hbi]
    have hG_ne : Gpoly σ ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hGk; exact hck hGk.symm
    exact ⟨splits_of_tendsto_coeffs (fun n => (hF_splits n).1) (fun n => (hF_splits n).2)
      hF_deg hF_conv (hG_deg.le.trans hk_le) hG_ne, hG_deg, hG_lc⟩
  obtain ⟨hGp_sp, hGp_deg, hGp_lc⟩ := hG 1
  obtain ⟨hGm_sp, hGm_deg, hGm_lc⟩ := hG (-1)
  have hGp_ne : Gpoly 1 ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hGp_lc; exact hck hGp_lc.symm
  have hGm_ne : Gpoly (-1) ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hGm_lc; exact hck hGm_lc.symm
  have hk2 : 2 ≤ k := by omega
  have h1p : (Gpoly 1).coeff (k - 1) = 0 := by
    rw [hGpoly_coeff 1 (k - 1)]
    simp only [show k - 1 ≤ k by omega, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have hne : (k - 1) * p + j * q ≠ k * p := by
      intro heq
      have h1 : j * q = p := by
        have : k * p = (k - 1) * p + p := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp at h1; omega
      · have : q ≤ j * q := Nat.le_mul_of_pos_left q hjpos
        omega
    simp [hne]
  have h1m : (Gpoly (-1)).coeff (k - 1) = 0 := by
    rw [hGpoly_coeff (-1) (k - 1)]
    simp only [show k - 1 ≤ k by omega, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have hne : (k - 1) * p + j * q ≠ k * p := by
      intro heq
      have h1 : j * q = p := by
        have : k * p = (k - 1) * p + p := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp at h1; omega
      · have : q ≤ j * q := Nat.le_mul_of_pos_left q hjpos
        omega
    simp [hne]
  have h2p : (Gpoly 1).coeff (k - 2) = 0 := by
    have hj_eq : ∀ j, (k - 2) * p + j * q = k * p ↔ j = 1 ∧ q = 2 * p := by
      intro j
      have hkp : k * p = (k - 2) * p + 2 * p := by
        rw [← add_mul, Nat.sub_add_cancel hk2]
      constructor
      · intro heq
        have h1 : j * q = 2 * p := by omega
        have hj1 : j = 1 := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp at h1; omega
          · by_contra hne1
            have hj2 : 2 ≤ j := by omega
            have : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj2
            omega
        subst hj1; rw [one_mul] at h1; exact ⟨rfl, h1⟩
      · rintro ⟨rfl, hq2⟩; omega
    have hneg : (Gpoly (-1)).coeff (k - 2) = -(Gpoly 1).coeff (k - 2) := by
      rw [hGpoly_coeff (-1) (k - 2), hGpoly_coeff 1 (k - 2)]
      simp only [show k - 2 ≤ k by omega, ↓reduceIte, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (k - 2) * p + j * q = k * p
      · obtain ⟨rfl, _⟩ := (hj_eq j).mp h
        simp only [h, ↓reduceIte, pow_one, mul_neg, mul_one]
      · simp [h]
    have hle1 := coeff_sub_two_div_leadingCoeff_nonpos hGp_sp hGp_deg hGp_ne hk2 h1p
    have hle2 := coeff_sub_two_div_leadingCoeff_nonpos hGm_sp hGm_deg hGm_ne hk2 h1m
    rw [hneg, hGm_lc, ← hGp_lc, neg_div] at hle2
    have hdiv0 : (Gpoly 1).coeff (k - 2) / (Gpoly 1).leadingCoeff = 0 :=
      le_antisymm hle1 (by linarith)
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (by rw [hGp_lc]; exact hck)
  have hGp_mon : Gpoly 1 = C (Gpoly 1).leadingCoeff * X ^ k :=
    eq_leadingCoeff_mul_X_pow_of_coeff_zero hGp_sp hGp_deg hGp_ne h1p h2p
  have hGp_a0_zero : (Gpoly 1).coeff a₀ = 0 := by
    rw [hGp_mon, coeff_C_mul, coeff_X_pow]
    have hne : a₀ ≠ k := by omega
    simp [hne]
  have hGp_a0_eq : (Gpoly 1).coeff a₀ = (c a₀).coeff b₀ := by
    rw [hGpoly_coeff 1 a₀]
    simp only [ha₀.le, ↓reduceIte]
    rw [Finset.sum_eq_single b₀]
    · have hcond : a₀ * p + b₀ * q = k * p := by
        dsimp [p, q]
        rw [mul_comm b₀ (k - a₀), ← add_mul, Nat.add_sub_of_le ha₀.le]
      simp [hcond]
    · intro j _ hjb
      have hne : a₀ * p + j * q ≠ k * p := by
        intro heq
        have hcond : a₀ * p + b₀ * q = k * p := by
          dsimp [p, q]
          rw [mul_comm b₀ (k - a₀), ← add_mul, Nat.add_sub_of_le ha₀.le]
        have : j * q = b₀ * q := by omega
        exact hjb (Nat.eq_of_mul_eq_mul_right (by omega) this)
      simp [hne]
    · intro hb_not
      have hle : b₀ ≤ (c a₀).natDegree := Polynomial.le_natDegree_of_ne_zero hc_a₀b₀
      exact absurd (Finset.mem_range.mpr (by omega)) hb_not
  exact hc_a₀b₀ (hGp_a0_eq.symm.trans hGp_a0_zero)

end

end CslibFrontier
