/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import CslibFrontier.Foundations.Algebra.Polynomial.Barrier


/-!
# Hyperbolic Polynomials, Gårding's Theorem, and Hyperbolic Barrier Inequalities

This module formalizes hyperbolic polynomials `h : MvPolynomial ι ℝ` of degree `d` with respect
to a direction `e : ι → ℝ`, together with their hyperbolicity cones `closedCone`, `openCone`,
`hyperbolicNorm`, `hyperbolicTrace`, `hyperbolicRank`, and directional derivatives `dirDeriv`:

1. `lineRestrict`, `lineRestrictAdd`, degree/leading-coefficient identities, and `eval_dirDeriv_e`.
2. `gardings_theorem`: every `w ∈ openCone h e` is itself a hyperbolic direction for `h` with
   the same open and closed cones, implying cone convexity (`openCone_add`, `closedCone_add`) and
   real-stability of linear restrictions (`isRealStable_hyperbolic_linear`).
3. `hyperbolicNorm_eq_trace_of_rank_le_one`, `natDegree_lineRestrictAdd_le_one_of_rank_le_one`:
   for `v ∈ closedCone h e` with `rank_h(v) ≤ 1`, `‖v‖_h = tr_h[v]` and `t ↦ h(x + t v)` is
   affine (`deg ≤ 1`) for all `x`.
4. `dirDeriv_div_le_trace_div`: the hyperbolic barrier inequality
   `D_v h(w) / h(w) ≤ tr_h[v] / c` whenever `v ∈ closedCone h e` and `w - c e ∈ closedCone h e`
   (`c > 0`).
-/

namespace CslibFrontier

open scoped BigOperators Topology
open MvPolynomial Filter

public theorem prod_natDegree_le_and_coeff {α R : Type*} [CommRing R] (S : Finset α)
    (f : α → Polynomial R) (e : α → ℕ) (L : α → R)
    (hf : ∀ k ∈ S, (f k).natDegree ≤ 1 ∧ (f k).coeff 1 = L k) :
    (∏ k ∈ S, (f k) ^ (e k)).natDegree ≤ ∑ k ∈ S, e k ∧
      (∏ k ∈ S, (f k) ^ (e k)).coeff (∑ k ∈ S, e k) = ∏ k ∈ S, (L k) ^ (e k) := by
  classical
  have hmul : ∀ (p q : Polynomial R) (a b : ℕ), p.natDegree ≤ a → q.natDegree ≤ b →
      (p * q).natDegree ≤ a + b ∧ (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
    intro p q a b ha hb
    refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add ha hb), ?_⟩
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_single (a, b)
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 = a
      · have h2 : x.2 = b := by omega
        exact absurd (Prod.ext h1 h2) hne
      · have hor : a < x.1 ∨ b < x.2 := by omega
        rcases hor with hlt | hlt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt hlt), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hlt), mul_zero]
    · intro hab
      exact False.elim (hab (Finset.mem_antidiagonal.mpr rfl))
  have hpow : ∀ (p : Polynomial R) (L₀ : R) (n : ℕ),
      p.natDegree ≤ 1 → p.coeff 1 = L₀ →
      (p ^ n).natDegree ≤ n ∧ (p ^ n).coeff n = L₀ ^ n := by
    intro p L₀ n hp_deg hp_c1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have h1 := hmul (p ^ n) p n 1 ih.1 hp_deg
      exact ⟨h1.1, h1.2.trans (by rw [ih.2, hp_c1])⟩
  induction S using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks, Finset.prod_insert hks]
    have hfk := hf k (Finset.mem_insert_self k s)
    have hpk := hpow (f k) (L k) (e k) hfk.1 hfk.2
    have ih' := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hres := hmul (f k ^ e k) (∏ j ∈ s, f j ^ e j) (e k) (∑ j ∈ s, e j) hpk.1 ih'.1
    exact ⟨hres.1, hres.2.trans (by rw [hpk.2, ih'.2])⟩

public theorem roots_comp_neg_X {p : Polynomial ℝ} (hp : p.Splits) :
    (p.comp (-Polynomial.X)).roots = p.roots.map Neg.neg := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hcomp : p.comp (-Polynomial.X) =
      Polynomial.C (p.leadingCoeff * (-1 : ℝ) ^ p.roots.card) *
        ((p.roots.map Neg.neg).map fun r => Polynomial.X - Polynomial.C r).prod := by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_mul, mul_assoc]
    congr 1
    have hgen : ∀ s : Multiset ℝ,
        (s.map fun r => Polynomial.X - Polynomial.C r).prod.comp (-Polynomial.X) =
          Polynomial.C ((-1 : ℝ) ^ s.card) *
            ((s.map Neg.neg).map fun r => Polynomial.X - Polynomial.C r).prod := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, ih, Multiset.card_cons, pow_succ]
        have hlin : (-Polynomial.X - Polynomial.C a) =
            Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (-a)) := by
          simp only [map_neg, map_one]
          ring
        rw [Polynomial.C_mul, hlin]
        ring
    exact hgen p.roots
  have hlc_ne : p.leadingCoeff * (-1 : ℝ) ^ p.roots.card ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ (by norm_num))
  rw [hcomp, Polynomial.roots_C_mul _ hlc_ne, Polynomial.roots_multiset_prod_X_sub_C]

private lemma isHomogeneous_pderiv {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (k : ι) :
    (MvPolynomial.pderiv k h).IsHomogeneous (d - 1) := by
  classical
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : h.coeff (m + Finsupp.single k 1) ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hdeg : Finsupp.weight (1 : ι → ℕ) (m + Finsupp.single k 1) = d := hh hne
  have hdeg_add : Finsupp.weight (1 : ι → ℕ) (m + Finsupp.single k 1) =
      Finsupp.weight (1 : ι → ℕ) m + 1 := by
    rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, one_mul]
  change Finsupp.weight (1 : ι → ℕ) m = d - 1
  omega

private lemma eval_dirDerivOn_eq_dirDeriv {ι : Type*} (h : MvPolynomial ι ℝ)
    (S : Finset ι) (hS : h.vars ⊆ S) (v : ι → ℝ) :
    ∑ k ∈ S, C (v k) * MvPolynomial.pderiv k h =
      ∑ k ∈ h.vars, C (v k) * MvPolynomial.pderiv k h := by
  symm
  apply Finset.sum_subset hS
  intro k _ hk
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hk, mul_zero]

private lemma derivative_lineRestrictAdd_aux {ι : Type*} (S : Finset ι)
    (v x : ι → ℝ) (p : MvPolynomial ι ℝ) (hp : p.vars ⊆ S) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun k => Polynomial.C (v k) * Polynomial.X + Polynomial.C (x k)) p).derivative =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun k => Polynomial.C (v k) * Polynomial.X + Polynomial.C (x k))
        (∑ k ∈ S, C (v k) * MvPolynomial.pderiv k p) := by
  classical
  let φ := MvPolynomial.eval₂Hom Polynomial.C
    (fun k => Polynomial.C (v k) * Polynomial.X + Polynomial.C (x k))
  let D (R : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
    ∑ k ∈ S, C (v k) * MvPolynomial.pderiv k R
  have hD_mul : ∀ R₁ R₂, D (R₁ * R₂) = D R₁ * R₂ + R₁ * D R₂ := by
    intro R₁ R₂
    simp only [D, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  have hD_C : ∀ c, D (C c) = 0 := by intro c; simp [D]
  have hD_X : ∀ j ∈ S, D (X j) = C (v j) := by
    intro j hj
    dsimp only [D]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
    · intro hjn; exact absurd hj hjn
  have h_pow : ∀ (j : ι) (hj : j ∈ S) (n : ℕ),
      (φ (X j ^ n)).derivative = φ (D (X j ^ n)) := by
    intro j hj n
    induction n with
    | zero =>
      rw [pow_zero, map_one, Polynomial.derivative_one, show (1 : MvPolynomial ι ℝ) = C 1 from
        (map_one C).symm, hD_C, map_zero]
    | succ n ih =>
      rw [pow_succ, map_mul, Polynomial.derivative_mul, ih, hD_mul, map_add, map_mul, map_mul,
        hD_X j hj]
      congr 1
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      simp [Polynomial.derivative_X, Polynomial.derivative_C]
  have h_mon : ∀ m ∈ p.support,
      (φ (monomial m (p.coeff m))).derivative = φ (D (monomial m (p.coeff m))) := by
    intro m hm
    have hm_sub : m.support ⊆ S := fun j hj =>
      hp ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
    have hmon_eq : monomial m (p.coeff m) = C (p.coeff m) * ∏ j ∈ m.support, X j ^ m j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hmon_eq, map_mul, Polynomial.derivative_mul, hD_mul, hD_C, zero_mul, zero_add,
      MvPolynomial.eval₂Hom_C, Polynomial.derivative_C, zero_mul, zero_add, map_mul,
      MvPolynomial.eval₂Hom_C]
    congr 1
    have h_prod : ∀ T : Finset ι, T ⊆ S →
        (φ (∏ j ∈ T, X j ^ m j)).derivative = φ (D (∏ j ∈ T, X j ^ m j)) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _
        rw [Finset.prod_empty, map_one, Polynomial.derivative_one,
          show (1 : MvPolynomial ι ℝ) = C 1 from (map_one C).symm, hD_C, map_zero]
      | @insert a s has ih =>
        intro hsS
        have haS : a ∈ S := hsS (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ S := fun j hj => hsS (Finset.mem_insert_of_mem hj)
        rw [Finset.prod_insert has, map_mul, Polynomial.derivative_mul, h_pow a haS (m a),
          ih hs_sub, hD_mul, map_add, map_mul, map_mul]
    exact h_prod m.support hm_sub
  have hsum_p : p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
  conv_lhs => rw [hsum_p, map_sum, map_sum Polynomial.derivative]
  conv_rhs => rw [hsum_p]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  simpa only [D, map_sum] using h_mon m hm

private lemma derivative_lineRestrict_aux {ι : Type*} (S : Finset ι)
    (e x : ι → ℝ) (p : MvPolynomial ι ℝ) (hp : p.vars ⊆ S) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun k => Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) p).derivative =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun k => Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k))
        (∑ k ∈ S, C (e k) * MvPolynomial.pderiv k p) := by
  classical
  let φ := MvPolynomial.eval₂Hom Polynomial.C
    (fun k => Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k))
  let D (R : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
    ∑ k ∈ S, C (e k) * MvPolynomial.pderiv k R
  have hD_mul : ∀ R₁ R₂, D (R₁ * R₂) = D R₁ * R₂ + R₁ * D R₂ := by
    intro R₁ R₂
    simp only [D, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  have hD_C : ∀ c, D (C c) = 0 := by intro c; simp [D]
  have hD_X : ∀ j ∈ S, D (X j) = C (e j) := by
    intro j hj
    dsimp only [D]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
    · intro hjn; exact absurd hj hjn
  have h_pow : ∀ (j : ι) (hj : j ∈ S) (n : ℕ),
      (φ (X j ^ n)).derivative = φ (D (X j ^ n)) := by
    intro j hj n
    induction n with
    | zero =>
      rw [pow_zero, map_one, Polynomial.derivative_one, show (1 : MvPolynomial ι ℝ) = C 1 from
        (map_one C).symm, hD_C, map_zero]
    | succ n ih =>
      rw [pow_succ, map_mul, Polynomial.derivative_mul, ih, hD_mul, map_add, map_mul, map_mul,
        hD_X j hj]
      congr 1
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      simp [Polynomial.derivative_X, Polynomial.derivative_C]
  have h_mon : ∀ m ∈ p.support,
      (φ (monomial m (p.coeff m))).derivative = φ (D (monomial m (p.coeff m))) := by
    intro m hm
    have hm_sub : m.support ⊆ S := fun j hj =>
      hp ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
    have hmon_eq : monomial m (p.coeff m) = C (p.coeff m) * ∏ j ∈ m.support, X j ^ m j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hmon_eq, map_mul, Polynomial.derivative_mul, hD_mul, hD_C, zero_mul, zero_add,
      MvPolynomial.eval₂Hom_C, Polynomial.derivative_C, zero_mul, zero_add, map_mul,
      MvPolynomial.eval₂Hom_C]
    congr 1
    have h_prod : ∀ T : Finset ι, T ⊆ S →
        (φ (∏ j ∈ T, X j ^ m j)).derivative = φ (D (∏ j ∈ T, X j ^ m j)) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _
        rw [Finset.prod_empty, map_one, Polynomial.derivative_one,
          show (1 : MvPolynomial ι ℝ) = C 1 from (map_one C).symm, hD_C, map_zero]
      | @insert a s has ih =>
        intro hsS
        have haS : a ∈ S := hsS (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ S := fun j hj => hsS (Finset.mem_insert_of_mem hj)
        rw [Finset.prod_insert has, map_mul, Polynomial.derivative_mul, h_pow a haS (m a),
          ih hs_sub, hD_mul, map_add, map_mul, map_mul]
    exact h_prod m.support hm_sub
  have hsum_p : p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
  conv_lhs => rw [hsum_p, map_sum, map_sum Polynomial.derivative]
  conv_rhs => rw [hsum_p]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  simpa only [D, map_sum] using h_mon m hm

public section

/-- Linear restriction `t ↦ h(t e - x)` as a univariate polynomial. -/
@[expose] public noncomputable def lineRestrict {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun k => Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) h

/-- Linear restriction `t ↦ h(t e + x)` as a univariate polynomial. -/
@[expose] public noncomputable def lineRestrictAdd {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun k => Polynomial.C (e k) * Polynomial.X + Polynomial.C (x k)) h

/-- Directional derivative polynomial `D_v h = ∑ k ∈ h.vars, v k * ∂_k h`. -/
@[expose] public noncomputable def dirDeriv {ι : Type*} (h : MvPolynomial ι ℝ)
    (v : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ k ∈ h.vars, C (v k) * MvPolynomial.pderiv k h

/-- A degree-`d` homogeneous polynomial `h` is hyperbolic in direction `e` if `h(e) > 0`
and `t ↦ h(t e - x)` splits over `ℝ` for every `x`. -/
@[expose] public def IsHyperbolic {ι : Type*} (h : MvPolynomial ι ℝ) (d : ℕ)
    (e : ι → ℝ) : Prop :=
  h.IsHomogeneous d ∧ 0 < MvPolynomial.eval e h ∧
    ∀ x : ι → ℝ, (lineRestrict h e x).Splits

/-- Closed hyperbolicity cone `Γ_+^h(e)`. -/
@[expose] public def closedCone {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) :
    Set (ι → ℝ) :=
  { x | ∀ r ∈ (lineRestrict h e x).roots, 0 ≤ r }

/-- Open hyperbolicity cone `Γ_{++}^h(e)`. -/
@[expose] public def openCone {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) :
    Set (ι → ℝ) :=
  { x | ∀ r ∈ (lineRestrict h e x).roots, 0 < r }

/-- Hyperbolic norm `‖x‖_h := max_{r ∈ roots(h(t e - x))} |r|` (`0` if `roots` is empty). -/
@[expose] public noncomputable def hyperbolicNorm {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) : ℝ :=
  if hs : (lineRestrict h e x).roots.toFinset.Nonempty then
    (lineRestrict h e x).roots.toFinset.sup' hs abs
  else 0

/-- Hyperbolic trace `tr_h[x] := ∑_{r ∈ roots(h(t e - x))} r`. -/
@[expose] public noncomputable def hyperbolicTrace {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) : ℝ :=
  (lineRestrict h e x).roots.sum

/-- Hyperbolic rank `rank_h(x) := |{ r ∈ roots(h(t e - x)) : r ≠ 0 }|`. -/
@[expose] public noncomputable def hyperbolicRank {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) : ℕ :=
  ((lineRestrict h e x).roots.filter (fun r => decide (r ≠ 0))).card

theorem lineRestrict_C {ι : Type*} (c : ℝ) (e x : ι → ℝ) :
    lineRestrict (C c : MvPolynomial ι ℝ) e x = Polynomial.C c := by
  simp [lineRestrict]

theorem lineRestrict_X {ι : Type*} (k : ι) (e x : ι → ℝ) :
    lineRestrict (X k : MvPolynomial ι ℝ) e x =
      Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k) := by
  simp [lineRestrict]

theorem lineRestrict_add {ι : Type*} (p q : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    lineRestrict (p + q) e x = lineRestrict p e x + lineRestrict q e x := by
  simp [lineRestrict]

theorem lineRestrict_mul {ι : Type*} (p q : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    lineRestrict (p * q) e x = lineRestrict p e x * lineRestrict q e x := by
  simp [lineRestrict]

theorem lineRestrict_prod {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    lineRestrict (∏ k ∈ s, f k) e x = ∏ k ∈ s, lineRestrict (f k) e x := by
  simp [lineRestrict]

theorem dirDeriv_eq_sum_vars {ι : Type*} (h : MvPolynomial ι ℝ) (v : ι → ℝ) :
    dirDeriv h v = ∑ k ∈ h.vars, C (v k) * MvPolynomial.pderiv k h := rfl

theorem hyperbolicNorm_eq_sup' {ι : Type*} {h : MvPolynomial ι ℝ} {e x : ι → ℝ}
    (hs : (lineRestrict h e x).roots.toFinset.Nonempty) :
    hyperbolicNorm h e x = (lineRestrict h e x).roots.toFinset.sup' hs abs := by
  simp [hyperbolicNorm, hs]

theorem hyperbolicNorm_eq_zero_of_empty {ι : Type*} {h : MvPolynomial ι ℝ} {e x : ι → ℝ}
    (hs : ¬(lineRestrict h e x).roots.toFinset.Nonempty) :
    hyperbolicNorm h e x = 0 := by
  simp [hyperbolicNorm, hs]

theorem hyperbolicNorm_le_iff_abs_roots {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    hyperbolicNorm h e x ≤ s ↔ ∀ r ∈ (lineRestrict h e x).roots, |r| ≤ s := by
  by_cases hne : (lineRestrict h e x).roots.toFinset.Nonempty
  · rw [hyperbolicNorm_eq_sup' hne]
    constructor
    · intro hsup r hr
      exact (Finset.le_sup' abs (Multiset.mem_toFinset.mpr hr)).trans hsup
    · intro hall
      exact Finset.sup'_le _ _ fun r hr => hall r (Multiset.mem_toFinset.mp hr)
  · rw [hyperbolicNorm_eq_zero_of_empty hne]
    exact ⟨fun _ r hr => absurd ⟨r, Multiset.mem_toFinset.mpr hr⟩ hne, fun _ => hs⟩

theorem hyperbolicNorm_ge_abs_of_mem_roots {ι : Type*} {h : MvPolynomial ι ℝ} {e x : ι → ℝ}
    {r : ℝ} (hr : r ∈ (lineRestrict h e x).roots) :
    |r| ≤ hyperbolicNorm h e x := by
  have hne : (lineRestrict h e x).roots.toFinset.Nonempty :=
    ⟨r, Multiset.mem_toFinset.mpr hr⟩
  rw [hyperbolicNorm_eq_sup' hne]
  exact Finset.le_sup' abs (Multiset.mem_toFinset.mpr hr)

theorem hyperbolicTrace_eq_roots_sum {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    hyperbolicTrace h e x = (lineRestrict h e x).roots.sum := rfl

theorem hyperbolicRank_eq_card_roots_filter {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    hyperbolicRank h e x = ((lineRestrict h e x).roots.filter (fun r => decide (r ≠ 0))).card :=
  rfl

theorem eval_lineRestrict {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    (lineRestrict h e x).eval t = MvPolynomial.eval (fun k => t * e k - x k) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add p q hp hq =>
    simp only [lineRestrict, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [lineRestrict, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]
    ring

theorem eval_lineRestrictAdd {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℝ) :
    (lineRestrictAdd h e x).eval t = MvPolynomial.eval (fun k => t * e k + x k) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [lineRestrictAdd]
  | add p q hp hq =>
    simp only [lineRestrictAdd, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [lineRestrictAdd, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]
    ring

theorem lineRestrictAdd_eq_lineRestrict_neg {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) :
    lineRestrictAdd h e x = lineRestrict h e (-x) := by
  apply Polynomial.funext
  intro t
  rw [eval_lineRestrictAdd, eval_lineRestrict]
  congr 2
  funext k
  simp [sub_eq_add_neg]

theorem lineRestrictAdd_eq_comp_neg {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e x : ι → ℝ) :
    lineRestrictAdd h e x =
      Polynomial.C ((-1 : ℝ) ^ d) * (lineRestrict h e x).comp (-Polynomial.X) := by
  apply Polynomial.funext
  intro t
  rw [eval_lineRestrictAdd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_neg, Polynomial.eval_X, eval_lineRestrict]
  have hsmul : (fun k => t * e k + x k) = (-1 : ℝ) • (fun k => (-t) * e k - x k) := by
    funext k; simp; ring
  rw [hsmul, hh.eval_smul]

theorem lineRestrict_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e : ι → ℝ) :
    lineRestrict h e 0 = Polynomial.C (MvPolynomial.eval e h) * Polynomial.X ^ d := by
  apply Polynomial.funext
  intro t
  rw [eval_lineRestrict, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hsmul : (fun k => t * e k - (0 : ι → ℝ) k) = t • e := by funext k; simp
  rw [hsmul, hh.eval_smul]
  ring

theorem natDegree_lineRestrict_le_and_coeff {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e x : ι → ℝ) :
    (lineRestrict h e x).natDegree ≤ d ∧ (lineRestrict h e x).coeff d = MvPolynomial.eval e h := by
  classical
  have hsum : lineRestrict h e x = ∑ m ∈ h.support, Polynomial.C (h.coeff m) *
      ∏ k ∈ m.support, (Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) ^ m k := by
    conv_lhs => rw [h.as_sum, lineRestrict, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
    apply congrArg (Polynomial.C (h.coeff m) * ·)
    apply Finset.prod_congr rfl
    intro k _
    rw [map_pow, MvPolynomial.eval₂Hom_X']
  have hterm : ∀ m ∈ h.support,
      (Polynomial.C (h.coeff m) *
        ∏ k ∈ m.support, (Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) ^ m k).natDegree
          ≤ d ∧
      (Polynomial.C (h.coeff m) *
        ∏ k ∈ m.support, (Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) ^ m k).coeff d =
        h.coeff m * ∏ k ∈ m.support, (e k) ^ (m k) := by
    intro m hm
    have hdegm : ∑ k ∈ m.support, m k = d := by
      have hw := hh (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have hp := prod_natDegree_le_and_coeff m.support
      (fun k => Polynomial.C (e k) * Polynomial.X - Polynomial.C (x k)) m e (fun k _ => by
        refine ⟨?_, by simp⟩
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
    rw [hdegm] at hp
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hp.1, ?_⟩
    rw [Polynomial.coeff_C_mul, hp.2]
  rw [hsum]
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hterm m hm).1), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  conv_rhs => rw [h.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  apply Finset.sum_congr rfl
  intro m hm
  exact (hterm m hm).2

theorem natDegree_lineRestrict_eq {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    (lineRestrict h e x).natDegree = d := by
  have hlc := natDegree_lineRestrict_le_and_coeff hh e x
  have hne : (lineRestrict h e x).coeff d ≠ 0 := hlc.2.symm ▸ he
  exact le_antisymm hlc.1 (Polynomial.le_natDegree_of_ne_zero hne)

theorem leadingCoeff_lineRestrict {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    (lineRestrict h e x).leadingCoeff = MvPolynomial.eval e h := by
  rw [Polynomial.leadingCoeff, natDegree_lineRestrict_eq hh he x,
    (natDegree_lineRestrict_le_and_coeff hh e x).2]

theorem lineRestrict_ne_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    lineRestrict h e x ≠ 0 := by
  intro h0
  have := (natDegree_lineRestrict_le_and_coeff hh e x).2
  rw [h0, Polynomial.coeff_zero] at this
  exact he this.symm

theorem natDegree_lineRestrictAdd_eq {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    (lineRestrictAdd h e x).natDegree = d := by
  rw [lineRestrictAdd_eq_lineRestrict_neg]
  exact natDegree_lineRestrict_eq hh he (-x)

theorem leadingCoeff_lineRestrictAdd {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    (lineRestrictAdd h e x).leadingCoeff = MvPolynomial.eval e h := by
  rw [lineRestrictAdd_eq_lineRestrict_neg]
  exact leadingCoeff_lineRestrict hh he (-x)

theorem lineRestrictAdd_ne_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0) (x : ι → ℝ) :
    lineRestrictAdd h e x ≠ 0 := by
  rw [lineRestrictAdd_eq_lineRestrict_neg]
  exact lineRestrict_ne_zero hh he (-x)

theorem splits_lineRestrictAdd {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (x : ι → ℝ) :
    (lineRestrictAdd h e x).Splits := by
  rw [lineRestrictAdd_eq_lineRestrict_neg]
  exact hh.2.2 (-x)

theorem eval_dirDeriv_linear {ι : Type*} (h : MvPolynomial ι ℝ) (a b : ℝ) (u v x : ι → ℝ) :
    MvPolynomial.eval x (dirDeriv h (fun k => a * u k + b * v k)) =
      a * MvPolynomial.eval x (dirDeriv h u) + b * MvPolynomial.eval x (dirDeriv h v) := by
  simp only [dirDeriv, map_sum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem dirDeriv_zero_of_isHomogeneous_zero {ι : Type*} {h : MvPolynomial ι ℝ}
    (hh : h.IsHomogeneous 0) (v : ι → ℝ) :
    dirDeriv h v = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hp0 : MvPolynomial.pderiv k h = 0 := by
    ext m
    rw [MvPolynomial.coeff_pderiv]
    have hdeg : Finsupp.weight (1 : ι → ℕ) (m + Finsupp.single k 1) ≠ 0 := by
      rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, one_mul]
      omega
    have hc0 : h.coeff (m + Finsupp.single k 1) = 0 := by
      by_contra hne
      exact hdeg (hh hne)
    simp [hc0]
  rw [hp0, mul_zero]

theorem isHomogeneous_dirDeriv {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (v : ι → ℝ) :
    (dirDeriv h v).IsHomogeneous (d - 1) := by
  by_cases hd : d = 0
  · subst hd
    rw [dirDeriv_zero_of_isHomogeneous_zero hh v]
    exact MvPolynomial.isHomogeneous_zero (R := ℝ) (σ := ι) 0
  · apply MvPolynomial.IsHomogeneous.sum
    intro k _
    exact (isHomogeneous_pderiv hh k).C_mul (v k)

theorem derivative_lineRestrictAdd {ι : Type*} (h : MvPolynomial ι ℝ) (v x : ι → ℝ) :
    (lineRestrictAdd h v x).derivative = lineRestrictAdd (dirDeriv h v) v x := by
  have h1 := derivative_lineRestrictAdd_aux h.vars v x h (Finset.Subset.refl _)
  have h2 := eval_dirDerivOn_eq_dirDeriv h h.vars (Finset.Subset.refl _) v
  simpa only [lineRestrictAdd, dirDeriv, ← h2] using h1

theorem derivative_lineRestrict {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    (lineRestrict h e x).derivative = lineRestrict (dirDeriv h e) e x := by
  have h1 := derivative_lineRestrict_aux h.vars e x h (Finset.Subset.refl _)
  have h2 := eval_dirDerivOn_eq_dirDeriv h h.vars (Finset.Subset.refl _) e
  simpa only [lineRestrict, dirDeriv, ← h2] using h1

theorem coeff_sub_one_lineRestrict {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (hd : 1 ≤ d) (e x : ι → ℝ) :
    (lineRestrict h e x).coeff (d - 1) = -MvPolynomial.eval e (dirDeriv h x) := by
  let revPoly : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C ((lineRestrict h e x).coeff (d - k)) * Polynomial.X ^ k
  have hrev_eq : revPoly = lineRestrictAdd h (-x) e := by
    have hinf : ∀ s : ℝ, s ≠ 0 → revPoly.eval s = (lineRestrictAdd h (-x) e).eval s := by
      intro s hs
      rw [eval_lineRestrictAdd]
      simp only [revPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hdeg := (natDegree_lineRestrict_le_and_coeff hh e x).1
      have hsp := (lineRestrict h e x).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)
      have hhom : MvPolynomial.eval (fun k => s * (-x) k + e k) h =
          s ^ d * (lineRestrict h e x).eval s⁻¹ := by
        rw [eval_lineRestrict]
        have hsm : (fun k => s * (-x) k + e k) = s • (fun k => s⁻¹ * e k - x k) := by
          funext k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mul_sub]
          rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
          ring
        rw [hsm, hh.eval_smul]
      rw [hhom, hsp, Nat.succ_eq_add_one, Finset.mul_sum, ← Finset.sum_range_reflect
        (fun k => s ^ d * ((lineRestrict h e x).coeff k * s⁻¹ ^ k)) (d + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_cancel, inv_pow]
      have hpow : s ^ d = s ^ (d - k) * s ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      conv_rhs => rw [hpow]
      field_simp [pow_ne_zero (d - k) hs]
    have hsub_zero : ∀ s : ℝ, s ≠ 0 → (revPoly - lineRestrictAdd h (-x) e).eval s = 0 := by
      intro s hs
      rw [Polynomial.eval_sub, hinf s hs, sub_self]
    by_contra hne
    have hdiff_ne : revPoly - lineRestrictAdd h (-x) e ≠ 0 := sub_ne_zero.mpr hne
    let big : ℝ := 1 + ∑ r ∈ (revPoly - lineRestrictAdd h (-x) e).roots.toFinset, |r|
    have hbig_pos : big ≠ 0 := by positivity
    have hbig_mem : big ∈ (revPoly - lineRestrictAdd h (-x) e).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr (hsub_zero big hbig_pos))
    have hle : big ≤ ∑ r ∈ (revPoly - lineRestrictAdd h (-x) e).roots.toFinset, |r| :=
      (le_abs_self big).trans (Finset.single_le_sum (fun r _ => abs_nonneg r) hbig_mem)
    linarith
  have hc1_rev : revPoly.coeff 1 = (lineRestrict h e x).coeff (d - 1) := by
    simp only [revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; simp [hk1.symm]
    · intro h1n; exact absurd (Finset.mem_range.mpr (by omega)) h1n
  have hc1_add : (lineRestrictAdd h (-x) e).coeff 1 =
      (lineRestrictAdd h (-x) e).derivative.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [← hc1_rev, hrev_eq, hc1_add, derivative_lineRestrictAdd, eval_lineRestrictAdd]
  have hneg : (fun k => (0 : ℝ) * (-x) k + e k) = e := by funext k; simp
  rw [hneg]
  have hlin := eval_dirDeriv_linear h (-1) 0 x x e
  have hfun : (fun k => (-1 : ℝ) * x k + 0 * x k) = -x := by funext k; simp
  rw [← hfun]
  simpa using hlin

theorem hyperbolicTrace_mul_eval_e {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (x : ι → ℝ) :
    hyperbolicTrace h e x * MvPolynomial.eval e h = MvPolynomial.eval e (dirDeriv h x) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : (lineRestrict h e x).roots = 0 := by
      have hnd := natDegree_lineRestrict_eq hh.1 hh.2.1.ne' x
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, Polynomial.roots_C]
    rw [hyperbolicTrace, h0, Multiset.sum_zero, zero_mul, dirDeriv_zero_of_isHomogeneous_zero hh.1]
    simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  have hsp : (lineRestrict h e x).Splits := hh.2.2 x
  have hnd : (lineRestrict h e x).natDegree = d := natDegree_lineRestrict_eq hh.1 hh.2.1.ne' x
  have hlc : (lineRestrict h e x).leadingCoeff = MvPolynomial.eval e h :=
    leadingCoeff_lineRestrict hh.1 hh.2.1.ne' x
  have hcard : (lineRestrict h e x).roots.card = d := hsp.natDegree_eq_card_roots.symm.trans hnd
  have heq : lineRestrict h e x = Polynomial.C (MvPolynomial.eval e h) *
      ((lineRestrict h e x).roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    conv_lhs => rw [hsp.eq_prod_roots, hlc]
  have hcoeff_prod : ∀ s : Multiset ℝ, 1 ≤ s.card →
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.coeff (s.card - 1) = -s.sum := by
    intro s
    induction s using Multiset.induction with
    | empty => intro h; simp at h
    | cons a s ih =>
      intro _
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
        Multiset.sum_cons]
      by_cases hs : s = 0
      · subst hs; simp
      · have hs1 : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (Multiset.card_pos.mpr hs).ne'
        have hmon : (s.map fun r => Polynomial.X - Polynomial.C r).prod.Monic :=
          Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        have hsd : (s.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree = s.card := by
          have hroots := Polynomial.roots_multiset_prod_X_sub_C s
          have hsp_s : (s.map fun r => Polynomial.X - Polynomial.C r).prod.Splits := by
            apply Polynomial.Splits.multisetProd
            intro q hq
            obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
            exact Polynomial.Splits.X_sub_C _
          rw [hsp_s.natDegree_eq_card_roots, hroots]
        have hcoeff_s : (s.map fun r => Polynomial.X - Polynomial.C r).prod.coeff s.card = 1 := by
          rw [← hsd]
          exact hmon.coeff_natDegree
        have hsub : (Polynomial.X - Polynomial.C a) *
            (s.map fun r => Polynomial.X - Polynomial.C r).prod =
            Polynomial.X * (s.map fun r => Polynomial.X - Polynomial.C r).prod -
            Polynomial.C a * (s.map fun r => Polynomial.X - Polynomial.C r).prod := by ring
        have hc_sub :
            (Polynomial.X * (s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff s.card =
              (s.map fun r => Polynomial.X - Polynomial.C r).prod.coeff (s.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1]
          exact Polynomial.coeff_X_mul _ _
        rw [hsub, Polynomial.coeff_sub, hc_sub, Polynomial.coeff_C_mul, ih hs1, hcoeff_s]
        ring
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (d - 1)) heq
  rw [Polynomial.coeff_C_mul, ← hcard, hcoeff_prod _ (hcard.symm ▸ hd1), hcard,
    coeff_sub_one_lineRestrict hh.1 hd1 e x] at hc
  dsimp only [hyperbolicTrace]
  linarith

theorem hyperbolicTrace_eq_eval_dirDeriv_div {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (hh : IsHyperbolic h d e) (x : ι → ℝ) :
    hyperbolicTrace h e x = MvPolynomial.eval e (dirDeriv h x) / MvPolynomial.eval e h := by
  have he : MvPolynomial.eval e h ≠ 0 := hh.2.1.ne'
  rw [← hyperbolicTrace_mul_eval_e hh x, mul_div_cancel_right₀ _ he]

theorem hyperbolicTrace_linear {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (a b : ℝ) (u v : ι → ℝ) :
    hyperbolicTrace h e (fun k => a * u k + b * v k) =
      a * hyperbolicTrace h e u + b * hyperbolicTrace h e v := by
  simp only [hyperbolicTrace_eq_eval_dirDeriv_div hh, eval_dirDeriv_linear]
  ring

theorem hyperbolicTrace_add {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (u v : ι → ℝ) :
    hyperbolicTrace h e (u + v) = hyperbolicTrace h e u + hyperbolicTrace h e v := by
  rw [show u + v = fun k => 1 * u k + 1 * v k from by funext k; simp, hyperbolicTrace_linear hh]
  ring

theorem hyperbolicTrace_smul {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (c : ℝ) (u : ι → ℝ) :
    hyperbolicTrace h e (c • u) = c * hyperbolicTrace h e u := by
  rw [show c • u = fun k => c * u k + 0 * u k from by funext k; simp, hyperbolicTrace_linear hh]
  ring

theorem openCone_subset_closedCone {ι : Type*} (h : MvPolynomial ι ℝ) (e : ι → ℝ) :
    openCone h e ⊆ closedCone h e :=
  fun _ hx r hr => (hx r hr).le

theorem self_mem_openCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) : e ∈ openCone h e := by
  intro r hr
  have h0 : lineRestrict h e e = Polynomial.C (MvPolynomial.eval e h) * (Polynomial.X - 1) ^ d := by
    apply Polynomial.funext
    intro t
    rw [eval_lineRestrict, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hsm : (fun k => t * e k - e k) = (t - 1) • e := by funext k; simp; ring
    rw [hsm, hh.1.eval_smul]
    ring
  rw [h0, Polynomial.roots_C_mul _ hh.2.1.ne', Polynomial.roots_pow, Multiset.mem_nsmul] at hr
  have hr1 : r = 1 := by
    simpa [sub_eq_zero] using (Polynomial.mem_roots (Polynomial.X_sub_C_ne_zero 1)).mp hr.2
  linarith

private lemma prod_map_zero_sub (s : Multiset ℝ) :
    (s.map fun r => (0 : ℝ) - r).prod = (-1 : ℝ) ^ s.card * s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih,
      pow_succ]
    ring

theorem eval_eq_eval_e_mul_prod_roots {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) {e : ι → ℝ} (he : MvPolynomial.eval e h ≠ 0)
    {x : ι → ℝ} (hsp : (lineRestrict h e x).Splits) :
    MvPolynomial.eval x h = MvPolynomial.eval e h * (lineRestrict h e x).roots.prod := by
  have h0_eval : (lineRestrict h e x).eval 0 = (-1 : ℝ) ^ d * MvPolynomial.eval x h := by
    rw [eval_lineRestrict]
    have hsm : (fun k => (0 : ℝ) * e k - x k) = (-1 : ℝ) • x := by funext k; simp
    rw [hsm, hh.eval_smul]
  have h0_prod : (lineRestrict h e x).eval 0 =
      MvPolynomial.eval e h * ((-1 : ℝ) ^ d * (lineRestrict h e x).roots.prod) := by
    rw [eval_eq_leadingCoeff_mul_prod_roots hsp 0, leadingCoeff_lineRestrict hh he x,
      prod_map_zero_sub]
    have hcard : (lineRestrict h e x).roots.card = d :=
      hsp.natDegree_eq_card_roots.symm.trans (natDegree_lineRestrict_eq hh he x)
    rw [hcard]
  have h1 : (-1 : ℝ) ^ d * MvPolynomial.eval x h =
      (-1 : ℝ) ^ d * (MvPolynomial.eval e h * (lineRestrict h e x).roots.prod) := by
    linarith
  exact mul_left_cancel₀ (pow_ne_zero d (by norm_num)) h1

theorem eval_pos_of_mem_openCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ openCone h e) :
    0 < MvPolynomial.eval x h := by
  rw [eval_eq_eval_e_mul_prod_roots hh.1 hh.2.1.ne' (hh.2.2 x)]
  exact mul_pos hh.2.1 (Multiset.prod_pos fun r hr => hx r hr)

theorem eval_nonneg_of_mem_closedCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ closedCone h e) :
    0 ≤ MvPolynomial.eval x h := by
  rw [eval_eq_eval_e_mul_prod_roots hh.1 hh.2.1.ne' (hh.2.2 x)]
  exact mul_nonneg hh.2.1.le (Multiset.prod_nonneg fun r hr => hx r hr)

theorem eval_lineRestrict_add_smul {ι : Type*} (h : MvPolynomial ι ℝ)
    (e x : ι → ℝ) (s t : ℝ) :
    (lineRestrict h e (x + s • e)).eval t = (lineRestrict h e x).eval (t - s) := by
  simp only [eval_lineRestrict, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  funext k
  ring

theorem mem_openCone_add_nonneg_smul {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ openCone h e) {s : ℝ} (hs : 0 ≤ s) :
    x + s • e ∈ openCone h e := by
  intro r hr
  have hr0 : (lineRestrict h e (x + s • e)).eval r = 0 :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _)).mp hr
  rw [eval_lineRestrict_add_smul] at hr0
  have hmem : r - s ∈ (lineRestrict h e x).roots :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x)).mpr hr0
  have hpos := hx (r - s) hmem
  linarith

theorem mem_openCone_of_mem_closedCone_add_pos {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e : ι → ℝ} (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ closedCone h e)
    {s : ℝ} (hs : 0 < s) :
    x + s • e ∈ openCone h e := by
  intro r hr
  have hr0 : (lineRestrict h e (x + s • e)).eval r = 0 :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _)).mp hr
  rw [eval_lineRestrict_add_smul] at hr0
  have hmem : r - s ∈ (lineRestrict h e x).roots :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x)).mpr hr0
  have hnn := hx (r - s) hmem
  linarith

theorem mem_closedCone_iff_forall_pos_add_mem_openCone {ι : Type*} {h : MvPolynomial ι ℝ}
    {d : ℕ} {e : ι → ℝ} (hh : IsHyperbolic h d e) (x : ι → ℝ) :
    x ∈ closedCone h e ↔ ∀ s : ℝ, 0 < s → x + s • e ∈ openCone h e := by
  constructor
  · exact fun hx s hs => mem_openCone_of_mem_closedCone_add_pos hh hx hs
  · intro hall r hr
    by_contra hlt
    push Not at hlt
    have hs : 0 < (-r) / 2 := by linarith
    have hr0 : (lineRestrict h e (x + ((-r) / 2) • e)).eval (r / 2) = 0 := by
      rw [eval_lineRestrict_add_smul]
      have heq : r / 2 - (-r) / 2 = r := by ring
      rw [heq]
      exact (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x)).mp hr
    have hmem : r / 2 ∈ (lineRestrict h e (x + ((-r) / 2) • e)).roots :=
      (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _)).mpr hr0
    have hpos := hall ((-r) / 2) hs (r / 2) hmem
    linarith

theorem eval_lineRestrict_smul {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (e x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (lineRestrict h e (c • x)).eval t = c ^ d * (lineRestrict h e x).eval (t / c) := by
  simp only [eval_lineRestrict, Pi.smul_apply, smul_eq_mul]
  have hsm : (fun k => t * e k - c * x k) = c • (fun k => (t / c) * e k - x k) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_div_cancel₀ _ hc]
  rw [hsm, hh.eval_smul]

theorem openCone_smul_pos {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ openCone h e) {c : ℝ} (hc : 0 < c) :
    c • x ∈ openCone h e := by
  intro r hr
  have hr0 : (lineRestrict h e (c • x)).eval r = 0 :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _)).mp hr
  rw [eval_lineRestrict_smul hh.1 e x hc.ne' r] at hr0
  have hev0 : (lineRestrict h e x).eval (r / c) = 0 :=
    (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero d hc.ne')
  have hmem : r / c ∈ (lineRestrict h e x).roots :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x)).mpr hev0
  have hpos := hx (r / c) hmem
  exact (div_pos_iff_of_pos_right hc).mp hpos

theorem closedCone_smul_nonneg {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ closedCone h e) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ closedCone h e := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul]
    intro r hr
    rw [lineRestrict_zero hh.1 e, Polynomial.roots_C_mul _ hh.2.1.ne', Polynomial.roots_X_pow] at hr
    have hr0 : r = 0 := by simpa using (Multiset.mem_nsmul.mp hr).2
    linarith
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  intro r hr
  have hr0 : (lineRestrict h e (c • x)).eval r = 0 :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _)).mp hr
  rw [eval_lineRestrict_smul hh.1 e x hc_pos.ne' r] at hr0
  have hev0 : (lineRestrict h e x).eval (r / c) = 0 :=
    (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero d hc_pos.ne')
  have hmem : r / c ∈ (lineRestrict h e x).roots :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x)).mpr hev0
  have hnn := hx (r / c) hmem
  exact (div_nonneg_iff.mp hnn).elim (fun h1 => h1.1) (fun h2 => absurd h2.2 (not_le.mpr hc_pos))

theorem openCone_seg_e {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x : ι → ℝ} (hx : x ∈ openCone h e)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • e + s • x ∈ openCone h e := by
  by_cases hs : s = 0
  · subst hs
    simpa using self_mem_openCone hh
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
  have hrew : (1 - s) • e + s • x = s • (x + ((1 - s) / s) • e) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hs_pos.ne']
    ring
  rw [hrew]
  exact openCone_smul_pos hh
    (mem_openCone_add_nonneg_smul hh hx (div_nonneg (sub_nonneg.mpr hs1) hs_pos.le)) hs_pos

theorem self_mem_openCone_of_mem {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {w : ι → ℝ} (hw : w ∈ openCone h e)
    (he_w : MvPolynomial.eval w h ≠ 0) :
    ∀ r ∈ (lineRestrict h w e).roots, 0 < r := by
  intro r hr
  have hr0 : (lineRestrict h w e).eval r = 0 :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 he_w e)).mp hr
  have hr_ne : r ≠ 0 := by
    intro h0
    subst h0
    rw [eval_lineRestrict] at hr0
    have hneg : (fun k => (0 : ℝ) * w k - e k) = (-1 : ℝ) • e := by funext k; simp
    rw [hneg, hh.1.eval_smul] at hr0
    have he0 : MvPolynomial.eval e h = 0 :=
      (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero d (by norm_num))
    exact hh.2.1.ne' he0
  rw [eval_lineRestrict] at hr0
  have hsm : (fun k => r * w k - e k) = (-r) • (fun k => r⁻¹ * e k - w k) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, neg_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    ring
  rw [hsm, hh.1.eval_smul, ← eval_lineRestrict] at hr0
  have hinv0 : (lineRestrict h e w).eval r⁻¹ = 0 :=
    (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero d (neg_ne_zero.mpr hr_ne))
  have hmem : r⁻¹ ∈ (lineRestrict h e w).roots :=
    (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' w)).mpr hinv0
  exact inv_pos.mp (hw r⁻¹ hmem)

end

end CslibFrontier
