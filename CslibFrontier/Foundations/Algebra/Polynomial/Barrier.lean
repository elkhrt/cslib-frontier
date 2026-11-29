/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Herglotz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Barrier Method for Real-Stable Polynomials

This module formalizes the Marcus-Spielman-Srivastava / Kyng-Luh-Song second-order barrier
update lemmas for real-stable multivariate polynomials `P : MvPolynomial σ ℝ`:

1. `AboveRoots P v` and `barrier P i v = ∂_i P(v) / P(v)`.
2. `barrier_partial_fraction_coord`: along any coordinate ray `t ↦ v + t e_i` (`t ≥ 0`),
   `t ↦ barrier P j (v + t e_i)` is a Herglotz rational function
   `c₀ - c₁ t + ∑ r ∈ S, w r / (t - r)` with `c₁ ≥ 0`, `r < 0`, `w r ≥ 0`, hence nonnegative,
   antitone, and convex.
3. `barrier_update_one_sub_mul_pderiv2` and `barrier_update_list`: the second-order operator
   `P ↦ P - c ∂_i² P` (`c ≥ 0`) preserves real-stability, keeps `v + δ e_i` above the roots,
   and satisfies `barrier (P - c ∂_i² P) j (v + δ e_i) ≤ barrier P j v` whenever
   `c * (barrier P i v)^2 < 1` and `2 * c * barrier P i v / (1 - c * (barrier P i v)^2) ≤ δ`.
-/

namespace CslibFrontier

open scoped BigOperators Topology
open MvPolynomial Filter Set

public section

/-- `AboveRoots P v` holds if `P(u) ≠ 0` at every point `u ≥ v` coordinatewise. -/
@[expose] public def AboveRoots {σ : Type*} (P : MvPolynomial σ ℝ) (v : σ → ℝ) : Prop :=
  ∀ u : σ → ℝ, (∀ j, v j ≤ u j) → MvPolynomial.eval u P ≠ 0

/-- The barrier function `Φ_P^i(v) := ∂_i P(v) / P(v)`. -/
@[expose] public noncomputable def barrier {σ : Type*} (P : MvPolynomial σ ℝ) (i : σ) (v : σ → ℝ) :
    ℝ :=
  MvPolynomial.eval v (MvPolynomial.pderiv i P) / MvPolynomial.eval v P

theorem barrier_def {σ : Type*} (P : MvPolynomial σ ℝ) (i : σ) (v : σ → ℝ) :
    barrier P i v = MvPolynomial.eval v (MvPolynomial.pderiv i P) / MvPolynomial.eval v P :=
  rfl

theorem aboveRoots_mono {σ : Type*} {P : MvPolynomial σ ℝ} {v w : σ → ℝ}
    (hv : AboveRoots P v) (hvw : ∀ j, v j ≤ w j) : AboveRoots P w :=
  fun u hu => hv u fun j => (hvw j).trans (hu j)

theorem aboveRoots_eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℝ} {v : σ → ℝ}
    (hv : AboveRoots P v) : MvPolynomial.eval v P ≠ 0 :=
  hv v fun _ => le_rfl

/-- Partial-fraction representation of `t ↦ barrier P j (Function.update v i (v i + t))`
for `t ≥ 0` when `P` is real-stable and `AboveRoots P v`. -/
theorem barrier_partial_fraction_coord {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) {v : σ → ℝ} (hv : AboveRoots P v) (i j : σ) :
    ∃ (c₀ c₁ : ℝ) (S : Finset ℝ) (w : ℝ → ℝ),
      0 ≤ c₁ ∧ (∀ r ∈ S, r < 0 ∧ 0 ≤ w r) ∧
      ∀ t : ℝ, 0 ≤ t →
        barrier P j (Function.update v i (v i + t)) =
          c₀ - c₁ * t + ∑ r ∈ S, w r / (t - r) := by
  let fShift (R : MvPolynomial σ ℝ) : Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun k => if k = i then Polynomial.C (v i) + Polynomial.X else Polynomial.C (v k)) R
  have hfShift_eval : ∀ (R : MvPolynomial σ ℝ) (t : ℝ),
      (fShift R).eval t = MvPolynomial.eval (Function.update v i (v i + t)) R := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c => simp [fShift]
    | add p q h1 h2 =>
      simp only [fShift, map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p k h1 =>
      simp only [fShift] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, MvPolynomial.eval_X]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
  have hfShift_map_eval : ∀ (R : MvPolynomial σ ℝ) (z : ℂ),
      ((fShift R).map (algebraMap ℝ ℂ)).eval z =
        MvPolynomial.aeval (fun k => if k = i then (v i : ℂ) + z else (v k : ℂ)) R := by
    intro R z
    induction R using MvPolynomial.induction_on with
    | C c => simp [fShift]
    | add p q h1 h2 =>
      simp only [fShift, map_add, Polynomial.map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p k h1 =>
      simp only [fShift] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.map_mul, Polynomial.eval_mul, h1,
        map_mul, aeval_X]
      by_cases hk : k = i <;> simp [hk]
  set b := fShift P
  set a := fShift (MvPolynomial.pderiv j P)
  have hb0 : b ≠ 0 := by
    intro h0
    have h1 := hfShift_eval P 0
    change b.eval 0 = _ at h1
    rw [h0, Polynomial.eval_zero, add_zero, Function.update_eq_self] at h1
    exact aboveRoots_eval_ne_zero hv h1.symm
  let p_uni : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun k => if k = i then Polynomial.X else Polynomial.C (v k)) P
  have hp_uni_eq : b = p_uni.comp (Polynomial.C (v i) + Polynomial.X) := by
    have hgen : ∀ R : MvPolynomial σ ℝ, fShift R =
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun k => if k = i then Polynomial.X else Polynomial.C (v k)) R).comp
          (Polynomial.C (v i) + Polynomial.X) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp [fShift]
      | add p q h1 h2 =>
        simp only [fShift, map_add, Polynomial.add_comp] at h1 h2 ⊢
        rw [h1, h2]
      | mul_X p k h1 =>
        simp only [fShift, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.mul_comp] at h1 ⊢
        rw [h1]
        by_cases hk : k = i <;> simp [hk]
    exact hgen P
  have hp_uni_ne : p_uni ≠ 0 := by
    intro h0
    apply hb0
    rw [hp_uni_eq, h0, Polynomial.zero_comp]
  have hp_uni_sp : p_uni.Splits := isRealStable_univariate_eval hP v i hp_uni_ne
  have hbsp : b.Splits := by
    rw [hp_uni_eq, add_comm (Polynomial.C (v i)) Polynomial.X]
    exact hp_uni_sp.comp_X_add_C (v i)
  have hQ2_im : ∀ z : ℂ, 0 < z.im →
      ((a.map (algebraMap ℝ ℂ)).eval z / (b.map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := by
    intro z hz
    let g2 : σ → MvPolynomial Bool ℝ := fun k =>
      if k = j then
        (if i = j then C (v i) + X false + X true else C (v j) + X true)
      else if k = i then C (v i) + X false
      else C (v k)
    let Q2 : MvPolynomial Bool ℝ := MvPolynomial.eval₂Hom C g2 P
    have hQ2_eval0 : MvPolynomial.eval (fun _ => 0) Q2 = MvPolynomial.eval v P := by
      have hgen : ∀ R : MvPolynomial σ ℝ,
          MvPolynomial.eval (fun _ => 0) (MvPolynomial.eval₂Hom C g2 R) =
            MvPolynomial.eval v R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q h1 h2 => rw [map_add, map_add, h1, h2, map_add]
        | mul_X p k h1 =>
          rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, h1, map_mul, MvPolynomial.eval_X]
          congr 1
          dsimp [g2]
          by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
            simp [hkj, hki, hij]
      exact hgen P
    have hQ2_ne : Q2 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hQ2_eval0
      exact aboveRoots_eval_ne_zero hv hQ2_eval0.symm
    have hQ2_st : IsRealStable Q2 := by
      let bAff : σ → ℝ := fun k => v k
      let sAff : σ → Finset Bool := fun k =>
        if k = j then (if i = j then {false, true} else {true})
        else if k = i then {false} else ∅
      let aAff : σ → Bool → ℝ := fun _ _ => 1
      have hfg : (fun k => C (bAff k) + ∑ d ∈ sAff k, C (aAff k d) * X d) = g2 := by
        funext k
        by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
          simp [bAff, sAff, aAff, g2, hkj, hki, hij, add_assoc]
      have hQ2_eq : Q2 = MvPolynomial.eval₂Hom C
          (fun k => C (bAff k) + ∑ d ∈ sAff k, C (aAff k d) * X d) P := by
        dsimp [Q2]; rw [hfg]
      rw [hQ2_eq]
      apply isRealStable_comp_nonneg_affine hP (fun _ _ _ => zero_le_one)
      rwa [← hQ2_eq]
    let qz : Polynomial ℂ := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
      (fun d : Bool => if d then Polynomial.X else Polynomial.C z) Q2
    have hqz_eval : ∀ ζ : ℂ, qz.eval ζ =
        MvPolynomial.aeval (fun d : Bool => if d then ζ else z) Q2 := by
      intro ζ
      have hgen : ∀ R : MvPolynomial Bool ℝ,
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
            (fun d : Bool => if d then Polynomial.X else Polynomial.C z) R).eval ζ =
            MvPolynomial.aeval (fun d : Bool => if d then ζ else z) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q h1 h2 =>
          simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
          rw [h1, h2]
        | mul_X p d h1 =>
          rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, aeval_X]
          cases d <;> simp
      exact hgen Q2
    have hqz_deriv : ∀ ζ : ℂ, qz.derivative.eval ζ =
        MvPolynomial.aeval (fun d : Bool => if d then ζ else z)
          (MvPolynomial.pderiv true Q2) := by
      intro ζ
      have hpe : ∀ R' : MvPolynomial Bool ℝ,
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
            (fun d : Bool => if d then Polynomial.X else Polynomial.C z) R').eval ζ =
            MvPolynomial.aeval (fun d : Bool => if d then ζ else z) R' := by
        intro R'
        induction R' using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ =>
          simp only [map_add, Polynomial.eval_add] at hp₁ hp₂ ⊢
          rw [hp₁, hp₂]
        | mul_X p₁ d' hp₁ =>
          rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, hp₁, map_mul, aeval_X]
          cases d' <;> simp
      have hgen : ∀ R : MvPolynomial Bool ℝ,
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
            (fun d : Bool => if d then Polynomial.X else Polynomial.C z) R).derivative.eval ζ =
            MvPolynomial.aeval (fun d : Bool => if d then ζ else z)
              (MvPolynomial.pderiv true R) := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q h1 h2 =>
          simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
          rw [h1, h2]
        | mul_X p d h1 =>
          rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul,
            MvPolynomial.pderiv_mul, Polynomial.eval_add, map_add, Polynomial.eval_mul,
            Polynomial.eval_mul, h1, map_mul, map_mul, aeval_X]
          cases d
          · simp
          · simp only [MvPolynomial.pderiv_X_self, map_one, Polynomial.derivative_X,
              Polynomial.eval_X, Polynomial.eval_one, mul_one, ↓reduceIte, hpe p]
      exact hgen Q2
    have hQ2_zero : ∀ R : MvPolynomial σ ℝ,
        MvPolynomial.aeval (fun d : Bool => if d then (0 : ℂ) else z)
          (MvPolynomial.eval₂Hom C g2 R) =
          MvPolynomial.aeval (fun k => if k = i then (v i : ℂ) + z else (v k : ℂ)) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q h1 h2 => rw [map_add, map_add, map_add, h1, h2]
      | mul_X p k h1 =>
        rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, h1, map_mul, aeval_X]
        congr 1
        dsimp [g2]
        by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
          simp_all
    have hpderiv_Q2 : ∀ R : MvPolynomial σ ℝ,
        MvPolynomial.pderiv true (MvPolynomial.eval₂Hom C g2 R) =
          MvPolynomial.eval₂Hom C g2 (MvPolynomial.pderiv j R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q h1 h2 =>
        rw [map_add, map_add, map_add, h1, h2, map_add]
      | mul_X p k h1 =>
        rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
          map_add, map_mul, map_mul, MvPolynomial.eval₂Hom_X', h1]
        congr 1
        have hpd : MvPolynomial.pderiv true (g2 k) =
            MvPolynomial.eval₂Hom C g2 (MvPolynomial.pderiv j (X k)) := by
          dsimp [g2]
          by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
            simp_all
        rw [hpd]
    have hqz0_eq : qz.eval 0 = (b.map (algebraMap ℝ ℂ)).eval z := by
      rw [hqz_eval 0]
      exact (hQ2_zero P).trans (hfShift_map_eval P z).symm
    have hqzd0_eq : qz.derivative.eval 0 = (a.map (algebraMap ℝ ℂ)).eval z := by
      rw [hqz_deriv 0, show Q2 = MvPolynomial.eval₂Hom C g2 P from rfl, hpderiv_Q2 P]
      exact (hQ2_zero (MvPolynomial.pderiv j P)).trans
        (hfShift_map_eval (MvPolynomial.pderiv j P) z).symm
    have hqz0_ne : qz.eval 0 ≠ 0 := by
      rw [hqz0_eq]
      exact (splits_iff_no_upperHalfPlane_root hb0).mp hbsp z hz
    have hqz_ne : qz ≠ 0 := fun h0 => hqz0_ne (by rw [h0, Polynomial.eval_zero])
    have hqz_no_uhp : ∀ r ∈ qz.roots, r.im ≤ 0 := by
      intro r hr
      by_contra hpos
      push Not at hpos
      have hr0 : qz.eval r = 0 := (Polynomial.mem_roots hqz_ne).mp hr
      rw [hqz_eval r] at hr0
      apply hQ2_st (fun d : Bool => if d then r else z) _ hr0
      intro d
      cases d <;> simpa using ‹_›
    have hqz_sp : qz.Splits := IsAlgClosed.splits qz
    have hlog : qz.derivative.eval 0 / qz.eval 0 =
        (qz.roots.map fun r => (-r)⁻¹).sum := by
      have hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, (0 : ℂ) - r ≠ 0) →
          (s.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval 0 =
          (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval 0 *
            (s.map fun r => (-r)⁻¹).sum := by
        intro s
        induction s using Multiset.induction with
        | empty => simp
        | cons a₁ s ih =>
          intro hne
          have ha₁ : a₁ ≠ 0 := fun h0 => hne a₁ (Multiset.mem_cons_self _ _) (by simp [h0])
          have hs : ∀ r ∈ s, (0 : ℂ) - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
            Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
          rw [ih hs]
          field_simp [ha₁]
          ring
      have hne : ∀ r ∈ qz.roots, (0 : ℂ) - r ≠ 0 := fun r hr h0 => by
        have hr0 : r = 0 := by simpa using h0.symm
        subst hr0
        exact hqz0_ne ((Polynomial.mem_roots hqz_ne).mp hr)
      have h1 : qz.derivative.eval 0 = qz.leadingCoeff *
          (qz.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval 0 := by
        conv_lhs => rw [hqz_sp.eq_prod_roots]
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      have h2 : qz.eval 0 =
          qz.leadingCoeff * (qz.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval 0 := by
        conv_lhs => rw [hqz_sp.eq_prod_roots]
        rw [Polynomial.eval_mul, Polynomial.eval_C]
      rw [h1, hgen qz.roots hne, h2]
      have hlc : qz.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqz_ne
      have hprod_ne : (qz.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval 0 ≠ 0 := by
        intro h0
        rw [h2, h0, mul_zero] at hqz0_ne
        exact hqz0_ne rfl
      field_simp [hlc, hprod_ne]
    rw [← hqz0_eq, ← hqzd0_eq, hlog]
    clear hqz0_eq hqzd0_eq hlog
    have hsum_le : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ qz.roots) →
        ((s.map fun r => (-r)⁻¹).sum).im ≤ 0 := by
      intro s hs
      induction s using Multiset.induction with
      | empty => simp
      | cons a₁ s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have ha_mem := hs a₁ (Multiset.mem_cons_self _ _)
        have ha_im : ((-a₁)⁻¹).im ≤ 0 := by
          rw [Complex.inv_im, Complex.neg_im]
          have hnum : -(-a₁.im) ≤ 0 := by simpa using hqz_no_uhp a₁ ha_mem
          exact div_nonpos_of_nonpos_of_nonneg hnum (Complex.normSq_nonneg _)
        have hs_im := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        linarith
    exact hsum_le qz.roots fun _ hr => hr
  obtain ⟨c₀, c₁, S, w, hc₁, hSw, hrat⟩ := exists_partial_fraction_of_nonpos_im_uhp hb0 hbsp hQ2_im
  refine ⟨c₀, c₁, S, w, hc₁, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrmem, hrw⟩ := hSw r hr
    refine ⟨?_, hrw⟩
    by_contra hge
    push Not at hge
    have hr0 : b.eval r = 0 := (Polynomial.mem_roots hb0).mp hrmem
    rw [hfShift_eval P r] at hr0
    refine hv (Function.update v i (v i + r)) (fun k => ?_) hr0
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; linarith
    · rw [Function.update_of_ne hk]
  · intro t ht
    have htS : t ∉ S := by
      intro htmem
      have hrt : t < 0 := by
        obtain ⟨hrmem, _⟩ := hSw t htmem
        by_contra hge
        push Not at hge
        have ht0 : b.eval t = 0 := (Polynomial.mem_roots hb0).mp hrmem
        rw [hfShift_eval P t] at ht0
        refine hv (Function.update v i (v i + t)) (fun k => ?_) ht0
        by_cases hk : k = i
        · subst hk; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hk]
      linarith
    have hval := hrat t htS
    simpa only [barrier, a, b, hfShift_eval] using hval

/-- Nonnegativity of the barrier `0 ≤ barrier P i v` when `P` is real-stable and
`AboveRoots P v`. -/
theorem barrier_nonneg {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) {v : σ → ℝ} (hv : AboveRoots P v) (i : σ) :
    0 ≤ barrier P i v := by
  classical
  let p : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun k => if k = i then Polynomial.X else Polynomial.C (v k)) P
  have hp_eval : ∀ R : MvPolynomial σ ℝ, ∀ t : ℝ,
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun k => if k = i then Polynomial.X else Polynomial.C (v k)) R).eval t =
        MvPolynomial.eval (Function.update v i t) R := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h1 h2 =>
      simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p₁ k h1 =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, MvPolynomial.eval_X]
      by_cases hk : k = i <;> simp [hk]
  have hp_deriv : ∀ R : MvPolynomial σ ℝ, ∀ t : ℝ,
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun k => if k = i then Polynomial.X else Polynomial.C (v k)) R).derivative.eval t =
        MvPolynomial.eval (Function.update v i t) (MvPolynomial.pderiv i R) := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h1 h2 =>
      simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p₁ k h1 =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
        map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, h1,
        map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hk : k = i
      · subst hk
        rw [hp_eval p₁ t]
        simp [mul_comm]
      · simp [hk]
  have hp_v : p.eval (v i) = MvPolynomial.eval v P := by
    simpa [p] using hp_eval P (v i)
  have hpd_v : p.derivative.eval (v i) = MvPolynomial.eval v (MvPolynomial.pderiv i P) := by
    simpa [p] using hp_deriv P (v i)
  have hp_ne : p.eval (v i) ≠ 0 := by rw [hp_v]; exact aboveRoots_eval_ne_zero hv
  have hp0 : p ≠ 0 := fun h0 => hp_ne (by rw [h0, Polynomial.eval_zero])
  have hp_sp : p.Splits := isRealStable_univariate_eval hP v i hp0
  rw [barrier, ← hp_v, ← hpd_v, deriv_div_eq_sum_inv hp_sp (v i) hp_ne]
  have hsum_nn : ∀ s : Multiset ℝ, (∀ r ∈ s, r ∈ p.roots) →
      0 ≤ (s.map fun r => (v i - r)⁻¹).sum := by
    intro s hs
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      have ha_lt : a < v i := by
        by_contra hle
        push Not at hle
        have ha0 : p.eval a = 0 :=
          (Polynomial.mem_roots hp0).mp (hs a (Multiset.mem_cons_self _ _))
        rw [hp_eval P a] at ha0
        refine hv (Function.update v i a) (fun k => ?_) ha0
        by_cases hk : k = i
        · subst hk; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hk]
      have ha_nn : 0 ≤ (v i - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr ha_lt).le
      exact add_nonneg ha_nn (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
  exact hsum_nn p.roots fun _ hr => hr

/-- Coordinatewise monotonicity (antitonicity) of the barrier `Φ_P^j`. -/
theorem barrier_antitone_coord {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) {v : σ → ℝ} (hv : AboveRoots P v) (i j : σ)
    {u_i : ℝ} (hvu : v i ≤ u_i) :
    barrier P j (Function.update v i u_i) ≤ barrier P j v := by
  obtain ⟨c₀, c₁, S, w, hc₁, hSw, hrat⟩ := barrier_partial_fraction_coord hP hv i j
  have ht0 : 0 ≤ u_i - v i := sub_nonneg.mpr hvu
  have h0 := hrat 0 le_rfl
  have ht := hrat (u_i - v i) ht0
  have hrew1 : v i + (u_i - v i) = u_i := add_sub_cancel _ _
  have hrew0 : Function.update v i (v i + 0) = v := by simp
  rw [hrew1] at ht
  rw [hrew0] at h0
  rw [ht, h0]
  have hlin : c₀ - c₁ * (u_i - v i) ≤ c₀ - c₁ * 0 := by nlinarith
  have hsum : ∑ r ∈ S, w r / ((u_i - v i) - r) ≤ ∑ r ∈ S, w r / (0 - r) := by
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr_neg, hr_w⟩ := hSw r hr
    have hden_pos : 0 < 0 - r := by linarith
    have hden_le : 0 - r ≤ (u_i - v i) - r := by linarith
    exact div_le_div_of_nonneg_left hr_w hden_pos hden_le
  linarith

/-- Global antitonicity of the barrier: `v ≤ u` coordinatewise implies
`barrier P j u ≤ barrier P j v`. -/
theorem barrier_antitone {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : IsRealStable P) {v u : σ → ℝ} (hv : AboveRoots P v)
    (hvu : ∀ k, v k ≤ u k) (j : σ) :
    barrier P j u ≤ barrier P j v := by
  classical
  let V : Finset σ := P.vars ∪ (MvPolynomial.pderiv j P).vars
  let blend (S : Finset σ) (k : σ) : ℝ := if k ∈ S then u k else v k
  have hS : ∀ S : Finset σ, barrier P j (blend S) ≤ barrier P j v := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have : blend ∅ = v := by funext k; simp [blend]
      rw [this]
    | @insert a s has ih =>
      have hvb : ∀ k, v k ≤ blend s k := fun k => by
        dsimp only [blend]
        split_ifs
        · exact hvu k
        · exact le_rfl
      have hbv : AboveRoots P (blend s) := aboveRoots_mono hv hvb
      have hupd : blend (insert a s) = Function.update (blend s) a (u a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [blend]
        · simp [blend, hk]
      have hle_a : blend s a ≤ u a := by simp [blend, has, hvu a]
      rw [hupd]
      exact (barrier_antitone_coord hP hbv a j hle_a).trans ih
  have heq_eval : ∀ R : MvPolynomial σ ℝ, R.vars ⊆ V →
      MvPolynomial.eval u R = MvPolynomial.eval (blend V) R := by
    intro R hRV
    conv_lhs => rw [R.as_sum]
    conv_rhs => rw [R.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hkV : k ∈ V := hRV ((MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨m, hm, hk⟩)
    simp [blend, hkV]
  have heq_b : barrier P j u = barrier P j (blend V) := by
    simp only [barrier]
    rw [heq_eval (MvPolynomial.pderiv j P) Finset.subset_union_right,
      heq_eval P Finset.subset_union_left]
  rw [heq_b]
  exact hS V

private lemma barrier_secant_and_convex
    (c₀ c₁ : ℝ) {S : Finset ℝ} {w : ℝ → ℝ}
    (hc₁ : 0 ≤ c₁) (hSw : ∀ r ∈ S, r < 0 ∧ 0 ≤ w r) :
    let f : ℝ → ℝ := fun t => c₀ - c₁ * t + ∑ r ∈ S, w r / (t - r)
    let df : ℝ → ℝ := fun t => -c₁ - ∑ r ∈ S, w r / (t - r) ^ 2
    let d2f : ℝ → ℝ := fun t => ∑ r ∈ S, 2 * w r / (t - r) ^ 3
    (∀ t, 0 ≤ t → HasDerivAt f (df t) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt df (d2f t) t) ∧
    (∀ t, 0 ≤ t → df t ≤ 0 ∧ 0 ≤ d2f t) ∧
    (∀ δ, 0 < δ → δ * (-df δ) ≤ f 0 - f δ) := by
  intro f df d2f
  have hdf : ∀ t, 0 ≤ t → HasDerivAt f (df t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x => c₀ - c₁ * x) (-c₁) t := by
      have h1 : HasDerivAt (fun x => c₁ * x) (c₁ * 1) t := (hasDerivAt_id t).const_mul c₁
      simpa using (hasDerivAt_const t c₀).fun_sub h1
    have hsum : HasDerivAt (fun x => ∑ r ∈ S, w r / (x - r))
        (-∑ r ∈ S, w r / (t - r) ^ 2) t := by
      have h_each : ∀ r ∈ S, HasDerivAt (fun x => w r / (x - r)) (-(w r / (t - r) ^ 2)) t := by
        intro r hr
        have hr_neg := (hSw r hr).1
        have hne : t - r ≠ 0 := by linarith
        have hsub : HasDerivAt (fun x => x - r) 1 t := (hasDerivAt_id t).sub_const r
        have hinv : HasDerivAt (fun x => (x - r)⁻¹) (-((t - r) ^ 2)⁻¹ * 1) t :=
          (hasDerivAt_inv hne).comp t hsub
        have hmul := hinv.const_mul (w r)
        convert hmul using 1
        · ext x; rw [div_eq_mul_inv]
        · ring
      have htot := HasDerivAt.fun_sum (u := S) fun r hr => h_each r hr
      simpa [Finset.sum_neg_distrib] using htot
    simpa [f, df, sub_eq_add_neg] using hlin.fun_add hsum
  have hd2f : ∀ t, 0 ≤ t → HasDerivAt df (d2f t) t := by
    intro t ht
    have h_each : ∀ r ∈ S,
        HasDerivAt (fun x => w r / (x - r) ^ 2) (-(2 * w r / (t - r) ^ 3)) t := by
      intro r hr
      have hr_neg := (hSw r hr).1
      have hne : t - r ≠ 0 := by linarith
      have hpow : HasDerivAt (fun x => (x - r) ^ 2) (2 * (t - r) ^ 1 * 1) t := by
        simpa using ((hasDerivAt_id t).sub_const r).fun_pow 2
      have hinv : HasDerivAt (fun x => ((x - r) ^ 2)⁻¹)
          (-(((t - r) ^ 2) ^ 2)⁻¹ * (2 * (t - r) ^ 1 * 1)) t :=
        (hasDerivAt_inv (pow_ne_zero 2 hne)).comp t hpow
      have hmul := hinv.const_mul (w r)
      convert hmul using 1
      · ext x; rw [div_eq_mul_inv]
      · field_simp [hne]
    have htot := HasDerivAt.fun_sum (u := S) fun r hr => h_each r hr
    have hsub := (hasDerivAt_const t (-c₁)).fun_sub htot
    simpa [df, d2f, Finset.sum_neg_distrib] using hsub
  have hsign : ∀ t, 0 ≤ t → df t ≤ 0 ∧ 0 ≤ d2f t := by
    intro t ht
    constructor
    · have hsum_nn : 0 ≤ ∑ r ∈ S, w r / (t - r) ^ 2 := by
        apply Finset.sum_nonneg
        intro r hr
        exact div_nonneg (hSw r hr).2 (sq_nonneg _)
      dsimp only [df]
      linarith
    · apply Finset.sum_nonneg
      intro r hr
      have hr_neg := (hSw r hr).1
      have hpos : 0 < t - r := by linarith
      exact div_nonneg (mul_nonneg (by norm_num) (hSw r hr).2) (pow_nonneg hpos.le 3)
  refine ⟨hdf, hd2f, hsign, ?_⟩
  intro δ hδ
  have hcont : ContinuousOn f (Icc 0 δ) := fun t ht =>
    (hdf t ht.1).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 δ, HasDerivAt f (df t) t := fun t ht => hdf t ht.1.le
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df hδ hcont hderiv
  have hmono : df ξ ≤ df δ := by
    dsimp only [df]
    have hsum : ∑ r ∈ S, w r / (δ - r) ^ 2 ≤ ∑ r ∈ S, w r / (ξ - r) ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hr_neg := (hSw r hr).1
      have hpos_ξ : 0 < ξ - r := by linarith [hξ.1]
      have hle_sq : (ξ - r) ^ 2 ≤ (δ - r) ^ 2 := by nlinarith [hξ.1, hξ.2]
      exact div_le_div_of_nonneg_left (hSw r hr).2 (sq_pos_of_pos hpos_ξ) hle_sq
    linarith
  have hmul_le : δ * (-df δ) ≤ δ * (-df ξ) := by nlinarith
  have heq_slope : δ * (-df ξ) = f 0 - f δ := by
    rw [hslope]
    field_simp [hδ.ne']
    ring
  linarith

/-- **Single-step MSS/KLS barrier update lemma**: applying `(1 - c ∂_i²)` (`c ≥ 0`) to a
real-stable polynomial `P` with `AboveRoots P v`, under the step condition
`c * (barrier P i v) ^ 2 < 1` and `2 * c * barrier P i v / (1 - c * (barrier P i v) ^ 2) ≤ δ`,
preserves real-stability, keeps `Function.update v i (v i + δ)` above the roots, and does not
increase any barrier `barrier Q j w ≤ barrier P j v`. -/
theorem barrier_update_one_sub_mul_pderiv2 {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ ℝ} (hP : IsRealStable P) {v : σ → ℝ} (hv : AboveRoots P v)
    (i : σ) {c δ : ℝ} (hc : 0 ≤ c) (hc_lt : c * (barrier P i v) ^ 2 < 1)
    (hδ : 2 * c * barrier P i v / (1 - c * (barrier P i v) ^ 2) ≤ δ) :
    let Q := P - C c * MvPolynomial.pderiv i (MvPolynomial.pderiv i P)
    let w := Function.update v i (v i + δ)
    IsRealStable Q ∧ AboveRoots Q w ∧ ∀ j, barrier Q j w ≤ barrier P j v := by
  intro Q w
  have hQ_st : IsRealStable Q := isRealStable_one_sub_mul_sq_pderiv hP i hc
  have hΦi_nn : 0 ≤ barrier P i v := barrier_nonneg hP hv i
  have hden_pos : 0 < 1 - c * (barrier P i v) ^ 2 := sub_pos.mpr hc_lt
  have hδ_nn : 0 ≤ δ := by
    have hnum_nn : 0 ≤ 2 * c * barrier P i v := by positivity
    exact (div_nonneg hnum_nn hden_pos.le).trans hδ
  have hw_ge_v : ∀ k, v k ≤ w k := fun k => by
    by_cases hk : k = i
    · subst hk; dsimp only [w]; rw [Function.update_self]; linarith
    · dsimp only [w]; rw [Function.update_of_ne hk]
  have h_p2_bound : ∀ u : σ → ℝ, (∀ k, v k ≤ u k) →
      MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) /
        MvPolynomial.eval u P ≤ (barrier P i v) ^ 2 := by
    intro u hu
    have huv : AboveRoots P u := aboveRoots_mono hv hu
    let p : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
      (fun k => if k = i then Polynomial.X else Polynomial.C (u k)) P
    have hp_eval : ∀ R : MvPolynomial σ ℝ, ∀ t : ℝ,
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun k => if k = i then Polynomial.X else Polynomial.C (u k)) R).eval t =
          MvPolynomial.eval (Function.update u i t) R := by
      intro R t
      induction R using MvPolynomial.induction_on with
      | C c' => simp
      | add p₁ p₂ h1 h2 =>
        simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
        rw [h1, h2]
      | mul_X p₁ k h1 =>
        rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul,
          MvPolynomial.eval_X]
        by_cases hk : k = i <;> simp [hk]
    have hp_deriv : ∀ R : MvPolynomial σ ℝ, ∀ t : ℝ,
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun k => if k = i then Polynomial.X else Polynomial.C (u k)) R).derivative.eval t =
          MvPolynomial.eval (Function.update u i t) (MvPolynomial.pderiv i R) := by
      intro R t
      induction R using MvPolynomial.induction_on with
      | C c' => simp
      | add p₁ p₂ h1 h2 =>
        simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
        rw [h1, h2]
      | mul_X p₁ k h1 =>
        rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
          map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, h1,
          map_mul, map_mul, MvPolynomial.eval_X]
        by_cases hk : k = i
        · subst hk; rw [hp_eval p₁ t]; simp [mul_comm]
        · simp [hk]
    have hp_deriv2 : ∀ t : ℝ, p.derivative.derivative.eval t =
        MvPolynomial.eval (Function.update u i t)
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
      intro t
      have hfun : p.derivative = MvPolynomial.eval₂Hom Polynomial.C
          (fun k => if k = i then Polynomial.X else Polynomial.C (u k))
          (MvPolynomial.pderiv i P) := by
        apply Polynomial.funext
        intro s
        rw [hp_deriv P s, hp_eval (MvPolynomial.pderiv i P) s]
      rw [hfun]
      exact hp_deriv (MvPolynomial.pderiv i P) t
    have hpu : p.eval (u i) = MvPolynomial.eval u P := by
      simpa [p] using hp_eval P (u i)
    have hpdu : p.derivative.eval (u i) = MvPolynomial.eval u (MvPolynomial.pderiv i P) := by
      simpa [p] using hp_deriv P (u i)
    have hpdu2 : p.derivative.derivative.eval (u i) =
        MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
      simpa using hp_deriv2 (u i)
    have hpu_ne : p.eval (u i) ≠ 0 := by rw [hpu]; exact aboveRoots_eval_ne_zero huv
    have hp0 : p ≠ 0 := fun h0 => hpu_ne (by rw [h0, Polynomial.eval_zero])
    have hp_sp : p.Splits := isRealStable_univariate_eval hP u i hp0
    have hsum_sq_nn : 0 ≤ (p.roots.map fun r => (u i - r)⁻¹ ^ 2).sum := by
      have : ∀ s : Multiset ℝ, 0 ≤ (s.map fun r => (u i - r)⁻¹ ^ 2).sum := by
        intro s
        induction s using Multiset.induction with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons]
          exact add_nonneg (sq_nonneg _) ih
      exact this p.roots
    have hdiv2 := deriv2_div_eq hp_sp (u i) hpu_ne
    rw [hpu, hpdu, hpdu2] at hdiv2
    change MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) /
        MvPolynomial.eval u P = (barrier P i u) ^ 2 -
          (p.roots.map fun r => (u i - r)⁻¹ ^ 2).sum at hdiv2
    have hanti : barrier P i u ≤ barrier P i v := barrier_antitone hP hv hu i
    have hu_nn : 0 ≤ barrier P i u := barrier_nonneg hP huv i
    have hsq_le : (barrier P i u) ^ 2 ≤ (barrier P i v) ^ 2 := by nlinarith
    linarith
  have hQ_above : AboveRoots Q w := by
    intro u hu
    have hu_ge_v : ∀ k, v k ≤ u k := fun k => (hw_ge_v k).trans (hu k)
    have hPu : MvPolynomial.eval u P ≠ 0 := hv u hu_ge_v
    have hratio := h_p2_bound u hu_ge_v
    have hmul_lt : c * (MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) /
        MvPolynomial.eval u P) < 1 := by
      calc c * (MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) /
            MvPolynomial.eval u P)
          ≤ c * (barrier P i v) ^ 2 := mul_le_mul_of_nonneg_left hratio hc
        _ < 1 := hc_lt
    have hQ_eq : MvPolynomial.eval u Q = MvPolynomial.eval u P *
        (1 - c * (MvPolynomial.eval u (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) /
          MvPolynomial.eval u P)) := by
      dsimp only [Q]
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      field_simp [hPu]
    rw [hQ_eq]
    exact mul_ne_zero hPu (sub_pos.mpr hmul_lt).ne'
  refine ⟨hQ_st, hQ_above, fun j => ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    have hQw : Q = P := by simp [Q]
    rw [hQw]
    exact barrier_antitone_coord hP hv i j (by linarith)
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hw_eq : w = v := by simp [w]
    rw [hw_eq]
    have hΦ_zero : barrier P i v = 0 := by
      have hle0 : 2 * c * barrier P i v / (1 - c * (barrier P i v) ^ 2) ≤ 0 := hδ
      have hmul_le0 : 2 * c * barrier P i v ≤ 0 := by
        rw [div_le_iff₀ hden_pos, zero_mul] at hle0
        exact hle0
      nlinarith
    have hpd_zero : ∀ u : σ → ℝ, (∀ k, v k ≤ u k) →
        MvPolynomial.eval u (MvPolynomial.pderiv i P) = 0 := by
      intro u hu
      have huv : AboveRoots P u := aboveRoots_mono hv hu
      have h0 : 0 ≤ barrier P i u := barrier_nonneg hP huv i
      have h1 : barrier P i u ≤ barrier P i v := barrier_antitone hP hv hu i
      have hb0 : barrier P i u = 0 := by linarith
      dsimp only [barrier] at hb0
      exact (div_eq_zero_iff.mp hb0).resolve_right (aboveRoots_eval_ne_zero huv)
    have hpd_id : MvPolynomial.pderiv i P = 0 :=
      eq_zero_of_eval_eq_zero_box (MvPolynomial.pderiv i P) v hpd_zero
    have hQ_eq : Q = P := by simp [Q, hpd_id]
    rw [hQ_eq]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
  have hwv : AboveRoots P w := aboveRoots_mono hv hw_ge_v
  obtain ⟨c₀, c₁, S, wt, hc₁, hSw, hrat⟩ := barrier_partial_fraction_coord hP hv i j
  obtain ⟨hdf, hd2f, hsign, hsec⟩ := barrier_secant_and_convex c₀ c₁ hc₁ hSw
  let f : ℝ → ℝ := fun t => c₀ - c₁ * t + ∑ r ∈ S, wt r / (t - r)
  let df : ℝ → ℝ := fun t => -c₁ - ∑ r ∈ S, wt r / (t - r) ^ 2
  let d2f : ℝ → ℝ := fun t => ∑ r ∈ S, 2 * wt r / (t - r) ^ 3
  let fShift (R : MvPolynomial σ ℝ) : Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun k => if k = i then Polynomial.C (v i) + Polynomial.X else Polynomial.C (v k)) R
  have hfShift_eval : ∀ (R : MvPolynomial σ ℝ) (t : ℝ),
      (fShift R).eval t = MvPolynomial.eval (Function.update v i (v i + t)) R := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c' => simp [fShift]
    | add p q h1 h2 =>
      simp only [fShift, map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p k h1 =>
      simp only [fShift] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul, MvPolynomial.eval_X]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
  have hfShift_deriv : ∀ (R : MvPolynomial σ ℝ) (t : ℝ),
      (fShift R).derivative.eval t =
        MvPolynomial.eval (Function.update v i (v i + t)) (MvPolynomial.pderiv i R) := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C c' => simp [fShift]
    | add p q h1 h2 =>
      simp only [fShift, map_add, Polynomial.eval_add] at h1 h2 ⊢
      rw [h1, h2]
    | mul_X p k h1 =>
      simp only [fShift] at h1 ⊢
      rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.derivative_mul, MvPolynomial.pderiv_mul,
        map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        h1, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hk : k = i
      · subst hk
        rw [hfShift_eval p t]
        simp [mul_comm]
      · simp [hk]
  have hfShift_deriv2 : ∀ (R : MvPolynomial σ ℝ) (t : ℝ),
      (fShift R).derivative.derivative.eval t =
        MvPolynomial.eval (Function.update v i (v i + t))
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i R)) := by
    intro R t
    have hfun : (fShift R).derivative = fShift (MvPolynomial.pderiv i R) := by
      apply Polynomial.funext
      intro s
      rw [hfShift_deriv R s, hfShift_eval (MvPolynomial.pderiv i R) s]
    rw [hfun]
    exact hfShift_deriv (MvPolynomial.pderiv i R) t
  set B : Polynomial ℝ := fShift P
  set A : Polynomial ℝ := fShift (MvPolynomial.pderiv j P)
  have hB_ne : ∀ t, 0 ≤ t → B.eval t ≠ 0 := by
    intro t ht
    rw [hfShift_eval P t]
    refine hv _ fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; linarith
    · rw [Function.update_of_ne hk]
  let g_rat : ℝ → ℝ := fun t => A.eval t / B.eval t
  let dg_rat : ℝ → ℝ := fun t =>
    (A.derivative.eval t * B.eval t - A.eval t * B.derivative.eval t) / (B.eval t) ^ 2
  let d2g_rat : ℝ → ℝ := fun t =>
    ((A.derivative.derivative.eval t * B.eval t - A.eval t * B.derivative.derivative.eval t) *
        B.eval t - 2 * B.derivative.eval t *
          (A.derivative.eval t * B.eval t - A.eval t * B.derivative.eval t)) / (B.eval t) ^ 3
  have hrat_eq : ∀ t, 0 ≤ t → g_rat t = f t := fun t ht => by
    dsimp only [g_rat, f]
    rw [← hrat t ht]
    simp only [barrier, A, B, hfShift_eval]
  have hdg_deriv : ∀ t, 0 < t → HasDerivAt g_rat (dg_rat t) t := fun t ht =>
    (A.hasDerivAt t).fun_div (B.hasDerivAt t) (hB_ne t ht.le)
  have hdg_eq : ∀ t, 0 < t → dg_rat t = df t := by
    intro t ht
    have hev : g_rat =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => hrat_eq s hs.le
    exact (hdg_deriv t ht).unique ((hdf t ht.le).congr_of_eventuallyEq hev)
  have hd2g_deriv : ∀ t, 0 < t → HasDerivAt dg_rat (d2g_rat t) t := by
    intro t ht
    have hBt_ne := hB_ne t ht.le
    have hnum :
        HasDerivAt (fun x => A.derivative.eval x * B.eval x - A.eval x * B.derivative.eval x)
        ((A.derivative.derivative.eval t * B.eval t + A.derivative.eval t * B.derivative.eval t) -
          (A.derivative.eval t * B.derivative.eval t + A.eval t * B.derivative.derivative.eval t))
        t :=
      ((A.derivative.hasDerivAt t).fun_mul (B.hasDerivAt t)).fun_sub
        ((A.hasDerivAt t).fun_mul (B.derivative.hasDerivAt t))
    have hden : HasDerivAt (fun x => (B.eval x) ^ 2)
        (2 * (B.eval t) ^ 1 * B.derivative.eval t) t := by
      simpa using (B.hasDerivAt t).fun_pow 2
    have hdiv := hnum.fun_div hden (pow_ne_zero 2 hBt_ne)
    convert hdiv using 1
    dsimp only [d2g_rat]
    field_simp [hBt_ne]
    ring
  have hd2g_eq : d2g_rat δ = d2f δ := by
    have hev : dg_rat =ᶠ[𝓝 δ] df :=
      Filter.eventually_of_mem (Ioi_mem_nhds hδ_pos) fun s hs => hdg_eq s hs
    exact (hd2g_deriv δ hδ_pos).unique ((hd2f δ hδ_pos.le).congr_of_eventuallyEq hev)
  have hBw_ne : B.eval δ ≠ 0 := hB_ne δ hδ_pos.le
  have hcross_eq :
      (A.derivative.derivative.eval δ * B.eval δ - A.eval δ * B.derivative.derivative.eval δ) /
        (B.eval δ) ^ 2 = d2f δ + 2 * (B.derivative.eval δ / B.eval δ) * df δ := by
    rw [← hd2g_eq, ← hdg_eq δ hδ_pos]
    dsimp only [dg_rat, d2g_rat]
    field_simp [hBw_ne]
    ring
  have hB_w : B.eval δ = MvPolynomial.eval w P := hfShift_eval P δ
  have hA_w : A.eval δ = MvPolynomial.eval w (MvPolynomial.pderiv j P) :=
    hfShift_eval (MvPolynomial.pderiv j P) δ
  have hB'_w : B.derivative.eval δ = MvPolynomial.eval w (MvPolynomial.pderiv i P) :=
    hfShift_deriv P δ
  have hB''_w : B.derivative.derivative.eval δ =
      MvPolynomial.eval w (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) :=
    hfShift_deriv2 P δ
  have hA''_w : A.derivative.derivative.eval δ =
      MvPolynomial.eval w
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) := by
    rw [hfShift_deriv2 (MvPolynomial.pderiv j P) δ]
    congr 1
    rw [MvPolynomial.pderiv_comm i j, MvPolynomial.pderiv_comm i j]
  have hQ_w : MvPolynomial.eval w Q =
      B.eval δ * (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) := by
    dsimp only [Q]
    simp only [map_sub, map_mul, MvPolynomial.eval_C, hB_w, hB''_w]
    field_simp [hB_w ▸ hBw_ne]
  have hdQ_w : MvPolynomial.eval w (MvPolynomial.pderiv j Q) =
      A.eval δ - c * A.derivative.derivative.eval δ := by
    dsimp only [Q]
    simp only [map_sub, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, hA_w, hA''_w]
  have hfac_pos : 0 < 1 - c * (B.derivative.derivative.eval δ / B.eval δ) := by
    have hratio := h_p2_bound w hw_ge_v
    rw [← hB_w, ← hB''_w] at hratio
    have : c * (B.derivative.derivative.eval δ / B.eval δ) ≤ c * (barrier P i v) ^ 2 :=
      mul_le_mul_of_nonneg_left hratio hc
    linarith
  have hfac_ge : 1 - c * (barrier P i v) ^ 2 ≤
      1 - c * (B.derivative.derivative.eval δ / B.eval δ) := by
    have hratio := h_p2_bound w hw_ge_v
    rw [← hB_w, ← hB''_w] at hratio
    nlinarith
  have hbar_Q : barrier Q j w =
      f δ + c * (-d2f δ + 2 * barrier P i w * (-df δ)) /
        (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) := by
    have h1 : barrier Q j w - barrier P j w =
        -c * ((A.derivative.derivative.eval δ * B.eval δ -
          A.eval δ * B.derivative.derivative.eval δ) /
          (B.eval δ) ^ 2) / (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) := by
      dsimp only [barrier]
      rw [hdQ_w, hQ_w, ← hA_w, ← hB_w]
      set r := B.derivative.derivative.eval δ / B.eval δ
      have hden_fac : 1 - c * r ≠ 0 := hfac_pos.ne'
      have hBr : B.eval δ * r = B.derivative.derivative.eval δ := mul_div_cancel₀ _ hBw_ne
      field_simp [hBw_ne, hden_fac]
      linear_combination (A.eval δ * c) * hBr
    have h2 : barrier P j w = f δ := by
      dsimp only [w, f]
      exact hrat δ hδ_pos.le
    have h3 : B.derivative.eval δ / B.eval δ = barrier P i w := by
      rw [hB'_w, hB_w, barrier]
    rw [hcross_eq, h3] at h1
    have hrew : -c * (d2f δ + 2 * barrier P i w * df δ) /
          (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) =
        c * (-d2f δ + 2 * barrier P i w * (-df δ)) /
          (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) := by ring
    linarith
  have hdf_le0 : df δ ≤ 0 := (hsign δ hδ_pos.le).1
  have hd2f_ge0 : 0 ≤ d2f δ := (hsign δ hδ_pos.le).2
  have hbi_le : barrier P i w ≤ barrier P i v := barrier_antitone_coord hP hv i i (by linarith)
  have hneg_df : 0 ≤ -df δ := neg_nonneg.mpr hdf_le0
  have hnum_le : c * (-d2f δ + 2 * barrier P i w * (-df δ)) ≤
      2 * c * barrier P i v * (-df δ) := by
    have hcd2 : c * (-d2f δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.mpr hd2f_ge0)
    have hcw : c * (2 * barrier P i w * (-df δ)) ≤ c * (2 * barrier P i v * (-df δ)) := by
      gcongr
    linarith
  have hdiv_le : c * (-d2f δ + 2 * barrier P i w * (-df δ)) /
      (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) ≤
      (2 * c * barrier P i v * (-df δ)) / (1 - c * (barrier P i v) ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hnum_le hfac_pos.le
    have h2 : (2 * c * barrier P i v * (-df δ)) /
        (1 - c * (B.derivative.derivative.eval δ / B.eval δ)) ≤
        (2 * c * barrier P i v * (-df δ)) / (1 - c * (barrier P i v) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hfac_ge
    exact h1.trans h2
  have hstep_le : (2 * c * barrier P i v * (-df δ)) / (1 - c * (barrier P i v) ^ 2) ≤
      f 0 - f δ := by
    have hsec0 := hsec δ hδ_pos
    calc (2 * c * barrier P i v * (-df δ)) / (1 - c * (barrier P i v) ^ 2)
        = (2 * c * barrier P i v / (1 - c * (barrier P i v) ^ 2)) * (-df δ) := by ring
      _ ≤ δ * (-df δ) := mul_le_mul_of_nonneg_right hδ hneg_df
      _ ≤ f 0 - f δ := hsec0
  have hf0 : f 0 = barrier P j v := by
    dsimp only [f]
    simpa using (hrat 0 le_rfl).symm
  linarith

/-- Iterated application of second-order operators `∏ (1 - c_k ∂_{i_k}²)`. -/
@[expose] public noncomputable def applySqOp {σ : Type*} (l : List (σ × ℝ))
    (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  l.foldl (fun R p => R - C p.2 * MvPolynomial.pderiv p.1 (MvPolynomial.pderiv p.1 R)) P

theorem applySqOp_nil {σ : Type*} (P : MvPolynomial σ ℝ) :
    applySqOp [] P = P := rfl

theorem applySqOp_cons {σ : Type*} (a : σ × ℝ) (t : List (σ × ℝ)) (P : MvPolynomial σ ℝ) :
    applySqOp (a :: t) P =
      applySqOp t (P - C a.2 * MvPolynomial.pderiv a.1 (MvPolynomial.pderiv a.1 P)) := rfl

/-- Applying `applySqOp` with nonnegative step weights preserves real-stability. -/
theorem isRealStable_applySqOp {σ : Type*} (l : List (σ × ℝ))
    {P : MvPolynomial σ ℝ} (hP : IsRealStable P) (hc : ∀ x ∈ l, 0 ≤ x.2) :
    IsRealStable (applySqOp l P) := by
  induction l generalizing P with
  | nil => exact hP
  | cons a t ih =>
    rw [applySqOp_cons]
    refine ih (isRealStable_one_sub_mul_sq_pderiv hP a.1 (hc a List.mem_cons_self)) ?_
    exact fun x hx => hc x (List.mem_cons_of_mem _ hx)

/-- Shifting coordinates along a list `(i_k, δ_k)` via `Function.update`. -/
@[expose] public def shiftList {σ : Type*} [DecidableEq σ] (l : List (σ × ℝ)) (v : σ → ℝ) : σ → ℝ :=
  l.foldl (fun u p => Function.update u p.1 (u p.1 + p.2)) v

theorem shiftList_nil {σ : Type*} [DecidableEq σ] (v : σ → ℝ) :
    shiftList [] v = v := rfl

theorem shiftList_cons {σ : Type*} [DecidableEq σ] (a : σ × ℝ) (t : List (σ × ℝ)) (v : σ → ℝ) :
    shiftList (a :: t) v = shiftList t (Function.update v a.1 (v a.1 + a.2)) := rfl

/-- Coordinate preservation under `shiftList` for indices outside the list. -/
theorem shiftList_eq_of_notMem {σ : Type*} [DecidableEq σ]
    (l : List (σ × ℝ)) (v : σ → ℝ) {k : σ} (hk : k ∉ l.map Prod.fst) :
    shiftList l v k = v k := by
  induction l generalizing v with
  | nil => exact congrFun (shiftList_nil v) k
  | cons a t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [shiftList_cons, ih (Function.update v a.1 (v a.1 + a.2)) hk.2,
      Function.update_of_ne hk.1]

/-- **Iterated MSS/KLS barrier update lemma**: applying a `Nodup`-variable list of operators
`∏_{(i, c, δ)} (1 - c ∂_i²)` with nonnegative coefficients `c ≥ 0` that satisfy the step
condition at the initial point `v` preserves real-stability and keeps the shifted point above the
roots, with every barrier bounded by its initial value. -/
theorem barrier_update_list {σ : Type*} [DecidableEq σ]
    (l : List (σ × ℝ × ℝ)) (_hnodup : (l.map Prod.fst).Nodup)
    {P : MvPolynomial σ ℝ} (hP : IsRealStable P) {v : σ → ℝ} (hv : AboveRoots P v)
    (hspec : ∀ x ∈ l, 0 ≤ x.2.1 ∧ x.2.1 * (barrier P x.1 v) ^ 2 < 1 ∧
      2 * x.2.1 * barrier P x.1 v / (1 - x.2.1 * (barrier P x.1 v) ^ 2) ≤ x.2.2) :
    let ops := l.map (fun x => (x.1, x.2.1))
    let shifts := l.map (fun x => (x.1, x.2.2))
    let Q := applySqOp ops P
    let w := shiftList shifts v
    IsRealStable Q ∧ AboveRoots Q w ∧ ∀ j, barrier Q j w ≤ barrier P j v := by
  induction l generalizing P v with
  | nil =>
    exact ⟨hP, hv, fun _ => le_rfl⟩
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at _hnodup
    obtain ⟨_ha_notMem, ht_nodup⟩ := _hnodup
    obtain ⟨hc, hc_lt, hδ⟩ := hspec a List.mem_cons_self
    obtain ⟨hQ1_st, hQ1_above, hQ1_bar⟩ :=
      barrier_update_one_sub_mul_pderiv2 hP hv a.1 hc hc_lt hδ
    set Q₁ := P - C a.2.1 * MvPolynomial.pderiv a.1 (MvPolynomial.pderiv a.1 P)
    set v₁ := Function.update v a.1 (v a.1 + a.2.2)
    have hspec_t : ∀ x ∈ t, 0 ≤ x.2.1 ∧ x.2.1 * (barrier Q₁ x.1 v₁) ^ 2 < 1 ∧
        2 * x.2.1 * barrier Q₁ x.1 v₁ / (1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2) ≤ x.2.2 := by
      intro x hx
      obtain ⟨hxc, hxc_lt, hxδ⟩ := hspec x (List.mem_cons_of_mem _ hx)
      have hbx_le : barrier Q₁ x.1 v₁ ≤ barrier P x.1 v := hQ1_bar x.1
      have hbx_nn : 0 ≤ barrier Q₁ x.1 v₁ := barrier_nonneg hQ1_st hQ1_above x.1
      have hsq_le : (barrier Q₁ x.1 v₁) ^ 2 ≤ (barrier P x.1 v) ^ 2 := by nlinarith
      have hlt' : x.2.1 * (barrier Q₁ x.1 v₁) ^ 2 < 1 :=
        (mul_le_mul_of_nonneg_left hsq_le hxc).trans_lt hxc_lt
      have hden_pos₁ : 0 < 1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2 := sub_pos.mpr hlt'
      have hden_pos₀ : 0 < 1 - x.2.1 * (barrier P x.1 v) ^ 2 := sub_pos.mpr hxc_lt
      have hden_le : 1 - x.2.1 * (barrier P x.1 v) ^ 2 ≤ 1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2 := by
        nlinarith
      have hfrac_le : 2 * x.2.1 * barrier Q₁ x.1 v₁ / (1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2) ≤
          2 * x.2.1 * barrier P x.1 v / (1 - x.2.1 * (barrier P x.1 v) ^ 2) := by
        have h1 : 2 * x.2.1 * barrier Q₁ x.1 v₁ / (1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2) ≤
            2 * x.2.1 * barrier P x.1 v / (1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbx_le (by positivity))
            hden_pos₁.le
        have h2 : 2 * x.2.1 * barrier P x.1 v / (1 - x.2.1 * (barrier Q₁ x.1 v₁) ^ 2) ≤
            2 * x.2.1 * barrier P x.1 v / (1 - x.2.1 * (barrier P x.1 v) ^ 2) :=
          div_le_div_of_nonneg_left
            (by have := barrier_nonneg hP hv x.1; positivity) hden_pos₀ hden_le
        exact h1.trans h2
      exact ⟨hxc, hlt', hfrac_le.trans hxδ⟩
    obtain ⟨hQt_st, hQt_above, hQt_bar⟩ := ih ht_nodup hQ1_st hQ1_above hspec_t
    refine ⟨?_, ?_, fun j => ?_⟩
    · simpa [applySqOp, List.foldl_cons] using hQt_st
    · simpa [shiftList, applySqOp, List.foldl_cons] using hQt_above
    · simpa [shiftList, applySqOp, List.foldl_cons] using (hQt_bar j).trans (hQ1_bar j)

end

end CslibFrontier
