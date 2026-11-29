module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.ParityRandomization.Helper
public import CslibFrontier.Foundations.BooleanAnalysis.ParityRandomization.Subspace

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Randomization for Low-Degree `𝔽₂`-Polynomials

For any degree-`d` polynomial `p : BitString n → ZMod 2` and any error parameter `δ ∈ (0, 1 / 2)`,
there exists a subset `R ⊆ Fin n` of size at most `(log₂(2 / δ)) ^ ((27 * max d 1) ^ d)` such that
re-randomizing the coordinates in `R` leaves the conditional acceptance probability
`Pr_{x_R}[p(x) = 1]` within `δ` of the global acceptance probability `Pr_x[p(x) = 1]` on at least
a `1 - δ` fraction of outer assignments `x_{Rᶜ}`.

## Main results

- `parity_randomization_theorem`: quantitative coordinate-subset re-randomization bound for
  low-degree `𝔽₂`-polynomials on the Boolean hypercube.
-/

open scoped BigOperators
open Cslib Cslib.BitString Finset

namespace CslibFrontier.Foundations.BooleanAnalysis

public section

/-- Quantitative parity re-randomization for low-degree `𝔽₂`-polynomials: for every degree-`d`
polynomial `p : BitString n → ZMod 2` and every `δ ∈ (0, 1 / 2)`, there exists `R ⊆ Fin n` of
size `|R| ≤ (log₂(2 / δ)) ^ ((27 * max d 1) ^ d)` such that with probability at least `1 - δ` over
uniform `x`, `|Pr_z[p(R.piecewise z x) = 1] - Pr_y[p(y) = 1]| < δ`. -/
theorem parity_randomization_theorem {n d : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ R : Finset (Fin n),
      (#R : ℝ) ≤ (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) ∧
      ((Finset.univ.filter fun x : BitString n =>
        δ ≤ |(𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
          (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|).card : ℝ) /
        (2 : ℝ) ^ n ≤ δ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, pow_zero, pow_one]
      have hL : 2 < Real.logb 2 (2 / δ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hδ0]; linarith
      linarith
    · have hconst : ∀ x : BitString n, p x = p 0 := by
        intro x
        have hderiv := derivDir_mem_lowDegree x hp
        simp only [↓reduceIte] at hderiv
        have h0 := congrFun hderiv 0
        simp only [derivDir, zero_add, Pi.zero_apply] at h0
        have : p x + p 0 + p 0 = 0 + p 0 := congrArg (· + p 0) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      have hfilt : (Finset.univ.filter fun x : BitString n =>
          δ ≤ |(𝔼 z : BitString n, if p (Finset.piecewise ∅ z x) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le, hconst, expect_const univ_nonempty, sub_self, abs_zero]
        exact hδ0
      rw [hfilt]
      simp [hδ0.le]
  · have hd1 : 1 ≤ d := by omega
    let V : Submodule (ZMod 2) (BitString n → ZMod 2) := Submodule.span (ZMod 2) {p}
    have hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) d :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hVdim : Module.finrank (ZMod 2) V ≤ 1 := by
      by_cases hp0 : p = 0
      · subst hp0
        have hbot : V = ⊥ := by simp [V]
        rw [hbot, finrank_bot]
        exact Nat.zero_le 1
      · exact (finrank_span_singleton hp0).le
    let ε : ℝ := δ ^ 3
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 2 := by
      have : δ ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hδ1 hδ0.le (by norm_num)
      linarith
    obtain ⟨R, hRcard, hRdelta⟩ :=
      subspace_parity_randomization d (le_refl 1) V hVdeg hVdim hε0 hε1
    have hdelta_p : deltaS R (charZ2 p) ≤ δ ^ 3 := hRdelta p (Submodule.subset_span rfl)
    refine ⟨R, ?_, ?_⟩
    · have hL : 2 < Real.logb 2 (2 / δ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hδ0]; linarith
      have hlog_ε : Real.logb 2 (2 / ε) ≤ (Real.logb 2 (2 / δ)) ^ 3 := by
        have h1 : 2 / ε ≤ (2 / δ) ^ 3 := by
          simp only [ε, div_pow]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have h2 : Real.logb 2 (2 / ε) ≤ 3 * Real.logb 2 (2 / δ) := by
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
          rwa [Real.logb_pow] at this
        have h3 : (3 : ℝ) ≤ (Real.logb 2 (2 / δ)) ^ 2 := by nlinarith
        nlinarith
      have h3pow : 3 * (9 * max d 1) ^ d ≤ (27 * max d 1) ^ d := by
        have h1 : 3 ≤ 3 ^ d := by
          calc (3 : ℕ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
        calc
          3 * (9 * max d 1) ^ d ≤ 3 ^ d * (9 * max d 1) ^ d := Nat.mul_le_mul_right _ h1
          _ = (3 * (9 * max d 1)) ^ d := (Nat.mul_pow _ _ _).symm
          _ = (27 * max d 1) ^ d := by ring_nf
      calc
        (#R : ℝ) ≤ ((1 : ℕ) * Real.logb 2 (2 / ε)) ^ ((9 * max d 1) ^ d) := hRcard
        _ = (Real.logb 2 (2 / ε)) ^ ((9 * max d 1) ^ d) := by simp
        _ ≤ ((Real.logb 2 (2 / δ)) ^ 3) ^ ((9 * max d 1) ^ d) := by
              refine pow_le_pow_left₀ ?_ hlog_ε _
              refine Real.logb_nonneg (by norm_num) ?_
              rw [one_le_div hε0]; linarith
        _ = (Real.logb 2 (2 / δ)) ^ (3 * (9 * max d 1) ^ d) := by rw [← pow_mul]
        _ ≤ (Real.logb 2 (2 / δ)) ^ ((27 * max d 1) ^ d) :=
              pow_le_pow_right₀ (by linarith) h3pow
    · have hind : ∀ z : ZMod 2, (if z = 1 then (1 : ℝ) else 0) = (1 - signZ2 z) * (1 / 2) := by
        intro z
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> norm_num [signZ2]
      have hdiff_eq : ∀ x : BitString n,
          (𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
            (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0) =
            -(avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y) / 2 := by
        intro x
        simp_rw [hind, ← expect_mul, expect_sub_distrib, expect_const univ_nonempty]
        rw [avgOn_eq_expect_piecewise]
        simp only [charZ2]
        ring
      have hfilt_eq :
          (Finset.univ.filter fun x : BitString n =>
            δ ≤ |(𝔼 z : BitString n, if p (R.piecewise z x) = 1 then (1 : ℝ) else 0) -
              (𝔼 y : BitString n, if p y = 1 then (1 : ℝ) else 0)|) =
          (Finset.univ.filter fun x : BitString n =>
            2 * δ ≤ |avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y|) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff_eq, abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        constructor <;> intro h <;> linarith
      rw [hfilt_eq]
      have hmarkov := card_filter_avgOn_sub_le_deltaS R (charZ2 p) (c := 2 * δ) (by positivity)
      have h4δ : 0 < (2 * δ) ^ 2 := by positivity
      calc
        (#(Finset.univ.filter fun x : BitString n =>
            2 * δ ≤ |avgOn R (charZ2 p) x - 𝔼 y : BitString n, charZ2 p y|) : ℝ) / (2 : ℝ) ^ n
            ≤ deltaS R (charZ2 p) / (2 * δ) ^ 2 := (le_div_iff₀ h4δ).mpr hmarkov
        _ ≤ δ ^ 3 / (2 * δ) ^ 2 := div_le_div_of_nonneg_right hdelta_p h4δ.le
        _ = δ / 4 := by field_simp [hδ0.ne']; ring
        _ ≤ δ := by linarith

end

end CslibFrontier.Foundations.BooleanAnalysis
