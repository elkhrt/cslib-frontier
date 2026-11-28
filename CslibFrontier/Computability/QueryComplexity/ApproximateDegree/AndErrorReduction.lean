module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Error-Reduced Polynomial Approximation of Conjunctions of Decision Trees

Given `M` Boolean decision trees `T_0, ..., T_{M-1}` each of depth at most `D`, their conjunction
`x ↦ ⋀_j T_j(x)` can be approximated uniformly on `{0, 1}^ι` to pointwise error `(1 / 3)^t` by a
real multilinear polynomial of degree at most `t * (⌊√(2M)⌋ + 1) * D`.

The construction forms the degree-`≤ D` failure-count polynomial
`w(x) = ∑ j, (1 - bitVal (T j).eval x)` and composes it with the `t`-th power of a suitably
rescaled Chebyshev polynomial of the first kind of degree `d = ⌊√(2M)⌋ + 1`.

## Main results

* `Cslib.QueryComplexity.exists_poly_approx_and_of_decisionTrees`: Chebyshev error-reduced
  low-degree polynomial approximation of the conjunction of `M` depth-`≤ D` decision trees.
-/

public section

namespace Cslib.QueryComplexity

open Finset Polynomial Cslib Cslib.BitString

/-- **Chebyshev error-reduced `AND` of decision trees**: for any `M` Boolean decision trees
`T_0, ..., T_{M-1}` of depth at most `D` and any `t ≥ 1`, there exists a real polynomial `p` of
degree at most `t * (⌊√(2M)⌋ + 1) * D` on `{0,1}^ι` such that
`|p(x) - 1_{∀ j, T_j(x) = true}| ≤ (1 / 3)^t` for every `x`. -/
theorem exists_poly_approx_and_of_decisionTrees {ι : Type*}
    {M D t : ℕ} (ht : 1 ≤ t) (T : Fin M → DecisionTree ι Bool) (hD : ∀ j, (T j).depth ≤ D) :
    ∃ p ∈ lowDegree ℝ ι (t * (Nat.sqrt (2 * M) + 1) * D),
      ∀ x : ι → Bool,
        |p x - bitVal ℝ (decide (∀ j : Fin M, (T j).eval x = true))| ≤ (1 / 3 : ℝ) ^ t := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rcases Nat.eq_zero_or_pos M with rfl | hM1
    · refine ⟨1, one_mem_lowDegree _, fun x => ?_⟩
      have hall : ∀ j : Fin 0, (T j).eval x = true := fun j => Fin.elim0 j
      simp [hall, bitVal_true]
    · have hMeq : M = 1 := by omega
      subst hMeq
      have hmem : (fun x => bitVal ℝ ((T 0).eval x)) ∈ lowDegree ℝ ι D :=
        lowDegree_mono (hD 0) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (T 0))
      have hdeg : D ≤ t * (Nat.sqrt (2 * 1) + 1) * D := by
        have h1 : 1 ≤ t * (Nat.sqrt (2 * 1) + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
        exact Nat.le_mul_of_pos_left D h1
      refine ⟨fun x => bitVal ℝ ((T 0).eval x), lowDegree_mono hdeg hmem, fun x => ?_⟩
      have hiff : (∀ j : Fin 1, (T j).eval x = true) ↔ (T 0).eval x = true :=
        ⟨fun h => h 0, fun h j => by rw [Fin.eq_zero j]; exact h⟩
      have hdec : decide (∀ j : Fin 1, (T j).eval x = true) = (T 0).eval x := by
        cases h0 : (T 0).eval x <;> simp [hiff, h0]
      rw [hdec, sub_self, abs_zero]
      positivity
  · set d : ℕ := Nat.sqrt (2 * M) + 1
    have hd_sq : 2 * M ≤ d ^ 2 := by
      rw [sq]
      exact (Nat.lt_succ_sqrt (2 * M)).le
    set N : ℝ := (M : ℝ) - 1
    have hN1 : (1 : ℝ) ≤ N := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hNpos : 0 < N := by linarith
    let L : ℝ[X] := C ((M : ℝ) / N) - C (1 / N) * X
    have hL (u : ℝ) : L.eval u = ((M : ℝ) - u) / N := by
      simp only [L, eval_sub, eval_C, eval_mul, eval_X]; ring
    set τ : ℝ := (Chebyshev.T ℝ d).eval (L.eval 0)
    have hτ : 3 ≤ τ := by
      have h1 := Chebyshev.one_add_sq_mul_le_eval_T d (μ := 1 / N) (by positivity)
      have hL0 : L.eval 0 = 1 + 1 / N := by rw [hL]; field_simp; ring
      have h2 : 2 ≤ (d : ℝ) ^ 2 * (1 / N) := by
        rw [mul_one_div, le_div_iff₀ hNpos]
        have hsq : (2 * M : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd_sq
        linarith
      simp only [τ, hL0]
      linarith
    have hτ_pos : 0 < τ := by linarith
    let Q₀ : ℝ[X] := C τ⁻¹ * (Chebyshev.T ℝ d).comp L
    let P : ℝ[X] := Q₀ ^ t
    have hQ₀_deg : Q₀.natDegree ≤ d := by
      have hLdeg : L.natDegree ≤ 1 :=
        natDegree_sub_le_of_le ((natDegree_C _).le.trans zero_le_one)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      have hTL : ((Chebyshev.T ℝ d).comp L).natDegree ≤ d := by
        refine natDegree_comp_le.trans ?_
        rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
        nlinarith
      exact (natDegree_C_mul_le _ _).trans hTL
    have hP_deg : P.natDegree ≤ t * d :=
      (natDegree_pow_le (p := Q₀) (n := t)).trans (Nat.mul_le_mul_left t hQ₀_deg)
    let w : (ι → Bool) → ℝ := fun x => ∑ j : Fin M, (1 - bitVal ℝ ((T j).eval x))
    have hw_mem : w ∈ lowDegree ℝ ι D := by
      have heq : w = ∑ j : Fin M, (1 - fun x : ι → Bool => bitVal ℝ ((T j).eval x)) := by
        funext x; simp [w]
      rw [heq]
      refine sum_mem_lowDegree Finset.univ fun j _ => one_sub_mem_lowDegree ?_
      exact lowDegree_mono (hD j) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (T j))
    refine ⟨fun x => P.eval (w x), ?_, fun x => ?_⟩
    · exact polynomial_eval_mem_lowDegree hw_mem hP_deg
    · have hQ₀ (u : ℝ) : Q₀.eval u = τ⁻¹ * (Chebyshev.T ℝ d).eval (L.eval u) := by
        simp only [Q₀, eval_mul, eval_C, eval_comp]
      have hP (u : ℝ) : P.eval u = (Q₀.eval u) ^ t := by simp [P]
      dsimp only
      rw [hP]
      by_cases hall : ∀ j : Fin M, (T j).eval x = true
      · have hw0 : w x = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j, bitVal_true]
        rw [decide_eq_true hall, bitVal_true, hw0, hQ₀, inv_mul_cancel₀ hτ_pos.ne', one_pow,
          sub_self, abs_zero]
        positivity
      · rw [decide_eq_false hall, bitVal_false, sub_zero, abs_pow]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hj₀f : (T j₀).eval x = false := Bool.eq_false_iff.mpr hj₀
        have hw_ge1 : (1 : ℝ) ≤ w x := by
          have h1 : (1 - bitVal ℝ ((T j₀).eval x)) ≤ w x :=
            Finset.single_le_sum (f := fun j => 1 - bitVal ℝ ((T j).eval x))
              (fun j _ => by cases (T j).eval x <;> simp [bitVal]) (Finset.mem_univ j₀)
          simpa [hj₀f, bitVal_false] using h1
        have hw_leM : w x ≤ (M : ℝ) := by
          calc w x ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                cases (T j).eval x <;> simp [bitVal]
            _ = (M : ℝ) := by simp
        have hLu : |L.eval (w x)| ≤ 1 := by
          rw [hL, abs_le, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
          constructor <;> linarith
        have hT := Chebyshev.abs_eval_T_real_le_one d hLu
        have hQle : |Q₀.eval (w x)| ≤ 1 / 3 := by
          rw [hQ₀, abs_mul, abs_inv, abs_of_pos hτ_pos]
          refine (mul_le_of_le_one_right (inv_nonneg.mpr hτ_pos.le) hT).trans ?_
          rw [inv_le_comm₀ hτ_pos (by norm_num)]
          norm_num [hτ]
        exact pow_le_pow_left₀ (abs_nonneg _) hQle t

end Cslib.QueryComplexity
