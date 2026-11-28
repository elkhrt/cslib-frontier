module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Chebyshev Bound for Boolean Indicators

This module proves a finite-space pairwise-independent Chebyshev inequality: for `N ≥ 1` pairwise
independent Boolean random variables `X₁, …, X_N` over a finite uniform probability space `Ω` with
common marginal probability `p > 0`, the fraction of outcomes where all `X_i` are `false` is at most
`1 / (p * N)`.

## Main results

* `CslibFrontier.Probability.chebyshev_pairwise_indep_finset`: pairwise-independent zero-hit upper
  bound over a finite uniform probability space.
-/

public section

namespace CslibFrontier.Probability

open Finset
open scoped BigOperators

/-- **Pairwise-independent Chebyshev inequality** over a finite uniform probability space `Ω`: if
`X₁, …, X_N : Ω → Bool` are pairwise independent `{0, 1}`-valued random variables with common
marginal `Pr[X_i = true] = p > 0`, then `Pr[∀ i, X_i = false] ≤ 1 / (p * N)`. -/
theorem chebyshev_pairwise_indep_finset {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → Bool) {p : ℝ} (hp : 0 < p)
    (hmarg : ∀ i : Fin N, (#{ω : Ω | X i ω = true} : ℝ) / Fintype.card Ω = p)
    (hpair : ∀ i j : Fin N, i ≠ j →
      (#{ω : Ω | X i ω = true ∧ X j ω = true} : ℝ) / Fintype.card Ω = p * p) :
    (#{ω : Ω | ∀ i : Fin N, X i ω = false} : ℝ) / Fintype.card Ω ≤ 1 / (p * N) := by
  classical
  have hM : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpM : ∀ i : Fin N, (#{ω : Ω | X i ω = true} : ℝ) = p * Fintype.card Ω := fun i => by
    have h := hmarg i
    field_simp [hM.ne'] at h
    linarith
  have hppM : ∀ i j : Fin N, i ≠ j →
      (#{ω : Ω | X i ω = true ∧ X j ω = true} : ℝ) = p * p * Fintype.card Ω := fun i j hij => by
    have h := hpair i j hij
    field_simp [hM.ne'] at h
    linarith
  let S : Ω → ℝ := fun ω => ∑ i : Fin N, if X i ω = true then (1 : ℝ) else 0
  have hsumS : ∑ ω : Ω, S ω = (N : ℝ) * p * Fintype.card Ω := by
    simp only [S]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N,
        (∑ ω : Ω, if X i ω = true then (1 : ℝ) else 0) = p * Fintype.card Ω := fun i => by
      rw [Finset.sum_boole]
      exact hpM i
    simp [hinner, mul_assoc]
  have hsumSsq : ∑ ω : Ω, (S ω) ^ 2 =
      ((N : ℝ) * p + (N : ℝ) * ((N : ℝ) - 1) * (p * p)) * Fintype.card Ω := by
    have hsq : ∀ ω : Ω, (S ω) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, if X i ω = true ∧ X j ω = true then (1 : ℝ) else 0 := by
      intro ω
      simp only [S, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : X i ω = true <;> by_cases hj : X j ω = true <;> simp [hi, hj]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin N,
        (∑ ω : Ω, ∑ j : Fin N, if X i ω = true ∧ X j ω = true then (1 : ℝ) else 0) =
          p * Fintype.card Ω + ((N : ℝ) - 1) * (p * p * Fintype.card Ω) := by
      intro i
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (∑ ω : Ω, if X i ω = true ∧ X i ω = true then (1 : ℝ) else 0) =
          p * Fintype.card Ω := by
        simp only [and_self, Finset.sum_boole]
        exact hpM i
      have hoff : (∑ j ∈ Finset.univ.erase i,
            ∑ ω : Ω, if X i ω = true ∧ X j ω = true then (1 : ℝ) else 0) =
          ((N : ℝ) - 1) * (p * p * Fintype.card Ω) := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            (∑ ω : Ω, if X i ω = true ∧ X j ω = true then (1 : ℝ) else 0) =
              p * p * Fintype.card Ω := fun j hj => by
          rw [Finset.sum_boole]
          exact hppM i j (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
          Nat.cast_one]
      rw [hdiag, hoff]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar : ∑ ω : Ω, (S ω - (N : ℝ) * p) ^ 2 ≤ (N : ℝ) * p * Fintype.card Ω := by
    have hexp : ∑ ω : Ω, (S ω - (N : ℝ) * p) ^ 2 =
        (∑ ω : Ω, (S ω) ^ 2) - 2 * ((N : ℝ) * p) * (∑ ω : Ω, S ω) +
          ((N : ℝ) * p) ^ 2 * Fintype.card Ω := by
      have h1 : ∀ ω : Ω, (S ω - (N : ℝ) * p) ^ 2 =
          (S ω) ^ 2 - 2 * ((N : ℝ) * p) * S ω + ((N : ℝ) * p) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hexp, hsumSsq, hsumS]
    have hnonneg : (0 : ℝ) ≤ (N : ℝ) * p ^ 2 * Fintype.card Ω := by positivity
    nlinarith
  have hzero_le : (#{ω : Ω | ∀ i : Fin N, X i ω = false} : ℝ) * ((N : ℝ) * p) ^ 2 ≤
      ∑ ω : Ω, (S ω - (N : ℝ) * p) ^ 2 := by
    calc (#{ω : Ω | ∀ i : Fin N, X i ω = false} : ℝ) * ((N : ℝ) * p) ^ 2
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => ∀ i : Fin N, X i ω = false),
            ((N : ℝ) * p) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ∀ i : Fin N, X i ω = false),
            (S ω - (N : ℝ) * p) ^ 2 := by
          refine Finset.sum_congr rfl fun ω hω => ?_
          have hfalse : ∀ i : Fin N, X i ω = false := (Finset.mem_filter.1 hω).2
          have hS0 : S ω = 0 := by
            simp only [S]
            exact Finset.sum_eq_zero fun i _ => by simp [hfalse i]
          rw [hS0]
          ring
      _ ≤ ∑ ω : Ω, (S ω - (N : ℝ) * p) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcomb : (#{ω : Ω | ∀ i : Fin N, X i ω = false} : ℝ) * ((N : ℝ) * p) ^ 2 ≤
      (N : ℝ) * p * Fintype.card Ω := hzero_le.trans hvar
  have hpN : (0 : ℝ) < p * N := mul_pos hp hNpos
  rw [div_le_div_iff₀ hM hpN]
  nlinarith

end CslibFrontier.Probability
