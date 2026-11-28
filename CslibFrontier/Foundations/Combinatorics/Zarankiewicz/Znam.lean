module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Znám's Bipartite Zarankiewicz Bound and Dense Bipartite Ramsey Corollary

This module establishes Znám's upper bound on the maximum number of edges in a balanced
`K_{t, t}`-free bipartite graph on `n` vertices per part, together with the logarithmic complete
bipartite subgraph corollary for dense bipartite graphs.

## Main results

* `CslibFrontier.Foundations.Combinatorics.Zarankiewicz.znam_bipartite_bound`: any `K_{t, t}`-free
  subset `S ⊆ Fin n × Fin n` (`2 ≤ t ≤ n`) satisfies
  `|S| ≤ (t - 1) ^ (1 / t) * n ^ (2 - 1 / t) + ((t - 1) / 2) * n`.
* `CslibFrontier.Foundations.Combinatorics.Zarankiewicz.bipartite_ramsey_bound`: every bipartite
  graph on `Fin n × Fin n` (`n ≥ 2`) with at least `δ * n ^ 2` edges (`0 < δ ≤ 1`) contains a
  complete bipartite subgraph `I ×ˢ J` with `|I|, |J| ≥ ε(δ) * log₂ n`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Zarankiewicz

open Finset
open scoped BigOperators

/-- Product of two nonnegative, monotone, convex functions on `ℝ` is convex. -/
private theorem convexOn_mul_of_monotone {f g : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x * g x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hf := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hg := hg_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hf hg ⊢
  have hprod : f (a * x + b * y) * g (a * x + b * y) ≤
      (a * f x + b * f y) * (a * g x + b * g y) :=
    mul_le_mul hf hg (hg0 _) (by have := hf0 x; have := hf0 y; positivity)
  have hcheb : 0 ≤ (f x - f y) * (g x - g y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono hxy))
        (sub_nonpos.mpr (hg_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono hyx)) (sub_nonneg.mpr (hg_mono hyx))
  have hdiff : a * (f x * g x) + b * (f y * g y) - (a * f x + b * f y) * (a * g x + b * g y) =
      a * b * ((f x - f y) * (g x - g y)) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) hcheb]

/-- The truncated falling factorial `x ↦ ∏ j ∈ range t, max (x - j) 0` is convex on `ℝ`. -/
private theorem convexOn_truncFalling (t : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0) := by
  induction t with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty] using convexOn_const (1 : ℝ) convex_univ
  | succ t ih =>
    have hEq : (fun x : ℝ ↦ ∏ j ∈ Finset.range (t + 1), max (x - (j : ℝ)) 0) =
        fun x ↦ (∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0) * max (x - (t : ℝ)) 0 := by
      funext x; rw [Finset.prod_range_succ]
    rw [hEq]
    refine convexOn_mul_of_monotone (fun x ↦ Finset.prod_nonneg fun j _ ↦ le_max_right _ _)
      (fun x ↦ le_max_right _ _)
      (fun x y hxy ↦ by gcongr)
      (fun x y hxy ↦ max_le_max_right 0 (by linarith))
      ih ?_
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a * x + b * y - (t : ℝ) = a * (x - (t : ℝ)) + b * (y - (t : ℝ)) := by
      have : a * (t : ℝ) + b * (t : ℝ) = (t : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
    rw [hlin]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- On natural numbers `m : ℕ`, the truncated falling factorial equals `t! * m.choose t`. -/
private theorem truncFalling_nat (t m : ℕ) :
    ∏ j ∈ Finset.range t, max ((m : ℝ) - (j : ℝ)) 0 = (t.factorial : ℝ) * (m.choose t : ℝ) := by
  by_cases hmt : m < t
  · rw [Nat.choose_eq_zero_of_lt hmt, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hmt) (by simp)
  · push Not at hmt
    have hprod : ∏ j ∈ Finset.range t, max ((m : ℝ) - (j : ℝ)) 0 =
        ∏ j ∈ Finset.range t, ((m - j : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hj_le : j ≤ m := by omega
      rw [Nat.cast_sub hj_le, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj_le))]
    rw [hprod, ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- **Znám's bipartite Zarankiewicz bound**: a bipartite graph over `Fin n × Fin n` without a
complete `t × t` bipartite subgraph (`2 ≤ t ≤ n`) has at most
`(t - 1) ^ (1 / t) * n ^ (2 - 1 / t) + ((t - 1) / 2) * n` edges. -/
theorem znam_bipartite_bound {n t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n)
    (S : Finset (Fin n × Fin n))
    (hS : ∀ I J : Finset (Fin n), #I = t → #J = t → ¬ I ×ˢ J ⊆ S) :
    (#S : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) +
        ((t : ℝ) - 1) / 2 * (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  -- Double count `(I, b)` with `#I = t` and `I × {b} ⊆ S`.
  let col : Fin n → Finset (Fin n) := fun b ↦ Finset.univ.filter fun a ↦ (a, b) ∈ S
  have hsum_deg : ∑ b : Fin n, #(col b) = #S := by
    simp only [col, Finset.card_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp
  have hfew : ∀ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      #(Finset.univ.filter fun b : Fin n ↦ I ⊆ col b) ≤ t - 1 := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    by_contra hlt
    push Not at hlt
    obtain ⟨J, hJ, hJcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun b : Fin n ↦ I ⊆ col b) (n := t) (by omega)
    refine hS I J hI.2 hJcard fun p hp ↦ ?_
    rw [Finset.mem_product] at hp
    have := (Finset.mem_filter.mp (hJ hp.2)).2 hp.1
    simpa [col] using this
  have hdouble : ∑ b : Fin n, (#(col b)).choose t ≤ (t - 1) * n.choose t := by
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.powersetCard t (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n))) (r := fun I b ↦ I ⊆ col b)
    calc ∑ b : Fin n, (#(col b)).choose t
        = ∑ b : Fin n, #((Finset.powersetCard t (Finset.univ : Finset (Fin n))).bipartiteBelow
            (fun I b ↦ I ⊆ col b) b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.card_powersetCard, Finset.bipartiteBelow]
          congr 1; ext I
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          tauto
      _ = ∑ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            #((Finset.univ : Finset (Fin n)).bipartiteAbove (fun I b ↦ I ⊆ col b) I) := key.symm
      _ ≤ ∑ _I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)), (t - 1) :=
          Finset.sum_le_sum hfew
      _ = (t - 1) * n.choose t := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_comm]
  -- Apply Jensen to `f(x) = ∏_{j<t} max(x - j, 0)`.
  let f : ℝ → ℝ := fun x ↦ ∏ j ∈ Finset.range t, max (x - (j : ℝ)) 0
  let y : ℝ := (#S : ℝ) / (n : ℝ)
  have hf_y_le : f y ≤ ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
      (n : ℝ) ^ (t - 1) := by
    have hjensen := (convexOn_truncFalling t).map_sum_le
      (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ ↦ ((n : ℝ)⁻¹)) (p := fun b ↦ (#(col b) : ℝ))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have havg : (n : ℝ)⁻¹ * ∑ b : Fin n, (#(col b) : ℝ) = y := by
      dsimp only [y]
      rw [← Nat.cast_sum, hsum_deg, div_eq_inv_mul]
    rw [havg] at hjensen
    have hsum_f : ∑ b : Fin n, f (#(col b) : ℝ) ≤
        ((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by
      have h1 : ∑ b : Fin n, f (#(col b) : ℝ) =
          (t.factorial : ℝ) * (∑ b : Fin n, ((#(col b)).choose t : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ truncFalling_nat t (#(col b))
      have h2 : (∑ b : Fin n, ((#(col b)).choose t : ℝ)) ≤
          ((t : ℝ) - 1) * (n.choose t : ℝ) := by
        have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
        rw [← Nat.cast_sum, ← hcast, ← Nat.cast_mul]
        exact_mod_cast hdouble
      have h3 : (t.factorial : ℝ) * (n.choose t : ℝ) =
          ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by
        rw [← truncFalling_nat t n]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n := by have := Finset.mem_range.mp hj; omega
        rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast hj_le))]
      calc ∑ b : Fin n, f (#(col b) : ℝ)
          = (t.factorial : ℝ) * (∑ b : Fin n, ((#(col b)).choose t : ℝ)) := h1
        _ ≤ (t.factorial : ℝ) * (((t : ℝ) - 1) * (n.choose t : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((t : ℝ) - 1) * ((t.factorial : ℝ) * (n.choose t : ℝ)) := by ring
        _ = ((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by rw [h3]
    have hprod_scale : (n : ℝ)⁻¹ * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) =
        (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) * (n : ℝ) ^ (t - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hnt : (n : ℝ) ^ t = (n : ℝ) * (n : ℝ) ^ (t - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
      rw [hnt]
      field_simp
    calc f y ≤ (n : ℝ)⁻¹ * ∑ b : Fin n, f (#(col b) : ℝ) := hjensen
      _ ≤ (n : ℝ)⁻¹ * (((t : ℝ) - 1) * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = ((t : ℝ) - 1) * ((n : ℝ)⁻¹ * ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ))) := by ring
      _ = ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
            (n : ℝ) ^ (t - 1) := by rw [hprod_scale]; ring
  -- Now prove `y ≤ a + (t - 1) / 2` by contradiction.
  let a : ℝ := ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_pow_t : a ^ t = ((t : ℝ) - 1) * (n : ℝ) ^ (t - 1) := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast _ t, ← Real.rpow_natCast _ t,
      ← Real.rpow_mul ht1_pos.le, ← Real.rpow_mul hn_pos.le]
    have h1 : (1 : ℝ) / (t : ℝ) * (t : ℝ) = 1 := by field_simp
    have h2 : (1 - (1 : ℝ) / (t : ℝ)) * (t : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      field_simp
    rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
  suffices hy_le : y ≤ a + ((t : ℝ) - 1) / 2 by
    have hmul := mul_le_mul_of_nonneg_right hy_le hn_pos.le
    have hy_mul : y * (n : ℝ) = (#S : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
    rw [hy_mul, add_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    dsimp only [a]
    rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']
    congr 2; ring
  by_contra hgt
  push Not at hgt
  -- Key inequalities: `t - 1 ≤ a` and `(t - 1) * n ≤ a ^ 2`.
  have htn_sub : (t : ℝ) - 1 ≤ (n : ℝ) := by
    have : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast htn
    linarith
  have ha_ge_s : (t : ℝ) - 1 ≤ a := by
    have hpow : ((t : ℝ) - 1) ^ t ≤ a ^ t := by
      rw [ha_pow_t]
      calc ((t : ℝ) - 1) ^ t = ((t : ℝ) - 1) * ((t : ℝ) - 1) ^ (t - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
        _ ≤ ((t : ℝ) - 1) * (n : ℝ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht1_pos.le htn_sub _) ht1_pos.le
    exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) ha_pos.le hpow
  have ha_sq_ge : ((t : ℝ) - 1) * (n : ℝ) ≤ a ^ 2 := by
    have hpow : (((t : ℝ) - 1) * (n : ℝ)) ^ t ≤ (a ^ 2) ^ t := by
      rw [mul_pow, ← pow_mul, mul_comm 2 t, pow_mul, ha_pow_t, mul_pow, ← pow_mul]
      have h1 : ((t : ℝ) - 1) ^ t = ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 1) ^ (t - 2) := by
        rw [← pow_add, show 2 + (t - 2) = t by omega]
      have h2 : (n : ℝ) ^ ((t - 1) * 2) = (n : ℝ) ^ t * (n : ℝ) ^ (t - 2) := by
        rw [← pow_add, show t + (t - 2) = (t - 1) * 2 by omega]
      rw [h1, h2]
      calc ((t : ℝ) - 1) ^ 2 * ((t : ℝ) - 1) ^ (t - 2) * (n : ℝ) ^ t
          = ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ t * ((t : ℝ) - 1) ^ (t - 2) := by ring
        _ ≤ ((t : ℝ) - 1) ^ 2 * (n : ℝ) ^ t * (n : ℝ) ^ (t - 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht1_pos.le htn_sub _) (by positivity)
        _ = ((t : ℝ) - 1) ^ 2 * ((n : ℝ) ^ t * (n : ℝ) ^ (t - 2)) := by ring
    exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) (by positivity) hpow
  -- Strictly lower-bound `f y` by `∏_{j<t} (a + (t-1)/2 - j) = a^t * P_L`.
  let s : ℝ := (t : ℝ) - 1
  let PL : ℝ := ∏ j ∈ Finset.range t, (1 + (s / 2 - (j : ℝ)) / a)
  let PR : ℝ := ∏ j ∈ Finset.range t, (1 - (j : ℝ) / (n : ℝ))
  have hterm_pos (j : ℕ) (hj : j ∈ Finset.range t) : 0 < a + s / 2 - (j : ℝ) := by
    have hj_le : (j : ℝ) ≤ s := by
      have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
      have hcast : ((t - 1 : ℕ) : ℝ) = s := by
        dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
      rw [← hcast]; exact_mod_cast this
    linarith [ha_ge_s, ht1_pos]
  have hfy_gt : a ^ t * PL < f y := by
    have hprod_lt : ∏ j ∈ Finset.range t, (a + s / 2 - (j : ℝ)) <
        ∏ j ∈ Finset.range t, max (y - (j : ℝ)) 0 := by
      have hgen (U : Finset ℕ) (hU : U.Nonempty)
          (hpos : ∀ j ∈ U, 0 < a + s / 2 - (j : ℝ))
          (hlt : ∀ j ∈ U, a + s / 2 - (j : ℝ) < max (y - (j : ℝ)) 0) :
          ∏ j ∈ U, (a + s / 2 - (j : ℝ)) < ∏ j ∈ U, max (y - (j : ℝ)) 0 := by
        induction hU using Finset.Nonempty.cons_induction with
        | singleton j => simpa using hlt j (Finset.mem_singleton_self j)
        | cons j U hj hU ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_lt_mul'' (hlt j (Finset.mem_cons_self j U))
            (ih (fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))
              (fun x hx ↦ hlt x (Finset.mem_cons_of_mem hx)))
            (hpos j (Finset.mem_cons_self j U)).le
            (Finset.prod_nonneg fun x hx ↦ (hpos x (Finset.mem_cons_of_mem hx)).le)
      exact hgen (Finset.range t) (Finset.nonempty_range_iff.mpr (by omega)) hterm_pos
        fun j _ ↦ lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine lt_of_eq_of_lt ?_ hprod_lt
    dsimp only [PL]
    rw [show a ^ t = ∏ _j ∈ Finset.range t, a by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp
    ring
  have hPR_le_PL : PR ≤ PL := by
    have hPL_nonneg : 0 ≤ PL := Finset.prod_nonneg fun j hj ↦ by
      have hp := hterm_pos j hj
      have : 1 + (s / 2 - (j : ℝ)) / a = (a + s / 2 - (j : ℝ)) / a := by field_simp; ring
      rw [this]; positivity
    have hPR_nonneg : 0 ≤ PR := Finset.prod_nonneg fun j hj ↦ by
      have : (j : ℝ) ≤ (n : ℝ) := by
        have := Finset.mem_range.mp hj; exact_mod_cast (by omega : j ≤ n)
      rw [sub_nonneg, div_le_one hn_pos]; exact this
    -- Square both `PR` and `PL` by multiplying with the reversed product `j ↦ t - 1 - j`.
    have hPL_sq : PL ^ 2 = ∏ j ∈ Finset.range t, (1 - ((s / 2 - (j : ℝ)) / a) ^ 2) := by
      rw [sq]
      have hrev : PL = ∏ j ∈ Finset.range t, (1 - (s / 2 - (j : ℝ)) / a) := by
        dsimp only [PL]
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
        have hcast : ((t - 1 - j : ℕ) : ℝ) = s - (j : ℝ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hcast]
        ring
      conv_lhs => arg 2; rw [hrev]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hPR_sq : PR ^ 2 =
        ∏ j ∈ Finset.range t, ((1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ))) := by
      rw [sq]
      have hrev : PR = ∏ j ∈ Finset.range t, (1 - (s - (j : ℝ)) / (n : ℝ)) := by
        dsimp only [PR]
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
        have hcast : ((t - 1 - j : ℕ) : ℝ) = s - (j : ℝ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hcast]
      conv_lhs => arg 2; rw [hrev]
      rw [← Finset.prod_mul_distrib]
    have hsq_le : PR ^ 2 ≤ PL ^ 2 := by
      have hpt_nonneg (j : ℕ) (hj : j ∈ Finset.range t) :
          0 ≤ (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) := by
        have hj_le : (j : ℝ) ≤ s := by
          have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
          have hcast : ((t - 1 : ℕ) : ℝ) = s := by
            dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
          rw [← hcast]; exact_mod_cast this
        have h1 : 0 ≤ 1 - (j : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; linarith
        have h2 : 0 ≤ 1 - (s - (j : ℝ)) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; linarith
        exact mul_nonneg h1 h2
      have hpt_le (j : ℕ) (hj : j ∈ Finset.range t) :
          (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) ≤
            1 - ((s / 2 - (j : ℝ)) / a) ^ 2 := by
        -- Key identity:
        -- `(s/2 - j)^2 / a^2 + j*(s - j) / n^2 ≤ (s^2 / 4) / (s * n) = s / (4 n) ≤ s / n`.
        have hj_le : (j : ℝ) ≤ s := by
          have : j ≤ t - 1 := by have := Finset.mem_range.mp hj; omega
          have hcast : ((t - 1 : ℕ) : ℝ) = s := by
            dsimp only [s]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ t)
          rw [← hcast]; exact_mod_cast this
        have hsn_pos : 0 < s * (n : ℝ) := mul_pos ht1_pos hn_pos
        have hnsq_ge : s * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hterm1 : ((s / 2 - (j : ℝ)) / a) ^ 2 ≤ (s / 2 - (j : ℝ)) ^ 2 / (s * (n : ℝ)) := by
          rw [div_pow]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hsn_pos ha_sq_ge
        have hterm2 : (j : ℝ) * (s - (j : ℝ)) / (n : ℝ) ^ 2 ≤
            (j : ℝ) * (s - (j : ℝ)) / (s * (n : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg j) (by linarith)) hsn_pos hnsq_ge
        have hsum_id : (s / 2 - (j : ℝ)) ^ 2 / (s * (n : ℝ)) +
            (j : ℝ) * (s - (j : ℝ)) / (s * (n : ℝ)) = s / (4 * (n : ℝ)) := by
          rw [← add_div]
          have hnum : (s / 2 - (j : ℝ)) ^ 2 + (j : ℝ) * (s - (j : ℝ)) = s ^ 2 / 4 := by ring
          rw [hnum]
          field_simp
        have hsn4 : s / (4 * (n : ℝ)) ≤ s / (n : ℝ) := by
          have : 0 ≤ s / (n : ℝ) := div_nonneg ht1_pos.le hn_pos.le
          have h4 : s / (4 * (n : ℝ)) = (s / (n : ℝ)) / 4 := by ring
          linarith
        have hexpand : (1 - (j : ℝ) / (n : ℝ)) * (1 - (s - (j : ℝ)) / (n : ℝ)) =
            1 - s / (n : ℝ) + (j : ℝ) * (s - (j : ℝ)) / (n : ℝ) ^ 2 := by
          field_simp; ring
        linarith
      rw [hPR_sq, hPL_sq]
      gcongr with j hj
      · intro j hj
        exact hpt_nonneg j hj
      · exact hpt_le j hj
    nlinarith [hPL_nonneg, hPR_nonneg]
  have hPR_eq : a ^ t * PR =
      ((t : ℝ) - 1) * (∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ)) *
        (n : ℝ) ^ (t - 1) := by
    rw [ha_pow_t]
    have hprod_eq : PR = ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) / (n : ℝ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp
    rw [hprod_eq]; ring
  have hle_final : a ^ t * PR ≤ a ^ t * PL :=
    mul_le_mul_of_nonneg_left hPR_le_PL (by positivity)
  linarith

/-- **Bipartite Ramsey / dense complete-bipartite subgraph bound**: for any `0 < δ ≤ 1`,
there exists `ε > 0` depending only on `δ` such that every bipartite graph over `Fin n × Fin n`
(`n ≥ 2`) with at least `δ * n ^ 2` edges contains a complete bipartite subgraph `I ×ˢ J` with
`|I|, |J| ≥ ε * log₂ n`. -/
theorem bipartite_ramsey_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ S : Finset (Fin n × Fin n),
        δ * (n : ℝ) ^ 2 ≤ (#S : ℝ) →
        ∃ I J : Finset (Fin n),
          ε * Real.logb 2 (n : ℝ) ≤ (I.card : ℝ) ∧
          ε * Real.logb 2 (n : ℝ) ≤ (J.card : ℝ) ∧
          I ×ˢ J ⊆ S := by
  have hlog_4d_ge : 2 ≤ Real.logb 2 (4 / δ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 4 / δ := by
      rw [le_div_iff₀ hδ0]; norm_num; linarith
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_two_pow]; norm_num
      _ ≤ Real.logb 2 (4 / δ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
  let ε : ℝ := min (1 / 4) (min (δ / 2) (1 / (2 * (Real.logb 2 (4 / δ) + 2))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    have : 0 < Real.logb 2 (4 / δ) + 2 := by linarith
    positivity
  refine ⟨ε, hε_pos, fun {n} hn2 S hS ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc (1 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (1 : ℕ)) := by rw [Real.logb_two_pow]; norm_num
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
  have hlogn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)
    calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hn_pos h1
      _ = (n : ℝ) := Real.logb_two_pow n
  let t : ℕ := Nat.ceil (ε * Real.logb 2 (n : ℝ))
  by_cases ht2 : t < 2
  · -- When `⌈ε log₂ n⌉ ≤ 1`, any single edge `(a, b) ∈ S` yields a `1 × 1` rectangle.
    have hS_pos : 0 < #S := by
      have : (0 : ℝ) < (#S : ℝ) := lt_of_lt_of_le (by positivity) hS
      exact_mod_cast this
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hS_pos
    refine ⟨{a}, {b}, ?_, ?_, ?_⟩
    · have h1 : ε * Real.logb 2 (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    · have h1 : ε * Real.logb 2 (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
      simp only [Finset.card_singleton, Nat.cast_one]; linarith
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rcases p with ⟨x, y⟩
      obtain ⟨rfl, rfl⟩ := hp
      exact hab
  · push Not at ht2
    -- We have `2 ≤ t`, so `1 < ε * log₂ n`, hence `t ≤ 2 * ε * log₂ n ≤ log₂ n / 2 ≤ n`.
    have h1_lt : 1 < ε * Real.logb 2 (n : ℝ) := by
      by_contra hle; push Not at hle
      have : t ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have ht_le_2 : (t : ℝ) ≤ 2 * (ε * Real.logb 2 (n : ℝ)) := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ ε * Real.logb 2 (n : ℝ) by positivity)
      linarith
    have hε_le_q : ε ≤ 1 / 4 := min_le_left _ _
    have hε_le_d : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_le_log : ε ≤ 1 / (2 * (Real.logb 2 (4 / δ) + 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have htn : t ≤ n := by
      have : (t : ℝ) ≤ (n : ℝ) := by nlinarith [hlogn_le_n, hε_le_q, hlogn_ge1]
      exact_mod_cast this
    by_contra hno
    push Not at hno
    have hno_t : ∀ I J : Finset (Fin n), #I = t → #J = t → ¬ I ×ˢ J ⊆ S := by
      intro I J hI hJ
      exact hno I J (hI ▸ Nat.le_ceil _) (hJ ▸ Nat.le_ceil _)
    have hznam := znam_bipartite_bound ht2 htn S hno_t
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    -- Bound term 1: `(t - 1)^(1/t) * n^(2 - 1/t) ≤ (δ / 8) * n^2`.
    have ht1_rpow : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) ≤ 2 := by
      have h1 : (t : ℝ) - 1 ≤ (2 : ℝ) ^ t := by
        have : t ≤ 2 ^ t := Nat.le_of_lt Nat.lt_two_pow_self
        have : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast this
        linarith
      calc ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ))
          ≤ ((2 : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow (by
              have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
              linarith) h1 (by positivity)
        _ = 2 := by
            rw [← Real.rpow_natCast _ t, ← Real.rpow_mul two_pos.le,
              mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    have hlog_div_t : Real.logb 2 (4 / δ) + 2 ≤ Real.logb 2 (n : ℝ) / (t : ℝ) := by
      have h1 : 1 / (2 * ε) ≤ Real.logb 2 (n : ℝ) / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]
        linarith
      have h2 : Real.logb 2 (4 / δ) + 2 ≤ 1 / (2 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 := (le_div_iff₀ (by linarith : 0 < 2 * (Real.logb 2 (4 / δ) + 2))).mp hε_le_log
        linarith
      linarith
    have hn_neg : (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) ≤ δ / 16 := by
      have hn_eq : (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) =
          (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (t : ℝ))) := by
        conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hn_pos]
        rw [← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hn_eq]
      calc (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (t : ℝ)))
          ≤ (2 : ℝ) ^ (-(Real.logb 2 (4 / δ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ Real.logb 2 (4 / δ) * (2 : ℝ) ^ (2 : ℕ))⁻¹ := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_add two_pos, Real.rpow_ofNat]
        _ = (4 / δ * 4)⁻¹ := by rw [Real.rpow_logb two_pos (by norm_num) (by positivity)]; norm_num
        _ = δ / 16 := by field_simp; ring
    have hterm1 : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) ≤
        (δ / 8) * (n : ℝ) ^ 2 := by
      have hn_split : (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) =
          (n : ℝ) ^ 2 * (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_ofNat]
      rw [hn_split]
      have hmul : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (-((1 : ℝ) / (t : ℝ))) ≤
          2 * (δ / 16) :=
        mul_le_mul ht1_rpow hn_neg (by positivity) (by norm_num)
      nlinarith [sq_nonneg (n : ℝ)]
    -- Bound term 2: `((t - 1) / 2) * n ≤ (δ / 4) * n^2`.
    have hterm2 : ((t : ℝ) - 1) / 2 * (n : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
      have ht1_le : (t : ℝ) - 1 ≤ ε * Real.logb 2 (n : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ ε * Real.logb 2 (n : ℝ) by positivity)
        linarith
      have hle_n : (t : ℝ) - 1 ≤ (δ / 2) * (n : ℝ) := by
        calc (t : ℝ) - 1 ≤ ε * Real.logb 2 (n : ℝ) := ht1_le
          _ ≤ (δ / 2) * (n : ℝ) := mul_le_mul hε_le_d hlogn_le_n (by positivity) (by positivity)
      nlinarith [hn_pos]
    nlinarith [sq_pos_of_pos hn_pos]


end CslibFrontier.Foundations.Combinatorics.Zarankiewicz
