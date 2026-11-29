module

public import CslibFrontier.Computability.QueryComplexity.MaxConflict.ConflictComplexity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-Root Randomized Query Complexity Lower Bound on Conflict Complexity

Proves via Hellinger-distance shrinkage along decision trees that every partial Boolean function
`g : {0,1}^m → {0,1,*}` satisfies `R_{1/3}(g) ≤ 52 · χ(g)²`, and consequently
`√(R_{1/3}(g)) / √52 ≤ χ(g) ≤ χ̄(g)`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace CslibFrontier.Computability.QueryComplexity.MaxConflict

/-! ### Elementary Hellinger and Cauchy–Schwarz inequalities -/

/-- Local Hellinger drop inequality: for `p₀, p₁ ∈ [0, 1]`,
`(p₀ - p₁)² / 2 ≤ 1 - (√(p₀ p₁) + √((1 - p₀)(1 - p₁)))`. -/
theorem sq_sub_div_two_le_one_sub_hellinger {p₀ p₁ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₀' : p₀ ≤ 1) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 1) :
    (p₀ - p₁) ^ 2 / 2 ≤ 1 - (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) := by
  set q₀ := 1 - p₀
  set q₁ := 1 - p₁
  have hq₀ : 0 ≤ q₀ := sub_nonneg.mpr hp₀'
  have hq₁ : 0 ≤ q₁ := sub_nonneg.mpr hp₁'
  set a := Real.sqrt (p₀ * p₁) + Real.sqrt (q₀ * q₁)
  have ha0 : 0 ≤ a := by positivity
  have ham1 : Real.sqrt (p₀ * p₁) ≤ (p₀ + p₁) / 2 := by
    have hsq : Real.sqrt (p₀ * p₁) ^ 2 ≤ ((p₀ + p₁) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (p₀ - p₁)]
    exact le_of_sq_le_sq hsq (by positivity)
  have ham2 : Real.sqrt (q₀ * q₁) ≤ (q₀ + q₁) / 2 := by
    have hsq : Real.sqrt (q₀ * q₁) ^ 2 ≤ ((q₀ + q₁) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (q₀ - q₁)]
    exact le_of_sq_le_sq hsq (by positivity)
  have ha1 : a ≤ 1 := by
    dsimp only [a, q₀, q₁]
    linarith
  have hprod_sqrt :
      Real.sqrt (p₀ * p₁) * Real.sqrt (q₀ * q₁) =
        Real.sqrt (p₀ * q₁) * Real.sqrt (q₀ * p₁) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have h1_sub_a2 :
      1 - a ^ 2 = (Real.sqrt (p₀ * q₁) - Real.sqrt (q₀ * p₁)) ^ 2 := by
    have h1 : (p₀ + q₀) * (p₁ + q₁) = 1 := by dsimp [q₀, q₁]; ring
    have ha2 : a ^ 2 = p₀ * p₁ + q₀ * q₁ + 2 * (Real.sqrt (p₀ * p₁) * Real.sqrt (q₀ * q₁)) := by
      dsimp only [a]
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hrhs : (Real.sqrt (p₀ * q₁) - Real.sqrt (q₀ * p₁)) ^ 2 =
        p₀ * q₁ + q₀ * p₁ - 2 * (Real.sqrt (p₀ * q₁) * Real.sqrt (q₀ * p₁)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    rw [ha2, hrhs, hprod_sqrt]
    linarith
  have hsum_le_one : (Real.sqrt (p₀ * q₁) + Real.sqrt (q₀ * p₁)) ^ 2 ≤ 1 := by
    have h1 : (p₀ + q₀) * (p₁ + q₁) = 1 := by dsimp [q₀, q₁]; ring
    have h2 : 2 * (Real.sqrt (p₀ * q₁) * Real.sqrt (q₀ * p₁)) ≤ p₀ * p₁ + q₀ * q₁ := by
      rw [← hprod_sqrt]
      have hsq : (Real.sqrt (p₀ * p₁) - Real.sqrt (q₀ * q₁)) ^ 2 ≥ 0 := sq_nonneg _
      have hexp : (Real.sqrt (p₀ * p₁) - Real.sqrt (q₀ * q₁)) ^ 2 =
          p₀ * p₁ + q₀ * q₁ - 2 * (Real.sqrt (p₀ * p₁) * Real.sqrt (q₀ * q₁)) := by
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      linarith
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  have hdiff_sq : (p₀ - p₁) ^ 2 =
      (Real.sqrt (p₀ * q₁) - Real.sqrt (q₀ * p₁)) ^ 2 *
        (Real.sqrt (p₀ * q₁) + Real.sqrt (q₀ * p₁)) ^ 2 := by
    have hfac : p₀ - p₁ = p₀ * q₁ - q₀ * p₁ := by dsimp [q₀, q₁]; ring
    rw [hfac, ← mul_pow, mul_comm (Real.sqrt (p₀ * q₁) - _), ← sq_sub_sq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hle_1_sub_a2 : (p₀ - p₁) ^ 2 ≤ 1 - a ^ 2 := by
    rw [hdiff_sq, h1_sub_a2]
    exact mul_le_of_le_one_right (sq_nonneg _) hsum_le_one
  have h2 : 1 - a ^ 2 ≤ 2 * (1 - a) := by nlinarith
  linarith

/-- Elementary 3-term Cauchy–Schwarz inequality for nonnegative weights. -/
private theorem three_term_cauchy_schwarz {Δ w₀ w₁ H₀ H₁ V₀ V₁ Q₀ Q₁ : ℝ}
    (hΔ : 0 ≤ Δ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hV₀ : 0 ≤ V₀) (hV₁ : 0 ≤ V₁) (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (h0 : H₀ ^ 2 ≤ V₀ * Q₀) (h1 : H₁ ^ 2 ≤ V₁ * Q₁) :
    (Δ + w₀ * H₀ + w₁ * H₁) ^ 2 ≤ (1 + w₀ * V₀ + w₁ * V₁) * (Δ ^ 2 + w₀ * Q₀ + w₁ * Q₁) := by
  have hH₀_le : H₀ ≤ Real.sqrt (V₀ * Q₀) := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by positivity)]; exact h0) (Real.sqrt_nonneg _)
  have hH₁_le : H₁ ≤ Real.sqrt (V₁ * Q₁) := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (by positivity)]; exact h1) (Real.sqrt_nonneg _)
  have hcs1 : 2 * Δ * (w₀ * Real.sqrt (V₀ * Q₀)) ≤ w₀ * Q₀ + w₀ * V₀ * Δ ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (w₀ * Q₀) - Δ * Real.sqrt (w₀ * V₀))
    have hexp : (Real.sqrt (w₀ * Q₀) - Δ * Real.sqrt (w₀ * V₀)) ^ 2 =
        w₀ * Q₀ + w₀ * V₀ * Δ ^ 2 - 2 * Δ * (Real.sqrt (w₀ * Q₀) * Real.sqrt (w₀ * V₀)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hmul : Real.sqrt (w₀ * Q₀) * Real.sqrt (w₀ * V₀) = w₀ * Real.sqrt (V₀ * Q₀) := by
      rw [← Real.sqrt_mul (by positivity),
        show w₀ * Q₀ * (w₀ * V₀) = (w₀ * w₀) * (V₀ * Q₀) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self hw₀]
    rw [hmul] at hexp
    linarith
  have hcs2 : 2 * Δ * (w₁ * Real.sqrt (V₁ * Q₁)) ≤ w₁ * Q₁ + w₁ * V₁ * Δ ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt (w₁ * Q₁) - Δ * Real.sqrt (w₁ * V₁))
    have hexp : (Real.sqrt (w₁ * Q₁) - Δ * Real.sqrt (w₁ * V₁)) ^ 2 =
        w₁ * Q₁ + w₁ * V₁ * Δ ^ 2 - 2 * Δ * (Real.sqrt (w₁ * Q₁) * Real.sqrt (w₁ * V₁)) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hmul : Real.sqrt (w₁ * Q₁) * Real.sqrt (w₁ * V₁) = w₁ * Real.sqrt (V₁ * Q₁) := by
      rw [← Real.sqrt_mul (by positivity),
        show w₁ * Q₁ * (w₁ * V₁) = (w₁ * w₁) * (V₁ * Q₁) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self hw₁]
    rw [hmul] at hexp
    linarith
  have hcs3 : 2 * (w₀ * Real.sqrt (V₀ * Q₀)) * (w₁ * Real.sqrt (V₁ * Q₁)) ≤
      w₀ * V₀ * (w₁ * Q₁) + w₁ * V₁ * (w₀ * Q₀) := by
    have hsq := sq_nonneg (Real.sqrt (w₀ * V₀ * (w₁ * Q₁)) - Real.sqrt (w₁ * V₁ * (w₀ * Q₀)))
    have hexp : (Real.sqrt (w₀ * V₀ * (w₁ * Q₁)) - Real.sqrt (w₁ * V₁ * (w₀ * Q₀))) ^ 2 =
        w₀ * V₀ * (w₁ * Q₁) + w₁ * V₁ * (w₀ * Q₀) -
          2 * (Real.sqrt (w₀ * V₀ * (w₁ * Q₁)) * Real.sqrt (w₁ * V₁ * (w₀ * Q₀))) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hmul : Real.sqrt (w₀ * V₀ * (w₁ * Q₁)) * Real.sqrt (w₁ * V₁ * (w₀ * Q₀)) =
        (w₀ * Real.sqrt (V₀ * Q₀)) * (w₁ * Real.sqrt (V₁ * Q₁)) := by
      rw [← Real.sqrt_mul (by positivity),
        show w₀ * V₀ * (w₁ * Q₁) * (w₁ * V₁ * (w₀ * Q₀)) =
          ((w₀ * w₁) * (w₀ * w₁)) * ((V₀ * Q₀) * (V₁ * Q₁)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity),
        Real.sqrt_mul (by positivity)]
      ring
    rw [hmul] at hexp
    linarith
  have hstep1 : (Δ + w₀ * H₀ + w₁ * H₁) ^ 2 ≤
      (Δ + w₀ * Real.sqrt (V₀ * Q₀) + w₁ * Real.sqrt (V₁ * Q₁)) ^ 2 := by
    have hlin : Δ + w₀ * H₀ + w₁ * H₁ ≤
        Δ + w₀ * Real.sqrt (V₀ * Q₀) + w₁ * Real.sqrt (V₁ * Q₁) := by
      linarith [mul_le_mul_of_nonneg_left hH₀_le hw₀, mul_le_mul_of_nonneg_left hH₁_le hw₁]
    exact pow_le_pow_left₀ (by positivity) hlin 2
  have hstep2 : (Δ + w₀ * Real.sqrt (V₀ * Q₀) + w₁ * Real.sqrt (V₁ * Q₁)) ^ 2 =
      Δ ^ 2 + w₀ ^ 2 * (V₀ * Q₀) + w₁ ^ 2 * (V₁ * Q₁) +
        2 * Δ * (w₀ * Real.sqrt (V₀ * Q₀)) + 2 * Δ * (w₁ * Real.sqrt (V₁ * Q₁)) +
        2 * (w₀ * Real.sqrt (V₀ * Q₀)) * (w₁ * Real.sqrt (V₁ * Q₁)) := by
    have hsq0 : (w₀ * Real.sqrt (V₀ * Q₀)) ^ 2 = w₀ ^ 2 * (V₀ * Q₀) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsq1 : (w₁ * Real.sqrt (V₁ * Q₁)) ^ 2 = w₁ ^ 2 * (V₁ * Q₁) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  linarith

/-! ### Tree Hellinger affinity, `sumRDeltaSq`, and truncation -/

/-- Leaf Hellinger affinity `∑_{ℓ leaf of T} √(μ₀(ℓ) μ₁(ℓ))`. -/
@[expose] noncomputable def hellingerLeaf {m : ℕ} {β : Type*} :
    DecisionTree (Fin m) β → DistPair m → ℝ
  | .leaf _, _ => 1
  | .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    Real.sqrt (p₀ * p₁) * hellingerLeaf t₀ (condPairOr p i false) +
      Real.sqrt ((1 - p₀) * (1 - p₁)) * hellingerLeaf t₁ (condPairOr p i true)

/-- Squared-drift sum `∑_{v internal} R(v) Δ(v)²`. -/
@[expose] noncomputable def sumRDeltaSq {m : ℕ} {β : Type*} :
    DecisionTree (Fin m) β → DistPair m → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    (p₀ - p₁) ^ 2 + min p₀ p₁ * sumRDeltaSq t₀ (condPairOr p i false) +
      min (1 - p₀) (1 - p₁) * sumRDeltaSq t₁ (condPairOr p i true)

theorem hellingerLeaf_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    0 ≤ hellingerLeaf T p := by
  induction T generalizing p with
  | leaf _ => simp [hellingerLeaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [hellingerLeaf]
    have := ih₀ (condPairOr p i false)
    have := ih₁ (condPairOr p i true)
    positivity

theorem hellingerLeaf_le_one {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    hellingerLeaf T p ≤ 1 := by
  induction T generalizing p with
  | leaf _ => simp [hellingerLeaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [hellingerLeaf]
    have hp₀ := coordProb_nonneg p.1 i false
    have hp₀' := coordProb_le_one p.1 i false
    have hp₁ := coordProb_nonneg p.2 i false
    have hp₁' := coordProb_le_one p.2 i false
    have hstep := sq_sub_div_two_le_one_sub_hellinger hp₀ hp₀' hp₁ hp₁'
    have h0 : Real.sqrt (coordProb p.1 i false * coordProb p.2 i false) *
        hellingerLeaf t₀ (condPairOr p i false) ≤
        Real.sqrt (coordProb p.1 i false * coordProb p.2 i false) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (ih₀ _)
    have h1 : Real.sqrt ((1 - coordProb p.1 i false) * (1 - coordProb p.2 i false)) *
        hellingerLeaf t₁ (condPairOr p i true) ≤
        Real.sqrt ((1 - coordProb p.1 i false) * (1 - coordProb p.2 i false)) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (ih₁ _)
    have hsq : 0 ≤ (coordProb p.1 i false - coordProb p.2 i false) ^ 2 / 2 := by positivity
    linarith

theorem sumRDeltaSq_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    0 ≤ sumRDeltaSq T p := by
  induction T generalizing p with
  | leaf _ => simp [sumRDeltaSq]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sumRDeltaSq]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have := ih₀ (condPairOr p i false)
    have := ih₁ (condPairOr p i true)
    positivity

theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  have hsq : (min a b) ^ 2 ≤ a * b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, sq]; exact mul_le_mul_of_nonneg_left h ha
    · rw [min_eq_right h, sq]; exact mul_le_mul_of_nonneg_right h hb
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (Real.sqrt_nonneg _)

/-- `sumRDeltaSq T p / 2 ≤ 1 - hellingerLeaf T p` for every tree `T` and pair `p`. -/
theorem sumRDeltaSq_div_two_le_one_sub_hellingerLeaf {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (p : DistPair m) :
    sumRDeltaSq T p / 2 ≤ 1 - hellingerLeaf T p := by
  induction T generalizing p with
  | leaf _ => simp [sumRDeltaSq, hellingerLeaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sumRDeltaSq, hellingerLeaf]
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    have hp₀ : 0 ≤ p₀ := coordProb_nonneg _ _ _
    have hp₀' : p₀ ≤ 1 := coordProb_le_one _ _ _
    have hp₁ : 0 ≤ p₁ := coordProb_nonneg _ _ _
    have hp₁' : p₁ ≤ 1 := coordProb_le_one _ _ _
    have hlocal := sq_sub_div_two_le_one_sub_hellinger hp₀ hp₀' hp₁ hp₁'
    have hmin0 : min p₀ p₁ ≤ Real.sqrt (p₀ * p₁) := min_le_sqrt_mul hp₀ hp₁
    have hmin1 : min (1 - p₀) (1 - p₁) ≤ Real.sqrt ((1 - p₀) * (1 - p₁)) :=
      min_le_sqrt_mul (sub_nonneg.mpr hp₀') (sub_nonneg.mpr hp₁')
    have h0 : min p₀ p₁ * (sumRDeltaSq t₀ (condPairOr p i false) / 2) ≤
        Real.sqrt (p₀ * p₁) * (1 - hellingerLeaf t₀ (condPairOr p i false)) :=
      mul_le_mul hmin0 (ih₀ _) (div_nonneg (sumRDeltaSq_nonneg _ _) (by norm_num))
        (Real.sqrt_nonneg _)
    have h1 : min (1 - p₀) (1 - p₁) * (sumRDeltaSq t₁ (condPairOr p i true) / 2) ≤
        Real.sqrt ((1 - p₀) * (1 - p₁)) * (1 - hellingerLeaf t₁ (condPairOr p i true)) :=
      mul_le_mul hmin1 (ih₁ _) (div_nonneg (sumRDeltaSq_nonneg _ _) (by norm_num))
        (Real.sqrt_nonneg _)
    linarith

/-- Tree-inductive Cauchy–Schwarz: `(haltProb T p)² ≤ visitExp T p · sumRDeltaSq T p`. -/
theorem haltProb_sq_le_visitExp_mul_sumRDeltaSq {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (p : DistPair m) :
    (haltProb T p) ^ 2 ≤ visitExp T p * sumRDeltaSq T p := by
  induction T generalizing p with
  | leaf _ => simp [haltProb, visitExp, sumRDeltaSq]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [haltProb, visitExp, sumRDeltaSq]
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    have hcs := three_term_cauchy_schwarz
      (Δ := |p₀ - p₁|)
      (w₀ := min p₀ p₁) (w₁ := min (1 - p₀) (1 - p₁))
      (H₀ := haltProb t₀ (condPairOr p i false)) (H₁ := haltProb t₁ (condPairOr p i true))
      (V₀ := visitExp t₀ (condPairOr p i false)) (V₁ := visitExp t₁ (condPairOr p i true))
      (Q₀ := sumRDeltaSq t₀ (condPairOr p i false)) (Q₁ := sumRDeltaSq t₁ (condPairOr p i true))
      (abs_nonneg _)
      (le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _))
      (le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _)))
      (haltProb_nonneg _ _) (haltProb_nonneg _ _)
      (visitExp_nonneg _ _) (visitExp_nonneg _ _)
      (sumRDeltaSq_nonneg _ _) (sumRDeltaSq_nonneg _ _)
      (ih₀ _) (ih₁ _)
    simpa [sq_abs] using hcs

/-- Truncate a decision tree to depth at most `d`, replacing deeper subtrees with unlabeled
leaves. -/
@[expose] def truncateTree {ι β : Type*} : ℕ → DecisionTree ι β → DecisionTree ι Unit
  | 0, _ => .leaf ()
  | _ + 1, .leaf _ => .leaf ()
  | d + 1, .node i t₀ t₁ => .node i (truncateTree d t₀) (truncateTree d t₁)

theorem depth_truncateTree_le {ι β : Type*} (d : ℕ) (T : DecisionTree ι β) :
    (truncateTree d T).depth ≤ d := by
  induction d generalizing T with
  | zero => simp [truncateTree]
  | succ d ih =>
    cases T with
    | leaf _ => simp [truncateTree]
    | node i t₀ t₁ =>
      simp only [truncateTree, DecisionTree.depth_node]
      exact Nat.add_le_add_right (max_le (ih t₀) (ih t₁)) 1

theorem visitExp_truncateTree_le {m : ℕ} {β : Type*} (d : ℕ) (T : DecisionTree (Fin m) β)
    (p : DistPair m) : visitExp (truncateTree d T) p ≤ visitExp T p := by
  induction d generalizing T p with
  | zero =>
    simp only [truncateTree, visitExp]
    exact visitExp_nonneg T p
  | succ d ih =>
    cases T with
    | leaf _ => simp [truncateTree, visitExp]
    | node i t₀ t₁ =>
      simp only [truncateTree, visitExp]
      have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
        le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      linarith [mul_le_mul_of_nonneg_left (ih t₀ (condPairOr p i false)) h0,
        mul_le_mul_of_nonneg_left (ih t₁ (condPairOr p i true)) h1]

/-- Markov's inequality for truncating a `FULL` tree at depth `d`:
`d · (1 - haltProb (truncateTree d T) p) ≤ visitExp T p`. -/
theorem mul_one_sub_haltProb_truncateTree_le {m : ℕ} {β : Type*} (d : ℕ)
    {T : DecisionTree (Fin m) β} {p : DistPair m} (hfull : IsFullPair T p) :
    (d : ℝ) * (1 - haltProb (truncateTree d T) p) ≤ visitExp T p := by
  induction d generalizing T p with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact visitExp_nonneg T p
  | succ d ih =>
    cases T with
    | leaf _ =>
      exfalso
      simp [IsFullPair, haltProb] at hfull
    | node i t₀ t₁ =>
      simp only [IsFullPair, haltProb] at hfull
      set p₀ := coordProb p.1 i false
      set p₁ := coordProb p.2 i false
      set w₀ := min p₀ p₁
      set w₁ := min (1 - p₀) (1 - p₁)
      have hw₀ : 0 ≤ w₀ := le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have hw₁ : 0 ≤ w₁ :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      have hsum := abs_sub_add_min_add_min_one_sub p₀ p₁
      have hH₀ : haltProb t₀ (condPairOr p i false) ≤ 1 := haltProb_le_one _ _
      have hH₁ : haltProb t₁ (condPairOr p i true) ≤ 1 := haltProb_le_one _ _
      have hw₀_eq : w₀ * haltProb t₀ (condPairOr p i false) = w₀ := by
        have := mul_le_of_le_one_right hw₀ hH₀
        have := mul_le_of_le_one_right hw₁ hH₁
        linarith
      have hw₁_eq : w₁ * haltProb t₁ (condPairOr p i true) = w₁ := by
        have := mul_le_of_le_one_right hw₁ hH₁
        linarith
      have hrec0 : w₀ * ((d : ℝ) * (1 - haltProb (truncateTree d t₀) (condPairOr p i false))) ≤
          w₀ * visitExp t₀ (condPairOr p i false) := by
        rcases eq_or_lt_of_le hw₀ with h0 | hpos
        · simp [← h0]
        · have hf₀ : IsFullPair t₀ (condPairOr p i false) := by unfold IsFullPair; nlinarith
          exact mul_le_mul_of_nonneg_left (ih hf₀) hw₀
      have hrec1 : w₁ * ((d : ℝ) * (1 - haltProb (truncateTree d t₁) (condPairOr p i true))) ≤
          w₁ * visitExp t₁ (condPairOr p i true) := by
        rcases eq_or_lt_of_le hw₁ with h0 | hpos
        · simp [← h0]
        · have hf₁ : IsFullPair t₁ (condPairOr p i true) := by unfold IsFullPair; nlinarith
          exact mul_le_mul_of_nonneg_left (ih hf₁) hw₁
      have hrem : 1 - haltProb (truncateTree (d + 1) (.node i t₀ t₁)) p =
          w₀ * (1 - haltProb (truncateTree d t₀) (condPairOr p i false)) +
            w₁ * (1 - haltProb (truncateTree d t₁) (condPairOr p i true)) := by
        simp only [truncateTree, haltProb]
        change 1 - (|p₀ - p₁| + w₀ * haltProb (truncateTree d t₀) (condPairOr p i false) +
          w₁ * haltProb (truncateTree d t₁) (condPairOr p i true)) = _
        linarith
      have hbd0 : 1 - haltProb (truncateTree d t₀) (condPairOr p i false) ≤ 1 := by
        linarith [haltProb_nonneg (truncateTree d t₀) (condPairOr p i false)]
      have hbd1 : 1 - haltProb (truncateTree d t₁) (condPairOr p i true) ≤ 1 := by
        linarith [haltProb_nonneg (truncateTree d t₁) (condPairOr p i true)]
      have h1 : w₀ * (1 - haltProb (truncateTree d t₀) (condPairOr p i false)) +
          w₁ * (1 - haltProb (truncateTree d t₁) (condPairOr p i true)) ≤ 1 := by
        have := mul_le_of_le_one_right hw₀ hbd0
        have := mul_le_of_le_one_right hw₁ hbd1
        have := abs_nonneg (p₀ - p₁)
        linarith
      rw [hrem, Nat.cast_add, Nat.cast_one]
      simp only [visitExp]
      change ((d : ℝ) + 1) * (w₀ * (1 - haltProb (truncateTree d t₀) (condPairOr p i false)) +
          w₁ * (1 - haltProb (truncateTree d t₁) (condPairOr p i true))) ≤
        1 + w₀ * visitExp t₀ (condPairOr p i false) + w₁ * visitExp t₁ (condPairOr p i true)
      linarith

/-- **One-round Hellinger shrinkage**: for any non-constant `g` (`1 ≤ χ(g)`) and any pair `p`
consistent with `g`, there exists an unlabeled tree `S` of depth at most `⌈3 χ(g)⌉` whose leaf
Hellinger affinity satisfies `hellingerLeaf S p ≤ 1 - 1 / (12 χ(g))`. -/
theorem exists_oneRound_hellinger_shrink {m : ℕ} {g : PartialBoolFun m}
    (hχ : 1 ≤ conflictComplexity g) {p : DistPair m} (hp : PairConsistentWith p g) :
    ∃ S : DecisionTree (Fin m) Unit,
      S.depth ≤ Nat.ceil (3 * conflictComplexity g) ∧
      hellingerLeaf S p ≤ 1 - 1 / (12 * conflictComplexity g) := by
  set χ := conflictComplexity g
  have hχpos : 0 < χ := by linarith
  have hlt : minConflictPair g p < (3 / 2 : ℝ) * χ :=
    (minConflictPair_le_conflictComplexity hp).trans_lt (by linarith)
  obtain ⟨c, ⟨T, hT, rfl⟩, hc⟩ := (csInf_lt_iff (minConflictPair_bddBelow g p)
    (minConflictPair_nonempty g p)).mp hlt
  have hfull : IsFullPair T p := isFullPair_of_computes hT hp
  have hvis : visitExp T p < (3 / 2 : ℝ) * χ := by
    rwa [← conflictCost_eq_visitExp_of_full hfull]
  set d := Nat.ceil (3 * χ)
  have hd_ge : 3 * χ ≤ (d : ℝ) := Nat.le_ceil _
  have hd_pos : (0 : ℝ) < d := by linarith
  refine ⟨truncateTree d T, depth_truncateTree_le d T, ?_⟩
  set S := truncateTree d T
  have hmarkov := mul_one_sub_haltProb_truncateTree_le d hfull
  have hhalt_ge : (1 / 2 : ℝ) ≤ haltProb S p := by
    nlinarith
  have hvis_S : visitExp S p ≤ (3 / 2 : ℝ) * χ :=
    (visitExp_truncateTree_le d T p).trans hvis.le
  have hcs := haltProb_sq_le_visitExp_mul_sumRDeltaSq S p
  have hdrop := sumRDeltaSq_div_two_le_one_sub_hellingerLeaf S p
  have hsq_ge : (1 / 4 : ℝ) ≤ (haltProb S p) ^ 2 := by nlinarith
  have hsum_ge : 1 / (6 * χ) ≤ sumRDeltaSq S p := by
    have hmul : (1 / 4 : ℝ) ≤ ((3 / 2 : ℝ) * χ) * sumRDeltaSq S p :=
      hsq_ge.trans (hcs.trans (mul_le_mul_of_nonneg_right hvis_S (sumRDeltaSq_nonneg S p)))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hhalf : 1 / (12 * χ) = (1 / (6 * χ)) / 2 := by ring
  linarith

/-! ### Weighted distributional error and multi-round Bayes tree construction -/

/-- Recursive weighted error of a Boolean decision tree `T` against `g`, parameterized by the
remaining masses `w₀, w₁` of `g⁻¹(0), g⁻¹(1)` and their conditioned distributions `p = (μ₀, μ₁)`. -/
@[expose] noncomputable def weightedErr {m : ℕ} :
    DecisionTree (Fin m) Bool → ℝ → ℝ → DistPair m → ℝ
  | .leaf false, _, w₁, _ => w₁
  | .leaf true, w₀, _, _ => w₀
  | .node i t₀ t₁, w₀, w₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    weightedErr t₀ (w₀ * p₀) (w₁ * p₁) (condPairOr p i false) +
      weightedErr t₁ (w₀ * (1 - p₀)) (w₁ * (1 - p₁)) (condPairOr p i true)

/-- Exact identity between `weightedErr` and the weighted sum of `g`-errors over `p.1` and `p.2`. -/
theorem weightedErr_eq_sum {m : ℕ} (T : DecisionTree (Fin m) Bool)
    (w₀ w₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (p : DistPair m) :
    weightedErr T w₀ w₁ p =
      w₀ * (∑ x : Fin m → Bool, if T.eval x = true then (p.1 x).toReal else 0) +
      w₁ * (∑ x : Fin m → Bool, if T.eval x = false then (p.2 x).toReal else 0) := by
  induction T generalizing w₀ w₁ p with
  | leaf b =>
    cases b with
    | false => simp [weightedErr, PMF.sum_toReal]
    | true => simp [weightedErr, PMF.sum_toReal]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [weightedErr]
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    have hp₀ : 0 ≤ p₀ := coordProb_nonneg _ _ _
    have hp₀' : p₀ ≤ 1 := coordProb_le_one _ _ _
    have hp₁ : 0 ≤ p₁ := coordProb_nonneg _ _ _
    have hp₁' : p₁ ≤ 1 := coordProb_le_one _ _ _
    rw [ih₀ (w₀ * p₀) (w₁ * p₁) (by positivity) (by positivity) (condPairOr p i false),
      ih₁ (w₀ * (1 - p₀)) (w₁ * (1 - p₁)) (by nlinarith) (by nlinarith) (condPairOr p i true)]
    have hsplit (μ : PMF (Fin m → Bool)) (P : (Fin m → Bool) → Prop) [DecidablePred P]
        (b : Bool) :
        coordProb μ i b * (∑ x, if P x then (condCoordOr μ i b x).toReal else 0) =
          ∑ x, if P x ∧ x i = b then (μ x).toReal else 0 := by
      by_cases hpos : 0 < coordProb μ i b
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpos' : 0 < pmfMass μ (fun y => y i = b) := hpos
        rw [condCoordOr, dite_eq_left hpos]
        have happly : (condPMF μ (fun y => y i = b) hpos' x).toReal =
            (if x i = b then (μ x).toReal else 0) / pmfMass μ (fun y => y i = b) :=
          condPMF_apply_toReal μ (fun y => y i = b) hpos' x
        rw [happly]
        change pmfMass μ (fun y => y i = b) * _ = _
        by_cases hP : P x
        · by_cases hx : x i = b
          · simp only [hP, hx, and_self, ↓reduceIte]
            exact mul_div_cancel₀ _ hpos'.ne'
          · simp [hP, hx]
        · simp [hP]
      · have h0 : coordProb μ i b = 0 := le_antisymm (not_lt.mp hpos) (coordProb_nonneg _ _ _)
        rw [h0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h
        · have hle : (μ x).toReal ≤ coordProb μ i b := by
            unfold coordProb pmfMass
            have hmem : x ∈ (Finset.univ : Finset (Fin m → Bool)) := Finset.mem_univ x
            calc (μ x).toReal = (if x i = b then (μ x).toReal else 0) := by simp [h.2]
              _ ≤ ∑ y : Fin m → Bool, if y i = b then (μ y).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun y => if y i = b then (μ y).toReal else 0)
                  (fun y _ => by split_ifs <;> positivity) hmem
          exact le_antisymm (hle.trans_eq h0) ENNReal.toReal_nonneg
        · rfl
    have h0_split :
        p₀ * (∑ x, if t₀.eval x = true then ((condPairOr p i false).1 x).toReal else 0) +
        (1 - p₀) * (∑ x, if t₁.eval x = true then ((condPairOr p i true).1 x).toReal else 0) =
          ∑ x, if (DecisionTree.node i t₀ t₁).eval x = true then (p.1 x).toReal else 0 := by
      have h1 := hsplit p.1 (fun x => t₀.eval x = true) false
      have h2 := hsplit p.1 (fun x => t₁.eval x = true) true
      rw [coordProb_true_eq_one_sub] at h2
      dsimp only [p₀, condPairOr]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hxi : x i <;> simp [DecisionTree.eval_node, hxi]
    have h1_split :
        p₁ * (∑ x, if t₀.eval x = false then ((condPairOr p i false).2 x).toReal else 0) +
        (1 - p₁) * (∑ x, if t₁.eval x = false then ((condPairOr p i true).2 x).toReal else 0) =
          ∑ x, if (DecisionTree.node i t₀ t₁).eval x = false then (p.2 x).toReal else 0 := by
      have h1 := hsplit p.2 (fun x => t₀.eval x = false) false
      have h2 := hsplit p.2 (fun x => t₁.eval x = false) true
      rw [coordProb_true_eq_one_sub] at h2
      dsimp only [p₁, condPairOr]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hxi : x i <;> simp [DecisionTree.eval_node, hxi]
    calc
      w₀ * p₀ * (∑ x, if t₀.eval x = true then ((condPairOr p i false).1 x).toReal else 0) +
          w₁ * p₁ * (∑ x, if t₀.eval x = false then ((condPairOr p i false).2 x).toReal else 0) +
          (w₀ * (1 - p₀) * (∑ x, if t₁.eval x = true then
              ((condPairOr p i true).1 x).toReal else 0) +
          w₁ * (1 - p₁) * (∑ x, if t₁.eval x = false then
              ((condPairOr p i true).2 x).toReal else 0))
        = w₀ * (p₀ * (∑ x, if t₀.eval x = true then ((condPairOr p i false).1 x).toReal else 0) +
            (1 - p₀) * (∑ x, if t₁.eval x = true then
              ((condPairOr p i true).1 x).toReal else 0)) +
          w₁ * (p₁ * (∑ x, if t₀.eval x = false then ((condPairOr p i false).2 x).toReal else 0) +
            (1 - p₁) * (∑ x, if t₁.eval x = false then
              ((condPairOr p i true).2 x).toReal else 0)) := by ring
      _ = _ := by rw [h0_split, h1_split]

/-- Attach a family of continuation trees `cont` at every leaf of an unlabeled tree `S`, tracking
`(w₀, w₁, p)` along each branch. -/
@[expose] noncomputable def attachAtLeaves {m : ℕ}
    (cont : ℝ → ℝ → DistPair m → DecisionTree (Fin m) Bool) :
    DecisionTree (Fin m) Unit → ℝ → ℝ → DistPair m → DecisionTree (Fin m) Bool
  | .leaf (), w₀, w₁, p => cont w₀ w₁ p
  | .node i t₀ t₁, w₀, w₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    .node i
      (attachAtLeaves cont t₀ (w₀ * p₀) (w₁ * p₁) (condPairOr p i false))
      (attachAtLeaves cont t₁ (w₀ * (1 - p₀)) (w₁ * (1 - p₁)) (condPairOr p i true))

theorem depth_attachAtLeaves_le {m : ℕ}
    {cont : ℝ → ℝ → DistPair m → DecisionTree (Fin m) Bool} {d : ℕ}
    (hcont : ∀ w₀ w₁ p, (cont w₀ w₁ p).depth ≤ d)
    (S : DecisionTree (Fin m) Unit) (w₀ w₁ : ℝ) (p : DistPair m) :
    (attachAtLeaves cont S w₀ w₁ p).depth ≤ S.depth + d := by
  induction S generalizing w₀ w₁ p with
  | leaf u =>
    cases u
    simpa [attachAtLeaves] using hcont w₀ w₁ p
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [attachAtLeaves, DecisionTree.depth_node]
    have h0 := ih₀ (w₀ * coordProb p.1 i false) (w₁ * coordProb p.2 i false) (condPairOr p i false)
    have h1 := ih₁ (w₀ * (1 - coordProb p.1 i false)) (w₁ * (1 - coordProb p.2 i false))
      (condPairOr p i true)
    omega

theorem weightedErr_attachAtLeaves_le {m : ℕ} {g : PartialBoolFun m}
    {cont : ℝ → ℝ → DistPair m → DecisionTree (Fin m) Bool} {α : ℝ} (_hα : 0 ≤ α)
    (hcont : ∀ w₀ w₁ p, 0 ≤ w₀ → 0 ≤ w₁ → PairConsistentWith p g →
      weightedErr (cont w₀ w₁ p) w₀ w₁ p ≤ Real.sqrt (w₀ * w₁) * α)
    (S : DecisionTree (Fin m) Unit) {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    {p : DistPair m} (hp : PairConsistentWith p g) :
    weightedErr (attachAtLeaves cont S w₀ w₁ p) w₀ w₁ p ≤
      Real.sqrt (w₀ * w₁) * hellingerLeaf S p * α := by
  induction S generalizing w₀ w₁ p with
  | leaf u =>
    cases u
    simpa [attachAtLeaves, hellingerLeaf] using hcont w₀ w₁ p hw₀ hw₁ hp
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [attachAtLeaves, weightedErr, hellingerLeaf]
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    have hp₀ : 0 ≤ p₀ := coordProb_nonneg _ _ _
    have hp₀' : p₀ ≤ 1 := coordProb_le_one _ _ _
    have hp₁ : 0 ≤ p₁ := coordProb_nonneg _ _ _
    have hp₁' : p₁ ≤ 1 := coordProb_le_one _ _ _
    have h0 := ih₀ (w₀ := w₀ * p₀) (w₁ := w₁ * p₁) (by positivity) (by positivity)
      (hp.condPairOr i false)
    have h1 := ih₁ (w₀ := w₀ * (1 - p₀)) (w₁ := w₁ * (1 - p₁)) (by nlinarith) (by nlinarith)
      (hp.condPairOr i true)
    have hsq0 : Real.sqrt (w₀ * p₀ * (w₁ * p₁)) =
        Real.sqrt (w₀ * w₁) * Real.sqrt (p₀ * p₁) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hsq1 : Real.sqrt (w₀ * (1 - p₀) * (w₁ * (1 - p₁))) =
        Real.sqrt (w₀ * w₁) * Real.sqrt ((1 - p₀) * (1 - p₁)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hsq0] at h0
    rw [hsq1] at h1
    linarith

/-- Multi-round Hellinger shrinkage: for any `r : ℕ`, there exists a Boolean decision tree of depth
at most `r · ⌈3 χ(g)⌉` with `weightedErr T w₀ w₁ p ≤ √(w₀ w₁) · (1 - 1 / (12 χ(g)))^r`. -/
theorem exists_multiRound_tree {m : ℕ} {g : PartialBoolFun m}
    (hχ : 1 ≤ conflictComplexity g) (r : ℕ) :
    ∀ (w₀ w₁ : ℝ) (p : DistPair m), 0 ≤ w₀ → 0 ≤ w₁ → PairConsistentWith p g →
      ∃ T : DecisionTree (Fin m) Bool,
        T.depth ≤ r * Nat.ceil (3 * conflictComplexity g) ∧
        weightedErr T w₀ w₁ p ≤
          Real.sqrt (w₀ * w₁) * (1 - 1 / (12 * conflictComplexity g)) ^ r := by
  set χ := conflictComplexity g
  set d := Nat.ceil (3 * χ)
  set γ := 1 - 1 / (12 * χ)
  have hγ0 : 0 ≤ γ := by
    have : 1 / (12 * χ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  induction r with
  | zero =>
    intro w₀ w₁ p hw₀ hw₁ _
    refine ⟨.leaf (decide (w₀ < w₁)), by simp, ?_⟩
    simp only [pow_zero, mul_one]
    by_cases hlt : w₀ < w₁
    · simp only [hlt, decide_true, weightedErr]
      have hsq : w₀ ^ 2 ≤ w₀ * w₁ := by nlinarith
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (Real.sqrt_nonneg _)
    · simp only [hlt, decide_false, weightedErr]
      have hle : w₁ ≤ w₀ := not_lt.mp hlt
      have hsq : w₁ ^ 2 ≤ w₀ * w₁ := by nlinarith
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (Real.sqrt_nonneg _)
  | succ r ih =>
    intro w₀ w₁ p hw₀ hw₁ hp
    obtain ⟨S, hSd, hShell⟩ := exists_oneRound_hellinger_shrink hχ hp
    classical
    let cont : ℝ → ℝ → DistPair m → DecisionTree (Fin m) Bool := fun u₀ u₁ q =>
      if h : 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ PairConsistentWith q g then
        Classical.choose (ih u₀ u₁ q h.1 h.2.1 h.2.2)
      else .leaf false
    have hcont_depth : ∀ u₀ u₁ q, (cont u₀ u₁ q).depth ≤ r * d := by
      intro u₀ u₁ q
      dsimp only [cont]
      split_ifs with h
      · exact (Classical.choose_spec (ih u₀ u₁ q h.1 h.2.1 h.2.2)).1
      · simp
    have hcont_err : ∀ u₀ u₁ q, 0 ≤ u₀ → 0 ≤ u₁ → PairConsistentWith q g →
        weightedErr (cont u₀ u₁ q) u₀ u₁ q ≤ Real.sqrt (u₀ * u₁) * γ ^ r := by
      intro u₀ u₁ q hu₀ hu₁ hq
      dsimp only [cont]
      rw [dite_eq_left ⟨hu₀, hu₁, hq⟩]
      exact (Classical.choose_spec (ih u₀ u₁ q hu₀ hu₁ hq)).2
    refine ⟨attachAtLeaves cont S w₀ w₁ p, ?_, ?_⟩
    · calc (attachAtLeaves cont S w₀ w₁ p).depth ≤ S.depth + r * d :=
            depth_attachAtLeaves_le hcont_depth S w₀ w₁ p
        _ ≤ d + r * d := Nat.add_le_add_right hSd _
        _ = (r + 1) * d := by ring
    · have herr := weightedErr_attachAtLeaves_le (pow_nonneg hγ0 r) hcont_err S hw₀ hw₁ hp
      calc weightedErr (attachAtLeaves cont S w₀ w₁ p) w₀ w₁ p
          ≤ Real.sqrt (w₀ * w₁) * hellingerLeaf S p * γ ^ r := herr
        _ ≤ Real.sqrt (w₀ * w₁) * γ * γ ^ r := by
            gcongr
        _ = Real.sqrt (w₀ * w₁) * γ ^ (r + 1) := by ring

/-- Elementary inequality `(1 - x)^r ≤ 1 / (1 + r x)` for `x ∈ [0, 1]`. -/
private theorem one_sub_pow_le_inv_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    (1 - x) ^ r ≤ 1 / (1 + r * x) := by
  have h1 : 1 - x ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hpow : (1 - x) ^ r ≤ (1 / (1 + x)) ^ r :=
    pow_le_pow_left₀ (by linarith) h1 r
  have hbern : 1 + (r : ℝ) * x ≤ (1 + x) ^ r := one_add_mul_le_pow (by linarith) r
  have hinv : (1 / (1 + x)) ^ r ≤ 1 / (1 + r * x) := by
    rw [one_div, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hbern
  exact hpow.trans hinv

/-! ### Main lower bounds on conflict and max-conflict complexity -/

/-- Quantitative upper bound `R_{1/3}(g) ≤ 52 · χ(g)²` for every partial Boolean function `g`. -/
theorem randQueryComplexity_le_mul_conflictComplexity_sq {m : ℕ} (g : PartialBoolFun m) :
    (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel : ℝ) ≤ 52 * (conflictComplexity g) ^ 2 := by
  by_cases hnonconst : ∃ x₀ x₁, g x₀ = some false ∧ g x₁ = some true
  · obtain ⟨x₀, x₁, hx₀, hx₁⟩ := hnonconst
    have hχ : 1 ≤ conflictComplexity g := one_le_conflictComplexity hx₀ hx₁
    set χ := conflictComplexity g
    set d := Nat.ceil (3 * χ)
    set r := Nat.ceil (12 * χ)
    have hdepth_bound : ((r * d : ℕ) : ℝ) ≤ 52 * χ ^ 2 := by
      have hd_le : (d : ℝ) ≤ 3 * χ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hr_le : (r : ℝ) ≤ 12 * χ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hd_le4 : (d : ℝ) ≤ 4 * χ := by linarith
      have hr_le13 : (r : ℝ) ≤ 13 * χ := by linarith
      push_cast
      nlinarith
    suffices hR : randQueryComplexity (1 / 3 : ℝ≥0) g.toRel ≤ r * d by
      exact (Nat.cast_le.mpr hR).trans hdepth_bound
    rw [randQueryComplexity_le_iff_forall_dist g.toRel_total]
    intro ν
    -- Convert `ν : StdSimplex ℝ (Fin m → Bool)` to `PMF (Fin m → Bool)`
    let μ : PMF (Fin m → Bool) := PMF.ofStdSimplex ν
    have hμ_apply (x : Fin m → Bool) : (μ x).toReal = ν.weights x := by
      simp [μ, PMF.ofStdSimplex, ENNReal.toReal_ofReal (ν.weights_nonneg x)]
    let w₀ := pmfMass μ (fun x => g x = some false)
    let w₁ := pmfMass μ (fun x => g x = some true)
    have hw₀_nn : 0 ≤ w₀ := pmfMass_nonneg μ _
    have hw₁_nn : 0 ≤ w₁ := pmfMass_nonneg μ _
    have hw_sum : w₀ + w₁ ≤ 1 := by
      unfold w₀ w₁ pmfMass
      rw [← Finset.sum_add_distrib]
      calc ∑ x : Fin m → Bool,
            ((if g x = some false then (μ x).toReal else 0) +
              (if g x = some true then (μ x).toReal else 0))
          ≤ ∑ x : Fin m → Bool, (μ x).toReal := by
            refine Finset.sum_le_sum fun x _ => ?_
            cases g x with
            | none => simp [ENNReal.toReal_nonneg]
            | some b => cases b <;> simp
        _ = 1 := PMF.sum_toReal μ
    -- Handle degenerate weight cases where a constant tree already has error `0`
    by_cases hw₀_pos : 0 < w₀
    · by_cases hw₁_pos : 0 < w₁
      · let μ₀ := condPMF μ (fun x => g x = some false) hw₀_pos
        let μ₁ := condPMF μ (fun x => g x = some true) hw₁_pos
        have hp : PairConsistentWith (μ₀, μ₁) g :=
          ⟨fun x hx => (condPMF_support_subset μ _ hw₀_pos hx).2,
            fun x hx => (condPMF_support_subset μ _ hw₁_pos hx).2⟩
        obtain ⟨T, hTd, hTerr⟩ := exists_multiRound_tree hχ r w₀ w₁ (μ₀, μ₁) hw₀_nn hw₁_nn hp
        have herr_eq : relDistError T ν g.toRel = weightedErr T w₀ w₁ (μ₀, μ₁) := by
          rw [weightedErr_eq_sum T w₀ w₁ hw₀_nn hw₁_nn (μ₀, μ₁)]
          unfold relDistError StdSimplex.errorProb
          rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
          have hpart0 : w₀ * (∑ x, if T.eval x = true then (μ₀ x).toReal else 0) =
              ∑ x, if g x = some false ∧ T.eval x = true then (μ x).toReal else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [condPMF_apply_toReal]
            by_cases h1 : g x = some false
            · by_cases h2 : T.eval x = true
              · simp only [h1, h2, and_self, ↓reduceIte]
                exact mul_div_cancel₀ _ hw₀_pos.ne'
              · simp [h1, h2]
            · simp [h1]
          have hpart1 : w₁ * (∑ x, if T.eval x = false then (μ₁ x).toReal else 0) =
              ∑ x, if g x = some true ∧ T.eval x = false then (μ x).toReal else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [condPMF_apply_toReal]
            by_cases h1 : g x = some true
            · by_cases h2 : T.eval x = false
              · simp only [h1, h2, and_self, ↓reduceIte]
                exact mul_div_cancel₀ _ hw₁_pos.ne'
              · simp [h1, h2]
            · simp [h1]
          rw [hpart0, hpart1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hμ_apply x]
          cases hgx : g x with
          | none => simp [PartialBoolFun.toRel, hgx]
          | some b =>
            cases b <;> cases ht : T.eval x <;> simp [PartialBoolFun.toRel, hgx, ht]
        have hsqrt_le : Real.sqrt (w₀ * w₁) ≤ 1 / 2 := by
          have hsq : w₀ * w₁ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (w₀ - w₁)]
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (by norm_num)
        have hpow_le : (1 - 1 / (12 * χ)) ^ r ≤ 1 / 2 := by
          have hx0 : 0 ≤ 1 / (12 * χ) := by positivity
          have hx1 : 1 / (12 * χ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hr_ge : 12 * χ ≤ (r : ℝ) := Nat.le_ceil _
          have hprod : 1 ≤ (r : ℝ) * (1 / (12 * χ)) := by
            rw [mul_one_div, one_le_div (by linarith)]
            exact hr_ge
          refine (one_sub_pow_le_inv_add hx0 hx1 r).trans ?_
          rw [one_div_le_one_div (by linarith) (by norm_num)]
          linarith
        have hdist_le : relDistError T ν g.toRel ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
          rw [herr_eq]
          have h1 : weightedErr T w₀ w₁ (μ₀, μ₁) ≤ (1 / 2) * (1 / 2) :=
            hTerr.trans (mul_le_mul hsqrt_le hpow_le
              (pow_nonneg (by
                have : 1 / (12 * χ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith) r)
              (by norm_num))
          push_cast
          linarith
        exact (distQueryComplexity_le_depth hdist_le).trans hTd
      · -- `w₁ = 0`: `leaf false` has error `0` on `ν`
        have hw₁0 : w₁ = 0 := le_antisymm (not_lt.mp hw₁_pos) hw₁_nn
        have herr0 : relDistError (.leaf false) ν g.toRel ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
          have hle : relDistError (.leaf false) ν g.toRel ≤ w₁ := by
            unfold relDistError StdSimplex.errorProb w₁ pmfMass
            rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← hμ_apply x]
            cases hgx : g x with
            | none => simp [PartialBoolFun.toRel, hgx]
            | some b => cases b <;> simp [PartialBoolFun.toRel, hgx]
          rw [hw₁0] at hle
          exact hle.trans (NNReal.coe_nonneg _)
        exact (distQueryComplexity_le_depth herr0).trans (Nat.zero_le _)
    · -- `w₀ = 0`: `leaf true` has error `0` on `ν`
      have hw₀0 : w₀ = 0 := le_antisymm (not_lt.mp hw₀_pos) hw₀_nn
      have herr0 : relDistError (.leaf true) ν g.toRel ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
        have hle : relDistError (.leaf true) ν g.toRel ≤ w₀ := by
          unfold relDistError StdSimplex.errorProb w₀ pmfMass
          rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← hμ_apply x]
          cases hgx : g x with
          | none => simp [PartialBoolFun.toRel, hgx]
          | some b => cases b <;> simp [PartialBoolFun.toRel, hgx]
        rw [hw₀0] at hle
        exact hle.trans (NNReal.coe_nonneg _)
      exact (distQueryComplexity_le_depth herr0).trans (Nat.zero_le _)
  · -- `g` is constant on valid inputs, so `R_{1/3}(g) = 0`
    push Not at hnonconst
    have hR0 : randQueryComplexity (1 / 3 : ℝ≥0) g.toRel = 0 := by
      by_cases hex0 : ∃ x₀, g x₀ = some false
      · obtain ⟨x₀, hx₀⟩ := hex0
        have hcomp : TreeComputesRel (DecisionTree.leaf false) g.toRel := by
          intro x
          cases hgx : g x with
          | none => simp [PartialBoolFun.toRel, hgx]
          | some b =>
            cases b with
            | false => simp [PartialBoolFun.toRel, hgx]
            | true => exact absurd hgx (hnonconst x₀ x hx₀)
        have hle : randQueryComplexity (1 / 3 : ℝ≥0) g.toRel ≤
            RandomizedDecisionTree.depth
              (StdSimplex.single (.leaf false) : RandomizedDecisionTree _ _) :=
          randQueryComplexity_le_depth fun x => by
            have herr :
                relRandError (StdSimplex.single (DecisionTree.leaf false)) g.toRel x = 0 :=
              StdSimplex.errorProb_single_of_pos
                (Acc := fun T : DecisionTree (Fin m) Bool => g.toRel x (T.eval x))
                (a := .leaf false) (hcomp x)
            rw [herr]
            exact NNReal.coe_nonneg _
        simpa using hle
      · push Not at hex0
        have hcomp : TreeComputesRel (DecisionTree.leaf true) g.toRel := by
          intro x
          cases hgx : g x with
          | none => simp [PartialBoolFun.toRel, hgx]
          | some b =>
            cases b with
            | false => exact absurd hgx (hex0 x)
            | true => simp [PartialBoolFun.toRel, hgx]
        have hle : randQueryComplexity (1 / 3 : ℝ≥0) g.toRel ≤
            RandomizedDecisionTree.depth
              (StdSimplex.single (.leaf true) : RandomizedDecisionTree _ _) :=
          randQueryComplexity_le_depth fun x => by
            have herr :
                relRandError (StdSimplex.single (DecisionTree.leaf true)) g.toRel x = 0 :=
              StdSimplex.errorProb_single_of_pos
                (Acc := fun T : DecisionTree (Fin m) Bool => g.toRel x (T.eval x))
                (a := .leaf true) (hcomp x)
            rw [herr]
            exact NNReal.coe_nonneg _
        simpa using hle
    rw [hR0, Nat.cast_zero]
    positivity

/-- Main theorem (`χ(g) ∈ Ω(√R_{1/3}(g))`): for every partial Boolean function
`g : {0,1}^m → {0,1,*}`, `(1 / √52) · √(R_{1/3}(g)) ≤ χ(g)`. -/
theorem sqrt_randQueryComplexity_le_conflictComplexity {m : ℕ} (g : PartialBoolFun m) :
    (1 / Real.sqrt 52) * Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel) ≤
      conflictComplexity g := by
  have h := randQueryComplexity_le_mul_conflictComplexity_sq g
  have hχ : 0 ≤ conflictComplexity g := conflictComplexity_nonneg g
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hχ] at hsqrt
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- Main theorem (`χ̄(g) ∈ Ω(√R_{1/3}(g))`): for every partial Boolean function
`g : {0,1}^m → {0,1,*}`, `(1 / √52) · √(R_{1/3}(g)) ≤ χ̄(g)`. -/
theorem sqrt_randQueryComplexity_le_maxConflictComplexity {m : ℕ} (g : PartialBoolFun m) :
    (1 / Real.sqrt 52) * Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel) ≤
      maxConflictComplexity g :=
  (sqrt_randQueryComplexity_le_conflictComplexity g).trans
    (conflictComplexity_le_maxConflictComplexity g)

end CslibFrontier.Computability.QueryComplexity.MaxConflict
