module

public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Moment Bounds for Time-Varying Expander Walks

Proves an elementary exponential moment (moment generating function) upper bound for sums of
time-varying Boolean observables evaluated along random walks on regular spectral expanders,
represented via `Cslib.RotationMap`.

The proof tracks the squared weighted Euclidean norm `(𝔼 x)^2 + λ · Var(x)` across walk steps
through an exact `2 × 2` symmetric quadratic form inequality and yields
`𝔼[α^(∑_{k ≤ t} f_k(X_k))] ≤ exp (2 (α - 1) ∑_{k ≤ t} 𝔼[f_k])` whenever `α ≥ 1` and
`α · λ(G) ≤ 1 / 2`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Expander

open Finset
open Cslib.RotationMap
open scoped BigOperators

private theorem two_by_two_step_sq {A B C ρ a Z : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hC0 : 0 ≤ C) (hC1 : C ≤ 1 / 2)
    (hρ : ρ = A + 2 * B ^ 2) :
    (A * a + B * Z) ^ 2 + (B * a + C * Z) ^ 2 ≤ ρ ^ 2 * (a ^ 2 + Z ^ 2) := by
  rcases hB.eq_or_lt with rfl | hBpos
  · subst hρ
    have : A ^ 2 - C ^ 2 ≥ 0 := by nlinarith
    nlinarith [sq_nonneg Z]
  set q₁ : ℝ := ρ ^ 2 - A ^ 2 - B ^ 2
  set q₂ : ℝ := ρ ^ 2 - B ^ 2 - C ^ 2
  set q₁₂ : ℝ := B * (A + C)
  have hq₁_pos : 0 < q₁ := by
    have : q₁ = B ^ 2 * (4 * A + 4 * B ^ 2 - 1) := by simp only [q₁, hρ]; ring
    rw [this]
    exact mul_pos (sq_pos_of_pos hBpos) (by nlinarith)
  have hdet : 0 ≤ q₁ * q₂ - q₁₂ ^ 2 := by
    have hid : q₁ * q₂ - q₁₂ ^ 2 =
        ((ρ - A) * (ρ - C) - B ^ 2) * ((ρ + A) * (ρ + C) - B ^ 2) := by
      simp only [q₁, q₂, q₁₂]; ring
    rw [hid]
    have hρ1 : 1 ≤ ρ := by nlinarith [sq_nonneg B]
    exact mul_nonneg (by nlinarith) (by nlinarith)
  have hkey : q₁ * (ρ ^ 2 * (a ^ 2 + Z ^ 2) - (A * a + B * Z) ^ 2 - (B * a + C * Z) ^ 2) =
      (q₁ * a - q₁₂ * Z) ^ 2 + (q₁ * q₂ - q₁₂ ^ 2) * Z ^ 2 := by
    simp only [q₁, q₂, q₁₂]; ring
  have hnn : 0 ≤ q₁ * (ρ ^ 2 * (a ^ 2 + Z ^ 2) - (A * a + B * Z) ^ 2 - (B * a + C * Z) ^ 2) := by
    rw [hkey]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  nlinarith

private theorem expect_sub_expect_sq_le_const {V : Type*} [Fintype V] [Nonempty V]
    (g : V → ℝ) (c : ℝ) :
    𝔼 v, (g v - 𝔼 u, g u) ^ 2 ≤ 𝔼 v, (g v - c) ^ 2 := by
  set m := 𝔼 u, g u
  have hb : 𝔼 v, (g v - m) = 0 := Fintype.expect_balance g
  have hpt : ∀ v, (g v - c) ^ 2 = (g v - m) ^ 2 + 2 * (m - c) * (g v - m) + (m - c) ^ 2 :=
    fun _ => by ring
  simp only [hpt, expect_add_distrib, ← mul_expect, hb, mul_zero, add_zero, Fintype.expect_const]
  linarith [sq_nonneg (m - c)]

private theorem walk_step_norm_sq {V D : Type*} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
    (G : Cslib.RotationMap V D) (f : V → Bool) {α : ℝ} (hα : 1 ≤ α)
    (hαℓ : α * G.spectralExpansion ≤ 1 / 2)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    let P : V → ℝ := fun v => 1 + (α - 1) * ((f v).toNat : ℝ)
    let μ : ℝ := 𝔼 v, ((f v).toNat : ℝ)
    let ℓ : ℝ := G.spectralExpansion
    let ρ : ℝ := 1 + ((α - 1) + 2 * (α - 1) ^ 2 * ℓ) * μ
    let x' : V → ℝ := fun v => P v * G.walk x v
    (𝔼 v, x' v) ^ 2 + ℓ * 𝔼 v, (x' v - 𝔼 u, x' u) ^ 2 ≤
      ρ ^ 2 * ((𝔼 v, x v) ^ 2 + ℓ * 𝔼 v, (x v - 𝔼 u, x u) ^ 2) := by
  intro P μ ℓ ρ x'
  set δ : ℝ := α - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  have hℓ : 0 ≤ ℓ := G.spectralExpansion_nonneg
  have hμ : 0 ≤ μ := expect_nonneg fun _ _ => Nat.cast_nonneg _
  set a : ℝ := 𝔼 u, x u
  have ha : 0 ≤ a := expect_nonneg fun v _ => hx v
  set Y : ℝ := √(𝔼 v, (x v - a) ^ 2)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  set Z : ℝ := √ℓ * Y
  have hZ : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) hY
  set w : V → ℝ := G.walk fun v => x v - a
  have hy0 : 𝔼 v, (x v - a) = 0 := Fintype.expect_balance x
  have hw0 : 𝔼 v, w v = 0 := G.expect_walk_eq_zero hy0
  have hwx : ∀ v, G.walk x v = a + w v := fun v => by
    have hsplit : x = (fun _ => a) + fun u => x u - a := funext fun _ => by simp
    rw [hsplit, map_add, G.walk_const]; rfl
  have hw_sq : 𝔼 v, w v ^ 2 ≤ (ℓ * Y) ^ 2 := by
    have h := G.expect_walk_sq_le_spectralExpansion_sq_mul hy0
    rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact h
  have hw_rms : √(𝔼 v, w v ^ 2) ≤ ℓ * Y := by
    rw [← Real.sqrt_sq (mul_nonneg hℓ hY)]
    exact Real.sqrt_le_sqrt hw_sq
  have hP_nn : ∀ v, 0 ≤ P v := fun v => by dsimp only [P]; positivity
  have hP_le : ∀ v, P v ≤ α := fun v => by
    cases hfv : f v
    · simp [P, hfv, hα]
    · simp [P, hfv]
  have hP_mean : 𝔼 v, P v = 1 + δ * μ := by
    simp only [P, δ, μ, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hP1_sq : 𝔼 v, (P v - 1) ^ 2 = δ ^ 2 * μ := by
    have hpt : ∀ v, (P v - 1) ^ 2 = δ ^ 2 * ((f v).toNat : ℝ) := fun v => by
      dsimp only [P, δ]; cases f v <;> simp
    simp only [hpt, ← mul_expect, μ]
  have hP1_rms : √(𝔼 v, (P v - 1) ^ 2) = δ * √μ := by
    rw [hP1_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ]
  have hx'_nn : ∀ v, 0 ≤ x' v := fun v =>
    mul_nonneg (hP_nn v) (expect_nonneg fun _ _ => hx _)
  set a' : ℝ := 𝔼 v, x' v
  have ha' : 0 ≤ a' := expect_nonneg fun v _ => hx'_nn v
  have ha'_le : a' ≤ (1 + δ * μ) * a + (δ * √(ℓ * μ)) * Z := by
    have hsplit : a' = (𝔼 v, P v) * a + 𝔼 v, (P v - 1) * w v := by
      simp only [a', x', hwx, mul_add, sub_mul, one_mul, expect_add_distrib, expect_sub_distrib,
        hw0, ← expect_mul]
      ring
    rw [hsplit, hP_mean]
    have hcs : 𝔼 v, (P v - 1) * w v ≤ (δ * √(ℓ * μ)) * Z := by
      have h1 := Real.expect_mul_le_sqrt_mul_sqrt univ (fun v => P v - 1) w
      have h2 : √(𝔼 v, (P v - 1) ^ 2) * √(𝔼 v, w v ^ 2) ≤ (δ * √μ) * (ℓ * Y) := by
        rw [hP1_rms]
        exact mul_le_mul_of_nonneg_left hw_rms (by positivity)
      have h3 : (δ * √μ) * (ℓ * Y) = (δ * √(ℓ * μ)) * Z := by
        dsimp only [Z]
        rw [Real.sqrt_mul hℓ]
        have hsq : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt hℓ
        calc (δ * √μ) * (ℓ * Y) = (δ * √μ) * ((√ℓ * √ℓ) * Y) := by rw [hsq]
          _ = (δ * (√ℓ * √μ)) * (√ℓ * Y) := by ring
      exact (h1.trans h2).trans_eq h3
    linarith
  set Y' : ℝ := √(𝔼 v, (x' v - a') ^ 2)
  have hY' : 0 ≤ Y' := Real.sqrt_nonneg _
  have hY'_le : Y' ≤ (δ * √μ) * a + (α * ℓ) * Y := by
    have hsq : 𝔼 v, (x' v - a) ^ 2 ≤ (1 * (δ * √μ * a) + 1 * (α * (ℓ * Y))) ^ 2 * 1 := by
      have hpt : ∀ v, x' v - a = 1 * (a * (P v - 1)) + 1 * (P v * w v) := fun v => by
        dsimp only [x']; rw [hwx]; ring
      simp only [hpt]
      refine Fintype.expect_add_sq_le zero_le_one zero_le_one (by positivity) (by positivity)
        zero_le_one ?_ ?_
      · apply le_of_eq
        calc 𝔼 v, (a * (P v - 1)) ^ 2 = a ^ 2 * 𝔼 v, (P v - 1) ^ 2 := by
              simp only [mul_pow, ← mul_expect]
          _ = a ^ 2 * (δ ^ 2 * μ) := by rw [hP1_sq]
          _ = (δ * √μ * a) ^ 2 * 1 := by rw [mul_pow, mul_pow, Real.sq_sqrt hμ]; ring
      · calc 𝔼 v, (P v * w v) ^ 2 ≤ 𝔼 v, (α ^ 2 * w v ^ 2) := by
              refine expect_le_expect fun v _ => ?_
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hP_nn v) (hP_le v) 2) (sq_nonneg _)
          _ = α ^ 2 * 𝔼 v, w v ^ 2 := by rw [← mul_expect]
          _ ≤ α ^ 2 * (ℓ * Y) ^ 2 := mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
          _ = (α * (ℓ * Y)) ^ 2 * 1 := by ring
    calc Y' ≤ √(𝔼 v, (x' v - a) ^ 2) := Real.sqrt_le_sqrt (expect_sub_expect_sq_le_const x' a)
      _ ≤ √((1 * (δ * √μ * a) + 1 * (α * (ℓ * Y))) ^ 2 * 1) := Real.sqrt_le_sqrt hsq
      _ = (δ * √μ) * a + (α * ℓ) * Y := by rw [mul_one, Real.sqrt_sq (by positivity)]; ring
  set Z' : ℝ := √ℓ * Y'
  have hZ' : 0 ≤ Z' := mul_nonneg (Real.sqrt_nonneg _) hY'
  have hZ'_le : Z' ≤ (δ * √(ℓ * μ)) * a + (α * ℓ) * Z := by
    have hmul := mul_le_mul_of_nonneg_left hY'_le (Real.sqrt_nonneg ℓ)
    refine hmul.trans_eq ?_
    dsimp only [Z]
    rw [Real.sqrt_mul hℓ]; ring
  have hstep := two_by_two_step_sq (A := 1 + δ * μ) (B := δ * √(ℓ * μ)) (C := α * ℓ) (ρ := ρ)
    (a := a) (Z := Z) (by nlinarith) (by positivity) (by positivity) hαℓ
    (by simp only [ρ, δ]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ hμ)]; ring)
  have hZ'_sq : Z' ^ 2 = ℓ * 𝔼 v, (x' v - a') ^ 2 := by
    dsimp only [Z', Y']
    rw [mul_pow, Real.sq_sqrt hℓ, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  have hZ_sq : Z ^ 2 = ℓ * 𝔼 v, (x v - a) ^ 2 := by
    dsimp only [Z, Y]
    rw [mul_pow, Real.sq_sqrt hℓ, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  have hsum_le : a' ^ 2 + Z' ^ 2 ≤
      ((1 + δ * μ) * a + (δ * √(ℓ * μ)) * Z) ^ 2 + ((δ * √(ℓ * μ)) * a + (α * ℓ) * Z) ^ 2 :=
    add_le_add (pow_le_pow_left₀ ha' ha'_le 2) (pow_le_pow_left₀ hZ' hZ'_le 2)
  calc a' ^ 2 + ℓ * 𝔼 v, (x' v - a') ^ 2 = a' ^ 2 + Z' ^ 2 := by rw [hZ'_sq]
    _ ≤ ρ ^ 2 * (a ^ 2 + Z ^ 2) := hsum_le.trans hstep
    _ = ρ ^ 2 * (a ^ 2 + ℓ * 𝔼 v, (x v - a) ^ 2) := by rw [hZ_sq]

private theorem weightedWalk_nonneg {V D : Type*} [Fintype D] (G : Cslib.RotationMap V D)
    (t : ℕ) {P : ℕ → V → ℝ} (hP : ∀ k v, 0 ≤ P k v) (v : V) :
    0 ≤ G.weightedWalk t P v := by
  induction t generalizing P v with
  | zero => exact hP 0 v
  | succ t ih =>
    rw [weightedWalk_succ, Pi.mul_apply, walk_apply]
    exact mul_nonneg (hP 0 v) (expect_nonneg fun _ _ => ih (fun k => hP (k + 1)) _)

/-- Exponential moment bound for sums of time-varying Boolean observables along random walks on a
regular spectral expander `G : Cslib.RotationMap V D`: whenever `α ≥ 1` and
`α · G.spectralExpansion ≤ 1 / 2`,
`𝔼[α ^ (∑_{k ≤ t} f_k(X_k))] ≤ exp (2 (α - 1) ∑_{k ≤ t} 𝔼[f_k])`. -/
theorem expect_pow_sum_walkAt_le {V D : Type*} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
    (G : Cslib.RotationMap V D) (f : ℕ → V → Bool) {α : ℝ} (hα : 1 ≤ α)
    (hαℓ : α * G.spectralExpansion ≤ 1 / 2) (t : ℕ) :
    𝔼 p : V × (Fin t → D),
        α ^ (∑ k ∈ Finset.range (t + 1), (f k (G.walkAt p k)).toNat) ≤
      Real.exp (2 * (α - 1) * ∑ k ∈ Finset.range (t + 1), 𝔼 v : V, ((f k v).toNat : ℝ)) := by
  set ℓ : ℝ := G.spectralExpansion
  have hℓ : 0 ≤ ℓ := G.spectralExpansion_nonneg
  set δ : ℝ := α - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  let P : (ℕ → V → Bool) → ℕ → V → ℝ := fun g k v => 1 + δ * ((g k v).toNat : ℝ)
  let ρ : (ℕ → V → Bool) → ℕ → ℝ :=
    fun g k => 1 + (δ + 2 * δ ^ 2 * ℓ) * 𝔼 v : V, ((g k v).toNat : ℝ)
  have hP_nn : ∀ g k v, 0 ≤ P g k v := fun g k v => by dsimp only [P]; positivity
  have hρ_nn : ∀ g k, 0 ≤ ρ g k := fun g k => by
    dsimp only [ρ]
    have : 0 ≤ 𝔼 v : V, ((g k v).toNat : ℝ) := expect_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have hnorm_ind : ∀ (m : ℕ) (g : ℕ → V → Bool),
      (𝔼 v, G.weightedWalk m (P g) v) ^ 2 +
          ℓ * 𝔼 v, (G.weightedWalk m (P g) v - 𝔼 u, G.weightedWalk m (P g) u) ^ 2 ≤
        (∏ k ∈ Finset.range (m + 1), ρ g k) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [weightedWalk_zero, Nat.zero_add, Finset.range_one, Finset.prod_singleton]
      set μ0 : ℝ := 𝔼 v : V, ((g 0 v).toNat : ℝ)
      have hμ0 : 0 ≤ μ0 := expect_nonneg fun _ _ => Nat.cast_nonneg _
      have hmean : 𝔼 v, P g 0 v = 1 + δ * μ0 := by
        simp only [P, μ0, expect_add_distrib, Fintype.expect_const, ← mul_expect]
      have hvar : 𝔼 v, (P g 0 v - 𝔼 u, P g 0 u) ^ 2 ≤ δ ^ 2 * μ0 := by
        refine (expect_sub_expect_sq_le_const (P g 0) 1).trans_eq ?_
        have hpt : ∀ v, (P g 0 v - 1) ^ 2 = δ ^ 2 * ((g 0 v).toNat : ℝ) := fun v => by
          dsimp only [P]; cases g 0 v <;> simp
        simp only [hpt, ← mul_expect, μ0]
      rw [hmean]
      have h1 : (1 + δ * μ0) ^ 2 + ℓ * 𝔼 v, (P g 0 v - (1 + δ * μ0)) ^ 2 ≤
          (1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0 := by
        have := mul_le_mul_of_nonneg_left hvar hℓ
        rw [hmean] at this
        linarith
      refine h1.trans ?_
      dsimp only [ρ]
      change (1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0 ≤ (1 + (δ + 2 * δ ^ 2 * ℓ) * μ0) ^ 2
      have hdiff : (1 + (δ + 2 * δ ^ 2 * ℓ) * μ0) ^ 2 - ((1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0) =
          3 * (δ ^ 2 * ℓ * μ0) + 4 * (δ * μ0 * (δ ^ 2 * ℓ * μ0)) + 4 * (δ ^ 2 * ℓ * μ0) ^ 2 := by
        ring
      have hnn : 0 ≤ 3 * (δ ^ 2 * ℓ * μ0) + 4 * (δ * μ0 * (δ ^ 2 * ℓ * μ0)) +
          4 * (δ ^ 2 * ℓ * μ0) ^ 2 := by positivity
      linarith
    | succ m ih =>
      intro g
      have hshift : P (fun i => g (i + 1)) = fun i => P g (i + 1) := rfl
      have hstep := walk_step_norm_sq G (g 0) hα hαℓ
        (weightedWalk_nonneg G m (fun k v => hP_nn g (k + 1) v))
      have hih := ih (fun i => g (i + 1))
      rw [hshift] at hih
      rw [weightedWalk_succ]
      refine hstep.trans ?_
      calc (ρ g 0) ^ 2 *
            ((𝔼 v, G.weightedWalk m (fun i => P g (i + 1)) v) ^ 2 +
              ℓ * 𝔼 v, (G.weightedWalk m (fun i => P g (i + 1)) v -
                𝔼 u, G.weightedWalk m (fun i => P g (i + 1)) u) ^ 2)
          ≤ (ρ g 0) ^ 2 * (∏ k ∈ Finset.range (m + 1), ρ g (k + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hih (sq_nonneg _)
        _ = (ρ g 0 * ∏ k ∈ Finset.range (m + 1), ρ g (k + 1)) ^ 2 := by rw [mul_pow]
        _ = (∏ k ∈ Finset.range (m + 2), ρ g k) ^ 2 := by
            rw [mul_comm, ← Finset.prod_range_succ']
  have hmgf_eq :
      𝔼 p : V × (Fin t → D),
          α ^ (∑ k ∈ Finset.range (t + 1), (f k (G.walkAt p k)).toNat) =
        𝔼 v : V, G.weightedWalk t (P f) v := by
    rw [G.expect_weightedWalk]
    refine expect_congr rfl fun p _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [P, δ]
    cases f k (G.walkAt p k) <;> simp
  rw [hmgf_eq]
  have hmean_nn : 0 ≤ 𝔼 v, G.weightedWalk t (P f) v :=
    expect_nonneg fun v _ => weightedWalk_nonneg G t (hP_nn f) v
  have hvar_nn : 0 ≤ ℓ * 𝔼 v, (G.weightedWalk t (P f) v - 𝔼 u, G.weightedWalk t (P f) u) ^ 2 :=
    mul_nonneg hℓ (expect_nonneg fun _ _ => sq_nonneg _)
  have hsq_le : (𝔼 v, G.weightedWalk t (P f) v) ^ 2 ≤
      (∏ k ∈ Finset.range (t + 1), ρ f k) ^ 2 :=
    le_trans (le_add_of_nonneg_right hvar_nn) (hnorm_ind t f)
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range (t + 1), ρ f k :=
    Finset.prod_nonneg fun k _ => hρ_nn f k
  have hmean_le : 𝔼 v, G.weightedWalk t (P f) v ≤ ∏ k ∈ Finset.range (t + 1), ρ f k := by
    nlinarith
  have hρ_le_exp : ∀ k, ρ f k ≤ Real.exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
    intro k
    have hμk : 0 ≤ 𝔼 v : V, ((f k v).toNat : ℝ) := expect_nonneg fun _ _ => Nat.cast_nonneg _
    have h2δℓ : 2 * δ ^ 2 * ℓ ≤ δ := by
      have hδℓ : δ * ℓ ≤ 1 / 2 := by nlinarith
      nlinarith
    have hlin : ρ f k ≤ 1 + 2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ) := by
      dsimp only [ρ]; nlinarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ))])
  calc 𝔼 v, G.weightedWalk t (P f) v
      ≤ ∏ k ∈ Finset.range (t + 1), ρ f k := hmean_le
    _ ≤ ∏ k ∈ Finset.range (t + 1), Real.exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        gcongr with k _
        exact hρ_le_exp k
    _ = Real.exp (∑ k ∈ Finset.range (t + 1), 2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * δ * ∑ k ∈ Finset.range (t + 1), 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        rw [← Finset.mul_sum]

end CslibFrontier.Foundations.Combinatorics.Expander
