module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import CslibFrontier.Probability.SmallBias

import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Code
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Linear-Size Small-Bias Sample Spaces via Expander Parity Walks

Constructs explicit `O_ε(n)`-size `ε`-biased sample spaces over `BitString n` for every `ε > 0`
by composing a zero-padded Justesen binary linear code with constant-length parity walks on a
powered arithmetic expander graph.

## Main results

* `CslibFrontier.Probability.SmallBias.expect_walk_mul_walk_sq_le`: two-step spectral contraction
  bound `𝔼 v, (G.walk (f * G.walk x) v)^2 ≤ (μ^2 + 2 * λ^2) * 𝔼 v, x v ^ 2` for `{-1, +1}`-valued
  functions `f` with `|𝔼 f| ≤ μ` on a `λ`-expander `G`.
* `CslibFrontier.Probability.SmallBias.abs_expect_prod_walkAt_le`: exponential decay `ρ^m` of
  the parity-walk expectation `|𝔼 p, ∏_{i ≤ 2m} f (G.walkAt p i)|` when `μ^2 + 2 * λ^2 ≤ ρ^2`.
* `CslibFrontier.Probability.SmallBias.explicitSmallBias_linearSize`: for every `ε > 0`, there
  exists a constant `C` independent of `n` such that for every `n : ℕ`, there is an explicit
  `ε`-biased sample space `g : Fin M → BitString n` of size `1 ≤ M ≤ C * (n + 1)`.
-/

public section

namespace CslibFrontier.Probability.SmallBias

open Cslib Cslib.BitString Cslib.Code Cslib.RotationMap Finset
open scoped BigOperators

/-- Two-step spectral contraction lemma for parity walks on an expander: if `G` has spectral
expansion at most `lam ∈ [0, 1]` and `f : V → {-1, +1}` satisfies `|𝔼 v, f v| ≤ μ`, then
`𝔼 v, (G.walk (f * G.walk x) v)^2 ≤ (μ^2 + 2 * lam^2) * 𝔼 v, x v ^ 2`. -/
theorem expect_walk_mul_walk_sq_le {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) {f : V → ℝ} (hf_sq : ∀ v, f v ^ 2 = 1)
    {μ lam : ℝ} (hμ : |𝔼 v, f v| ≤ μ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlam : G.spectralExpansion ≤ lam)
    (x : V → ℝ) :
    𝔼 v, (G.walk (fun w ↦ f w * G.walk x w) v) ^ 2 ≤ (μ ^ 2 + 2 * lam ^ 2) * 𝔼 v, x v ^ 2 := by
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) hμ
  have hsq_exp : ∀ (a : V → ℝ),
      𝔼 v, a v ^ 2 = (𝔼 v, a v) ^ 2 + 𝔼 v, (a v - 𝔼 w, a w) ^ 2 := fun a ↦ by
    set c := 𝔼 w, a w
    have h1 : 𝔼 v, (a v - c) ^ 2 = 𝔼 v, a v ^ 2 - 2 * c * (𝔼 v, a v) + c ^ 2 := by
      have hexp : ∀ v, (a v - c) ^ 2 = a v ^ 2 - 2 * c * a v + c ^ 2 := fun v ↦ by ring
      simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib,
        ← Finset.mul_expect, Finset.expect_const (Finset.univ_nonempty (α := V))]
    rw [h1]; ring
  have hwalk_sq_decomp : ∀ (a : V → ℝ),
      𝔼 v, G.walk a v ^ 2 ≤ (𝔼 v, a v) ^ 2 + lam ^ 2 * 𝔼 v, (a v - 𝔼 w, a w) ^ 2 := fun a ↦ by
    set c := 𝔼 w, a w
    let a' : V → ℝ := fun v ↦ a v - c
    have ha'_zero : 𝔼 v, a' v = 0 := by
      dsimp only [a']
      rw [Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty (α := V)) c,
        sub_self]
    have ha_eq : a = (fun _ ↦ c) + a' := by funext v; simp [a']
    have hwa : G.walk a = (fun _ ↦ c) + G.walk a' := by
      rw [ha_eq, map_add, G.walk_const c]
    have hwa_zero : 𝔼 v, G.walk a' v = 0 := G.expect_walk_eq_zero ha'_zero
    have hwa_sq : 𝔼 v, G.walk a v ^ 2 = c ^ 2 + 𝔼 v, G.walk a' v ^ 2 := by
      have hterm : ∀ v, G.walk a v ^ 2 = c ^ 2 + 2 * c * G.walk a' v + G.walk a' v ^ 2 := fun v ↦ by
        rw [hwa]; simp only [Pi.add_apply]; ring
      simp_rw [hterm, Finset.expect_add_distrib, ← Finset.mul_expect,
        Finset.expect_const (Finset.univ_nonempty (α := V)), hwa_zero, mul_zero, add_zero]
    rw [hwa_sq]
    have hspec := G.expect_walk_sq_le_spectralExpansion_sq_mul ha'_zero
    have hlam_sq : G.spectralExpansion ^ 2 ≤ lam ^ 2 :=
      pow_le_pow_left₀ G.spectralExpansion_nonneg hlam 2
    have ha'_nn : 0 ≤ 𝔼 v, a' v ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  set c := 𝔼 w, x w
  let x' : V → ℝ := fun v ↦ x v - c
  have hx'_zero : 𝔼 v, x' v = 0 := by
    dsimp only [x']
    rw [Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty (α := V)) c, sub_self]
  have hx_eq : x = (fun _ ↦ c) + x' := by funext v; simp [x']
  have hwx : G.walk x = (fun _ ↦ c) + G.walk x' := by
    rw [hx_eq, map_add, G.walk_const c]
  let u : V → ℝ := fun w ↦ f w * G.walk x w
  have hu_sq : 𝔼 w, u w ^ 2 = 𝔼 w, G.walk x w ^ 2 := by
    refine Finset.expect_congr rfl fun w _ ↦ ?_
    simp only [u, mul_pow, hf_sq w, one_mul]
  have hu_le_x : 𝔼 w, u w ^ 2 ≤ 𝔼 v, x v ^ 2 := by
    rw [hu_sq]; exact G.expect_walk_sq_le x
  set d := 𝔼 w, u w
  have hd_eq : d = c * (𝔼 w, f w) + 𝔼 w, f w * G.walk x' w := by
    have hterm : ∀ w, u w = c * f w + f w * G.walk x' w := fun w ↦ by
      simp only [u, hwx, Pi.add_apply]; ring
    simp only [d]
    simp_rw [hterm, Finset.expect_add_distrib, ← Finset.mul_expect]
  have hcs_wx' : (𝔼 w, f w * G.walk x' w) ^ 2 ≤ lam ^ 2 * 𝔼 v, x' v ^ 2 := by
    have hcs : (𝔼 w, f w * G.walk x' w) ^ 2 ≤ (𝔼 w, f w ^ 2) * (𝔼 w, G.walk x' w ^ 2) := by
      have hN : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
    have hf1 : (𝔼 w, f w ^ 2) = 1 := by
      simp_rw [hf_sq]; exact Finset.expect_const (Finset.univ_nonempty (α := V)) 1
    have hspec := G.expect_walk_sq_le_spectralExpansion_sq_mul hx'_zero
    have hlam_sq : G.spectralExpansion ^ 2 ≤ lam ^ 2 :=
      pow_le_pow_left₀ G.spectralExpansion_nonneg hlam 2
    have hx'_nn : 0 ≤ 𝔼 v, x' v ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    rw [hf1, one_mul] at hcs
    nlinarith
  have hd_sq : d ^ 2 ≤ (μ ^ 2 + lam ^ 2) * 𝔼 v, x v ^ 2 := by
    have hx'_nn : 0 ≤ 𝔼 v, x' v ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    have hA : |c * (𝔼 w, f w)| ≤ μ * |c| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hμ (abs_nonneg c)
    have hB : |𝔼 w, f w * G.walk x' w| ≤ lam * Real.sqrt (𝔼 v, x' v ^ 2) := by
      have hsq : |𝔼 w, f w * G.walk x' w| ^ 2 ≤ (lam * Real.sqrt (𝔼 v, x' v ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hx'_nn]
        exact hcs_wx'
      exact le_of_sq_le_sq hsq (mul_nonneg hlam0 (Real.sqrt_nonneg _))
    have hd_abs : |d| ≤ μ * |c| + lam * Real.sqrt (𝔼 v, x' v ^ 2) := by
      rw [hd_eq]
      exact (abs_add_le _ _).trans (add_le_add hA hB)
    have hcs2 : (μ * |c| + lam * Real.sqrt (𝔼 v, x' v ^ 2)) ^ 2 ≤
        (μ ^ 2 + lam ^ 2) * (c ^ 2 + 𝔼 v, x' v ^ 2) := by
      have hnonneg : 0 ≤ (μ * Real.sqrt (𝔼 v, x' v ^ 2) - lam * |c|) ^ 2 := sq_nonneg _
      have hsqrt_sq : Real.sqrt (𝔼 v, x' v ^ 2) ^ 2 = 𝔼 v, x' v ^ 2 := Real.sq_sqrt hx'_nn
      have hcsq : |c| ^ 2 = c ^ 2 := sq_abs c
      nlinarith
    have h1 : d ^ 2 ≤ (μ * |c| + lam * Real.sqrt (𝔼 v, x' v ^ 2)) ^ 2 := by
      rw [← sq_abs d]
      exact pow_le_pow_left₀ (abs_nonneg d) hd_abs 2
    rw [hsq_exp x]
    exact h1.trans hcs2
  have hstep := hwalk_sq_decomp u
  have hus := hsq_exp u
  have hx_nn : 0 ≤ 𝔼 v, x v ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have h1sub : 0 ≤ 1 - lam ^ 2 := by nlinarith
  have hu'_eq : 𝔼 v, (u v - d) ^ 2 = 𝔼 v, u v ^ 2 - d ^ 2 := by linarith
  have h2 : d ^ 2 + lam ^ 2 * 𝔼 v, (u v - d) ^ 2 =
      (1 - lam ^ 2) * d ^ 2 + lam ^ 2 * 𝔼 v, u v ^ 2 := by
    rw [hu'_eq]; ring
  have h3 : (1 - lam ^ 2) * d ^ 2 + lam ^ 2 * 𝔼 v, u v ^ 2 ≤
      (1 - lam ^ 2) * ((μ ^ 2 + lam ^ 2) * 𝔼 v, x v ^ 2) + lam ^ 2 * 𝔼 v, x v ^ 2 := by
    nlinarith [sq_nonneg lam]
  have h4 : (1 - lam ^ 2) * (μ ^ 2 + lam ^ 2) + lam ^ 2 ≤ μ ^ 2 + 2 * lam ^ 2 := by
    nlinarith [sq_nonneg lam, sq_nonneg μ]
  nlinarith

/-- Parity-walk bias bound on an expander: for `G` with `G.spectralExpansion ≤ lam ∈ [0, 1]` and
`f : V → {-1, +1}` with `|𝔼 v, f v| ≤ μ` (`μ^2 + 2 * lam^2 ≤ ρ^2`, `0 ≤ ρ`), the expectation of
the product `∏ i ≤ 2*m, f (G.walkAt p i)` over uniform length-`2*m` walks `p` has magnitude at most
`ρ ^ m`. -/
theorem abs_expect_prod_walkAt_le {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) {f : V → ℝ} (hf_sq : ∀ v, f v ^ 2 = 1)
    {μ lam ρ : ℝ} (hμ : |𝔼 v, f v| ≤ μ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlam : G.spectralExpansion ≤ lam)
    (hρ0 : 0 ≤ ρ) (hρ : μ ^ 2 + 2 * lam ^ 2 ≤ ρ ^ 2) (m : ℕ) :
    |𝔼 p : V × (Fin (2 * m) → D), ∏ i ∈ range (2 * m + 1), f (G.walkAt p i)| ≤ ρ ^ m := by
  rw [← G.expect_weightedWalk (2 * m) (fun _ ↦ f)]
  have hsq : ∀ k : ℕ, 𝔼 v, (G.weightedWalk (2 * k) (fun _ ↦ f) v) ^ 2 ≤ (ρ ^ 2) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, weightedWalk_zero, pow_zero]
      simp_rw [hf_sq]
      exact le_of_eq (Finset.expect_const (Finset.univ_nonempty (α := V)) 1)
    | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, weightedWalk_succ, weightedWalk_succ]
      have hf_cancel : ∀ v,
          (f v * G.walk (fun w ↦ f w * G.walk (G.weightedWalk (2 * k) (fun _ ↦ f)) w) v) ^ 2 =
            (G.walk (fun w ↦ f w * G.walk (G.weightedWalk (2 * k) (fun _ ↦ f)) w) v) ^ 2 :=
        fun v ↦ by rw [mul_pow, hf_sq v, one_mul]
      change 𝔼 v, (f v * G.walk (fun w ↦ f w * G.walk (G.weightedWalk (2 * k) (fun _ ↦ f)) w) v) ^ 2
        ≤ (ρ ^ 2) ^ (k + 1)
      simp_rw [hf_cancel]
      have hstep := expect_walk_mul_walk_sq_le G hf_sq hμ hlam0 hlam1 hlam
        (G.weightedWalk (2 * k) (fun _ ↦ f))
      have hnn : 0 ≤ 𝔼 v, (G.weightedWalk (2 * k) (fun _ ↦ f) v) ^ 2 :=
        Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
      rw [pow_succ']
      calc
        𝔼 v, (G.walk (fun w ↦ f w * G.walk (G.weightedWalk (2 * k) (fun _ ↦ f)) w) v) ^ 2
            ≤ (μ ^ 2 + 2 * lam ^ 2) * 𝔼 v, (G.weightedWalk (2 * k) (fun _ ↦ f) v) ^ 2 := hstep
        _ ≤ ρ ^ 2 * 𝔼 v, (G.weightedWalk (2 * k) (fun _ ↦ f) v) ^ 2 :=
            mul_le_mul_of_nonneg_right hρ hnn
        _ ≤ ρ ^ 2 * (ρ ^ 2) ^ k := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
  have hcs : (𝔼 v, G.weightedWalk (2 * m) (fun _ ↦ f) v) ^ 2 ≤
      𝔼 v, (G.weightedWalk (2 * m) (fun _ ↦ f) v) ^ 2 := by
    have hN : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun _ ↦ (1 : ℝ)) (G.weightedWalk (2 * m) (fun _ ↦ f))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    rw [div_le_div_iff₀ (sq_pos_of_pos hN) hN]
    nlinarith
  have hpow_sq : (𝔼 v, G.weightedWalk (2 * m) (fun _ ↦ f) v) ^ 2 ≤ (ρ ^ m) ^ 2 := by
    calc
      (𝔼 v, G.weightedWalk (2 * m) (fun _ ↦ f) v) ^ 2
          ≤ (ρ ^ 2) ^ m := hcs.trans (hsq m)
      _ = (ρ ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  exact le_of_sq_le_sq (by rwa [sq_abs]) (pow_nonneg hρ0 m)

/-- Existence of a Justesen scale `s ≥ 1` for any `n : ℕ` with `n ≤ 16 * s * 2^(16*s - 1)` and
codeword length `32 * s * (2^(16*s) - 1) ≤ 2^21 * (n + 1)`. -/
private theorem exists_justesen_scale (n : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧
      n ≤ 16 * s * 2 ^ (16 * s - 1) ∧
      32 * s * (2 ^ (16 * s) - 1) ≤ 2 ^ 21 * (n + 1) := by
  let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ n ≤ 16 * s * 2 ^ (16 * s - 1)
  have hex : ∃ s, P s := by
    refine ⟨n + 1, by omega, ?_⟩
    have h1 : n + 1 ≤ 2 ^ (16 * (n + 1) - 1) :=
      le_trans (by omega : n + 1 ≤ 16 * (n + 1) - 1) (Nat.lt_two_pow_self.le)
    nlinarith
  classical
  let s := Nat.find hex
  have hs : P s := Nat.find_spec hex
  refine ⟨s, hs.1, hs.2, ?_⟩
  by_cases hs1 : s = 1
  · rw [hs1]; norm_num; omega
  · have hs2 : 2 ≤ s := by have := hs.1; omega
    have hlt : ¬ P (s - 1) := Nat.find_min hex (by omega)
    have hprev : 16 * (s - 1) * 2 ^ (16 * (s - 1) - 1) < n := by
      simp only [P] at hlt
      have hsge2 : 1 ≤ s - 1 := by omega
      exact lt_of_not_ge fun hle ↦ hlt ⟨hsge2, hle⟩
    have hstep_s : s ≤ 2 * (s - 1) := by omega
    have hpow_step : 2 ^ (16 * s) = 2 ^ 17 * 2 ^ (16 * (s - 1) - 1) := by
      rw [← pow_add]; congr 1; omega
    have hle1 : 32 * s * (2 ^ (16 * s) - 1) ≤ 32 * s * 2 ^ (16 * s) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hle2 : 32 * s * 2 ^ (16 * s) ≤ 2 ^ 19 * (16 * (s - 1) * 2 ^ (16 * (s - 1) - 1)) := by
      rw [hpow_step]
      have hmul : 32 * s * (2 ^ 17 * 2 ^ (16 * (s - 1) - 1)) ≤
          32 * (2 * (s - 1)) * (2 ^ 17 * 2 ^ (16 * (s - 1) - 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hstep_s)
      refine hmul.trans_eq ?_
      ring
    calc
      32 * s * (2 ^ (16 * s) - 1)
          ≤ 2 ^ 19 * (16 * (s - 1) * 2 ^ (16 * (s - 1) - 1)) := hle1.trans hle2
      _ ≤ 2 ^ 19 * n := Nat.mul_le_mul_left _ (le_of_lt hprev)
      _ ≤ 2 ^ 21 * (n + 1) := by nlinarith

/-- Explicit `O_ε(n)`-size `ε`-biased sample space over `BitString n`: for every `ε > 0`, there
exists a constant `C` independent of `n` such that for every `n : ℕ`, there is an explicit
`ε`-biased sample space `g : Fin M → BitString n` of size `1 ≤ M ≤ C * (n + 1)`, constructed via
constant-length parity walks on a powered `arithmeticExpander` over a zero-padded Justesen code. -/
theorem explicitSmallBias_linearSize {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ (M : ℕ) (_ : Nonempty (Fin M)) (g : Fin M → BitString n),
      M ≤ C * (n + 1) ∧ IsSmallBias ε ((Probability.PMF.uniformOfFintype (Fin M)).map g) := by
  classical
  set lam0 : ℝ := 1 - 9 / (400 * (257 : ℝ) ^ 16)
  have hlam0_pos : 0 < lam0 := by norm_num [lam0]
  have hlam0_lt1 : lam0 < 1 := by norm_num [lam0]
  have hex_r0 : ∃ r₀ : ℕ, lam0 ^ r₀ ≤ 1 / 256 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hlam0_pos) hlam0_lt1
    obtain ⟨r₀, hr₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 256) (by norm_num)
    refine ⟨r₀, ?_⟩
    have h := hr₀ r₀ (le_refl r₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hlam0_pos) r₀)] at h
    exact le_of_lt h
  obtain ⟨r₀, hr₀⟩ := hex_r0
  have hex_m : ∃ m : ℕ, (255 / 256 : ℝ) ^ m ≤ ε := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (255 / 256 : ℝ))
      (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlim) ε hε0
    refine ⟨m, ?_⟩
    have h := hm m (le_refl m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) m)] at h
    exact le_of_lt h
  obtain ⟨m, hm⟩ := hex_m
  let D₀ := Fin r₀ → AffinePlaneFamilyLabel (ZMod 257) 257
  refine ⟨2 ^ 22 * (Fintype.card D₀) ^ (2 * m), fun n ↦ ?_⟩
  obtain ⟨s, hs1, hn_le, hN_le⟩ := exists_justesen_scale n
  have h16s_ne : 16 * s ≠ 0 := by omega
  obtain ⟨F, _, _, _, hFcard⟩ := exists_field_card_eq_two_pow h16s_ne
  obtain ⟨φ⟩ := nonempty_addEquiv_bitString (K := F) hFcard
  let K : ℕ := 2 ^ (16 * s - 1)
  have hK_le : K ≤ Fintype.card F - 1 := by
    rw [hFcard]
    have h2 : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by rw [← pow_succ']; congr 1; omega
    have hpos : 1 ≤ 2 ^ (16 * s - 1) := Nat.one_le_pow _ _ zero_lt_two
    omega
  let chunk (u : Fin n → Bool) (j : Fin K) : BitString (16 * s) :=
    fun t ↦ if h : j.1 * (16 * s) + t.1 < n then u ⟨j.1 * (16 * s) + t.1, h⟩ else false
  let polyOf (u : Fin n → Bool) : Polynomial F :=
    ∑ j : Fin K, Polynomial.C (φ.symm (chunk u j)) * Polynomial.X ^ j.1
  have hpoly_add : ∀ u v : Fin n → Bool, polyOf (u + v) = polyOf u + polyOf v := by
    intro u v
    simp only [polyOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hchunk : chunk (u + v) j = chunk u j + chunk v j := by
      funext t; simp only [chunk, Pi.add_apply]
      split_ifs <;> rfl
    rw [hchunk, map_add, map_add, add_mul]
  have hpoly_deg : ∀ u : Fin n → Bool, (polyOf u).degree < (K : WithBot ℕ) := by
    intro u
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (K : WithBot ℕ))]
    intro j _
    calc
      (Polynomial.C (φ.symm (chunk u j)) * Polynomial.X ^ j.1).degree
          ≤ (Polynomial.C (φ.symm (chunk u j))).degree + (Polynomial.X ^ j.1).degree :=
            Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j.1 : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · exact Polynomial.degree_X_pow_le j.1
      _ = (j.1 : WithBot ℕ) := zero_add _
      _ < (K : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.2
  have hpoly_inj : Function.Injective polyOf := by
    intro u v hEq
    ext ⟨idx, hidx⟩
    have hidx_lt : idx < 16 * s * K := lt_of_lt_of_le hidx hn_le
    have hq_lt : idx / (16 * s) < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    have hr_lt : idx % (16 * s) < 16 * s := Nat.mod_lt _ (by omega)
    let j : Fin K := ⟨idx / (16 * s), hq_lt⟩
    let t : Fin (16 * s) := ⟨idx % (16 * s), hr_lt⟩
    have hcoeff := congr_arg (fun P : Polynomial F ↦ P.coeff j.1) hEq
    have hcoeff_eq : ∀ w : Fin n → Bool, (polyOf w).coeff j.1 = φ.symm (chunk w j) := fun w ↦ by
      simp only [polyOf]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : j.1 ≠ j'.1 := fun h ↦ hj' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcoeff_eq u, hcoeff_eq v] at hcoeff
    have hchunk_eq := φ.symm.injective hcoeff
    have ht_eq := congr_fun hchunk_eq t
    have hre : j.1 * (16 * s) + t.1 = idx := by
      simpa [j, t, mul_comm] using Nat.div_add_mod idx (16 * s)
    simpa [chunk, hre, hidx] using ht_eq
  let ιJ := Fˣ × (Fin 2 × Fin (16 * s))
  let N : ℕ := Fintype.card ιJ
  have hN_eq : N = 32 * s * (2 ^ (16 * s) - 1) := by
    simp only [N, ιJ, Fintype.card_prod, Fintype.card_units, hFcard, Fintype.card_fin]; ring
  have hN_pos : 0 < N := by
    rw [hN_eq]
    have h2 : 2 ≤ 2 ^ (16 * s) := le_self_pow₀ (by norm_num) h16s_ne
    have hsub : 0 < 2 ^ (16 * s) - 1 := by omega
    positivity
  let eJ : ιJ ≃ Fin N := Fintype.equivFin ιJ
  let padEquiv : Sum (Fin N) (Fin N) ≃ Fin (2 * N) :=
    finSumFinEquiv.trans (finCongr (by omega : N + N = 2 * N))
  let paddedJustesenFn (u : Fin n → Bool) (v : Fin (2 * N)) : Bool :=
    match padEquiv.symm v with
    | Sum.inl idx => justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F)) (eJ.symm idx)
    | Sum.inr _ => false
  have hchar2_F : ∀ a b : F, a - b = a + b := fun a b ↦ by
    have h2 : (2 : F) = 0 := by
      have hsub : φ ((1 : F) + 1) = 0 := by
        rw [map_add]; funext i
        change φ 1 i + φ 1 i = false
        cases φ 1 i <;> rfl
      have h11 : (1 : F) + 1 = 0 := φ.injective (by simpa using hsub)
      exact (one_add_one_eq_two (R := F)).symm.trans h11
    have hneg : -b = b := by
      have : b + b = 0 := by rw [← two_mul, h2, zero_mul]
      exact eq_neg_of_add_eq_zero_left this |>.symm
    rw [sub_eq_add_neg, hneg]
  have hpadded_add : ∀ u₁ u₂ : Fin n → Bool,
      paddedJustesenFn (u₁ + u₂) = paddedJustesenFn u₁ + paddedJustesenFn u₂ := by
    intro u₁ u₂
    funext v
    simp only [paddedJustesenFn, Pi.add_apply]
    cases padEquiv.symm v with
    | inl idx =>
      have heval : ∀ a : Fˣ,
          (polyOf (u₁ + u₂)).eval (a : F) =
            (polyOf u₁).eval (a : F) - (polyOf u₂).eval (a : F) := fun a ↦ by
        rw [hpoly_add, Polynomial.eval_add, hchar2_F]
      have hwoz := wozencraft_sub φ ((eJ.symm idx).1 : F)
        ((polyOf u₁).eval ((eJ.symm idx).1 : F)) ((polyOf u₂).eval ((eJ.symm idx).1 : F))
      have hsub_bool : ∀ x y : Bool, x - y = x + y := fun x y ↦ by cases x <;> cases y <;> rfl
      have hpt := congr_fun hwoz (eJ.symm idx).2
      simp only [justesen, concat, heval]
      rw [hpt, Pi.sub_apply, hsub_bool]
    | inr _ => rfl
  let paddedJustesen : (Fin n → Bool) →ₗ[Bool] (Fin (2 * N) → Bool) :=
    { toFun := paddedJustesenFn
      map_add' := hpadded_add
      map_smul' := fun c u ↦ by
        cases c
        · funext v
          have h0 : (false : Bool) • u = 0 := by funext i; rfl
          have hpoly0 : polyOf 0 = 0 := by
            simp only [polyOf]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hc0 : chunk 0 j = 0 := by funext t; simp [chunk]
            simp [hc0]
          rw [h0]
          simp only [paddedJustesenFn, hpoly0, Polynomial.eval_zero, RingHom.id_apply,
            Pi.smul_apply]
          have hfmul : ∀ x : Bool, (false : Bool) • x = false := fun x ↦ by cases x <;> rfl
          rw [hfmul]
          cases padEquiv.symm v with
          | inl idx =>
            have h0w : wozencraft φ ((eJ.symm idx).1 : F) 0 = 0 := by
              have h := wozencraft_sub φ ((eJ.symm idx).1 : F) 0 0
              simpa using h
            have hpt := congr_fun h0w (eJ.symm idx).2
            simpa [justesen, concat, show (0 : Bool) = false from rfl] using hpt
          | inr _ => rfl
        · funext v
          have ht1 : (true : Bool) = 1 := rfl
          rw [ht1, one_smul, RingHom.id_apply, one_smul] }
  have hmean_bound : ∀ u : Fin n → Bool, u ≠ 0 →
      |𝔼 v : Fin (2 * N), signVal (paddedJustesen u v)| ≤ 127 / 128 := by
    intro u hu
    have hpoly_ne : polyOf u ≠ 0 := by
      intro h0
      have hpoly0 : polyOf 0 = 0 := by
        simp only [polyOf]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hc0 : chunk 0 j = 0 := by funext t; simp [chunk]
        simp [hc0]
      exact hu (hpoly_inj (h0.trans hpoly0.symm))
    have hcw_mem : justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F)) ∈ justesenCode φ K :=
      ⟨_, eval_mem_reedSolomon _ (hpoly_deg u), rfl⟩
    have hcw0_mem : (0 : ιJ → Bool) ∈ justesenCode φ K := by
      have h0j : justesen φ (0 : Fˣ → F) = 0 := by
        funext p
        have h := wozencraft_sub φ (p.1 : F) 0 0
        have hpt := congr_fun (by simpa using h : wozencraft φ (p.1 : F) 0 = 0) p.2
        simpa [justesen, concat] using hpt
      exact ⟨0, Submodule.zero_mem _, h0j⟩
    have hcw_ne : justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F)) ≠ 0 := by
      intro h0
      have h0j : justesen φ (0 : Fˣ → F) = 0 := by
        funext p
        have h := wozencraft_sub φ (p.1 : F) 0 0
        have hpt := congr_fun (by simpa using h : wozencraft φ (p.1 : F) 0 = 0) p.2
        simpa [justesen, concat] using hpt
      have hev0 := justesen_injective φ (h0.trans h0j.symm)
      have hroots : Fintype.card F - 1 ≤ (polyOf u).natDegree := by
        have h1 : #{a : Fˣ | (polyOf u).eval (a : F) = 0} = Fintype.card F - 1 := by
          have hall : (Finset.univ.filter fun a : Fˣ ↦ (polyOf u).eval (a : F) = 0) =
              Finset.univ := by
            rw [Finset.filter_eq_self]
            intro a _
            simpa using congr_fun hev0 a
          rw [hall, Finset.card_univ, Fintype.card_units]
        rw [← h1]
        exact card_filter_eval_eq_zero_le Units.val_injective hpoly_ne
      have hdeg_lt : (polyOf u).natDegree < K :=
        (Polynomial.natDegree_lt_iff_degree_lt hpoly_ne).mpr (hpoly_deg u)
      omega
    have hdist := card_le_mul_minDist_justesenCode hs1 φ
    have hle_min : minDist (justesenCode φ K) ≤
        hammingDist (justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F))) 0 :=
      minDist_le_hammingDist hcw_mem hcw0_mem hcw_ne
    have hN_le_128w : N ≤
        128 * hammingNorm (justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F))) := by
      have h1 : (N : ℕ∞) ≤
          128 * (hammingDist (justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F))) 0 : ℕ) :=
        hdist.trans (by gcongr)
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le] at h1
      simpa [hammingDist_zero_right] using h1
    have hweight_eq :
        #{v : Fin (2 * N) | paddedJustesen u v = true} =
          hammingNorm (justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F))) := by
      have hsum_eq :
          #{v : Fin (2 * N) | paddedJustesen u v = true} =
            #{x : Sum (Fin N) (Fin N) | paddedJustesen u (padEquiv x) = true} := by
        refine Finset.card_bij (fun v _ ↦ padEquiv.symm v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hv ⊢
          exact hv
        · intro _ _ _ _ h; exact padEquiv.symm.injective h
        · intro x hx
          refine ⟨padEquiv x, ?_, padEquiv.symm_apply_apply x⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      rw [hsum_eq]
      have hbij :
          #{x : Sum (Fin N) (Fin N) | paddedJustesen u (padEquiv x) = true} =
            #{p : ιJ | justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F)) p ≠ false} := by
        refine Finset.card_bij
          (fun x _ ↦ match x with | Sum.inl idx => eJ.symm idx | Sum.inr idx => eJ.symm idx)
          ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, paddedJustesen,
            LinearMap.coe_mk, AddHom.coe_mk, paddedJustesenFn, Equiv.symm_apply_apply] at hx ⊢
          cases x with
          | inl idx => simpa using hx
          | inr idx => simp at hx
        · intro x₁ hx₁ x₂ hx₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, paddedJustesen,
            LinearMap.coe_mk, AddHom.coe_mk, paddedJustesenFn, Equiv.symm_apply_apply] at hx₁ hx₂
          cases x₁ with
          | inl i₁ =>
            cases x₂ with
            | inl i₂ => exact congr_arg Sum.inl (eJ.symm.injective hEq)
            | inr i₂ => simp at hx₂
          | inr i₁ => simp at hx₁
        · intro p hp
          refine ⟨Sum.inl (eJ p), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [paddedJustesen, paddedJustesenFn] using hp⟩
      rw [hbij]; rfl
    have hweight_le_N : #{v : Fin (2 * N) | paddedJustesen u v = true} ≤ N := by
      rw [hweight_eq]
      exact Finset.card_le_univ _
    have hexp_eq :
        𝔼 v : Fin (2 * N), signVal (paddedJustesen u v) =
          1 - 2 * ((#{v : Fin (2 * N) | paddedJustesen u v = true} : ℝ) / (2 * N : ℝ)) := by
      have h2N : (0 : ℝ) < (2 * N : ℝ) := by positivity
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hterm : ∀ v : Fin (2 * N),
          signVal (paddedJustesen u v) =
            1 - 2 * (if paddedJustesen u v = true then (1 : ℝ) else 0) :=
        fun v ↦ by cases paddedJustesen u v <;> norm_num [signVal]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; field_simp [ne_of_gt h2N]
    rw [hexp_eq]
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hw_lo : (N : ℝ) / 128 ≤ (#{v : Fin (2 * N) | paddedJustesen u v = true} : ℝ) := by
      rw [hweight_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 128)]
      have : (N : ℝ) ≤
          128 * (hammingNorm (justesen φ (fun a : Fˣ ↦ (polyOf u).eval (a : F))) : ℝ) := by
        exact_mod_cast hN_le_128w
      linarith
    have hw_hi : (#{v : Fin (2 * N) | paddedJustesen u v = true} : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hweight_le_N
    have hfrac_lo : 1 / 256 ≤
        (#{v : Fin (2 * N) | paddedJustesen u v = true} : ℝ) / (2 * N : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
      linarith
    have hfrac_hi :
        (#{v : Fin (2 * N) | paddedJustesen u v = true} : ℝ) / (2 * N : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
      linarith
    rw [abs_le]
    constructor <;> linarith
  let G : RotationMap (Fin (2 * N)) D₀ := (arithmeticExpander (2 * N)).pow r₀
  have hG_lam : G.spectralExpansion ≤ 1 / 256 := by
    have h1 := spectralExpansion_pow_le (G := arithmeticExpander (2 * N)) r₀
    have h2 := spectralExpansion_arithmeticExpander_le (2 * N)
    exact h1.trans ((pow_le_pow_left₀
      (arithmeticExpander (2 * N)).spectralExpansion_nonneg h2 r₀).trans hr₀)
  let σ := Fin (2 * N) × (Fin (2 * m) → D₀)
  have : Nonempty (Fin (2 * N)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty D₀ := ⟨fun _ ↦ Sum.inl (⟨0, by positivity⟩, ((0, 0), (0, 0)))⟩
  let walkCode : (Fin n → Bool) →ₗ[Bool] (σ → Bool) :=
    { toFun := fun u p ↦ ∑ i ∈ range (2 * m + 1), paddedJustesen u (G.walkAt p i)
      map_add' := fun u₁ u₂ ↦ by
        funext p; simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        funext p; cases c
        · simp [show (false : Bool) = 0 from rfl]
        · have ht1 : (true : Bool) = 1 := rfl
          simp [ht1] }
  let g : σ → BitString n := fun p i ↦ walkCode (Pi.single i true) p
  have hcode : sampleCode g = walkCode := sampleCode_ofCode walkCode
  have hsmall : IsSmallBias ε ((Probability.PMF.uniformOfFintype σ).map g) := by
    intro T hT
    let u : Fin n → Bool := fun i ↦ decide (i ∈ T)
    have hu_ne : u ≠ 0 := by
      obtain ⟨i, hi⟩ := hT
      intro h0
      have h0i : u i = false := congr_fun h0 i
      simp [u, hi] at h0i
    have hT_eq : T = ({i | u i = true} : Finset (Fin n)) := by ext i; simp [u]
    rw [bias_uniformOfFintype_map, hT_eq]
    have hchi_eq : ∀ p : σ, chi ℝ ({i | u i = true} : Finset (Fin n)) (g p) =
        ∏ i ∈ range (2 * m + 1), signVal (paddedJustesen u (G.walkAt p i)) := fun p ↦ by
      rw [← signVal_dotProduct]
      have hdot : u ⬝ᵥ g p = walkCode u p := by
        have h := congr_fun (LinearMap.congr_fun hcode u) p
        simpa [sampleCode_apply] using h
      rw [hdot]
      change signVal (∑ i ∈ range (2 * m + 1), paddedJustesen u (G.walkAt p i)) = _
      have hsum_sign : ∀ (I : Finset ℕ) (h : ℕ → Bool),
          signVal (∑ i ∈ I, h i) = ∏ i ∈ I, signVal (h i) := by
        intro I h
        induction I using Finset.induction_on with
        | empty => simp [signVal]
        | insert a I ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
          cases h a <;> cases (∑ i ∈ I, h i) <;>
            simp [signVal, show (0 : Bool) = false from rfl]
      exact hsum_sign _ _
    simp_rw [hchi_eq]
    have hbound := abs_expect_prod_walkAt_le G
      (f := fun v ↦ signVal (paddedJustesen u v))
      (fun v ↦ by cases paddedJustesen u v <;> norm_num [signVal])
      (μ := 127 / 128) (hmean_bound u hu_ne)
      (lam := 1 / 256) (by norm_num) (by norm_num) hG_lam
      (ρ := 255 / 256) (by norm_num) (by norm_num) m
    exact hbound.trans hm
  let M := Fintype.card σ
  have hM_pos : 0 < M := Fintype.card_pos
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  let eσ : Fin M ≃ σ := (Fintype.equivFin σ).symm
  let g' : Fin M → BitString n := g ∘ eσ
  have hsmall' : IsSmallBias ε ((Probability.PMF.uniformOfFintype (Fin M)).map g') := by
    intro T hT
    rw [bias_uniformOfFintype_map]
    have heq := Fintype.expect_equiv eσ (fun s ↦ chi ℝ T (g' s)) (fun p ↦ chi ℝ T (g p))
      (fun _ ↦ rfl)
    rw [heq, ← bias_uniformOfFintype_map]
    exact hsmall T hT
  refine ⟨M, inferInstance, g', ?_, hsmall'⟩
  have hM_eq : M = 2 * N * (Fintype.card D₀) ^ (2 * m) := by
    simp [M, σ, Fintype.card_prod, Fintype.card_pi]
  rw [hM_eq]
  have h2N_le : 2 * N ≤ 2 ^ 22 * (n + 1) := by
    rw [hN_eq]
    have : 2 * (32 * s * (2 ^ (16 * s) - 1)) ≤ 2 * (2 ^ 21 * (n + 1)) :=
      Nat.mul_le_mul_left 2 hN_le
    linarith [show 2 * (2 ^ 21 * (n + 1)) = 2 ^ 22 * (n + 1) by ring]
  calc
    2 * N * (Fintype.card D₀) ^ (2 * m)
        ≤ (2 ^ 22 * (n + 1)) * (Fintype.card D₀) ^ (2 * m) := Nat.mul_le_mul_right _ h2N_le
    _ = 2 ^ 22 * (Fintype.card D₀) ^ (2 * m) * (n + 1) := by ring

end CslibFrontier.Probability.SmallBias
