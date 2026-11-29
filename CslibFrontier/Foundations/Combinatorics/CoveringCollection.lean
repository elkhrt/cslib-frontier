module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Collection Lower Bounds

A `(p, r)`-covering collection over `Fin N` is a family `𝒞` of subsets of `Fin N`, each of
cardinality `p * r`, such that every `r`-element subset of `Fin N` is contained in at least one
member of `𝒞`.

This module formalizes elementary combinatorial and exponential lower bounds on the size of
`(p, r)`-covering collections:

* Double-counting bound: `N.choose r ≤ |𝒞| * (p * r).choose r` (and its real ratio form).
* Unimodality of binomial terms `N.choose k * a ^ (N - k)` over `k ∈ {0, ..., N}`, maximized at
  `r = N / (a + 1)`.
* Exponential lower bound: for `r = N / (2 ^ p + 1)`,
  `|𝒞| ≥ 2 ^ ((log₂(2 ^ p + 1) - p) * N) / (N + 1)`, with strictly positive rate
  `log₂(2 ^ p + 1) - p > 0`.

## Main definitions

* `CslibFrontier.IsCovering`: predicate asserting that a family of subsets of `Fin N` is a
  `(p, r)`-covering collection.

## Main results

* `CslibFrontier.covering_card_le`: double-counting inequality
  `N.choose r ≤ 𝒞.card * (p * r).choose r`.
* `CslibFrontier.covering_card_ge_div`: real ratio form
  `(N.choose r : ℝ) / ((p * r).choose r : ℝ) ≤ (𝒞.card : ℝ)`.
* `CslibFrontier.covering_card_mul_ge_pow`: integer exponential bound
  `(2 ^ p + 1) ^ N ≤ (N + 1) * (2 ^ p) ^ N * 𝒞.card` for `r = N / (2 ^ p + 1)`.
* `CslibFrontier.covering_card_ge_two_rpow`: real exponential lower bound
  `(2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - p) * N) / (N + 1) ≤ (𝒞.card : ℝ)`.
* `CslibFrontier.covering_exponent_pos`: positivity of the exponential rate
  `0 < Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - p`.
-/

public section

namespace CslibFrontier

open Finset

/-- A `(p, r)`-covering collection over `Fin N` is a family `𝒞` of subsets of `Fin N`, each of
size `p * r`, such that every `r`-element subset of `Fin N` is contained in some `S ∈ 𝒞`. -/
def IsCovering {N : ℕ} (p r : ℕ) (𝒞 : Finset (Finset (Fin N))) : Prop :=
  (∀ S ∈ 𝒞, S.card = p * r) ∧
    ∀ T : Finset (Fin N), T.card = r → ∃ S ∈ 𝒞, T ⊆ S

/-- Double-counting lower bound (integer form): every `(p, r)`-covering collection `𝒞` on `Fin N`
satisfies `N.choose r ≤ 𝒞.card * (p * r).choose r`. -/
theorem covering_card_le {N p r : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p r 𝒞) :
    N.choose r ≤ 𝒞.card * (p * r).choose r := by
  have hsub : (univ : Finset (Fin N)).powersetCard r ⊆
      𝒞.biUnion (fun S => S.powersetCard r) := by
    intro T hT
    rw [mem_powersetCard] at hT
    obtain ⟨S, hS, hTS⟩ := h𝒞.2 T hT.2
    exact mem_biUnion.mpr ⟨S, hS, mem_powersetCard.mpr ⟨hTS, hT.2⟩⟩
  calc N.choose r
      = ((univ : Finset (Fin N)).powersetCard r).card := by simp [card_powersetCard]
    _ ≤ (𝒞.biUnion (fun S => S.powersetCard r)).card := card_le_card hsub
    _ ≤ ∑ S ∈ 𝒞, (S.powersetCard r).card := card_biUnion_le
    _ = ∑ _S ∈ 𝒞, (p * r).choose r := by
      refine sum_congr rfl fun S hS => ?_
      rw [card_powersetCard, h𝒞.1 S hS]
    _ = 𝒞.card * (p * r).choose r := by simp

/-- Double-counting lower bound (real ratio form): every `(p, r)`-covering collection `𝒞` on
`Fin N` has cardinality at least `C(N, r) / C(p * r, r)`. -/
theorem covering_card_ge_div {N p r : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p r 𝒞) :
    (N.choose r : ℝ) / ((p * r).choose r : ℝ) ≤ (𝒞.card : ℝ) := by
  by_cases h0 : (p * r).choose r = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((p * r).choose r : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    exact_mod_cast covering_card_le h𝒞

/-- For any `a`, the binomial term `C(N, k) * a ^ (N - k)` is maximized over `k ∈ {0, ..., N}` at
`r = N / (a + 1)`. -/
private theorem choose_mul_pow_le_at_div (N a k : ℕ) (hk : k ≤ N) :
    N.choose k * a ^ (N - k) ≤ N.choose (N / (a + 1)) * a ^ (N - N / (a + 1)) := by
  set r := N / (a + 1)
  have hstep_up : ∀ j : ℕ, j < r →
      N.choose j * a ^ (N - j) ≤ N.choose (j + 1) * a ^ (N - (j + 1)) := by
    intro j hj
    have hr : r * (a + 1) ≤ N := Nat.div_mul_le_self N (a + 1)
    have hjN : j + 1 ≤ N := by nlinarith
    have hpow : a ^ (N - j) = a ^ (N - (j + 1)) * a := by
      rw [← pow_succ]; congr 1; omega
    have hid : (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
      have h := Nat.choose_succ_right_eq N j
      linarith
    have hmul : a * (j + 1) ≤ N - j := by
      have h1 : (j + 1) * (a + 1) ≤ N := (Nat.mul_le_mul_right (a + 1) hj).trans hr
      have h2 : (j + 1) * (a + 1) = a * (j + 1) + j + 1 := by ring
      omega
    rw [hpow]
    have h1 : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a))
        = (a * (j + 1)) * N.choose j * a ^ (N - (j + 1)) := by ring
    have h2 : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
        = (N - j) * N.choose j * a ^ (N - (j + 1)) := by
      calc (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
          = ((j + 1) * N.choose (j + 1)) * a ^ (N - (j + 1)) := by ring
        _ = (N - j) * N.choose j * a ^ (N - (j + 1)) := by rw [hid]
    have hle : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a)) ≤
        (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1))) := by
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  have hstep_down : ∀ j : ℕ, r ≤ j → j < N →
      N.choose (j + 1) * a ^ (N - (j + 1)) ≤ N.choose j * a ^ (N - j) := by
    intro j hrj hjN
    have hpow : a ^ (N - j) = a ^ (N - (j + 1)) * a := by
      rw [← pow_succ]; congr 1; omega
    have hid : (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
      have h := Nat.choose_succ_right_eq N j
      linarith
    have hmul : N - j ≤ a * (j + 1) := by
      have hlt : N < (r + 1) * (a + 1) := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ N (Nat.succ_pos a)
      have hle' : (r + 1) * (a + 1) ≤ (j + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) (Nat.succ_le_succ hrj)
      have h2 : (j + 1) * (a + 1) = a * (j + 1) + j + 1 := by ring
      omega
    rw [hpow]
    have h1 : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
        = (N - j) * N.choose j * a ^ (N - (j + 1)) := by
      calc (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
          = ((j + 1) * N.choose (j + 1)) * a ^ (N - (j + 1)) := by ring
        _ = (N - j) * N.choose j * a ^ (N - (j + 1)) := by rw [hid]
    have h2 : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a))
        = (a * (j + 1)) * N.choose j * a ^ (N - (j + 1)) := by ring
    have hle : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1))) ≤
        (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a)) := by
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  rcases le_or_gt k r with hkr | hrk
  · have hgo : ∀ d : ℕ, k + d ≤ r →
        N.choose k * a ^ (N - k) ≤ N.choose (k + d) * a ^ (N - (k + d)) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hle
        exact (ih (by omega)).trans (hstep_up (k + d) (by omega))
    simpa [Nat.add_sub_of_le hkr] using hgo (r - k) (by omega)
  · have hgo : ∀ d : ℕ, r + d ≤ N →
        N.choose (r + d) * a ^ (N - (r + d)) ≤ N.choose r * a ^ (N - r) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hle
        exact (hstep_down (r + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le hrk.le] using hgo (k - r) (by omega)

/-- Exponential covering lower bound (integer form): for every `p`, every `N`, and
`r = N / (2 ^ p + 1)`, `(2 ^ p + 1) ^ N ≤ (N + 1) * (2 ^ p) ^ N * 𝒞.card` for any
`(p, r)`-covering collection `𝒞` on `Fin N`. -/
theorem covering_card_mul_ge_pow {N p : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p (N / (2 ^ p + 1)) 𝒞) :
    (2 ^ p + 1) ^ N ≤ (N + 1) * (2 ^ p) ^ N * 𝒞.card := by
  set a := 2 ^ p
  set r := N / (a + 1)
  have hbinom : (a + 1) ^ N = ∑ k ∈ range (N + 1), N.choose k * a ^ (N - k) := by
    have h := add_pow (1 : ℕ) a N
    rw [add_comm 1 a] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hsum_le : (a + 1) ^ N ≤ (N + 1) * (N.choose r * a ^ (N - r)) := by
    rw [hbinom]
    calc ∑ k ∈ range (N + 1), N.choose k * a ^ (N - k)
        ≤ ∑ _k ∈ range (N + 1), N.choose r * a ^ (N - r) := by
          refine sum_le_sum fun k hk => ?_
          exact choose_mul_pow_le_at_div N a k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      _ = (N + 1) * (N.choose r * a ^ (N - r)) := by simp
  have hpr : (p * r).choose r ≤ a ^ r := by
    calc (p * r).choose r ≤ 2 ^ (p * r) := Nat.choose_le_two_pow (p * r) r
      _ = a ^ r := by rw [pow_mul]
  have hcov : N.choose r ≤ 𝒞.card * a ^ r :=
    (covering_card_le h𝒞).trans (Nat.mul_le_mul_left _ hpr)
  have hrN : r ≤ N := Nat.div_le_self N (a + 1)
  calc (a + 1) ^ N
      ≤ (N + 1) * (N.choose r * a ^ (N - r)) := hsum_le
    _ ≤ (N + 1) * ((𝒞.card * a ^ r) * a ^ (N - r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcov)
    _ = (N + 1) * (a ^ r * a ^ (N - r)) * 𝒞.card := by ring
    _ = (N + 1) * a ^ N * 𝒞.card := by rw [← pow_add, Nat.add_sub_of_le hrN]

/-- Exponential covering lower bound (real form): for every `p`, every `N`, and
`r = N / (2 ^ p + 1)`, every `(p, r)`-covering collection `𝒞` on `Fin N` satisfies
`2 ^ ((log₂(2 ^ p + 1) - p) * N) / (N + 1) ≤ |𝒞|`. -/
theorem covering_card_ge_two_rpow {N p : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p (N / (2 ^ p + 1)) 𝒞) :
    (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) / ((N : ℝ) + 1) ≤
      (𝒞.card : ℝ) := by
  have hnat : ((2 ^ p + 1 : ℕ) : ℝ) ^ N ≤
      ((N : ℝ) + 1) * ((2 ^ p : ℕ) : ℝ) ^ N * (𝒞.card : ℝ) := by
    exact_mod_cast covering_card_mul_ge_pow h𝒞
  have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) ^ N := by positivity
  have hbase : (2 : ℝ) ^ (Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) =
      ((2 ^ p + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity),
      Real.rpow_natCast]
    push_cast
    rfl
  have hrpow : (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) =
      (((2 ^ p + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ)) ^ N := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]
  rw [hrpow, div_pow, div_le_iff₀ hpos1, div_le_iff₀ hpos2]
  linarith

/-- The exponential rate `log₂(2 ^ p + 1) - p` is strictly positive for all `p`. -/
theorem covering_exponent_pos (p : ℕ) :
    0 < Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ) := by
  have h1 : (2 : ℝ) ^ p < ((2 ^ p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h2 : (p : ℝ) = Real.logb 2 ((2 : ℝ) ^ p) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [sub_pos, h2]
  exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1

end CslibFrontier

end
