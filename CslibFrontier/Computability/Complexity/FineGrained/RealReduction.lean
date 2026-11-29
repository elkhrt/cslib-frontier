module

public import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential-Time Reduction Transfer with Real Linear Measure Bounds

Generalizes `Cslib.Complexity.DecidableInExpTime.of_reduction` from natural-number measure slopes
`μB (f a) ≤ c * μA a + c` to arbitrary nonnegative real slopes `(μB (f a) : ℝ) ≤ s * μA a + b0`.
This allows direct exponent transfer for fine-grained reductions whose parameter blowup is a
non-integer ratio (such as rational or irrational linear scaling factors).

## Main results

* `CslibFrontier.decidableInExpTime_of_real_reduction`: polynomial-time reductions with real linear
  parameter bound transfer `DecidableInExpTime` with exact slope scaling `s * δ`.
-/

namespace CslibFrontier

open Cslib.Complexity Turing.MultiTapeTM

/-- Transfer `DecidableInExpTime` along a polynomial-time reduction with real linear measure bound
`(μB (f a) : ℝ) ≤ s * μA a + b0` (`s ≥ 0`, `δ ≥ 0`). -/
public theorem decidableInExpTime_of_real_reduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {μB : β → ℕ} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) (hfA : ∀ a, a ∈ A ↔ f a ∈ B)
    {s b0 : ℝ} (hs : 0 ≤ s)
    (hμ : ∀ a, (μB (f a) : ℝ) ≤ s * μA a + b0) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime B encB μB δ) :
    DecidableInExpTime A encA μA (s * δ) := by
  obtain ⟨e, h⟩ := h
  obtain ⟨g, t, k, hg, hgB, ht⟩ := h.exists_computableInO
  obtain ⟨d, _, hf⟩ := hf.exists_degree
  obtain ⟨l, hl⟩ := hf.inO.length_le_time
  refine DecidableInExpTime.of_computableInO (hg.comp hf.inO) (fun a => (hfA a).trans (hgB (f a)))
    ⌈(1 + k * 2 ^ (δ * b0) * (2 * l + 1) ^ e + k : ℝ)⌉₊ (d * (e + 1)) fun a => ?_
  have hexp : (2 : ℝ) ^ (δ * μB (f a)) ≤ 2 ^ (δ * b0) * 2 ^ (s * δ * μA a) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hμ a])
  have key := reduction_add_time_le (P := ((encA a).length + 1 : ℝ) ^ d)
    (X := (2 : ℝ) ^ (s * δ * μA a)) (C := (2 : ℝ) ^ (δ * b0))
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)) (by positivity)
    (by exact_mod_cast hl a) hexp (ht (f a))
  push_cast
  rw [pow_mul]
  exact key.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

end CslibFrontier
