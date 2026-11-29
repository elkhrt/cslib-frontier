/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# Range-Sum Closure for `#P`

This module proves that `#P` is closed under bounded summation over `Finset.range (r a)`
when the bound `r : α → ℕ` is computable in polynomial time with unary output.

## Main results

* `Cslib.Complexity.SharpP.sum_range_mem`: if `f ∈ SharpP (encPair enc encUnary)` and `r`
  is polynomial-time computable in unary, then `(fun a => ∑ i ∈ Finset.range (r a), f (a, i))`
  belongs to `SharpP enc`.
-/

public section

namespace Cslib.Complexity.SharpP

open Turing.MultiTapeTM

/-- Summing a `#P` function over `Finset.range (r a)` preserves `#P` when `r` is unary
polynomial-time. -/
theorem sum_range_mem {α : Type} {enc : α ↪ List Bool}
    {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpP (encPair enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ Finset.range (r a), f (a, i)) ∈ SharpP enc := by
  let val : α × List Bool → ℕ := fun p => Cslib.BitString.boundedBinaryValue (r p.1) p.2
  let g : α × List Bool → ℕ := fun p => if decide (val p < r p.1) then f (p.1, val p) else 0
  have hr' : ComputableInPolyTime (fun p : α × List Bool => r p.1)
      (encPair enc encBits) encUnary :=
    hr.comp (ComputableInPolyTime.fst enc encBits)
  have hval : ComputableInPolyTime val (encPair enc encBits) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hr'
      (ComputableInPolyTime.snd enc encBits)
  have hcond : ComputableInPolyTime (fun p : α × List Bool => decide (val p < r p.1))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.unary_lt' hval hr'
  have hf_comp : (fun p : α × List Bool => f (p.1, val p)) ∈ SharpP (encPair enc encBits) :=
    SharpP.comp_mem hf ((ComputableInPolyTime.fst enc encBits).prod hval)
  have hg : g ∈ SharpP (encPair enc encBits) :=
    SharpP.ite_mem hcond hf_comp SharpP.zero_mem
  have hsum := SharpP.sum_bits_mem hg hr
  convert hsum using 1
  funext a
  let S : Finset (Fin (r a) → Bool) := Finset.univ.filter fun w => val (a, List.ofFn w) < r a
  have hsum_filter :
      ∑ w : Fin (r a) → Bool, g (a, List.ofFn w) = ∑ w ∈ S, f (a, val (a, List.ofFn w)) := by
    rw [← Finset.sum_filter (s := Finset.univ)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [S]
  rw [hsum_filter]
  symm
  refine Finset.sum_bij (fun w _ => val (a, List.ofFn w))
    (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun i hi => ?_) (fun w _ => rfl)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_range.2 hw
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, val,
      Cslib.BitString.boundedBinaryValue_eq] at hw₁ hw₂
    have hle1 : Cslib.BitString.binaryValue (List.ofFn w₁) ≤ r a := by omega
    have hle2 : Cslib.BitString.binaryValue (List.ofFn w₂) ≤ r a := by omega
    have hbv1 : val (a, List.ofFn w₁) = Cslib.BitString.binaryValue (List.ofFn w₁) := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, Nat.min_eq_right hle1]
    have hbv2 : val (a, List.ofFn w₂) = Cslib.BitString.binaryValue (List.ofFn w₂) := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, Nat.min_eq_right hle2]
    rw [hbv1, hbv2] at heq
    have hlist : List.ofFn w₁ = List.ofFn w₂ :=
      Cslib.BitString.binaryValue_injective_of_length_eq (by simp) heq
    exact List.ofFn_injective hlist
  · have hi_lt : i < r a := Finset.mem_range.1 hi
    have hi_pow : i < 2 ^ (r a) := hi_lt.trans Nat.lt_two_pow_self
    obtain ⟨w, hw⟩ := Cslib.BitString.exists_binaryValue_eq hi_pow
    have hval_w : val (a, List.ofFn w) = i := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, hw, Nat.min_eq_right hi_lt.le]
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, by omega⟩, hval_w⟩

end Cslib.Complexity.SharpP
