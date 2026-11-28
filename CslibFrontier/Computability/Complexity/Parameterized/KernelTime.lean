/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Fine-grained running times from kernelizations

Combining a polynomial-time kernelization `K` of a parameterized problem `(A, κ)` with size bound
`g` (`Cslib.Complexity.IsKernelization`) and an exact algorithm deciding `A` within time `O(T b)`
(`Cslib.Complexity.DecidableInTimeO`) yields an **additive** parameterized running time
`O(F (κ a) + (|a| + 1) ^ d)` whenever `T (K a) ≤ F (κ a)`: the machine first computes `K a` in
`O((|a| + 1) ^ d)` steps and then runs the exact decider on the kernelized instance `K a`, whose
size and parameter depend only on `κ a`.

In particular, when `A` is decidable in exponential time `2 ^ (δ * μ b) * (|b| + 1) ^ e`
(`Cslib.Complexity.DecidableInExpTime`) with respect to an instance measure `μ` bounded on kernels
by `μ (K a) ≤ h (κ a)`, `(A, κ)` is decidable in time
`O(2 ^ (δ * h (κ a)) * (g (κ a) + 1) ^ e + (|a| + 1) ^ d)` and belongs to
`Cslib.Complexity.FPT enc κ`.

## Main results

* `Cslib.Complexity.IsKernelization.decidableInTimeO_add_poly`: additive
  `O(F (κ a) + (|a| + 1) ^ d)` time transfer along a kernelization.
* `Cslib.Complexity.IsKernelization.mem_FPT_of_decidableInTimeO`: fixed-parameter tractability from
  a kernelization and a fine-grained `DecidableInTimeO` decider.
* `Cslib.Complexity.IsKernelization.decidableInTimeO_exp_add_poly`,
  `Cslib.Complexity.IsKernelization.mem_FPT_of_decidableInExpTime`: specialization to
  `DecidableInExpTime` algorithms on kernelized instances.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

section KernelTimeTransfer

variable {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}

/-- **Additive fine-grained running-time transfer along a kernelization.** If `K` is a
polynomial-time kernelization of `(A, κ)` and `A` is decidable within time `O(T b)`, with
`T (K a) ≤ F (κ a)` on kernelized instances (for a nonnegative parameter function `F`), then `A` is
decidable within additive time `O(F (κ a) + ((enc a).length + 1) ^ d)` for some polynomial degree
`d : ℕ`. -/
theorem IsKernelization.decidableInTimeO_add_poly {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) {T : α → ℝ} (hdec : DecidableInTimeO A enc T)
    {F : ℕ → ℝ} (hF₀ : ∀ k, 0 ≤ F k) (hTK : ∀ a, T (K a) ≤ F (κ a)) :
    ∃ d : ℕ, DecidableInTimeO A enc
      fun a => F (κ a) + (((enc a).length : ℝ) + 1) ^ d := by
  obtain ⟨dec, t, c, hdecO, hdecA, ht⟩ := hdec.exists_computableInO
  obtain ⟨d, _, hKd⟩ := hK.polyTime.exists_degree
  have hcomp := hdecO.comp hKd.inO
  refine ⟨d, (DecidableInTimeO.of_computableInO hcomp
    (fun a => (hK.mem_iff a).symm.trans (hdecA (K a)))
    (T := fun a => ((((enc a).length + 1) ^ d + t (K a) : ℕ) : ℝ))
    (fun _ => le_rfl)).mono (c + 1) (fun a => ?_) (fun a => ?_)⟩
  · have hmul : (c : ℝ) * T (K a) ≤ c * F (κ a) :=
      mul_le_mul_of_nonneg_left (hTK a) (Nat.cast_nonneg c)
    have htK : (t (K a) : ℝ) ≤ c * F (κ a) + c := by linarith [ht (K a)]
    have hpow₀ : (1 : ℝ) ≤ (((enc a).length : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (enc a).length : (0 : ℝ) ≤ _)])
    have hF_nn : 0 ≤ F (κ a) := hF₀ (κ a)
    have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    push_cast
    nlinarith
  · exact add_nonneg (hF₀ (κ a)) (by positivity)

/-- **Fixed-parameter tractability from a kernelization and a fine-grained decider.** -/
theorem IsKernelization.mem_FPT_of_decidableInTimeO {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) {T : α → ℝ} (hdec : DecidableInTimeO A enc T)
    {F : ℕ → ℕ} (hTK : ∀ a, T (K a) ≤ F (κ a)) :
    A ∈ FPT enc κ := by
  obtain ⟨dec, t, c, hdecO, hdecA, ht⟩ := hdec.exists_computableInO
  obtain ⟨d, _, hKd⟩ := hK.polyTime.exists_degree
  have key (a : α) : ((enc a).length + 1) ^ d + t (K a) ≤
      (1 + (c * F (κ a) + c)) * ((enc a).length + 1) ^ d := by
    have ht_nat : t (K a) ≤ c * F (κ a) + c := by
      have hmul : (c : ℝ) * T (K a) ≤ c * F (κ a) :=
        mul_le_mul_of_nonneg_left (hTK a) (Nat.cast_nonneg c)
      have h1 : (t (K a) : ℝ) ≤ c * F (κ a) + c := by linarith [ht (K a)]
      exact_mod_cast h1
    have hpow : 1 ≤ ((enc a).length + 1) ^ d :=
      Nat.one_le_pow d ((enc a).length + 1) (Nat.succ_pos _)
    have hmul := ht_nat.trans (Nat.le_mul_of_pos_right _ hpow)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact mem_FPT_iff_computableInFPTTime.mpr ⟨dec ∘ K,
    ComputableInO.computableInFPTTime
      (F := fun k => 1 + (c * F k + c)) (c := d)
      ((hdecO.comp hKd.inO).mono_le key key),
    fun a => (hK.mem_iff a).symm.trans (hdecA (K a))⟩

/-- **Additive parameterized time from a kernelization and an exact exponential-time decider.** If
`K` is a kernelization of `(A, κ)` with size bound `g`, `A` is decidable within time
`2 ^ (δ * μ b) * (|b| + 1) ^ e` (`0 ≤ δ`), and `μ (K a) ≤ h (κ a)` on kernelized instances, then `A`
is decidable within additive time
`O(2 ^ (δ * h (κ a)) * (g (κ a) + 1) ^ e + ((enc a).length + 1) ^ d)`. -/
theorem IsKernelization.decidableInTimeO_exp_add_poly {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hexp : DecidableInExpTime A enc μ δ) {h : ℕ → ℕ} (hμK : ∀ a, μ (K a) ≤ h (κ a)) :
    ∃ d e : ℕ, DecidableInTimeO A enc fun a =>
      (2 : ℝ) ^ (δ * h (κ a)) * ((g (κ a) : ℝ) + 1) ^ e + (((enc a).length : ℝ) + 1) ^ d := by
  obtain ⟨e, htime⟩ := hexp
  obtain ⟨d, hadd⟩ := hK.decidableInTimeO_add_poly htime
    (F := fun k => (2 : ℝ) ^ (δ * h k) * ((g k : ℝ) + 1) ^ e)
    (fun _ => by positivity)
    (fun a => by
      have h1 : (2 : ℝ) ^ (δ * μ (K a)) ≤ (2 : ℝ) ^ (δ * h (κ a)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hμK a)) hδ
      have h2 : (((enc (K a)).length : ℝ) + 1) ^ e ≤ ((g (κ a) : ℝ) + 1) ^ e := by
        have hlen : ((enc (K a)).length : ℝ) ≤ (g (κ a) : ℝ) := Nat.cast_le.mpr (hK.length_le a)
        gcongr
      exact mul_le_mul h1 h2 (by positivity) (by positivity))
  exact ⟨d, e, hadd⟩

/-- **Fixed-parameter tractability from a kernelization and an exponential-time decider.** -/
theorem IsKernelization.mem_FPT_of_decidableInExpTime {K : α → α} {g : ℕ → ℕ}
    (hK : IsKernelization enc κ A K g) {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hexp : DecidableInExpTime A enc μ δ) {h : ℕ → ℕ} (hμK : ∀ a, μ (K a) ≤ h (κ a)) :
    A ∈ FPT enc κ := by
  obtain ⟨e, htime⟩ := hexp
  refine hK.mem_FPT_of_decidableInTimeO htime
    (F := fun k => ⌈(2 : ℝ) ^ (δ * h k) * ((g k : ℝ) + 1) ^ e⌉₊)
    fun a => ?_
  have h1 : (2 : ℝ) ^ (δ * μ (K a)) ≤ (2 : ℝ) ^ (δ * h (κ a)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hμK a)) hδ)
  have h2 : (((enc (K a)).length : ℝ) + 1) ^ e ≤ ((g (κ a) : ℝ) + 1) ^ e := by
    have hlen : ((enc (K a)).length : ℝ) ≤ (g (κ a) : ℝ) := Nat.cast_le.mpr (hK.length_le a)
    gcongr
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (Nat.le_ceil _)

/-- Concrete non-vacuity check: any polynomial-time decidable language on `Bool` admits a constant
kernelization whose additive kernel-time transfer yields `DecidableInTimeO`. -/
example : ∃ d e : ℕ, DecidableInTimeO ({true} : Set Bool) encBool fun b =>
    (2 : ℝ) ^ ((0 : ℝ) * ((0 : ℕ) : ℝ)) * (((4 : ℕ) : ℝ) + 1) ^ e +
      (((encBool b).length : ℝ) + 1) ^ d := by
  have hP : ({true} : Set Bool) ∈ P encBool :=
    ⟨id, ComputableInPolyTime.id', fun b => by cases b <;> simp⟩
  have hK : IsKernelization encBool (fun _ => 0) ({true} : Set Bool)
      (fun b => if b then true else false) (fun _ => 4) :=
    ⟨by fun_prop, fun b => by cases b <;> simp, fun b => by cases b <;> simp,
      fun _ => Nat.zero_le 4⟩
  have hexp : DecidableInExpTime ({true} : Set Bool) encBool (fun _ => 0) 0 :=
    DecidableInExpTime.of_computableInPolyTime ComputableInPolyTime.id'
      (fun b => by cases b <;> simp)
  exact hK.decidableInTimeO_exp_add_poly le_rfl hexp (h := fun _ => 0) (fun _ => le_rfl)

end KernelTimeTransfer

end Cslib.Complexity
