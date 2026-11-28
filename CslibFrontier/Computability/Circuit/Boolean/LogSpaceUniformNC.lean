module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `NC^k` and `FNC^k` Circuits, and `L ⊆ NL ⊆ NC^2`, `FL ⊆ FNC^2`

This module defines logspace-uniform bounded-fan-in De Morgan circuit classes
`LogSpaceUniformNC k` (decision) and `LogSpaceUniformFNC k` (multi-output functions with framed
variable-length output) over `Cslib.Circuits.Circuit Boolean.signature`, together with:

* `computableInLogSpace_map_range_unary`: a general `Turing.QueryMachine` streaming theorem showing
  that any polynomial-length list `(List.range (len n)).map (fun i ↦ item (n, i))` whose length and
  item functions lie in linear-workspace `ComputableInSpace` is `ComputableInLogSpace` from unary
  `encUnary`.
* `UniformCircuitSpec`: a gate-indexed uniform circuit specification compiling via
  `Cslib.Circuits.Circuit.ofCode` with automatic logspace uniformity and layer-based depth bounds.
* `heapOrGate` / `heapTree_eval`: reverse-heap fan-in-2 balanced binary reduction trees of depth
  `⌈log₂ m⌉ + 1` and linear-space gate descriptions.
* `NL_subset_LogSpaceUniformNC2`, `L_subset_LogSpaceUniformNC2`, and
  `FL_subset_LogSpaceUniformFNC2`: constructive logspace-uniform `NC^2` simulations of `NL`, `L`,
  and `FL` via `Turing.MultiTapeNTM.ConfigurationGraph` and fan-in-2 repeated Boolean matrix
  squaring.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Logspace-Uniform `NC^k` and `FNC^k` Definitions -/

section UniformNCDefs

/-- A Boolean decision function `f : α → Bool` belongs to logspace-uniform `NC^k` (with respect to
encoding `enc`) if there is a family of fan-in-2 De Morgan circuits `C n` of polynomial size and
depth `O((log₂ n + 1) ^ k)` whose binary gate-list code `(C n).code` is computable in deterministic
logspace from unary `1 ^ n`, and which evaluates to `f a` on `enc a`. -/
def LogSpaceUniformNC (k : ℕ) {α : Type} (f : α → Bool) (enc : α ↪ List Bool) : Prop :=
  ∃ (C : ∀ n, Circuit Boolean.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ComputableInLogSpace (fun n ↦ (C n).code) encUnary Boolean.encCode ∧
    (∀ n, (C n).size ≤ s n ∧ (C n).depth ≤ d * (Nat.log 2 n + 1) ^ k) ∧
    ∀ a, ((C (enc a).length).eval Boolean.interpretation (fun i ↦ (enc a)[i.val])) 0 = f a

/-- A function `f : α → β` belongs to logspace-uniform `FNC^k` (with respect to `encIn`, `encOut`)
if there is a family of fan-in-2 De Morgan circuits `C n` with `m n` outputs, polynomial size,
depth `O((log₂ n + 1) ^ k)`, and logspace-computable code `(C n).code` from unary `1 ^ n`, whose
output bitstring unframes (`Turing.MultiTapeTM.unframe`) to `encOut (f a)` on every `a`. -/
def LogSpaceUniformFNC (k : ℕ) {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (m : ℕ → ℕ) (C : ∀ n, Circuit Boolean.signature n (m n)) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ComputableInLogSpace (fun n ↦ (C n).code) encUnary Boolean.encCode ∧
    (∀ n, (C n).size ≤ s n ∧ (C n).depth ≤ d * (Nat.log 2 n + 1) ^ k) ∧
    ∀ a, unframe (List.ofFn ((C (encIn a).length).eval Boolean.interpretation
      (fun i ↦ (encIn a)[i.val]))) = encOut (f a)

/-- Constructor for `LogSpaceUniformNC` from an explicit logspace-uniform circuit family. -/
theorem LogSpaceUniformNC.of_circuit {k : ℕ} {α : Type} {f : α → Bool} {enc : α ↪ List Bool}
    (C : ∀ n, Circuit Boolean.signature n 1) (d : ℕ) (s : ℕ → ℕ)
    (hs : PolynomiallyBounded s)
    (hunif : ComputableInLogSpace (fun n ↦ (C n).code) encUnary Boolean.encCode)
    (hbound : ∀ n, (C n).size ≤ s n ∧ (C n).depth ≤ d * (Nat.log 2 n + 1) ^ k)
    (heval : ∀ a, ((C (enc a).length).eval Boolean.interpretation
      (fun i ↦ (enc a)[i.val])) 0 = f a) :
    LogSpaceUniformNC k f enc :=
  ⟨C, d, s, hs, hunif, hbound, heval⟩

/-- Constructor for `LogSpaceUniformFNC` from an explicit logspace-uniform circuit family. -/
theorem LogSpaceUniformFNC.of_circuit {k : ℕ} {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (m : ℕ → ℕ) (C : ∀ n, Circuit Boolean.signature n (m n)) (d : ℕ) (s : ℕ → ℕ)
    (hs : PolynomiallyBounded s)
    (hunif : ComputableInLogSpace (fun n ↦ (C n).code) encUnary Boolean.encCode)
    (hbound : ∀ n, (C n).size ≤ s n ∧ (C n).depth ≤ d * (Nat.log 2 n + 1) ^ k)
    (heval : ∀ a, unframe (List.ofFn ((C (encIn a).length).eval Boolean.interpretation
      (fun i ↦ (encIn a)[i.val]))) = encOut (f a)) :
    LogSpaceUniformFNC k f encIn encOut :=
  ⟨m, C, d, s, hs, hunif, hbound, heval⟩

/-- Monotonicity of `LogSpaceUniformNC` in the polylog exponent `k`. -/
theorem LogSpaceUniformNC.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : Type} {f : α → Bool}
    {enc : α ↪ List Bool} (hf : LogSpaceUniformNC k₁ f enc) :
    LogSpaceUniformNC k₂ f enc := by
  obtain ⟨C, d, s, hs, hunif, hbound, heval⟩ := hf
  refine ⟨C, d, s, hs, hunif, fun n ↦ ⟨(hbound n).1, ?_⟩, heval⟩
  exact (hbound n).2.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hk))

/-- Monotonicity of `LogSpaceUniformFNC` in the polylog exponent `k`. -/
theorem LogSpaceUniformFNC.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (hf : LogSpaceUniformFNC k₁ f encIn encOut) :
    LogSpaceUniformFNC k₂ f encIn encOut := by
  obtain ⟨m, C, d, s, hs, hunif, hbound, heval⟩ := hf
  refine ⟨m, C, d, s, hs, hunif, fun n ↦ ⟨(hbound n).1, ?_⟩, heval⟩
  exact (hbound n).2.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hk))

/-- Every logspace-uniform `NC^k` predicate belongs to nonuniform `Cslib.Circuits.Boolean.NC k`. -/
theorem LogSpaceUniformNC.mem_NC {k : ℕ} {α : Type} {f : α → Bool} {enc : α ↪ List Bool}
    (hf : LogSpaceUniformNC k f enc) :
    ∃ L ∈ Boolean.NC k, ∀ a, f a = true ↔ enc a ∈ L := by
  classical
  obtain ⟨C, d, s, hs, _, hbound, heval⟩ := hf
  let L : Language Bool :=
    {w | ((C w.length).eval Boolean.interpretation (fun i ↦ w[i.val])) 0 = true}
  refine ⟨L, ⟨d, s, hs, fun n ↦ ⟨C n, ?_, (hbound n).2, (hbound n).1⟩⟩, fun a ↦ ?_⟩
  · intro x
    funext i
    fin_cases i
    change ((C n).eval Boolean.interpretation x) 0 = decide (List.ofFn x ∈ L)
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    have hmem : List.ofFn x ∈ L ↔ ((C n).eval Boolean.interpretation x) 0 = true := by
      change ((C (List.ofFn x).length).eval Boolean.interpretation
        (fun j ↦ (List.ofFn x)[j.val])) 0 = true ↔ _
      have hcast : ∀ (m : ℕ) (hm : m = n) (y : Fin m → Bool),
          (∀ j : Fin m, y j = x ⟨j.val, hm ▸ j.isLt⟩) →
          ((C m).eval Boolean.interpretation y) 0 = ((C n).eval Boolean.interpretation x) 0 := by
        rintro _ rfl y hy
        congr 1
        funext j
        exact hy j
      rw [hcast (List.ofFn x).length hlen _ (fun j ↦ by simp)]
    cases hval : ((C n).eval Boolean.interpretation x) 0 <;> simp [hmem, hval]
  · change f a = true ↔ ((C (enc a).length).eval Boolean.interpretation
      (fun i ↦ (enc a)[i.val])) 0 = true
    rw [heval a]

end UniformNCDefs

/-! ### `ComputableInSpace` Helpers for Arithmetic, Logs, and Circuit Gates -/

section InSpaceHelpers

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- Non-strict comparison `a ≤ b` within a common space budget. -/
theorem budget_natLe {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x ↦ decide (a x ≤ b x)) encIn encBool Bs := by
  refine (budget_finite (encC := encBool) (!·) (budget_natLt hb ha)).of_enc_eq fun x ↦ ?_
  congr 1
  by_cases h : a x ≤ b x
  · simp [h]
  · simp [h]; omega

/-- Boolean negation within a common space budget. -/
theorem budget_boolNot {c : α → Bool} (hc : ComputableInSpace c encIn encBool Bs) :
    ComputableInSpace (fun x ↦ !c x) encIn encBool Bs :=
  budget_finite (encC := encBool) (!·) hc

/-- Boolean conjunction within a common space budget. -/
theorem budget_boolAnd' {c₁ c₂ : α → Bool} (h₁ : ComputableInSpace c₁ encIn encBool Bs)
    (h₂ : ComputableInSpace c₂ encIn encBool Bs) :
    ComputableInSpace (fun x ↦ c₁ x && c₂ x) encIn encBool Bs :=
  (budget_ite h₁ h₂ (budget_const false)).of_enc_eq fun x ↦ by cases c₁ x <;> rfl

/-- Boolean disjunction within a common space budget. -/
theorem budget_boolOr' {c₁ c₂ : α → Bool} (h₁ : ComputableInSpace c₁ encIn encBool Bs)
    (h₂ : ComputableInSpace c₂ encIn encBool Bs) :
    ComputableInSpace (fun x ↦ c₁ x || c₂ x) encIn encBool Bs :=
  (budget_ite h₁ (budget_const true) h₂).of_enc_eq fun x ↦ by cases c₁ x <;> rfl

/-- Step function for computing `(2 ^ Nat.clog 2 m, Nat.clog 2 m)` by doubling. -/
private def clogStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if s.2.1 < s.1 then (s.1, 2 * s.2.1, s.2.2 + 1) else s

private theorem clogStep_iter_fixed (m p d : ℕ) (h : m ≤ p) (k : ℕ) :
    clogStep^[k] (m, p, d) = (m, p, d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [clogStep, Nat.not_lt.mpr h]

private theorem clogStep_iter_of_le (m : ℕ) :
    ∀ k ≤ Nat.clog 2 m, clogStep^[k] (m, 1, 0) = (m, 2 ^ k, k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk_lt : k < Nat.clog 2 m := Nat.lt_of_succ_le hk
    have hpow_lt : 2 ^ k < m := by
      by_contra hge
      push Not at hge
      have : Nat.clog 2 m ≤ k := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
      omega
    rw [Function.iterate_succ_apply', ih hk_lt.le]
    simp [clogStep, hpow_lt, pow_succ']

private theorem clogStep_iter_self (m : ℕ) :
    clogStep^[m] (m, 1, 0) = (m, 2 ^ Nat.clog 2 m, Nat.clog 2 m) := by
  have hle : Nat.clog 2 m ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
  have hsplit : m = (m - Nat.clog 2 m) + Nat.clog 2 m := by omega
  have h : clogStep^[m] (m, 1, 0) = clogStep^[(m - Nat.clog 2 m) + Nat.clog 2 m] (m, 1, 0) :=
    congrArg (fun k ↦ clogStep^[k] (m, 1, 0)) hsplit
  rw [h, Function.iterate_add_apply, clogStep_iter_of_le m (Nat.clog 2 m) le_rfl]
  exact clogStep_iter_fixed m (2 ^ Nat.clog 2 m) (Nat.clog 2 m) (Nat.le_pow_clog one_lt_two m) _

private theorem clogStep_bound (m k : ℕ) :
    (clogStep^[k] (m, 1, 0)).1 = m ∧
      (clogStep^[k] (m, 1, 0)).2.1 ≤ 2 * m + 1 ∧
      (clogStep^[k] (m, 1, 0)).2.2 ≤ m := by
  rcases le_or_gt k (Nat.clog 2 m) with hk | hk
  · rw [clogStep_iter_of_le m k hk]
    dsimp only
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hprev_lt : 2 ^ (k - 1) < m := by
          by_contra hge
          push Not at hge
          have : Nat.clog 2 m ≤ k - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
          omega
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
    · have : Nat.clog 2 m ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
      omega
  · have hsplit : k = (k - Nat.clog 2 m) + Nat.clog 2 m := by omega
    have h : clogStep^[k] (m, 1, 0) = clogStep^[(k - Nat.clog 2 m) + Nat.clog 2 m] (m, 1, 0) :=
      congrArg (fun j ↦ clogStep^[j] (m, 1, 0)) hsplit
    rw [h, Function.iterate_add_apply, clogStep_iter_of_le m (Nat.clog 2 m) le_rfl,
      clogStep_iter_fixed m _ _ (Nat.le_pow_clog one_lt_two m)]
    dsimp only
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
      · rw [h0]; simp
      · have hprev_lt : 2 ^ (Nat.clog 2 m - 1) < m := by
          by_contra hge
          push Not at hge
          have : Nat.clog 2 m ≤ Nat.clog 2 m - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
          omega
        have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
          conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
        omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le

/-- Computing `(2 ^ Nat.clog 2 m, Nat.clog 2 m)` in linear binary workspace. -/
theorem clog2Pair_inSpace :
    ComputableInSpace (fun m : ℕ ↦ (2 ^ Nat.clog 2 m, Nat.clog 2 m))
      encNat (encPair encNat encNat) fun m ↦ (encNat m).length := by
  let encS : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)
  have hstep : ComputableInSpace clogStep encS encS fun s ↦ (encS s).length := by
    have h1 : ComputableInSpace (fun s : ℕ × ℕ × ℕ ↦ s.1) encS encNat fun s ↦ (encS s).length :=
      ComputableInSpace.fst encNat (encPair encNat encNat)
    have h23 : ComputableInSpace (fun s : ℕ × ℕ × ℕ ↦ s.2) encS (encPair encNat encNat)
        fun s ↦ (encS s).length :=
      ComputableInSpace.snd encNat (encPair encNat encNat)
    have h2 : ComputableInSpace (fun s : ℕ × ℕ × ℕ ↦ s.2.1) encS encNat fun s ↦ (encS s).length :=
      h23.fst'
    have h3 : ComputableInSpace (fun s : ℕ × ℕ × ℕ ↦ s.2.2) encS encNat fun s ↦ (encS s).length :=
      h23.snd'
    have hcond := budget_natLt h2 h1
    have hbranch := budget_prod h1 (budget_prod (budget_natMul (budget_const 2) h2)
      (budget_natSucc h3))
    have hid : ComputableInSpace (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) encS encS fun s ↦ (encS s).length :=
      budget_prod h1 (budget_prod h2 h3)
    exact (budget_ite hcond hbranch hid).of_enc_eq fun s ↦ by
      unfold clogStep
      by_cases h : s.2.1 < s.1 <;> simp [h, encS]
  have hid : ComputableInSpace (fun m : ℕ ↦ m) encNat encNat fun m ↦ (encNat m).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  have hinit : ComputableInSpace (fun m : ℕ ↦ (m, 1, 0)) encNat encS fun m ↦ (encNat m).length :=
    budget_prod hid (budget_prod (budget_const 1) (budget_const 0))
  have hlen : ∀ m : ℕ, ∀ k ≤ m,
      (encS (clogStep^[k] (m, 1, 0))).length ≤ 16 * ((encNat m).length + 4) := by
    intro m k _
    obtain ⟨h1, h2, h3⟩ := clogStep_bound m k
    have hl1 : (encNat (clogStep^[k] (m, 1, 0)).1).length ≤ (encNat m).length := by rw [h1]
    have hl2 : (encNat (clogStep^[k] (m, 1, 0)).2.1).length ≤ (encNat m).length + 2 := by
      have hm1 : 2 * m + 1 < 2 ^ ((encNat m).length + 2) := by
        have hlt : m < 2 ^ (encNat m).length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self m
        rw [pow_add]
        omega
      exact length_encNat_le_of_lt_two_pow (h2.trans_lt hm1)
    have hl3 : (encNat (clogStep^[k] (m, 1, 0)).2.2).length ≤ (encNat m).length := by
      have hlt : m < 2 ^ (encNat m).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self m
      exact length_encNat_le_of_lt_two_pow (h3.trans_lt hlt)
    have hpair : (encS (clogStep^[k] (m, 1, 0))).length =
        2 * (encNat (clogStep^[k] (m, 1, 0)).1).length + 1 +
          (2 * (encNat (clogStep^[k] (m, 1, 0)).2.1).length + 1 +
            (encNat (clogStep^[k] (m, 1, 0)).2.2).length) := by
      simp [encS, encPair, length_frame]
    omega
  have hB : (fun m : ℕ ↦ 16 * ((encNat m).length + 4)) ≼ fun m ↦ (encNat m).length :=
    ⟨64, fun m ↦ by dsimp only; omega⟩
  have hiter := budget_iterate hid hinit hstep hlen hB
  refine (hiter.snd').of_enc_eq fun m ↦ ?_
  rw [clogStep_iter_self m]

/-- `2 ^ Nat.clog 2 (a x)` within a common space budget. -/
theorem budget_powClog2 {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x ↦ 2 ^ Nat.clog 2 (a x)) encIn encNat Bs :=
  (budget_comp_linear clog2Pair_inSpace ha).fst'

/-- `Nat.clog 2 (a x)` within a common space budget. -/
theorem budget_clog2 {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x ↦ Nat.clog 2 (a x)) encIn encNat Bs :=
  (budget_comp_linear clog2Pair_inSpace ha).snd'

/-- `Nat.log 2 (a x)` within a common space budget. -/
theorem budget_log2 {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x ↦ Nat.log 2 (a x)) encIn encNat Bs := by
  have hpow := budget_powClog2 ha
  have hcl := budget_clog2 ha
  have heq := budget_natEq hpow ha
  have hzero := budget_natIsZero ha
  refine (budget_ite hzero (budget_const 0) (budget_ite heq hcl (budget_natPred hcl))).of_enc_eq
    fun x ↦ ?_
  congr 1
  rcases Nat.eq_zero_or_pos (a x) with h0 | hpos
  · simp [h0]
  · simp only [hpos.ne', decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : 2 ^ Nat.clog 2 (a x) = a x
    · simp only [hp, decide_true, ↓reduceIte]
      have hlog : Nat.log 2 (2 ^ Nat.clog 2 (a x)) = Nat.clog 2 (a x) := Nat.log_pow one_lt_two _
      rw [hp] at hlog
      exact hlog
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : a x < 2 ^ Nat.clog 2 (a x) :=
        lt_of_le_of_ne (Nat.le_pow_clog one_lt_two (a x)) (Ne.symm hp)
      have hcl_pos : 1 ≤ Nat.clog 2 (a x) := by
        by_contra hc0
        have : Nat.clog 2 (a x) = 0 := by omega
        rw [this] at hge
        omega
      have hprev : 2 ^ (Nat.clog 2 (a x) - 1) ≤ a x := by
        by_contra hlt
        push Not at hlt
        have : Nat.clog 2 (a x) ≤ Nat.clog 2 (a x) - 1 :=
          (Nat.clog_le_iff_le_pow one_lt_two).mpr hlt.le
        omega
      have hlog_ge : Nat.clog 2 (a x) - 1 ≤ Nat.log 2 (a x) :=
        Nat.le_log_of_pow_le one_lt_two hprev
      have hlog_lt : Nat.log 2 (a x) < Nat.clog 2 (a x) :=
        (Nat.log_lt_iff_lt_pow one_lt_two hpos.ne').mpr hge
      omega

/-- Encoding a 0-ary De Morgan gate `(op, [])` within a space budget. -/
theorem budget_gate0 (op : Boolean.Op) :
    ComputableInSpace (fun _ : α ↦ (op, ([] : List ℕ))) encIn Boolean.encGate Bs :=
  budget_const (op, [])

/-- Encoding a 1-ary De Morgan gate `(op, [w])` within a space budget. -/
theorem budget_gate1 (op : Boolean.Op) {w : α → ℕ}
    (hw : ComputableInSpace w encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (op, [w x])) encIn Boolean.encGate Bs :=
  budget_prod (budget_const op) (budget_cons hw (budget_const []))

/-- Encoding a 2-ary De Morgan gate `(op, [w₁, w₂])` within a space budget. -/
theorem budget_gate2 (op : Boolean.Op) {w₁ w₂ : α → ℕ}
    (h₁ : ComputableInSpace w₁ encIn encNat Bs)
    (h₂ : ComputableInSpace w₂ encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (op, [w₁ x, w₂ x])) encIn Boolean.encGate Bs :=
  budget_prod (budget_const op) (budget_cons h₁ (budget_cons h₂ (budget_const [])))

end InSpaceHelpers

/-! ### `QueryMachine` Unary Streaming Lemma -/

section UnaryStreaming

/-- **Unary logspace list streaming**: if `len : ℕ → ℕ` is polynomially bounded and computable in
linear binary workspace, and `item : ℕ × ℕ → β` is computable in linear binary workspace, then
`n ↦ (List.range (len n)).map (fun i ↦ item (n, i))` is computable in logarithmic space from unary
`encUnary` to `encList encB`. -/
theorem computableInLogSpace_map_range_unary {β : Type} {encB : β ↪ List Bool}
    {len : ℕ → ℕ} {item : ℕ × ℕ → β}
    (hlen : ComputableInSpace len encNat encNat fun n ↦ (encNat n).length)
    (hlen_poly : ∃ d : ℕ, ∀ n, len n ≤ (n + 2) ^ d)
    (hitem : ComputableInSpace item (encPair encNat encNat) encB
      fun p ↦ (encPair encNat encNat p).length) :
    ComputableInLogSpace (fun n ↦ (List.range (len n)).map fun i ↦ item (n, i))
      encUnary (encList encB) := by
  let σ := Bool × (ℕ × ℕ)
  let encS : σ ↪ List Bool := encPair encBool (encPair encNat encNat)
  let M : QueryMachine σ :=
    { init := (false, 0, 0)
      query := fun s ↦ s.2.1
      next := fun p ↦
        if !p.1.1 then
          if p.2.isSome then (false, p.1.2.1 + 1, 0) else (true, p.1.2.1, 0)
        else
          (true, p.1.2.1, p.1.2.2 + 1)
      emit := fun p ↦
        if p.1.1 then frame (encB (item p.1.2)) else []
      halted := fun s ↦ s.1 && decide (len s.2.1 ≤ s.2.2)
      finish := fun _ ↦ [] }
  -- Space certificates for the 5 components of `M`.
  have hS_ph : ComputableInSpace (fun s : σ ↦ s.1) encS encBool fun s ↦ (encS s).length :=
    ComputableInSpace.fst encBool (encPair encNat encNat)
  have hS_ni : ComputableInSpace (fun s : σ ↦ s.2) encS (encPair encNat encNat)
      fun s ↦ (encS s).length :=
    ComputableInSpace.snd encBool (encPair encNat encNat)
  have hS_n : ComputableInSpace (fun s : σ ↦ s.2.1) encS encNat fun s ↦ (encS s).length :=
    hS_ni.fst'
  have hS_i : ComputableInSpace (fun s : σ ↦ s.2.2) encS encNat fun s ↦ (encS s).length :=
    hS_ni.snd'
  have hquery : ComputableInSpace M.query encS encNat fun s ↦ (encS s).length := hS_n
  have hhalted : ComputableInSpace M.halted encS encBool fun s ↦ (encS s).length :=
    budget_boolAnd' hS_ph (budget_natLe (budget_comp_linear hlen hS_n) hS_i)
  have hfinish : ComputableInSpace M.finish encS encBits fun s ↦ (encS s).length :=
    budget_const []
  let encR := QueryMachine.encStateRead encS
  have hR_s : ComputableInSpace (fun p : σ × Option Bool ↦ p.1) encR encS
      fun p ↦ (encR p).length :=
    ComputableInSpace.fst encS (encOption encBool)
  have hR_b : ComputableInSpace (fun p : σ × Option Bool ↦ p.2) encR (encOption encBool)
      fun p ↦ (encR p).length :=
    ComputableInSpace.snd encS (encOption encBool)
  have hR_ph : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.1) encR encBool
      fun p ↦ (encR p).length :=
    hR_s.fst'
  have hR_ni : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.2) encR (encPair encNat encNat)
      fun p ↦ (encR p).length :=
    hR_s.snd'
  have hR_n : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.2.1) encR encNat
      fun p ↦ (encR p).length :=
    hR_ni.fst'
  have hR_i : ComputableInSpace (fun p : σ × Option Bool ↦ p.1.2.2) encR encNat
      fun p ↦ (encR p).length :=
    hR_ni.snd'
  have hnext : ComputableInSpace M.next encR encS fun p ↦ (encR p).length :=
    budget_ite (budget_boolNot hR_ph)
      (budget_ite (budget_optionIsSome hR_b)
        (budget_prod (budget_const false) (budget_prod (budget_natSucc hR_n) (budget_const 0)))
        (budget_prod (budget_const true) (budget_prod hR_n (budget_const 0))))
      (budget_prod (budget_const true) (budget_prod hR_n (budget_natSucc hR_i)))
  have hemit : ComputableInSpace M.emit encR encBits fun p ↦ (encR p).length :=
    budget_ite hR_ph
      (budget_comp_linear (g := fun b ↦ frame (encB b)) (ComputableInSpace.frame encB)
        (budget_comp_linear hitem hR_ni))
      (budget_const [])
  -- Exact trace of `M.run (encUnary N) t`.
  have hrun_phase0 (N : ℕ) : ∀ t ≤ N, M.run (encUnary N) t = (false, t, 0) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      rw [QueryMachine.run, Function.iterate_succ_apply']
      change M.step (encUnary N) (M.run (encUnary N) t) = _
      rw [hprev]
      have hread : (encUnary N)[t]? = some true := by
        rw [encUnary_apply, List.getElem?_replicate]
        simp only [show t < N by omega, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Option.isSome_some]
  have hrun_phase1 (N : ℕ) : ∀ i ≤ len N, M.run (encUnary N) (N + 1 + i) = (true, N, i) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.add_zero, QueryMachine.run, Function.iterate_succ_apply']
      change M.step (encUnary N) (M.run (encUnary N) N) = _
      rw [hrun_phase0 N N le_rfl]
      have hread : (encUnary N)[N]? = none := by
        rw [encUnary_apply, List.getElem?_replicate]
        simp only [lt_irrefl, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, hread, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Option.isSome_none]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [show N + 1 + (i + 1) = (N + 1 + i) + 1 by omega, QueryMachine.run,
        Function.iterate_succ_apply']
      change M.step (encUnary N) (M.run (encUnary N) (N + 1 + i)) = _
      rw [hprev]
      have hnotle : ¬(len N ≤ i) := by omega
      simp [QueryMachine.step, M, hnotle]
  let time (N : ℕ) : ℕ := N + 1 + len N
  have hhalt (N : ℕ) : M.halted (M.run (encUnary N) (time N)) = true := by
    rw [hrun_phase1 N (len N) le_rfl]
    simp [M]
  have hpre (N : ℕ) : ∀ t < time N, M.halted (M.run (encUnary N) t) = false := by
    intro t ht
    rcases le_or_gt t N with hle | hgt
    · rw [hrun_phase0 N t hle]
      simp [M]
    · dsimp only [time] at ht
      have hi : t - (N + 1) < len N := by omega
      have hteq : t = N + 1 + (t - (N + 1)) := by omega
      rw [hteq, hrun_phase1 N (t - (N + 1)) hi.le]
      simp [M, show ¬(len N ≤ t - (N + 1)) by omega]
  have hout (N : ℕ) :
      encList encB ((List.range (len N)).map fun i ↦ item (N, i)) =
        M.output (encUnary N) (time N) := by
    rw [M.output_eq_of_not_halted (encUnary N) (hpre N)]
    have hfin : M.finish (M.run (encUnary N) (time N)) = [] := rfl
    rw [hfin, List.append_nil]
    have hsplit : List.range (time N) =
        List.range (N + 1) ++ (List.range (len N)).map (fun i ↦ N + 1 + i) := by
      dsimp only [time]
      rw [List.range_add]
    rw [hsplit, List.map_append, List.flatten_append]
    have hpref_nil :
        ((List.range (N + 1)).map fun i ↦
          M.emit (M.run (encUnary N) i, M.read (encUnary N) (M.run (encUnary N) i))).flatten =
          [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht_le : t ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
      rw [hrun_phase0 N t ht_le]
      rfl
    rw [hpref_nil, List.nil_append, List.map_map]
    have hsuf :
        (List.range (len N)).map ((fun i ↦
          M.emit (M.run (encUnary N) i, M.read (encUnary N) (M.run (encUnary N) i))) ∘
            (fun i ↦ N + 1 + i)) =
          (List.range (len N)).map (fun i ↦ frame (encB (item (N, i)))) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hi_lt : i < len N := List.mem_range.mp hi
      simp only [Function.comp_apply]
      rw [hrun_phase1 N i hi_lt.le]
      rfl
    rw [hsuf]
    change ((List.range (len N)).map (fun i ↦ item (N, i))).flatMap (frame ∘ encB) = _
    rw [List.flatMap_map, List.flatMap]
    rfl
  obtain ⟨d, hpoly⟩ := hlen_poly
  have hsize : ∃ C, ∀ N, ∀ t ≤ time N,
      (encS (M.run (encUnary N) t)).length ≤ C * (Nat.log2 (encUnary N).length + 1) := by
    refine ⟨8 * (d + 4), fun N t ht ↦ ?_⟩
    have hlen_u : (encUnary N).length = N := by rw [encUnary_apply, List.length_replicate]
    rw [hlen_u]
    have hstate_le : (M.run (encUnary N) t).2.1 ≤ N ∧ (M.run (encUnary N) t).2.2 ≤ len N := by
      rcases le_or_gt t N with hle | hgt
      · rw [hrun_phase0 N t hle]
        exact ⟨hle, Nat.zero_le _⟩
      · dsimp only [time] at ht
        have hteq : t = N + 1 + (t - (N + 1)) := by omega
        have hi : t - (N + 1) ≤ len N := by omega
        rw [hteq, hrun_phase1 N (t - (N + 1)) hi]
        exact ⟨le_rfl, hi⟩
    have hln : (encNat (M.run (encUnary N) t).2.1).length ≤ Nat.log2 N + 1 :=
      length_encNat_le_log2 hstate_le.1
    have hli : (encNat (M.run (encUnary N) t).2.2).length ≤ (d + 1) * (Nat.log2 N + 2) :=
      length_encNat_le_of_le_pow_add_two (hstate_le.2.trans (hpoly N))
    have hpair : (encS (M.run (encUnary N) t)).length =
        2 * (encBool (M.run (encUnary N) t).1).length + 1 +
          (2 * (encNat (M.run (encUnary N) t).2.1).length + 1 +
            (encNat (M.run (encUnary N) t).2.2).length) := by
      change (frame (encBool (M.run (encUnary N) t).1) ++
          (frame (encNat (M.run (encUnary N) t).2.1) ++
            encNat (M.run (encUnary N) t).2.2)).length = _
      simp only [List.length_append, length_frame]
    have hlb : (encBool (M.run (encUnary N) t).1).length = 1 := rfl
    rw [hpair, hlb]
    nlinarith
  exact M.computableInLogSpace hquery hnext hemit hhalted hfinish time hhalt hpre hout hsize

end UnaryStreaming

/-! ### Gate-Indexed Uniform De Morgan Circuit Families -/

section GateIndexedCircuits

/-- A gate-indexed uniform family of fan-in-2 De Morgan circuits: for input length `n`, the
circuit has `numGates n` gates indexed by `g < numGates n` via `gateAt (n, g)` and `numOutputs n`
output wires indexed by `j < numOutputs n` via `outputAt (n, j)`. -/
structure UniformCircuitSpec where
  /-- Number of gates at input length `n`. -/
  numGates : ℕ → ℕ
  /-- Gate specification `(op, inputWires)` for input length `n` and gate index `g`. -/
  gateAt : ℕ × ℕ → Boolean.Op × List ℕ
  /-- Number of output wires at input length `n`. -/
  numOutputs : ℕ → ℕ
  /-- Output wire index for input length `n` and output index `j`. -/
  outputAt : ℕ × ℕ → ℕ
  /-- Well-formedness of every gate (`arity` matches and wires point strictly earlier). -/
  gate_wf : ∀ n g, g < numGates n →
    (gateAt (n, g)).2.length = Boolean.signature.Arity (gateAt (n, g)).1 ∧
    ∀ w ∈ (gateAt (n, g)).2, w < n + g
  /-- Well-formedness of every output wire. -/
  output_wf : ∀ n j, j < numOutputs n → outputAt (n, j) < n + numGates n
  /-- Polynomial bound on gate count. -/
  numGates_poly : ∃ d : ℕ, ∀ n, numGates n ≤ (n + 2) ^ d
  /-- Polynomial bound on output count. -/
  numOutputs_poly : ∃ d : ℕ, ∀ n, numOutputs n ≤ (n + 2) ^ d
  /-- Linear binary workspace computability of `numGates`. -/
  numGates_inSpace : ComputableInSpace numGates encNat encNat fun n ↦ (encNat n).length
  /-- Linear binary workspace computability of `gateAt`. -/
  gateAt_inSpace : ComputableInSpace gateAt (encPair encNat encNat) Boolean.encGate
    fun p ↦ (encPair encNat encNat p).length
  /-- Linear binary workspace computability of `numOutputs`. -/
  numOutputs_inSpace : ComputableInSpace numOutputs encNat encNat fun n ↦ (encNat n).length
  /-- Linear binary workspace computability of `outputAt`. -/
  outputAt_inSpace : ComputableInSpace outputAt (encPair encNat encNat) encNat
    fun p ↦ (encPair encNat encNat p).length

namespace UniformCircuitSpec

/-- Gate list of `F` at input length `n`. -/
def gatesList (F : UniformCircuitSpec) (n : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range (F.numGates n)).map fun g ↦ F.gateAt (n, g)

/-- Output wire list of `F` at input length `n`. -/
def outputsList (F : UniformCircuitSpec) (n : ℕ) : List ℕ :=
  (List.range (F.numOutputs n)).map fun j ↦ F.outputAt (n, j)

/-- Well-formedness of `F.gatesList n` as a `Program` code from wire `0`. -/
theorem isCodeFrom_gatesList (F : UniformCircuitSpec) (n : ℕ) :
    Program.IsCodeFrom Boolean.signature n 0 (F.gatesList n) := by
  refine Program.isCodeFrom_of_getElem fun g hg ↦ ?_
  have hg' : g < F.numGates n := by simpa [gatesList] using hg
  simpa [gatesList, Nat.add_zero] using F.gate_wf n g hg'

/-- Existence of the typed `Circuit Boolean.signature n (F.numOutputs n)` decoded from `F`. -/
theorem isSome_ofCode (F : UniformCircuitSpec) (n : ℕ) :
    (Circuit.ofCode (σ := Boolean.signature) n (F.numOutputs n)
      (F.gatesList n, F.outputsList n)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨F.isCodeFrom_gatesList n, by simp [outputsList], fun w hw ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  have hj' : j < F.numOutputs n := List.mem_range.mp hj
  simpa [gatesList] using F.output_wf n j hj'

/-- The typed fan-in-2 De Morgan circuit at input length `n`. -/
def circuit (F : UniformCircuitSpec) (n : ℕ) :
    Circuit Boolean.signature n (F.numOutputs n) :=
  (Circuit.ofCode n (F.numOutputs n) (F.gatesList n, F.outputsList n)).get (F.isSome_ofCode n)

/-- The code of `F.circuit n` is literally `(F.gatesList n, F.outputsList n)`. -/
theorem code_circuit (F : UniformCircuitSpec) (n : ℕ) :
    (F.circuit n).code = (F.gatesList n, F.outputsList n) := by
  apply Circuit.code_of_ofCode_eq_some
  exact Option.some_get (F.isSome_ofCode n) |> Eq.symm

/-- The size of `F.circuit n` equals `F.numGates n`. -/
theorem size_circuit (F : UniformCircuitSpec) (n : ℕ) :
    (F.circuit n).size = F.numGates n := by
  rw [← Circuit.length_code_fst, F.code_circuit]
  simp [gatesList]

/-- The gate-list code of `F.circuit` is computable in deterministic logspace from unary `1 ^ n`. -/
theorem computableInLogSpace_code (F : UniformCircuitSpec) :
    ComputableInLogSpace (fun n ↦ (F.circuit n).code) encUnary Boolean.encCode := by
  have hgates : ComputableInLogSpace F.gatesList encUnary (encList Boolean.encGate) :=
    computableInLogSpace_map_range_unary F.numGates_inSpace F.numGates_poly F.gateAt_inSpace
  have houts : ComputableInLogSpace F.outputsList encUnary (encList encNat) :=
    computableInLogSpace_map_range_unary F.numOutputs_inSpace F.numOutputs_poly F.outputAt_inSpace
  exact (ComputableInLogSpace.pair hgates houts).congr fun n ↦
    congrArg Boolean.encCode (F.code_circuit n)

/-- Indexing into `F.gatesList n` at a valid gate index `g < F.numGates n`. -/
theorem getElem?_gatesList (F : UniformCircuitSpec) (n : ℕ) {g : ℕ} (hg : g < F.numGates n) :
    (F.gatesList n)[g]? = some (F.gateAt (n, g)) := by
  simp [gatesList, hg]

/-- Size of `F.circuit` is polynomially bounded. -/
theorem polynomiallyBounded_size (F : UniformCircuitSpec) :
    PolynomiallyBounded fun n ↦ (F.circuit n).size := by
  obtain ⟨d, hd⟩ := F.numGates_poly
  have hpoly : PolynomiallyBounded fun n : ℕ ↦ (n + 2) ^ d := by fun_prop
  exact hpoly.mono_of_le fun n ↦ by rw [F.size_circuit]; exact hd n

/-- Evaluating wire `n + g` in `evalCode` for `F.gatesList n`. -/
theorem getD_evalCode_gate (F : UniformCircuitSpec) (n : ℕ) (x : BitString n)
    {g : ℕ} (hg : g < F.numGates n) :
    (evalCode Boolean.interpretation false (List.ofFn x) (F.gatesList n)).getD (n + g) false =
      Boolean.interpretation (F.gateAt (n, g)).1 fun a ↦
        (F.gateAt (n, g)).2[a.val]?.elim false
          ((evalCode Boolean.interpretation false (List.ofFn x) (F.gatesList n)).getD · false) := by
  have hget : (F.gatesList n)[g]? = some (F.gateAt (n, g)) := by
    simp [gatesList, hg]
  have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
    (by simpa [List.length_ofFn] using F.isCodeFrom_gatesList n) hget
  simpa [List.length_ofFn] using h

/-- Evaluating output `j` of `F.circuit n` reads wire `F.outputAt (n, j)` of the trace. -/
theorem eval_circuit_eq (F : UniformCircuitSpec) (n : ℕ) (x : BitString n)
    (j : Fin (F.numOutputs n)) :
    (F.circuit n).eval Boolean.interpretation x j =
      (evalCode Boolean.interpretation false (List.ofFn x) (F.gatesList n)).getD
        (F.outputAt (n, j.val)) false := by
  rw [Circuit.eval_eq_getD _ _ false x j]
  have hcode := F.code_circuit n
  have hout : ((F.circuit n).outputs j).toNat = F.outputAt (n, j.val) := by
    have h2 : (F.circuit n).code.2 = F.outputsList n := congrArg Prod.snd hcode
    have hget := congrArg (fun l : List ℕ ↦ l[j.val]?) h2
    simp only [Circuit.code, List.getElem?_ofFn, j.isLt, ↓reduceDIte, outputsList,
      List.getElem?_map, List.getElem?_range, Option.map_some, Option.some.injEq] at hget
    exact hget
  rw [congrArg Prod.fst hcode, hout]

/-- Depth of wire `i` in `F.gatesList n` under `depthInterpretation 1`. -/
def wireDepth (F : UniformCircuitSpec) (n i : ℕ) : ℕ :=
  (evalCode (depthInterpretation (σ := Boolean.signature) 1) 0
    (List.replicate n 0) (F.gatesList n)).getD i 0

/-- Evaluation of a Boolean constant gate under `Boolean.interpretation`. -/
theorem boolInterp_const (b : Bool) (x : Fin 0 → Bool) :
    Boolean.interpretation (.const b) x = b := rfl

/-- Every input wire `< n` has depth `0`. -/
theorem wireDepth_lt_input (F : UniformCircuitSpec) (n : ℕ) {w : ℕ} (hw : w < n) :
    F.wireDepth n w = 0 := by
  unfold wireDepth
  rw [getD_evalCode_of_lt _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem wireDepth_gate_eq (F : UniformCircuitSpec) (n : ℕ) {g : ℕ}
    (hg : g < F.numGates n) :
    F.wireDepth n (n + g) =
      Finset.univ.sup (fun a : Fin (Boolean.signature.Arity (F.gateAt (n, g)).1) ↦
        (F.gateAt (n, g)).2[a.val]?.elim 0 (F.wireDepth n)) + 1 := by
  unfold wireDepth
  have hget : (F.gatesList n)[g]? = some (F.gateAt (n, g)) := by simp [gatesList, hg]
  have heval := getD_evalCode (depthInterpretation (σ := Boolean.signature) 1) 0
    (List.replicate n 0)
    (by simpa [List.length_replicate] using F.isCodeFrom_gatesList n) hget
  simp only [List.length_replicate] at heval
  rw [heval]
  simp only [depthInterpretation, Pi.one_apply]
  rw [Fin.foldl_max_eq_max_sup]
  omega

/-- Every gate wire `n + g` has depth at least `1`. -/
theorem one_le_wireDepth_gate (F : UniformCircuitSpec) (n : ℕ) {g : ℕ} (hg : g < F.numGates n) :
    1 ≤ F.wireDepth n (n + g) := by
  rw [F.wireDepth_gate_eq n hg]; omega

/-- Every input wire of gate `g` has strictly smaller `wireDepth` than gate `n + g`. -/
theorem wireDepth_lt_of_mem_gate (F : UniformCircuitSpec) (n : ℕ) {g : ℕ} (hg : g < F.numGates n)
    {w : ℕ} (hw : w ∈ (F.gateAt (n, g)).2) :
    F.wireDepth n w < F.wireDepth n (n + g) := by
  rw [F.wireDepth_gate_eq n hg]
  have hwf := F.gate_wf n g hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  let a : Fin (Boolean.signature.Arity (F.gateAt (n, g)).1) := ⟨k, hwf.1 ▸ hk⟩
  have hle :
      (F.gateAt (n, g)).2[a.val]?.elim 0 (F.wireDepth n) ≤
        Finset.univ.sup (fun b : Fin (Boolean.signature.Arity (F.gateAt (n, g)).1) ↦
          (F.gateAt (n, g)).2[b.val]?.elim 0 (F.wireDepth n)) :=
    Finset.le_sup (f := fun b : Fin (Boolean.signature.Arity (F.gateAt (n, g)).1) ↦
      (F.gateAt (n, g)).2[b.val]?.elim 0 (F.wireDepth n)) (Finset.mem_univ a)
  simp only [a, List.getElem?_eq_getElem hk, Option.elim_some] at hle
  exact Nat.lt_succ_of_le hle

/-- Layer-based per-wire depth bound: if `layer : ℕ → ℕ` assigns depth `0` to inputs `< n` and
strictly increases across every gate edge, then `F.wireDepth n i ≤ layer i` for all wires `i`. -/
theorem wireDepth_le_of_layer (F : UniformCircuitSpec) (n : ℕ) (layer : ℕ → ℕ)
    (h_pos : ∀ g < F.numGates n, 1 ≤ layer (n + g))
    (h_step : ∀ g < F.numGates n, ∀ w ∈ (F.gateAt (n, g)).2, layer w < layer (n + g)) :
    ∀ i < n + F.numGates n, F.wireDepth n i ≤ layer i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rcases lt_or_ge i n with hlt | hge
    · rw [F.wireDepth_lt_input n hlt]
      exact Nat.zero_le _
    · set g := i - n
      have hg : g < F.numGates n := by omega
      have hi_eq : i = n + g := by omega
      rw [hi_eq, F.wireDepth_gate_eq n hg]
      have hwf := F.gate_wf n g hg
      have hlayer_pos : 1 ≤ layer (n + g) := h_pos g hg
      have hsup :
          Finset.univ.sup (fun a : Fin (Boolean.signature.Arity (F.gateAt (n, g)).1) ↦
            (F.gateAt (n, g)).2[a.val]?.elim 0 (F.wireDepth n)) ≤ layer (n + g) - 1 := by
        rw [Finset.sup_le_iff]
        intro a _
        have ha_lt : a.val < (F.gateAt (n, g)).2.length := hwf.1.symm ▸ a.isLt
        rw [List.getElem?_eq_getElem ha_lt, Option.elim_some]
        have hw_mem : (F.gateAt (n, g)).2[a.val] ∈ (F.gateAt (n, g)).2 :=
          List.getElem_mem ha_lt
        have hw_lt : (F.gateAt (n, g)).2[a.val] < n + g := hwf.2 _ hw_mem
        have hstep_lt := h_step g hg _ hw_mem
        have hw_lt_i : (F.gateAt (n, g)).2[a.val] < i := by omega
        have hih := ih _ hw_lt_i (by omega)
        omega
      omega

/-- Layer-based depth bound: if `layer : ℕ → ℕ` assigns depth `0` to inputs `< n`, strictly
increases across every gate edge, and stays `≤ D` on all gates, then `(F.circuit n).depth ≤ D`. -/
theorem depth_circuit_le_of_layer (F : UniformCircuitSpec) (n D : ℕ) (layer : ℕ → ℕ)
    (h_in : ∀ w < n, layer w = 0)
    (h_pos : ∀ g < F.numGates n, 1 ≤ layer (n + g))
    (h_step : ∀ g < F.numGates n, ∀ w ∈ (F.gateAt (n, g)).2, layer w < layer (n + g))
    (h_top : ∀ g < F.numGates n, layer (n + g) ≤ D) :
    (F.circuit n).depth ≤ D := by
  rw [← Circuit.depthWith_one]
  refine Circuit.depthWith_le_of_evalCode 1 (F.circuit n) ?_
  rw [congrArg Prod.fst (F.code_circuit n)]
  set tr := evalCode (depthInterpretation (σ := Boolean.signature) 1) 0
    (List.replicate n 0) (F.gatesList n)
  have htr_len : tr.length = n + F.numGates n := by
    simp [tr, length_evalCode, gatesList]
  have hbound := F.wireDepth_le_of_layer n layer h_pos h_step
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hi' : i < n + F.numGates n := htr_len ▸ hi
  have hget : tr[i] = F.wireDepth n i := by
    dsimp only [wireDepth, tr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget]
  refine (hbound i hi').trans ?_
  rcases lt_or_ge i n with hlt | hge
  · rw [h_in i hlt]; exact Nat.zero_le _
  · have : i = n + (i - n) := by omega
    rw [this]
    exact h_top (i - n) (by omega)

private def castOutputs {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : Circuit Boolean.signature n m₁) : Circuit Boolean.signature n m₂ :=
  h ▸ C

private theorem code_castOutputs {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : Circuit Boolean.signature n m₁) : (castOutputs h C).code = C.code := by
  cases h; rfl

private theorem size_castOutputs {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : Circuit Boolean.signature n m₁) : (castOutputs h C).size = C.size := by
  cases h; rfl

private theorem depth_castOutputs {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (C : Circuit Boolean.signature n m₁) : (castOutputs h C).depth = C.depth := by
  cases h; rfl

private theorem eval_castOutputs {n m₁ : ℕ} (h : m₁ = 1)
    (C : Circuit Boolean.signature n m₁) (x : BitString n) :
    ((castOutputs h C).eval Boolean.interpretation x) 0 =
      (C.eval Boolean.interpretation x) ⟨0, by omega⟩ := by
  cases h; rfl

/-- Cast a single-output `UniformCircuitSpec` (`∀ n, F.numOutputs n = 1`) to a `Circuit _ n 1`. -/
noncomputable def circuit1 (F : UniformCircuitSpec) (h1 : ∀ n, F.numOutputs n = 1) (n : ℕ) :
    Circuit Boolean.signature n 1 :=
  castOutputs (h1 n) (F.circuit n)

/-- `F.circuit1 h1 n` has the same binary gate-list code as `F.circuit n`. -/
theorem code_circuit1 (F : UniformCircuitSpec) (h1 : ∀ n, F.numOutputs n = 1) (n : ℕ) :
    (F.circuit1 h1 n).code = (F.circuit n).code :=
  code_castOutputs (h1 n) (F.circuit n)

/-- `F.circuit1 h1 n` has the same size as `F.circuit n`. -/
theorem size_circuit1 (F : UniformCircuitSpec) (h1 : ∀ n, F.numOutputs n = 1) (n : ℕ) :
    (F.circuit1 h1 n).size = (F.circuit n).size :=
  size_castOutputs (h1 n) (F.circuit n)

/-- `F.circuit1 h1 n` has the same depth as `F.circuit n`. -/
theorem depth_circuit1 (F : UniformCircuitSpec) (h1 : ∀ n, F.numOutputs n = 1) (n : ℕ) :
    (F.circuit1 h1 n).depth = (F.circuit n).depth :=
  depth_castOutputs (h1 n) (F.circuit n)

/-- Evaluating output `0` of `F.circuit1 h1 n` matches output `⟨0, _⟩` of `F.circuit n`. -/
theorem eval_circuit1 (F : UniformCircuitSpec) (h1 : ∀ n, F.numOutputs n = 1) (n : ℕ)
    (x : BitString n) :
    ((F.circuit1 h1 n).eval Boolean.interpretation x) 0 =
      ((F.circuit n).eval Boolean.interpretation x) ⟨0, by rw [h1 n]; omega⟩ :=
  eval_castOutputs (h1 n) (F.circuit n) x

/-- The gate-list code of `F.circuit1 h1` is computable in deterministic logspace from unary. -/
theorem computableInLogSpace_code_circuit1 (F : UniformCircuitSpec)
    (h1 : ∀ n, F.numOutputs n = 1) :
    ComputableInLogSpace (fun n ↦ (F.circuit1 h1 n).code) encUnary Boolean.encCode :=
  F.computableInLogSpace_code.congr fun n ↦ congrArg Boolean.encCode (F.code_circuit1 h1 n)

end UniformCircuitSpec

end GateIndexedCircuits

/-! ### Reverse-Heap Fan-In-2 Balanced OR-Tree -/

section ReverseHeapTree

/-- Map a 1-indexed binary heap node `w ∈ [1, 2 * P - 1]` (where `P = 2 ^ d`) to its gate offset
inside a reverse-heap block of `2 * P - 1` gates: leaves `P + k` lie at offsets `0 .. P - 1`, and
internal nodes `u ∈ [1, P - 1]` lie in reverse order at `2 * P - 1 - u ∈ [P, 2 * P - 2]`, placing
the root `u = 1` at the final offset `2 * P - 2`. -/
def heapChildOffset (P w : ℕ) : ℕ :=
  if w < P then 2 * P - 1 - w else w - P

/-- Both children of an internal reverse-heap gate at offset `loc ∈ [P, 2 * P - 1)` lie strictly
earlier than `loc`. -/
theorem heapChildOffset_lt {P loc : ℕ} (hP : P ≤ loc) (hloc : loc < 2 * P - 1) :
    heapChildOffset P (2 * (2 * P - 1 - loc)) < loc ∧
      heapChildOffset P (2 * (2 * P - 1 - loc) + 1) < loc := by
  set u := 2 * P - 1 - loc
  have hu1 : 1 ≤ u := by omega
  have huP : u < P := by omega
  constructor <;> unfold heapChildOffset <;> split_ifs <;> omega

/-- Height of a reverse-heap offset `loc ∈ [0, 2 * P - 1)` above the leaves (`0` for leaves,
`d - Nat.log 2 u` for internal node `u = 2 * P - 1 - loc`). -/
def heapLocDepth (d P loc : ℕ) : ℕ :=
  if loc < P then 0 else d - Nat.log 2 (2 * P - 1 - loc)

private theorem log_two_mul {u : ℕ} (hu : 1 ≤ u) :
    Nat.log 2 (2 * u) = Nat.log 2 u + 1 := by
  rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)]

private theorem log_two_mul_add_one {u : ℕ} (hu : 1 ≤ u) :
    Nat.log 2 (2 * u + 1) = Nat.log 2 u + 1 := by
  have hge : 2 ^ (Nat.log 2 u + 1) ≤ 2 * u + 1 := by
    rw [pow_succ']
    have := Nat.pow_log_le_self 2 (by omega : u ≠ 0)
    omega
  have hlt : 2 * u + 1 < 2 ^ (Nat.log 2 u + 2) := by
    rw [pow_succ', pow_succ']
    have := Nat.lt_pow_succ_log_self one_lt_two u
    rw [pow_succ'] at this
    omega
  have h1 : Nat.log 2 u + 1 ≤ Nat.log 2 (2 * u + 1) := Nat.le_log_of_pow_le one_lt_two hge
  have h2 : Nat.log 2 (2 * u + 1) < Nat.log 2 u + 2 :=
    (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hlt
  omega

/-- Strictly increasing depth along edges of a reverse-heap tree with `P = 2 ^ d` (`1 ≤ d`). -/
theorem heapLocDepth_children_lt {d loc : ℕ} (hP : 2 ^ d ≤ loc) (hloc : loc < 2 * 2 ^ d - 1) :
    heapLocDepth d (2 ^ d) (heapChildOffset (2 ^ d) (2 * (2 * 2 ^ d - 1 - loc))) <
        heapLocDepth d (2 ^ d) loc ∧
      heapLocDepth d (2 ^ d) (heapChildOffset (2 ^ d) (2 * (2 * 2 ^ d - 1 - loc) + 1)) <
        heapLocDepth d (2 ^ d) loc := by
  set P := 2 ^ d
  set u := 2 * P - 1 - loc
  have hu1 : 1 ≤ u := by omega
  have huP : u < P := by omega
  have hlogu : Nat.log 2 u < d := (Nat.log_lt_iff_lt_pow one_lt_two (Nat.ne_of_gt hu1)).mpr huP
  have hloc_depth : heapLocDepth d P loc = d - Nat.log 2 u := by
    simp [heapLocDepth, Nat.not_lt.mpr hP, u]
  rw [hloc_depth]
  constructor
  · unfold heapChildOffset
    split_ifs with h2u
    · have hgeP : P ≤ 2 * P - 1 - 2 * u := by omega
      have hu_eq : 2 * P - 1 - (2 * P - 1 - 2 * u) = 2 * u := by omega
      simp only [heapLocDepth, Nat.not_lt.mpr hgeP, ↓reduceIte, hu_eq, log_two_mul hu1]
      omega
    · have hltP : 2 * u - P < P := by omega
      simp only [heapLocDepth, hltP, ↓reduceIte]
      omega
  · unfold heapChildOffset
    split_ifs with h2u1
    · have hgeP : P ≤ 2 * P - 1 - (2 * u + 1) := by omega
      have hu_eq : 2 * P - 1 - (2 * P - 1 - (2 * u + 1)) = 2 * u + 1 := by omega
      simp only [heapLocDepth, Nat.not_lt.mpr hgeP, ↓reduceIte, hu_eq, log_two_mul_add_one hu1]
      omega
    · have hltP : 2 * u + 1 - P < P := by omega
      simp only [heapLocDepth, hltP, ↓reduceIte]
      omega

/-- Every reverse-heap node has height at most `d`, and the root `2 * 2 ^ d - 2` has height `d`. -/
theorem heapLocDepth_le (d P loc : ℕ) : heapLocDepth d P loc ≤ d := by
  unfold heapLocDepth
  split_ifs <;> omega

/-- Every leaf offset `loc < P` in a reverse-heap tree has height `0`. -/
theorem heapLocDepth_of_lt {d P loc : ℕ} (h : loc < P) : heapLocDepth d P loc = 0 := by
  simp [heapLocDepth, h]

/-- Semantic evaluation of a reverse-heap OR-tree of size `2 * 2 ^ d - 1` (`1 ≤ d`): the root
wire `base + (2 * 2 ^ d - 2)` evaluates to `true` iff some leaf `k < 2 ^ d` evaluates to `true`. -/
theorem heapOr_eval {d base : ℕ} (hd : 1 ≤ d) (val : ℕ → Bool) (leaf : ℕ → Bool)
    (hleaf : ∀ k < 2 ^ d, val (base + k) = leaf k)
    (hint : ∀ loc, 2 ^ d ≤ loc → loc < 2 * 2 ^ d - 1 →
      val (base + loc) =
        (val (base + heapChildOffset (2 ^ d) (2 * (2 * 2 ^ d - 1 - loc))) ||
          val (base + heapChildOffset (2 ^ d) (2 * (2 * 2 ^ d - 1 - loc) + 1)))) :
    val (base + (2 * 2 ^ d - 2)) = true ↔ ∃ k < 2 ^ d, leaf k = true := by
  set P := 2 ^ d
  have hP2 : 2 ≤ P := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    simpa [P] using this
  have hnode : ∀ h : ℕ, ∀ w : ℕ, 1 ≤ w → w < 2 * P → d - Nat.log 2 w = h →
      (val (base + heapChildOffset P w) = true ↔
        ∃ k < P, w * 2 ^ h ≤ P + k ∧ P + k < (w + 1) * 2 ^ h ∧ leaf k = true) := by
    intro h
    induction h with
    | zero =>
      intro w hw1 hw2 hlog
      have hlog_ge : d ≤ Nat.log 2 w := by omega
      have hwP : P ≤ w := by
        calc P = 2 ^ d := rfl
          _ ≤ 2 ^ Nat.log 2 w := Nat.pow_le_pow_right (by omega) hlog_ge
          _ ≤ w := Nat.pow_log_le_self 2 (by omega)
      have hoff : heapChildOffset P w = w - P := by
        simp [heapChildOffset, Nat.not_lt.mpr hwP]
      rw [hoff, hleaf (w - P) (by omega)]
      constructor
      · intro htrue
        exact ⟨w - P, by omega, by simp; omega, by simp; omega, htrue⟩
      · rintro ⟨k, hkP, hlo, hhi, htrue⟩
        simp only [pow_zero, mul_one] at hlo hhi
        have : k = w - P := by omega
        rwa [← this]
    | succ h ih =>
      intro w hw1 hw2 hlog
      have hlog_lt : Nat.log 2 w < d := by omega
      have hw_ltP : w < P := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mp hlog_lt
      have hoff : heapChildOffset P w = 2 * P - 1 - w := by
        simp [heapChildOffset, hw_ltP]
      set loc := 2 * P - 1 - w
      have hloc_ge : P ≤ loc := by omega
      have hloc_lt : loc < 2 * P - 1 := by omega
      have hu_eq : 2 * P - 1 - loc = w := by omega
      rw [hoff, hint loc hloc_ge hloc_lt, hu_eq, Bool.or_eq_true]
      have h2w_log : d - Nat.log 2 (2 * w) = h := by rw [log_two_mul hw1]; omega
      have h2w1_log : d - Nat.log 2 (2 * w + 1) = h := by rw [log_two_mul_add_one hw1]; omega
      rw [ih (2 * w) (by omega) (by omega) h2w_log,
        ih (2 * w + 1) (by omega) (by omega) h2w1_log]
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := pow_succ' 2 h
      constructor
      · rintro (⟨k, hkP, hlo, hhi, htrue⟩ | ⟨k, hkP, hlo, hhi, htrue⟩)
        · refine ⟨k, hkP, ?_, ?_, htrue⟩
          · rw [hpow]; nlinarith
          · rw [hpow]; nlinarith
        · refine ⟨k, hkP, ?_, ?_, htrue⟩
          · rw [hpow]; nlinarith
          · rw [hpow]; nlinarith
      · rintro ⟨k, hkP, hlo, hhi, htrue⟩
        rw [hpow] at hlo hhi
        rcases lt_or_ge (P + k) ((2 * w + 1) * 2 ^ h) with hleft | hright
        · exact Or.inl ⟨k, hkP, by nlinarith, hleft, htrue⟩
        · exact Or.inr ⟨k, hkP, hright, by nlinarith, htrue⟩
  have hroot := hnode d 1 le_rfl (by omega) (by simp)
  have hoff1 : heapChildOffset P 1 = 2 * P - 2 := by
    simp only [heapChildOffset, show 1 < P by omega, ↓reduceIte]
    omega
  rw [hoff1] at hroot
  rw [hroot]
  constructor
  · rintro ⟨k, hkP, -, -, htrue⟩
    exact ⟨k, hkP, htrue⟩
  · rintro ⟨k, hkP, htrue⟩
    exact ⟨k, hkP, by simp [P], by simp [P]; omega, htrue⟩

/-- `heapChildOffset` is computable within any common space budget. -/
theorem budget_heapChildOffset {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {P w : α → ℕ} (hP : ComputableInSpace P encIn encNat Bs)
    (hw : ComputableInSpace w encIn encNat Bs) :
    ComputableInSpace (fun x ↦ heapChildOffset (P x) (w x)) encIn encNat Bs := by
  have h2P1 := budget_natSub (budget_natMul (budget_const 2) hP) (budget_const 1)
  exact (budget_ite (budget_natLt hw hP) (budget_natSub h2P1 hw) (budget_natSub hw hP)).of_enc_eq
    fun x ↦ by simp [heapChildOffset]

end ReverseHeapTree

end CslibFrontier.Computability.Circuit.Boolean
