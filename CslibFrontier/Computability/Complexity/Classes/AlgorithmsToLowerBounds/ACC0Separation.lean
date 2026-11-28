/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.SAT
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Padding
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-end `SYM ∘ AND` representation, satisfiability algorithms, and `ACC⁰` lower bounds

This module unites the circuit-compilation, satisfiability, witness-verification, universal
simulation, and nondeterministic time-hierarchy components of the library into a cohesive
satisfiability-to-lower-bounds framework for constant-depth modular circuits (`ACC⁰` and
quasi-polynomial `ACC⁰`) and high nondeterministic time classes (`NQP`, `NE`, `NEXP`).

## Contents

1. **Quasi-polynomial nondeterministic time and modular circuit classes**:
   defines `quasiPolyBound k n = 2 ^ (Nat.log 2 (n + 2) + 1) ^ k`, nondeterministic
   quasi-polynomial time `NQP`, and quasi-polynomial constant-depth modular circuit classes
   `QuasiPolyAC0Mod` and `QuasiPolyACC0`. Proves `NP ⊆ NQP ⊂ NTIME (2 ^ n) ⊆ NE ⊆ NEXP`,
   divisibility monotonicity and Boolean closure of `QuasiPolyACC0`, and proves that every
   language in `QuasiPolyACC0` has quasi-polynomial `SYM ∘ AND` circuits of polylogarithmic
   fan-in (`exists_symAnd_of_mem_QuasiPolyACC0`).
2. **Fan-in normalization and uniform-depth compression**:
   defines `normalizeExtCircuit`, which reduces every unbounded `AND`, `OR`, and `MOD_m` gate of
   an `ACC⁰[m]` circuit to fan-in at most `m * (n + C.size) + 1` while preserving exact
   evaluation, gate count, and depth, yielding an explicit polynomial bound on canonical circuit
   code length (`length_encCode_normalizeExtCircuit_le`). Composing with universal simulation
   from circuits for `P` proves that `P ⊆ QuasiPolyACC0` compresses every De Morgan circuit to a
   uniform-depth normalized `AC⁰[m]` circuit of quasi-polynomial code length, and `P ⊆ ACC0`
   compresses it with polynomial code-length overhead.
3. **End-to-end `SYM ∘ AND`-backed `ACC⁰`-SAT to infinitely-often witness lower bounds**:
   specializes the `SYM ∘ AND`-backed `ACC⁰`-SAT algorithm to quasi-polynomial circuits
   (`exists_acc0SAT_decider_quasipoly`), proves finite-modification closure for subexponential
   `NTIME` classes (`mem_NTIME_subexp_of_eventually_eq`), and lifts witness-verification transfer
   to an infinitely-often lower bound against subexponential and quasi-polynomial `ACC⁰[m]`
   witness circuits for a single diagonal language `H ∈ NTIME (2 ^ n) ⊆ NE ⊆ NEXP`. Embedding
   De Morgan decoders into `Unbounded.extSignature` directly unites `AlgorithmsToLowerBounds` with
   `SymAnd.ACC0.SAT`: assuming `P ⊆ QuasiPolyACC0` (respectively `P ⊆ ACC0`), every uniform
   constant-depth quasilinear succinct 3-CNF reduction of `H` fails infinitely often to have
   polynomial-size (respectively quasi-polynomial-size) De Morgan witness circuits.
   Contrapositively, existence of such a reduction with easy witnesses separates `P`, `NP`, `NQP`,
   `NE`, and `NEXP` from `ACC⁰` and `QuasiPolyACC0`.
4. **Exact `#SAT` weak-`AND` gate-trace verification on Boolean circuits**:
   establishes exact `#SAT` characterizations of Boolean identities, negations, conjunctions, and
   disjunctions (including a negation-free binary-`AND` `#SAT` characterization of `OR` gates),
   and proves soundness and completeness of gate-by-gate `#SAT` trace verification directly on
   `Cslib.Circuits.Circuit Boolean.signature`.
5. **Mixed-radix `SYM` collapse, `SYM ∘ SYM` symmetric rank, `#SAT` bit-slicing, and quantitative
   speedup**:
   proves exact binary Boolean closure of `SymAnd` via mixed-radix weight packing
   (`symAndZipWith`, `symAndAnd`), mixed-radix collapse of `AND_t ∘ SYM` into a single weighted
   symmetric gate, quadratic symmetric-rank decomposition and `#SAT` bucket reduction for
   `SYM ∘ SYM` circuits, `#SAT` bit-slice decomposition, and quantitative subexponential
   evaluation savings over `2 ^ n` brute-force search.
6. **Concrete non-vacuity witnesses**:
   provides checked finite instances exercising `symAndAnd`, `circuitWeakAndCountSatCheck`,
   `normalizeExtCircuit`, subexponential `#SAT` speedup (`n = 128`), and `QuasiPolyACC0` / `NQP`
   inclusions.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Filter Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.SymAnd Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 1. Quasi-polynomial nondeterministic time and modular circuits -/

section QuasiPolyClasses

/-- Quasi-polynomial growth envelope `2 ^ (⌊log₂ (n + 2)⌋ + 1) ^ k`. Since
`Nat.log 2 (n + 2) + 1 ≥ 2` for every `n`, this envelope is monotone in both `k` and `n` and
dominates every polynomial uniformly for all `n`. -/
@[expose] def quasiPolyBound (k n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (n + 2) + 1) ^ k

theorem two_le_log_add_two_succ (n : ℕ) : 2 ≤ Nat.log 2 (n + 2) + 1 := by
  have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  omega

theorem quasiPolyBound_pos (k n : ℕ) : 0 < quasiPolyBound k n :=
  Nat.two_pow_pos _

theorem quasiPolyBound_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    quasiPolyBound k₁ n ≤ quasiPolyBound k₂ n :=
  Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by have := two_le_log_add_two_succ n; omega) hk)

theorem quasiPolyBound_mono_right (k : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    quasiPolyBound k n₁ ≤ quasiPolyBound k n₂ :=
  Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) k)

/-- Every natural number `n + 1` is bounded by `quasiPolyBound 1 n`. -/
theorem add_one_le_quasiPolyBound_one (n : ℕ) : n + 1 ≤ quasiPolyBound 1 n := by
  simp only [quasiPolyBound, pow_one]
  exact (Nat.le_succ (n + 1)).trans (Nat.lt_pow_succ_log_self (by decide) (n + 2)).le

/-- Multiplying two quasi-polynomial bounds stays within a single quasi-polynomial bound of
exponent `max k₁ k₂ + 1`. -/
theorem quasiPolyBound_mul_le (k₁ k₂ n : ℕ) :
    quasiPolyBound k₁ n * quasiPolyBound k₂ n ≤ quasiPolyBound (max k₁ k₂ + 1) n := by
  set L := Nat.log 2 (n + 2) + 1
  have hL : 2 ≤ L := two_le_log_add_two_succ n
  have h1 : L ^ k₁ ≤ L ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : L ^ k₂ ≤ L ^ max k₁ k₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hsum : L ^ k₁ + L ^ k₂ ≤ L ^ (max k₁ k₂ + 1) := by
    rw [pow_succ']
    calc L ^ k₁ + L ^ k₂ ≤ 2 * L ^ max k₁ k₂ := by omega
      _ ≤ L * L ^ max k₁ k₂ := Nat.mul_le_mul_right _ hL
  simp only [quasiPolyBound, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hsum

/-- Raising a quasi-polynomial bound to a constant power stays quasi-polynomial. -/
theorem quasiPolyBound_pow_le (k d n : ℕ) :
    (quasiPolyBound k n) ^ d ≤ quasiPolyBound (k + d) n := by
  set L := Nat.log 2 (n + 2) + 1
  have hL : 2 ≤ L := two_le_log_add_two_succ n
  have hd : d ≤ L ^ d :=
    (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_left hL d)
  simp only [quasiPolyBound, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc L ^ k * d ≤ L ^ k * L ^ d := Nat.mul_le_mul_left _ hd
    _ = L ^ (k + d) := (pow_add L k d).symm

/-- Composing a quasi-polynomial bound with a polynomial argument stays quasi-polynomial. -/
theorem quasiPolyBound_comp_poly_le (k c d n : ℕ) :
    quasiPolyBound k (c * (n + 1) ^ d) ≤ quasiPolyBound (k * (c.size + d + 2)) n := by
  set L := Nat.log 2 (n + 2) + 1
  have hL : 2 ≤ L := two_le_log_add_two_succ n
  have hc : c ≤ 2 ^ c.size := (Nat.lt_size_self c).le
  have hn1 : n + 1 ≤ 2 ^ L := by simpa only [quasiPolyBound, pow_one, L] using
    add_one_le_quasiPolyBound_one n
  have hpow : (n + 1) ^ d ≤ 2 ^ (d * L) := by
    calc (n + 1) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hn1 d
      _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
  have harg : c * (n + 1) ^ d + 2 ≤ 2 ^ (c.size + d * L + 2) := by
    have hmul : c * (n + 1) ^ d ≤ 2 ^ (c.size + d * L) := by
      rw [pow_add]; exact Nat.mul_le_mul hc hpow
    have h2 : 2 ≤ 2 ^ (c.size + d * L + 1) := by
      simpa only [pow_one] using
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos (c.size + d * L))
    have hstep : 2 ^ (c.size + d * L) ≤ 2 ^ (c.size + d * L + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have heq : 2 ^ (c.size + d * L + 1) + 2 ^ (c.size + d * L + 1) =
        2 ^ (c.size + d * L + 2) := by
      rw [← two_mul, ← pow_succ']
    omega
  have hlog : Nat.log 2 (c * (n + 1) ^ d + 2) + 1 ≤ L ^ (c.size + d + 2) := by
    have h1 : Nat.log 2 (c * (n + 1) ^ d + 2) ≤ c.size + d * L + 2 :=
      (Nat.log_mono_right harg).trans_eq (Nat.log_pow (by decide) _)
    have h2 : c.size + d * L + 3 ≤ (c.size + d + 2) * L := by nlinarith
    have h4 : c.size + d + 2 ≤ L ^ (c.size + d + 1) := by
      have hlt : c.size + d + 2 ≤ 2 ^ (c.size + d + 1) := by
        have := Nat.lt_two_pow_self (n := c.size + d + 1)
        omega
      exact hlt.trans (Nat.pow_le_pow_left hL _)
    calc Nat.log 2 (c * (n + 1) ^ d + 2) + 1 ≤ (c.size + d + 2) * L := by omega
      _ ≤ L ^ (c.size + d + 1) * L := Nat.mul_le_mul_right L h4
      _ = L ^ (c.size + d + 2) := (pow_succ L _).symm
  simp only [quasiPolyBound]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc (Nat.log 2 (c * (n + 1) ^ d + 2) + 1) ^ k ≤ (L ^ (c.size + d + 2)) ^ k :=
        Nat.pow_le_pow_left hlog k
    _ = L ^ (k * (c.size + d + 2)) := by rw [← pow_mul, mul_comm]

/-- Every polynomially bounded function is dominated uniformly at all inputs `n` by
`quasiPolyBound k n` for a suitable exponent `k`. -/
theorem exists_le_quasiPolyBound_of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ k : ℕ, ∀ n : ℕ, f n ≤ quasiPolyBound k n := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨c.size + d + 1, fun n => ?_⟩
  set L := Nat.log 2 (n + 2) + 1
  have hL2 : 2 ≤ L := two_le_log_add_two_succ n
  have hc : c ≤ 2 ^ c.size := (Nat.lt_size_self c).le
  have hnp : (n + 1) ^ d ≤ 2 ^ (d * L) := by
    have h1 : n + 1 ≤ 2 ^ L := by
      simpa only [quasiPolyBound, pow_one, L] using add_one_le_quasiPolyBound_one n
    calc (n + 1) ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
  have hprod : c * (n + 1) ^ d ≤ 2 ^ (c.size + d * L) := by
    rw [pow_add]
    exact Nat.mul_le_mul hc hnp
  have hexp : c.size + d * L ≤ L ^ (c.size + d + 1) := by
    have h1 : c.size + d * L ≤ (c.size + d) * L := by
      have : c.size ≤ c.size * L := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have h2 : c.size + d ≤ L ^ (c.size + d) :=
      (Nat.lt_two_pow_self (n := c.size + d)).le.trans (Nat.pow_le_pow_left hL2 _)
    calc c.size + d * L ≤ (c.size + d) * L := h1
      _ ≤ L ^ (c.size + d) * L := Nat.mul_le_mul_right L h2
      _ = L ^ (c.size + d + 1) := (pow_succ L _).symm
  exact (hcd n).trans (hprod.trans (Nat.pow_le_pow_right (by decide) hexp))

/-- Every quasi-polynomial bound `quasiPolyBound k n` is eventually dominated by
`2 ^ Nat.nthRoot r n` for every positive root degree `r`. -/
theorem eventually_quasiPolyBound_le_two_pow_nthRoot (k : ℕ) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, quasiPolyBound k n ≤ 2 ^ Nat.nthRoot r n := by
  have hinv : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hr)
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 k
    (K := 2) (by norm_num) hinv
  filter_upwards [hlog, eventually_ge_atTop 1] with n hn _
  have hlt : (n : ℝ) < ((Nat.nthRoot r n + 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hr.ne' n
  have hrpow_lt : (n : ℝ) ^ ((r : ℝ)⁻¹) ≤ (Nat.nthRoot r n : ℝ) + 1 := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hlt.le hinv.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), Real.rpow_one] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hn' : (2 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ^ k ≤ (n : ℝ) ^ ((r : ℝ)⁻¹) := by
    simpa only [Nat.cast_one] using hn
  have h2 : (2 : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ^ k ≤ (Nat.nthRoot r n : ℝ) + 1 :=
    hn'.trans hrpow_lt
  have h1le : (1 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))])
  have hexpR : (((Nat.log 2 (n + 2) + 1) ^ k : ℕ) : ℝ) ≤ (Nat.nthRoot r n : ℝ) := by
    push_cast
    linarith
  have hexpN : (Nat.log 2 (n + 2) + 1) ^ k ≤ Nat.nthRoot r n := by exact_mod_cast hexpR
  exact Nat.pow_le_pow_right (by decide) hexpN

/-- Every quasi-polynomial bound `quasiPolyBound k n` is eventually dominated by
`⌊2 ^ (n - c₀ * n ^ δ)⌋₊` for every `0 < δ < 1` and `c₀ > 0`. -/
theorem eventually_quasiPolyBound_le_floor_two_pow_sub_rpow (k : ℕ) {δ c₀ : ℝ}
    (_hδ : 0 < δ) (hδ1 : δ < 1) (_hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop,
      quasiPolyBound k n ≤ ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 k
    (K := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hrpow : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ δ ≤ (1 / 2 : ℝ) * (n : ℝ) := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hδ1)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (2 * c₀), eventually_ge_atTop 1] with n hn _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmul : (2 * c₀) * (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le δ)
    rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  filter_upwards [hlog, hrpow] with n hln hrn
  rw [Real.rpow_one] at hln
  have hexp : (((Nat.log 2 (n + 2) + 1) ^ k : ℕ) : ℝ) ≤ (n : ℝ) - c₀ * (n : ℝ) ^ δ := by
    push_cast at hln ⊢
    linarith
  have hpow : ((quasiPolyBound k n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) := by
    calc ((quasiPolyBound k n : ℕ) : ℝ)
        = (2 : ℝ) ^ (((Nat.log 2 (n + 2) + 1) ^ k : ℕ) : ℝ) := by
          rw [quasiPolyBound, Real.rpow_natCast]
          norm_cast
      _ ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact Nat.le_floor hpow

/-- **Nondeterministic quasi-polynomial time (`NQP`)**: problems decided by a nondeterministic
machine within time `O(2 ^ (⌊log₂ (n + 2)⌋ + 1) ^ k)` for some constant `k`. -/
def NQP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, NTIME enc (quasiPolyBound k)

theorem mem_NQP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NQP enc ↔ ∃ k, A ∈ NTIME enc (quasiPolyBound k) :=
  Set.mem_iUnion

/-- **`NP ⊆ NQP`**: nondeterministic polynomial time is contained in nondeterministic
quasi-polynomial time. -/
theorem NP_subset_NQP {α : Type} {enc : α ↪ List Bool} : NP enc ⊆ NQP enc := by
  intro A hA
  obtain ⟨d, hd⟩ := mem_NP_iff_exists_mem_NTIME.1 hA
  obtain ⟨k, hk⟩ := exists_le_quasiPolyBound_of_polynomiallyBounded
    (f := fun n => n ^ d) (by fun_prop)
  exact mem_NQP_iff.2 ⟨k, NTIME_mono hk hd⟩

/-- **`P ⊆ NQP`**. -/
theorem P_subset_NQP {α : Type} {enc : α ↪ List Bool} : P enc ⊆ NQP enc := by
  intro A hA
  obtain ⟨d, hd⟩ := mem_P_iff_exists_mem_DTIME.1 hA
  exact NP_subset_NQP (mem_NP_iff_exists_mem_NTIME.2 ⟨d, DTIME_subset_NTIME hd⟩)

/-- **`NQP ⊆ NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)`** for every `0 < δ < 1` and `c₀ > 0`. -/
theorem NQP_subset_NTIME_two_pow_sub_rpow {α : Type*} {enc : α ↪ List Bool}
    {δ c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc₀ : 0 < c₀) :
    NQP enc ⊆ NTIME enc fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NQP_iff.1 hA
  exact NTIME_mono_of_eventually_le
    (eventually_quasiPolyBound_le_floor_two_pow_sub_rpow k hδ hδ1 hc₀) hk

/-- **`NQP ⊆ NTIME (2 ^ n)`**. -/
theorem NQP_subset_NTIME_two_pow {α : Type*} {enc : α ↪ List Bool} :
    NQP enc ⊆ NTIME enc fun n => 2 ^ n := by
  refine (NQP_subset_NTIME_two_pow_sub_rpow (δ := (1 / 2 : ℝ)) (c₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)).trans (NTIME_mono fun n => ?_)
  have h1 : (2 : ℝ) ^ ((n : ℝ) - 1 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) by rw [Real.rpow_natCast]; norm_cast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 : ℝ)]
  exact Nat.floor_le_of_le h1

/-- **`NQP ⊆ NE`**. -/
theorem NQP_subset_NE {α : Type*} {enc : α ↪ List Bool} : NQP enc ⊆ NE enc :=
  fun _ hA => mem_NE_iff.2 ⟨1, by simpa only [one_mul] using NQP_subset_NTIME_two_pow hA⟩

/-- **`NQP ⊆ NEXP`**. -/
theorem NQP_subset_NEXP {α : Type*} {enc : α ↪ List Bool} : NQP enc ⊆ NEXP enc :=
  NQP_subset_NE.trans NE_subset_NEXP

/-- **`NQP ⊂ NTIME (2 ^ n)`** on bit strings, via the fine nondeterministic exponential
hierarchy. -/
theorem NQP_ssubset_NTIME_two_pow : NQP encBits ⊂ NTIME encBits fun n => 2 ^ n :=
  lt_of_le_of_lt
    (NQP_subset_NTIME_two_pow_sub_rpow (δ := (1 / 2 : ℝ)) (c₀ := 1)
      (by norm_num) (by norm_num) (by norm_num))
    (NTIME_two_pow_sub_rpow_ssubset (by norm_num) (by norm_num))

/-- **`NQP ⊂ NE`** on bit strings. -/
theorem NQP_ssubset_NE : NQP encBits ⊂ NE encBits :=
  lt_of_lt_of_le NQP_ssubset_NTIME_two_pow fun _ hA =>
    mem_NE_iff.2 ⟨1, by simpa only [one_mul] using hA⟩

/-- **`NQP ⊂ NEXP`** on bit strings. -/
theorem NQP_ssubset_NEXP : NQP encBits ⊂ NEXP encBits :=
  lt_of_lt_of_le NQP_ssubset_NE NE_subset_NEXP

/-- **Quasi-polynomial `AC⁰[q]`**: languages over `Bool` decided at every input length `n` by
constant-depth `AC⁰[q]` circuits of quasi-polynomial size `≤ quasiPolyBound k n`. -/
def QuasiPolyAC0Mod (q : ℕ) : Set (Language Bool) :=
  {L | ∃ d k : ℕ, ∀ n, ∃ C : Circuit Unbounded.extSignature n 1,
    C.Computes (Unbounded.extInterpretation (modGate q)) (single (L.slice n)) ∧
    C.depth ≤ d ∧ C.size ≤ quasiPolyBound k n}

/-- **Quasi-polynomial `ACC⁰`**: the union of `QuasiPolyAC0Mod q` over all fixed moduli `q ≥ 2`. -/
def QuasiPolyACC0 : Set (Language Bool) :=
  ⋃ q ≥ 2, QuasiPolyAC0Mod q

theorem mem_QuasiPolyACC0_iff {L : Language Bool} :
    L ∈ QuasiPolyACC0 ↔ ∃ q ≥ 2, L ∈ QuasiPolyAC0Mod q := by
  simp [QuasiPolyACC0]

/-- **`AC⁰[q] ⊆ QuasiPolyAC0Mod q`**. -/
theorem AC0Mod_subset_QuasiPolyAC0Mod (q : ℕ) : AC0Mod q ⊆ QuasiPolyAC0Mod q := by
  intro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  obtain ⟨k, hk⟩ := exists_le_quasiPolyBound_of_polynomiallyBounded hs
  refine ⟨d, k, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ⟨C, hCc, hCd, hCs.trans (hk n)⟩

/-- **`ACC⁰ ⊆ QuasiPolyACC0`**. -/
theorem ACC0_subset_QuasiPolyACC0 : ACC0 ⊆ QuasiPolyACC0 := by
  intro L hL
  obtain ⟨q, hq, hLq⟩ := mem_ACC0_iff.1 hL
  exact mem_QuasiPolyACC0_iff.2 ⟨q, hq, AC0Mod_subset_QuasiPolyAC0Mod q hLq⟩

/-- **Divisibility monotonicity for `QuasiPolyAC0Mod`**: if `q ∣ q'` and `0 < q'`, then
`QuasiPolyAC0Mod q ⊆ QuasiPolyAC0Mod q'`. -/
theorem QuasiPolyAC0Mod_subset_of_dvd {q q' : ℕ} (hq' : 0 < q') (h : q ∣ q') :
    QuasiPolyAC0Mod q ⊆ QuasiPolyAC0Mod q' := by
  obtain ⟨r, rfl⟩ := h
  have hr : 0 < r := Nat.pos_of_mul_pos_left hq'
  rintro L ⟨d, k, hC⟩
  refine ⟨d, k, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨C', he, hsize, hdepth⟩ := C.exists_simulation_depth_le (fun _ => 1) (fun _ => 1)
    fun op => ⟨modMulCircuit r op, computes_modMulCircuit q hr op,
      by cases op <;> simp [modMulCircuit], by cases op <;> simp [modMulCircuit]⟩
  refine ⟨C', fun x => (congrFun he x).trans (hCc x), ?_, ?_⟩
  · calc C'.depth ≤ 1 * C.depth := hdepth.trans (C.depthWith_le_mul_depth fun _ => le_rfl)
      _ ≤ d := by simpa only [one_mul] using hCd
  · exact hsize.trans ((C.program.cost_const 1).trans_le (by simpa only [one_mul] using hCs))

namespace QuasiPolyAC0Mod

theorem bot_mem (q : ℕ) : (⊥ : Language Bool) ∈ QuasiPolyAC0Mod q :=
  AC0Mod_subset_QuasiPolyAC0Mod q (AC0Mod.bot_mem q)

theorem top_mem (q : ℕ) : (⊤ : Language Bool) ∈ QuasiPolyAC0Mod q :=
  AC0Mod_subset_QuasiPolyAC0Mod q (AC0Mod.top_mem q)

theorem compl {q : ℕ} {L : Language Bool} (hL : L ∈ QuasiPolyAC0Mod q) :
    Lᶜ ∈ QuasiPolyAC0Mod q := by
  obtain ⟨d, k, hC⟩ := hL
  refine ⟨d + 1, k + 1, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  refine ⟨Unbounded.notCircuit Unbounded.toExt C, fun x => ?_,
    (Unbounded.depth_notCircuit_le C).trans (Nat.add_le_add_right hCd 1), ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Unbounded.eval_notCircuit, congrFun (hCc x) 0]
    simp [single, Language.slice_compl]
  · rw [Unbounded.size_notCircuit]
    calc C.size + 1 ≤ quasiPolyBound k n + quasiPolyBound k n :=
          Nat.add_le_add hCs (quasiPolyBound_pos k n)
      _ = 2 * quasiPolyBound k n := by ring
      _ ≤ quasiPolyBound 0 n * quasiPolyBound k n := by simp [quasiPolyBound]
      _ ≤ quasiPolyBound (max 0 k + 1) n := quasiPolyBound_mul_le 0 k n
      _ = quasiPolyBound (k + 1) n := by simp

theorem inf {q : ℕ} {L M : Language Bool} (hL : L ∈ QuasiPolyAC0Mod q)
    (hM : M ∈ QuasiPolyAC0Mod q) : L ⊓ M ∈ QuasiPolyAC0Mod q := by
  obtain ⟨d₁, k₁, hC₁⟩ := hL
  obtain ⟨d₂, k₂, hC₂⟩ := hM
  refine ⟨max d₁ d₂ + 1, max k₁ k₂ + 2, fun n => ?_⟩
  obtain ⟨C₁, hCc₁, hCd₁, hCs₁⟩ := hC₁ n
  obtain ⟨C₂, hCc₂, hCd₂, hCs₂⟩ := hC₂ n
  refine ⟨Unbounded.binCircuit Unbounded.toExt (.and 2) rfl C₁ C₂, fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Unbounded.eval_binCircuit_and, congrFun (hCc₁ x) 0,
      congrFun (hCc₂ x) 0]
    simp [single, Language.slice_inf]
  · exact (Unbounded.depth_binCircuit_le _ _ _ _).trans
      (Nat.add_le_add_right (max_le_max hCd₁ hCd₂) 1)
  · rw [Unbounded.size_binCircuit]
    set K := max k₁ k₂
    have h1 : C₁.size ≤ quasiPolyBound K n :=
      hCs₁.trans (quasiPolyBound_mono_left (le_max_left _ _) n)
    have h2 : C₂.size ≤ quasiPolyBound K n :=
      hCs₂.trans (quasiPolyBound_mono_left (le_max_right _ _) n)
    have h3 : 1 ≤ quasiPolyBound K n := quasiPolyBound_pos K n
    calc C₁.size + C₂.size + 1 ≤ 2 * (2 * quasiPolyBound K n) := by omega
      _ ≤ 2 * quasiPolyBound (K + 1) n := by
          refine Nat.mul_le_mul_left 2 ?_
          calc 2 * quasiPolyBound K n = quasiPolyBound 0 n * quasiPolyBound K n := by
                simp [quasiPolyBound]
            _ ≤ quasiPolyBound (max 0 K + 1) n := quasiPolyBound_mul_le 0 K n
            _ = quasiPolyBound (K + 1) n := by simp
      _ = quasiPolyBound 0 n * quasiPolyBound (K + 1) n := by simp [quasiPolyBound]
      _ ≤ quasiPolyBound (max 0 (K + 1) + 1) n := quasiPolyBound_mul_le 0 (K + 1) n
      _ = quasiPolyBound (K + 2) n := by simp

theorem sup {q : ℕ} {L M : Language Bool} (hL : L ∈ QuasiPolyAC0Mod q)
    (hM : M ∈ QuasiPolyAC0Mod q) : L ⊔ M ∈ QuasiPolyAC0Mod q := by
  have h : L ⊔ M = (Lᶜ ⊓ Mᶜ)ᶜ := by rw [compl_inf, compl_compl, compl_compl]
  rw [h]
  exact compl (inf (compl hL) (compl hM))

end QuasiPolyAC0Mod

namespace QuasiPolyACC0

theorem bot_mem : (⊥ : Language Bool) ∈ QuasiPolyACC0 :=
  ACC0_subset_QuasiPolyACC0 ACC0.bot_mem

theorem top_mem : (⊤ : Language Bool) ∈ QuasiPolyACC0 :=
  ACC0_subset_QuasiPolyACC0 ACC0.top_mem

theorem compl {L : Language Bool} (hL : L ∈ QuasiPolyACC0) : Lᶜ ∈ QuasiPolyACC0 :=
  let ⟨q, hq, hLq⟩ := mem_QuasiPolyACC0_iff.1 hL
  mem_QuasiPolyACC0_iff.2 ⟨q, hq, QuasiPolyAC0Mod.compl hLq⟩

theorem inf {L M : Language Bool} (hL : L ∈ QuasiPolyACC0) (hM : M ∈ QuasiPolyACC0) :
    L ⊓ M ∈ QuasiPolyACC0 := by
  obtain ⟨q₁, hq₁, hL₁⟩ := mem_QuasiPolyACC0_iff.1 hL
  obtain ⟨q₂, hq₂, hM₂⟩ := mem_QuasiPolyACC0_iff.1 hM
  exact mem_QuasiPolyACC0_iff.2 ⟨q₁ * q₂, by nlinarith, QuasiPolyAC0Mod.inf
    (QuasiPolyAC0Mod_subset_of_dvd (by nlinarith) (dvd_mul_right q₁ q₂) hL₁)
    (QuasiPolyAC0Mod_subset_of_dvd (by nlinarith) (dvd_mul_left q₂ q₁) hM₂)⟩

theorem sup {L M : Language Bool} (hL : L ∈ QuasiPolyACC0) (hM : M ∈ QuasiPolyACC0) :
    L ⊔ M ∈ QuasiPolyACC0 := by
  obtain ⟨q₁, hq₁, hL₁⟩ := mem_QuasiPolyACC0_iff.1 hL
  obtain ⟨q₂, hq₂, hM₂⟩ := mem_QuasiPolyACC0_iff.1 hM
  exact mem_QuasiPolyACC0_iff.2 ⟨q₁ * q₂, by nlinarith, QuasiPolyAC0Mod.sup
    (QuasiPolyAC0Mod_subset_of_dvd (by nlinarith) (dvd_mul_right q₁ q₂) hL₁)
    (QuasiPolyAC0Mod_subset_of_dvd (by nlinarith) (dvd_mul_left q₂ q₁) hM₂)⟩

end QuasiPolyACC0

/-- **Quasi-polynomial `SYM ∘ AND` simulation of `QuasiPolyAC0Mod`**: every language in
`QuasiPolyAC0Mod m` (`m > 0`) is decided at every length `n` by `SYM ∘ AND` circuits of
polylogarithmic fan-in `≤ (⌊log₂ (n + 2)⌋ + 1) ^ K` and quasi-polynomial size
`≤ 2 ^ (⌊log₂ (n + 2)⌋ + 1) ^ K`. -/
theorem exists_symAnd_of_mem_QuasiPolyAC0Mod {m : ℕ} (hm : 0 < m) {L : Language Bool}
    (hL : L ∈ QuasiPolyAC0Mod m) :
    ∃ K : ℕ, ∀ n, ∃ C' : SymAnd (Fin n), C'.eval = L.slice n ∧
      C'.fanIn ≤ (Nat.log 2 (n + 2) + 1) ^ K ∧ C'.size ≤ quasiPolyBound K n := by
  obtain ⟨d, k, hC⟩ := hL
  set c₀ := 6 * ((m + 1) ^ 2 + 4)
  set E := 5 ^ (d * (m + 2))
  refine ⟨(c₀ + k + 2) * E, fun n => ?_⟩
  obtain ⟨C, hCc, hd, hsz⟩ := hC n
  obtain ⟨C', hev, hfan, hsize⟩ := C.exists_symAnd_eval_eq hm
  set Llog := Nat.log 2 (n + 2) + 1
  have hL2 : 2 ≤ Llog := two_le_log_add_two_succ n
  have hn_le : n ≤ 2 ^ Llog := (Nat.le_succ n).trans (by
    simpa only [quasiPolyBound, pow_one, Llog] using add_one_le_quasiPolyBound_one n)
  have hsum_le : n + C.size ≤ 2 ^ (Llog ^ (k + 1)) := by
    rcases k with _ | k'
    · have hC0 : C.size ≤ 2 := by simpa [quasiPolyBound] using hsz
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      have hle0 : n + C.size ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
      simpa only [zero_add, pow_one, Llog] using hle0
    · have hpow1 : Llog ≤ Llog ^ (k' + 1) := by
        calc Llog = Llog ^ 1 := (pow_one Llog).symm
          _ ≤ Llog ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos k')
      have hpow2 : Llog ^ (k' + 1) + 1 ≤ Llog ^ (k' + 2) := by
        have h1 : 1 ≤ Llog ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
        calc Llog ^ (k' + 1) + 1 ≤ 2 * Llog ^ (k' + 1) := by omega
          _ ≤ Llog * Llog ^ (k' + 1) := Nat.mul_le_mul_right _ hL2
          _ = Llog ^ (k' + 2) := (pow_succ' Llog (k' + 1)).symm
      have h1 : n ≤ 2 ^ (Llog ^ (k' + 1)) :=
        hn_le.trans (Nat.pow_le_pow_right (by decide) hpow1)
      have h2 : n + C.size ≤ 2 ^ (Llog ^ (k' + 1)) + 2 ^ (Llog ^ (k' + 1)) :=
        Nat.add_le_add h1 hsz
      have h3 : 2 ^ (Llog ^ (k' + 1)) + 2 ^ (Llog ^ (k' + 1)) = 2 ^ (Llog ^ (k' + 1) + 1) := by
        rw [← two_mul, ← pow_succ']
      exact (h2.trans_eq h3).trans (Nat.pow_le_pow_right (by decide) hpow2)
  have hlog_le : Nat.log 2 (n + C.size) ≤ Llog ^ (k + 1) :=
    (Nat.log_mono_right hsum_le).trans_eq (Nat.log_pow (by decide) _)
  have hbase_le : 2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2)) ≤ Llog ^ (c₀ + k + 2) := by
    have hL1 : 1 ≤ Llog ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2)) ≤ c₀ * Llog ^ (k + 1) := by
      dsimp only [c₀]
      nlinarith
    have hc0 : c₀ ≤ Llog ^ (c₀ + 1) :=
      (Nat.lt_two_pow_self (n := c₀)).le.trans
        ((Nat.pow_le_pow_left hL2 c₀).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ c₀)))
    calc 2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2))
        ≤ c₀ * Llog ^ (k + 1) := hmul
      _ ≤ Llog ^ (c₀ + 1) * Llog ^ (k + 1) := Nat.mul_le_mul_right _ hc0
      _ = Llog ^ (c₀ + k + 2) := by rw [← pow_add]; congr 1; omega
  have hexp_le : 5 ^ (C.depth * (m + 2)) ≤ E :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd)
  have hfan_bound :
      (2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2))) ^ 5 ^ (C.depth * (m + 2)) ≤
        Llog ^ ((c₀ + k + 2) * E) := by
    calc (2 * (3 * ((m + 1) ^ 2 + Nat.log 2 (n + C.size) + 2))) ^ 5 ^ (C.depth * (m + 2))
        ≤ (Llog ^ (c₀ + k + 2)) ^ 5 ^ (C.depth * (m + 2)) := Nat.pow_le_pow_left hbase_le _
      _ ≤ (Llog ^ (c₀ + k + 2)) ^ E :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hexp_le
      _ = Llog ^ ((c₀ + k + 2) * E) := (pow_mul Llog _ _).symm
  exact ⟨C', funext fun x => by simpa [hev] using congrFun (hCc x) 0,
    hfan.trans hfan_bound, hsize.trans (Nat.pow_le_pow_right (by decide) hfan_bound)⟩

/-- **Quasi-polynomial `SYM ∘ AND` simulation of `QuasiPolyACC0`**: every language in
`QuasiPolyACC0` is decided by quasi-polynomial `SYM ∘ AND` circuits of polylogarithmic fan-in. -/
theorem exists_symAnd_of_mem_QuasiPolyACC0 {L : Language Bool} (hL : L ∈ QuasiPolyACC0) :
    ∃ K : ℕ, ∀ n, ∃ C' : SymAnd (Fin n), C'.eval = L.slice n ∧
      C'.fanIn ≤ (Nat.log 2 (n + 2) + 1) ^ K ∧ C'.size ≤ quasiPolyBound K n := by
  obtain ⟨q, hq, hLq⟩ := mem_QuasiPolyACC0_iff.1 hL
  exact exists_symAnd_of_mem_QuasiPolyAC0Mod (by omega) hLq

end QuasiPolyClasses

/-! ### 2. Fan-in normalization, code-length bounds, and uniform-depth compression -/

section FanInNormalization

/-- Canonical enumeration of all `n + k` wires in `Wire.equivFin` order. -/
@[expose] def allWires (n k : ℕ) : List (Wire n k) :=
  List.ofFn fun i : Fin (n + k) => (Wire.equivFin n k).symm i

private theorem nodup_allWires (n k : ℕ) : (allWires n k).Nodup := by
  rw [allWires, List.nodup_ofFn]
  exact (Wire.equivFin n k).symm.injective

private theorem mem_allWires (n k : ℕ) (w : Wire n k) : w ∈ allWires n k := by
  rw [allWires, List.mem_ofFn]
  exact ⟨Wire.equivFin n k w, (Wire.equivFin n k).symm_apply_apply w⟩

private theorem length_allWires (n k : ℕ) : (allWires n k).length = n + k := by
  simp [allWires]

private theorem card_filter_getElem_eq_countP {α : Type*} (xs : List α) (p : α → Bool) :
    (Finset.univ.filter fun j : Fin xs.length => p xs[j.val] = true).card = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (xs.length + 1), if p (a :: xs)[i.val] = true then 1 else 0) =
      (a :: xs).countP p
    rw [Fin.sum_univ_succ, List.countP_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, ih]
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

private theorem countP_ofFn_eq_card_filter {α : Type*} {a : ℕ} (f : Fin a → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun j : Fin a => p (f j) = true).card := by
  rw [← card_filter_getElem_eq_countP (List.ofFn f) p]
  refine Finset.card_bij (fun j _ => Fin.cast (List.length_ofFn (f := f)) j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact Fin.cast_injective _ h
  · intro i hi
    refine ⟨Fin.cast (List.length_ofFn (f := f)).symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hi ⊢
    exact hi

private theorem countP_eq_sum_nodup {α : Type*} [DecidableEq α] (ys : List α) (hnd : ys.Nodup)
    (hmem : ∀ a, a ∈ ys) (xs : List α) (p : α → Bool) :
    xs.countP p = (ys.map fun a => if p a then xs.count a else 0).sum := by
  induction xs with
  | nil =>
    simp only [List.countP_nil, List.count_nil, ite_self]
    clear hnd hmem
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, zero_add]
      exact ih
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    have hsplit : ∀ zs : List α, zs.Nodup →
        (zs.map fun a => if p a then (x :: xs).count a else 0).sum =
          (zs.map fun a => if p a then xs.count a else 0).sum +
            if x ∈ zs then (if p x then 1 else 0) else 0 := by
      intro zs hzs
      induction zs with
      | nil => simp
      | cons z zs ihz =>
        rw [List.nodup_cons] at hzs
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        rw [ihz hzs.2]
        by_cases hxz : x = z
        · subst hxz
          have hnot : x ∉ zs := hzs.1
          simp only [List.count_cons_self, hnot, or_false, ↓reduceIte]
          cases p x
          · simp
          · simp; omega
        · rw [List.count_cons_of_ne hxz]
          simp only [hxz, false_or]
          omega
    rw [hsplit ys hnd, ite_eq_left_iff.2 (fun h => absurd (hmem x) h)]

private theorem countP_flatMap_replicate_mod {α : Type*} (ys : List α) (c : α → ℕ) (m : ℕ)
    (p : α → Bool) :
    ((ys.flatMap fun a => List.replicate (c a % m) a).countP p) % m =
      ((ys.map fun a => if p a then c a else 0).sum) % m := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
    have hrep : (List.replicate (c y % m) y).countP p = if p y then c y % m else 0 :=
      List.countP_replicate
    rw [hrep, Nat.add_mod, ih, Nat.add_mod]
    cases p y <;> simp

private theorem length_flatMap_replicate_mod_le {α : Type*} (ys : List α) (c : α → ℕ)
    {m : ℕ} (hm : 0 < m) :
    (ys.flatMap fun a => List.replicate (c a % m) a).length ≤ ys.length * m := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
      Nat.succ_mul]
    have hlt : c y % m ≤ m := (Nat.mod_lt _ hm).le
    omega

/-- Normalize the fan-in of a single `Unbounded.extSignature` line modulo `m`: deduplicate wires
on `AND`/`OR` gates, and reduce wire multiplicities modulo `m` on `MOD_m` gates. -/
@[expose] def normalizeExtLine (m : ℕ) {n k : ℕ} (line : Line Unbounded.extSignature n k) :
    Line Unbounded.extSignature n k :=
  match line.op, line.wires with
  | .ac .not, ws => ⟨.ac .not, ws⟩
  | .ac (.and _), ws =>
      let l := (List.ofFn ws).dedup
      ⟨.ac (.and l.length), fun j => l[j.val]⟩
  | .ac (.or _), ws =>
      let l := (List.ofFn ws).dedup
      ⟨.ac (.or l.length), fun j => l[j.val]⟩
  | .gate _, ws =>
      let l := (allWires n k).flatMap fun w => List.replicate ((List.ofFn ws).count w % m) w
      ⟨.gate l.length, fun j => l[j.val]⟩

/-- Every wire read by `normalizeExtLine m line` is already read by `line`. -/
theorem exists_wire_eq_of_normalizeExtLine (m : ℕ) {n k : ℕ}
    (line : Line Unbounded.extSignature n k)
    (j : Fin (Unbounded.extSignature.Arity (normalizeExtLine m line).op)) :
    ∃ i : Fin (Unbounded.extSignature.Arity line.op),
      line.wires i = (normalizeExtLine m line).wires j := by
  rcases line with ⟨op, ws⟩
  cases op with
  | ac acop =>
    cases acop with
    | not => exact ⟨j, rfl⟩
    | and a =>
      have hmem : ((List.ofFn ws).dedup)[j.val] ∈ (List.ofFn ws).dedup := List.getElem_mem _
      rw [List.mem_dedup, List.mem_ofFn] at hmem
      exact hmem
    | or a =>
      have hmem : ((List.ofFn ws).dedup)[j.val] ∈ (List.ofFn ws).dedup := List.getElem_mem _
      rw [List.mem_dedup, List.mem_ofFn] at hmem
      exact hmem
  | gate a =>
    dsimp only [normalizeExtLine] at j ⊢
    have hmem : ((allWires n k).flatMap fun w =>
        List.replicate ((List.ofFn ws).count w % m) w)[j.val] ∈
        (allWires n k).flatMap fun w => List.replicate ((List.ofFn ws).count w % m) w :=
      List.getElem_mem _
    rw [List.mem_flatMap] at hmem
    obtain ⟨w, _, hrep⟩ := hmem
    obtain ⟨hpos, heq⟩ := List.mem_replicate.1 hrep
    have hcnt : 0 < (List.ofFn ws).count w := by
      by_contra h0
      have hc0 : (List.ofFn ws).count w = 0 := by omega
      simp [hc0] at hpos
    have hmem' : w ∈ List.ofFn ws := List.count_pos_iff.1 hcnt
    rw [List.mem_ofFn] at hmem'
    obtain ⟨i, hi⟩ := hmem'
    exact ⟨i, hi.trans heq.symm⟩

/-- For `0 < m`, `normalizeExtLine m line` has arity at most `m * (n + k) + 1`. -/
theorem arity_normalizeExtLine_le {m : ℕ} (hm : 0 < m) {n k : ℕ}
    (line : Line Unbounded.extSignature n k) :
    Unbounded.extSignature.Arity (normalizeExtLine m line).op ≤ m * (n + k) + 1 := by
  rcases line with ⟨op, ws⟩
  cases op with
  | ac acop =>
    cases acop with
    | not => exact Nat.le_add_left 1 _
    | and a =>
      dsimp only [normalizeExtLine]
      have hsub : (List.ofFn ws).dedup.length ≤ n + k :=
        ((List.ofFn ws).nodup_dedup.length_le_card).trans_eq Wire.card
      exact hsub.trans ((Nat.le_mul_of_pos_left (n + k) hm).trans (Nat.le_succ _))
    | or a =>
      dsimp only [normalizeExtLine]
      have hsub : (List.ofFn ws).dedup.length ≤ n + k :=
        ((List.ofFn ws).nodup_dedup.length_le_card).trans_eq Wire.card
      exact hsub.trans ((Nat.le_mul_of_pos_left (n + k) hm).trans (Nat.le_succ _))
  | gate a =>
    dsimp only [normalizeExtLine]
    have hlen := length_flatMap_replicate_mod_le (allWires n k) (fun w => (List.ofFn ws).count w) hm
    rw [length_allWires, mul_comm] at hlen
    exact hlen.trans (Nat.le_succ _)

/-- `normalizeExtLine m line` evaluates identically to `line` under `MOD_m` semantics. -/
theorem eval_normalizeExtLine (m : ℕ) {n k : ℕ} (line : Line Unbounded.extSignature n k)
    (inputs : Fin n → Bool) (gates : Fin k → Bool) :
    (normalizeExtLine m line).eval (Unbounded.extInterpretation (modGate m)) inputs gates =
      line.eval (Unbounded.extInterpretation (modGate m)) inputs gates := by
  rcases line with ⟨op, ws⟩
  set v : Wire n k → Bool := Wire.elim inputs gates
  cases op with
  | ac acop =>
    cases acop with
    | not => rfl
    | and a =>
      simp only [normalizeExtLine, Line.eval, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, Function.comp_def, decide_eq_decide]
      constructor
      · intro h i
        have hmem : ws i ∈ (List.ofFn ws).dedup :=
          List.mem_dedup.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
        obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.1 hmem
        simpa [hj] using h ⟨j, hjlt⟩
      · intro h j
        have hmem : ((List.ofFn ws).dedup)[j.val] ∈ (List.ofFn ws).dedup := List.getElem_mem _
        rw [List.mem_dedup, List.mem_ofFn] at hmem
        obtain ⟨i, hi⟩ := hmem
        simpa [← hi] using h i
    | or a =>
      simp only [normalizeExtLine, Line.eval, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, Function.comp_def, decide_eq_decide]
      constructor
      · rintro ⟨j, hj⟩
        have hmem : ((List.ofFn ws).dedup)[j.val] ∈ (List.ofFn ws).dedup := List.getElem_mem _
        rw [List.mem_dedup, List.mem_ofFn] at hmem
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, by simpa [hi] using hj⟩
      · rintro ⟨i, hi⟩
        have hmem : ws i ∈ (List.ofFn ws).dedup :=
          List.mem_dedup.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
        obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.1 hmem
        exact ⟨⟨j, hjlt⟩, by simpa [hj] using hi⟩
  | gate a =>
    simp only [normalizeExtLine, Line.eval, Unbounded.extInterpretation_gate, modGate,
      Function.comp_def, decide_eq_decide]
    set l := (allWires n k).flatMap fun w => List.replicate ((List.ofFn ws).count w % m) w
    rw [card_filter_getElem_eq_countP l v, ← countP_ofFn_eq_card_filter ws v,
      countP_eq_sum_nodup (allWires n k) (nodup_allWires n k) (mem_allWires n k) (List.ofFn ws) v]
    rw [countP_flatMap_replicate_mod (allWires n k) (fun w => (List.ofFn ws).count w) m v]

/-- Fan-in normalization of an entire `ACC⁰[m]` program, gate by gate. -/
@[expose] def normalizeExtProgram (m : ℕ) {n g : ℕ} :
    Program Unbounded.extSignature n g → Program Unbounded.extSignature n g
  | .empty => .empty
  | .gate p line => .gate (normalizeExtProgram m p) (normalizeExtLine m line)

theorem eval_normalizeExtProgram (m : ℕ) {n g : ℕ} (p : Program Unbounded.extSignature n g)
    (x : BitString n) :
    (normalizeExtProgram m p).eval (Unbounded.extInterpretation (modGate m)) x =
      p.eval (Unbounded.extInterpretation (modGate m)) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [normalizeExtProgram, Program.eval, ih, eval_normalizeExtLine]

theorem wireDepths_normalizeExtProgram_le (m : ℕ) {n g : ℕ}
    (p : Program Unbounded.extSignature n g) :
    ∀ w : Wire n g, (normalizeExtProgram m p).wireDepths w ≤ p.wireDepths w := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact le_rfl
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    intro w
    cases w with
    | input i => exact le_rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [normalizeExtProgram, Program.wireDepths_gateWire, Program.depths_gate_last]
        have hstep : (normalizeExtLine m line).depth (normalizeExtProgram m p).wireDepths ≤
            (line.depth p.wireDepths - 1) + 1 := by
          rw [Line.depth_le_add_one_iff]
          intro a
          obtain ⟨i, hi⟩ := exists_wire_eq_of_normalizeExtLine m line a
          have h2 : p.wireDepths (line.wires i) ≤ line.depth p.wireDepths - 1 := by
            have hlt := (line.depth_le_add_one_iff p.wireDepths
              (d := line.depth p.wireDepths - 1)).1 (by have := line.depth_pos p.wireDepths; omega)
            exact hlt i
          rw [← hi]
          exact (ih (line.wires i)).trans h2
        have hpos := line.depth_pos p.wireDepths
        omega
      · simpa only [normalizeExtProgram, Program.wireDepths_gateWire,
          Program.depths_gate_castSucc] using ih (.gate j')

theorem fanInAtMost_normalizeExtProgram {m : ℕ} (hm : 0 < m) {n g : ℕ}
    (p : Program Unbounded.extSignature n g) :
    (normalizeExtProgram m p).FanInAtMost (m * (n + g) + 1) := by
  induction p with
  | empty => trivial
  | gate p line ih =>
    refine ⟨?_, ?_⟩
    · have hmono : ∀ {g' r₁ r₂ : ℕ} (q : Program Unbounded.extSignature n g'),
          r₁ ≤ r₂ → q.FanInAtMost r₁ → q.FanInAtMost r₂ := by
        intro g' r₁ r₂ q hle
        induction q with
        | empty => intro _; trivial
        | gate q l ihq => rintro ⟨hq, hl⟩; exact ⟨ihq hq, hl.trans hle⟩
      exact hmono (normalizeExtProgram m p) (by nlinarith) ih
    · exact (arity_normalizeExtLine_le hm line).trans (by nlinarith)

/-- **Fan-in normalization of an `ACC⁰[m]` circuit**: preserves input count, output count, gate
count, and `MOD_m` semantics without increasing depth, while bounding every gate's fan-in by
`m * (n + C.size) + 1`. -/
@[expose] def normalizeExtCircuit (m : ℕ) {n o : ℕ} (C : Circuit Unbounded.extSignature n o) :
    Circuit Unbounded.extSignature n o where
  size := C.size
  program := normalizeExtProgram m C.program
  outputs := C.outputs

@[simp] theorem size_normalizeExtCircuit (m : ℕ) {n o : ℕ}
    (C : Circuit Unbounded.extSignature n o) :
    (normalizeExtCircuit m C).size = C.size := rfl

theorem eval_normalizeExtCircuit (m : ℕ) {n o : ℕ} (C : Circuit Unbounded.extSignature n o)
    (x : BitString n) :
    (normalizeExtCircuit m C).eval (Unbounded.extInterpretation (modGate m)) x =
      C.eval (Unbounded.extInterpretation (modGate m)) x := by
  funext j
  simp only [normalizeExtCircuit, Circuit.eval, Function.comp_apply, Program.trace,
    eval_normalizeExtProgram]

theorem depth_normalizeExtCircuit_le (m : ℕ) {n o : ℕ} (C : Circuit Unbounded.extSignature n o) :
    (normalizeExtCircuit m C).depth ≤ C.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  exact (wireDepths_normalizeExtProgram_le m C.program (C.outputs j)).trans
    (C.outputDepths_le_depth j)

theorem fanInAtMost_normalizeExtCircuit {m : ℕ} (hm : 0 < m) {n o : ℕ}
    (C : Circuit Unbounded.extSignature n o) :
    (normalizeExtCircuit m C).FanInAtMost (m * (n + C.size) + 1) :=
  fanInAtMost_normalizeExtProgram hm C.program

private theorem extOp_toNat_le (op : Unbounded.ExtOp) :
    op.toNat ≤ 3 * Unbounded.extSignature.Arity op + 3 := by
  cases op with
  | ac acop =>
    cases acop with
    | not => decide
    | and a => simp [Unbounded.ExtOp.toNat]
    | or a => simp [Unbounded.ExtOp.toNat]
  | gate a => simp [Unbounded.ExtOp.toNat]

private theorem arity_lines_le_of_fanInAtMost {n g r : ℕ}
    {p : Program Unbounded.extSignature n g} (hf : p.FanInAtMost r) (j : Fin g) :
    Unbounded.extSignature.Arity (p.lines j).op ≤ r := by
  induction p with
  | empty => exact Fin.elim0 j
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [Program.lines] using hf.2
    · simpa [Program.lines] using ih hf.1 j'

/-- **Polynomial code-length bound for normalized `ACC⁰[m]` circuits**: after fan-in normalization
modulo `m > 0`, the canonical binary code of a single-output circuit `C` on `n` inputs has length
at most `80 * (m + 1) * (C.size + 1) * (n + C.size + 1) ^ 2`. -/
theorem length_encCode_normalizeExtCircuit_le {m : ℕ} (hm : 0 < m) {n : ℕ}
    (C : Circuit Unbounded.extSignature n 1) :
    (Circuit.encCode Unbounded.encExtOp (normalizeExtCircuit m C).code).length ≤
      80 * (m + 1) * (C.size + 1) * (n + C.size + 1) ^ 2 := by
  set C' := normalizeExtCircuit m C
  set L := n + C.size
  set A := m * L + 1
  have hfan : C'.program.FanInAtMost A := fanInAtMost_normalizeExtCircuit hm C
  have hL_eq : n + C'.size = L := rfl
  have hA_le : A ≤ (m + 1) * (L + 1) := by dsimp only [A]; nlinarith
  have hgate_le (j : Fin C'.size) :
      (Circuit.encGate Unbounded.encExtOp (C'.program.lines j).code).length ≤
        17 * (m + 1) * (L + 1) ^ 2 := by
    set line := C'.program.lines j
    have ha : Unbounded.extSignature.Arity line.op ≤ A := arity_lines_le_of_fanInAtMost hfan j
    have hop : (Unbounded.encExtOp line.op).length ≤ 3 * A + 3 := by
      simp only [Unbounded.encExtOp, Function.Embedding.coeFn_mk, encUnary_apply,
        List.length_replicate]
      have := extOp_toNat_le line.op
      omega
    have hargs : (encList encNat line.code.2).length ≤ A * (2 * L + 1) := by
      have h1 := length_encList_le encNat line.code.2 (b := L) fun w hw => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
        exact (length_encNat_le_self _).trans ((Wire.toNat_lt (line.wires a)).le.trans_eq hL_eq)
      have hlen : line.code.2.length ≤ A := by simpa only [Line.length_code_snd] using ha
      exact h1.trans (Nat.mul_le_mul_right _ hlen)
    have hpair : (Circuit.encGate Unbounded.encExtOp line.code).length ≤
        2 * (3 * A + 3) + 1 + A * (2 * L + 1) := by
      simp only [Circuit.encGate, length_encPair, Line.code_fst]
      omega
    have h17 : 2 * (3 * A + 3) + 1 + A * (2 * L + 1) ≤ 17 * (m + 1) * (L + 1) ^ 2 := by
      have h1 : 7 ≤ 7 * (m + 1) * (L + 1) ^ 2 := by nlinarith
      have h2 : A * (2 * L + 7) ≤ 10 * (m + 1) * (L + 1) ^ 2 := by
        calc A * (2 * L + 7) ≤ ((m + 1) * (L + 1)) * (10 * (L + 1)) :=
              Nat.mul_le_mul hA_le (by omega)
          _ = 10 * (m + 1) * (L + 1) ^ 2 := by ring
      linarith
    exact hpair.trans h17
  have hgates : (encList (Circuit.encGate Unbounded.encExtOp) C'.code.1).length ≤
      C.size * (2 * (17 * (m + 1) * (L + 1) ^ 2) + 1) := by
    have h := length_encList_le (Circuit.encGate Unbounded.encExtOp) C'.code.1
      (b := 17 * (m + 1) * (L + 1) ^ 2) fun g hg => by
        rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
        exact hgate_le j
    have hlen : C'.code.1.length = C.size := by
      rw [Circuit.code, Program.length_code, size_normalizeExtCircuit]
    rwa [hlen] at h
  have houts : (encList encNat C'.code.2).length ≤ 2 * L + 1 := by
    have h := length_encList_le encNat C'.code.2 (b := L) fun w hw => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact (length_encNat_le_self _).trans ((Wire.toNat_lt (C'.outputs j)).le.trans_eq hL_eq)
    simpa [Circuit.code] using h
  have hcode : (Circuit.encCode Unbounded.encExtOp C'.code).length ≤
      2 * (C.size * (2 * (17 * (m + 1) * (L + 1) ^ 2) + 1)) + 1 + (2 * L + 1) := by
    simp only [Circuit.encCode, length_encPair]
    omega
  refine hcode.trans ?_
  have hLsq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos _
  have hbig : C.size + L + 1 ≤ (m + 1) * (C.size + 1) * (L + 1) ^ 2 := by
    have hstep : C.size + L + 1 ≤ (C.size + 1) * (L + 1) ^ 2 := by nlinarith
    have hmul : (C.size + 1) * (L + 1) ^ 2 ≤ (m + 1) * ((C.size + 1) * (L + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ hm1
    linarith
  nlinarith

/-- Hardwire the `evalPrefix W` bits into a universal `ACC⁰` evaluator `U` for
`circuitEvalLanguage`. -/
private def hardwireEvalPrefix {n : ℕ} (W : Circuit Boolean.signature n 1)
    (U : Circuit Unbounded.extSignature ((evalPrefix W).length + n) 1) :
    Circuit Unbounded.extSignature n 1 :=
  U.comp ((Unbounded.constsCircuit Unbounded.toExt
    fun i : Fin (evalPrefix W).length => (evalPrefix W)[i]).append
    (Circuit.wiring Unbounded.extSignature id))

private theorem eval_hardwireEvalPrefix {m n : ℕ} (W : Circuit Boolean.signature n 1)
    (U : Circuit Unbounded.extSignature ((evalPrefix W).length + n) 1)
    (hUc : U.Computes (Unbounded.extInterpretation (modGate m))
      (single (circuitEvalLanguage.slice ((evalPrefix W).length + n)))) :
    (hardwireEvalPrefix W U).Computes (Unbounded.extInterpretation (modGate m))
      (W.eval Boolean.interpretation) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0, hardwireEvalPrefix, Circuit.eval_comp, Circuit.eval_append,
    Unbounded.eval_constsCircuit, Circuit.eval_wiring, Function.comp_id]
  have hvec : (Fin.append (fun i : Fin (evalPrefix W).length => (evalPrefix W)[i]) x) =
      BitString.ofList ((evalPrefix W).length + n) (evalPrefix W ++ List.ofFn x) := by
    funext k
    simp only [BitString.ofList, Fin.append, Fin.addCases, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k.val < (evalPrefix W ++ List.ofFn x).length by simp),
      Option.getD_some]
    split_ifs with hk
    · simp [List.getElem_append_left hk]
    · simp [List.getElem_append_right (Nat.not_lt.1 hk), Fin.subNat]
  rw [hvec, congrFun (hUc _) 0]
  simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

private theorem size_hardwireEvalPrefix {n : ℕ} (W : Circuit Boolean.signature n 1)
    (U : Circuit Unbounded.extSignature ((evalPrefix W).length + n) 1) :
    (hardwireEvalPrefix W U).size = U.size + 2 := by
  simp [hardwireEvalPrefix]
  omega

private theorem depth_hardwireEvalPrefix_le {n : ℕ} (W : Circuit Boolean.signature n 1)
    (U : Circuit Unbounded.extSignature ((evalPrefix W).length + n) 1) :
    (hardwireEvalPrefix W U).depth ≤ U.depth + 1 := by
  circuit_bound [hardwireEvalPrefix]

private theorem length_evalPrefix_add_le {r : ℕ} (W : Circuit Boolean.signature r 1) :
    (evalPrefix W).length + r ≤ 125 * (r + W.size + 1) ^ 2 := by
  have h1 := length_evalPrefix_le W
  have hlog : Nat.log 2 (r + W.size + 1) + 1 ≤ r + W.size + 1 := by
    have hlt := Nat.log_lt_of_lt_pow (by omega : r + W.size + 1 ≠ 0)
      (Nat.lt_two_pow_self (n := r + W.size + 1))
    omega
  have h2 : (W.size + 1) * (Nat.log 2 (r + W.size + 1) + 1) ≤ (r + W.size + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hlog
  have h3 : r ≤ (r + W.size + 1) ^ 2 := by nlinarith
  nlinarith

/-- **Uniform-depth normalized `ACC⁰` compression of De Morgan circuits under `P ⊆ ACC⁰`**:
if `P ⊆ ACC⁰`, then there exist fixed depth `d`, modulus `m ≥ 2`, and polynomial parameters
`C_poly, deg` such that every single-output De Morgan circuit `W` on `r` inputs is computed by an
`AC⁰[m]` circuit `W'` of depth `≤ d` and canonical binary code length
`≤ C_poly * (r + W.size + 1) ^ deg`. -/
theorem exists_uniform_depth_normalized_ACC0_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) :
    ∃ (d m C_poly deg : ℕ), 2 ≤ m ∧ ∀ {r : ℕ} (W : Circuit Boolean.signature r 1),
      ∃ W' : Circuit Unbounded.extSignature r 1,
        W'.Computes (Unbounded.extInterpretation (modGate m)) (W.eval Boolean.interpretation) ∧
        W'.depth ≤ d ∧
        (Circuit.encCode Unbounded.encExtOp W'.code).length ≤
          C_poly * (r + W.size + 1) ^ deg := by
  obtain ⟨m, hm, hEval⟩ := mem_ACC0_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨d, sE, hsE, hU⟩ := ConstDepth.mem_iff.1 hEval
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE
  set C₀ := (cE + 4) * 126 ^ kE
  refine ⟨d + 1, m, 80 * (m + 1) * (C₀ + 2) ^ 3, 6 * kE + 3, hm, fun {r} W => ?_⟩
  set N := (evalPrefix W).length + r
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  let Wraw := hardwireEvalPrefix W U
  let W' := normalizeExtCircuit m Wraw
  refine ⟨W', fun x => (eval_normalizeExtCircuit m Wraw x).trans
      (eval_hardwireEvalPrefix W U hUc x),
    (depth_normalizeExtCircuit_le m Wraw).trans
      ((depth_hardwireEvalPrefix_le W U).trans (Nat.add_le_add_right hUd 1)), ?_⟩
  set B := r + W.size + 1
  have hB1 : 1 ≤ B := Nat.succ_pos _
  have hN : N + 1 ≤ 126 * B ^ 2 := by
    have h : N ≤ 125 * B ^ 2 := length_evalPrefix_add_le W
    have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB1
    nlinarith
  have hUsize : Wraw.size ≤ C₀ * B ^ (2 * kE) := by
    have h1 : U.size ≤ cE * (N + 1) ^ kE := hUs.trans (hsE_le N)
    have h2 : (N + 1) ^ kE ≤ 126 ^ kE * B ^ (2 * kE) := by
      calc (N + 1) ^ kE ≤ (126 * B ^ 2) ^ kE := Nat.pow_le_pow_left hN kE
        _ = 126 ^ kE * (B ^ 2) ^ kE := Nat.mul_pow _ _ _
        _ = 126 ^ kE * B ^ (2 * kE) := by rw [← pow_mul]
    have h3 : 2 ≤ 4 * 126 ^ kE * B ^ (2 * kE) := by
      have : 1 ≤ 126 ^ kE := Nat.one_le_pow _ _ (by decide)
      have : 1 ≤ B ^ (2 * kE) := Nat.one_le_pow _ _ hB1
      nlinarith
    rw [size_hardwireEvalPrefix]
    calc U.size + 2 ≤ cE * (126 ^ kE * B ^ (2 * kE)) + 4 * 126 ^ kE * B ^ (2 * kE) := by
          have := Nat.mul_le_mul_left cE h2; omega
      _ = C₀ * B ^ (2 * kE) := by dsimp only [C₀]; ring
  have hcode := length_encCode_normalizeExtCircuit_le (by omega : 0 < m) Wraw
  have hS1 : Wraw.size + 1 ≤ (C₀ + 2) * B ^ (2 * kE + 1) := by
    have h1 : B ^ (2 * kE) ≤ B ^ (2 * kE + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ _)
    have h2 : 1 ≤ B ^ (2 * kE + 1) := Nat.one_le_pow _ _ hB1
    nlinarith
  have hL1 : r + Wraw.size + 1 ≤ (C₀ + 2) * B ^ (2 * kE + 1) := by
    have hrB : r + 1 ≤ B := by dsimp only [B]; omega
    have h1 : B ≤ B ^ (2 * kE + 1) := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (2 * kE + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have h2 : B ^ (2 * kE) ≤ B ^ (2 * kE + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ _)
    nlinarith
  have hprod : (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2 ≤
      (C₀ + 2) ^ 3 * B ^ (6 * kE + 3) := by
    calc (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2
        ≤ ((C₀ + 2) * B ^ (2 * kE + 1)) * ((C₀ + 2) * B ^ (2 * kE + 1)) ^ 2 :=
          Nat.mul_le_mul hS1 (Nat.pow_le_pow_left hL1 2)
      _ = (C₀ + 2) ^ 3 * (B ^ (2 * kE + 1)) ^ 3 := by ring
      _ = (C₀ + 2) ^ 3 * B ^ (6 * kE + 3) := by rw [← pow_mul]; congr 2; omega
  calc (Circuit.encCode Unbounded.encExtOp W'.code).length
      ≤ 80 * (m + 1) * (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2 := hcode
    _ = 80 * (m + 1) * ((Wraw.size + 1) * (r + Wraw.size + 1) ^ 2) := by ring
    _ ≤ 80 * (m + 1) * ((C₀ + 2) ^ 3 * B ^ (6 * kE + 3)) := Nat.mul_le_mul_left _ hprod
    _ = 80 * (m + 1) * (C₀ + 2) ^ 3 * B ^ (6 * kE + 3) := by ring

/-- **Uniform-depth normalized `QuasiPolyACC0` compression of De Morgan circuits under
`P ⊆ QuasiPolyACC0`**: if `P ⊆ QuasiPolyACC0`, then there exist fixed depth `d`, modulus `m ≥ 2`,
and quasi-polynomial exponent `K` such that every single-output De Morgan circuit `W` on `r` inputs
is computed by an `AC⁰[m]` circuit `W'` of depth `≤ d` and canonical binary code length
`≤ quasiPolyBound K (r + W.size)`. -/
theorem exists_uniform_depth_normalized_QuasiPolyACC0_of_P_subset_QuasiPolyACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0) :
    ∃ (d m K : ℕ), 2 ≤ m ∧ ∀ {r : ℕ} (W : Circuit Boolean.signature r 1),
      ∃ W' : Circuit Unbounded.extSignature r 1,
        W'.Computes (Unbounded.extInterpretation (modGate m)) (W.eval Boolean.interpretation) ∧
        W'.depth ≤ d ∧
        (Circuit.encCode Unbounded.encExtOp W'.code).length ≤
          quasiPolyBound K (r + W.size) := by
  obtain ⟨m, hm, d, kE, hU⟩ :=
    mem_QuasiPolyACC0_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  set K₁ := kE * ((125 : ℕ).size + 2 + 2)
  set K₂ := max K₁ 1 + 2
  set C_m := 80 * (m + 1)
  refine ⟨d + 1, m, max C_m.size (K₂ + 3) + 1, hm, fun {r} W => ?_⟩
  set N := (evalPrefix W).length + r
  obtain ⟨U, hUc, hUd, hUs⟩ := hU N
  let Wraw := hardwireEvalPrefix W U
  let W' := normalizeExtCircuit m Wraw
  refine ⟨W', fun x => (eval_normalizeExtCircuit m Wraw x).trans
      (eval_hardwireEvalPrefix W U hUc x),
    (depth_normalizeExtCircuit_le m Wraw).trans
      ((depth_hardwireEvalPrefix_le W U).trans (Nat.add_le_add_right hUd 1)), ?_⟩
  set B := r + W.size
  have hUbound : U.size ≤ quasiPolyBound K₁ B := by
    calc U.size ≤ quasiPolyBound kE N := hUs
      _ ≤ quasiPolyBound kE (125 * (B + 1) ^ 2) :=
          quasiPolyBound_mono_right kE (length_evalPrefix_add_le W)
      _ ≤ quasiPolyBound K₁ B := quasiPolyBound_comp_poly_le kE 125 2 B
  have hS1 : r + Wraw.size + 1 ≤ quasiPolyBound K₂ B := by
    rw [size_hardwireEvalPrefix]
    have h1 : r + 1 ≤ quasiPolyBound 1 B :=
      (Nat.add_le_add_right (Nat.le_add_right r W.size) 1).trans (add_one_le_quasiPolyBound_one B)
    have h2 : U.size ≤ quasiPolyBound (max K₁ 1) B :=
      hUbound.trans (quasiPolyBound_mono_left (le_max_left _ _) B)
    have h3 : r + 1 ≤ quasiPolyBound (max K₁ 1) B :=
      h1.trans (quasiPolyBound_mono_left (le_max_right _ _) B)
    have h4 : 2 ≤ 2 * quasiPolyBound (max K₁ 1) B := by
      have := quasiPolyBound_pos (max K₁ 1) B; omega
    have hsum : r + (U.size + 2) + 1 ≤ 2 * (2 * quasiPolyBound (max K₁ 1) B) := by omega
    calc r + (U.size + 2) + 1 ≤ 2 * (2 * quasiPolyBound (max K₁ 1) B) := hsum
      _ ≤ 2 * quasiPolyBound (max K₁ 1 + 1) B := by
          refine Nat.mul_le_mul_left 2 ?_
          calc 2 * quasiPolyBound (max K₁ 1) B
              = quasiPolyBound 0 B * quasiPolyBound (max K₁ 1) B := by simp [quasiPolyBound]
            _ ≤ quasiPolyBound (max 0 (max K₁ 1) + 1) B := quasiPolyBound_mul_le 0 _ B
            _ = quasiPolyBound (max K₁ 1 + 1) B := by simp
      _ = quasiPolyBound 0 B * quasiPolyBound (max K₁ 1 + 1) B := by simp [quasiPolyBound]
      _ ≤ quasiPolyBound (max 0 (max K₁ 1 + 1) + 1) B := quasiPolyBound_mul_le 0 _ B
      _ = quasiPolyBound K₂ B := by simp [K₂]
  have hCm : C_m ≤ quasiPolyBound C_m.size B := by
    have h1 : C_m ≤ 2 ^ C_m.size := (Nat.lt_size_self C_m).le
    have hL : 2 ≤ Nat.log 2 (B + 2) + 1 := two_le_log_add_two_succ B
    have h2 : C_m.size ≤ (Nat.log 2 (B + 2) + 1) ^ C_m.size :=
      (Nat.lt_two_pow_self (n := C_m.size)).le.trans (Nat.pow_le_pow_left hL _)
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  have hcode := length_encCode_normalizeExtCircuit_le (by omega : 0 < m) Wraw
  have hcube : (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2 ≤ quasiPolyBound (K₂ + 3) B := by
    have hle : Wraw.size + 1 ≤ r + Wraw.size + 1 := by omega
    calc (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2
        ≤ (r + Wraw.size + 1) * (r + Wraw.size + 1) ^ 2 := Nat.mul_le_mul_right _ hle
      _ = (r + Wraw.size + 1) ^ 3 := by ring
      _ ≤ (quasiPolyBound K₂ B) ^ 3 := Nat.pow_le_pow_left hS1 3
      _ ≤ quasiPolyBound (K₂ + 3) B := quasiPolyBound_pow_le K₂ 3 B
  calc (Circuit.encCode Unbounded.encExtOp W'.code).length
      ≤ C_m * (Wraw.size + 1) * (r + Wraw.size + 1) ^ 2 := hcode
    _ = C_m * ((Wraw.size + 1) * (r + Wraw.size + 1) ^ 2) := by ring
    _ ≤ quasiPolyBound C_m.size B * quasiPolyBound (K₂ + 3) B := Nat.mul_le_mul hCm hcube
    _ ≤ quasiPolyBound (max C_m.size (K₂ + 3) + 1) B := quasiPolyBound_mul_le _ _ B

end FanInNormalization

/-! ### 3. End-to-end `SYM ∘ AND`-backed `ACC⁰`-SAT and infinitely-often lower bounds -/

section EndToEndSeparation

/-- **Quasi-polynomial `ACC⁰`-SAT decider**: composing `orExpand`, `SYM ∘ AND` compilation
(`compileSymAndFixed`), and Yates fast zeta evaluation (`symAndSAT`) decides satisfiability of
every depth-`≤ d` `ACC⁰[m]` circuit of quasi-polynomial encoding length
`≤ quasiPolyBound k c.1` (for sufficiently large input count `c.1 ≥ N₀`) in time
`O(2 ^ (c.1 - c₀ * c.1 ^ δ))`. -/
theorem exists_acc0SAT_decider_quasipoly (d k : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (N₀ : ℕ) (δ c₀ : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
        (T : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ),
        ComputableInO decideSAT (Unbounded.encExtCircuit 1) encBool T T ∧
        (∀ c, N₀ ≤ c.1 → c.2.depth ≤ d →
          (Unbounded.encExtCircuit 1 c).length ≤ quasiPolyBound k c.1 →
          (decideSAT c = true ↔
            c ∈ SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)))) ∧
        ∃ M : ℕ, ∀ c, N₀ ≤ c.1 → c.2.depth ≤ d →
          (Unbounded.encExtCircuit 1 c).length ≤ quasiPolyBound k c.1 →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, decideSAT, T, hO, hcorr, M, htime⟩ :=
    exists_acc0SAT_decider d hm
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 k
    (K := 1) one_pos hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨N₀, δ, c₀, lt_trans hε hεδ, hδ1, hc₀, decideSAT, T, hO, ?_, M, ?_⟩
  · intro c hN hd hq
    refine hcorr c hd ?_
    have hqR : ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ ((quasiPolyBound k c.1 : ℕ) : ℝ) := by
      exact_mod_cast hq
    refine hqR.trans ?_
    rw [quasiPolyBound, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    simpa only [one_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hN₀ c.1 hN
  · intro c hN hd hq
    refine htime c hd ?_
    have hqR : ((Unbounded.encExtCircuit 1 c).length : ℝ) ≤ ((quasiPolyBound k c.1 : ℕ) : ℝ) := by
      exact_mod_cast hq
    refine hqR.trans ?_
    rw [quasiPolyBound, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    simpa only [one_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hN₀ c.1 hN

private theorem nthRoot_le_rpow_real' {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (Nat.nthRoot p n : ℝ) ≤ (n : ℝ) ^ ((p : ℝ)⁻¹) := by
  have hpow : (Nat.nthRoot p n : ℝ) ^ p ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_nthRoot_le (n := p) (a := n) (Or.inl hp.ne')
  calc (Nat.nthRoot p n : ℝ)
      = ((Nat.nthRoot p n : ℝ) ^ p) ^ ((p : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
    _ ≤ (n : ℝ) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hpow (by positivity)

private theorem rpow_le_nthRoot_add_one {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (n : ℝ) ^ ((p : ℝ)⁻¹) ≤ (Nat.nthRoot p n : ℝ) + 1 := by
  have hlt : (n : ℝ) < ((Nat.nthRoot p n + 1 : ℕ) : ℝ) ^ p := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hp.ne' n
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) hlt.le (inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one] at h1
  simpa [Nat.cast_add, Nat.cast_one] using h1

private theorem eventually_mul_rpow_le_rpow' {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_ge_atTop 1] with n hn _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc c * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn0, sub_add_cancel]

/-- **Finite-modification closure for subexponential-savings `NTIME`**:
if `L ∈ NTIME encBits (⌊2 ^ (n - c₀ * n ^ δ)⌋₊)` and `H` agrees with `L` on all sufficiently long
inputs, then `H` lies in `NTIME encBits (⌊2 ^ (n - c₀' * n ^ δ')⌋₊)` for explicit parameters
`0 < δ' < 1` and `c₀' > 0` depending only on `δ` and `c₀`. -/
theorem mem_NTIME_subexp_of_eventually_eq {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ (δ' c₀' : ℝ), 0 < δ' ∧ δ' < 1 ∧ 0 < c₀' ∧
      ∀ {L H : Set (List Bool)},
        L ∈ NTIME encBits (fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊) →
        (∃ N, ∀ x : List Bool, N ≤ x.length → (x ∈ H ↔ x ∈ L)) →
        H ∈ NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀' * (n : ℝ) ^ δ')⌋₊ := by
  classical
  set p : ℕ := Nat.ceil (2 / δ) + 2
  have hp_pos : 0 < p := by omega
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp_pos)
  have hp_inv_lt_one : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
  have hp_inv_lt_δ : (p : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ (by positivity) hδ]
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have h2 : 1 / δ < 2 / δ := by gcongr; norm_num
    dsimp only [p]
    push_cast
    linarith [one_div δ]
  refine ⟨(p : ℝ)⁻¹, 1 / 4, hp_inv_pos, hp_inv_lt_one, by norm_num, ?_⟩
  intro L H hL ⟨N, hEq⟩
  set t : ℕ → ℕ := fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊
  obtain ⟨V, c, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME hL
  -- Show `c * t n + c ≤ 2 ^ (n - Nat.nthRoot p n)` eventually
  have hev_cert : ∀ᶠ n : ℕ in atTop, c * t n + c ≤ 2 ^ (n - Nat.nthRoot p n) := by
    have h1 := eventually_mul_rpow_le_rpow' hp_inv_lt_δ (2 / c₀)
    have h2 := eventually_mul_rpow_le_rpow' hp_inv_lt_one (2 : ℝ)
    have h3 : ∀ᶠ n : ℕ in atTop, ((c + 1).size + 2 : ℝ) ≤ (c₀ / 2) * (n : ℝ) ^ δ := by
      have ht := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually_ge_atTop (2 * (((c + 1).size + 2 : ℕ) : ℝ) / c₀)] with n hn
      have hmul := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ c₀ / 2 by positivity)
      have hcancel : (c₀ / 2) * (2 * (((c + 1).size + 2 : ℕ) : ℝ) / c₀) =
          (((c + 1).size + 2 : ℕ) : ℝ) := by field_simp
      dsimp only [Function.comp_apply] at hmul
      rw [hcancel] at hmul
      push_cast at hmul
      exact hmul
    have h4 : ∀ᶠ n : ℕ in atTop, ((c + 1).size + 2 : ℝ) ≤ (n : ℝ) / 2 := by
      filter_upwards [eventually_ge_atTop (2 * ((c + 1).size + 2))] with n hn
      have : (2 * ((c + 1).size + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this ⊢
      linarith
    filter_upwards [h1, h2, h3, h4] with n h1n h2n h3n h4n
    rw [Real.rpow_one] at h2n
    have hnr_le_half : (Nat.nthRoot p n : ℝ) ≤ (n : ℝ) / 2 := by
      linarith [nthRoot_le_rpow_real' hp_pos n]
    have hnr_le_n : Nat.nthRoot p n ≤ n := by
      have : (Nat.nthRoot p n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast this
    have hnr_lt_c0 : (Nat.nthRoot p n : ℝ) ≤ (c₀ / 2) * (n : ℝ) ^ δ := by
      have hmul := mul_le_mul_of_nonneg_left h1n (show (0 : ℝ) ≤ c₀ / 2 by positivity)
      have hcancel : (c₀ / 2) * (2 / c₀) = 1 := by field_simp
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact (nthRoot_le_rpow_real' hp_pos n).trans hmul
    have hc_le : (c : ℝ) ≤ (2 : ℝ) ^ ((c + 1).size : ℝ) := by
      have hnat : c ≤ 2 ^ (c + 1).size := (Nat.le_succ c).trans (Nat.lt_size_self (c + 1)).le
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    have ht_le : (t n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) :=
      Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
    have hterm1 : (c : ℝ) * (t n : ℝ) ≤ (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) := by
      calc (c : ℝ) * (t n : ℝ)
          ≤ (2 : ℝ) ^ ((c + 1).size : ℝ) * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) :=
            mul_le_mul hc_le ht_le (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (((c + 1).size : ℝ) + ((n : ℝ) - c₀ * (n : ℝ) ^ δ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            rw [Nat.cast_sub hnr_le_n]
            linarith
    have hterm2 : (c : ℝ) ≤ (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) := by
      refine hc_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      rw [Nat.cast_sub hnr_le_n]
      linarith
    have hsumR : ((c * t n + c : ℕ) : ℝ) ≤ ((2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ) := by
      push_cast
      have hhalf : (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) +
          (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) =
          ((2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) +
              (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1) := by
              rw [Real.rpow_one, two_mul]
          _ = (2 : ℝ) ^ ((1 : ℝ) + (((n - Nat.nthRoot p n : ℕ) : ℝ) - 1)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ ((n - Nat.nthRoot p n : ℕ) : ℝ) := by ring_nf
          _ = ((2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      push_cast at hhalf
      linarith
    exact_mod_cast hsumR
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev_cert
  set N' := max N M₁
  let ℓ : List Bool → ℕ := fun x => 2 ^ (x.length - Nat.nthRoot p x.length)
  have hnr_self (k : ℕ) : Nat.nthRoot p k ≤ k :=
    (Nat.le_self_pow hp_pos.ne' _).trans
      (Nat.pow_nthRoot_le (n := p) (a := k) (Or.inl hp_pos.ne'))
  have hroot : ComputableInPolyTime (fun x : List Bool => Nat.nthRoot p x.length)
      encBits encUnary := by
    have hlen_bits : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    have hbin := ComputableInPolyTime.binary_nthRoot'
      (ComputableInPolyTime.const (encIn := encBits) p)
      (ComputableInPolyTime.unary_to_binary.comp hlen_bits)
    exact ComputableInPolyTime.binary_to_unary_bounded hbin hlen_bits fun x => hnr_self x.length
  have hexp_poly : ComputableInPolyTime (fun x : List Bool => x.length - Nat.nthRoot p x.length)
      encBits encUnary := by
    have hlen_bits : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    fun_prop
  obtain ⟨Te, Se, hTe, hSe, hexpO⟩ := hexp_poly.exists_computableInO
  obtain ⟨Ce, de, hTe_le⟩ := hTe.exists_le
  have hℓO : ComputableInO ℓ encBits encUnary _ _ := ComputableInO.unary_two_pow.comp hexpO
  -- Finite lookup table for `x.length < N'`, composed through linear-time `fst` so `|w|` is linear
  let S_fin : List (List Bool) :=
    ((List.range N').flatMap BitString.enumList).filter fun x => decide (x ∈ H)
  have hS_fin (x : List Bool) (hx : x.length < N') : x ∈ S_fin ↔ x ∈ H := by
    simp only [S_fin, List.mem_filter, List.mem_flatMap, List.mem_range, BitString.mem_enumList,
      decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨x.length, hx, rfl⟩, h⟩⟩
  let V' : List Bool × List Bool → Bool := fun q =>
    if q.1.length < N' then decide (q.1 ∈ S_fin) else V q
  have hguard_x : ComputableInPolyTime (fun x : List Bool => decide (x.length < N'))
      encBits encBool := by fun_prop
  obtain ⟨Tg, Sg, hTg, hSg, hguardO_x⟩ := hguard_x.exists_computableInO
  obtain ⟨Cg, dg, hTg_le⟩ := hTg.exists_le
  have hfin_x : ComputableInPolyTime (fun x : List Bool => decide (x ∈ S_fin)) encBits encBool :=
    ComputableInPolyTime.decide_mem (ComputableInPolyTime.const S_fin) (by fun_prop)
  obtain ⟨Tf, Sf, hTf, hSf, hfinO_x⟩ := hfin_x.exists_computableInO
  obtain ⟨Cf, df, hTf_le⟩ := hTf.exists_le
  have hguardO := hguardO_x.comp (ComputableInO.fst encBits encBits)
  have hfinO := hfinO_x.comp (ComputableInO.fst encBits encBits)
  have hV'O := (hguardO.ite hfinO hVO).of_enc_eq (g := V') fun q => congrArg encBool (by
    simp only [V', Function.comp_apply, decide_eq_true_eq])
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧ V' (x, w) = true} = H := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x.length < N'
    · simp only [V', hx, ↓reduceIte, decide_eq_true_eq, hS_fin x hx]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate (ℓ x) false, by simp, h⟩⟩
    · have hge : N' ≤ x.length := Nat.le_of_not_lt hx
      simp only [V', hx, ↓reduceIte]
      rw [hEq x ((le_max_left N M₁).trans hge),
        hVspec x (ℓ x) (hM₁ x.length ((le_max_right N M₁).trans hge))]
  let D_poly : ℕ := de + dg + df + 2
  let C_poly : ℕ := Ce + Cg + Cf + 20
  let tTarget : ℕ → ℕ := fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹))⌋₊
  -- Eventually `(C_poly * (n + 1) ^ D_poly) + 10 * (n + 1) * 2 ^ (n - nthRoot p n) ≤ 2 * tTarget n`
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n) ≤ 2 * tTarget n := by
    have hlog1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
      (K := (2 * ((C_poly.size + D_poly + 10 : ℕ) : ℝ))) (by positivity) hp_inv_pos
    have h2 := eventually_mul_rpow_le_rpow' hp_inv_lt_one (2 : ℝ)
    have hbig : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ)⁻¹) :=
      ((tendsto_rpow_atTop hp_inv_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
    filter_upwards [hlog1, h2, hbig, eventually_ge_atTop 2] with n hln h2n h4n hn2
    rw [pow_one] at hln
    rw [Real.rpow_one] at h2n
    have hnr_le_n : Nat.nthRoot p n ≤ n := hnr_self n
    have hnr_ge : (n : ℝ) ^ ((p : ℝ)⁻¹) - 1 ≤ (Nat.nthRoot p n : ℝ) := by
      linarith [rpow_le_nthRoot_add_one hp_pos n]
    have htarget_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) :=
      Real.one_le_rpow (by norm_num) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (p : ℝ)⁻¹])
    have hfloor_ge : (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) ≤
        2 * (tTarget n : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)))
      have h1 : (1 : ℝ) ≤ (tTarget n : ℝ) := by
        exact_mod_cast Nat.le_floor (by simpa only [Nat.cast_one] using htarget_ge1)
      linarith
    have hlog_n : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
      (Nat.lt_pow_succ_log_self (by decide) (n + 1)).le
    have hpoly_nat : C_poly * (n + 1) ^ D_poly ≤
        2 ^ (C_poly.size + D_poly * (Nat.log 2 (n + 1) + 1)) := by
      have hC : C_poly ≤ 2 ^ C_poly.size := (Nat.lt_size_self C_poly).le
      have hp' : (n + 1) ^ D_poly ≤ 2 ^ (D_poly * (Nat.log 2 (n + 1) + 1)) := by
        calc (n + 1) ^ D_poly ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ D_poly :=
              Nat.pow_le_pow_left hlog_n _
          _ = 2 ^ (D_poly * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, mul_comm]
      calc C_poly * (n + 1) ^ D_poly
          ≤ 2 ^ C_poly.size * 2 ^ (D_poly * (Nat.log 2 (n + 1) + 1)) := Nat.mul_le_mul hC hp'
        _ = 2 ^ (C_poly.size + D_poly * (Nat.log 2 (n + 1) + 1)) := (pow_add 2 _ _).symm
    have hterm2_nat : 10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n) ≤
        2 ^ (4 + (Nat.log 2 (n + 1) + 1) + (n - Nat.nthRoot p n)) := by
      have h10 : 10 ≤ 2 ^ 4 := by decide
      calc 10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n)
          ≤ 2 ^ 4 * 2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ (n - Nat.nthRoot p n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h10 hlog_n)
        _ = 2 ^ (4 + (Nat.log 2 (n + 1) + 1) + (n - Nat.nthRoot p n)) := by
            rw [← pow_add, ← pow_add]
    have hlog_pos : (1 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 1))]
    have hle_half : ((C_poly.size + D_poly + 10 : ℕ) : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) := by linarith
    have hexp1 : ((C_poly.size + D_poly * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) ≤
        (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1 := by
      have hcsz : (C_poly.size : ℝ) ≤ (C_poly.size : ℝ) * ((Nat.log 2 (n + 1) : ℝ) + 1) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_pos
      push_cast at hle_half ⊢
      nlinarith
    have hexp2 : ((4 + (Nat.log 2 (n + 1) + 1) + (n - Nat.nthRoot p n) : ℕ) : ℝ) ≤
        (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub hnr_le_n]
      have h4le : (6 : ℝ) ≤ 6 * ((Nat.log 2 (n + 1) : ℝ) + 1) := by linarith
      push_cast at hle_half ⊢
      nlinarith
    have hsumR :
        ((C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
      have hA : ((C_poly * (n + 1) ^ D_poly : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) := by
        calc ((C_poly * (n + 1) ^ D_poly : ℕ) : ℝ)
            ≤ ((2 ^ (C_poly.size + D_poly * (Nat.log 2 (n + 1) + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hpoly_nat
          _ = (2 : ℝ) ^ ((C_poly.size + D_poly * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; norm_cast
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
      have hB : ((10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) := by
        calc ((10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n) : ℕ) : ℝ)
            ≤ ((2 ^ (4 + (Nat.log 2 (n + 1) + 1) + (n - Nat.nthRoot p n)) : ℕ) : ℝ) := by
              exact_mod_cast hterm2_nat
          _ = (2 : ℝ) ^ ((4 + (Nat.log 2 (n + 1) + 1) + (n - Nat.nthRoot p n) : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; norm_cast
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2
      have hhalf : (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) +
          (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) =
          (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by
        calc (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) +
              (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1)
            = (2 : ℝ) ^ (1 : ℝ) *
                (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1) := by
              rw [Real.rpow_one, two_mul]
          _ = (2 : ℝ) ^ ((1 : ℝ) + ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹) - 1)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ ((n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ ((p : ℝ)⁻¹)) := by ring_nf
      push_cast at hA hB ⊢
      linarith
    exact_mod_cast (hsumR.trans hfloor_ge)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hev_bound
  let B_fin : ℕ := (Finset.range M₂).sup fun n =>
    C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * 2 ^ (n - Nat.nthRoot p n)
  let C_total : ℕ := max 2 B_fin
  change H ∈ NTIME encBits tTarget
  rw [← hlang]
  refine setOf_exists_mem_NTIME hℓO hV'O (C := C_total) fun x w hw => ?_
  set n := x.length with hn
  set P := 2 ^ (n - Nat.nthRoot p n) with hP
  have hP1 : 1 ≤ P := Nat.two_pow_pos _
  have hTe_b : Te x ≤ Ce * (n + 1) ^ D_poly :=
    (hTe_le x).trans (Nat.mul_le_mul_left Ce
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D_poly]; omega)))
  have hTg_b : Tg x ≤ Cg * (n + 1) ^ D_poly :=
    (hTg_le x).trans (Nat.mul_le_mul_left Cg
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D_poly]; omega)))
  have hTf_b : Tf x ≤ Cf * (n + 1) ^ D_poly :=
    (hTf_le x).trans (Nat.mul_le_mul_left Cf
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D_poly]; omega)))
  have hpair : (encPair encBits encBits (x, w)).length ≤ 2 * n + 1 + P := by
    simp only [length_encPair, encBits_apply, hw, ℓ, ← hn, ← hP]
    omega
  have hsum_le : n + (Te x + (n - Nat.nthRoot p n + 1) * P) +
      ((encPair encBits encBits (x, w)).length + Tg x +
        max ((encPair encBits encBits (x, w)).length + Tf x)
          (encPair encBits encBits (x, w)).length) ≤
      C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * P := by
    have hmax : max ((encPair encBits encBits (x, w)).length + Tf x)
        (encPair encBits encBits (x, w)).length =
        (encPair encBits encBits (x, w)).length + Tf x := max_eq_left (Nat.le_add_right _ _)
    rw [hmax]
    have hn1 : n + 1 ≤ (n + 1) ^ D_poly := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ D_poly :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D_poly]; omega)
    have h1 : 1 ≤ (n + 1) ^ D_poly := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hP_le : P ≤ (n + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos n)
    have hExp_le : (n - Nat.nthRoot p n + 1) * P ≤ (n + 1) * P :=
      Nat.mul_le_mul_right P (by omega)
    have hCpoly : C_poly * (n + 1) ^ D_poly =
        Ce * (n + 1) ^ D_poly + Cg * (n + 1) ^ D_poly + Cf * (n + 1) ^ D_poly +
          20 * (n + 1) ^ D_poly := by dsimp only [C_poly]; ring
    have h10P : 10 * (n + 1) * P = 10 * ((n + 1) * P) := by ring
    omega
  simp only [encBits_apply, Function.comp_apply]
  rw [← hn]
  have hraw : n + (Te x + (n - Nat.nthRoot p n + 1) * P) +
      ((encPair encBits encBits (x, w)).length + Tg x +
        if decide (n < N') = true then (encPair encBits encBits (x, w)).length + Tf x
        else (encPair encBits encBits (x, w)).length) ≤
      C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * P := by
    split_ifs <;> omega
  by_cases hsmall : n < M₂
  · have hB : C_poly * (n + 1) ^ D_poly + 10 * (n + 1) * P ≤ B_fin :=
      Finset.le_sup
        (f := fun k => C_poly * (k + 1) ^ D_poly + 10 * (k + 1) * 2 ^ (k - Nat.nthRoot p k))
        (Finset.mem_range.mpr hsmall)
    have hC : B_fin ≤ C_total := le_max_right _ _
    omega
  · have hlarge := hM₂ n (Nat.le_of_not_lt hsmall)
    rw [← hP] at hlarge
    have hC2 : 2 ≤ C_total := le_max_left _ _
    have hmul : 2 * tTarget n ≤ C_total * tTarget n := Nat.mul_le_mul_right _ hC2
    omega

/-- **Infinitely-often subexponential `ACC⁰[m]` witness lower bound**:
for every constant decoder depth `dD`, witness depth `dW`, and modulus `m > 0`, there exist
`r_w > 0` and a single language `H ∈ NTIME encBits (2 ^ n)` (hence `H ∈ NE encBits` and
`H ∈ NEXP encBits`) such that for every polynomial-time uniform depth-`≤ dD` `ACC⁰[m]` quasilinear
succinct 3-CNF reduction `D` of `H`, there are **infinitely many** `x ∈ H` having no
depth-`≤ dW`, code-length-`≤ 2 ^ Nat.nthRoot r_w x.length` `ACC⁰[m]` satisfying witness circuit. -/
theorem exists_io_hard_acc0Witness_of_quasilinear_reduction (dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (r_w : ℕ) (H : Set (List Bool)), 0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
        (c : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp) →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, x ∈ H ↔ (toCNFExt m (D x)).Satisfiable) →
        ∀ N : ℕ, ∃ x ∈ H, N ≤ x.length ∧ ¬ ∃ W : Circuit Unbounded.extSignature (r x) 1,
          W.depth ≤ dW ∧
          (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length ∧
          (toCNFExt m (D x)).eval
            (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  obtain ⟨r_w, δ, c₀, hrw_pos, hδ, _, hc₀, hsim⟩ :=
    smallACC0WitnessLanguage_mem_NTIME_of_acc0SAT dD dW hm
  obtain ⟨δ', c₀', hδ', _, hc₀', hpatch⟩ := mem_NTIME_subexp_of_eventually_eq hδ hc₀
  have hss := NTIME_two_pow_sub_rpow_ssubset hδ' hc₀'
  obtain ⟨H, hH_mem, hH_notMem⟩ := Set.exists_of_ssubset hss
  refine ⟨r_w, H, hrw_pos, hH_mem, ?_⟩
  intro q r D c hq hr hD hdepth hq_le hred N
  by_contra hno
  push Not at hno
  have hLsim := hsim D c hq hr hD hdepth hq_le
  have hagree : ∀ x : List Bool, N ≤ x.length →
      (x ∈ H ↔ x ∈ smallACC0WitnessLanguage m dW D fun y => 2 ^ Nat.nthRoot r_w y.length) := by
    intro x hx
    constructor
    · exact fun hxH => hno x hxH hx
    · rintro ⟨W, _, _, hsat⟩
      exact (hred x).2 ⟨fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0, hsat⟩
  exact hH_notMem (hpatch hLsim ⟨N, hagree⟩)

/-- **Infinitely-often quasi-polynomial `ACC⁰[m]` witness lower bound**:
for the same diagonal language `H ∈ NTIME encBits (2 ^ n) ⊆ NE ⊆ NEXP`, no quasilinear uniform
depth-`≤ dD` `ACC⁰[m]` succinct 3-CNF reduction has quasi-polynomial-code-length depth-`≤ dW`
`ACC⁰[m]` satisfying witnesses on all sufficiently long `x ∈ H`. -/
theorem exists_io_hard_quasipoly_acc0Witness_of_quasilinear_reduction
    (dD dW : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ H : Set (List Bool), H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)))
        (c k : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits (Circuit.encCode Unbounded.encExtOp) →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, x ∈ H ↔ (toCNFExt m (D x)).Satisfiable) →
        ∀ N : ℕ, ∃ x ∈ H, N ≤ x.length ∧ ¬ ∃ W : Circuit Unbounded.extSignature (r x) 1,
          W.depth ≤ dW ∧
          (Circuit.encCode Unbounded.encExtOp W.code).length ≤ quasiPolyBound k x.length ∧
          (toCNFExt m (D x)).eval
            (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
  obtain ⟨r_w, H, hrw_pos, hH_mem, hhard⟩ :=
    exists_io_hard_acc0Witness_of_quasilinear_reduction dD dW hm
  refine ⟨H, hH_mem, fun D c k hq hr hD hdepth hq_le hred N => ?_⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (eventually_quasiPolyBound_le_two_pow_nthRoot k hrw_pos)
  obtain ⟨x, hxH, hxlen, hnoW⟩ := hhard D c hq hr hD hdepth hq_le hred (max N M)
  refine ⟨x, hxH, (le_max_left N M).trans hxlen, fun ⟨W, hWd, hWlen, hWsat⟩ => ?_⟩
  exact hnoW ⟨W, hWd, hWlen.trans (hM x.length ((le_max_right N M).trans hxlen)), hWsat⟩

/-! #### Uniting De Morgan `AlgorithmsToLowerBounds` with `ACC⁰` witness transfer -/

/-- Embedding of the fan-in-two De Morgan signature into the extended unbounded fan-in signature
`Unbounded.extSignature`. -/
def deMorganToExtHom : Boolean.signature.Hom Unbounded.extSignature :=
  Unbounded.toExt.comp Unbounded.deMorganToUnbounded

instance preserves_deMorganToExtHom (m : ℕ) :
    deMorganToExtHom.Preserves Boolean.interpretation (Unbounded.extInterpretation (modGate m)) :=
  Signature.Hom.Preserves.comp (Unbounded.preserves_toExt (modGate m))
    Unbounded.preserves_deMorganToUnbounded

/-- Embedding a De Morgan succinct 3-CNF decoder into `Unbounded.extSignature` preserves the
decoded CNF formula identically under any modulus `m`. -/
theorem toCNFExt_mapOp_deMorganToExt {q r : ℕ} (m : ℕ)
    (D : Circuit Boolean.signature q (3 * (r + 1))) :
    toCNFExt m (D.mapOp deMorganToExtHom) = SuccinctVerifier.toCNF D := by
  simp only [toCNFExt, SuccinctVerifier.toCNF]
  congr 1
  funext x
  simp only [clauseExt, SuccinctVerifier.clause]
  congr 1
  funext j
  simp only [Circuit.eval_mapOp (φ := deMorganToExtHom) (I := Boolean.interpretation)
    (J := Unbounded.extInterpretation (modGate m))]

/-- Translating a polynomial-time uniform De Morgan circuit code along `deMorganToExtHom` is
computable in polynomial time. -/
theorem computableInPolyTime_code_mapOp_deMorganToExt {α : Type} {enc : α ↪ List Bool}
    {q o : α → ℕ} {D : (x : α) → Circuit Boolean.signature (q x) (o x)}
    (hD : ComputableInPolyTime (fun x => (D x).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun x => ((D x).mapOp deMorganToExtHom).code) enc
      (Circuit.encCode Unbounded.encExtOp) := by
  have hop : ComputableInPolyTime (fun op : Boolean.Op => deMorganToExtHom op)
      Boolean.encOp Unbounded.encExtOp :=
    ComputableInPolyTime.of_finite _
  have hgate : ComputableInPolyTime
      (fun g : Boolean.Op × List ℕ => (deMorganToExtHom g.1, g.2))
      Boolean.encGate (Circuit.encGate Unbounded.encExtOp) :=
    (hop.comp (ComputableInPolyTime.fst Boolean.encOp (encList encNat))).prod
      (ComputableInPolyTime.snd Boolean.encOp (encList encNat))
  have hmap : ComputableInPolyTime
      (fun c : List (Boolean.Op × List ℕ) × List ℕ =>
        (c.1.map fun g => (deMorganToExtHom g.1, g.2), c.2))
      Boolean.encCode (Circuit.encCode Unbounded.encExtOp) :=
    (hgate.map.comp (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat))).prod
      (ComputableInPolyTime.snd (encList Boolean.encGate) (encList encNat))
  exact (hmap.comp hD).of_enc_eq fun x => congrArg (Circuit.encCode Unbounded.encExtOp)
    (Circuit.code_mapOp deMorganToExtHom (D x))

/-- **Unifying `AlgorithmsToLowerBounds` and `SymAnd.ACC0.SAT` under `P ⊆ QuasiPolyACC0`**:
if `P ⊆ QuasiPolyACC0`, then for every constant decoder depth `dD`, there exists a single language
`H ∈ NTIME encBits (2 ^ n)` (hence `H ∈ NE encBits` and `H ∈ NEXP encBits`) such that for every
polynomial-time uniform depth-`≤ dD` De Morgan quasilinear succinct 3-CNF reduction `D` of `H`
with polynomially bounded variable-address width `r`, and for every polynomially bounded witness
size budget `s`, there are **infinitely many** `x ∈ H` whose succinct 3-CNF `toCNF (D x)` has no
satisfying assignment of De Morgan circuit complexity at most `s x.length`. -/
theorem exists_io_hard_deMorgan_witness_of_P_subset_QuasiPolyACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0) (dD : ℕ) :
    ∃ H : Set (List Bool), H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
        (c : ℕ) (s : ℕ → ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∃ Cr dr, ∀ x, r x ≤ Cr * (x.length + 1) ^ dr) →
        PolynomiallyBounded s →
        (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) →
        ∀ N : ℕ, ∃ x ∈ H, N ≤ x.length ∧
          ∀ a : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval a = true →
            s x.length < complexity Boolean.interpretation (single a) := by
  obtain ⟨dW, m, K, hm2, hcomp⟩ :=
    exists_uniform_depth_normalized_QuasiPolyACC0_of_P_subset_QuasiPolyACC0 hP
  obtain ⟨H, hH_mem, hhard⟩ :=
    exists_io_hard_quasipoly_acc0Witness_of_quasilinear_reduction dD dW (by omega : 0 < m)
  refine ⟨H, hH_mem, fun {q r} D c s hq hr hD hdepth hq_le ⟨Cr, dr, hr_poly⟩ hs hred N => ?_⟩
  obtain ⟨Cs, ds, hs_le⟩ := polynomiallyBounded_iff_le.1 hs
  set Csum := Cr + Cs + 1
  set dsum := max dr ds
  set K_eff := K * (Csum.size + dsum + 2)
  let DExt : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)) :=
    fun x => (D x).mapOp deMorganToExtHom
  have hDExt_poly : ComputableInPolyTime (fun x => (DExt x).code) encBits
      (Circuit.encCode Unbounded.encExtOp) :=
    computableInPolyTime_code_mapOp_deMorganToExt hD
  have hDExt_depth : ∀ x, (DExt x).depth ≤ dD := fun x => by
    simpa only [DExt, Circuit.depth_mapOp] using hdepth x
  have hDExt_red : ∀ x, x ∈ H ↔ (toCNFExt m (DExt x)).Satisfiable := fun x => by
    simpa only [DExt, toCNFExt_mapOp_deMorganToExt] using hred x
  obtain ⟨x, hxH, hxlen, hnoW⟩ :=
    hhard DExt c K_eff hq hr hDExt_poly hDExt_depth hq_le hDExt_red N
  refine ⟨x, hxH, hxlen, fun a ha => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨W, hWc, hWsz⟩ := complexity_le_iff.mp hle
  obtain ⟨W', hW'c, hW'd, hW'code⟩ := hcomp W
  have hsum_bound : r x + W.size ≤ Csum * (x.length + 1) ^ dsum := by
    have h1 : r x ≤ Cr * (x.length + 1) ^ dsum :=
      (hr_poly x).trans (Nat.mul_le_mul_left Cr
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have h2 : W.size ≤ Cs * (x.length + 1) ^ dsum :=
      (hWsz.trans (hs_le x.length)).trans (Nat.mul_le_mul_left Cs
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
    have hCeq : Csum * (x.length + 1) ^ dsum =
        Cr * (x.length + 1) ^ dsum + Cs * (x.length + 1) ^ dsum + (x.length + 1) ^ dsum := by
      dsimp only [Csum]; ring
    omega
  have hcode_le : (Circuit.encCode Unbounded.encExtOp W'.code).length ≤
      quasiPolyBound K_eff x.length :=
    hW'code.trans ((quasiPolyBound_mono_right K hsum_bound).trans
      (quasiPolyBound_comp_poly_le K Csum dsum x.length))
  have heval_eq : (fun y => W'.eval (Unbounded.extInterpretation (modGate m)) y 0) = a := by
    funext y
    have h1 := congrFun (hW'c y) 0
    have h2 := congrFun (hWc y) 0
    exact h1.trans h2
  have hsatExt : (toCNFExt m (DExt x)).eval
      (fun y => W'.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
    dsimp only [DExt]
    rw [heval_eq, toCNFExt_mapOp_deMorganToExt]
    exact ha
  exact hnoW ⟨W', hW'd, hcode_le, hsatExt⟩

/-- **Super-quasipolynomial De Morgan witness lower bound under `P ⊆ ACC⁰`**:
if `P ⊆ ACC⁰`, the witness-circuit lower bound strengthens from polynomial to arbitrary
quasi-polynomial De Morgan witness size budgets `quasiPolyBound k_w`. -/
theorem exists_io_hard_quasipoly_deMorgan_witness_of_P_subset_ACC0
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) (dD : ℕ) :
    ∃ H : Set (List Bool), H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
        (c k_w : ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∃ Cr dr, ∀ x, r x ≤ Cr * (x.length + 1) ^ dr) →
        (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) →
        ∀ N : ℕ, ∃ x ∈ H, N ≤ x.length ∧
          ∀ a : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval a = true →
            quasiPolyBound k_w x.length < complexity Boolean.interpretation (single a) := by
  obtain ⟨dW, m, C_poly, deg, hm2, hcomp⟩ :=
    exists_uniform_depth_normalized_ACC0_of_P_subset_ACC0 hP
  obtain ⟨H, hH_mem, hhard⟩ :=
    exists_io_hard_quasipoly_acc0Witness_of_quasilinear_reduction dD dW (by omega : 0 < m)
  refine ⟨H, hH_mem, fun {q r} D c k_w hq hr hD hdepth hq_le ⟨Cr, dr, hr_poly⟩ hred N => ?_⟩
  obtain ⟨k_r, hk_r⟩ := exists_le_quasiPolyBound_of_polynomiallyBounded
    (f := fun n => Cr * (n + 1) ^ dr) (by fun_prop)
  set K_base := max k_r k_w + 2
  set K_eff := max C_poly.size (K_base + deg) + 1
  let DExt : (x : List Bool) → Circuit Unbounded.extSignature (q x) (3 * (r x + 1)) :=
    fun x => (D x).mapOp deMorganToExtHom
  have hDExt_poly : ComputableInPolyTime (fun x => (DExt x).code) encBits
      (Circuit.encCode Unbounded.encExtOp) :=
    computableInPolyTime_code_mapOp_deMorganToExt hD
  have hDExt_depth : ∀ x, (DExt x).depth ≤ dD := fun x => by
    simpa only [DExt, Circuit.depth_mapOp] using hdepth x
  have hDExt_red : ∀ x, x ∈ H ↔ (toCNFExt m (DExt x)).Satisfiable := fun x => by
    simpa only [DExt, toCNFExt_mapOp_deMorganToExt] using hred x
  obtain ⟨x, hxH, hxlen, hnoW⟩ :=
    hhard DExt c K_eff hq hr hDExt_poly hDExt_depth hq_le hDExt_red N
  refine ⟨x, hxH, hxlen, fun a ha => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨W, hWc, hWsz⟩ := complexity_le_iff.mp hle
  obtain ⟨W', hW'c, hW'd, hW'code⟩ := hcomp W
  have hsum_qp : r x + W.size + 1 ≤ quasiPolyBound K_base x.length := by
    set K0 := max k_r k_w
    have h1 : r x ≤ quasiPolyBound K0 x.length :=
      (hr_poly x).trans ((hk_r x.length).trans (quasiPolyBound_mono_left (le_max_left _ _) _))
    have h2 : W.size ≤ quasiPolyBound K0 x.length :=
      hWsz.trans (quasiPolyBound_mono_left (le_max_right _ _) _)
    have h3 : 1 ≤ quasiPolyBound K0 x.length := quasiPolyBound_pos K0 x.length
    have h4 : r x + W.size + 1 ≤ 2 * (2 * quasiPolyBound K0 x.length) := by omega
    calc r x + W.size + 1 ≤ 2 * (2 * quasiPolyBound K0 x.length) := h4
      _ ≤ 2 * quasiPolyBound (K0 + 1) x.length := by
          refine Nat.mul_le_mul_left 2 ?_
          calc 2 * quasiPolyBound K0 x.length
              = quasiPolyBound 0 x.length * quasiPolyBound K0 x.length := by simp [quasiPolyBound]
            _ ≤ quasiPolyBound (max 0 K0 + 1) x.length := quasiPolyBound_mul_le 0 K0 _
            _ = quasiPolyBound (K0 + 1) x.length := by simp
      _ = quasiPolyBound 0 x.length * quasiPolyBound (K0 + 1) x.length := by simp [quasiPolyBound]
      _ ≤ quasiPolyBound (max 0 (K0 + 1) + 1) x.length := quasiPolyBound_mul_le 0 (K0 + 1) _
      _ = quasiPolyBound K_base x.length := by simp [K_base, K0]
  have hCpoly : C_poly ≤ quasiPolyBound C_poly.size x.length := by
    have h1 : C_poly ≤ 2 ^ C_poly.size := (Nat.lt_size_self C_poly).le
    have hL : 2 ≤ Nat.log 2 (x.length + 2) + 1 := two_le_log_add_two_succ x.length
    have h2 : C_poly.size ≤ (Nat.log 2 (x.length + 2) + 1) ^ C_poly.size :=
      (Nat.lt_two_pow_self (n := C_poly.size)).le.trans (Nat.pow_le_pow_left hL _)
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  have hcode_le : (Circuit.encCode Unbounded.encExtOp W'.code).length ≤
      quasiPolyBound K_eff x.length := by
    calc (Circuit.encCode Unbounded.encExtOp W'.code).length
        ≤ C_poly * (r x + W.size + 1) ^ deg := hW'code
      _ ≤ quasiPolyBound C_poly.size x.length * (quasiPolyBound K_base x.length) ^ deg :=
          Nat.mul_le_mul hCpoly (Nat.pow_le_pow_left hsum_qp deg)
      _ ≤ quasiPolyBound C_poly.size x.length * quasiPolyBound (K_base + deg) x.length :=
          Nat.mul_le_mul_left _ (quasiPolyBound_pow_le K_base deg x.length)
      _ ≤ quasiPolyBound K_eff x.length := quasiPolyBound_mul_le _ _ _
  have heval_eq : (fun y => W'.eval (Unbounded.extInterpretation (modGate m)) y 0) = a := by
    funext y
    exact (congrFun (hW'c y) 0).trans (congrFun (hWc y) 0)
  have hsatExt : (toCNFExt m (DExt x)).eval
      (fun y => W'.eval (Unbounded.extInterpretation (modGate m)) y 0) = true := by
    dsimp only [DExt]
    rw [heval_eq, toCNFExt_mapOp_deMorganToExt]
    exact ha
  exact hnoW ⟨W', hW'd, hcode_le, hsatExt⟩

/-- **Unconditional dichotomy**: for every constant decoder depth `dD`, either
`¬ (P ⊆ QuasiPolyACC0)` (separating `P`, `NP`, `NQP`, `NE`, and `NEXP` from both `ACC⁰` and
`QuasiPolyACC0`), or there exists a language `H ∈ NTIME encBits (2 ^ n) ⊆ NE ⊆ NEXP` whose
uniform constant-depth quasilinear succinct 3-CNF reductions all fail infinitely often to have
polynomial-size De Morgan witness circuits. -/
theorem P_not_subset_QuasiPolyACC0_or_io_hard_witness (dD : ℕ) :
    (¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0) ∨
    (∃ H : Set (List Bool), H ∈ NTIME encBits (fun n => 2 ^ n) ∧
      ∀ {q r : List Bool → ℕ}
        (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
        (c : ℕ) (s : ℕ → ℕ),
        ComputableInPolyTime q encBits encUnary →
        ComputableInPolyTime r encBits encUnary →
        ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode →
        (∀ x, (D x).depth ≤ dD) →
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∃ Cr dr, ∀ x, r x ≤ Cr * (x.length + 1) ^ dr) →
        PolynomiallyBounded s →
        (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) →
        ∀ N : ℕ, ∃ x ∈ H, N ≤ x.length ∧
          ∀ a : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval a = true →
            s x.length < complexity Boolean.interpretation (single a)) := by
  by_cases hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0
  · exact Or.inr (exists_io_hard_deMorgan_witness_of_P_subset_QuasiPolyACC0 hP dD)
  · exact Or.inl hP

/-- **Contrapositive circuit-class separation from easy-witness succinct reductions**:
if every language `H ∈ NTIME encBits (2 ^ n)` has a polynomial-time uniform constant-depth
De Morgan quasilinear succinct 3-CNF reduction (with polynomially bounded variable-address width)
whose satisfiable instances all have polynomial-size De Morgan satisfying witnesses from some
threshold onward, then `P ⊄ QuasiPolyACC0` (and hence `NQP ⊄ QuasiPolyACC0`,
`NEXP ⊄ QuasiPolyACC0`, `NQP ⊄ ACC⁰`, and `NEXP ⊄ ACC⁰`). -/
theorem P_not_subset_QuasiPolyACC0_of_easy_witness_reduction (dD : ℕ)
    (heasy : ∀ H : Set (List Bool), H ∈ NTIME encBits (fun n => 2 ^ n) →
      ∃ (q r : List Bool → ℕ)
        (D : (x : List Bool) → Circuit Boolean.signature (q x) (3 * (r x + 1)))
        (c : ℕ) (s : ℕ → ℕ) (N : ℕ),
        ComputableInPolyTime q encBits encUnary ∧
        ComputableInPolyTime r encBits encUnary ∧
        ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
        (∀ x, (D x).depth ≤ dD) ∧
        (∀ x, q x ≤ x.length + c * Nat.log 2 (x.length + 2) + c) ∧
        (∃ Cr dr, ∀ x, r x ≤ Cr * (x.length + 1) ^ dr) ∧
        PolynomiallyBounded s ∧
        (∀ x, x ∈ H ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
        ∀ x ∈ H, N ≤ x.length →
          ∃ a : BitString (r x) → Bool, (SuccinctVerifier.toCNF (D x)).eval a = true ∧
            complexity Boolean.interpretation (single a) ≤ s x.length) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0 := by
  intro hP
  obtain ⟨H, hH, hhard⟩ := exists_io_hard_deMorgan_witness_of_P_subset_QuasiPolyACC0 hP dD
  obtain ⟨q, r, D, c, s, N, hq, hr, hD, hdepth, hq_le, hr_poly, hs, hred, hwit⟩ := heasy H hH
  obtain ⟨x, hxH, hxlen, hno⟩ := hhard D c s hq hr hD hdepth hq_le hr_poly hs hred N
  obtain ⟨a, ha, hle⟩ := hwit x hxH hxlen
  exact absurd (hno a ha) (not_lt.mpr hle)

/-- Separating `P` from `QuasiPolyACC0` immediately separates `NQP` from `QuasiPolyACC0`. -/
theorem NQP_not_subset_QuasiPolyACC0_of_P_not_subset_QuasiPolyACC0
    (h : ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQP encBits → L ∈ QuasiPolyACC0 :=
  fun hNQP => h fun L hL => hNQP L (P_subset_NQP hL)

/-- Separating `P` from `QuasiPolyACC0` immediately separates `NEXP` from `QuasiPolyACC0`. -/
theorem NEXP_not_subset_QuasiPolyACC0_of_P_not_subset_QuasiPolyACC0
    (h : ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ QuasiPolyACC0) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ QuasiPolyACC0 :=
  fun hNEXP => h fun L hL => hNEXP L (NQP_subset_NEXP (P_subset_NQP hL))

/-- Separating `NQP` from `QuasiPolyACC0` immediately separates `NQP` from `ACC⁰`. -/
theorem NQP_not_subset_ACC0_of_not_subset_QuasiPolyACC0
    (h : ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQP encBits → L ∈ QuasiPolyACC0) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQP encBits → L ∈ ACC0 :=
  fun hACC => h fun L hL => ACC0_subset_QuasiPolyACC0 (hACC L hL)

/-- Separating `NEXP` from `QuasiPolyACC0` immediately separates `NEXP` from `ACC⁰`. -/
theorem NEXP_not_subset_ACC0_of_not_subset_QuasiPolyACC0
    (h : ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ QuasiPolyACC0) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0 :=
  fun hACC => h fun L hL => ACC0_subset_QuasiPolyACC0 (hACC L hL)

/-- Padding bridge: separating `EXP` from `NEXP` implies `P ≠ NP`, via `EXP_eq_NEXP_of_P_eq_NP`. -/
theorem P_ne_NP_of_EXP_ne_NEXP_encBits
    (h : EXP encBits ≠ NEXP encBits) : P encBits ≠ NP encBits :=
  fun hEq => h (EXP_eq_NEXP_of_P_eq_NP hEq)

end EndToEndSeparation

/-! ### 4. Exact `#SAT` weak-`AND` gate-trace verification on Boolean circuits -/

section WeakAndCountSat

/-- Exact number of satisfying Boolean assignments (`#SAT`) of a function
`f : BitString n → Bool`. -/
@[expose] def countSat {n : ℕ} (f : BitString n → Bool) : ℕ :=
  (Finset.univ.filter fun x : BitString n => f x = true).card

/-- Pointwise equivalence of a binary conjunction `f₁ ∧ f₂` with `f₃`. -/
def EquivAND {n : ℕ} (f₁ f₂ f₃ : BitString n → Bool) : Prop :=
  ∀ x, (f₁ x && f₂ x) = f₃ x

private theorem filter_and_eq_inter {n : ℕ} (a b : BitString n → Bool) :
    (Finset.univ.filter fun x : BitString n => (a x && b x) = true) =
      (Finset.univ.filter fun x : BitString n => a x = true) ∩
      (Finset.univ.filter fun x : BitString n => b x = true) := by
  ext x
  simp [Bool.and_eq_true]

private theorem card_filter_eq_iff_subset_eq {n : ℕ} (a b : BitString n → Bool) :
    (∀ x, a x = b x) ↔
      countSat a + countSat b = 2 * countSat (fun x => a x && b x) := by
  set A := Finset.univ.filter fun x : BitString n => a x = true
  set B := Finset.univ.filter fun x : BitString n => b x = true
  have hAB : (Finset.univ.filter fun x : BitString n => (a x && b x) = true) = A ∩ B :=
    filter_and_eq_inter a b
  rw [countSat, countSat, countSat, hAB]
  change (∀ x, a x = b x) ↔ A.card + B.card = 2 * (A ∩ B).card
  constructor
  · intro h
    have heq : A = B := by ext x; simp [A, B, h x]
    rw [heq, Finset.inter_self]
    omega
  · intro hcard
    have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hAB_eq : A = B := hA.symm.trans hB
    intro x
    have hx : x ∈ A ↔ x ∈ B := by rw [hAB_eq]
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases ha : a x <;> cases hb : b x <;> simp_all

/-- **Exact `#SAT` criterion for binary `AND` gates**:
`f₁ ∧ f₂ ≡ f₃` holds if and only if `#SAT(f₁ ∧ f₂) + #SAT(f₃) = 2 * #SAT((f₁ ∧ f₂) ∧ f₃)`. -/
theorem equivAND_iff_countSat_eq {n : ℕ} (f₁ f₂ f₃ : BitString n → Bool) :
    EquivAND f₁ f₂ f₃ ↔
      countSat (fun x => f₁ x && f₂ x) + countSat f₃ =
        2 * countSat (fun x => (f₁ x && f₂ x) && f₃ x) :=
  card_filter_eq_iff_subset_eq (fun x => f₁ x && f₂ x) f₃

/-- **Linear `#SAT` equality criterion**:
`f₁ ≡ f₂` iff `#SAT(f₁) + #SAT(f₂) = 2 * #SAT(f₁ ∧ f₂)`. -/
theorem func_eq_iff_countSat_linear_eq {n : ℕ} (f₁ f₂ : BitString n → Bool) :
    (∀ x, f₁ x = f₂ x) ↔ countSat f₁ + countSat f₂ = 2 * countSat (fun x => f₁ x && f₂ x) :=
  card_filter_eq_iff_subset_eq f₁ f₂

/-- **Triple `#SAT` equality criterion**: `f₁ ≡ f₂` iff
`#SAT(f₁) = #SAT(f₁ ∧ f₂) ∧ #SAT(f₂) = #SAT(f₁ ∧ f₂)`. -/
theorem func_eq_iff_countSat_triple_eq {n : ℕ} (f₁ f₂ : BitString n → Bool) :
    (∀ x, f₁ x = f₂ x) ↔
      countSat f₁ = countSat (fun x => f₁ x && f₂ x) ∧
      countSat f₂ = countSat (fun x => f₁ x && f₂ x) := by
  rw [func_eq_iff_countSat_linear_eq]
  have h1 : countSat (fun x => f₁ x && f₂ x) ≤ countSat f₁ := by
    simp only [countSat, filter_and_eq_inter]
    exact Finset.card_le_card Finset.inter_subset_left
  have h2 : countSat (fun x => f₁ x && f₂ x) ≤ countSat f₂ := by
    simp only [countSat, filter_and_eq_inter]
    exact Finset.card_le_card Finset.inter_subset_right
  omega

/-- **Exact `#SAT` complement criterion (negation-free)**:
`g ≡ !f` iff `#SAT(g) + #SAT(f) = 2 ^ n` and `#SAT(g ∧ f) = 0`. -/
theorem func_eq_not_iff_countSat_complement {n : ℕ} (f g : BitString n → Bool) :
    (∀ x, g x = !f x) ↔
      countSat g + countSat f = 2 ^ n ∧ countSat (fun x => g x && f x) = 0 := by
  set F := Finset.univ.filter fun x : BitString n => f x = true
  set G := Finset.univ.filter fun x : BitString n => g x = true
  have hcardU : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by
    simp [BitString]
  have hFG : (Finset.univ.filter fun x : BitString n => (g x && f x) = true) = G ∩ F :=
    filter_and_eq_inter g f
  simp only [countSat, hFG]
  constructor
  · intro h
    have hdisj : Disjoint G F := by
      rw [Finset.disjoint_left]
      intro x hxG hxF
      simp only [G, F, Finset.mem_filter, Finset.mem_univ, true_and] at hxG hxF
      rw [h x, hxF] at hxG
      exact Bool.false_ne_true hxG
    have hunion : G ∪ F = Finset.univ := by
      ext x
      simp only [Finset.mem_union, G, F, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [h x]
      cases f x <;> simp
    refine ⟨?_, by rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]; rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardU]
  · rintro ⟨hsum, hinter⟩
    have hempty : G ∩ F = ∅ := Finset.card_eq_zero.1 hinter
    have hdisj : Disjoint G F := Finset.disjoint_iff_inter_eq_empty.2 hempty
    have hunion_card : (G ∪ F).card = (Finset.univ : Finset (BitString n)).card := by
      rw [Finset.card_union_of_disjoint hdisj, hsum, hcardU]
    have hunion : G ∪ F = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hunion_card.ge
    intro x
    have hxU : x ∈ G ∪ F := by rw [hunion]; exact Finset.mem_univ x
    have hxI : x ∉ G ∩ F := by rw [hempty]; exact Finset.notMem_empty x
    simp only [Finset.mem_union, Finset.mem_inter, G, F, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxU hxI
    cases hf : f x <;> cases hg : g x <;> simp_all

/-- **Negation-free pure binary-`AND` `#SAT` criterion for `OR` gates**:
`g ≡ f₁ ∨ f₂` iff `#SAT(g ∧ f₁) = #SAT(f₁)`, `#SAT(g ∧ f₂) = #SAT(f₂)`, and
`#SAT(g) + #SAT(f₁ ∧ f₂) = #SAT(f₁) + #SAT(f₂)`. -/
theorem or_gate_iff_weak_and_countSat {n : ℕ} (f₁ f₂ g : BitString n → Bool) :
    (∀ x, g x = (f₁ x || f₂ x)) ↔
      countSat (fun x => g x && f₁ x) = countSat f₁ ∧
      countSat (fun x => g x && f₂ x) = countSat f₂ ∧
      countSat g + countSat (fun x => f₁ x && f₂ x) = countSat f₁ + countSat f₂ := by
  set S₁ := Finset.univ.filter fun x : BitString n => f₁ x = true
  set S₂ := Finset.univ.filter fun x : BitString n => f₂ x = true
  set G := Finset.univ.filter fun x : BitString n => g x = true
  have hG1 : (Finset.univ.filter fun x : BitString n => (g x && f₁ x) = true) = G ∩ S₁ :=
    filter_and_eq_inter g f₁
  have hG2 : (Finset.univ.filter fun x : BitString n => (g x && f₂ x) = true) = G ∩ S₂ :=
    filter_and_eq_inter g f₂
  have h12 : (Finset.univ.filter fun x : BitString n => (f₁ x && f₂ x) = true) = S₁ ∩ S₂ :=
    filter_and_eq_inter f₁ f₂
  simp only [countSat]
  rw [hG1, hG2, h12]
  change (∀ x, g x = (f₁ x || f₂ x)) ↔
    (G ∩ S₁).card = S₁.card ∧ (G ∩ S₂).card = S₂.card ∧ G.card + (S₁ ∩ S₂).card = S₁.card + S₂.card
  constructor
  · intro h
    have hGe : G = S₁ ∪ S₂ := by
      ext x
      simp [G, S₁, S₂, h x, Bool.or_eq_true]
    rw [hGe]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.inter_eq_right.2 Finset.subset_union_left]
    · rw [Finset.inter_eq_right.2 Finset.subset_union_right]
    · exact Finset.card_union_add_card_inter S₁ S₂
  · rintro ⟨h1, h2, h3⟩
    have hsub1 : S₁ ⊆ G := by
      have heq : G ∩ S₁ = S₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx
      rw [← heq] at hx
      exact (Finset.mem_inter.1 hx).1
    have hsub2 : S₂ ⊆ G := by
      have heq : G ∩ S₂ = S₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx
      rw [← heq] at hx
      exact (Finset.mem_inter.1 hx).1
    have hunion_sub : S₁ ∪ S₂ ⊆ G := Finset.union_subset hsub1 hsub2
    have hcard_eq : (S₁ ∪ S₂).card = G.card := by
      have hinc := Finset.card_union_add_card_inter S₁ S₂
      omega
    have hGe : S₁ ∪ S₂ = G := Finset.eq_of_subset_of_card_le hunion_sub hcard_eq.ge
    intro x
    have hx : x ∈ G ↔ x ∈ S₁ ∪ S₂ := by rw [hGe]
    simp only [G, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases hg : g x <;> cases h₁ : f₁ x <;> cases h₂ : f₂ x <;> simp_all

/-- **De Morgan `#SAT` criterion for `OR` gates** via negation and conjunction. -/
theorem or_gate_iff_neg_and_countSat {n : ℕ} (f₁ f₂ g : BitString n → Bool) :
    (∀ x, g x = (f₁ x || f₂ x)) ↔
      countSat (fun x => !f₁ x && !f₂ x) + countSat (fun x => !g x) =
        2 * countSat (fun x => (!f₁ x && !f₂ x) && !g x) := by
  rw [← equivAND_iff_countSat_eq]
  constructor
  · intro h x
    simp [h x]
  · intro h x
    have hx := h x
    cases h₁ : f₁ x <;> cases h₂ : f₂ x <;> cases hg : g x <;> simp_all

/-- **Symmetric-difference unsatisfiability criterion for `EquivAND`**:
`f₁ ∧ f₂ ≡ f₃` iff `(f₁ ∧ f₂) ⊕ f₃` is unsatisfiable. -/
theorem equivAND_iff_symmetricDiff_unsat {n : ℕ} (f₁ f₂ f₃ : BitString n → Bool) :
    EquivAND f₁ f₂ f₃ ↔ ∀ x, xor (f₁ x && f₂ x) (f₃ x) = false := by
  constructor
  · intro h x
    rw [h x]
    cases f₃ x <;> rfl
  · intro h x
    have hx := h x
    cases h1 : f₁ x <;> cases h2 : f₂ x <;> cases h3 : f₃ x <;> simp_all

/-- Pure `#SAT` weak-`AND` consistency check for a single De Morgan gate `line` against a candidate
wire-function trace `g`. Only `#SAT` queries on candidate wire functions and their binary/ternary
conjunctions are used. -/
def lineWeakAndCountSatCheck {n k : ℕ} (line : Line Boolean.signature n k)
    (g : Wire n (k + 1) → (BitString n → Bool)) : Prop :=
  let out := g (.gate (Fin.last k))
  match line.op, line.wires with
  | .const false, _ => countSat out = 0
  | .const true, _ => countSat out = 2 ^ n
  | .not, ws =>
      let f₀ := g (ws 0).castSucc
      countSat out + countSat f₀ = 2 ^ n ∧ countSat (fun x => out x && f₀ x) = 0
  | .and, ws =>
      let f₀ := g (ws 0).castSucc
      let f₁ := g (ws 1).castSucc
      countSat (fun x => f₀ x && f₁ x) + countSat out =
        2 * countSat (fun x => (f₀ x && f₁ x) && out x)
  | .or, ws =>
      let f₀ := g (ws 0).castSucc
      let f₁ := g (ws 1).castSucc
      countSat (fun x => out x && f₀ x) = countSat f₀ ∧
      countSat (fun x => out x && f₁ x) = countSat f₁ ∧
      countSat out + countSat (fun x => f₀ x && f₁ x) = countSat f₀ + countSat f₁

private theorem countSat_eq_zero_iff {n : ℕ} (f : BitString n → Bool) :
    countSat f = 0 ↔ ∀ x, f x = false := by
  simp only [countSat, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]

private theorem countSat_eq_two_pow_iff {n : ℕ} (f : BitString n → Bool) :
    countSat f = 2 ^ n ↔ ∀ x, f x = true := by
  have hcard : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by simp [BitString]
  rw [countSat, ← hcard]
  constructor
  · intro h x
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
    have hx : x ∈ Finset.univ.filter fun y : BitString n => f y = true := by
      rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.1 hx).2
  · intro h
    have heq : (Finset.univ.filter fun y : BitString n => f y = true) = Finset.univ := by
      ext y; simp [h y]
    rw [heq]

theorem lineWeakAndCountSatCheck_iff {n k : ℕ} (line : Line Boolean.signature n k)
    (g : Wire n (k + 1) → (BitString n → Bool)) :
    lineWeakAndCountSatCheck line g ↔
      ∀ x : BitString n,
        g (.gate (Fin.last k)) x =
          Boolean.interpretation line.op (fun a => g (line.wires a).castSucc x) := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b
    · simpa [lineWeakAndCountSatCheck, Boolean.interpretation] using
        countSat_eq_zero_iff (g (.gate (Fin.last k)))
    · simpa [lineWeakAndCountSatCheck, Boolean.interpretation] using
        countSat_eq_two_pow_iff (g (.gate (Fin.last k)))
  | not =>
    simpa [lineWeakAndCountSatCheck, Boolean.interpretation] using
      (func_eq_not_iff_countSat_complement (g (ws 0).castSucc) (g (.gate (Fin.last k)))).symm
  | and =>
    dsimp only [lineWeakAndCountSatCheck, Boolean.interpretation]
    rw [← equivAND_iff_countSat_eq]
    exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩
  | or =>
    simpa [lineWeakAndCountSatCheck, Boolean.interpretation] using
      (or_gate_iff_weak_and_countSat (g (ws 0).castSucc) (g (ws 1).castSucc)
        (g (.gate (Fin.last k)))).symm

/-- Gate-by-gate weak-`AND` `#SAT` verifier on a straight-line De Morgan `Program`. -/
def programWeakAndCountSatCheck {n : ℕ} :
    ∀ {k : ℕ}, Program Boolean.signature n k → (Wire n k → (BitString n → Bool)) → Prop
  | 0, .empty, g =>
      ∀ i : Fin n,
        countSat (g (.input i)) + countSat (fun x : BitString n => x i) =
          2 * countSat (fun x : BitString n => g (.input i) x && x i)
  | _ + 1, .gate p line, g =>
      programWeakAndCountSatCheck p (fun w => g w.castSucc) ∧ lineWeakAndCountSatCheck line g

/-- **Soundness and completeness of weak-`AND` `#SAT` trace verification on `Program`**:
a candidate wire-function table `g` passes `programWeakAndCountSatCheck p g` if and only if
`g w x = p.trace Boolean.interpretation x w` for every wire `w` and input `x`. -/
theorem programWeakAndCountSatCheck_iff_trace_eq {n k : ℕ} (p : Program Boolean.signature n k)
    (g : Wire n k → (BitString n → Bool)) :
    programWeakAndCountSatCheck p g ↔
      ∀ (w : Wire n k) (x : BitString n), g w x = p.trace Boolean.interpretation x w := by
  induction p with
  | empty =>
    simp only [programWeakAndCountSatCheck]
    constructor
    · intro h w x
      cases w with
      | input i => exact (func_eq_iff_countSat_linear_eq _ _).2 (h i) x
      | gate j => exact Fin.elim0 j
    · intro h i
      exact (func_eq_iff_countSat_linear_eq _ _).1 (fun x => h (.input i) x)
  | gate p line ih =>
    simp only [programWeakAndCountSatCheck, ih, lineWeakAndCountSatCheck_iff]
    constructor
    · rintro ⟨hprev, hlast⟩ w x
      cases w with
      | input i =>
        simpa [Program.trace, Program.eval] using hprev (.input i) x
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [hlast x]
          simp only [Program.trace, Wire.elim_gate, Program.eval, Fin.lastCases_last, Line.eval]
          congr 1
          funext a
          exact hprev (line.wires a) x
        · simpa [Program.trace, Program.eval, Fin.lastCases_castSucc] using hprev (.gate j') x
    · intro h
      refine ⟨fun w x => ?_, fun x => ?_⟩
      · have hw := h w.castSucc x
        cases w with
        | input i => simpa [Program.trace, Program.eval] using hw
        | gate j => simpa [Program.trace, Program.eval, Fin.lastCases_castSucc] using hw
      · have hlast := h (.gate (Fin.last _)) x
        simp only [Program.trace, Wire.elim_gate, Program.eval, Fin.lastCases_last,
          Line.eval] at hlast
        rw [hlast]
        congr 1
        funext a
        have ha := h (line.wires a).castSucc x
        cases hw : line.wires a with
        | input i => simpa [hw, Program.trace, Program.eval] using ha.symm
        | gate j => simpa [hw, Program.trace, Program.eval, Fin.lastCases_castSucc] using ha.symm

/-- Weak-`AND` `#SAT` verification predicate for a De Morgan `Circuit`. -/
def circuitWeakAndCountSatCheck {n o : ℕ} (C : Circuit Boolean.signature n o)
    (g : Wire n C.size → (BitString n → Bool)) : Prop :=
  programWeakAndCountSatCheck C.program g

/-- **Circuit-level `#SAT` trace verification**: if `g` passes all weak-`AND` `#SAT` gate checks
for `C`, then `g (C.outputs j)` agrees identically with `C.eval Boolean.interpretation · j`. -/
theorem eval_eq_of_circuitWeakAndCountSatCheck {n o : ℕ} (C : Circuit Boolean.signature n o)
    (g : Wire n C.size → (BitString n → Bool))
    (h : circuitWeakAndCountSatCheck C g) (j : Fin o) (x : BitString n) :
    g (C.outputs j) x = C.eval Boolean.interpretation x j :=
  (programWeakAndCountSatCheck_iff_trace_eq C.program g).1 h (C.outputs j) x

end WeakAndCountSat

/-! ### 5. Mixed-radix `SYM` collapse, `SYM ∘ SYM` rank, bit-slicing, and `#SAT` speedup -/

section SymAndClosureAndRank

/-- Negation of a `SymAnd` circuit without adding any AND gates. -/
@[expose] def symAndNot {ι : Type*} (C : SymAnd ι) : SymAnd ι where
  gates := C.gates
  out z := !C.out z

@[simp] theorem eval_symAndNot {ι : Type*} (C : SymAnd ι) (x : ι → Bool) :
    (symAndNot C).eval x = !C.eval x := rfl

@[simp] theorem size_symAndNot {ι : Type*} (C : SymAnd ι) :
    (symAndNot C).size = C.size := rfl

@[simp] theorem fanIn_symAndNot {ι : Type*} (C : SymAnd ι) :
    (symAndNot C).fanIn = C.fanIn := rfl

/-- **Exact binary Boolean closure of `SYM ∘ AND` via mixed-radix weight packing**:
given `C₁, C₂ : SymAnd ι` and any binary connective `op : Bool → Bool → Bool`, weighting the AND
gates of `C₂` by multiplicity `C₁.size + 1` packs `(C₁.count x, C₂.count x)` injectively into a
single satisfied-AND count `z = C₁.count x + (C₁.size + 1) * C₂.count x`, recovered by
`(z % (C₁.size + 1), z / (C₁.size + 1))`. -/
@[expose] def symAndZipWith {ι : Type*} (op : Bool → Bool → Bool) (C₁ C₂ : SymAnd ι) :
    SymAnd ι where
  gates := C₁.gates + (C₁.size + 1) • C₂.gates
  out z := op (C₁.out (z % (C₁.size + 1))) (C₂.out (z / (C₁.size + 1)))

private theorem countP_nsmul {α : Type*} (p : α → Prop) [DecidablePred p] (k : ℕ)
    (s : Multiset α) : (k • s).countP p = k * s.countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Multiset.countP_add, ih, Nat.succ_mul]

theorem count_symAndZipWith {ι : Type*} (op : Bool → Bool → Bool) (C₁ C₂ : SymAnd ι)
    (x : ι → Bool) :
    (symAndZipWith op C₁ C₂).count x = C₁.count x + (C₁.size + 1) * C₂.count x := by
  simp only [SymAnd.count, symAndZipWith, Multiset.countP_add, countP_nsmul]

theorem eval_symAndZipWith {ι : Type*} (op : Bool → Bool → Bool) (C₁ C₂ : SymAnd ι)
    (x : ι → Bool) :
    (symAndZipWith op C₁ C₂).eval x = op (C₁.eval x) (C₂.eval x) := by
  have hlt : C₁.count x < C₁.size + 1 := Nat.lt_succ_of_le (C₁.count_le_size x)
  have hpos : 0 < C₁.size + 1 := Nat.succ_pos _
  rw [SymAnd.eval, count_symAndZipWith]
  simp only [symAndZipWith, SymAnd.eval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem size_symAndZipWith {ι : Type*} (op : Bool → Bool → Bool) (C₁ C₂ : SymAnd ι) :
    (symAndZipWith op C₁ C₂).size = C₁.size + (C₁.size + 1) * C₂.size := by
  simp [SymAnd.size, symAndZipWith]

theorem fanIn_symAndZipWith_le {ι : Type*} (op : Bool → Bool → Bool) (C₁ C₂ : SymAnd ι) :
    (symAndZipWith op C₁ C₂).fanIn ≤ max C₁.fanIn C₂.fanIn := by
  rw [SymAnd.fanIn_le_iff]
  intro S hS
  simp only [symAndZipWith, Multiset.mem_add, Multiset.mem_nsmul] at hS
  rcases hS with h1 | ⟨_, h2⟩
  · exact (C₁.card_le_fanIn h1).trans (le_max_left _ _)
  · exact (C₂.card_le_fanIn h2).trans (le_max_right _ _)

/-- Binary conjunction of two `SymAnd` circuits as a single `SymAnd` circuit. -/
@[expose] def symAndAnd {ι : Type*} (C₁ C₂ : SymAnd ι) : SymAnd ι :=
  symAndZipWith (· && ·) C₁ C₂

/-- Binary disjunction of two `SymAnd` circuits as a single `SymAnd` circuit. -/
@[expose] def symAndOr {ι : Type*} (C₁ C₂ : SymAnd ι) : SymAnd ι :=
  symAndZipWith (· || ·) C₁ C₂

/-- Binary exclusive-or of two `SymAnd` circuits as a single `SymAnd` circuit. -/
@[expose] def symAndXor {ι : Type*} (C₁ C₂ : SymAnd ι) : SymAnd ι :=
  symAndZipWith xor C₁ C₂

@[simp] theorem eval_symAndAnd {ι : Type*} (C₁ C₂ : SymAnd ι) (x : ι → Bool) :
    (symAndAnd C₁ C₂).eval x = (C₁.eval x && C₂.eval x) :=
  eval_symAndZipWith _ C₁ C₂ x

@[simp] theorem eval_symAndOr {ι : Type*} (C₁ C₂ : SymAnd ι) (x : ι → Bool) :
    (symAndOr C₁ C₂).eval x = (C₁.eval x || C₂.eval x) :=
  eval_symAndZipWith _ C₁ C₂ x

@[simp] theorem eval_symAndXor {ι : Type*} (C₁ C₂ : SymAnd ι) (x : ι → Bool) :
    (symAndXor C₁ C₂).eval x = xor (C₁.eval x) (C₂.eval x) :=
  eval_symAndZipWith _ C₁ C₂ x

/-! #### Multi-way mixed-radix collapse `AND_t ∘ SYM = SYM` -/

/-- A weighted symmetric gate with `m` Boolean input functions and nonnegative integer weights. -/
structure WeightedSymGate (n : ℕ) where
  /-- Number of input wires. -/
  numInputs : ℕ
  /-- Nonnegative integer wire weights. -/
  weights : Fin numInputs → ℕ
  /-- Boolean functions feeding each input wire. -/
  inputs : Fin numInputs → (BitString n → Bool)
  /-- Symmetric lookup table applied to the weighted sum of true inputs. -/
  symTable : ℕ → Bool

/-- Weighted sum of satisfied inputs of a `WeightedSymGate`. -/
@[expose] def WeightedSymGate.weightedSum {n : ℕ} (G : WeightedSymGate n) (x : BitString n) : ℕ :=
  ∑ i : Fin G.numInputs, if G.inputs i x = true then G.weights i else 0

/-- Output of a `WeightedSymGate` on input `x`. -/
@[expose] def WeightedSymGate.eval {n : ℕ} (G : WeightedSymGate n) (x : BitString n) : Bool :=
  G.symTable (G.weightedSum x)

/-- Total weight of a `WeightedSymGate`. -/
@[expose] def WeightedSymGate.totalWeight {n : ℕ} (G : WeightedSymGate n) : ℕ :=
  ∑ i : Fin G.numInputs, G.weights i

theorem WeightedSymGate.weightedSum_le_totalWeight {n : ℕ} (G : WeightedSymGate n)
    (x : BitString n) : G.weightedSum x ≤ G.totalWeight :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- Base-`B` mixed-radix packing of a tuple `d : Fin t → ℕ`. -/
@[expose] def mixedRadixVal (B : ℕ) {t : ℕ} (d : Fin t → ℕ) : ℕ :=
  ∑ j : Fin t, d j * B ^ j.val

/-- Extract digit `j` in base `B` from a packed integer `v`. -/
@[expose] def extractRadixDigit (B j v : ℕ) : ℕ :=
  (v / B ^ j) % B

theorem mixedRadixVal_lt {B t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, d j < B) :
    mixedRadixVal B d < B ^ t := by
  induction t with
  | zero => simp [mixedRadixVal]
  | succ t ih =>
    rw [mixedRadixVal, Fin.sum_univ_castSucc]
    have hprev : mixedRadixVal B (fun j : Fin t => d j.castSucc) < B ^ t :=
      ih (fun j => d j.castSucc) (fun j => hd j.castSucc)
    have hlast : d (Fin.last t) ≤ B - 1 := Nat.le_sub_one_of_lt (hd (Fin.last t))
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero (by intro h; have := hd (Fin.last t); omega)
    have hmul : (B - 1) * B ^ t + B ^ t = B ^ (t + 1) := by
      rw [pow_succ']
      cases B with
      | zero => omega
      | succ B' => simp [Nat.succ_mul]
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    have hle : d (Fin.last t) * B ^ t ≤ (B - 1) * B ^ t := Nat.mul_le_mul_right _ hlast
    change mixedRadixVal B (fun j : Fin t => d j.castSucc) + d (Fin.last t) * B ^ t < B ^ (t + 1)
    omega

theorem extractRadixDigit_mixedRadixVal {B t : ℕ} (d : Fin t → ℕ) (hd : ∀ j, d j < B)
    (j : Fin t) :
    extractRadixDigit B j.val (mixedRadixVal B d) = d j := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd (Fin.last t))
    have hprev_lt : mixedRadixVal B (fun i : Fin t => d i.castSucc) < B ^ t :=
      mixedRadixVal_lt (fun i : Fin t => d i.castSucc) (fun i => hd i.castSucc)
    have hdecomp : mixedRadixVal B d =
        mixedRadixVal B (fun i : Fin t => d i.castSucc) + d (Fin.last t) * B ^ t := by
      rw [mixedRadixVal, Fin.sum_univ_castSucc]
      rfl
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [extractRadixDigit, Fin.val_last, hdecomp]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hBpos), Nat.div_eq_of_lt hprev_lt, Nat.zero_add,
        Nat.mod_eq_of_lt (hd (Fin.last t))]
    · simp only [extractRadixDigit, Fin.val_castSucc, hdecomp]
      have hsub : t = j'.val + (t - j'.val) := by omega
      have hpos : 0 < t - j'.val := by omega
      have hpow : B ^ t = B ^ j'.val * B ^ (t - j'.val) := by rw [← pow_add, ← hsub]
      rw [hpow, ← mul_assoc, mul_comm (d (Fin.last t)), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.pow_pos hBpos)]
      have hB_dvd : B ∣ B ^ (t - j'.val) := dvd_pow_self B hpos.ne'
      obtain ⟨q, hq⟩ := hB_dvd
      rw [hq, ← mul_assoc, mul_comm (d (Fin.last t)) B, mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun i => d i.castSucc) (fun i => hd i.castSucc) j'

/-- Collapse a `t`-way conjunction of `WeightedSymGate`s, each of total weight `< B`, into a single
`WeightedSymGate` by scaling gate `j`'s weights by `B ^ j`. -/
def collapseAndWeightedSym {n t : ℕ} (B : ℕ) (Gs : Fin t → WeightedSymGate n) :
    WeightedSymGate n where
  numInputs := ∑ j : Fin t, (Gs j).numInputs
  weights idx :=
    let p := (finSigmaFinEquiv (n := fun j : Fin t => (Gs j).numInputs)).symm idx
    (Gs p.1).weights p.2 * B ^ p.1.val
  inputs idx :=
    let p := (finSigmaFinEquiv (n := fun j : Fin t => (Gs j).numInputs)).symm idx
    (Gs p.1).inputs p.2
  symTable v := decide (∀ j : Fin t, (Gs j).symTable (extractRadixDigit B j.val v) = true)

theorem weightedSum_collapseAndWeightedSym {n t : ℕ} (B : ℕ) (Gs : Fin t → WeightedSymGate n)
    (x : BitString n) :
    (collapseAndWeightedSym B Gs).weightedSum x =
      mixedRadixVal B (fun j => (Gs j).weightedSum x) := by
  unfold WeightedSymGate.weightedSum collapseAndWeightedSym mixedRadixVal
  dsimp only
  let e := finSigmaFinEquiv (n := fun j : Fin t => (Gs j).numInputs)
  let f : (Σ j : Fin t, Fin (Gs j).numInputs) → ℕ :=
    fun p => if (Gs p.1).inputs p.2 x = true then (Gs p.1).weights p.2 * B ^ p.1.val else 0
  change (∑ idx, f (e.symm idx)) = _
  rw [Equiv.sum_comp e.symm f, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [f]
  split_ifs <;> simp

/-- **Multi-way `AND_t ∘ SYM = SYM` collapse**: if every gate `Gs j` has total weight strictly less
than `B`, then `collapseAndWeightedSym B Gs` computes the exact conjunction of all `Gs j` with
total weight strictly less than `B ^ t`. -/
theorem eval_collapseAndWeightedSym {n t : ℕ} {B : ℕ} (Gs : Fin t → WeightedSymGate n)
    (hB : ∀ j, (Gs j).totalWeight < B) (x : BitString n) :
    (collapseAndWeightedSym B Gs).eval x = decide (∀ j : Fin t, (Gs j).eval x = true) := by
  have hd : ∀ j, (Gs j).weightedSum x < B := fun j =>
    lt_of_le_of_lt ((Gs j).weightedSum_le_totalWeight x) (hB j)
  rw [WeightedSymGate.eval, weightedSum_collapseAndWeightedSym]
  dsimp only [collapseAndWeightedSym, WeightedSymGate.eval]
  congr 1
  refine propext (forall_congr' fun j => ?_)
  rw [extractRadixDigit_mixedRadixVal _ hd j]

theorem totalWeight_collapseAndWeightedSym_lt {n t : ℕ} {B : ℕ} (Gs : Fin t → WeightedSymGate n)
    (hB : ∀ j, (Gs j).totalWeight < B) :
    (collapseAndWeightedSym B Gs).totalWeight < B ^ t := by
  have heq : (collapseAndWeightedSym B Gs).totalWeight =
      mixedRadixVal B (fun j => (Gs j).totalWeight) := by
    unfold WeightedSymGate.totalWeight collapseAndWeightedSym mixedRadixVal
    dsimp only
    let e := finSigmaFinEquiv (n := fun j : Fin t => (Gs j).numInputs)
    let f : (Σ j : Fin t, Fin (Gs j).numInputs) → ℕ :=
      fun p => (Gs p.1).weights p.2 * B ^ p.1.val
    change (∑ idx, f (e.symm idx)) = _
    rw [Equiv.sum_comp e.symm f, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    exact (Finset.sum_mul _ _ _).symm
  rw [heq]
  exact mixedRadixVal_lt _ hB

/-! #### `SYM ∘ SYM` symmetric rank and `#SAT` bucket / bit-slice decomposition -/

/-- A depth-two `SYM ∘ SYM` circuit with `s` bottom symmetric gates feeding a top symmetric gate. -/
structure SymCompSym (n s : ℕ) where
  /-- Symmetric lookup table for each bottom gate. -/
  bottomTable : Fin s → ℕ → Bool
  /-- Weight-0/1 mask selecting which inputs feed each bottom gate (total fan-in `t` via sum). -/
  bottomMask : Fin s → BitString n → ℕ
  /-- Top symmetric lookup table applied to the count of satisfied bottom gates. -/
  topTable : ℕ → Bool

/-- Evaluate a `SymCompSym` circuit on `x`. -/
@[expose] def SymCompSym.eval {n s : ℕ} (C : SymCompSym n s) (x : BitString n) : Bool :=
  C.topTable ((Finset.univ.filter fun i : Fin s => C.bottomTable i (C.bottomMask i x) = true).card)

/-- A Boolean function `f : BitString n → Bool` has symmetric rank at most `R` if it factors
through a map `φ : BitString n → Fin R`. -/
def HasSymmetricRank {n : ℕ} (R : ℕ) (f : BitString n → Bool) : Prop :=
  ∃ (φ : BitString n → Fin R) (g : Fin R → Bool), ∀ x, f x = g (φ x)

/-- **`#SAT` bucket reduction from bounded symmetric rank**:
if `f` factors through `φ : BitString n → Fin R` via `g`, then `#SAT(f)` is the sum of bucket
cardinalities over accepted buckets `b : Fin R`. -/
theorem countSat_eq_sum_symmetricRank_buckets {n R : ℕ} (f : BitString n → Bool)
    (φ : BitString n → Fin R) (g : Fin R → Bool) (h : ∀ x, f x = g (φ x)) :
    countSat f = ∑ b ∈ Finset.univ.filter (fun b : Fin R => g b = true),
      (Finset.univ.filter fun x : BitString n => φ x = b).card := by
  simp only [countSat]
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨φ x, by rwa [← h x], rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rwa [h x]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)

/-- **`SYM ∘ SYM` symmetric-rank bound for identical bottom masks**:
if every bottom gate reads a shared bounded counter `κ x ≤ t` (for instance, Hamming weight on
`t` shared inputs), then `C.eval` has symmetric rank at most `t + 1`, independent of the top
fan-in `s`. -/
theorem symCompSym_sharedCounter_hasSymmetricRank {n s t : ℕ} (C : SymCompSym n s)
    (κ : BitString n → ℕ) (hκ : ∀ x, κ x ≤ t) (hmask : ∀ i x, C.bottomMask i x = κ x) :
    HasSymmetricRank (t + 1) C.eval := by
  refine ⟨fun x => ⟨κ x, Nat.lt_succ_of_le (hκ x)⟩,
    fun b => C.topTable ((Finset.univ.filter fun i : Fin s => C.bottomTable i b.val = true).card),
    fun x => ?_⟩
  simp only [SymCompSym.eval, hmask]

/-- **Binary digit reconstruction**: every natural number `m < 2 ^ B` equals
`∑ b : Fin B, 2 ^ b.val * (m.testBit b.val).toNat`. -/
theorem nat_eq_sum_two_pow_testBit {B m : ℕ} (hm : m < 2 ^ B) :
    m = ∑ b : Fin B, 2 ^ b.val * (m.testBit b.val).toNat := by
  induction B generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [Nat.lt_one_iff.1 hm]
  | succ B ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ B := by
      rw [pow_succ'] at hm
      omega
    have hrec := ih hdiv
    have hstep : ∑ i : Fin B, 2 ^ (i.val + 1) * (m.testBit (i.val + 1)).toNat =
        2 * ∑ i : Fin B, 2 ^ i.val * ((m / 2).testBit i.val).toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', mul_assoc, Nat.testBit_div_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hstep, ← hrec]
    have hbit0 : (m.testBit 0).toNat = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hbit0]
    omega

/-- **`#SAT` bit-slicing over a split `BitString (k + m)`**:
splitting inputs into a `k`-bit prefix and an `m`-bit suffix decomposes `#SAT(f)` into a binary
weighted sum over `m + 1` bit-slice predicates on `BitString k`, reducing `#SAT` to evaluating
`m + 1` Boolean functions on `2 ^ k` inputs. -/
theorem countSat_split_eq_sum_bitSlices {k m : ℕ} (f : BitString (k + m) → Bool) :
    countSat f =
      ∑ b : Fin (m + 1), 2 ^ b.val *
        (Finset.univ.filter fun u : BitString k =>
          (countSat (fun v : BitString m => f (Fin.append u v))).testBit b.val = true).card := by
  let subCount : BitString k → ℕ := fun u => countSat (fun v : BitString m => f (Fin.append u v))
  have hsub_lt (u : BitString k) : subCount u < 2 ^ (m + 1) := by
    have hle : subCount u ≤ (Finset.univ : Finset (BitString m)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : (Finset.univ : Finset (BitString m)).card = 2 ^ m := by simp [BitString]
    have hlt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
    omega
  have hsplit : countSat f = ∑ u : BitString k, subCount u := by
    simp only [countSat, subCount, Finset.card_filter]
    rw [← Fintype.sum_prod_type']
    let e : BitString k × BitString m ≃ BitString (k + m) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun x => (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd k j))
        left_inv := fun ⟨u, v⟩ => by
          ext i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        right_inv := fun x => by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    exact (Equiv.sum_comp e fun x => if f x = true then 1 else 0).symm
  rw [hsplit]
  calc ∑ u : BitString k, subCount u
      = ∑ u : BitString k, ∑ b : Fin (m + 1), 2 ^ b.val * ((subCount u).testBit b.val).toNat :=
        Finset.sum_congr rfl fun u _ => nat_eq_sum_two_pow_testBit (hsub_lt u)
    _ = ∑ b : Fin (m + 1), ∑ u : BitString k, 2 ^ b.val * ((subCount u).testBit b.val).toNat :=
        Finset.sum_comm
    _ = ∑ b : Fin (m + 1), 2 ^ b.val *
          (Finset.univ.filter fun u : BitString k => (subCount u).testBit b.val = true).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, Finset.card_filter]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        cases (subCount u).testBit b.val <;> simp

/-! #### Quantitative and asymptotic subexponential `#SAT` speedup over `2 ^ n` -/

/-- Number of subsets of `Fin m` of cardinality at most `D` is bounded by `(m + 1) ^ D`. -/
theorem card_lowDegSubsets_le_pow (m D : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ D).card ≤ (m + 1) ^ D := by
  let enc : Finset (Fin m) → (Fin D → Option (Fin m)) := fun S =>
    let l := S.toList
    fun j => l[j.val]?
  have hinj : Set.InjOn enc (Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ D) := by
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have hlen1 : S₁.toList.length ≤ D := by simpa [Finset.length_toList] using hS₁
    have hlen2 : S₂.toList.length ≤ D := by simpa [Finset.length_toList] using hS₂
    have hlist : S₁.toList = S₂.toList := by
      refine List.ext_getElem? fun i => ?_
      by_cases hi : i < D
      · exact congrFun heq ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    ext x
    rw [← Finset.mem_toList, hlist, Finset.mem_toList]
  have hcard := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_option, Fintype.card_fin] using hcard

/-- Operation count model for split-variable fast zeta `#SAT` evaluation:
fix `k` variables directly (`2 ^ k` prefixes), evaluate a degree-`≤ D` multilinear polynomial over
the remaining `m = n - k` variables via fast zeta transform in `m * 2 ^ m` steps plus
`(n + 1) ^ D` monomial setup cost, repeated across `k + 1` bit slices. -/
@[expose] def sharpSATEvalOps (n k D : ℕ) : ℕ :=
  (k + 1) * ((n - k) * 2 ^ (n - k) + (n + 1) ^ D)

/-- **Quantitative subexponential `#SAT` saving**:
if `(k + 1) * (n - k) * 2 ^ (k / 2) ≤ 2 ^ k` and `(k + 1) * (n + 1) ^ D * 2 ^ (k / 2) ≤ 2 ^ n`,
then `sharpSATEvalOps n k D * 2 ^ (k / 2) ≤ 2 * 2 ^ n`, i.e., a speedup factor of at least
`2 ^ (k / 2 - 1)` over exhaustive `2 ^ n` evaluation. -/
theorem sharpSATEvalOps_saving {n k D : ℕ} (hk : k ≤ n)
    (h1 : (k + 1) * (n - k) * 2 ^ (k / 2) ≤ 2 ^ k)
    (h2 : (k + 1) * (n + 1) ^ D * 2 ^ (k / 2) ≤ 2 ^ n) :
    sharpSATEvalOps n k D * 2 ^ (k / 2) ≤ 2 * 2 ^ n := by
  have hmul : (k + 1) * (n - k) * 2 ^ (n - k) * 2 ^ (k / 2) ≤ 2 ^ n := by
    calc (k + 1) * (n - k) * 2 ^ (n - k) * 2 ^ (k / 2)
        = ((k + 1) * (n - k) * 2 ^ (k / 2)) * 2 ^ (n - k) := by ring
      _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (k + (n - k)) := (pow_add 2 k (n - k)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_of_le hk]
  dsimp only [sharpSATEvalOps]
  nlinarith

/-- **Asymptotic subexponential `#SAT` speedup**:
for every constant polylogarithmic degree exponent `c` and root parameter `r ≥ 2`, choosing
`k = Nat.nthRoot r n` yields
`sharpSATEvalOps n k ((Nat.log 2 (n + 2) + 1) ^ c) * 2 ^ (k / 2) ≤ 2 * 2 ^ n`
for all sufficiently large `n`. -/
theorem asymptotic_subexp_sharp_sat_saving (c : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop,
      sharpSATEvalOps n (Nat.nthRoot r n) ((Nat.log 2 (n + 2) + 1) ^ c) *
        2 ^ (Nat.nthRoot r n / 2) ≤ 2 * 2 ^ n := by
  have hr_pos : 0 < r := by omega
  have hinv_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hr_pos)
  have hinv_lt1 : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < r))
  have hlog1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 1
    (K := 16) (by norm_num) hinv_pos
  have hlogD := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 (c + 1)
    (K := 4) (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hroot_lt := eventually_mul_rpow_le_rpow' hinv_lt1 (4 : ℝ)
  have hbig : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) ^ ((r : ℝ)⁻¹) :=
    ((tendsto_rpow_atTop hinv_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  filter_upwards [hlog1, hlogD, hroot_lt, hbig, eventually_ge_atTop 16] with n hl1 hlD hrlt h16 hn16
  rw [pow_one] at hl1
  rw [Real.rpow_one] at hlD hrlt
  set k := Nat.nthRoot r n
  set D := (Nat.log 2 (n + 2) + 1) ^ c
  have hk_le_n : k ≤ n :=
    (Nat.le_self_pow hr_pos.ne' _).trans
      (Nat.pow_nthRoot_le (n := r) (a := n) (Or.inl hr_pos.ne'))
  have hk_ge : (n : ℝ) ^ ((r : ℝ)⁻¹) - 1 ≤ (k : ℝ) := by
    linarith [rpow_le_nthRoot_add_one hr_pos n]
  have hk_le_rpow : (k : ℝ) ≤ (n : ℝ) ^ ((r : ℝ)⁻¹) := nthRoot_le_rpow_real' hr_pos n
  have hL := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hlog_le : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
  have hk_plus1_le : k + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
  have hnk_le : n - k ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
  have hhalf : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
    have hcast : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.mul_div_le k 2
    linarith
  have h1 : (k + 1) * (n - k) * 2 ^ (k / 2) ≤ 2 ^ k := by
    have hprod : (k + 1) * (n - k) * 2 ^ (k / 2) ≤
        2 ^ (2 * (Nat.log 2 (n + 2) + 1) + k / 2) := by
      have hsq : (k + 1) * (n - k) ≤ 2 ^ (2 * (Nat.log 2 (n + 2) + 1)) := by
        rw [two_mul, pow_add]
        exact Nat.mul_le_mul hk_plus1_le hnk_le
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hsq
    refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
    have hR : ((2 * (Nat.log 2 (n + 2) + 1) + k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      push_cast at hl1 ⊢
      linarith
    exact_mod_cast hR
  have h2 : (k + 1) * (n + 1) ^ D * 2 ^ (k / 2) ≤ 2 ^ n := by
    have hpowD : (n + 1) ^ D ≤ 2 ^ (D * (Nat.log 2 (n + 2) + 1)) := by
      calc (n + 1) ^ D ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ D := Nat.pow_le_pow_left hlog_le D
        _ = 2 ^ (D * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
    have hprod : (k + 1) * (n + 1) ^ D * 2 ^ (k / 2) ≤
        2 ^ ((Nat.log 2 (n + 2) + 1) + D * (Nat.log 2 (n + 2) + 1) + k / 2) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk_plus1_le hpowD)
    refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
    have hDmul : D * (Nat.log 2 (n + 2) + 1) = (Nat.log 2 (n + 2) + 1) ^ (c + 1) := by
      dsimp only [D]; rw [pow_succ]
    rw [hDmul]
    have hL1 : Nat.log 2 (n + 2) + 1 ≤ (Nat.log 2 (n + 2) + 1) ^ (c + 1) := by
      calc Nat.log 2 (n + 2) + 1 = (Nat.log 2 (n + 2) + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.log 2 (n + 2) + 1) ^ (c + 1) :=
            Nat.pow_le_pow_right (by have := two_le_log_add_two_succ n; omega) (Nat.succ_pos c)
    have hR : (((Nat.log 2 (n + 2) + 1) + (Nat.log 2 (n + 2) + 1) ^ (c + 1) + k / 2 : ℕ) : ℝ) ≤
        (n : ℝ) := by
      have hL1R : ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤
          (((Nat.log 2 (n + 2) + 1) ^ (c + 1) : ℕ) : ℝ) := by exact_mod_cast hL1
      push_cast at hlD hL1R ⊢
      linarith
    exact_mod_cast hR
  exact sharpSATEvalOps_saving hk_le_n h1 h2

end SymAndClosureAndRank

/-! ### 6. Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete witness for `symAndAnd`: the conjunction of two single-variable `SymAnd.slot`
circuits on `BitString 2` computes `x 0 && x 1` with size `3` and fan-in `1`. -/
theorem symAndAnd_concrete_witness :
    (∀ x : BitString 2,
      (symAndAnd (SymAnd.slot (0 : Fin 2)) (SymAnd.slot (1 : Fin 2))).eval x = (x 0 && x 1)) ∧
    (symAndAnd (SymAnd.slot (0 : Fin 2)) (SymAnd.slot (1 : Fin 2))).size = 3 ∧
    (symAndAnd (SymAnd.slot (0 : Fin 2)) (SymAnd.slot (1 : Fin 2))).fanIn ≤ 1 := by
  refine ⟨fun x => by simp, ?_, ?_⟩
  · simp [symAndAnd, size_symAndZipWith]
  · exact (fanIn_symAndZipWith_le _ _ _).trans (by simp)

/-- Concrete two-input De Morgan AND circuit on `Cslib.Circuits.Circuit Boolean.signature`. -/
@[expose] def concreteAndCircuit : Circuit Boolean.signature 2 1 :=
  Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and fun a => a

/-- Concrete witness for `circuitWeakAndCountSatCheck`: the true wire trace of
`concreteAndCircuit` passes the weak-`AND` `#SAT` verifier and recovers `x 0 && x 1`. -/
theorem circuitWeakAndCountSatCheck_concrete_witness :
    let g : Wire 2 concreteAndCircuit.size → (BitString 2 → Bool) :=
      fun w x => concreteAndCircuit.program.trace Boolean.interpretation x w
    circuitWeakAndCountSatCheck concreteAndCircuit g ∧
    ∀ x : BitString 2, g (concreteAndCircuit.outputs 0) x = (x 0 && x 1) := by
  refine ⟨(programWeakAndCountSatCheck_iff_trace_eq _ _).2 fun _ _ => rfl, fun x => ?_⟩
  change concreteAndCircuit.eval Boolean.interpretation x 0 = (x 0 && x 1)
  simp [concreteAndCircuit, Circuit.eval_oneGate, Boolean.interpretation]

/-- Concrete witness for `normalizeExtCircuit`: a 5-input `MOD_2` gate repeating input `0` five
times normalizes to a bounded-fan-in `MOD_2` gate with identical `MOD_2` evaluation and bounded
code length. -/
@[expose] def redundantMod2Circuit : Circuit Unbounded.extSignature 1 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.gate 5) fun _ => 0

theorem normalizeExtCircuit_concrete_witness :
    (∀ x : BitString 1,
      (normalizeExtCircuit 2 redundantMod2Circuit).eval
        (Unbounded.extInterpretation (modGate 2)) x =
      redundantMod2Circuit.eval (Unbounded.extInterpretation (modGate 2)) x) ∧
    (normalizeExtCircuit 2 redundantMod2Circuit).FanInAtMost 5 ∧
    (Circuit.encCode Unbounded.encExtOp (normalizeExtCircuit 2 redundantMod2Circuit).code).length ≤
      4320 := by
  refine ⟨eval_normalizeExtCircuit 2 redundantMod2Circuit,
    fanInAtMost_normalizeExtCircuit (by decide : 0 < 2) redundantMod2Circuit, ?_⟩
  refine (length_encCode_normalizeExtCircuit_le (by decide : 0 < 2) redundantMod2Circuit).trans ?_
  simp only [redundantMod2Circuit, Circuit.size_oneGate]
  decide

/-- Concrete quantitative speedup witness at `n = 128`, `k = 24`, `D = 2`:
`sharpSATEvalOps 128 24 2 * 4096 ≤ 2 * 2 ^ 128`. -/
theorem sharpSATEvalOps_saving_concrete_128 :
    sharpSATEvalOps 128 24 2 * 2 ^ (24 / 2) ≤ 2 * 2 ^ 128 :=
  sharpSATEvalOps_saving (by decide) (by decide) (by decide)

/-- Concrete complexity-class and circuit-class inclusion witnesses. -/
theorem parity_mem_QuasiPolyACC0 : Language.ofSlices parity ∈ QuasiPolyACC0 :=
  ACC0_subset_QuasiPolyACC0 parity_mem_ACC0

theorem nqp_and_quasipolyACC0_witnesses :
    (NP encBits ⊆ NQP encBits) ∧
    (NQP encBits ⊂ NEXP encBits) ∧
    (ACC0 ⊆ QuasiPolyACC0) ∧
    (Language.ofSlices parity ∈ QuasiPolyACC0) :=
  ⟨NP_subset_NQP, NQP_ssubset_NEXP, ACC0_subset_QuasiPolyACC0, parity_mem_QuasiPolyACC0⟩

end ConcreteWitnesses

end Cslib.Complexity.AlgorithmsToLowerBounds
