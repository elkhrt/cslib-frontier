module

public import CslibFrontier.Computability.Circuit.Boolean.LogSpaceUniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `NC^2` Simulation of `NL` and `L`

This module proves the constructive logspace-uniform `NC^2` inclusions:

* `NL_subset_LogSpaceUniformNC2`: every problem in `Cslib.Complexity.NL enc` is decided by a
  logspace-uniform fan-in-2 De Morgan circuit family of depth `O((log₂ n + 1) ^ 2)` and polynomial
  size, constructed from `Turing.MultiTapeNTM.ConfigurationGraph` and fan-in-2 reverse-heap
  repeated Boolean matrix squaring.
* `L_subset_LogSpaceUniformNC2`: every deterministic logspace decision problem
  (`ComputableInLogSpace f enc encBool`) lies in `LogSpaceUniformNC 2`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Turing.MultiTapeNTM.ConfigurationGraph

/-! ### `NL ⊆ LogSpaceUniformNC 2` via `ConfigurationGraph` + Fan-In-2 Repeated Squaring -/

section NLParams

/-- Number of vertices `N(n) = (n + 2) ^ E` of the compact configuration graph for an NTM with
space constant `c`. -/
private def nlN (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  vertexBound (k := k) (radix (radixExponent State c) n)

/-- Tree height `d(n) = ⌈log₂ N(n)⌉` for the configuration graph at input length `n`. -/
private def nlD (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  Nat.clog 2 (nlN k State c n)

/-- Padded power of two `P(n) = 2 ^ d(n)`. -/
private def nlP (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  2 ^ nlD k State c n

/-- Gate count of a single reverse-heap OR-tree block `2 * P(n) - 1`. -/
private def nlT (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  2 * nlP k State c n - 1

/-- Gate count of one matrix-squaring round `N(n) ^ 2 * T(n)`. -/
private def nlRoundSize (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  nlN k State c n * nlN k State c n * nlT k State c n

/-- Total gate count of the logspace-uniform `NC^2` reachability circuit at input length `n`. -/
private def nlNumGates (k : ℕ) (State : Type) [Fintype State] (c n : ℕ) : ℕ :=
  nlN k State c n * nlN k State c n +
    nlD k State c n * nlRoundSize k State c n + nlT k State c n

/-- Output wire of the NL reachability circuit at input length `n` (final OR-tree root). -/
private def nlOutputAt (k : ℕ) (State : Type) [Fintype State] (c : ℕ) (p : ℕ × ℕ) : ℕ :=
  let n := p.1
  let N := nlN k State c n
  let d := nlD k State c n
  let P := nlP k State c n
  let R := nlRoundSize k State c n
  n + N * N + d * R + (2 * P - 2)

end NLParams

section NLToNC2

variable {k : ℕ} {State : Type} [Fintype State]

private theorem nlN_ge_two (c n : ℕ) : 2 ≤ nlN k State c n := by
  rw [nlN, vertexBound_eq_pow]
  have hD : 1 ≤ radixExponent State c := by simp [radixExponent]
  have hR : 1 ≤ Fintype.card (Register k) := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hE : 1 ≤ radixExponent State c * Fintype.card (Register k) := Nat.mul_pos hD hR
  calc 2 ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (pow_one _).symm
    _ ≤ (n + 2) ^ (radixExponent State c * Fintype.card (Register k)) :=
        Nat.pow_le_pow_right (by omega) hE

private theorem nlN_mono (c : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nlN k State c n₁ ≤ nlN k State c n₂ := by
  rw [nlN, nlN, vertexBound_eq_pow, vertexBound_eq_pow]
  exact Nat.pow_le_pow_left (by omega) _

private theorem nlD_pos (c n : ℕ) : 1 ≤ nlD k State c n := by
  have h2 := nlN_ge_two (k := k) (State := State) c n
  by_contra h0
  have hd0 : nlD k State c n = 0 := by omega
  rw [nlD] at hd0
  have hle : nlN k State c n ≤ 2 ^ 0 := hd0 ▸ Nat.le_pow_clog one_lt_two _
  omega

private theorem nlN_le_nlP (c n : ℕ) : nlN k State c n ≤ nlP k State c n :=
  Nat.le_pow_clog one_lt_two _

private theorem nlP_lt_two_mul_nlN (c n : ℕ) : nlP k State c n < 2 * nlN k State c n := by
  have hd : 1 ≤ nlD k State c n := nlD_pos (k := k) (State := State) c n
  have hprev : 2 ^ (nlD k State c n - 1) < nlN k State c n := by
    by_contra hge
    push Not at hge
    have : nlD k State c n ≤ nlD k State c n - 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
    omega
  have hpow : nlP k State c n = 2 * 2 ^ (nlD k State c n - 1) := by
    conv_lhs => rw [nlP, show nlD k State c n = (nlD k State c n - 1) + 1 by omega, pow_succ']
  omega

private theorem nlParam_bounds (c n : ℕ) :
    2 ≤ nlN k State c n ∧ 1 ≤ nlD k State c n ∧ nlN k State c n ≤ nlP k State c n ∧
    2 ≤ nlP k State c n ∧ 0 < nlT k State c n ∧ 0 < nlRoundSize k State c n := by
  have hN2 : 2 ≤ nlN k State c n := nlN_ge_two c n
  have hd1 : 1 ≤ nlD k State c n := nlD_pos (k := k) (State := State) c n
  have hNP : nlN k State c n ≤ nlP k State c n := nlN_le_nlP c n
  have hP2 : 2 ≤ nlP k State c n := le_trans hN2 hNP
  have hTpos : 0 < nlT k State c n := by dsimp only [nlT]; omega
  have hRpos : 0 < nlRoundSize k State c n :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hTpos
  exact ⟨hN2, hd1, hNP, hP2, hTpos, hRpos⟩

private theorem nlNumGates_mono (c : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nlNumGates k State c n₁ ≤ nlNumGates k State c n₂ := by
  have hN : nlN k State c n₁ ≤ nlN k State c n₂ := nlN_mono c h
  have hD : nlD k State c n₁ ≤ nlD k State c n₂ := Nat.clog_mono_right 2 hN
  have hP : nlP k State c n₁ ≤ nlP k State c n₂ := Nat.pow_le_pow_right (by omega) hD
  have hT : nlT k State c n₁ ≤ nlT k State c n₂ := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hP) 1
  have hR : nlRoundSize k State c n₁ ≤ nlRoundSize k State c n₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul hN hN) hT
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hN hN) (Nat.mul_le_mul hD hR)) hT

/-- Stage-0 Boolean gate selector from `(decide (u = v), eF, eT, q)`. -/
private def nlStage0Op (eqUV eF eT : Bool) (q : ℕ) : Boolean.Op × List ℕ :=
  if eqUV || (eF && eT) then (.const true, [])
  else if !eF && !eT then (.const false, [])
  else if eT then (.or, [q, q])
  else (.not, [q])

/-- Stage-0 (adjacency matrix) gate helper for `nlGateAt`. -/
private noncomputable def nlStage0Gate (ntm : MultiTapeNTM k Bool State) (B n u v : ℕ) :
    Boolean.Op × List ℕ :=
  let q := queryIndex (k := k) B u
  let eF := edgeWithSymbol ntm B n u v (if q < n then some false else none)
  let eT := edgeWithSymbol ntm B n u v (if q < n then some true else none)
  nlStage0Op (decide (u = v)) eF eT q

/-- Arithmetic helper: `a < A` and `b < B` imply `a * B + b < A * B`. -/
private theorem mul_add_lt_of_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B :=
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

/-- Arithmetic helper: `x < A * B` implies `x / B < A`. -/
private theorem div_lt_of_lt_mul' {x A B : ℕ} (h : x < A * B) : x / B < A :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- Gate evaluation helpers avoiding dependent `Fin (Arity _)` motive mismatches. -/
private theorem eval_gate_const {g : Boolean.Op × List ℕ} {b : Bool} (h : g = (.const b, []))
    (f : ℕ → Bool) :
    Boolean.interpretation g.1 (fun a ↦ g.2[a.val]?.elim false f) = b := by
  cases h; rfl

private theorem eval_gate_not {g : Boolean.Op × List ℕ} {w : ℕ} (h : g = (.not, [w]))
    (f : ℕ → Bool) :
    Boolean.interpretation g.1 (fun a ↦ g.2[a.val]?.elim false f) = !f w := by
  cases h; rfl

private theorem eval_gate_and {g : Boolean.Op × List ℕ} {w₁ w₂ : ℕ} (h : g = (.and, [w₁, w₂]))
    (f : ℕ → Bool) :
    Boolean.interpretation g.1 (fun a ↦ g.2[a.val]?.elim false f) = (f w₁ && f w₂) := by
  cases h; rfl

private theorem eval_gate_or {g : Boolean.Op × List ℕ} {w₁ w₂ : ℕ} (h : g = (.or, [w₁, w₂]))
    (f : ℕ → Bool) :
    Boolean.interpretation g.1 (fun a ↦ g.2[a.val]?.elim false f) = (f w₁ || f w₂) := by
  cases h; rfl

/-- Stage-1 (matrix squaring) gate helper for `nlGateAt`. -/
private def nlStage1Gate (n N P T R r idx loc : ℕ) : Boolean.Op × List ℕ :=
  let i := idx / N
  let j := idx % N
  let blockBase := n + N * N + r * R + idx * T
  if loc < N then
    let w1 := if r = 0 then n + i * N + loc
      else n + N * N + (r - 1) * R + (i * N + loc) * T + (2 * P - 2)
    let w2 := if r = 0 then n + loc * N + j
      else n + N * N + (r - 1) * R + (loc * N + j) * T + (2 * P - 2)
    (.and, [w1, w2])
  else if loc < P then (.const false, [])
  else
    let u := 2 * P - 1 - loc
    (.or, [blockBase + heapChildOffset P (2 * u),
      blockBase + heapChildOffset P (2 * u + 1)])

/-- Stage-2 (accepting OR-tree) gate helper for `nlGateAt`. -/
private noncomputable def nlStage2Gate (ntm : MultiTapeNTM k Bool State)
    (B n N d P T R loc : ℕ) : Boolean.Op × List ℕ :=
  let finalBase := n + N * N + d * R
  if loc < N then
    if bad (k := k) (State := State) B n loc then
      let s0 := startID ntm B
      let w := n + N * N + (d - 1) * R + (s0 * N + loc) * T + (2 * P - 2)
      (.or, [w, w])
    else (.const false, [])
  else if loc < P then (.const false, [])
  else
    let u := 2 * P - 1 - loc
    (.or, [finalBase + heapChildOffset P (2 * u),
      finalBase + heapChildOffset P (2 * u + 1)])

/-- Gate specification for the fan-in-2 De Morgan configuration-graph reachability circuit. -/
private noncomputable def nlGateAt (ntm : MultiTapeNTM k Bool State) (c : ℕ) (p : ℕ × ℕ) :
    Boolean.Op × List ℕ :=
  let n := p.1
  let g := p.2
  let B := radix (radixExponent State c) n
  let N := nlN k State c n
  let d := nlD k State c n
  let P := nlP k State c n
  let T := nlT k State c n
  let R := nlRoundSize k State c n
  if g < N * N then
    nlStage0Gate ntm B n (g / N) (g % N)
  else if g < N * N + d * R then
    let g1 := g - N * N
    let r := g1 / R
    let rem := g1 % R
    nlStage1Gate n N P T R r (rem / T) (rem % T)
  else
    nlStage2Gate ntm B n N d P T R (g - (N * N + d * R))

private theorem startID_lt_nlN (ntm : MultiTapeNTM k Bool State) (c n : ℕ) :
    startID ntm (radix (radixExponent State c) n) < nlN k State c n := by
  have hB := card_succ_lt_radix (State := State) c n
  have hBpos : 0 < radix (radixExponent State c) n := by omega
  refine Cslib.Radix.pack_lt hBpos fun i ↦ ?_
  cases i with
  | inputPos =>
    dsimp only
    have hcard : 1 ≤ Fintype.card (Option State) := Fintype.card_pos
    omega
  | control =>
    dsimp only
    rw [stateCode]
    have hlt := (Fintype.equivFin (Option State) (some ntm.q₀)).isLt
    omega
  | output | head _ | left _ | right _ => exact hBpos

private theorem nlGateAt_stage0 (ntm : MultiTapeNTM k Bool State) (c n g : ℕ)
    (h1 : g < nlN k State c n * nlN k State c n) :
    nlGateAt ntm c (n, g) =
      nlStage0Gate ntm (radix (radixExponent State c) n) n
        (g / nlN k State c n) (g % nlN k State c n) := by
  unfold nlGateAt; simp only [h1, ↓reduceIte]

private theorem nlGateAt_stage1 (ntm : MultiTapeNTM k Bool State) (c n g : ℕ)
    (h1 : ¬(g < nlN k State c n * nlN k State c n))
    (h2 : g < nlN k State c n * nlN k State c n + nlD k State c n * nlRoundSize k State c n) :
    nlGateAt ntm c (n, g) =
      let g1 := g - nlN k State c n * nlN k State c n
      let rem := g1 % nlRoundSize k State c n
      nlStage1Gate n (nlN k State c n) (nlP k State c n) (nlT k State c n)
        (nlRoundSize k State c n) (g1 / nlRoundSize k State c n)
        (rem / nlT k State c n) (rem % nlT k State c n) := by
  unfold nlGateAt; simp only [h1, h2, ↓reduceIte]

private theorem nlGateAt_stage2 (ntm : MultiTapeNTM k Bool State) (c n g : ℕ)
    (h1 : ¬(g < nlN k State c n * nlN k State c n))
    (h2 : ¬(g < nlN k State c n * nlN k State c n + nlD k State c n * nlRoundSize k State c n)) :
    nlGateAt ntm c (n, g) =
      nlStage2Gate ntm (radix (radixExponent State c) n) n
        (nlN k State c n) (nlD k State c n) (nlP k State c n) (nlT k State c n)
        (nlRoundSize k State c n)
        (g - (nlN k State c n * nlN k State c n + nlD k State c n * nlRoundSize k State c n)) := by
  unfold nlGateAt; simp only [h1, h2, ↓reduceIte]

/-- Well-formedness of every gate of `nlGateAt`. -/
private theorem nlGateAt_wf (ntm : MultiTapeNTM k Bool State) (c n g : ℕ)
    (hg : g < nlNumGates k State c n) :
    (nlGateAt ntm c (n, g)).2.length = Boolean.signature.Arity (nlGateAt ntm c (n, g)).1 ∧
      ∀ w ∈ (nlGateAt ntm c (n, g)).2, w < n + g := by
  set B := radix (radixExponent State c) n
  set N := nlN k State c n
  set d := nlD k State c n
  set P := nlP k State c n
  obtain ⟨hN2, hd1, hNP, hP2, hTpos, hRpos⟩ := nlParam_bounds (k := k) (State := State) c n
  set T := nlT k State c n
  set R := nlRoundSize k State c n
  have hT_eq : T = 2 * P - 1 := rfl
  have hR_eq : R = N * N * T := rfl
  by_cases h1 : g < N * N
  · have hg_eq : nlGateAt ntm c (n, g) = nlStage0Gate ntm B n (g / N) (g % N) :=
      nlGateAt_stage0 ntm c n g h1
    rw [hg_eq]; unfold nlStage0Gate; dsimp only
    set q := queryIndex (k := k) B (g / N)
    set eF := edgeWithSymbol ntm B n (g / N) (g % N) (if q < n then some false else none)
    set eT := edgeWithSymbol ntm B n (g / N) (g % N) (if q < n then some true else none)
    have hqn_of_ne : eF ≠ eT → q < n := fun hne ↦ by
      by_contra hge
      exact hne (by simp only [eF, eT, hge, ↓reduceIte])
    generalize h_eq : decide (g / N = g % N) = bEq
    generalize h_eF : eF = bF
    generalize h_eT : eT = bT
    rw [h_eF, h_eT] at hqn_of_ne
    cases bEq <;> cases bF <;> cases bT
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · have hqn : q < n := hqn_of_ne Bool.false_ne_true
      refine ⟨rfl, fun w hw ↦ ?_⟩
      simp [nlStage0Op] at hw
      omega
    · have hqn : q < n := hqn_of_ne (fun h ↦ Bool.false_ne_true h.symm)
      refine ⟨rfl, fun w hw ↦ ?_⟩
      simp [nlStage0Op] at hw
      omega
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  · by_cases h2 : g < N * N + d * R
    · set g1 := g - N * N
      set r := g1 / R
      set rem := g1 % R
      set idx := rem / T
      set loc := rem % T
      set i := idx / N
      set j := idx % N
      have hg_eq : nlGateAt ntm c (n, g) = nlStage1Gate n N P T R r idx loc :=
        nlGateAt_stage1 ntm c n g h1 h2
      rw [hg_eq]; unfold nlStage1Gate; dsimp only
      have hg_decomp : g = N * N + r * R + idx * T + loc := by
        have hm1 : r * R + rem = g1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod g1 R
        have hm2 : idx * T + loc = rem := by rw [Nat.mul_comm]; exact Nat.div_add_mod rem T
        omega
      by_cases h5 : loc < N
      · simp only [h5, ↓reduceIte]
        have hrem_lt : rem < R := Nat.mod_lt _ hRpos
        have hidx_lt : idx < N * N := div_lt_of_lt_mul' (hR_eq ▸ hrem_lt)
        have hi_lt : i < N := div_lt_of_lt_mul' hidx_lt
        have hj_lt : j < N := Nat.mod_lt _ (by omega)
        refine ⟨rfl, fun w hw ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte] at hw
          rcases hw with rfl | rfl
          · have hlt : idx / N * N + loc < N * N := mul_add_lt_of_lt hi_lt h5; omega
          · have hlt : loc * N + idx % N < N * N := mul_add_lt_of_lt h5 hj_lt; omega
        · simp only [hr0, ↓reduceIte] at hw
          have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hmul2 : (r - 1) * R + R = r * R := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hr_pos)]
          rcases hw with rfl | rfl
          · have hlt1 : (idx / N * N + loc) * T + (2 * P - 2) < R :=
              hR_eq.symm ▸ mul_add_lt_of_lt (mul_add_lt_of_lt hi_lt h5) (by omega)
            omega
          · have hlt1 : (loc * N + idx % N) * T + (2 * P - 2) < R :=
              hR_eq.symm ▸ mul_add_lt_of_lt (mul_add_lt_of_lt h5 hj_lt) (by omega)
            omega
      · simp only [h5, ↓reduceIte]
        by_cases h6 : loc < P
        · simp only [h6, ↓reduceIte]; exact ⟨rfl, fun _ hw ↦ by cases hw⟩
        · simp only [h6, ↓reduceIte]
          have hloc_ge : P ≤ loc := by omega
          have hloc_lt : loc < 2 * P - 1 := hT_eq ▸ Nat.mod_lt rem hTpos
          have hch := heapChildOffset_lt hloc_ge hloc_lt
          refine ⟨rfl, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
    · set loc := g - (N * N + d * R)
      have hg_eq : nlGateAt ntm c (n, g) = nlStage2Gate ntm B n N d P T R loc :=
        nlGateAt_stage2 ntm c n g h1 h2
      rw [hg_eq]; unfold nlStage2Gate; dsimp only
      by_cases h7 : loc < N
      · simp only [h7, ↓reduceIte]
        by_cases h8 : bad (k := k) (State := State) B n loc = true
        · simp only [h8, ↓reduceIte]
          have hs0 : startID ntm B < N := startID_lt_nlN ntm c n
          have hlt1 : (startID ntm B * N + loc) * T + (2 * P - 2) < R :=
            hR_eq.symm ▸ mul_add_lt_of_lt (mul_add_lt_of_lt hs0 h7) (by omega)
          have hmul2 : (d - 1) * R + R = d * R := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hd1)]
          refine ⟨rfl, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
        · simp only [h8]; exact ⟨rfl, fun _ hw ↦ by cases hw⟩
      · simp only [h7, ↓reduceIte]
        by_cases h9 : loc < P
        · simp only [h9, ↓reduceIte]; exact ⟨rfl, fun _ hw ↦ by cases hw⟩
        · simp only [h9, ↓reduceIte]
          have hloc_ge : P ≤ loc := by omega
          have hloc_lt : loc < 2 * P - 1 := by
            have hnum : nlNumGates k State c n = N * N + d * R + T := rfl
            omega
          have hch := heapChildOffset_lt hloc_ge hloc_lt
          refine ⟨rfl, fun w hw ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega

/-- Polynomial bound on `nlNumGates`. -/
private theorem nlNumGates_poly (c : ℕ) :
    ∃ e : ℕ, ∀ n, nlNumGates k State c n ≤ (n + 2) ^ e := by
  set E := radixExponent State c * Fintype.card (Register k)
  refine ⟨4 * E + 5, fun n ↦ ?_⟩
  have hN_eq : nlN k State c n = (n + 2) ^ E := vertexBound_eq_pow _ _
  have hN2 : 2 ≤ nlN k State c n := nlN_ge_two c n
  have hP_lt : nlP k State c n < 2 * nlN k State c n := nlP_lt_two_mul_nlN c n
  have hD_le : nlD k State c n ≤ nlN k State c n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hT_le : nlT k State c n ≤ 4 * nlN k State c n := by
    change 2 * nlP k State c n - 1 ≤ 4 * nlN k State c n
    omega
  have hR_le : nlRoundSize k State c n ≤ 4 * nlN k State c n ^ 3 := by
    change nlN k State c n * nlN k State c n * nlT k State c n ≤ _
    nlinarith
  have hsum : nlNumGates k State c n ≤ 10 * nlN k State c n ^ 4 := by
    change nlN k State c n * nlN k State c n +
      nlD k State c n * nlRoundSize k State c n + nlT k State c n ≤ _
    have h1 : nlD k State c n * nlRoundSize k State c n ≤ 4 * nlN k State c n ^ 4 := by
      calc nlD k State c n * nlRoundSize k State c n
          ≤ nlN k State c n * (4 * nlN k State c n ^ 3) := Nat.mul_le_mul hD_le hR_le
        _ = 4 * nlN k State c n ^ 4 := by ring
    have hN4 : nlN k State c n ≤ nlN k State c n ^ 4 := Nat.le_self_pow (by omega) _
    have hN24 : nlN k State c n * nlN k State c n ≤ nlN k State c n ^ 4 := by
      have : nlN k State c n ^ 2 ≤ nlN k State c n ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simpa [sq] using this
    omega
  calc nlNumGates k State c n
      ≤ 10 * nlN k State c n ^ 4 := hsum
    _ ≤ (n + 2) ^ 5 * ((n + 2) ^ E) ^ 4 := by
        rw [hN_eq]
        apply Nat.mul_le_mul_right
        calc 10 ≤ 2 ^ 5 := by decide
          _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ = (n + 2) ^ (4 * E + 5) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring

/-- Linear binary workspace computability of `nlNumGates`, `nlGateAt`, and `nlOutputAt`. -/
private theorem nlSpec_inSpace (ntm : MultiTapeNTM k Bool State) (c : ℕ) :
    ComputableInSpace (nlNumGates k State c) encNat encNat (fun n ↦ (encNat n).length) ∧
      ComputableInSpace (nlGateAt ntm c) (encPair encNat encNat) Boolean.encGate
        (fun p ↦ (encPair encNat encNat p).length) ∧
      ComputableInSpace (nlOutputAt k State c) (encPair encNat encNat) encNat
        (fun p ↦ (encPair encNat encNat p).length) := by
  have helper {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {nf : α → ℕ}
      (hn : ComputableInSpace nf encIn encNat Bs) :
      ComputableInSpace (fun x ↦ radix (radixExponent State c) (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlN k State c (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlD k State c (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlP k State c (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlT k State c (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlRoundSize k State c (nf x)) encIn encNat Bs ∧
      ComputableInSpace (fun x ↦ nlNumGates k State c (nf x)) encIn encNat Bs := by
    have hB : ComputableInSpace (fun x ↦ radix (radixExponent State c) (nf x)) encIn encNat Bs :=
      radix_budget (radixExponent State c) hn
    have hN : ComputableInSpace (fun x ↦ nlN k State c (nf x)) encIn encNat Bs :=
      vertexBound_budget (k := k) hB
    have hD : ComputableInSpace (fun x ↦ nlD k State c (nf x)) encIn encNat Bs :=
      budget_clog2 hN
    have hP : ComputableInSpace (fun x ↦ nlP k State c (nf x)) encIn encNat Bs :=
      budget_powClog2 hN
    have hT : ComputableInSpace (fun x ↦ nlT k State c (nf x)) encIn encNat Bs :=
      budget_natSub (budget_natMul (budget_const 2) hP) (budget_const 1)
    have hR : ComputableInSpace (fun x ↦ nlRoundSize k State c (nf x)) encIn encNat Bs :=
      budget_natMul (budget_natMul hN hN) hT
    have hG : ComputableInSpace (fun x ↦ nlNumGates k State c (nf x)) encIn encNat Bs :=
      budget_natAdd (budget_natAdd (budget_natMul hN hN) (budget_natMul hD hR)) hT
    exact ⟨hB, hN, hD, hP, hT, hR, hG⟩
  refine ⟨?_, ?_, ?_⟩
  · have hid : ComputableInSpace (fun n : ℕ ↦ n) encNat encNat fun n ↦ (encNat n).length :=
      ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
    exact (helper hid).2.2.2.2.2.2
  · have hn : ComputableInSpace (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat
        fun p ↦ (encPair encNat encNat p).length :=
      ComputableInSpace.fst encNat encNat
    have hg : ComputableInSpace (fun p : ℕ × ℕ ↦ p.2) (encPair encNat encNat) encNat
        fun p ↦ (encPair encNat encNat p).length :=
      ComputableInSpace.snd encNat encNat
    obtain ⟨hB, hN, hD, hP, hT, hR, -⟩ := helper hn
    have hNN := budget_natMul hN hN
    have hdR := budget_natMul hD hR
    have hNNdR := budget_natAdd hNN hdR
    have h2P2 := budget_natSub (budget_natMul (budget_const 2) hP) (budget_const 2)
    have h2P1 := budget_natSub (budget_natMul (budget_const 2) hP) (budget_const 1)
    -- Stage 0 branch.
    have hu0 := budget_natDiv hg hN
    have hv0 := budget_natMod hg hN
    have hq0 := queryIndex_budget (k := k) hB hu0
    have hsymF := budget_ite (encB := encOption encBool) (budget_natLt hq0 hn)
      (budget_const (some false)) (budget_const (none : Option Bool))
    have hsymT := budget_ite (encB := encOption encBool) (budget_natLt hq0 hn)
      (budget_const (some true)) (budget_const (none : Option Bool))
    have heF := edgeWithSymbol_budget ntm hB hn hu0 hv0 hsymF
    have heT := edgeWithSymbol_budget ntm hB hn hu0 hv0 hsymT
    have hstage0 := budget_ite (budget_boolOr' (budget_natEq hu0 hv0) (budget_boolAnd' heF heT))
      (budget_gate0 (.const true))
      (budget_ite (budget_boolAnd' (budget_boolNot heF) (budget_boolNot heT))
        (budget_gate0 (.const false))
        (budget_ite heT (budget_gate2 .or hq0 hq0) (budget_gate1 .not hq0)))
    -- Stage 1 branch.
    have hg1 := budget_natSub hg hNN
    have hr := budget_natDiv hg1 hR
    have hrem := budget_natMod hg1 hR
    have hidx := budget_natDiv hrem hT
    have hloc := budget_natMod hrem hT
    have hi := budget_natDiv hidx hN
    have hj := budget_natMod hidx hN
    have hblk := budget_natAdd (budget_natAdd (budget_natAdd hn hNN) (budget_natMul hr hR))
      (budget_natMul hidx hT)
    have hprevBase := budget_natAdd (budget_natAdd hn hNN)
      (budget_natMul (budget_natSub hr (budget_const 1)) hR)
    have hw1 := budget_ite (budget_natIsZero hr)
      (budget_natAdd (budget_natAdd hn (budget_natMul hi hN)) hloc)
      (budget_natAdd (budget_natAdd hprevBase
        (budget_natMul (budget_natAdd (budget_natMul hi hN) hloc) hT)) h2P2)
    have hw2 := budget_ite (budget_natIsZero hr)
      (budget_natAdd (budget_natAdd hn (budget_natMul hloc hN)) hj)
      (budget_natAdd (budget_natAdd hprevBase
        (budget_natMul (budget_natAdd (budget_natMul hloc hN) hj) hT)) h2P2)
    have hu1 := budget_natSub h2P1 hloc
    have hc1L := budget_natAdd hblk (budget_heapChildOffset hP (budget_natMul (budget_const 2) hu1))
    have hc1R := budget_natAdd hblk (budget_heapChildOffset hP
      (budget_natAdd (budget_natMul (budget_const 2) hu1) (budget_const 1)))
    have hstage1 := budget_ite (budget_natLt hloc hN)
      (budget_gate2 .and hw1 hw2)
      (budget_ite (budget_natLt hloc hP)
        (budget_gate0 (.const false))
        (budget_gate2 .or hc1L hc1R))
    -- Stage 2 branch.
    have hloc2 := budget_natSub hg hNNdR
    have hfBase := budget_natAdd (budget_natAdd hn hNN) hdR
    have hs0 := startID_budget ntm hB
    have hwLast := budget_natAdd
      (budget_natAdd (budget_natAdd (budget_natAdd hn hNN)
        (budget_natMul (budget_natSub hD (budget_const 1)) hR))
        (budget_natMul (budget_natAdd (budget_natMul hs0 hN) hloc2) hT))
      h2P2
    have hbad := bad_budget (k := k) (State := State) hB hn hloc2
    have hu2 := budget_natSub h2P1 hloc2
    have hc2L := budget_natAdd hfBase
      (budget_heapChildOffset hP (budget_natMul (budget_const 2) hu2))
    have hc2R := budget_natAdd hfBase (budget_heapChildOffset hP
      (budget_natAdd (budget_natMul (budget_const 2) hu2) (budget_const 1)))
    have hstage2 := budget_ite (budget_natLt hloc2 hN)
      (budget_ite hbad (budget_gate2 .or hwLast hwLast) (budget_gate0 (.const false)))
      (budget_ite (budget_natLt hloc2 hP)
        (budget_gate0 (.const false))
        (budget_gate2 .or hc2L hc2R))
    refine (budget_ite (budget_natLt hg hNN) hstage0
      (budget_ite (budget_natLt hg hNNdR) hstage1 hstage2)).of_enc_eq fun p ↦ ?_
    congr 1
    by_cases h1 : p.2 < nlN k State c p.1 * nlN k State c p.1
    · rw [nlGateAt_stage0 ntm c p.1 p.2 h1]; unfold nlStage0Gate nlStage0Op
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
    · by_cases h2 : p.2 < nlN k State c p.1 * nlN k State c p.1 +
          nlD k State c p.1 * nlRoundSize k State c p.1
      · rw [nlGateAt_stage1 ntm c p.1 p.2 h1 h2]; unfold nlStage1Gate
        simp only [decide_eq_true_eq, h1, h2, ↓reduceIte]
      · rw [nlGateAt_stage2 ntm c p.1 p.2 h1 h2]; unfold nlStage2Gate
        simp only [decide_eq_true_eq, h1, h2, ↓reduceIte]
  · have hn : ComputableInSpace (fun p : ℕ × ℕ ↦ p.1) (encPair encNat encNat) encNat
        fun p ↦ (encPair encNat encNat p).length :=
      ComputableInSpace.fst encNat encNat
    obtain ⟨-, hN, hD, hP, -, hR, -⟩ := helper hn
    exact budget_natAdd (budget_natAdd (budget_natAdd hn (budget_natMul hN hN))
      (budget_natMul hD hR)) (budget_natSub (budget_natMul (budget_const 2) hP) (budget_const 2))

/-- The logspace-uniform `UniformCircuitSpec` deciding acceptance of `ntm` in space
`c * (Nat.log2 n + 1)`. -/
noncomputable def nlCircuitSpec (ntm : MultiTapeNTM k Bool State) (c : ℕ) :
    UniformCircuitSpec where
  numGates := nlNumGates k State c
  gateAt := nlGateAt ntm c
  numOutputs := fun _ ↦ 1
  outputAt := nlOutputAt k State c
  gate_wf := nlGateAt_wf ntm c
  output_wf := fun n _ _ ↦ by
    have hP2 : 2 ≤ nlP k State c n := le_trans (nlN_ge_two c n) (nlN_le_nlP c n)
    change n + nlN k State c n * nlN k State c n + nlD k State c n * nlRoundSize k State c n +
        (2 * nlP k State c n - 2) <
      n + (nlN k State c n * nlN k State c n + nlD k State c n * nlRoundSize k State c n +
        (2 * nlP k State c n - 1))
    omega
  numGates_poly := nlNumGates_poly c
  numOutputs_poly := ⟨0, fun _ ↦ by simp⟩
  numGates_inSpace := (nlSpec_inSpace ntm c).1
  gateAt_inSpace := (nlSpec_inSpace ntm c).2.1
  numOutputs_inSpace := budget_const 1
  outputAt_inSpace := (nlSpec_inSpace ntm c).2.2

/-- Monotonicity of gate count in `(nlCircuitSpec ntm c)`. -/
theorem nlCircuitSpec_numGates_mono (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (nlCircuitSpec ntm c).numGates n₁ ≤ (nlCircuitSpec ntm c).numGates n₂ :=
  nlNumGates_mono c h

/-- Every gate in `(nlCircuitSpec ntm c)` has fan-in at most `2`. -/
theorem nlCircuitSpec_gate_length_le_two (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    (p : ℕ × ℕ) : ((nlCircuitSpec ntm c).gateAt p).2.length ≤ 2 := by
  change (nlGateAt ntm c (p.1, p.2)).2.length ≤ 2
  by_cases h1 : p.2 < nlN k State c p.1 * nlN k State c p.1
  · rw [nlGateAt_stage0 ntm c p.1 p.2 h1]; unfold nlStage0Gate nlStage0Op; dsimp only
    split_ifs <;> simp
  · by_cases h2 : p.2 < nlN k State c p.1 * nlN k State c p.1 +
        nlD k State c p.1 * nlRoundSize k State c p.1
    · rw [nlGateAt_stage1 ntm c p.1 p.2 h1 h2]; unfold nlStage1Gate; dsimp only
      split_ifs <;> simp
    · rw [nlGateAt_stage2 ntm c p.1 p.2 h1 h2]; unfold nlStage2Gate; dsimp only
      split_ifs <;> simp

/-- `(nlCircuitSpec ntm c)` has a single output wire. -/
theorem nlCircuitSpec_numOutputs (ntm : MultiTapeNTM k Bool State) (c n : ℕ) :
    (nlCircuitSpec ntm c).numOutputs n = 1 := by rfl

/-- `(nlCircuitSpec ntm c)` has at least one gate for every input length. -/
theorem nlCircuitSpec_numGates_pos (ntm : MultiTapeNTM k Bool State) (c n : ℕ) :
    0 < (nlCircuitSpec ntm c).numGates n := by
  have hN2 := nlN_ge_two (k := k) (State := State) c n
  change 0 < nlN k State c n * nlN k State c n + _ + _
  nlinarith

/-- Per-wire depth of `(nlCircuitSpec ntm c)` is `O((Nat.log 2 n + 1) ^ 2)` across all wires. -/
theorem nlCircuitSpec_wireDepth_le (ntm : MultiTapeNTM k Bool State) (c : ℕ) :
    ∃ C_d : ℕ, ∀ n i, i < n + (nlCircuitSpec ntm c).numGates n →
      (nlCircuitSpec ntm c).wireDepth n i ≤ C_d * (Nat.log 2 n + 1) ^ 2 := by
  set E := radixExponent State c * Fintype.card (Register k)
  refine ⟨(3 * E + 2) ^ 2 + 2, fun n i hi ↦ ?_⟩
  set N := nlN k State c n
  set d := nlD k State c n
  set P := nlP k State c n
  obtain ⟨hN2, hd1, hNP, hP2, hTpos, hRpos⟩ := nlParam_bounds (k := k) (State := State) c n
  set T := nlT k State c n
  set R := nlRoundSize k State c n
  have hT_eq : T = 2 * P - 1 := rfl
  -- Explicit layer function on all wires `w < n + numGates n`.
  let layer (w : ℕ) : ℕ :=
    if w < n then 0
    else
      let g := w - n
      if g < N * N then 1
      else if g < N * N + d * R then
        let g1 := g - N * N
        let r := g1 / R
        let loc := (g1 % R) % T
        1 + r * (d + 1) + 1 + heapLocDepth d P loc
      else
        let loc := g - (N * N + d * R)
        1 + d * (d + 1) + 1 + heapLocDepth d P loc
  have hD_bound : (nlCircuitSpec ntm c).wireDepth n i ≤ 1 + d * (d + 1) + 1 + d := by
    have hlayer_top : layer i ≤ 1 + d * (d + 1) + 1 + d := by
      rcases lt_or_ge i n with hlt | hge
      · simp only [layer, hlt, ↓reduceIte]; exact Nat.zero_le _
      · set g := i - n
        have hg : g < (nlCircuitSpec ntm c).numGates n := by omega
        have hi_eq : i = n + g := by omega
        rw [hi_eq]
        simp only [layer, show ¬(n + g < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        split_ifs with h1 h2
        · omega
        · have hr_lt : (g - N * N) / R < d := by
            have hg1 : g - N * N < d * R := by omega
            have : (g - N * N) / R * R ≤ g - N * N := Nat.div_mul_le_self _ _
            nlinarith
          have hhd := heapLocDepth_le d P (((g - N * N) % R) % T)
          have hmul : (g - N * N) / R * (d + 1) ≤ d * (d + 1) :=
            Nat.mul_le_mul_right _ hr_lt.le
          omega
        · have hhd := heapLocDepth_le d P (g - (N * N + d * R))
          omega
    refine ((nlCircuitSpec ntm c).wireDepth_le_of_layer n layer
      (fun g _ ↦ by
        simp only [layer, show ¬(n + g < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        split_ifs <;> omega)
      ?_ i hi).trans hlayer_top
    · intro g hg w hw
      have hge_n : ¬(n + g < n) := by omega
      have hR_eq : R = N * N * T := rfl
      change w ∈ (nlGateAt ntm c (n, g)).2 at hw
      by_cases h1 : g < N * N
      · set B := radix (radixExponent State c) n
        have hg_eq : nlGateAt ntm c (n, g) = nlStage0Gate ntm B n (g / N) (g % N) :=
          nlGateAt_stage0 ntm c n g h1
        rw [hg_eq] at hw; unfold nlStage0Gate at hw; dsimp only at hw
        set q := queryIndex (k := k) B (g / N)
        set eF := edgeWithSymbol ntm B n (g / N) (g % N) (if q < n then some false else none)
        set eT := edgeWithSymbol ntm B n (g / N) (g % N) (if q < n then some true else none)
        have hqn_of_ne : eF ≠ eT → q < n := fun hne ↦ by
          by_contra hge
          exact hne (by simp only [eF, eT, hge, ↓reduceIte])
        have hw_lt : w < n := by
          generalize h_eq : decide (g / N = g % N) = bEq at hw
          generalize h_eF : eF = bF at hw hqn_of_ne
          generalize h_eT : eT = bT at hw hqn_of_ne
          cases bEq <;> cases bF <;> cases bT
          · cases hw
          · have hw' : w = q := by simpa [nlStage0Op] using hw
            rw [hw']; exact hqn_of_ne Bool.false_ne_true
          · have hw' : w = q := by simpa [nlStage0Op] using hw
            rw [hw']; exact hqn_of_ne (fun h ↦ Bool.false_ne_true h.symm)
          · cases hw
          · cases hw
          · cases hw
          · cases hw
          · cases hw
        simp only [layer, hw_lt, hge_n, ↓reduceIte, Nat.add_sub_cancel_left, h1]
        omega
      · by_cases h2 : g < N * N + d * R
        · set g1 := g - N * N
          set r := g1 / R
          set rem := g1 % R
          set idx := rem / T
          set loc := rem % T
          set i := idx / N
          set j := idx % N
          have hg_eq : nlGateAt ntm c (n, g) = nlStage1Gate n N P T R r idx loc :=
            nlGateAt_stage1 ntm c n g h1 h2
          rw [hg_eq] at hw; unfold nlStage1Gate at hw; dsimp only at hw
          have hlayer_g : layer (n + g) = 1 + r * (d + 1) + 1 + heapLocDepth d P loc := by
            simp only [layer, hge_n, ↓reduceIte, Nat.add_sub_cancel_left, h1, h2]; rfl
          rw [hlayer_g]
          have hrem_lt : rem < R := Nat.mod_lt _ hRpos
          have hidx_lt : idx < N * N := div_lt_of_lt_mul' (hR_eq ▸ hrem_lt)
          have hr_lt : r < d := div_lt_of_lt_mul' (by omega)
          by_cases h5 : loc < N
          · simp only [h5, ↓reduceIte] at hw
            rw [heapLocDepth_of_lt (lt_of_lt_of_le h5 hNP), Nat.add_zero]
            have hi_lt : i < N := div_lt_of_lt_mul' hidx_lt
            have hj_lt : j < N := Nat.mod_lt _ (by omega)
            have hprev_layer (a b : ℕ) (ha : a < N) (hb : b < N) :
                layer (if r = 0 then n + a * N + b
                  else n + N * N + (r - 1) * R + (a * N + b) * T + (2 * P - 2)) ≤
                  1 + r * (d + 1) := by
              have hab : a * N + b < N * N := mul_add_lt_of_lt ha hb
              by_cases hr0 : r = 0
              · simp only [hr0, ↓reduceIte]
                have hsub : n + a * N + b - n = a * N + b := by omega
                simp only [layer, show ¬(n + a * N + b < n) by omega, ↓reduceIte, hsub, hab]
                omega
              · simp only [hr0, ↓reduceIte]
                have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
                set gp := N * N + (r - 1) * R + (a * N + b) * T + (2 * P - 2)
                have hsub : n + N * N + (r - 1) * R + (a * N + b) * T + (2 * P - 2) - n = gp := by
                  omega
                have hgp1 : ¬(gp < N * N) := by omega
                have hgp_rem_lt : (a * N + b) * T + (2 * P - 2) < R :=
                  hR_eq.symm ▸ mul_add_lt_of_lt hab (by omega)
                have hgp2 : gp < N * N + d * R := by
                  have hm2 : (r - 1) * R + R = r * R := by
                    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hr_pos)]
                  have hm3 : r * R ≤ d * R := Nat.mul_le_mul_right R hr_lt.le
                  omega
                have hgp_sub : gp - N * N = (a * N + b) * T + (2 * P - 2) + R * (r - 1) := by
                  have hrew : gp = N * N + ((a * N + b) * T + (2 * P - 2) + R * (r - 1)) := by
                    dsimp only [gp]; ring
                  rw [hrew, Nat.add_sub_cancel_left]
                have hgp_div : (gp - N * N) / R = r - 1 := by
                  rw [hgp_sub, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hgp_rem_lt,
                    Nat.zero_add]
                have hgp_mod_mod : ((gp - N * N) % R) % T = 2 * P - 2 := by
                  rw [hgp_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgp_rem_lt,
                    show (a * N + b) * T + (2 * P - 2) = (2 * P - 2) + T * (a * N + b) by ring,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 2 * P - 2 < T by omega)]
                simp only [layer,
                  show ¬(n + N * N + (r - 1) * R + (a * N + b) * T + (2 * P - 2) < n) by omega,
                  ↓reduceIte, hsub, hgp1, hgp2, hgp_div, hgp_mod_mod]
                have hhd : heapLocDepth d P (2 * P - 2) ≤ d := heapLocDepth_le d P _
                have hmul : (r - 1) * (d + 1) + (d + 1) = r * (d + 1) := by
                  rw [Nat.sub_mul, one_mul,
                    Nat.sub_add_cancel (Nat.le_mul_of_pos_left (d + 1) hr_pos)]
                omega
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Nat.lt_succ_of_le (hprev_layer i loc hi_lt h5)
            · exact Nat.lt_succ_of_le (hprev_layer loc j h5 hj_lt)
          · simp only [h5, ↓reduceIte] at hw
            by_cases h6 : loc < P
            · simp only [h6, ↓reduceIte] at hw; cases hw
            · simp only [h6, ↓reduceIte] at hw
              have hP_eq : P = 2 ^ d := rfl
              have hloc_ge : P ≤ loc := by omega
              have hloc_lt : loc < 2 * P - 1 := hT_eq ▸ Nat.mod_lt rem hTpos
              have hch_lt := heapChildOffset_lt hloc_ge hloc_lt
              have hch_d := heapLocDepth_children_lt (hP_eq ▸ hloc_ge) (hP_eq ▸ hloc_lt)
              rw [← hP_eq] at hch_d
              have hch_layer (cOff : ℕ) (hc : cOff < loc) :
                  layer (n + N * N + r * R + idx * T + cOff) =
                    1 + r * (d + 1) + 1 + heapLocDepth d P cOff := by
                have hcT : cOff < T := lt_trans hc (by omega)
                set gc := N * N + r * R + idx * T + cOff
                have hsub : n + N * N + r * R + idx * T + cOff - n = gc := by omega
                have h1c : ¬(gc < N * N) := by omega
                have hidxT_lt : idx * T + cOff < R :=
                  hR_eq.symm ▸ mul_add_lt_of_lt hidx_lt hcT
                have h2c : gc < N * N + d * R := by
                  have hm2 : r * R + R ≤ d * R := by
                    rw [← Nat.succ_mul]
                    exact Nat.mul_le_mul_right R hr_lt
                  omega
                have hgc_sub : gc - N * N = idx * T + cOff + R * r := by
                  have hrew : gc = N * N + (idx * T + cOff + R * r) := by dsimp only [gc]; ring
                  rw [hrew, Nat.add_sub_cancel_left]
                have hdiv : (gc - N * N) / R = r := by
                  rw [hgc_sub, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hidxT_lt,
                    Nat.zero_add]
                have hmod : ((gc - N * N) % R) % T = cOff := by
                  rw [hgc_sub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidxT_lt,
                    show idx * T + cOff = cOff + T * idx by ring,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcT]
                simp only [layer,
                  show ¬(n + N * N + r * R + idx * T + cOff < n) by omega,
                  ↓reduceIte, hsub, h1c, h2c, hdiv, hmod]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · rw [hch_layer _ hch_lt.1]; omega
              · rw [hch_layer _ hch_lt.2]; omega
        · set B := radix (radixExponent State c) n
          set loc := g - (N * N + d * R)
          have hg_eq : nlGateAt ntm c (n, g) = nlStage2Gate ntm B n N d P T R loc :=
            nlGateAt_stage2 ntm c n g h1 h2
          rw [hg_eq] at hw; unfold nlStage2Gate at hw; dsimp only at hw
          have hlayer_g : layer (n + g) = 1 + d * (d + 1) + 1 + heapLocDepth d P loc := by
            simp only [layer, hge_n, ↓reduceIte, Nat.add_sub_cancel_left, h1, h2]; rfl
          rw [hlayer_g]
          by_cases h7 : loc < N
          · simp only [h7, ↓reduceIte] at hw
            by_cases h8 : bad (k := k) (State := State) B n loc = true
            · simp only [h8, ↓reduceIte] at hw
              rw [heapLocDepth_of_lt (lt_of_lt_of_le h7 hNP), Nat.add_zero]
              set s0 := startID ntm B
              have hs0 : s0 < N := startID_lt_nlN ntm c n
              have hab : s0 * N + loc < N * N := mul_add_lt_of_lt hs0 h7
              set gp := N * N + (d - 1) * R + (s0 * N + loc) * T + (2 * P - 2)
              have hsub : n + N * N + (d - 1) * R + (s0 * N + loc) * T + (2 * P - 2) - n = gp := by
                omega
              have hgp1 : ¬(gp < N * N) := by omega
              have hgp_rem_lt : (s0 * N + loc) * T + (2 * P - 2) < R :=
                hR_eq.symm ▸ mul_add_lt_of_lt hab (by omega)
              have hgp2 : gp < N * N + d * R := by
                have hm2 : (d - 1) * R + R = d * R := by
                  rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hd1)]
                omega
              have hgp_sub : gp - N * N = (s0 * N + loc) * T + (2 * P - 2) + R * (d - 1) := by
                have hrew : gp = N * N + ((s0 * N + loc) * T + (2 * P - 2) + R * (d - 1)) := by
                  dsimp only [gp]; ring
                rw [hrew, Nat.add_sub_cancel_left]
              have hgp_div : (gp - N * N) / R = d - 1 := by
                rw [hgp_sub, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hgp_rem_lt,
                  Nat.zero_add]
              have hgp_layer :
                  layer (n + N * N + (d - 1) * R + (s0 * N + loc) * T + (2 * P - 2)) ≤
                    1 + d * (d + 1) := by
                simp only [layer,
                  show ¬(n + N * N + (d - 1) * R + (s0 * N + loc) * T + (2 * P - 2) < n) by omega,
                  ↓reduceIte, hsub, hgp1, hgp2, hgp_div]
                have hhd := heapLocDepth_le d P (((gp - N * N) % R) % T)
                have hmul : (d - 1) * (d + 1) + (d + 1) = d * (d + 1) := by
                  rw [Nat.sub_mul, one_mul,
                    Nat.sub_add_cancel (Nat.le_mul_of_pos_left (d + 1) hd1)]
                omega
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl <;> exact Nat.lt_succ_of_le hgp_layer
            · simp only [h8] at hw; cases hw
          · simp only [h7, ↓reduceIte] at hw
            by_cases h9 : loc < P
            · simp only [h9, ↓reduceIte] at hw; cases hw
            · simp only [h9, ↓reduceIte] at hw
              have hP_eq : P = 2 ^ d := rfl
              have hloc_ge : P ≤ loc := by omega
              have hloc_lt : loc < 2 * P - 1 := by
                have hnum : (nlCircuitSpec ntm c).numGates n = N * N + d * R + T := rfl
                omega
              have hch_lt := heapChildOffset_lt hloc_ge hloc_lt
              have hch_d := heapLocDepth_children_lt (hP_eq ▸ hloc_ge) (hP_eq ▸ hloc_lt)
              rw [← hP_eq] at hch_d
              have hch_layer (cOff : ℕ) :
                  layer (n + N * N + d * R + cOff) =
                    1 + d * (d + 1) + 1 + heapLocDepth d P cOff := by
                have hsub : n + N * N + d * R + cOff - n = N * N + d * R + cOff := by omega
                simp only [layer, show ¬(n + N * N + d * R + cOff < n) by omega, ↓reduceIte, hsub,
                  show ¬(N * N + d * R + cOff < N * N) by omega,
                  show ¬(N * N + d * R + cOff < N * N + d * R) by omega, Nat.add_sub_cancel_left]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · rw [hch_layer _]; omega
              · rw [hch_layer _]; omega
  -- Bound `d = Nat.clog 2 ((n + 2) ^ E) ≤ 3 * E * (Nat.log 2 n + 1)`.
  have hd_le : d ≤ 3 * E * (Nat.log 2 n + 1) := by
    have hn2_le : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']
      omega
    have hN_le : N ≤ 2 ^ (E * (Nat.log 2 n + 2)) := by
      calc N = (n + 2) ^ E := by
            change vertexBound (k := k) (radix (radixExponent State c) n) = _
            rw [vertexBound_eq_pow]
        _ ≤ (2 ^ (Nat.log 2 n + 2)) ^ E := Nat.pow_le_pow_left hn2_le E
        _ = 2 ^ (E * (Nat.log 2 n + 2)) := by rw [← pow_mul, mul_comm]
    have hcl : d ≤ E * (Nat.log 2 n + 2) := (Nat.clog_le_iff_le_pow one_lt_two).mpr hN_le
    nlinarith
  calc (nlCircuitSpec ntm c).wireDepth n i
      ≤ 1 + d * (d + 1) + 1 + d := hD_bound
    _ = (d + 1) ^ 2 + 1 := by ring
    _ ≤ ((3 * E + 2) * (Nat.log 2 n + 1)) ^ 2 + (Nat.log 2 n + 1) ^ 2 := by
        have h1 : d + 1 ≤ (3 * E + 2) * (Nat.log 2 n + 1) := by nlinarith
        have h2 : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        exact Nat.add_le_add (Nat.pow_le_pow_left h1 2) h2
    _ ≤ ((3 * E + 2) ^ 2 + 2) * (Nat.log 2 n + 1) ^ 2 := by
        rw [Nat.mul_pow]
        nlinarith [Nat.one_le_pow 2 (Nat.log 2 n + 1) (by omega)]

/-- Depth of `(nlCircuitSpec ntm c).circuit n` is `O((Nat.log 2 n + 1) ^ 2)`. -/
theorem nlCircuitSpec_depth_le (ntm : MultiTapeNTM k Bool State) (c : ℕ) :
    ∃ C_d : ℕ, ∀ n, ((nlCircuitSpec ntm c).circuit n).depth ≤ C_d * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨C_d, hCd⟩ := nlCircuitSpec_wireDepth_le ntm c
  refine ⟨C_d, fun n ↦ (nlCircuitSpec ntm c).depth_circuit_le_of_layer n
    (C_d * (Nat.log 2 n + 1) ^ 2) ((nlCircuitSpec ntm c).wireDepth n)
    (fun w hw ↦ (nlCircuitSpec ntm c).wireDepth_lt_input n hw)
    (fun g hg ↦ (nlCircuitSpec ntm c).one_le_wireDepth_gate n hg)
    (fun g hg w hw ↦ (nlCircuitSpec ntm c).wireDepth_lt_of_mem_gate n hg hw)
    (fun g hg ↦ hCd n (n + g) (by omega))⟩

/-- Exact semantic evaluation of `(nlCircuitSpec ntm c).circuit n` on `x : BitString n`:
output `0` is `true` iff some accepting (`bad`) vertex is reachable from `startID` in the
configuration graph on `List.ofFn x`. -/
theorem nlCircuitSpec_eval_iff (ntm : MultiTapeNTM k Bool State) (c n : ℕ)
    (x : BitString n) :
    (((nlCircuitSpec ntm c).circuit n).eval Boolean.interpretation x)
        ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩ = true ↔
      ∃ u < vertexBound (k := k) (radix (radixExponent State c) n),
        Relation.ReflTransGen
          (Edge ntm (radix (radixExponent State c) n) (List.ofFn x))
          (startID ntm (radix (radixExponent State c) n)) u ∧
        bad (k := k) (State := State) (radix (radixExponent State c) n) n u = true := by
  set B := radix (radixExponent State c) n
  set N := nlN k State c n
  set d := nlD k State c n
  set P := nlP k State c n
  set T := nlT k State c n
  set R := nlRoundSize k State c n
  set w := List.ofFn x
  have hwlen : w.length = n := List.length_ofFn
  obtain ⟨hN2, hd1, hNP, hP2, hTpos, hRpos⟩ := nlParam_bounds (k := k) (State := State) c n
  have hT_eq : T = 2 * P - 1 := rfl
  set tr := evalCode Boolean.interpretation false w ((nlCircuitSpec ntm c).gatesList n)
  let val (idx : ℕ) : Bool := tr.getD idx false
  have hval_in (i : ℕ) (hi : i < n) : val i = x ⟨i, hi⟩ := by
    dsimp only [val, tr]
    rw [getD_evalCode_of_lt _ _ _ _ (by simp [w, hi])]
    simp [w, List.getD_eq_getElem?_getD, hi]
  -- Define the reflexive edge relation on `Fin N`.
  let rel : Fin N → Fin N → Prop := fun u v ↦ u = v ∨ Edge ntm B w u.val v.val
  have hrel_refl : ∀ u : Fin N, rel u u := fun _ ↦ Or.inl rfl
  -- Stage 0 semantics: wire `n + u * N + v` computes `rel u v`.
  have hstage0 (u v : Fin N) : val (n + (u.val * N + v.val)) = true ↔ rel u v := by
    have hu1 : u.val + 1 ≤ N := u.isLt
    have hg_lt : u.val * N + v.val < N * N := by nlinarith [v.isLt]
    have hg_all : u.val * N + v.val < (nlCircuitSpec ntm c).numGates n := by
      change _ < N * N + d * R + T; omega
    have hgate := (nlCircuitSpec ntm c).getD_evalCode_gate n x hg_all
    change val (n + (u.val * N + v.val)) = _ at hgate
    have hdiv : (u.val * N + v.val) / N = u.val := by
      rw [show u.val * N + v.val = v.val + N * u.val by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt v.isLt, Nat.zero_add]
    have hmod : (u.val * N + v.val) % N = v.val := by
      rw [show u.val * N + v.val = v.val + N * u.val by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    have hg_eq : (nlCircuitSpec ntm c).gateAt (n, u.val * N + v.val) =
        nlStage0Gate ntm B n u.val v.val := by
      change nlGateAt ntm c (n, u.val * N + v.val) = _
      rw [nlGateAt_stage0 ntm c n (u.val * N + v.val) hg_lt, hdiv, hmod]
    set q := queryIndex (k := k) B u.val
    set eF := edgeWithSymbol ntm B n u.val v.val (if q < n then some false else none)
    set eT := edgeWithSymbol ntm B n u.val v.val (if q < n then some true else none)
    have hedge_iff : Edge ntm B w u.val v.val ↔
        (if h : q < n then (if x ⟨q, h⟩ then eT else eF) else eF) = true := by
      unfold Edge
      rw [hwlen]
      by_cases hqn : q < n
      · simp only [hqn, ↓reduceDIte, eT, eF]
        have hget : w[q]? = some (x ⟨q, hqn⟩) := by simp [w, hqn]
        rw [hget]
        cases x ⟨q, hqn⟩ <;> simp
      · simp only [hqn, ↓reduceDIte, eF]
        have hget : w[q]? = none := by simp [w, Nat.not_lt.mp hqn]
        rw [hget]
        simp
    have hqn_of_ne : eF ≠ eT → q < n := fun hne ↦ by
      by_contra hge
      exact hne (by simp only [eF, eT, hge, ↓reduceIte])
    by_cases huv : u = v
    · have huv_val : u.val = v.val := congrArg Fin.val huv
      have hg_c : (nlCircuitSpec ntm c).gateAt (n, u.val * N + v.val) = (.const true, []) := by
        rw [hg_eq]; unfold nlStage0Gate nlStage0Op; simp [huv_val]
      rw [hgate, eval_gate_const hg_c]
      simp [huv, rel]
    · have huv_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      have hg_op : (nlCircuitSpec ntm c).gateAt (n, u.val * N + v.val) =
          nlStage0Op false eF eT q := by
        rw [hg_eq]; unfold nlStage0Gate; simp only [huv_val, decide_false]; rfl
      generalize heF : eF = bF at hg_op hedge_iff hqn_of_ne
      generalize heT : eT = bT at hg_op hedge_iff hqn_of_ne
      cases bF <;> cases bT
      · rw [hgate, eval_gate_const hg_op]
        simp [rel, huv, hedge_iff]
      · have hqn : q < n := hqn_of_ne Bool.false_ne_true
        rw [hgate, eval_gate_or hg_op, Bool.or_self]
        change val q = true ↔ rel u v
        rw [hval_in q hqn]
        simp [rel, huv, hedge_iff, hqn]
      · have hqn : q < n := hqn_of_ne (fun h ↦ Bool.false_ne_true h.symm)
        rw [hgate, eval_gate_not hg_op]
        change (!val q) = true ↔ rel u v
        rw [hval_in q hqn]
        simp [rel, huv, hedge_iff, hqn]
      · rw [hgate, eval_gate_const hg_op]
        simp [rel, huv, hedge_iff]
  -- Wire of entry `(i, j)` after `r` squaring rounds (`r = 0` is Stage 0).
  let matWire (r : ℕ) (i j : Fin N) : ℕ :=
    if r = 0 then n + i.val * N + j.val
    else n + N * N + (r - 1) * R + (i.val * N + j.val) * T + (2 * P - 2)
  have hR_eq : R = N * N * T := rfl
  have hround (r : ℕ) (hr : r ≤ d) (i j : Fin N) :
      val (matWire r i j) = true ↔ Relation.RelatesInSteps rel i j (2 ^ r) := by
    induction r generalizing i j with
    | zero =>
      dsimp only [matWire]
      simp only [↓reduceIte]
      rw [Nat.add_assoc, hstage0 i j]
      change rel i j ↔ Relation.RelatesInSteps rel i j (0 + 1)
      rw [Relation.RelatesInSteps.succ_iff]
      simp [Relation.RelatesInSteps.zero_iff]
    | succ r ih =>
      have hr_lt : r < d := hr
      dsimp only [matWire]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      set idx := i.val * N + j.val
      have hidx_eq_def : idx = i.val * N + j.val := rfl
      have hidx_lt : idx < N * N := mul_add_lt_of_lt i.isLt j.isLt
      set base := n + N * N + r * R + idx * T
      have hbase_eq : n + N * N + r * R + idx * T + (2 * P - 2) = base + (2 * P - 2) := rfl
      rw [hbase_eq]
      let leaf (loc : ℕ) : Bool :=
        if h : loc < N then val (matWire r i ⟨loc, h⟩) && val (matWire r ⟨loc, h⟩ j) else false
      have hleaf_eq (loc : ℕ) (hlocP : loc < P) : val (base + loc) = leaf loc := by
        set g := N * N + r * R + idx * T + loc
        have hg_lt1 : ¬(g < N * N) := by omega
        have hlocT : loc < T := by omega
        have hidxT_lt : idx * T + loc < R := hR_eq.symm ▸ mul_add_lt_of_lt hidx_lt hlocT
        have hg_lt2 : g < N * N + d * R := by
          have hm2 : r * R + R ≤ d * R := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right R hr_lt
          omega
        have hg_all : g < (nlCircuitSpec ntm c).numGates n := by
          change _ < N * N + d * R + T; omega
        have hgate := (nlCircuitSpec ntm c).getD_evalCode_gate n x hg_all
        have hbase_g : base + loc = n + g := by dsimp only [base, g]; omega
        rw [hbase_g]
        change val (n + g) = _ at hgate
        have hsub_g : g - N * N = idx * T + loc + R * r := by
          have hrew : g = N * N + (idx * T + loc + R * r) := by dsimp only [g]; ring
          rw [hrew, Nat.add_sub_cancel_left]
        have hg1_div : (g - N * N) / R = r := by
          rw [hsub_g, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hidxT_lt, Nat.zero_add]
        have hg1_mod : (g - N * N) % R = idx * T + loc := by
          rw [hsub_g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidxT_lt]
        have hidx_eq : (idx * T + loc) / T = idx := by
          rw [show idx * T + loc = loc + T * idx by ring,
            Nat.add_mul_div_left _ _ hTpos, Nat.div_eq_of_lt hlocT, Nat.zero_add]
        have hloc_eq : (idx * T + loc) % T = loc := by
          rw [show idx * T + loc = loc + T * idx by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlocT]
        have hi_eq : idx / N = i.val := by
          rw [show idx = j.val + N * i.val by rw [hidx_eq_def]; ring,
            Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hj_eq : idx % N = j.val := by
          rw [show idx = j.val + N * i.val by rw [hidx_eq_def]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        have hg_eq : (nlCircuitSpec ntm c).gateAt (n, g) = nlStage1Gate n N P T R r idx loc := by
          change nlGateAt ntm c (n, g) = _
          rw [nlGateAt_stage1 ntm c n g hg_lt1 hg_lt2]
          dsimp only
          rw [hg1_div, hg1_mod, hidx_eq, hloc_eq]
        by_cases hlocN : loc < N
        · have hg_and : (nlCircuitSpec ntm c).gateAt (n, g) =
              (.and, [matWire r i ⟨loc, hlocN⟩, matWire r ⟨loc, hlocN⟩ j]) := by
            rw [hg_eq]; unfold nlStage1Gate; dsimp only
            rw [hi_eq, hj_eq]
            simp only [hlocN, ↓reduceIte, matWire]
          rw [hgate, eval_gate_and hg_and]
          simp only [leaf, hlocN, ↓reduceDIte]
          rfl
        · have hg_c : (nlCircuitSpec ntm c).gateAt (n, g) = (.const false, []) := by
            rw [hg_eq]; unfold nlStage1Gate; simp only [hlocN, hlocP, ↓reduceIte]
          rw [hgate, eval_gate_const hg_c]
          simp only [leaf, hlocN, ↓reduceDIte]
      have hint_eq (loc : ℕ) (hloc_ge : P ≤ loc) (hloc_lt : loc < 2 * P - 1) :
          val (base + loc) =
            (val (base + heapChildOffset P (2 * (2 * P - 1 - loc))) ||
              val (base + heapChildOffset P (2 * (2 * P - 1 - loc) + 1))) := by
        set g := N * N + r * R + idx * T + loc
        have hg_lt1 : ¬(g < N * N) := by omega
        have hlocT : loc < T := hloc_lt
        have hidxT_lt : idx * T + loc < R := hR_eq.symm ▸ mul_add_lt_of_lt hidx_lt hlocT
        have hg_lt2 : g < N * N + d * R := by
          have hm2 : r * R + R ≤ d * R := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right R hr_lt
          omega
        have hg_all : g < (nlCircuitSpec ntm c).numGates n := by
          change _ < N * N + d * R + T; omega
        have hgate := (nlCircuitSpec ntm c).getD_evalCode_gate n x hg_all
        have hbase_g : base + loc = n + g := by dsimp only [base, g]; omega
        rw [hbase_g]
        change val (n + g) = _ at hgate
        have hsub_g : g - N * N = idx * T + loc + R * r := by
          have hrew : g = N * N + (idx * T + loc + R * r) := by dsimp only [g]; ring
          rw [hrew, Nat.add_sub_cancel_left]
        have hg1_div : (g - N * N) / R = r := by
          rw [hsub_g, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hidxT_lt, Nat.zero_add]
        have hg1_mod : (g - N * N) % R = idx * T + loc := by
          rw [hsub_g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidxT_lt]
        have hidx_eq : (idx * T + loc) / T = idx := by
          rw [show idx * T + loc = loc + T * idx by ring,
            Nat.add_mul_div_left _ _ hTpos, Nat.div_eq_of_lt hlocT, Nat.zero_add]
        have hloc_eq : (idx * T + loc) % T = loc := by
          rw [show idx * T + loc = loc + T * idx by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlocT]
        have hg_or : (nlCircuitSpec ntm c).gateAt (n, g) =
            (.or, [base + heapChildOffset P (2 * (2 * P - 1 - loc)),
              base + heapChildOffset P (2 * (2 * P - 1 - loc) + 1)]) := by
          have hg1 : (nlCircuitSpec ntm c).gateAt (n, g) = nlStage1Gate n N P T R r idx loc := by
            change nlGateAt ntm c (n, g) = _
            rw [nlGateAt_stage1 ntm c n g hg_lt1 hg_lt2]
            dsimp only
            rw [hg1_div, hg1_mod, hidx_eq, hloc_eq]
          rw [hg1]; unfold nlStage1Gate; dsimp only
          simp only [show ¬(loc < N) by omega, show ¬(loc < P) by omega, ↓reduceIte]
          rfl
        rw [hgate, eval_gate_or hg_or]
      have hP_eq : P = 2 ^ d := rfl
      rw [show base + (2 * P - 2) = base + (2 * 2 ^ d - 2) from
          congrArg (fun x ↦ base + (2 * x - 2)) hP_eq,
        heapOr_eval hd1 val leaf (hP_eq ▸ hleaf_eq) (hP_eq ▸ hint_eq)]
      rw [pow_succ, Nat.mul_two, Relation.RelatesInSteps.add_iff]
      constructor
      · rintro ⟨loc, -, htrue⟩
        dsimp only [leaf] at htrue
        split_ifs at htrue with hlocN
        rw [Bool.and_eq_true, ih hr_lt.le i ⟨loc, hlocN⟩, ih hr_lt.le ⟨loc, hlocN⟩ j] at htrue
        exact ⟨⟨loc, hlocN⟩, htrue⟩
      · rintro ⟨m, h1, h2⟩
        refine ⟨m.val, lt_of_lt_of_le m.isLt hNP, ?_⟩
        dsimp only [leaf]
        simp only [m.isLt, ↓reduceDIte, Bool.and_eq_true]
        exact ⟨(ih hr_lt.le i m).mpr h1, (ih hr_lt.le m j).mpr h2⟩
  -- Stage 2 semantics: final OR-tree over `u < N` of `val (matWire d startID u) && bad u`.
  rw [(nlCircuitSpec ntm c).eval_circuit_eq n x ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩]
  change val (n + N * N + d * R + (2 * P - 2)) = true ↔ _
  set fBase := n + N * N + d * R
  let fLeaf (loc : ℕ) : Bool :=
    if h : loc < N then
      if bad (k := k) (State := State) B n loc then
        val (matWire d ⟨startID ntm B, startID_lt_nlN ntm c n⟩ ⟨loc, h⟩)
      else false
    else false
  have hfLeaf_eq (loc : ℕ) (hlocP : loc < P) : val (fBase + loc) = fLeaf loc := by
    set g := N * N + d * R + loc
    have hg_lt1 : ¬(g < N * N) := by omega
    have hg_lt2 : ¬(g < N * N + d * R) := by omega
    have hg_all : g < (nlCircuitSpec ntm c).numGates n := by
      change _ < N * N + d * R + T; omega
    have hgate := (nlCircuitSpec ntm c).getD_evalCode_gate n x hg_all
    have hbase_g : fBase + loc = n + g := by dsimp only [fBase, g]; omega
    rw [hbase_g]
    change val (n + g) = _ at hgate
    have hg_eq : (nlCircuitSpec ntm c).gateAt (n, g) = nlStage2Gate ntm B n N d P T R loc := by
      change nlGateAt ntm c (n, g) = _
      rw [nlGateAt_stage2 ntm c n g hg_lt1 hg_lt2, show g - (N * N + d * R) = loc by omega]
    by_cases hlocN : loc < N
    · by_cases hbad : bad (k := k) (State := State) B n loc = true
      · have hg_or : (nlCircuitSpec ntm c).gateAt (n, g) =
            (.or, [matWire d ⟨startID ntm B, startID_lt_nlN ntm c n⟩ ⟨loc, hlocN⟩,
              matWire d ⟨startID ntm B, startID_lt_nlN ntm c n⟩ ⟨loc, hlocN⟩]) := by
          rw [hg_eq]; unfold nlStage2Gate
          simp only [hlocN, hbad, ↓reduceIte, matWire, show d ≠ 0 by omega]
        rw [hgate, eval_gate_or hg_or, Bool.or_self]
        simp only [fLeaf, hlocN, ↓reduceDIte, hbad, ↓reduceIte]
        rfl
      · have hg_c : (nlCircuitSpec ntm c).gateAt (n, g) = (.const false, []) := by
          rw [hg_eq]; unfold nlStage2Gate; simp [hlocN, hbad]
        rw [hgate, eval_gate_const hg_c]
        simp [fLeaf, hlocN, hbad]
    · have hg_c : (nlCircuitSpec ntm c).gateAt (n, g) = (.const false, []) := by
        rw [hg_eq]; unfold nlStage2Gate; simp only [hlocN, hlocP, ↓reduceIte]
      rw [hgate, eval_gate_const hg_c]
      simp only [fLeaf, hlocN, ↓reduceDIte]
  have hfInt_eq (loc : ℕ) (hloc_ge : P ≤ loc) (hloc_lt : loc < 2 * P - 1) :
      val (fBase + loc) =
        (val (fBase + heapChildOffset P (2 * (2 * P - 1 - loc))) ||
          val (fBase + heapChildOffset P (2 * (2 * P - 1 - loc) + 1))) := by
    set g := N * N + d * R + loc
    have hg_lt1 : ¬(g < N * N) := by omega
    have hg_lt2 : ¬(g < N * N + d * R) := by omega
    have hg_all : g < (nlCircuitSpec ntm c).numGates n := by
      change _ < N * N + d * R + T; omega
    have hgate := (nlCircuitSpec ntm c).getD_evalCode_gate n x hg_all
    have hbase_g : fBase + loc = n + g := by dsimp only [fBase, g]; omega
    rw [hbase_g]
    change val (n + g) = _ at hgate
    have hg_or : (nlCircuitSpec ntm c).gateAt (n, g) =
        (.or, [fBase + heapChildOffset P (2 * (2 * P - 1 - loc)),
          fBase + heapChildOffset P (2 * (2 * P - 1 - loc) + 1)]) := by
      have hg2 : (nlCircuitSpec ntm c).gateAt (n, g) = nlStage2Gate ntm B n N d P T R loc := by
        change nlGateAt ntm c (n, g) = _
        rw [nlGateAt_stage2 ntm c n g hg_lt1 hg_lt2, show g - (N * N + d * R) = loc by omega]
      rw [hg2]; unfold nlStage2Gate; dsimp only
      simp only [show ¬(loc < N) by omega, show ¬(loc < P) by omega, ↓reduceIte]
      rfl
    rw [hgate, eval_gate_or hg_or]
  have hP_eq : P = 2 ^ d := rfl
  rw [show fBase + (2 * P - 2) = fBase + (2 * 2 ^ d - 2) from
      congrArg (fun x ↦ fBase + (2 * x - 2)) hP_eq,
    heapOr_eval hd1 val fLeaf (hP_eq ▸ hfLeaf_eq) (hP_eq ▸ hfInt_eq)]
  -- Translate `RelatesInSteps rel startID u (2 ^ d)` to `ReflTransGen (Edge ntm B w) startID u`.
  have hreach_iff (u : Fin N) :
      Relation.RelatesInSteps rel ⟨startID ntm B, startID_lt_nlN ntm c n⟩ u (2 ^ d) ↔
        Relation.ReflTransGen (Edge ntm B w) (startID ntm B) u.val := by
    have : Std.Refl rel := ⟨hrel_refl⟩
    have hstep1 : Relation.RelatesInSteps rel ⟨startID ntm B, startID_lt_nlN ntm c n⟩ u (2 ^ d) ↔
        Relation.ReflTransGen rel ⟨startID ntm B, startID_lt_nlN ntm c n⟩ u := by
      rw [Relation.reflTransGen_iff_relatesWithinSteps (N := 2 ^ d)
        (by rw [Nat.card_fin]; exact le_trans (hP_eq ▸ hNP) (Nat.le_succ _)),
        Relation.relatesWithinSteps_iff_relatesInSteps_reflGen, Relation.reflGen_eq_self]
    rw [hstep1]
    clear hstep1
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with rfl | hedge
        · exact ih
        · exact ih.tail hedge
    · intro h
      have hlift : ∀ a b : ℕ, Relation.ReflTransGen (Edge ntm B w) a b →
          ∀ (ha : a < N), ∃ hb : b < N,
            Relation.ReflTransGen rel ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | refl => intro ha; exact ⟨ha, .refl⟩
        | @tail b c _ hbc ih =>
          intro ha
          obtain ⟨hb, hrel⟩ := ih ha
          have hc : c < N := by
            have hv := hbc
            unfold Edge edgeWithSymbol at hv
            simp only [Bool.and_eq_true, valid, decide_eq_true_eq] at hv
            exact hv.1.2.1.1.1.1
          exact ⟨hc, hrel.tail (Or.inr hbc)⟩
      obtain ⟨_, hrel⟩ := hlift _ _ h (startID_lt_nlN ntm c n)
      exact hrel
  constructor
  · rintro ⟨loc, -, htrue⟩
    dsimp only [fLeaf] at htrue
    split_ifs at htrue with hlocN hbad
    rw [hround d le_rfl, hreach_iff] at htrue
    exact ⟨loc, hlocN, htrue, hbad⟩
  · rintro ⟨u, huN, hreach, hbad⟩
    have huN' : u < N := huN
    refine ⟨u, lt_of_lt_of_le huN' (hP_eq ▸ hNP), ?_⟩
    dsimp only [fLeaf]
    simp only [huN', ↓reduceDIte, hbad, ↓reduceIte]
    rw [hround d le_rfl, hreach_iff]
    exact hreach

/-- **`NL ⊆ LogSpaceUniformNC 2`**: any Boolean function whose acceptance set lies in
`Cslib.Complexity.NL enc` is decided by a logspace-uniform `NC^2` circuit family. -/
theorem NL_subset_LogSpaceUniformNC2 {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : {a | f a = true} ∈ Cslib.Complexity.NL enc) :
    LogSpaceUniformNC 2 f enc := by
  obtain ⟨k, State, hfin, ntm, c, hdec⟩ := hf
  have : Fintype State := Fintype.ofFinite State
  let F := nlCircuitSpec ntm c
  have h1 : ∀ n, F.numOutputs n = 1 := nlCircuitSpec_numOutputs ntm c
  obtain ⟨C_d, hCd⟩ := nlCircuitSpec_depth_le ntm c
  refine LogSpaceUniformNC.of_circuit (F.circuit1 h1) C_d (fun n ↦ (F.circuit n).size)
    F.polynomiallyBounded_size (F.computableInLogSpace_code_circuit1 h1)
    (fun n ↦ ⟨by rw [F.size_circuit1 h1], by rw [F.depth_circuit1 h1]; exact hCd n⟩) fun a ↦ ?_
  rw [F.eval_circuit1 h1]
  have hiff := nlCircuitSpec_eval_iff ntm c (enc a).length (fun i ↦ (enc a)[i.val])
  have hofFn : List.ofFn (fun i : Fin (enc a).length ↦ (enc a)[i.val]) = enc a := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hofFn] at hiff
  have hruns : ntm.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) := (hdec.1 a).1
  have hacc : ntm.Accepts (enc a) ↔ f a = true := (hdec.1 a).2.symm
  have hgraph := accepts_iff_reachable_bad_of_runsInSpace (ntm := ntm) (w := enc a) c hruns
  have hfinal : ((F.circuit (enc a).length).eval Boolean.interpretation
      (fun i ↦ (enc a)[i.val])) ⟨0, by rw [h1]; omega⟩ = true ↔ f a = true := by
    rw [hiff, ← hacc, hgraph]
    constructor
    · rintro ⟨u, -, hreach, hbad⟩
      exact ⟨u, hreach, hbad⟩
    · rintro ⟨u, hreach, hbad⟩
      exact ⟨u, by
        rw [vertexBound_eq_pow]
        exact reachable_lt_pow_of_runsInSpace c hruns hreach, hreach, hbad⟩
  cases h2 : ((F.circuit (enc a).length).eval Boolean.interpretation
      (fun i ↦ (enc a)[i.val])) ⟨0, by rw [h1]; omega⟩ <;> cases h3 : f a <;> simp_all

/-- **`L ⊆ LogSpaceUniformNC 2`**: every Boolean function computable in deterministic logspace
is decided by a logspace-uniform `NC^2` circuit family. -/
theorem L_subset_LogSpaceUniformNC2 {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInLogSpace f enc encBool) :
    LogSpaceUniformNC 2 f enc :=
  NL_subset_LogSpaceUniformNC2 (Cslib.Complexity.L_subset_NL ⟨f, hf, fun _ ↦ Iff.rfl⟩)

end NLToNC2

end CslibFrontier.Computability.Circuit.Boolean
