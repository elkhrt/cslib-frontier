/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.TruthTableGenerator
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Prefix Truth-Table Generator Circuits

This module constructs an explicit De Morgan circuit family
`pttCircuit n s : Circuit Boolean.signature (compactLen s) (compactLen s + 1)` implementing the
prefix truth-table generator `evalPtt n s`, proves its cubic size bound
`size ≤ 64 * (compactLen s + 1) ^ 3`, and shows that avoiding its range yields strict De Morgan
circuit lower bounds above `s` — all under standard Lean axioms. Uniform polynomial-time
constructibility of `pttCode` and `pttCircuit` is proved in
`CslibFrontier.Computability.Circuit.UniformPrefixTable`.

Each output bit `k < compactLen s + 1` is computed by an independent copy of a universal compact
circuit evaluator driven by the hardcoded `n`-bit input `fixedBits n k`, using bottom-up complete
binary multiplexer trees of `4 * (2 ^ wireBitWidth s - 1)` gates and an `18`-gate De Morgan
decoder for `evalOpBits`. Because every copy has fixed gate count `pttCopySize s`, all
`compactLen s + 1` copies compose via a direct `flatMap` over `List.range (compactLen s + 1)`.

## Main definitions

* `CslibFrontier.Circuit.pttCode`: explicit gate list and output wire indices for the prefix
  truth-table generator circuit `PTT_{n,s}`.
* `CslibFrontier.Circuit.pttCircuit`: typed De Morgan circuit
  `Circuit Boolean.signature (compactLen s) (compactLen s + 1)` decoded from `pttCode n s`.

## Main results

* `CslibFrontier.Circuit.pttCircuit_code`: `(pttCircuit n s).code = pttCode n s`.
* `CslibFrontier.Circuit.pttCircuit_size_le`: `(pttCircuit n s).size ≤ 64 * (compactLen s + 1) ^ 3`.
* `CslibFrontier.Circuit.pttCircuit_eval`: for `n ≤ s`, `pttCircuit n s` evaluates identically to
  `evalPtt n s`.
* `CslibFrontier.Circuit.pttCircuit_avoid_implies_hard`: avoiding `pttCircuit n s` implies De Morgan
  circuit complexity strictly greater than `s`.
-/

namespace CslibFrontier.Circuit

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontier.Complexity

public section

/-! ### Multiplexer trees, operation decoder, and `pttCode` -/

/-- Four-gate De Morgan 2-to-1 multiplexer selecting `hi` when `sel` is `true` and `lo` when `sel`
is `false`. Its output sits at wire `base + 3`. -/
@[expose] def pttMux2Gates (base sel lo hi : ℕ) : List (Boolean.Op × List ℕ) :=
  [ (.not, [sel]),
    (.and, [base, lo]),
    (.and, [sel, hi]),
    (.or, [base + 1, base + 2]) ]

/-- One reduction layer of a complete binary multiplexer tree, halving a wire list `ws` using
selector wire `sel` starting at gate index `base`. -/
@[expose] def pttMuxLayer (base sel : ℕ) (ws : List ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  let half := ws.length / 2
  let gates := (List.range half).flatMap fun j =>
    pttMux2Gates (base + 4 * j) sel (ws.getD (2 * j) 0) (ws.getD (2 * j + 1) 0)
  let outs := (List.range half).map fun j => base + 4 * j + 3
  (gates, outs)

/-- One fold step of `pttMuxTree`: apply `pttMuxLayer` with the next selector wire. -/
@[expose] def pttMuxTreeStep (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (sel : ℕ) :
    (ℕ × List (Boolean.Op × List ℕ)) × List ℕ :=
  let layer := pttMuxLayer st.1.1 sel st.2
  ((st.1.1 + layer.1.length, st.1.2 ++ layer.1), layer.2)

/-- Complete bottom-up binary multiplexer tree selecting from `leaves` (of length `2 ^ sels.length`)
indexed by the little-endian selector bits `sels`. -/
@[expose] def pttMuxTree (base : ℕ) (sels leaves : List ℕ) : List (Boolean.Op × List ℕ) × ℕ :=
  let final := sels.foldl pttMuxTreeStep ((base, []), leaves)
  (final.1.2, final.2.headD 0)

/-- Eighteen-gate De Morgan implementation of `evalOpBits b0 b1 b2 a0 a1`, with output at wire
`base + 17`. -/
@[expose] def pttEvalOpGates (base b0 b1 b2 a0 a1 : ℕ) : List (Boolean.Op × List ℕ) :=
  [ (.not, [b0]),
    (.not, [b1]),
    (.not, [b2]),
    (.not, [a0]),
    (.and, [a0, a1]),
    (.or,  [a0, a1]),
    (.and, [b0, base + 1]),
    (.and, [base + 0, b1]),
    (.and, [base + 7, base + 3]),
    (.and, [b0, b1]),
    (.and, [base + 9, base + 4]),
    (.or,  [base + 6, base + 8]),
    (.or,  [base + 11, base + 10]),
    (.and, [base + 2, base + 12]),
    (.and, [base + 0, base + 1]),
    (.and, [b2, base + 14]),
    (.and, [base + 15, base + 5]),
    (.or,  [base + 13, base + 16]) ]

/-- Gate count of one compact-evaluator step for size parameter `s`. -/
@[expose] def pttCopyStepSize (s : ℕ) : ℕ :=
  8 * (2 ^ wireBitWidth s - 1) + 18

/-- Gate count of one complete single-input compact-evaluator copy for size parameter `s`. -/
@[expose] def pttCopySize (s : ℕ) : ℕ :=
  s * pttCopyStepSize s + 4 * (2 ^ wireBitWidth s - 1)

/-- Map a bit offset `idx` in a compact encoding of length `m` to input wire `idx` (when `idx < m`)
or the constant-`false` wire `m`. -/
@[expose] def pttInputWire (m idx : ℕ) : ℕ :=
  if idx < m then idx else m

/-- One compact-evaluator step inside a single-input circuit copy. -/
@[expose] def pttEvalCopyStep (m b pow2b : ℕ) (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ)
    (i : ℕ) : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ :=
  let off := i * (3 + 2 * b)
  let b0 := pttInputWire m off
  let b1 := pttInputWire m (off + 1)
  let b2 := pttInputWire m (off + 2)
  let sels0 := (List.range b).map fun r => pttInputWire m (off + 3 + r)
  let sels1 := (List.range b).map fun r => pttInputWire m (off + 3 + b + r)
  let padded := (st.2 ++ List.replicate pow2b m).take pow2b
  let m0 := pttMuxTree st.1.1 sels0 padded
  let base1 := st.1.1 + m0.1.length
  let m1 := pttMuxTree base1 sels1 padded
  let base2 := base1 + m1.1.length
  let gOp := pttEvalOpGates base2 b0 b1 b2 m0.2 m1.2
  let wOut := base2 + 17
  ((base2 + 18, st.1.2 ++ m0.1 ++ m1.1 ++ gOp), st.2 ++ [wOut])

/-- Gate list and output wire of the `k`-th single-input compact-evaluator copy starting at gate
index `base`. -/
@[expose] def pttEvalCopyGates (n s base k : ℕ) : List (Boolean.Op × List ℕ) × ℕ :=
  let m := compactLen s
  let b := wireBitWidth s
  let pow2b := 2 ^ b
  let initVals := (fixedBits n k).map fun bit => if bit then m + 1 else m
  let st := (List.range s).foldl (pttEvalCopyStep m b pow2b) ((base, []), initVals)
  let finalOff := s * (3 + 2 * b)
  let selsOut := (List.range b).map fun r => pttInputWire m (finalOff + r)
  let paddedOut := (st.2 ++ List.replicate pow2b m).take pow2b
  let mOut := pttMuxTree st.1.1 selsOut paddedOut
  (st.1.2 ++ mOut.1, mOut.2)

/-- **Serialized code of the prefix truth-table generator circuit `PTT_{n,s}`**: maps a
`compactLen s`-bit compact circuit encoding to the first `compactLen s + 1` bits of its truth
table on `{0, 1}^n`. -/
@[expose] def pttCode (n s : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  let m := compactLen s
  let csz := pttCopySize s
  let header : List (Boolean.Op × List ℕ) := [(.const false, []), (.const true, [])]
  let body := (List.range (m + 1)).flatMap fun k =>
    (pttEvalCopyGates n s (m + 2 + k * csz) k).1
  let outputs := (List.range (m + 1)).map fun k =>
    (pttEvalCopyGates n s (m + 2 + k * csz) k).2
  (header ++ body, outputs)

/-! ### Structural invariants, well-formedness, and gate counts -/

private lemma isCodeFrom_pttMux2Gates {m k base sel lo hi : ℕ} (hk : m + k = base)
    (hsel : sel < base) (hlo : lo < base) (hhi : hi < base) :
    Program.IsCodeFrom Boolean.signature m k (pttMux2Gates base sel lo hi) := by
  dsimp only [pttMux2Gates]
  simp only [Program.IsCodeFrom, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true, true_and]
  omega

/-- `pttMux2Gates` always emits exactly `4` gates. -/
theorem length_pttMux2Gates (base sel lo hi : ℕ) :
    (pttMux2Gates base sel lo hi).length = 4 := rfl

/-- `pttMuxLayer` emits `4 * (ws.length / 2)` gates and `ws.length / 2` output wires. -/
theorem length_pttMuxLayer (base sel : ℕ) (ws : List ℕ) :
    (pttMuxLayer base sel ws).1.length = 4 * (ws.length / 2) ∧
      (pttMuxLayer base sel ws).2.length = ws.length / 2 := by
  simp only [pttMuxLayer, List.length_flatMap, length_pttMux2Gates, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul, List.length_map, and_true]
  ring

/-- Wire-index and arity bounds on gates emitted by `pttMuxLayer`. -/
theorem pttMuxLayer_gates_bounds {base sel : ℕ} {ws : List ℕ} {B : ℕ}
    (hb : base + 4 * (ws.length / 2) ≤ B) (hs : sel ≤ B) (hws : ∀ w ∈ ws, w ≤ B)
    {g : Boolean.Op × List ℕ} (hg : g ∈ (pttMuxLayer base sel ws).1) :
    g.2.length ≤ 2 ∧ ∀ w ∈ g.2, w ≤ B := by
  simp only [pttMuxLayer, List.mem_flatMap, List.mem_range] at hg
  rcases hg with ⟨j, hj, hmg⟩
  have hget : ∀ idx, ws.getD idx 0 ≤ B := fun idx => by
    rw [List.getD_eq_getElem?_getD]
    cases h : ws[idx]? with
    | none => exact Nat.zero_le _
    | some w => exact hws w (List.mem_of_getElem? h)
  simp only [pttMux2Gates, List.mem_cons, List.not_mem_nil, or_false] at hmg
  rcases hmg with rfl | rfl | rfl | rfl <;>
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hlo := hget (2 * j); have hhi := hget (2 * j + 1)
      rcases hw with rfl | rfl <;> omega

/-- Upper bound on every output wire emitted by `pttMuxLayer`. -/
theorem pttMuxLayer_outs_le {base sel : ℕ} {ws : List ℕ} {w : ℕ}
    (hw : w ∈ (pttMuxLayer base sel ws).2) :
    w ≤ base + 4 * (ws.length / 2) := by
  simp only [pttMuxLayer, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨j, hj, rfl⟩
  omega

/-- Next free gate index after one `pttMuxTreeStep`. -/
theorem pttMuxTreeStep_fst_fst (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (sel : ℕ) :
    (pttMuxTreeStep st sel).1.1 = st.1.1 + (pttMuxLayer st.1.1 sel st.2).1.length := rfl

/-- Accumulated gates after one `pttMuxTreeStep`. -/
theorem pttMuxTreeStep_fst_snd (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (sel : ℕ) :
    (pttMuxTreeStep st sel).1.2 = st.1.2 ++ (pttMuxLayer st.1.1 sel st.2).1 := rfl

/-- Remaining active wires after one `pttMuxTreeStep`. -/
theorem pttMuxTreeStep_snd (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (sel : ℕ) :
    (pttMuxTreeStep st sel).2 = (pttMuxLayer st.1.1 sel st.2).2 := rfl

/-- Gate list produced by `pttMuxTree`. -/
theorem pttMuxTree_fst_eq (base : ℕ) (sels leaves : List ℕ) :
    (pttMuxTree base sels leaves).1 = (sels.foldl pttMuxTreeStep ((base, []), leaves)).1.2 := rfl

/-- Output wire of `pttMuxTree` is either `0` or an element of the final wire list. -/
theorem pttMuxTree_snd_eq_zero_or_mem (base : ℕ) (sels leaves : List ℕ) :
    (pttMuxTree base sels leaves).2 = 0 ∨
      (pttMuxTree base sels leaves).2 ∈ (sels.foldl pttMuxTreeStep ((base, []), leaves)).2 := by
  dsimp only [pttMuxTree]
  cases h : (sels.foldl pttMuxTreeStep ((base, []), leaves)).2 with
  | nil => exact Or.inl rfl
  | cons a _ => exact Or.inr (List.mem_cons_self ..)

/-- `pttEvalOpGates` always emits `18` gates. -/
@[simp] theorem length_pttEvalOpGates (base b0 b1 b2 a0 a1 : ℕ) :
    (pttEvalOpGates base b0 b1 b2 a0 a1).length = 18 := rfl

/-- Wire-index and arity bounds on gates emitted by `pttEvalOpGates`. -/
theorem pttEvalOpGates_mem_bounds {base b0 b1 b2 a0 a1 M : ℕ}
    (hb : base ≤ M) (h0 : b0 ≤ M) (h1 : b1 ≤ M) (h2 : b2 ≤ M) (ha0 : a0 ≤ M) (ha1 : a1 ≤ M)
    {g : Boolean.Op × List ℕ} (hg : g ∈ pttEvalOpGates base b0 b1 b2 a0 a1) :
    g.2.length ≤ 2 ∧ ∀ w ∈ g.2, w ≤ M + 16 := by
  simp only [pttEvalOpGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

/-- Boolean `decide` form of `pttInputWire`. -/
theorem ite_decide_lt_eq_pttInputWire (m idx : ℕ) :
    (if decide (idx < m) then idx else m) = pttInputWire m idx := by
  simp [pttInputWire]

/-- Component equations for one `pttEvalCopyStep`. -/
theorem pttEvalCopyStep_components (m b pow2b : ℕ)
    (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (i : ℕ) :
    let off := i * (3 + 2 * b)
    let sels0 := (List.range b).map fun r => pttInputWire m (off + 3 + r)
    let sels1 := (List.range b).map fun r => pttInputWire m (off + 3 + b + r)
    let padded := (st.2 ++ List.replicate pow2b m).take pow2b
    let m0 := pttMuxTree st.1.1 sels0 padded
    let m1 := pttMuxTree (st.1.1 + m0.1.length) sels1 padded
    let gOp := pttEvalOpGates (st.1.1 + m0.1.length + m1.1.length)
      (pttInputWire m off) (pttInputWire m (off + 1)) (pttInputWire m (off + 2)) m0.2 m1.2
    (pttEvalCopyStep m b pow2b st i).1.1 = st.1.1 + m0.1.length + m1.1.length + 18 ∧
      (pttEvalCopyStep m b pow2b st i).1.2 = st.1.2 ++ m0.1 ++ m1.1 ++ gOp ∧
      (pttEvalCopyStep m b pow2b st i).2 =
        st.2 ++ [st.1.1 + m0.1.length + m1.1.length + 17] :=
  ⟨rfl, rfl, rfl⟩

private lemma isCodeFrom_pttMuxLayer {m k sel : ℕ} {ws : List ℕ}
    (hsel : sel < m + k) (hws : ∀ w ∈ ws, w < m + k) (hpos : 0 < m + k) :
    Program.IsCodeFrom Boolean.signature m k (pttMuxLayer (m + k) sel ws).1 ∧
      ∀ w ∈ (pttMuxLayer (m + k) sel ws).2, w < m + k + (pttMuxLayer (m + k) sel ws).1.length := by
  have h1 : ∀ L : ℕ, Program.IsCodeFrom Boolean.signature m k
      ((List.range L).flatMap fun j =>
        pttMux2Gates (m + k + 4 * j) sel (ws.getD (2 * j) 0) (ws.getD (2 * j + 1) 0)) := by
    intro L
    induction L with
    | zero => exact Program.isCodeFrom_nil k
    | succ L ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
      refine ⟨ih, ?_⟩
      have hlen : ((List.range L).flatMap fun j =>
          pttMux2Gates (m + k + 4 * j) sel (ws.getD (2 * j) 0) (ws.getD (2 * j + 1) 0)).length =
          4 * L := by
        simp [List.length_flatMap, length_pttMux2Gates]; ring
      rw [hlen]
      have hget : ∀ idx, ws.getD idx 0 < m + k := fun idx => by
        rw [List.getD_eq_getElem?_getD]
        cases h : ws[idx]? with
        | none => exact hpos
        | some w => exact hws w (List.mem_of_getElem? h)
      exact isCodeFrom_pttMux2Gates (by omega) (by omega)
        ((hget _).trans_le (by omega)) ((hget _).trans_le (by omega))
  refine ⟨h1 _, fun w hw => ?_⟩
  simp only [pttMuxLayer, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨j, hj, rfl⟩
  rw [(length_pttMuxLayer (m + k) sel ws).1]
  omega

private lemma foldl_pttMuxTreeStep_spec (m : ℕ) (sels : List ℕ) :
    ∀ (k : ℕ) (acc : List (Boolean.Op × List ℕ)) (ws : List ℕ),
      ws.length = 2 ^ sels.length →
      (∀ s ∈ sels, s < m + k) →
      (∀ w ∈ ws, w < m + k) →
      0 < m + k →
      let res := sels.foldl pttMuxTreeStep ((m + k, acc), ws)
      res.1.1 = m + k + 4 * (2 ^ sels.length - 1) ∧
      (∃ extra, res.1.2 = acc ++ extra ∧
        extra.length = 4 * (2 ^ sels.length - 1) ∧
        Program.IsCodeFrom Boolean.signature m k extra) ∧
      res.2.length = 1 ∧
      ∀ w ∈ res.2, w < m + k + 4 * (2 ^ sels.length - 1) := by
  induction sels with
  | nil =>
    intro k acc ws hlen _ hws _
    refine ⟨by simp, ⟨[], by simp, by simp, Program.isCodeFrom_nil k⟩, by simpa using hlen,
      by simpa using hws⟩
  | cons sel rest ih =>
    intro k acc ws hlen hsels hws hpos
    simp only [List.foldl_cons, pttMuxTreeStep]
    have hsel : sel < m + k := hsels sel (List.mem_cons_self ..)
    have hlayer := isCodeFrom_pttMuxLayer hsel hws hpos
    have hlenL := length_pttMuxLayer (m + k) sel ws
    have hhalf : ws.length / 2 = 2 ^ rest.length := by
      rw [hlen, List.length_cons, pow_succ']; omega
    have hbase : m + k + (pttMuxLayer (m + k) sel ws).1.length = m + (k + 4 * 2 ^ rest.length) := by
      rw [hlenL.1, hhalf]; omega
    have hws' : ∀ w ∈ (pttMuxLayer (m + k) sel ws).2, w < m + (k + 4 * 2 ^ rest.length) := by
      intro w hw; rw [← hbase]; exact hlayer.2 w hw
    have hsels' : ∀ s ∈ rest, s < m + (k + 4 * 2 ^ rest.length) := fun s hs =>
      (hsels s (List.mem_cons_of_mem _ hs)).trans_le (by omega)
    rw [hbase]
    have hih := ih (k + 4 * 2 ^ rest.length) (acc ++ (pttMuxLayer (m + k) sel ws).1)
      (pttMuxLayer (m + k) sel ws).2 (by rw [hlenL.2, hhalf]) hsels' hws' (by omega)
    rcases hih with ⟨hb_eq, ⟨extra, hextra_eq, hextra_len, hextra_wf⟩, hout_len, hout_lt⟩
    have hpow_ge : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
    have hpow_eq : 4 * 2 ^ rest.length + 4 * (2 ^ rest.length - 1) =
        4 * (2 ^ (sel :: rest).length - 1) := by
      rw [List.length_cons, pow_succ']; omega
    refine ⟨by omega, ⟨(pttMuxLayer (m + k) sel ws).1 ++ extra, ?_, ?_, ?_⟩, hout_len, ?_⟩
    · rw [hextra_eq, List.append_assoc]
    · rw [List.length_append, hlenL.1, hhalf, hextra_len, hpow_eq]
    · rw [Program.isCodeFrom_append]
      refine ⟨hlayer.1, ?_⟩
      rw [hlenL.1, hhalf]; exact hextra_wf
    · intro w hw; exact (hout_lt w hw).trans_eq (by omega)

private lemma isCodeFrom_pttEvalOpGates {m k b0 b1 b2 a0 a1 : ℕ}
    (hb0 : b0 < m + k) (hb1 : b1 < m + k) (hb2 : b2 < m + k)
    (ha0 : a0 < m + k) (ha1 : a1 < m + k) :
    Program.IsCodeFrom Boolean.signature m k (pttEvalOpGates (m + k) b0 b1 b2 a0 a1) := by
  dsimp only [pttEvalOpGates]
  simp only [Program.IsCodeFrom, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_true, true_and]
  omega

/-- Every wire index returned by `pttInputWire m idx` is strictly less than `m + 2`. -/
theorem pttInputWire_lt (m idx : ℕ) : pttInputWire m idx < m + 2 := by
  unfold pttInputWire; split_ifs <;> omega

private lemma pttEvalCopyGates_spec (n s k_off k : ℕ) (hk : 2 ≤ k_off) :
    let m := compactLen s
    let res := pttEvalCopyGates n s (m + k_off) k
    res.1.length = pttCopySize s ∧
    Program.IsCodeFrom Boolean.signature m k_off res.1 ∧
    res.2 < m + k_off + pttCopySize s := by
  dsimp only
  set m := compactLen s
  set b := wireBitWidth s
  set pow2b := 2 ^ b
  have hpow_ge : 1 ≤ pow2b := Nat.one_le_two_pow
  have hstep_fold : ∀ t : ℕ,
      let st := (List.range t).foldl (pttEvalCopyStep m b pow2b)
        ((m + k_off, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
      st.1.1 = m + k_off + t * pttCopyStepSize s ∧
      st.1.2.length = t * pttCopyStepSize s ∧
      Program.IsCodeFrom Boolean.signature m k_off st.1.2 ∧
      ∀ w ∈ st.2, w < m + k_off + t * pttCopyStepSize s := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, by simp, Program.isCodeFrom_nil k_off, fun w hw => ?_⟩
      simp only [List.range_zero, List.foldl_nil, List.mem_map] at hw
      rcases hw with ⟨bit, _, rfl⟩
      have hm : m = compactLen s := rfl
      cases bit <;> simp <;> omega
    | succ t ih =>
      rcases ih with ⟨hcur, hglen, hwf, hvals⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl (pttEvalCopyStep m b pow2b)
        ((m + k_off, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
      dsimp only [pttEvalCopyStep]
      have hcur' : st.1.1 = m + (k_off + t * pttCopyStepSize s) := by omega
      have hpad_len : ((st.2 ++ List.replicate pow2b m).take pow2b).length = pow2b := by
        simp [List.length_take]
      have hpad_lt : ∀ w ∈ (st.2 ++ List.replicate pow2b m).take pow2b,
          w < m + (k_off + t * pttCopyStepSize s) := fun w hw => by
        have hmem := List.mem_of_mem_take hw
        simp only [List.mem_append, List.mem_replicate] at hmem
        rcases hmem with h1 | ⟨_, rfl⟩
        · exact (hvals w h1).trans_eq (by omega)
        · omega
      have hsels_lt : ∀ off, ∀ w ∈ (List.range b).map (fun r => pttInputWire m (off + r)),
          w < m + (k_off + t * pttCopyStepSize s) := fun off w hw => by
        simp only [List.mem_map] at hw; rcases hw with ⟨r, _, rfl⟩
        exact (pttInputWire_lt m _).trans_le (by omega)
      have hm0 := foldl_pttMuxTreeStep_spec m ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + r))
        (k_off + t * pttCopyStepSize s) [] ((st.2 ++ List.replicate pow2b m).take pow2b)
        (by simp [hpad_len, pow2b]) (hsels_lt _) hpad_lt (by omega)
      rcases hm0 with ⟨_, ⟨g0, hg0_eq, hg0_len, hg0_wf⟩, hg0_out_len, hg0_out_lt⟩
      simp only [List.nil_append, List.length_map, List.length_range] at hg0_eq hg0_len hg0_out_lt
      have hm0_g : (pttMuxTree st.1.1 ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + r))
          ((st.2 ++ List.replicate pow2b m).take pow2b)).1 = g0 := by
        rw [hcur']; exact hg0_eq
      have hm0_out : (pttMuxTree st.1.1 ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + r))
          ((st.2 ++ List.replicate pow2b m).take pow2b)).2 <
          m + (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1)) := by
        rw [hcur']; dsimp only [pttMuxTree]
        cases hl : (((List.range b).map fun r => pttInputWire m (t * (3 + 2 * b) + 3 + r)).foldl
            pttMuxTreeStep ((m + (k_off + t * pttCopyStepSize s), []),
              (st.2 ++ List.replicate pow2b m).take pow2b)).2 with
        | nil => simp [hl] at hg0_out_len
        | cons a _ =>
          exact (hg0_out_lt a (by rw [hl]; simp)).trans_eq (by omega)
      have hbase1 : st.1.1 + g0.length =
          m + (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1)) := by
        rw [hcur', hg0_len]; omega
      have hm1 := foldl_pttMuxTreeStep_spec m ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + b + r))
        (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1)) []
        ((st.2 ++ List.replicate pow2b m).take pow2b)
        (by simp [hpad_len, pow2b])
        (fun w hw => (hsels_lt _ w hw).trans_le (by omega))
        (fun w hw => (hpad_lt w hw).trans_le (by omega)) (by omega)
      rcases hm1 with ⟨_, ⟨g1, hg1_eq, hg1_len, hg1_wf⟩, hg1_out_len, hg1_out_lt⟩
      simp only [List.nil_append, List.length_map, List.length_range] at hg1_eq hg1_len hg1_out_lt
      have hm1_g : (pttMuxTree (st.1.1 + g0.length) ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + b + r))
          ((st.2 ++ List.replicate pow2b m).take pow2b)).1 = g1 := by
        rw [hbase1]; exact hg1_eq
      have hm1_out : (pttMuxTree (st.1.1 + g0.length) ((List.range b).map fun r =>
          pttInputWire m (t * (3 + 2 * b) + 3 + b + r))
          ((st.2 ++ List.replicate pow2b m).take pow2b)).2 <
          m + (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1) + 4 * (pow2b - 1)) := by
        rw [hbase1]; dsimp only [pttMuxTree]
        cases hl : (((List.range b).map fun r => pttInputWire m (t * (3 + 2 * b) + 3 + b + r)).foldl
            pttMuxTreeStep ((m + (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1)), []),
              (st.2 ++ List.replicate pow2b m).take pow2b)).2 with
        | nil => simp [hl] at hg1_out_len
        | cons a _ =>
          exact (hg1_out_lt a (by rw [hl]; simp)).trans_eq (by omega)
      have hbase2 : st.1.1 + g0.length + g1.length =
          m + (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1) + 4 * (pow2b - 1)) := by
        rw [hbase1, hg1_len]; omega
      have hOp_wf : Program.IsCodeFrom Boolean.signature m
          (k_off + t * pttCopyStepSize s + 4 * (pow2b - 1) + 4 * (pow2b - 1))
          (pttEvalOpGates (st.1.1 + g0.length + g1.length)
            (pttInputWire m (t * (3 + 2 * b))) (pttInputWire m (t * (3 + 2 * b) + 1))
            (pttInputWire m (t * (3 + 2 * b) + 2))
            (pttMuxTree st.1.1
              ((List.range b).map fun r => pttInputWire m (t * (3 + 2 * b) + 3 + r))
              ((st.2 ++ List.replicate pow2b m).take pow2b)).2
            (pttMuxTree (st.1.1 + g0.length)
              ((List.range b).map fun r => pttInputWire m (t * (3 + 2 * b) + 3 + b + r))
              ((st.2 ++ List.replicate pow2b m).take pow2b)).2) := by
        rw [hbase2]
        exact isCodeFrom_pttEvalOpGates
          ((pttInputWire_lt m _).trans_le (by omega))
          ((pttInputWire_lt m _).trans_le (by omega))
          ((pttInputWire_lt m _).trans_le (by omega))
          (hm0_out.trans_le (by omega)) hm1_out
      have hstep_eq : (t + 1) * pttCopyStepSize s =
          t * pttCopyStepSize s + (4 * (pow2b - 1) + 4 * (pow2b - 1) + 18) := by
        simp only [pttCopyStepSize, pow2b, b]; ring
      rw [hm0_g, hm1_g]
      refine ⟨by rw [hbase2]; omega, ?_, ?_, ?_⟩
      · simp only [List.length_append, hglen, hg0_len, hg1_len, pttEvalOpGates, List.length_cons,
          List.length_nil]
        omega
      · rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append]
        refine ⟨⟨⟨hwf, ?_⟩, ?_⟩, ?_⟩
        · rw [hglen]; exact hg0_wf
        · rw [List.length_append, hglen, hg0_len, ← Nat.add_assoc]; exact hg1_wf
        · rw [List.length_append, List.length_append, hglen, ← Nat.add_assoc, ← Nat.add_assoc]
          simpa only [hg0_len, hg1_len] using hOp_wf
      · intro w hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact (hvals w hw).trans_le (by omega)
        · rw [hbase2]; omega
  rcases hstep_fold s with ⟨hcur, hglen, hwf, hvals⟩
  dsimp only [pttEvalCopyGates]
  set st := (List.range s).foldl (pttEvalCopyStep m b pow2b)
    ((m + k_off, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
  have hcur' : st.1.1 = m + (k_off + s * pttCopyStepSize s) := by omega
  have hpad_len : ((st.2 ++ List.replicate pow2b m).take pow2b).length = pow2b := by
    simp [List.length_take]
  have hpad_lt : ∀ w ∈ (st.2 ++ List.replicate pow2b m).take pow2b,
      w < m + (k_off + s * pttCopyStepSize s) := fun w hw => by
    have hmem := List.mem_of_mem_take hw
    simp only [List.mem_append, List.mem_replicate] at hmem
    rcases hmem with h1 | ⟨_, rfl⟩
    · exact (hvals w h1).trans_eq (by omega)
    · omega
  have hmOut := foldl_pttMuxTreeStep_spec m ((List.range b).map fun r =>
      pttInputWire m (s * (3 + 2 * b) + r))
    (k_off + s * pttCopyStepSize s) [] ((st.2 ++ List.replicate pow2b m).take pow2b)
    (by simp [hpad_len, pow2b])
    (fun w hw => by
      simp only [List.mem_map] at hw; rcases hw with ⟨r, _, rfl⟩
      exact (pttInputWire_lt m _).trans_le (by omega))
    hpad_lt (by omega)
  rcases hmOut with ⟨_, ⟨gOut, hgOut_eq, hgOut_len, hgOut_wf⟩, hgOut_out_len, hgOut_out_lt⟩
  simp only [List.nil_append, List.length_map, List.length_range] at hgOut_eq hgOut_len hgOut_out_lt
  have hgOut_eq' : (pttMuxTree st.1.1
      ((List.range b).map fun r => pttInputWire m (s * (3 + 2 * b) + r))
      ((st.2 ++ List.replicate pow2b m).take pow2b)).1 = gOut := by
    rw [hcur']; exact hgOut_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, hglen, hgOut_eq', hgOut_len]; rfl
  · rw [Program.isCodeFrom_append, hgOut_eq', hglen]
    exact ⟨hwf, hgOut_wf⟩
  · rw [hcur']; dsimp only [pttMuxTree]
    cases hl : (((List.range b).map fun r => pttInputWire m (s * (3 + 2 * b) + r)).foldl
        pttMuxTreeStep ((m + (k_off + s * pttCopyStepSize s), []),
          (st.2 ++ List.replicate pow2b m).take pow2b)).2 with
    | nil => simp [hl] at hgOut_out_len
    | cons a _ =>
      exact (hgOut_out_lt a (by rw [hl]; simp)).trans_eq (by simp only [pttCopySize, b]; omega)

private lemma isSome_ofCode_pttCode (n s : ℕ) :
    (Circuit.ofCode (σ := Boolean.signature) (compactLen s) (compactLen s + 1)
      (pttCode n s)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  set m := compactLen s
  set csz := pttCopySize s
  have hbody : ∀ L : ℕ,
      ((List.range L).flatMap fun k => (pttEvalCopyGates n s (m + 2 + k * csz) k).1).length =
        L * csz ∧
      Program.IsCodeFrom Boolean.signature m 2
        ((List.range L).flatMap fun k => (pttEvalCopyGates n s (m + 2 + k * csz) k).1) := by
    intro L
    induction L with
    | zero => exact ⟨by simp, Program.isCodeFrom_nil 2⟩
    | succ L ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        Program.isCodeFrom_append]
      have hspec := pttEvalCopyGates_spec n s (2 + L * csz) L (by omega)
      have hbase : m + 2 + L * csz = m + (2 + L * csz) := by omega
      rw [hbase]
      refine ⟨by rw [ih.1, hspec.1]; ring, ⟨ih.2, ?_⟩⟩
      rw [ih.1]; exact hspec.2.1
  have hhdr : Program.IsCodeFrom Boolean.signature m 0
      ([(.const false, []), (.const true, [])] : List (Boolean.Op × List ℕ)) := by
    simp [Program.IsCodeFrom]
  refine ⟨?_, by simp [pttCode, m], ?_⟩
  · dsimp only [pttCode]
    rw [Program.isCodeFrom_append]
    exact ⟨hhdr, (hbody (m + 1)).2⟩
  · intro i hi
    simp only [pttCode, List.mem_map, List.mem_range] at hi
    rcases hi with ⟨k, hk, rfl⟩
    have hspec := pttEvalCopyGates_spec n s (2 + k * csz) k (by omega)
    have hbase : m + 2 + k * csz = m + (2 + k * csz) := by omega
    have hlen : (pttCode n s).1.length = 2 + (m + 1) * csz := by
      simp only [pttCode, List.length_append, List.length_cons, List.length_nil]
      rw [(hbody (m + 1)).1]
    rw [hlen, hbase]
    have hmul : (k + 1) * csz ≤ (m + 1) * csz := Nat.mul_le_mul_right csz hk
    have hlt := hspec.2.2
    linarith

/-- **Explicit De Morgan prefix truth-table generator circuit `PTT_{n,s}`**: maps a
`compactLen s`-bit compact circuit encoding to the first `compactLen s + 1` bits of its truth
table on `{0, 1}^n`. -/
def pttCircuit (n s : ℕ) : Circuit Boolean.signature (compactLen s) (compactLen s + 1) :=
  (Circuit.ofCode (σ := Boolean.signature) (compactLen s) (compactLen s + 1) (pttCode n s)).get
    (isSome_ofCode_pttCode n s)

/-- The serialized code of `pttCircuit n s` is `pttCode n s`. -/
@[simp] theorem pttCircuit_code (n s : ℕ) : (pttCircuit n s).code = pttCode n s :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_pttCode n s)).symm

/-- Exact gate count of `pttCircuit n s`. -/
theorem pttCircuit_size (n s : ℕ) :
    (pttCircuit n s).size = 2 + (compactLen s + 1) * pttCopySize s := by
  rw [← Circuit.length_code_fst, pttCircuit_code]
  set m := compactLen s
  set csz := pttCopySize s
  have hlen : ∀ L : ℕ,
      ((List.range L).flatMap fun k => (pttEvalCopyGates n s (m + 2 + k * csz) k).1).length =
        L * csz := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
      have hspec := pttEvalCopyGates_spec n s (2 + L * csz) L (by omega)
      rw [show m + 2 + L * csz = m + (2 + L * csz) by omega, hspec.1]
      ring
  simp only [pttCode, List.length_append, List.length_cons, List.length_nil]
  exact congrArg (2 + ·) (hlen (m + 1))

/-- **Cubic circuit size upper bound** for `pttCircuit n s` (holding unconditionally for all
`n, s : ℕ`). -/
theorem pttCircuit_size_le (n s : ℕ) :
    (pttCircuit n s).size ≤ 64 * (compactLen s + 1) ^ 3 := by
  rw [pttCircuit_size]
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s <;> decide
  · have hpow_le : 2 ^ wireBitWidth s ≤ 4 * s := two_pow_wireBitWidth_le (by omega)
    have hpow1 : 2 ^ wireBitWidth s - 1 ≤ 4 * s := by omega
    have hcopy : pttCopySize s ≤ 64 * s ^ 2 := by
      simp only [pttCopySize, pttCopyStepSize]
      nlinarith
    have hs_le_m : 5 * s ≤ compactLen s := mul_five_le_compactLen hs
    have hcopy_m : pttCopySize s ≤ 60 * (compactLen s + 1) ^ 2 := by nlinarith
    have hmul : (compactLen s + 1) * pttCopySize s ≤ 60 * (compactLen s + 1) ^ 3 := by
      calc (compactLen s + 1) * pttCopySize s
          ≤ (compactLen s + 1) * (60 * (compactLen s + 1) ^ 2) := Nat.mul_le_mul_left _ hcopy_m
        _ = 60 * (compactLen s + 1) ^ 3 := by ring
    have h1 : 1 ≤ (compactLen s + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega

/-! ### Semantic correctness and circuit lower bounds from avoidance -/

private lemma evalCode_append (vals : List Bool) (gs₁ gs₂ : List (Boolean.Op × List ℕ)) :
    evalCode Boolean.interpretation false vals (gs₁ ++ gs₂) =
      evalCode Boolean.interpretation false
        (evalCode Boolean.interpretation false vals gs₁) gs₂ :=
  List.foldl_append

private lemma length_evalCode (vals : List Bool) (gs : List (Boolean.Op × List ℕ)) :
    (evalCode Boolean.interpretation false vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalCode]
  | cons g gs ih =>
    change (evalCode Boolean.interpretation false (vals ++ [_]) gs).length = _
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private lemma getD_evalCode_prefix (vals : List Bool) (gs : List (Boolean.Op × List ℕ))
    {i : ℕ} (hi : i < vals.length) :
    (evalCode Boolean.interpretation false vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    change (evalCode Boolean.interpretation false (vals ++ [_]) gs).getD i false = _
    rw [ih _ (by simp; omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

private lemma getD_append_right_exact (l r : List Bool) (i : ℕ) :
    (l ++ r).getD (l.length + i) false = r.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right l.length i),
    Nat.add_sub_cancel_left]

private lemma interpretation_const (c : Bool) (x : Fin 0 → Bool) :
    Boolean.interpretation (.const c) x = c := rfl

private lemma interpretation_not (x : Fin 1 → Bool) :
    Boolean.interpretation .not x = !x 0 := rfl

private lemma interpretation_and (x : Fin 2 → Bool) :
    Boolean.interpretation .and x = (x 0 && x 1) := rfl

private lemma interpretation_or (x : Fin 2 → Bool) :
    Boolean.interpretation .or x = (x 0 || x 1) := rfl

private lemma evalCodeStep_not (vals : List Bool) (a : ℕ) :
    evalCodeStep Boolean.interpretation false (vals, (.not, [a])) =
      vals ++ [!vals.getD a false] := by
  simp [evalCodeStep, interpretation_not]

private lemma evalCodeStep_and (vals : List Bool) (a b : ℕ) :
    evalCodeStep Boolean.interpretation false (vals, (.and, [a, b])) =
      vals ++ [vals.getD a false && vals.getD b false] := by
  simp [evalCodeStep, interpretation_and]

private lemma evalCodeStep_or (vals : List Bool) (a b : ℕ) :
    evalCodeStep Boolean.interpretation false (vals, (.or, [a, b])) =
      vals ++ [vals.getD a false || vals.getD b false] := by
  simp [evalCodeStep, interpretation_or]

private lemma evalCode_pttMux2Gates (vals : List Bool) {sel lo hi : ℕ}
    (hsel : sel < vals.length) (hlo : lo < vals.length) (hhi : hi < vals.length) :
    (evalCode Boolean.interpretation false vals (pttMux2Gates vals.length sel lo hi)).getD
        (vals.length + 3) false =
      if vals.getD sel false then vals.getD hi false else vals.getD lo false := by
  have hpref : ∀ (ext : List Bool) (i : ℕ), i < vals.length →
      (vals ++ ext).getD i false = vals.getD i false := fun ext i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have htr : ∀ (s l h : Bool), vals.getD sel false = s → vals.getD lo false = l →
      vals.getD hi false = h →
      (evalCode Boolean.interpretation false vals (pttMux2Gates vals.length sel lo hi)).getD
        (vals.length + 3) false = if s then h else l := by
    intro s l h hs hl hh
    unfold pttMux2Gates evalCode
    rw [List.foldl_cons, evalCodeStep_not, hs]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ hlo, hl,
      show (vals ++ [!s]).getD vals.length false = !s by simp, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ hsel, hs, hpref _ _ hhi, hh, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_or, getD_append_right_exact, getD_append_right_exact,
      List.append_assoc]
    rw [List.foldl_nil, getD_append_right_exact]
    cases s <;> cases l <;> cases h <;> rfl
  exact htr _ _ _ rfl rfl rfl

private lemma evalCode_pttMuxLayer (vals : List Bool) {sel : ℕ} {ws : List ℕ}
    (hsel : sel < vals.length) (hws : ∀ w ∈ ws, w < vals.length) (hpos : 0 < vals.length) :
    ∀ j < ws.length / 2,
      (evalCode Boolean.interpretation false vals (pttMuxLayer vals.length sel ws).1).getD
          ((pttMuxLayer vals.length sel ws).2.getD j 0) false =
        if vals.getD sel false then vals.getD (ws.getD (2 * j + 1) 0) false
        else vals.getD (ws.getD (2 * j) 0) false := by
  have haux : ∀ L : ℕ, ∀ j < L,
      (evalCode Boolean.interpretation false vals ((List.range L).flatMap fun i =>
        pttMux2Gates (vals.length + 4 * i) sel (ws.getD (2 * i) 0) (ws.getD (2 * i + 1) 0))).getD
        (vals.length + 4 * j + 3) false =
      if vals.getD sel false then vals.getD (ws.getD (2 * j + 1) 0) false
      else vals.getD (ws.getD (2 * j) 0) false := by
    intro L
    induction L with
    | zero => intro j hj; omega
    | succ L ih =>
      intro j hj
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append]
      set pref := evalCode Boolean.interpretation false vals ((List.range L).flatMap fun i =>
        pttMux2Gates (vals.length + 4 * i) sel (ws.getD (2 * i) 0) (ws.getD (2 * i + 1) 0))
      have hplen : pref.length = vals.length + 4 * L := by
        rw [length_evalCode]; simp [List.length_flatMap, length_pttMux2Gates]; ring
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | hEq
      · rw [getD_evalCode_prefix pref _ (by omega)]
        exact ih j hlt
      · subst hEq
        have hget : ∀ idx, ws.getD idx 0 < vals.length := fun idx => by
          rw [List.getD_eq_getElem?_getD]
          cases h : ws[idx]? with
          | none => exact hpos
          | some w => exact hws w (List.mem_of_getElem? h)
        have hev := evalCode_pttMux2Gates pref (sel := sel) (lo := ws.getD (2 * j) 0)
          (hi := ws.getD (2 * j + 1) 0) (by omega) ((hget _).trans_le (by omega))
          ((hget _).trans_le (by omega))
        rw [hplen] at hev
        rw [hev, getD_evalCode_prefix vals _ hsel, getD_evalCode_prefix vals _ (hget _),
          getD_evalCode_prefix vals _ (hget _)]
  intro j hj
  have hgetOut : (pttMuxLayer vals.length sel ws).2.getD j 0 = vals.length + 4 * j + 3 := by
    simp [pttMuxLayer, List.getD_eq_getElem?_getD, hj]
  rw [hgetOut]
  exact haux (ws.length / 2) j hj

private lemma evalCode_pttMuxTree (sels : List ℕ) :
    ∀ (vals : List Bool) (leaves : List ℕ),
      leaves.length = 2 ^ sels.length →
      (∀ s ∈ sels, s < vals.length) →
      (∀ w ∈ leaves, w < vals.length) →
      0 < vals.length →
      let mt := pttMuxTree vals.length sels leaves
      (evalCode Boolean.interpretation false vals mt.1).getD mt.2 false =
        vals.getD (leaves.getD (natOfFixedBits (sels.map (vals.getD · false))) 0) false := by
  induction sels with
  | nil =>
    intro vals leaves hlen _ _ _
    cases leaves with
    | nil => simp at hlen
    | cons a rest => simp [pttMuxTree, evalCode]
  | cons sel rest ih =>
    intro vals leaves hlen hsels hws hpos
    dsimp only
    have hsel : sel < vals.length := hsels sel (List.mem_cons_self ..)
    have hlayer := evalCode_pttMuxLayer vals hsel hws hpos
    have hlenL := length_pttMuxLayer vals.length sel leaves
    have hhalf : leaves.length / 2 = 2 ^ rest.length := by
      rw [hlen, List.length_cons, pow_succ']; omega
    set layer := pttMuxLayer vals.length sel leaves
    set vals' := evalCode Boolean.interpretation false vals layer.1
    have hvlen' : vals'.length = vals.length + layer.1.length := length_evalCode vals layer.1
    have hfold_shift : ∀ (acc : List (Boolean.Op × List ℕ)) (base : ℕ) (ws : List ℕ)
        (sl : List ℕ),
        (sl.foldl pttMuxTreeStep ((base, acc), ws)).1.2 =
          acc ++ (sl.foldl pttMuxTreeStep ((base, []), ws)).1.2 ∧
        (sl.foldl pttMuxTreeStep ((base, acc), ws)).2 =
          (sl.foldl pttMuxTreeStep ((base, []), ws)).2 := by
      intro acc base ws sl
      induction sl generalizing acc base ws with
      | nil => simp
      | cons a sl ihs =>
        simp only [List.foldl_cons, pttMuxTreeStep, List.nil_append]
        have h1 := ihs (acc ++ (pttMuxLayer base a ws).1) (base + (pttMuxLayer base a ws).1.length)
          (pttMuxLayer base a ws).2
        have h2 := ihs (pttMuxLayer base a ws).1 (base + (pttMuxLayer base a ws).1.length)
          (pttMuxLayer base a ws).2
        exact ⟨by rw [h1.1, h2.1, List.append_assoc], by rw [h1.2, h2.2]⟩
    have hmt_eq : (pttMuxTree vals.length (sel :: rest) leaves).1 =
        layer.1 ++ (pttMuxTree vals'.length rest layer.2).1 ∧
      (pttMuxTree vals.length (sel :: rest) leaves).2 =
        (pttMuxTree vals'.length rest layer.2).2 := by
      simp only [pttMuxTree, List.foldl_cons, pttMuxTreeStep, List.nil_append]
      rw [← hvlen']
      have h := hfold_shift layer.1 vals'.length layer.2 rest
      exact ⟨h.1, h.2 ▸ rfl⟩
    have hwfL := isCodeFrom_pttMuxLayer (m := vals.length) (k := 0) (by simpa using hsel)
      (by simpa using hws) (by simpa using hpos)
    have hws' : ∀ w ∈ layer.2, w < vals'.length := fun w hw => by
      rw [hvlen']; simpa using hwfL.2 w hw
    have hsels' : ∀ s ∈ rest, s < vals'.length := fun s hs =>
      (hsels s (List.mem_cons_of_mem _ hs)).trans_le (by omega)
    rw [hmt_eq.1, hmt_eq.2, evalCode_append]
    change (evalCode Boolean.interpretation false vals'
      (pttMuxTree vals'.length rest layer.2).1).getD
        (pttMuxTree vals'.length rest layer.2).2 false = _
    rw [ih vals' layer.2 (by rw [hlenL.2, hhalf]) hsels' hws' (by omega)]
    have hmap_eq : rest.map (vals'.getD · false) = rest.map (vals.getD · false) :=
      List.map_congr_left fun s hs =>
        getD_evalCode_prefix vals layer.1 (hsels s (List.mem_cons_of_mem _ hs))
    rw [hmap_eq]
    set idx := natOfFixedBits (rest.map (vals.getD · false))
    have hidx_lt : idx < leaves.length / 2 := by
      rw [hhalf]
      have hlt := natOfFixedBits_lt_two_pow (rest.map (vals.getD · false))
      simpa [idx] using hlt
    rw [hlayer idx hidx_lt]
    have hbit : natOfFixedBits ((sel :: rest).map (vals.getD · false)) =
        Nat.bit (vals.getD sel false) idx := rfl
    rw [hbit]
    cases vals.getD sel false <;> simp

private lemma evalOpBits_formula (x0 x1 x2 y0 y1 : Bool) :
    ((!x2 && (((x0 && !x1) || ((!x0 && x1) && !y0)) || ((x0 && x1) && (y0 && y1)))) ||
      ((x2 && (!x0 && !x1)) && (y0 || y1))) =
      evalOpBits x0 x1 x2 y0 y1 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> rfl

private lemma evalCode_pttEvalOpGates_aux (vals : List Bool) {b0 b1 b2 a0 a1 : ℕ}
    (hb0 : b0 < vals.length) (hb1 : b1 < vals.length) (hb2 : b2 < vals.length)
    (ha0 : a0 < vals.length) (ha1 : a1 < vals.length)
    (x0 x1 x2 y0 y1 : Bool)
    (hx0 : vals.getD b0 false = x0) (hx1 : vals.getD b1 false = x1)
    (hx2 : vals.getD b2 false = x2) (hy0 : vals.getD a0 false = y0)
    (hy1 : vals.getD a1 false = y1) :
    (evalCode Boolean.interpretation false vals (pttEvalOpGates vals.length b0 b1 b2 a0 a1)).getD
        (vals.length + 17) false = evalOpBits x0 x1 x2 y0 y1 := by
  have hpref : ∀ (ext : List Bool) (i : ℕ), i < vals.length →
      (vals ++ ext).getD i false = vals.getD i false := fun ext i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hstep : ∀ (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : Bool),
      v0 = !x0 → v1 = !x1 → v2 = !x2 → v3 = !y0 →
      v4 = (y0 && y1) → v5 = (y0 || y1) →
      v6 = (x0 && v1) → v7 = (v0 && x1) → v8 = (v7 && v3) →
      v9 = (x0 && x1) → v10 = (v9 && v4) →
      v11 = (v6 || v8) → v12 = (v11 || v10) → v13 = (v2 && v12) →
      v14 = (v0 && v1) → v15 = (x2 && v14) → v16 = (v15 && v5) →
      v17 = (v13 || v16) →
      (evalCode Boolean.interpretation false vals (pttEvalOpGates vals.length b0 b1 b2 a0 a1)).getD
        (vals.length + 17) false = v17 := by
    intro v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    unfold pttEvalOpGates evalCode
    rw [List.foldl_cons, evalCodeStep_not, hx0, ← h0]
    rw [List.foldl_cons, evalCodeStep_not, hpref _ _ hb1, hx1, ← h1, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_not, hpref _ _ hb2, hx2, ← h2, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_not, hpref _ _ ha0, hy0, ← h3, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ ha0, hy0, hpref _ _ ha1, hy1, ← h4,
      List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_or, hpref _ _ ha0, hy0, hpref _ _ ha1, hy1, ← h5,
      List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ hb0, hx0, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h6, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, hpref _ _ hb1, hx1]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero]
    rw [← h7, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h8, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ hb0, hx0, hpref _ _ hb1, hx1, ← h9,
      List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h10, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_or, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h11, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_or, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h12, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h13, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h14, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, hpref _ _ hb2, hx2, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h15, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_and, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h16, List.append_assoc]
    rw [List.foldl_cons, evalCodeStep_or, getD_append_right_exact, getD_append_right_exact]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [← h17, List.append_assoc, List.foldl_nil, getD_append_right_exact]
    rfl
  rw [hstep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  exact evalOpBits_formula x0 x1 x2 y0 y1

private lemma evalCode_pttEvalOpGates (vals : List Bool) {b0 b1 b2 a0 a1 : ℕ}
    (hb0 : b0 < vals.length) (hb1 : b1 < vals.length) (hb2 : b2 < vals.length)
    (ha0 : a0 < vals.length) (ha1 : a1 < vals.length) :
    (evalCode Boolean.interpretation false vals (pttEvalOpGates vals.length b0 b1 b2 a0 a1)).getD
        (vals.length + 17) false =
      evalOpBits (vals.getD b0 false) (vals.getD b1 false) (vals.getD b2 false)
        (vals.getD a0 false) (vals.getD a1 false) :=
  evalCode_pttEvalOpGates_aux vals hb0 hb1 hb2 ha0 ha1 _ _ _ _ _ rfl rfl rfl rfl rfl

private lemma natOfFixedBits_map_pttInputWire (w : List Bool) (vals : List Bool) (off b : ℕ)
    (hw_pref : ∀ i < w.length, vals.getD i false = w.getD i false)
    (hw_false : vals.getD w.length false = false) :
    natOfFixedBits (((List.range b).map fun r => pttInputWire w.length (off + r)).map
        (vals.getD · false)) =
      natOfFixedBits ((w.drop off).take b) := by
  have hbits : ((List.range b).map fun r => pttInputWire w.length (off + r)).map
      (vals.getD · false) =
      (w.drop off).take b ++ List.replicate (b - ((w.drop off).take b).length) false := by
    refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
    simp only [List.length_map, List.length_range] at hr1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlt : r < ((w.drop off).take b).length
    · rw [List.getElem_append_left hlt]
      have hoff : off + r < w.length := by simp at hlt; omega
      simp only [pttInputWire, hoff, ↓reduceIte, hw_pref (off + r) hoff,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some,
        List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_replicate]
      have hoff : ¬ off + r < w.length := by simp at hlt; omega
      simp only [pttInputWire, hoff, ↓reduceIte, hw_false]
  rw [hbits, natOfFixedBits_append_replicate_false]

private lemma evalCode_pttEvalCopyGates {n s k : ℕ} (w : List Bool)
    (hw_len : w.length = compactLen s) (pref : List Bool)
    (hpref_len : compactLen s + 2 ≤ pref.length)
    (hw_pref : ∀ i < compactLen s, pref.getD i false = w.getD i false)
    (hfalse : pref.getD (compactLen s) false = false)
    (htrue : pref.getD (compactLen s + 1) false = true) :
    let res := pttEvalCopyGates n s pref.length k
    (evalCode Boolean.interpretation false pref res.1).getD res.2 false =
      evalCompactCircuit s w (fixedBits n k) := by
  set m := compactLen s
  set b := wireBitWidth s
  set pow2b := 2 ^ b
  have hpow_ge : 1 ≤ pow2b := Nat.one_le_two_pow
  have hstep_inv : ∀ t ≤ s,
      let st := (List.range t).foldl (pttEvalCopyStep m b pow2b)
        ((pref.length, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
      let tr := evalCode Boolean.interpretation false pref st.1.2
      tr.length = st.1.1 ∧
      st.2.length = n + t ∧
      (∀ u ∈ st.2, u < tr.length) ∧
      st.2.map (tr.getD · false) = (evalCompactStep^[t] ((w, fixedBits n k), b)).1.2 := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨by simp [evalCode], by simp [length_fixedBits], fun u hu => ?_, ?_⟩
      · simp only [List.range_zero, List.foldl_nil, List.mem_map] at hu
        simp only [List.range_zero, List.foldl_nil, evalCode]
        rcases hu with ⟨bit, _, rfl⟩
        have hm : m = compactLen s := rfl
        cases bit <;> simp <;> omega
      · simp only [List.range_zero, List.foldl_nil, Function.iterate_zero, id_eq, evalCode,
          List.map_map, Function.comp_def]
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map]
        cases hbit : (fixedBits n k)[i]
        · simpa [hbit] using hfalse
        · simpa [hbit] using htrue
    | succ t ih =>
      rcases ih (by omega) with ⟨htr_len, hvals_len, hvals_lt, hvals_map⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl (pttEvalCopyStep m b pow2b)
        ((pref.length, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
      set tr := evalCode Boolean.interpretation false pref st.1.2
      have htr_ge : pref.length ≤ tr.length := by
        dsimp only [tr]; rw [length_evalCode]; omega
      have htr_pref : ∀ i < pref.length, tr.getD i false = pref.getD i false :=
        fun i hi => getD_evalCode_prefix pref st.1.2 hi
      have htr_w : ∀ i < w.length, tr.getD i false = w.getD i false := fun i hi => by
        rw [htr_pref i (by omega), hw_pref i (by omega)]
      have htr_f : tr.getD m false = false := by rw [htr_pref m (by omega), hfalse]
      have htr_in : ∀ idx, tr.getD (pttInputWire m idx) false = w.getD idx false := fun idx => by
        unfold pttInputWire; split_ifs with hlt
        · exact htr_w idx (by omega)
        · rw [htr_f, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      set off := t * (3 + 2 * b)
      set sels0 := (List.range b).map fun r => pttInputWire m (off + 3 + r)
      set sels1 := (List.range b).map fun r => pttInputWire m (off + 3 + b + r)
      set padded := (st.2 ++ List.replicate pow2b m).take pow2b
      set m0 := pttMuxTree st.1.1 sels0 padded
      set m1 := pttMuxTree (st.1.1 + m0.1.length) sels1 padded
      set gOp := pttEvalOpGates (st.1.1 + m0.1.length + m1.1.length)
        (pttInputWire m off) (pttInputWire m (off + 1)) (pttInputWire m (off + 2)) m0.2 m1.2
      set tr0 := evalCode Boolean.interpretation false tr m0.1
      set tr1 := evalCode Boolean.interpretation false tr0 m1.1
      set tr2 := evalCode Boolean.interpretation false tr1 gOp
      have htr0_ge : tr.length ≤ tr0.length :=
        (length_evalCode tr m0.1).symm ▸ Nat.le_add_right _ _
      have htr1_ge : tr0.length ≤ tr1.length :=
        (length_evalCode tr0 m1.1).symm ▸ Nat.le_add_right _ _
      have htr_eq : evalCode Boolean.interpretation false pref (st.1.2 ++ m0.1 ++ m1.1 ++ gOp) =
          tr2 := by
        simp only [tr2, tr1, tr0, tr, evalCode_append]
      have hpad_len : padded.length = pow2b := by simp [padded, List.length_take]
      have hpad_lt : ∀ u ∈ padded, u < tr.length := fun u hu => by
        have hmem := List.mem_of_mem_take hu
        simp only [List.mem_append, List.mem_replicate] at hmem
        rcases hmem with h1 | ⟨_, rfl⟩
        · exact hvals_lt u h1
        · omega
      have hsels_lt : ∀ o, ∀ u ∈ (List.range b).map (fun r => pttInputWire m (o + r)),
          u < tr.length := fun o u hu => by
        simp only [List.mem_map] at hu; rcases hu with ⟨r, _, rfl⟩
        exact (pttInputWire_lt m _).trans_le (by omega)
      have hm0_ev : tr0.getD m0.2 false =
          tr.getD (padded.getD (natOfFixedBits ((w.drop (off + 3)).take b)) 0) false := by
        have h := evalCode_pttMuxTree sels0 tr padded (by simp [sels0, hpad_len, pow2b])
          (hsels_lt _) hpad_lt (by omega)
        rw [htr_len] at h
        rw [h]
        have hnat := natOfFixedBits_map_pttInputWire w tr (off + 3) b htr_w
          (by rw [hw_len]; exact htr_f)
        rw [hw_len] at hnat
        rw [hnat]
      have hm0_out_lt : m0.2 < tr0.length := by
        have hspec := foldl_pttMuxTreeStep_spec 0 sels0 tr.length [] padded
          (by simp [sels0, hpad_len, pow2b]) (by simpa only [Nat.zero_add] using hsels_lt (off + 3))
          (by simpa only [Nat.zero_add] using hpad_lt) (by omega)
        rcases hspec with ⟨_, ⟨_, hge, hgl, _⟩, hout_len, hout_lt⟩
        rw [length_evalCode, htr_len]
        have hge' : m0.1.length = 4 * (2 ^ sels0.length - 1) := by
          dsimp only [m0, pttMuxTree]; rw [← htr_len]
          rw [Nat.zero_add] at hge; rw [hge, List.nil_append]; exact hgl
        rw [hge']
        dsimp only [m0, pttMuxTree]
        rw [← htr_len]
        cases hl : (sels0.foldl pttMuxTreeStep ((tr.length, []), padded)).2 with
        | nil => simp [hl] at hout_len
        | cons a _ =>
          simpa [Nat.zero_add] using hout_lt a (by simp [hl])
      have htr0_len : tr0.length = st.1.1 + m0.1.length := by
        rw [length_evalCode, htr_len]
      have hm1_ev : tr1.getD m1.2 false =
          tr.getD (padded.getD (natOfFixedBits ((w.drop (off + 3 + b)).take b)) 0) false := by
        have h := evalCode_pttMuxTree sels1 tr0 padded (by simp [sels1, hpad_len, pow2b])
          (fun u hu => (hsels_lt _ u hu).trans_le (by omega))
          (fun u hu => (hpad_lt u hu).trans_le (by omega)) (by omega)
        rw [htr0_len] at h
        rw [h]
        have htr0_w : ∀ i < w.length, tr0.getD i false = w.getD i false := fun i hi => by
          rw [getD_evalCode_prefix tr m0.1 (by omega), htr_w i hi]
        have htr0_f : tr0.getD w.length false = false := by
          rw [getD_evalCode_prefix tr m0.1 (by omega), hw_len, htr_f]
        have hnat := natOfFixedBits_map_pttInputWire w tr0 (off + 3 + b) b htr0_w htr0_f
        rw [hw_len] at hnat
        rw [hnat, getD_evalCode_prefix tr m0.1]
        have hidx_lt : natOfFixedBits ((w.drop (off + 3 + b)).take b) < padded.length := by
          rw [hpad_len]
          have hlt := natOfFixedBits_lt_two_pow ((w.drop (off + 3 + b)).take b)
          exact hlt.trans_le (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        exact hpad_lt _ (List.getElem_mem _)
      have hm1_out_lt : m1.2 < tr1.length := by
        have hspec := foldl_pttMuxTreeStep_spec 0 sels1 tr0.length [] padded
          (by simp [sels1, hpad_len, pow2b])
          (fun u hu => by simpa only [Nat.zero_add] using (hsels_lt _ u hu).trans_le (by omega))
          (fun u hu => by simpa only [Nat.zero_add] using (hpad_lt u hu).trans_le (by omega))
          (by omega)
        rcases hspec with ⟨_, ⟨_, hge, hgl, _⟩, hout_len, hout_lt⟩
        rw [length_evalCode, htr0_len]
        have hge' : m1.1.length = 4 * (2 ^ sels1.length - 1) := by
          dsimp only [m1, pttMuxTree]; rw [← htr0_len]
          rw [Nat.zero_add] at hge; rw [hge, List.nil_append]; exact hgl
        rw [hge']
        dsimp only [m1, pttMuxTree]
        rw [← htr0_len]
        cases hl : (sels1.foldl pttMuxTreeStep ((tr0.length, []), padded)).2 with
        | nil => simp [hl] at hout_len
        | cons a _ =>
          simpa [Nat.zero_add] using hout_lt a (by simp [hl])
      have htr1_len : tr1.length = st.1.1 + m0.1.length + m1.1.length := by
        rw [length_evalCode, htr0_len]
      have hOp_ev : tr2.getD (st.1.1 + m0.1.length + m1.1.length + 17) false =
          evalOpBits (w.getD off false) (w.getD (off + 1) false) (w.getD (off + 2) false)
            (tr.getD (padded.getD (natOfFixedBits ((w.drop (off + 3)).take b)) 0) false)
            (tr.getD (padded.getD (natOfFixedBits ((w.drop (off + 3 + b)).take b)) 0) false) := by
        have h := evalCode_pttEvalOpGates tr1
          ((pttInputWire_lt m off).trans_le (by omega))
          ((pttInputWire_lt m (off + 1)).trans_le (by omega))
          ((pttInputWire_lt m (off + 2)).trans_le (by omega))
          (hm0_out_lt.trans_le (by omega)) hm1_out_lt
        rw [htr1_len] at h
        rw [h]
        have htr1_in : ∀ idx, tr1.getD (pttInputWire m idx) false = w.getD idx false :=
          fun idx => by
          rw [getD_evalCode_prefix tr0 m1.1 ((pttInputWire_lt m idx).trans_le (by omega)),
            getD_evalCode_prefix tr m0.1 ((pttInputWire_lt m idx).trans_le (by omega)), htr_in]
        rw [htr1_in, htr1_in, htr1_in, getD_evalCode_prefix tr0 m1.1 hm0_out_lt, hm0_ev, hm1_ev]
      have hpad_getD : ∀ idx < pow2b,
          tr.getD (padded.getD idx 0) false = (st.2.map (tr.getD · false)).getD idx false := by
        intro idx hidx
        by_cases hlt : idx < st.2.length
        · have hp : padded.getD idx 0 = st.2.getD idx 0 := by
            simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
              List.getElem?_append_left hlt]
          rw [hp]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            List.getElem?_map, Option.map_some, Option.getD_some]
        · have hp : padded.getD idx 0 = m := by
            simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx,
              List.getElem?_append_right (not_lt.mp hlt),
              List.getElem?_replicate_of_lt (by omega : idx - st.2.length < pow2b),
              Option.getD_some]
          rw [hp, htr_f, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp; omega), Option.getD_none]
      have hrem : (evalCompactStep^[t] ((w, fixedBits n k), b)).1.1 = w.drop off :=
        iterate_evalCompactStep_rem t ((w, fixedBits n k), b)
      have hsnd : (evalCompactStep^[t] ((w, fixedBits n k), b)).2 = b :=
        iterate_evalCompactStep_snd t ((w, fixedBits n k), b)
      have hidx0_lt : natOfFixedBits ((w.drop (off + 3)).take b) < pow2b :=
        (natOfFixedBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
          (List.length_take_le _ _))
      have hidx1_lt : natOfFixedBits ((w.drop (off + 3 + b)).take b) < pow2b :=
        (natOfFixedBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
          (List.length_take_le _ _))
      dsimp only [pttEvalCopyStep]
      rw [htr_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [length_evalCode, htr1_len]; rfl
      · simp [hvals_len]; omega
      · intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        have htr2_len : tr2.length = st.1.1 + m0.1.length + m1.1.length + 18 := by
          rw [length_evalCode, htr1_len]; rfl
        rcases hu with hu | rfl
        · exact (hvals_lt u hu).trans_le (by omega)
        · dsimp only [m0, m1, sels0, sels1, padded, off] at htr2_len; omega
      · rw [Function.iterate_succ_apply', List.map_append, List.map_singleton]
        have hpref_map : st.2.map (tr2.getD · false) = st.2.map (tr.getD · false) :=
          List.map_congr_left fun u hu => by
            rw [getD_evalCode_prefix tr1 gOp ((hvals_lt u hu).trans_le (by omega)),
              getD_evalCode_prefix tr0 m1.1 ((hvals_lt u hu).trans_le (by omega)),
              getD_evalCode_prefix tr m0.1 (hvals_lt u hu)]
        rw [hpref_map, hvals_map, hOp_ev, hpad_getD _ hidx0_lt, hpad_getD _ hidx1_lt, hvals_map,
          evalCompactStep_vals, hrem, hsnd, List.drop_drop, List.drop_drop]
        have hhd0 : (w.drop off).headD false = w.getD off false := by
          simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
        have hhd1 : (w.drop off).tail.headD false = w.getD (off + 1) false := by
          rw [List.tail_drop]
          simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
        have hhd2 : (w.drop off).tail.tail.headD false = w.getD (off + 2) false := by
          rw [List.tail_drop, List.tail_drop]
          simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
        rw [hhd0, hhd1, hhd2, show off + (3 + b) = off + 3 + b by omega]
  rcases hstep_inv s le_rfl with ⟨htr_len, hvals_len, hvals_lt, hvals_map⟩
  dsimp only [pttEvalCopyGates]
  set st := (List.range s).foldl (pttEvalCopyStep m b pow2b)
    ((pref.length, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
  set tr := evalCode Boolean.interpretation false pref st.1.2
  set finalOff := s * (3 + 2 * b)
  set selsOut := (List.range b).map fun r => pttInputWire m (finalOff + r)
  set paddedOut := (st.2 ++ List.replicate pow2b m).take pow2b
  rw [evalCode_append]
  have htr_ge : pref.length ≤ tr.length := by dsimp only [tr]; rw [length_evalCode]; omega
  have htr_pref : ∀ i < pref.length, tr.getD i false = pref.getD i false :=
    fun i hi => getD_evalCode_prefix pref st.1.2 hi
  have htr_w : ∀ i < w.length, tr.getD i false = w.getD i false := fun i hi => by
    rw [htr_pref i (by omega), hw_pref i (by omega)]
  have htr_f : tr.getD m false = false := by rw [htr_pref m (by omega), hfalse]
  have hpad_len : paddedOut.length = pow2b := by simp [paddedOut, List.length_take]
  have hpad_lt : ∀ u ∈ paddedOut, u < tr.length := fun u hu => by
    have hmem := List.mem_of_mem_take hu
    simp only [List.mem_append, List.mem_replicate] at hmem
    rcases hmem with h1 | ⟨_, rfl⟩
    · exact hvals_lt u h1
    · omega
  have hev := evalCode_pttMuxTree selsOut tr paddedOut (by simp [selsOut, hpad_len, pow2b])
    (fun u hu => by
      simp only [selsOut, List.mem_map] at hu; rcases hu with ⟨r, _, rfl⟩
      exact (pttInputWire_lt m _).trans_le (by omega))
    hpad_lt (by omega)
  rw [htr_len] at hev
  rw [hev]
  have hnat := natOfFixedBits_map_pttInputWire w tr finalOff b htr_w (by rw [hw_len]; exact htr_f)
  rw [hw_len] at hnat
  rw [hnat]
  have hidx_lt : natOfFixedBits ((w.drop finalOff).take b) < pow2b :=
    (natOfFixedBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
      (List.length_take_le _ _))
  have hpad_getD : tr.getD (paddedOut.getD (natOfFixedBits ((w.drop finalOff).take b)) 0) false =
      (st.2.map (tr.getD · false)).getD (natOfFixedBits ((w.drop finalOff).take b)) false := by
    set idx := natOfFixedBits ((w.drop finalOff).take b)
    by_cases hlt : idx < st.2.length
    · have hp : paddedOut.getD idx 0 = st.2.getD idx 0 := by
        simp only [paddedOut, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_lt,
          List.getElem?_append_left hlt]
      rw [hp]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem?_map, Option.map_some, Option.getD_some]
    · have hp : paddedOut.getD idx 0 = m := by
        simp only [paddedOut, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_lt,
          List.getElem?_append_right (not_lt.mp hlt),
          List.getElem?_replicate_of_lt (by omega : idx - st.2.length < pow2b), Option.getD_some]
      rw [hp, htr_f, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), Option.getD_none]
  rw [hpad_getD, hvals_map, evalCompactCircuit_eq_getD]

/-- **Semantic correctness of `pttCircuit n s`**: evaluating `pttCircuit n s` on any
length-`compactLen s` bitstring `w` agrees coordinatewise with `evalPtt n s (List.ofFn w)`. -/
theorem pttCircuit_eval (n s : ℕ)
    (w : Fin (compactLen s) → Bool) (k : Fin (compactLen s + 1)) :
    (pttCircuit n s).eval Boolean.interpretation w k =
      (evalPtt n s (List.ofFn w)).getD k.val false := by
  rw [Circuit.eval_eq_evalOutput, Boolean.evalOutput, pttCircuit_code]
  let m := compactLen s
  let csz := pttCopySize s
  have hout : ((pttCircuit n s).outputs k).toNat =
      (pttEvalCopyGates n s (m + 2 + k.val * csz) k.val).2 := by
    have hc := congrArg Prod.snd (pttCircuit_code n s)
    have hget := congrArg (fun l : List ℕ => l.getD k.val 0) hc
    simp only [Circuit.code, pttCode, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      List.getElem?_map, List.getElem?_range k.isLt] at hget
    simpa [k.isLt, m, csz] using hget
  rw [hout, getD_evalPtt (List.ofFn w) k.isLt]
  have hsplit : List.range (m + 1) =
      List.range k.val ++ [k.val] ++ (List.range (m - k.val)).map (fun i => k.val + 1 + i) := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    simp only [List.length_range] at hj1
    simp only [List.getElem_range]
    by_cases h1 : j < k.val
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · by_cases h2 : j = k.val
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map,
          List.getElem_range]
        omega
  dsimp only [pttCode]
  change (evalCode Boolean.interpretation false (List.ofFn w)
    ([(.const false, []), (.const true, [])] ++
      (List.range (m + 1)).flatMap fun j => (pttEvalCopyGates n s (m + 2 + j * csz) j).1)).getD
      (pttEvalCopyGates n s (m + 2 + k.val * csz) k.val).2 false = _
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    ← List.append_assoc, ← List.append_assoc, evalCode_append]
  set pref := evalCode Boolean.interpretation false (List.ofFn w)
    (([(.const false, []), (.const true, [])] ++
      (List.range k.val).flatMap fun j => (pttEvalCopyGates n s (m + 2 + j * csz) j).1))
  have hpref_len : pref.length = m + 2 + k.val * csz := by
    rw [length_evalCode, List.length_ofFn, List.length_append, List.length_cons, List.length_cons,
      List.length_nil]
    have hlen : ∀ L : ℕ,
        ((List.range L).flatMap fun j => (pttEvalCopyGates n s (m + 2 + j * csz) j).1).length =
          L * csz := by
      intro L; induction L with
      | zero => simp
      | succ L ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
        have hspec := pttEvalCopyGates_spec n s (2 + L * csz) L (by omega)
        rw [show m + 2 + L * csz = m + (2 + L * csz) by omega, hspec.1]; ring
    rw [hlen]; omega
  set copy := pttEvalCopyGates n s (m + 2 + k.val * csz) k.val
  have hspec := pttEvalCopyGates_spec n s (2 + k.val * csz) k.val (by omega)
  have hbase : m + 2 + k.val * csz = m + (2 + k.val * csz) := by omega
  have hout_lt : copy.2 < (evalCode Boolean.interpretation false pref copy.1).length := by
    rw [length_evalCode, hpref_len]
    have h1 := hspec.1
    have h2 := hspec.2.2
    rw [← hbase] at h1 h2
    change copy.2 < m + 2 + k.val * csz + copy.1.length
    rw [h1]; omega
  rw [evalCode_append, getD_evalCode_prefix _ _ hout_lt]
  have hhdr_tr : evalCode Boolean.interpretation false (List.ofFn w)
      [(.const false, []), (.const true, [])] = List.ofFn w ++ [false, true] := by
    simp [evalCode, evalCodeStep, interpretation_const, List.append_assoc]
  have hpref_eq : pref = evalCode Boolean.interpretation false (List.ofFn w ++ [false, true])
      ((List.range k.val).flatMap fun j => (pttEvalCopyGates n s (m + 2 + j * csz) j).1) := by
    dsimp only [pref]; rw [evalCode_append, hhdr_tr]
  have hw_pref : ∀ i < m, pref.getD i false = (List.ofFn w).getD i false := fun i hi => by
    rw [hpref_eq, getD_evalCode_prefix _ _ (by simp; omega), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
  have hfalse : pref.getD m false = false := by
    rw [hpref_eq, getD_evalCode_prefix _ _ (by simp; omega)]
    have h := getD_append_right_exact (List.ofFn w) [false, true] 0
    dsimp only [m]
    simpa only [List.length_ofFn, Nat.add_zero, List.getD_cons_zero] using h
  have htrue : pref.getD (m + 1) false = true := by
    rw [hpref_eq, getD_evalCode_prefix _ _ (by simp; omega)]
    have h := getD_append_right_exact (List.ofFn w) [false, true] 1
    dsimp only [m]
    simpa only [List.length_ofFn, List.getD_cons_succ, List.getD_cons_zero] using h
  have hev := evalCode_pttEvalCopyGates (n := n) (s := s) (k := k.val) (List.ofFn w)
    (by simp) pref (by omega) hw_pref hfalse htrue
  rw [hpref_len] at hev
  exact hev

/-- **Avoidance of `pttCircuit n s` implies a circuit-size lower bound**: any output vector `f`
avoiding the range of `pttCircuit n s` defines an `n`-input Boolean function of De Morgan circuit
complexity strictly greater than `s`. -/
theorem pttCircuit_avoid_implies_hard {n s : ℕ} (hn : 12 ≤ n) (hns : n ≤ s)
    (hfit : compactLen s + 1 ≤ 2 ^ n) {f : Fin (compactLen s + 1) → Bool}
    (hav : Avoids (pttCircuit n s) f) :
    s < complexity Boolean.interpretation
      (single (fun x : Fin n → Bool =>
        (List.ofFn f).getD (natOfFixedBits (List.ofFn x)) false)) := by
  refine evalPtt_avoid_implies_hard hn hns hfit ⟨by simp, fun w hw hEq => ?_⟩
  let x : Fin (compactLen s) → Bool := fun i => w[i.val]'(i.isLt.trans_eq hw.symm)
  apply hav x
  funext k
  rw [pttCircuit_eval n s x k]
  have hof : List.ofFn x = w := List.ext_getElem (by simp [hw]) fun i _ _ => by simp [x]
  rw [hof, hEq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt,
    Option.getD_some]

end

end CslibFrontier.Circuit
