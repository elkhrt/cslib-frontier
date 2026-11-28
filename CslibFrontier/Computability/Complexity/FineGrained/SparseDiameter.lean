/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Diameter
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen

/-!
# Deduplicated sparse diameter gadget and linear-time approximation separation

Constructing the graph diameter gadget for an orthogonal vectors instance `(A, B)` of `N` vectors
and dimension `d` by emitting a coordinate vertex on every vector bit produces `Θ(N d)` vertex
copies and `Θ(N d)` hub-to-coordinate edge copies. Tracking the largest coordinate index seen so
far during a single streaming pass over `encOV (A, B)` deduplicates coordinate vertices and
hub-to-coordinate edges on the fly, yielding an isomorphic graph
`Cslib.Complexity.OV.toSparseDiameter` with duplicate-free vertex and edge lists:

* `d + N + 4` vertices (`Cslib.Complexity.OV.length_toSparseDiameter_vertices`),
* at most `2 d + N (d + 1) + 5` edges (`Cslib.Complexity.OV.length_toSparseDiameter_edges_le`),
* identical induced simple graph and diameter (`Cslib.Complexity.OV.ediam_toSparseDiameter`),
* quasi-linear construction time `O((L + 1) (log L + 1) ^ D)`
  (`Cslib.Complexity.OV.exists_computableInO_toSparseDiameter`).

The same single-pass automaton computes the pair `(OV.dim p, p.1.length + p.2.length)` in
quasi-linear time (`Cslib.Complexity.OV.exists_computableInO_dimAndCount`).

For instances of dimension `d ≤ c * size N + c`, the deduplicated graph belongs to the
log-sparse family `Cslib.Complexity.Graph.IsLogSparse`: duplicate-free vertex and edge lists with
`|E| ≤ C |V| log |V| + C`. Finally, any rational `(3 / 2 - η)`-approximation algorithm for graph
diameter composes with a linear-time threshold comparison (`Cslib.Complexity.ltThreeMul`) to
separate diameter at most `2` from diameter `3` with no asymptotic overhead
(`Cslib.Complexity.ComputableInTimeO.decidableInTimeO_diameterSep_of_approxOn`).

## Main definitions

* `Cslib.Complexity.OV.SparseParseState`, `Cslib.Complexity.OV.sparseParseStep`,
  `Cslib.Complexity.OV.sparseParseRun`: single-pass streaming automaton tracking the running
  maximum coordinate length.
* `Cslib.Complexity.OV.toSparseDiameter`: the deduplicated graph diameter gadget.
* `Cslib.Complexity.Graph.IsLogSparse`: duplicate-free graphs with `O(|V| log |V|)` edges.
* `Cslib.Complexity.IsDiameterApproxOn`, `Cslib.Complexity.IsDiameterApprox`: rational
  approximation algorithms for graph diameter.
* `Cslib.Complexity.ltThreeMul`: linear-time test deciding whether `a / b < 3`.

## Main results

* `Cslib.Complexity.OV.exists_computableInO_dimAndCount`: computing `(OV.dim p, N)` in
  quasi-linear time.
* `Cslib.Complexity.OV.toSparseDiameter_vertices_nodup`,
  `Cslib.Complexity.OV.toSparseDiameter_edges_nodup`,
  `Cslib.Complexity.OV.length_toSparseDiameter_vertices`,
  `Cslib.Complexity.OV.length_toSparseDiameter_edges_le`: exact vertex count and sparse edge bound.
* `Cslib.Complexity.OV.ediam_toSparseDiameter`: the deduplicated gadget has diameter `3` iff
  `p ∈ OV`, and `2` otherwise.
* `Cslib.Complexity.OV.exists_computableInO_toSparseDiameter`: quasi-linear construction time.
* `Cslib.Complexity.OV.isLogSparse_toSparseDiameter`: low-dimensional instances map into
  `Graph.IsLogSparse`.
* `Cslib.Complexity.ComputableInTimeO.decidableInTimeO_diameterSep_of_approxOn`: any
  `ρ`-approximation with `ρ < 3 / 2` separates diameter `≤ 2` from diameter `3` in the same time.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace OV

/-! ### Extended single-pass parser tracking maximum coordinate length -/

/-- State of the deduplicating single-pass parser over `encOV (A, B)`. -/
@[ext]
structure SparseParseState where
  /-- Whether the parser has crossed from the first vector list `A` into the second list `B`. -/
  side : Bool
  /-- In the first list, whether the next bit is a payload bit of an inner frame. -/
  inOuter : Bool
  /-- Whether the next bit is a vector entry following a `true` frame marker. -/
  inBit : Bool
  /-- Coordinate index of the current vector entry. -/
  coord : ℕ
  /-- Global index of the current vector across both lists. -/
  vec : ℕ
  /-- Strict upper bound on all coordinate indices observed so far. -/
  maxCoord : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Right-associated framed encoding of `SparseParseState`. -/
enc_structure encSparseParseState : SparseParseState where
  side : encBool,
  inOuter : encBool,
  inBit : encBool,
  coord : encNat,
  vec : encNat,
  maxCoord : encNat

/-- Initial state of the deduplicating parser. -/
def sparseInit : SparseParseState := ⟨false, false, false, 0, 0, 0⟩

/-- One transition of the deduplicating parser on input bit `p.2`: advances the framing state,
coordinate counter, vector counter, and running maximum coordinate count `maxCoord`. -/
def sparseParseStep (p : SparseParseState × Bool) : SparseParseState :=
  if !p.1.side && !p.1.inOuter then
    if p.2 then ⟨false, true, p.1.inBit, p.1.coord, p.1.vec, p.1.maxCoord⟩
    else ⟨true, false, false, p.1.coord, p.1.vec, p.1.maxCoord⟩
  else if p.1.inBit then
    ⟨p.1.side, false, false, p.1.coord + 1, p.1.vec,
      if p.1.maxCoord ≤ p.1.coord then p.1.coord + 1 else p.1.maxCoord⟩
  else if p.2 then
    ⟨p.1.side, false, true, p.1.coord, p.1.vec, p.1.maxCoord⟩
  else
    ⟨p.1.side, false, false, 0, p.1.vec + 1, p.1.maxCoord⟩

/-- Output emitted in one round of the extended parser: `f m k i b` for bit `b` at coordinate `i`
of vector `k` with previous maximum coordinate count `m`, and `g side k` at the end of vector `k`
of list `side`. -/
def sparseParseEmit {β : Type} (f : ℕ → ℕ → ℕ → Bool → List β) (g : Bool → ℕ → List β)
    (p : SparseParseState × Bool) : List β :=
  if !p.1.side && !p.1.inOuter then []
  else if p.1.inBit then f p.1.maxCoord p.1.vec p.1.coord p.2
  else if p.2 then []
  else g p.1.side p.1.vec

/-- One streaming pass of the extended parser over a bit list. -/
def sparseParseRun {β : Type} (f : ℕ → ℕ → ℕ → Bool → List β) (g : Bool → ℕ → List β) :
    SparseParseState → List Bool → List β
  | _, [] => []
  | s, b :: l => sparseParseEmit f g (s, b) ++ sparseParseRun f g (sparseParseStep (s, b)) l

/-- Concatenated outputs of the bits of a vector starting at running maximum `m` and coordinate `i`,
updating the running maximum to `max m (i + 1)` after each bit. -/
def sparseBitsOut {β : Type} (f : ℕ → ℕ → Bool → List β) : ℕ → ℕ → List Bool → List β
  | _, _, [] => []
  | m, i, b :: v => f m i b ++ sparseBitsOut f (max m (i + 1)) (i + 1) v

/-- Concatenated outputs of the vectors of a list starting at running maximum `m` and vector index
`k`. -/
def sparseVecsOut {β : Type} (f : ℕ → ℕ → ℕ → Bool → List β) (g : Bool → ℕ → List β)
    (side : Bool) : ℕ → ℕ → List (List Bool) → List β
  | _, _, [] => []
  | m, k, v :: vs =>
    sparseBitsOut (fun m' => f m' k) m 0 v ++ g side k ++
      sparseVecsOut f g side (max m v.length) (k + 1) vs

private theorem ite_le_succ_eq_max (m i : ℕ) :
    (if m ≤ i then i + 1 else m) = max m (i + 1) := by
  split_ifs <;> omega

private theorem listMax_cons_length (v : List Bool) (vs : List (List Bool)) :
    listMax List.length (v :: vs) = max v.length (listMax List.length vs) := rfl

private theorem listMax_append_length (l₁ l₂ : List (List Bool)) :
    listMax List.length (l₁ ++ l₂) = max (listMax List.length l₁) (listMax List.length l₂) := by
  induction l₁ with
  | nil => simp [listMax]
  | cons v vs ih =>
    rw [List.cons_append, listMax_cons_length, listMax_cons_length, ih, Nat.max_assoc]

section SparseStream

variable {β : Type} {f : ℕ → ℕ → ℕ → Bool → List β} {g : Bool → ℕ → List β}

/-- The streamed output of the extended parser rounds is the encoded output of the pass. -/
theorem streamEmit_eq_sparseParseRun {enc : β ↪ List Bool} (s : SparseParseState)
    (l : List Bool) :
    streamEmit sparseParseStep (fun p => encList enc (sparseParseEmit f g p)) s l =
      encList enc (sparseParseRun f g s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => rw [streamEmit, ih, sparseParseRun, encList_append]

private theorem sparseParseRun_frame_snd (m i k : ℕ) (v rest : List Bool) (hi : i ≤ m) :
    sparseParseRun f g ⟨true, false, false, i, k, m⟩ (frame v ++ rest) =
      sparseBitsOut (fun m' => f m' k) m i v ++ g true k ++
        sparseParseRun f g ⟨true, false, false, 0, k + 1, max m (i + v.length)⟩ rest := by
  induction v generalizing m i with
  | nil =>
    have hmax : max m i = m := by omega
    simp [frame_nil, sparseParseRun, sparseParseEmit, sparseParseStep, sparseBitsOut, hmax]
  | cons b v ih =>
    have hstep1 : sparseParseStep (⟨true, false, false, i, k, m⟩, true) =
        ⟨true, false, true, i, k, m⟩ := by simp [sparseParseStep]
    have hemit1 : sparseParseEmit f g (⟨true, false, false, i, k, m⟩, true) = [] := by
      simp [sparseParseEmit]
    have hstep2 : sparseParseStep (⟨true, false, true, i, k, m⟩, b) =
        ⟨true, false, false, i + 1, k, max m (i + 1)⟩ := by
      simp [sparseParseStep, ite_le_succ_eq_max]
    have hemit2 : sparseParseEmit f g (⟨true, false, true, i, k, m⟩, b) = f m k i b := by
      simp [sparseParseEmit]
    rw [frame_cons, List.cons_append, List.cons_append, sparseParseRun, hemit1, hstep1,
      List.nil_append, sparseParseRun, hemit2, hstep2, ih (max m (i + 1)) (i + 1) (by omega)]
    have hmax : max (max m (i + 1)) (i + 1 + v.length) = max m (i + (b :: v).length) := by
      simp only [List.length_cons]; omega
    rw [hmax, sparseBitsOut]
    simp only [List.append_assoc]

private theorem sparseParseRun_frames_snd (m k : ℕ) (vs : List (List Bool)) (rest : List Bool) :
    sparseParseRun f g ⟨true, false, false, 0, k, m⟩ (vs.flatMap frame ++ rest) =
      sparseVecsOut f g true m k vs ++
        sparseParseRun f g
          ⟨true, false, false, 0, k + vs.length, max m (listMax List.length vs)⟩ rest := by
  induction vs generalizing m k with
  | nil => simp [sparseVecsOut, listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.append_assoc, sparseParseRun_frame_snd m 0 k v _ (Nat.zero_le m),
      Nat.zero_add, ih (max m v.length) (k + 1), sparseVecsOut, listMax_cons_length,
      List.length_cons]
    have hk : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have hm : max (max m v.length) (listMax List.length vs) =
        max m (max v.length (listMax List.length vs)) := by omega
    rw [hk, hm]
    simp only [List.append_assoc]

private theorem sparseParseRun_frame_fst (m i k : ℕ) (v rest : List Bool) (hi : i ≤ m) :
    sparseParseRun f g ⟨false, false, false, i, k, m⟩
        ((frame v).flatMap (fun b => [true, b]) ++ rest) =
      sparseBitsOut (fun m' => f m' k) m i v ++ g false k ++
        sparseParseRun f g ⟨false, false, false, 0, k + 1, max m (i + v.length)⟩ rest := by
  induction v generalizing m i with
  | nil =>
    have hmax : max m i = m := by omega
    simp [frame_nil, sparseParseRun, sparseParseEmit, sparseParseStep, sparseBitsOut, hmax]
  | cons b v ih =>
    have hlist : (frame (b :: v)).flatMap (fun c => [true, c]) ++ rest =
        true :: true :: true :: b :: ((frame v).flatMap (fun c => [true, c]) ++ rest) := by
      simp [frame_cons]
    have h1 : sparseParseRun f g ⟨false, false, false, i, k, m⟩
        (true :: true :: true :: b :: ((frame v).flatMap (fun c => [true, c]) ++ rest)) =
        f m k i b ++ sparseParseRun f g ⟨false, false, false, i + 1, k, max m (i + 1)⟩
          ((frame v).flatMap (fun c => [true, c]) ++ rest) := by
      cases b <;>
        simp [sparseParseRun, sparseParseEmit, sparseParseStep, ite_le_succ_eq_max]
    rw [hlist, h1, ih (max m (i + 1)) (i + 1) (by omega)]
    have hmax : max (max m (i + 1)) (i + 1 + v.length) = max m (i + (b :: v).length) := by
      simp only [List.length_cons]; omega
    rw [hmax, sparseBitsOut]
    simp only [List.append_assoc]

private theorem sparseParseRun_frames_fst (m k : ℕ) (vs : List (List Bool)) (rest : List Bool) :
    sparseParseRun f g ⟨false, false, false, 0, k, m⟩
        ((vs.flatMap frame).flatMap (fun b => [true, b]) ++ rest) =
      sparseVecsOut f g false m k vs ++
        sparseParseRun f g
          ⟨false, false, false, 0, k + vs.length, max m (listMax List.length vs)⟩ rest := by
  induction vs generalizing m k with
  | nil => simp [sparseVecsOut, listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.append_assoc,
      sparseParseRun_frame_fst m 0 k v _ (Nat.zero_le m), Nat.zero_add,
      ih (max m v.length) (k + 1), sparseVecsOut, listMax_cons_length, List.length_cons]
    have hk : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have hm : max (max m v.length) (listMax List.length vs) =
        max m (max v.length (listMax List.length vs)) := by omega
    rw [hk, hm]
    simp only [List.append_assoc]

/-- **Extended parser on an encoded instance**: emits the deduplicated outputs of `p.1` followed
by `p.2`, carrying the maximum vector length of `p.1` into `p.2`. -/
theorem sparseParseRun_encOV (p : List (List Bool) × List (List Bool)) :
    sparseParseRun f g sparseInit (encOV p) =
      sparseVecsOut f g false 0 0 p.1 ++
        sparseVecsOut f g true (listMax List.length p.1) p.1.length p.2 := by
  have hl (l : List (List Bool)) : encList encBits l = l.flatMap frame := rfl
  have e : encOV p = (p.1.flatMap frame).flatMap (fun b => [true, b]) ++
      (false :: p.2.flatMap frame ++ []) := by
    simp only [encOV, encPair_apply, frame, hl, List.append_nil, List.append_assoc,
      List.singleton_append]
  have h₁ : sparseParseStep (⟨false, false, false, 0, 0 + p.1.length,
      max 0 (listMax List.length p.1)⟩, false) =
      ⟨true, false, false, 0, p.1.length, listMax List.length p.1⟩ := by
    simp [sparseParseStep]
  have h₂ : sparseParseEmit f g (⟨false, false, false, 0, 0 + p.1.length,
      max 0 (listMax List.length p.1)⟩, false) = [] := by
    simp [sparseParseEmit]
  rw [e, sparseInit, sparseParseRun_frames_fst, List.cons_append, sparseParseRun, h₁, h₂,
    List.nil_append, sparseParseRun_frames_snd]
  simp [sparseParseRun]

end SparseStream

/-! ### Final state of folding `sparseParseStep` over `encOV p` -/

private theorem foldl_sparseParseStep_frame_snd (m i k : ℕ) (v rest : List Bool) (hi : i ≤ m) :
    (frame v ++ rest).foldl (fun s b => sparseParseStep (s, b))
        ⟨true, false, false, i, k, m⟩ =
      rest.foldl (fun s b => sparseParseStep (s, b))
        ⟨true, false, false, 0, k + 1, max m (i + v.length)⟩ := by
  induction v generalizing m i with
  | nil =>
    have hmax : max m i = m := by omega
    simp [frame_nil, sparseParseStep, hmax]
  | cons b v ih =>
    have hstep1 : sparseParseStep (⟨true, false, false, i, k, m⟩, true) =
        ⟨true, false, true, i, k, m⟩ := by simp [sparseParseStep]
    have hstep2 : sparseParseStep (⟨true, false, true, i, k, m⟩, b) =
        ⟨true, false, false, i + 1, k, max m (i + 1)⟩ := by
      simp [sparseParseStep, ite_le_succ_eq_max]
    rw [frame_cons, List.cons_append, List.cons_append, List.foldl_cons, hstep1, List.foldl_cons,
      hstep2, ih (max m (i + 1)) (i + 1) (by omega)]
    have hmax : max (max m (i + 1)) (i + 1 + v.length) = max m (i + (b :: v).length) := by
      simp only [List.length_cons]; omega
    rw [hmax]

private theorem foldl_sparseParseStep_frames_snd (m k : ℕ) (vs : List (List Bool))
    (rest : List Bool) :
    (vs.flatMap frame ++ rest).foldl (fun s b => sparseParseStep (s, b))
        ⟨true, false, false, 0, k, m⟩ =
      rest.foldl (fun s b => sparseParseStep (s, b))
        ⟨true, false, false, 0, k + vs.length, max m (listMax List.length vs)⟩ := by
  induction vs generalizing m k with
  | nil => simp [listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.append_assoc,
      foldl_sparseParseStep_frame_snd m 0 k v _ (Nat.zero_le m), Nat.zero_add,
      ih (max m v.length) (k + 1), listMax_cons_length, List.length_cons]
    have hk : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have hm : max (max m v.length) (listMax List.length vs) =
        max m (max v.length (listMax List.length vs)) := by omega
    rw [hk, hm]

private theorem foldl_sparseParseStep_frame_fst (m i k : ℕ) (v rest : List Bool) (hi : i ≤ m) :
    ((frame v).flatMap (fun b => [true, b]) ++ rest).foldl (fun s b => sparseParseStep (s, b))
        ⟨false, false, false, i, k, m⟩ =
      rest.foldl (fun s b => sparseParseStep (s, b))
        ⟨false, false, false, 0, k + 1, max m (i + v.length)⟩ := by
  induction v generalizing m i with
  | nil =>
    have hmax : max m i = m := by omega
    simp [frame_nil, sparseParseStep, hmax]
  | cons b v ih =>
    have hlist : (frame (b :: v)).flatMap (fun c => [true, c]) ++ rest =
        [true, true, true, b] ++ ((frame v).flatMap (fun c => [true, c]) ++ rest) := by
      simp [frame_cons]
    have h4 : [true, true, true, b].foldl (fun s c => sparseParseStep (s, c))
        ⟨false, false, false, i, k, m⟩ =
        ⟨false, false, false, i + 1, k, max m (i + 1)⟩ := by
      cases b <;> simp [sparseParseStep, ite_le_succ_eq_max]
    rw [hlist, List.foldl_append, h4, ih (max m (i + 1)) (i + 1) (by omega)]
    have hmax : max (max m (i + 1)) (i + 1 + v.length) = max m (i + (b :: v).length) := by
      simp only [List.length_cons]; omega
    rw [hmax]

private theorem foldl_sparseParseStep_frames_fst (m k : ℕ) (vs : List (List Bool))
    (rest : List Bool) :
    ((vs.flatMap frame).flatMap (fun b => [true, b]) ++ rest).foldl
        (fun s b => sparseParseStep (s, b)) ⟨false, false, false, 0, k, m⟩ =
      rest.foldl (fun s b => sparseParseStep (s, b))
        ⟨false, false, false, 0, k + vs.length, max m (listMax List.length vs)⟩ := by
  induction vs generalizing m k with
  | nil => simp [listMax]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.append_assoc,
      foldl_sparseParseStep_frame_fst m 0 k v _ (Nat.zero_le m), Nat.zero_add,
      ih (max m v.length) (k + 1), listMax_cons_length, List.length_cons]
    have hk : k + 1 + vs.length = k + (vs.length + 1) := by omega
    have hm : max (max m v.length) (listMax List.length vs) =
        max m (max v.length (listMax List.length vs)) := by omega
    rw [hk, hm]

/-- Folding `sparseParseStep` over `encOV p` ends with vector counter `p.1.length + p.2.length`
and maximum coordinate length `OV.dim p`. -/
theorem foldl_sparseParseStep_encOV (p : List (List Bool) × List (List Bool)) :
    (encOV p).foldl (fun s b => sparseParseStep (s, b)) sparseInit =
      ⟨true, false, false, 0, p.1.length + p.2.length, OV.dim p⟩ := by
  have hl (l : List (List Bool)) : encList encBits l = l.flatMap frame := rfl
  have e : encOV p = (p.1.flatMap frame).flatMap (fun b => [true, b]) ++
      (false :: p.2.flatMap frame ++ []) := by
    simp only [encOV, encPair_apply, frame, hl, List.append_nil, List.append_assoc,
      List.singleton_append]
  have h₁ : sparseParseStep (⟨false, false, false, 0, 0 + p.1.length,
      max 0 (listMax List.length p.1)⟩, false) =
      ⟨true, false, false, 0, p.1.length, listMax List.length p.1⟩ := by
    simp [sparseParseStep]
  rw [e, sparseInit, foldl_sparseParseStep_frames_fst, List.cons_append, List.foldl_cons, h₁,
    foldl_sparseParseStep_frames_snd]
  simp [OV.dim, listMax_append_length]

/-! ### State-size bounds and quasi-linear complexity of the extended parser -/

private theorem sparseParseStep_bounds (s : SparseParseState) (b : Bool) :
    (sparseParseStep (s, b)).coord + (sparseParseStep (s, b)).vec ≤ s.coord + s.vec + 1 ∧
      (sparseParseStep (s, b)).maxCoord ≤ max s.maxCoord (s.coord + 1) := by
  unfold sparseParseStep
  constructor <;> (split_ifs <;> simp only <;> omega)

private theorem foldl_sparseParseStep_bounds (s : SparseParseState) (l : List Bool) :
    (l.foldl (fun s b => sparseParseStep (s, b)) s).coord +
        (l.foldl (fun s b => sparseParseStep (s, b)) s).vec ≤
      s.coord + s.vec + l.length ∧
    (l.foldl (fun s b => sparseParseStep (s, b)) s).maxCoord ≤
      max s.maxCoord (s.coord + s.vec + l.length) := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    have ⟨h₁, h₂⟩ := sparseParseStep_bounds s b
    have ⟨ih₁, ih₂⟩ := ih (sparseParseStep (s, b))
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem length_encSparseParseState (s : SparseParseState) :
    (encSparseParseState s).length =
      11 + 2 * Nat.size s.coord + 2 * Nat.size s.vec + Nat.size s.maxCoord := by
  enc_len [encSparseParseState_apply, encNat_apply, Nat.size_eq_bits_len, List.length_singleton]

private theorem length_encSparseParseState_streamState_le (x : List Bool) (j : ℕ) :
    (encSparseParseState (streamState sparseInit sparseParseStep x j)).length ≤
      11 + 5 * Nat.size x.length := by
  set st := streamState sparseInit sparseParseStep x j
  have ⟨h₁, h₂⟩ : st.coord + st.vec ≤ (x.take j).length ∧ st.maxCoord ≤ (x.take j).length := by
    have h := foldl_sparseParseStep_bounds sparseInit (x.take j)
    simpa only [st, streamState, sparseInit, Nat.zero_add, Nat.zero_max] using h
  have hlen : (x.take j).length ≤ x.length := by simp
  have ha := Nat.size_le_size (show st.coord ≤ x.length by omega)
  have hb := Nat.size_le_size (show st.vec ≤ x.length by omega)
  have hc := Nat.size_le_size (show st.maxCoord ≤ x.length by omega)
  rw [length_encSparseParseState]
  omega

private theorem length_encPair_sparse_le (s : SparseParseState) (b : Bool) (B : ℕ)
    (hs : (encSparseParseState s).length ≤ B) :
    (encPair encSparseParseState encBool (s, b)).length + 1 ≤ 2 * B + 3 := by
  rw [length_encPair, encBool_apply, List.length_singleton]
  dsimp only
  omega

open ComputableInPolyTime in
/-- One transition of the extended parser is computable in polynomial time. -/
theorem computableInPolyTime_sparseParseStep :
    ComputableInPolyTime sparseParseStep
      (encPair encSparseParseState encBool) encSparseParseState := by
  unfold sparseParseStep
  fun_prop

open ComputableInPolyTime in
/-- One emission round of the extended parser is computable in polynomial time when `f` and `g`
are. -/
theorem computableInPolyTime_sparseParseEmit {β : Type} {enc : β ↪ List Bool}
    {f : ℕ → ℕ → ℕ → Bool → List β} {g : Bool → ℕ → List β}
    (hf : ComputableInPolyTime
      (fun p : SparseParseState × Bool => f p.1.maxCoord p.1.vec p.1.coord p.2)
      (encPair encSparseParseState encBool) (encList enc))
    (hg : ComputableInPolyTime
      (fun p : SparseParseState × Bool => g p.1.side p.1.vec)
      (encPair encSparseParseState encBool) (encList enc)) :
    ComputableInPolyTime (sparseParseEmit f g)
      (encPair encSparseParseState encBool) (encList enc) := by
  have hnil : ComputableInPolyTime (fun _ : SparseParseState × Bool => ([] : List β))
      (encPair encSparseParseState encBool) (encList enc) := by fun_prop
  have hc₁ : ComputableInPolyTime
      (fun p : SparseParseState × Bool => !p.1.side && !p.1.inOuter)
      (encPair encSparseParseState encBool) encBool := by fun_prop
  have hc₂ : ComputableInPolyTime (fun p : SparseParseState × Bool => p.1.inBit)
      (encPair encSparseParseState encBool) encBool := by fun_prop
  have hc₃ : ComputableInPolyTime (fun p : SparseParseState × Bool => p.2)
      (encPair encSparseParseState encBool) encBool := by fun_prop
  exact ite' hc₁ hnil (ite' hc₂ hf (ite' hc₃ hnil hg))

open ComputableInPolyTime in
/-- **One pass of the extended parser** runs within time `O((L + 1) (log L + 1) ^ D)` on inputs
of length `L`, when its round emissions are computable in polynomial time. -/
theorem computableInO_sparseParseRun {β : Type} {enc : β ↪ List Bool}
    {f : ℕ → ℕ → ℕ → Bool → List β} {g : Bool → ℕ → List β} (fin : List β)
    (hfg : ComputableInPolyTime (sparseParseEmit f g)
      (encPair encSparseParseState encBool) (encList enc)) :
    ∃ D, ComputableInO
      (fun x : List Bool => sparseParseRun f g sparseInit x ++ fin)
      encBits (encList enc) (fun x => (x.length + 1) * (Nat.size x.length + 1) ^ D)
      fun x => (x.length + 1) * (Nat.size x.length + 1) ^ D := by
  obtain ⟨dN, _, hN_deg⟩ := computableInPolyTime_sparseParseStep.exists_degree
  obtain ⟨tN, sN, ⟨cN, htN⟩, ⟨cN', hsN⟩, hN⟩ := Internal.NormalForm.degree hN_deg
  obtain ⟨dE, _, hE_deg⟩ := hfg.exists_degree
  obtain ⟨tE, sE, ⟨cE, htE⟩, ⟨cE', hsE⟩, hE⟩ := Internal.NormalForm.degree hE_deg
  obtain ⟨cI, hI⟩ := computableInTimeAndSpace_of_const (α := List Bool) (encIn := encBits)
    (encOut := encSparseParseState) sparseInit
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := SparseParseState)
    (encIn := encSparseParseState) (encOut := encList enc) fin
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  have hI' : ComputableTidilyInTimeAndSpace (fun _ : List Bool => sparseInit)
      encBits encSparseParseState (fun _ => 2 * cI + 2) (fun _ => 0) :=
    hI.computableTidilyInTimeAndSpace
  have hF' : ComputableTidilyInTimeAndSpace (fun _ : SparseParseState => fin)
      encSparseParseState (encList enc) (fun _ => 2 * cF + 2) (fun _ => 0) :=
    hF.computableTidilyInTimeAndSpace
  have hpow (x : List Bool) (d : ℕ) (hd : d ≤ dN + dE + 1) :
      (2 * (11 + 5 * Nat.size x.length) + 3) ^ d ≤
        25 ^ d * (Nat.size x.length + 1) ^ (dN + dE + 1) :=
    calc (2 * (11 + 5 * Nat.size x.length) + 3) ^ d
        ≤ (25 * (Nat.size x.length + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 25 ^ d * (Nat.size x.length + 1) ^ d := Nat.mul_pow _ _ _
      _ ≤ 25 ^ d * (Nat.size x.length + 1) ^ (dN + dE + 1) := by gcongr
  have hround (x : List Bool) (j : ℕ) (hj : j < x.length) (c₁ c₂ : ℕ)
      (u₁ u₂ : SparseParseState × Bool → ℕ)
      (h₁ : ∀ a, u₁ a ≤ c₁ * ((encPair encSparseParseState encBool a).length + 1) ^ dN)
      (h₂ : ∀ a, u₂ a ≤ c₂ * ((encPair encSparseParseState encBool a).length + 1) ^ dE) :
      u₁ (streamState sparseInit sparseParseStep x j, x[j]) +
        u₂ (streamState sparseInit sparseParseStep x j, x[j]) ≤
      c₁ * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN +
        c₂ * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dE := by
    have e := length_encPair_sparse_le (streamState sparseInit sparseParseStep x j) x[j]
      (11 + 5 * Nat.size x.length) (length_encSparseParseState_streamState_le x j)
    exact Nat.add_le_add ((h₁ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)))
      ((h₂ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)))
  obtain ⟨c, h⟩ := ComputableTidilyInTimeAndSpace.streamFold reader (fun b => [b])
    (fun _ => List.cons_ne_nil _ _) (fun a rest => by simp [reader, InputReader.read])
    (encA := encBool) (fun x => x) (fun x => by simp) hI' hN hE hF'
    (g := fun x : List Bool => sparseParseRun f g sparseInit x ++ fin)
    (fun x => by rw [encList_append, streamEmit_eq_sparseParseRun])
    (tMax := fun x => cN * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN +
      cE * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dE)
    (sMax := fun x => cN' * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN +
      cE' * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dE)
    (lMax := fun x => 11 + 5 * Nat.size x.length)
    (fun x j hj => hround x j hj cN cE tN tE htN htE)
    (fun x j hj => hround x j hj cN' cE' sN sE hsN hsE)
    (fun x j _ => length_encSparseParseState_streamState_le x j)
    (fun x j hj => by rw [encBool_apply, List.length_singleton]; omega)
  set M := cN * 25 ^ dN + cE * 25 ^ dE + cN' * 25 ^ dN + cE' * 25 ^ dE
  have key (L Y t l a b : ℕ) (hY : 1 ≤ Y) (ht : t ≤ M * Y) (hl : l ≤ 11 * Y) :
      a + b + L + L * (t + l + 1) + l + 1 ≤ (a + b + M + 50) * ((L + 1) * Y + 1) := by
    nlinarith [Nat.mul_le_mul_left L ht, Nat.mul_le_mul_left L hl, Nat.mul_le_mul_left L hY]
  have hY (x : List Bool) : 1 ≤ (Nat.size x.length + 1) ^ (dN + dE + 1) :=
    Nat.one_le_pow _ _ (by omega)
  have hl (x : List Bool) : 11 + 5 * Nat.size x.length ≤
      11 * (Nat.size x.length + 1) ^ (dN + dE + 1) := by
    have := Nat.le_self_pow (show dN + dE + 1 ≠ 0 by omega) (Nat.size x.length + 1)
    omega
  have hlin (a b : ℕ) (hab : a * 25 ^ dN + b * 25 ^ dE ≤ M) (x : List Bool) :
      a * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN +
        b * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dE ≤
        M * (Nat.size x.length + 1) ^ (dN + dE + 1) := by
    have h₁ := Nat.mul_le_mul_left a (hpow x dN (by omega))
    have h₂ := Nat.mul_le_mul_left b (hpow x dE (by omega))
    have h₃ := Nat.mul_le_mul_right ((Nat.size x.length + 1) ^ (dN + dE + 1)) hab
    simp only [Nat.add_mul, Nat.mul_assoc] at h₁ h₂ h₃
    omega
  have ht := hlin cN cE (by simp only [M]; omega)
  have hs := hlin cN' cE' (by simp only [M]; omega)
  refine ⟨dN + dE + 1, ComputableInO.of_bounds
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace h)
    (c * (2 * cI + 2 + (2 * cF + 2) + M + 50)) (fun x => ?_) (fun x => ?_)
    (fun x => ((ComputableTidilyInTimeAndSpace.computableInTimeAndSpace h).length_le x).trans ?_)⟩
  · rw [Nat.mul_assoc, encBits_apply]
    exact Nat.mul_le_mul_left _ (key _ _ _ _ _ _ (hY x) (ht x) (hl x))
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have h₁ := hs x
    have h₂ := hl x
    have h₃ := hY x
    have h₄ : (Nat.size x.length + 1) ^ (dN + dE + 1) ≤
        (x.length + 1) * (Nat.size x.length + 1) ^ (dN + dE + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    nlinarith
  · rw [Nat.mul_assoc, encBits_apply]
    exact Nat.mul_le_mul_left _ (key _ _ _ _ _ _ (hY x) (ht x) (hl x))

/-- **Computing dimension and vector count in quasi-linear time**: a single streaming pass over
`encOV p` computes `(OV.dim p, p.1.length + p.2.length)` within time `O((L + 1) (log L + 1) ^ D)`.
-/
theorem exists_computableInO_dimAndCount :
    ∃ D : ℕ, ComputableInO
      (fun p : List (List Bool) × List (List Bool) => (OV.dim p, p.1.length + p.2.length))
      encOV (encPair encNat encNat)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D) := by
  obtain ⟨dN, _, hN_deg⟩ := computableInPolyTime_sparseParseStep.exists_degree
  obtain ⟨⟨tN, sN, ⟨cN, htN⟩, ⟨cN', hsN⟩, hN⟩, _⟩ := hN_deg
  have hfold := hN.foldl_bits_stream (step := fun s b => sparseParseStep (s, b)) sparseInit
    (R := fun x => cN * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN)
    (Q := fun x => cN' * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN)
    (B := fun x => 11 + 5 * Nat.size x.length)
    (fun x i hi => by
      have e := length_encPair_sparse_le
        ((x.take i).foldl (fun s b => sparseParseStep (s, b)) sparseInit) x[i]
        (11 + 5 * Nat.size x.length) (length_encSparseParseState_streamState_le x i)
      exact (htN _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)))
    (fun x i hi => by
      have e := length_encPair_sparse_le
        ((x.take i).foldl (fun s b => sparseParseStep (s, b)) sparseInit) x[i]
        (11 + 5 * Nat.size x.length) (length_encSparseParseState_streamState_le x i)
      exact (hsN _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)))
    (fun x i _ => length_encSparseParseState_streamState_le x i)
  obtain ⟨cF, hF⟩ := hfold
  set M := (cN + cN') * 25 ^ dN + 50
  have hpow (x : List Bool) :
      (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN ≤
        25 ^ dN * (Nat.size x.length + 1) ^ (dN + 1) :=
    calc (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN
        ≤ (25 * (Nat.size x.length + 1)) ^ dN := Nat.pow_le_pow_left (by omega) dN
      _ = 25 ^ dN * (Nat.size x.length + 1) ^ dN := Nat.mul_pow _ _ _
      _ ≤ 25 ^ dN * (Nat.size x.length + 1) ^ (dN + 1) := by gcongr; omega
  have hfoldO : ComputableInO
      (fun x : List Bool => x.foldl (fun s b => sparseParseStep (s, b)) sparseInit)
      encBits encSparseParseState
      (fun x => (x.length + 1) * (Nat.size x.length + 1) ^ (dN + 1))
      (fun x => (x.length + 1) * (Nat.size x.length + 1) ^ (dN + 1)) := by
    refine ComputableInO.of_bounds hF (cF * (M + 100)) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    · have hp := hpow x
      have hY : 1 ≤ (Nat.size x.length + 1) ^ (dN + 1) := Nat.one_le_pow _ _ (by omega)
      have hB : 11 + 5 * Nat.size x.length ≤ 11 * (Nat.size x.length + 1) ^ (dN + 1) := by
        have := Nat.le_self_pow (show dN + 1 ≠ 0 by omega) (Nat.size x.length + 1)
        omega
      have hR : cN * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN ≤
          M * (Nat.size x.length + 1) ^ (dN + 1) := by
        have h1 := Nat.mul_le_mul_left cN hp
        have h2 : cN * 25 ^ dN ≤ M := by simp only [M, Nat.add_mul]; omega
        nlinarith [Nat.mul_le_mul_right ((Nat.size x.length + 1) ^ (dN + 1)) h2]
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left cF
      nlinarith [Nat.mul_le_mul_left x.length hR, Nat.mul_le_mul_left x.length hB,
        Nat.mul_le_mul_left x.length hY]
    · have hp := hpow x
      have hY : 1 ≤ (Nat.size x.length + 1) ^ (dN + 1) := Nat.one_le_pow _ _ (by omega)
      have hB : 11 + 5 * Nat.size x.length ≤ 11 * (Nat.size x.length + 1) ^ (dN + 1) := by
        have := Nat.le_self_pow (show dN + 1 ≠ 0 by omega) (Nat.size x.length + 1)
        omega
      have hQ : cN' * (2 * (11 + 5 * Nat.size x.length) + 3) ^ dN ≤
          M * (Nat.size x.length + 1) ^ (dN + 1) := by
        have h1 := Nat.mul_le_mul_left cN' hp
        have h2 : cN' * 25 ^ dN ≤ M := by simp only [M, Nat.add_mul]; omega
        nlinarith [Nat.mul_le_mul_right ((Nat.size x.length + 1) ^ (dN + 1)) h2]
      have hY' : (Nat.size x.length + 1) ^ (dN + 1) ≤
          (x.length + 1) * (Nat.size x.length + 1) ^ (dN + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left cF
      nlinarith
    · have hl := length_encSparseParseState_streamState_le x x.length
      simp only [streamState, List.take_length] at hl
      have hB : 11 + 5 * Nat.size x.length ≤ 11 * (Nat.size x.length + 1) ^ (dN + 1) := by
        have := Nat.le_self_pow (show dN + 1 ≠ 0 by omega) (Nat.size x.length + 1)
        omega
      have hY' : (Nat.size x.length + 1) ^ (dN + 1) ≤
          (x.length + 1) * (Nat.size x.length + 1) ^ (dN + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hcF : 1 ≤ cF := by
        rcases Nat.eq_zero_or_pos cF with rfl | hpos
        · exfalso
          have hlen := hF.length_le []
          simp only [Nat.zero_mul, Nat.le_zero] at hlen
          have hne : (encSparseParseState sparseInit).length ≠ 0 := by
            rw [length_encSparseParseState]; omega
          exact hne hlen
        · exact hpos
      have h11 : 11 ≤ cF * (M + 100) := by
        have hM : 11 ≤ M + 100 := by simp only [M]; omega
        exact hM.trans (Nat.le_mul_of_pos_left _ hcF)
      set A := (x.length + 1) * (Nat.size x.length + 1) ^ (dN + 1)
      calc (encSparseParseState _).length
          ≤ 11 * A := hl.trans (hB.trans (Nat.mul_le_mul_left 11 hY'))
        _ ≤ cF * (M + 100) * (A + 1) := Nat.mul_le_mul h11 (Nat.le_succ A)
  have hproj : ComputableInDegree
      (fun s : SparseParseState => (s.maxCoord, s.vec))
      encSparseParseState (encPair encNat encNat) 1 1 :=
    encSparseParseState_maxCoord_deg.prod encSparseParseState_vec_deg
  have hcomp := (hproj.inO_one.comp hfoldO).of_encIn_eq (encD := encOV) (fun p => encOV p)
    (fun _ => rfl)
  obtain ⟨cL, hcL⟩ := hfoldO.length_le
  have hfinal : ComputableInO
      (fun p : List (List Bool) × List (List Bool) => (OV.dim p, p.1.length + p.2.length))
      encOV (encPair encNat encNat)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ (dN + 1))
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ (dN + 1)) := by
    have heq : (fun p : List (List Bool) × List (List Bool) =>
          (OV.dim p, p.1.length + p.2.length)) =
        (fun s : SparseParseState => (s.maxCoord, s.vec)) ∘
          (fun x : List Bool => x.foldl (fun s b => sparseParseStep (s, b)) sparseInit) ∘
          encOV := by
      funext p
      simp only [Function.comp_apply, foldl_sparseParseStep_encOV]
    rw [heq]
    refine hcomp.mono (cL + 2) (fun p => ?_) (fun p => ?_)
    · have hl := hcL (encOV p)
      set A := ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ (dN + 1)
      have hdist : (cL + 2) * (A + 1) = cL * (A + 1) + 2 * A + 2 := by ring
      simp only [Function.comp_apply] at hl ⊢
      omega
    · have hl := hcL (encOV p)
      set A := ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ (dN + 1)
      have hdist : (cL + 2) * (A + 1) = cL * (A + 1) + 2 * A + 2 := by ring
      simp only [Function.comp_apply] at hl ⊢
      omega
  exact ⟨dN + 1, hfinal⟩

/-! ### Deduplicated sparse diameter gadget -/

namespace Diameter

/-- Coordinate vertex emitted only on the first occurrence of coordinate `i` (`m ≤ i`). -/
def sparseBitVertices (m _k i : ℕ) (_b : Bool) : List ℕ :=
  if m ≤ i then [coordVertex i] else []

/-- Edges emitted for bit `b` at coordinate `i` of vector `k`: hub edges to `coordVertex i` on
its first occurrence (`m ≤ i`), and the incidence edge `(coordVertex i, vecVertex k)` when `b` is
`true`. -/
def sparseBitEdges (m k i : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  (if m ≤ i then [(0, coordVertex i), (1, coordVertex i)] else []) ++
    if b then [(coordVertex i, vecVertex k)] else []

end Diameter

open Diameter

/-- **Deduplicated graph diameter gadget**: isomorphic to `OV.toDiameter p`, with duplicate-free
vertex and edge lists of size `|V| = OV.dim p + N + 4` and `|E| ≤ 2 d + N (d + 1) + 5`. -/
def toSparseDiameter (p : List (List Bool) × List (List Bool)) : Graph :=
  ⟨sparseVecsOut sparseBitVertices endVertices false 0 0 p.1 ++
      sparseVecsOut sparseBitVertices endVertices true (listMax List.length p.1) p.1.length p.2 ++
      constVertices,
    sparseVecsOut sparseBitEdges endEdges false 0 0 p.1 ++
      sparseVecsOut sparseBitEdges endEdges true (listMax List.length p.1) p.1.length p.2 ++
      constEdges⟩

/-! ### Exact vertex list properties of `toSparseDiameter` -/

private theorem sparseBitsOut_vertices_spec (m k i : ℕ) (v : List Bool) (hi : i ≤ m) :
    (∀ x, x ∈ sparseBitsOut (fun m' => sparseBitVertices m' k) m i v ↔
        ∃ c, m ≤ c ∧ c < i + v.length ∧ x = coordVertex c) ∧
      (sparseBitsOut (fun m' => sparseBitVertices m' k) m i v).length =
        max m (i + v.length) - m ∧
      (sparseBitsOut (fun m' => sparseBitVertices m' k) m i v).Nodup := by
  induction v generalizing m i with
  | nil =>
    refine ⟨fun x => ?_, by simp [sparseBitsOut]; omega, by simp [sparseBitsOut]⟩
    simp only [sparseBitsOut, List.not_mem_nil, List.length_nil, Nat.add_zero, false_iff,
      not_exists, not_and]
    intro c hc hlt
    omega
  | cons b v ih =>
    simp only [sparseBitsOut, sparseBitVertices, List.length_cons]
    obtain ⟨hmem, hlen, hnodup⟩ := ih (max m (i + 1)) (i + 1) (by omega)
    by_cases hmi : m ≤ i
    · have heq : m = i := by omega
      subst heq
      have hmax : max m (m + 1) = m + 1 := by omega
      simp only [le_refl, ↓reduceIte, hmax, List.singleton_append] at hmem hlen hnodup ⊢
      refine ⟨fun x => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨c, hc1, hc2, rfl⟩)
          · exact ⟨m, le_rfl, by omega, rfl⟩
          · exact ⟨c, by omega, by omega, rfl⟩
        · rintro ⟨c, hc1, hc2, rfl⟩
          by_cases hcm : c = m
          · exact Or.inl (by subst hcm; rfl)
          · exact Or.inr ⟨c, by omega, by omega, rfl⟩
      · simp only [List.length_cons, hlen]
        omega
      · rw [List.nodup_cons]
        refine ⟨fun h => ?_, hnodup⟩
        obtain ⟨c, hc1, _, hcv⟩ := (hmem (coordVertex m)).mp h
        simp only [coordVertex] at hcv
        omega
    · have hmax : max m (i + 1) = m := by omega
      simp only [hmi, ↓reduceIte, List.nil_append, hmax] at hmem hlen hnodup ⊢
      refine ⟨fun x => ?_, ?_, hnodup⟩
      · simp only [hmem]
        exact exists_congr fun c => by omega
      · rw [hlen]
        have h1 : i + 1 + v.length = i + (v.length + 1) := by omega
        rw [h1]

private theorem sparseVecsOut_vertices_spec (side : Bool) (m k : ℕ) (vs : List (List Bool)) :
    (∀ x, x ∈ sparseVecsOut sparseBitVertices endVertices side m k vs ↔
        (∃ c, m ≤ c ∧ c < max m (listMax List.length vs) ∧ x = coordVertex c) ∨
        (∃ j < vs.length, x = vecVertex (k + j))) ∧
      (sparseVecsOut sparseBitVertices endVertices side m k vs).length =
        (max m (listMax List.length vs) - m) + vs.length ∧
      (sparseVecsOut sparseBitVertices endVertices side m k vs).Nodup := by
  induction vs generalizing m k with
  | nil =>
    refine ⟨fun x => ?_, by simp [sparseVecsOut, listMax], by simp [sparseVecsOut]⟩
    simp only [sparseVecsOut, List.not_mem_nil, listMax, List.map_nil, List.foldr_nil,
      List.length_nil, false_iff, not_or, not_exists, not_and]
    exact ⟨fun c hc hlt _ => by omega, fun j hj _ => by omega⟩
  | cons v vs ih =>
    simp only [sparseVecsOut, endVertices, List.length_cons, listMax_cons_length]
    obtain ⟨hb_mem, hb_len, hb_nodup⟩ := sparseBitsOut_vertices_spec m k 0 v (Nat.zero_le m)
    obtain ⟨hr_mem, hr_len, hr_nodup⟩ := ih (max m v.length) (k + 1)
    simp only [Nat.zero_add] at hb_mem hb_len
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, hb_mem, hr_mem]
      constructor
      · rintro ((⟨c, hc1, hc2, rfl⟩ | rfl) | (⟨c, hc1, hc2, rfl⟩ | ⟨j, hj, rfl⟩))
        · exact Or.inl ⟨c, hc1, by omega, rfl⟩
        · exact Or.inr ⟨0, by omega, by simp⟩
        · exact Or.inl ⟨c, by omega, by omega, rfl⟩
        · exact Or.inr ⟨j + 1, by omega, by congr 1; omega⟩
      · rintro (⟨c, hc1, hc2, rfl⟩ | ⟨j, hj, rfl⟩)
        · by_cases hcv : c < v.length
          · exact Or.inl (Or.inl ⟨c, hc1, hcv, rfl⟩)
          · exact Or.inr (Or.inl ⟨c, by omega, by omega, rfl⟩)
        · rcases j with _ | j
          · exact Or.inl (Or.inr (by simp))
          · exact Or.inr (Or.inr ⟨j, by omega, by congr 1; omega⟩)
    · simp only [List.length_append, List.length_singleton, hb_len, hr_len]
      omega
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hb_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩, hr_nodup,
        fun x hx y hy hxy => ?_⟩
      · subst hxy
        simp only [List.mem_singleton] at hy
        obtain ⟨c, -, -, hcv⟩ := (hb_mem x).mp hx
        simp only [coordVertex, vecVertex] at hcv hy
        omega
      · subst hxy
        simp only [List.mem_append, List.mem_singleton, hb_mem] at hx
        rcases (hr_mem x).mp hy with ⟨c', hc'1, -, hcv'⟩ | ⟨j, -, hv'⟩
        · rcases hx with ⟨c, -, hc2, hcv⟩ | hvk
          · simp only [coordVertex] at hcv hcv'; omega
          · simp only [coordVertex, vecVertex] at hcv' hvk; omega
        · rcases hx with ⟨c, -, -, hcv⟩ | hvk
          · simp only [coordVertex, vecVertex] at hcv hv'; omega
          · simp only [vecVertex] at hvk hv'; omega

private theorem mem_exists_lt_listMax_iff {l : List (List Bool)} {c : ℕ} :
    c < listMax List.length l ↔ ∃ v ∈ l, c < v.length := by
  induction l with
  | nil => simp [listMax]
  | cons v vs ih =>
    simp only [listMax_cons_length, List.mem_cons, exists_eq_or_imp, lt_max_iff, ih]

/-- `toSparseDiameter p` has the exact same declared vertex set as `toDiameter p`. -/
theorem mem_vertices_toSparseDiameter_iff (p : List (List Bool) × List (List Bool)) {v : ℕ} :
    v ∈ (toSparseDiameter p).vertices ↔ v ∈ (toDiameter p).vertices := by
  obtain ⟨h1_mem, -, -⟩ := sparseVecsOut_vertices_spec false 0 0 p.1
  obtain ⟨h2_mem, -, -⟩ :=
    sparseVecsOut_vertices_spec true (listMax List.length p.1) p.1.length p.2
  simp only [toSparseDiameter, toDiameter, List.mem_append, h1_mem, h2_mem, mem_vecsOut,
    bitVertices, endVertices, List.mem_singleton, Nat.zero_add, Nat.zero_le, true_and,
    Nat.zero_max]
  constructor
  · rintro (((⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨c, hc1, hc2, rfl⟩ | ⟨j, hj, rfl⟩)) | hc)
    · obtain ⟨w, hw, hcw⟩ := mem_exists_lt_listMax_iff.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact Or.inl (Or.inl ⟨j, hj, Or.inl ⟨c, hcw, rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨j, hj, Or.inr rfl⟩)
    · have hc' : c < listMax List.length p.2 := by omega
      obtain ⟨w, hw, hcw⟩ := mem_exists_lt_listMax_iff.mp hc'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact Or.inl (Or.inr ⟨j, hj, Or.inl ⟨c, hcw, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr rfl⟩)
    · exact Or.inr hc
  · rintro ((⟨j, hj, ⟨c, hc, rfl⟩ | rfl⟩ | ⟨j, hj, ⟨c, hc, rfl⟩ | rfl⟩) | hc)
    · have hlt : c < listMax List.length p.1 :=
        mem_exists_lt_listMax_iff.mpr ⟨p.1[j], List.getElem_mem hj, hc⟩
      exact Or.inl (Or.inl (Or.inl ⟨c, hlt, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩))
    · by_cases h1 : c < listMax List.length p.1
      · exact Or.inl (Or.inl (Or.inl ⟨c, h1, rfl⟩))
      · have hlt2 : c < listMax List.length p.2 :=
          mem_exists_lt_listMax_iff.mpr ⟨p.2[j], List.getElem_mem hj, hc⟩
        exact Or.inl (Or.inr (Or.inl ⟨c, by omega, by omega, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨j, hj, rfl⟩))
    · exact Or.inr hc

/-- The vertex list of `toSparseDiameter p` is duplicate-free. -/
theorem toSparseDiameter_vertices_nodup (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).vertices.Nodup := by
  obtain ⟨h1_mem, -, h1_nd⟩ := sparseVecsOut_vertices_spec false 0 0 p.1
  obtain ⟨h2_mem, -, h2_nd⟩ :=
    sparseVecsOut_vertices_spec true (listMax List.length p.1) p.1.length p.2
  simp only [toSparseDiameter, List.nodup_append]
  refine ⟨⟨h1_nd, h2_nd, fun x hx y hy hxy => ?_⟩, by decide, fun x hx y hy hxy => ?_⟩
  · subst hxy
    rcases (h1_mem x).mp hx with ⟨c, -, hc2, hcv⟩ | ⟨j, hj, hvv⟩ <;>
      rcases (h2_mem x).mp hy with ⟨c', hc'1, -, hcv'⟩ | ⟨j', -, hvv'⟩
    · simp only [coordVertex, Nat.zero_max] at hcv hcv' hc2; omega
    · simp only [coordVertex, vecVertex] at hcv hvv'; omega
    · simp only [coordVertex, vecVertex] at hvv hcv'; omega
    · simp only [vecVertex] at hvv hvv'; omega
  · subst hxy
    simp only [constVertices, List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · rcases (h1_mem x).mp hx with ⟨c, -, -, hcv⟩ | ⟨j, -, hvv⟩
      · simp only [coordVertex] at hcv; omega
      · simp only [vecVertex] at hvv; omega
    · rcases (h2_mem x).mp hx with ⟨c, -, -, hcv⟩ | ⟨j, -, hvv⟩
      · simp only [coordVertex] at hcv; omega
      · simp only [vecVertex] at hvv; omega

/-- Exact vertex count of `toSparseDiameter p`: `OV.dim p + p.1.length + p.2.length + 4`. -/
theorem length_toSparseDiameter_vertices (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).vertices.length = OV.dim p + p.1.length + p.2.length + 4 := by
  obtain ⟨-, h1_len, -⟩ := sparseVecsOut_vertices_spec false 0 0 p.1
  obtain ⟨-, h2_len, -⟩ :=
    sparseVecsOut_vertices_spec true (listMax List.length p.1) p.1.length p.2
  simp only [toSparseDiameter, List.length_append, h1_len, h2_len, constVertices,
    List.length_cons, List.length_nil, OV.dim, listMax_append_length]
  omega

/-! ### Exact edge list properties of `toSparseDiameter` -/

private theorem sparseBitsOut_edges_spec (m k i : ℕ) (v : List Bool) (hi : i ≤ m) :
    (∀ e, e ∈ sparseBitsOut (fun m' => sparseBitEdges m' k) m i v ↔
        (∃ c, m ≤ c ∧ c < i + v.length ∧ (e = (0, coordVertex c) ∨ e = (1, coordVertex c))) ∨
        (∃ j, ∃ hj : j < v.length, v[j] = true ∧ e = (coordVertex (i + j), vecVertex k))) ∧
      (sparseBitsOut (fun m' => sparseBitEdges m' k) m i v).length ≤
        2 * (max m (i + v.length) - m) + v.length ∧
      (sparseBitsOut (fun m' => sparseBitEdges m' k) m i v).Nodup := by
  induction v generalizing m i with
  | nil =>
    refine ⟨fun e => ?_, by simp [sparseBitsOut], by simp [sparseBitsOut]⟩
    simp only [sparseBitsOut, List.not_mem_nil, List.length_nil, Nat.add_zero, false_iff,
      not_or, not_exists, not_and]
    exact ⟨fun c hc hlt => by omega, fun j hj => by omega⟩
  | cons b v ih =>
    simp only [sparseBitsOut, sparseBitEdges, List.length_cons]
    obtain ⟨hmem, hlen, hnodup⟩ := ih (max m (i + 1)) (i + 1) (by omega)
    have hstep_mem : ∀ e, e ∈ sparseBitsOut (fun m' => sparseBitEdges m' k) m i (b :: v) ↔
        (∃ c, m ≤ c ∧ c < i + (v.length + 1) ∧
          (e = (0, coordVertex c) ∨ e = (1, coordVertex c))) ∨
        (∃ j, ∃ hj : j < v.length + 1,
          (b :: v)[j] = true ∧ e = (coordVertex (i + j), vecVertex k)) := by
      intro e
      simp only [sparseBitsOut, sparseBitEdges, List.mem_append, hmem]
      constructor
      · rintro ((h1 | h2) | (⟨c, hc1, hc2, hce⟩ | ⟨j, hj, hbj, hje⟩))
        · split_ifs at h1 with hmi
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            exact Or.inl ⟨i, hmi, by omega, h1⟩
          · simp at h1
        · split_ifs at h2 with hb
          · simp only [List.mem_singleton] at h2
            exact Or.inr ⟨0, by omega, by simpa using hb, by simpa using h2⟩
          · simp at h2
        · exact Or.inl ⟨c, by omega, by omega, hce⟩
        · exact Or.inr ⟨j + 1, by omega, by simpa using hbj,
            by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hje⟩
      · rintro (⟨c, hc1, hc2, hce⟩ | ⟨j, hj, hbj, hje⟩)
        · by_cases hci : c = i
          · subst hci
            refine Or.inl (Or.inl ?_)
            simp only [hc1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
            exact hce
          · exact Or.inr (Or.inl ⟨c, by omega, by omega, hce⟩)
        · rcases j with _ | j
          · simp only [List.getElem_cons_zero, Nat.add_zero] at hbj hje
            refine Or.inl (Or.inr ?_)
            simp [hbj, hje]
          · simp only [List.getElem_cons_succ] at hbj
            exact Or.inr (Or.inr ⟨j, by omega, hbj,
              by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hje⟩)
    refine ⟨hstep_mem, ?_, ?_⟩
    · simp only [List.length_append]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨?_, ?_, fun e he e' he' hee' => ?_⟩, hnodup, fun e he e' he' hee' => ?_⟩
      · split_ifs
        · simp [List.nodup_cons]
        · exact List.nodup_nil
      · split_ifs
        · exact List.nodup_singleton _
        · exact List.nodup_nil
      · subst hee'
        split_ifs at he he' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
        rcases he with rfl | rfl <;>
          simp only [Prod.mk.injEq, coordVertex] at he' <;> omega
      · subst hee'
        simp only [List.mem_append] at he
        rcases (hmem e).mp he' with ⟨c, hc1, -, rfl | rfl⟩ | ⟨j, -, -, rfl⟩
        · rcases he with h1 | h2
          · split_ifs at h1 with hmi
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                coordVertex] at h1
              omega
            · simp at h1
          · split_ifs at h2 with hb
            · simp only [List.mem_singleton, Prod.mk.injEq, coordVertex] at h2; omega
            · simp at h2
        · rcases he with h1 | h2
          · split_ifs at h1 with hmi
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                coordVertex] at h1
              omega
            · simp at h1
          · split_ifs at h2 with hb
            · simp only [List.mem_singleton, Prod.mk.injEq, coordVertex] at h2; omega
            · simp at h2
        · rcases he with h1 | h2
          · split_ifs at h1 with hmi
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                coordVertex] at h1
              omega
            · simp at h1
          · split_ifs at h2 with hb
            · simp only [List.mem_singleton, Prod.mk.injEq, coordVertex] at h2; omega
            · simp at h2

private theorem sparseVecsOut_edges_spec (side : Bool) (m k : ℕ) (vs : List (List Bool)) :
    (∀ e, e ∈ sparseVecsOut sparseBitEdges endEdges side m k vs ↔
        (∃ c, m ≤ c ∧ c < max m (listMax List.length vs) ∧
          (e = (0, coordVertex c) ∨ e = (1, coordVertex c))) ∨
        (∃ j, ∃ hj : j < vs.length,
          (∃ i, ∃ hi : i < vs[j].length,
            vs[j][i] = true ∧ e = (coordVertex i, vecVertex (k + j))) ∨
          e = (sideVertex side, vecVertex (k + j)))) ∧
      (sparseVecsOut sparseBitEdges endEdges side m k vs).length ≤
        2 * (max m (listMax List.length vs) - m) +
          vs.length * (max m (listMax List.length vs) + 1) ∧
      (sparseVecsOut sparseBitEdges endEdges side m k vs).Nodup := by
  induction vs generalizing m k with
  | nil =>
    refine ⟨fun e => ?_, by simp [sparseVecsOut, listMax], by simp [sparseVecsOut]⟩
    simp only [sparseVecsOut, List.not_mem_nil, listMax, List.map_nil, List.foldr_nil,
      List.length_nil, false_iff, not_or, not_exists, not_and]
    exact ⟨fun c hc hlt => by omega, fun j hj => by omega⟩
  | cons v vs ih =>
    simp only [sparseVecsOut, endEdges, List.length_cons, listMax_cons_length]
    obtain ⟨hb_mem, hb_len, hb_nodup⟩ := sparseBitsOut_edges_spec m k 0 v (Nat.zero_le m)
    obtain ⟨hr_mem, hr_len, hr_nodup⟩ := ih (max m v.length) (k + 1)
    simp only [Nat.zero_add] at hb_mem hb_len
    refine ⟨fun e => ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, hb_mem, hr_mem]
      constructor
      · rintro (((⟨c, hc1, hc2, hce⟩ | ⟨i, hi, hbi, rfl⟩) | rfl) |
          (⟨c, hc1, hc2, hce⟩ | ⟨j, hj, ⟨i, hi, hbi, rfl⟩ | rfl⟩))
        · exact Or.inl ⟨c, hc1, by omega, hce⟩
        · exact Or.inr ⟨0, by omega, Or.inl ⟨i, by simpa using hi, by simpa using hbi, by simp⟩⟩
        · exact Or.inr ⟨0, by omega, Or.inr (by simp)⟩
        · exact Or.inl ⟨c, by omega, by omega, hce⟩
        · exact Or.inr ⟨j + 1, by omega, Or.inl ⟨i, by simpa using hi, by simpa using hbi,
            by congr 2; omega⟩⟩
        · exact Or.inr ⟨j + 1, by omega, Or.inr (by congr 2; omega)⟩
      · rintro (⟨c, hc1, hc2, hce⟩ | ⟨j, hj, ⟨i, hi, hbi, rfl⟩ | rfl⟩)
        · by_cases hcv : c < v.length
          · exact Or.inl (Or.inl (Or.inl ⟨c, hc1, hcv, hce⟩))
          · exact Or.inr (Or.inl ⟨c, by omega, by omega, hce⟩)
        · rcases j with _ | j
          · simp only [List.getElem_cons_zero, Nat.add_zero] at hi hbi ⊢
            exact Or.inl (Or.inl (Or.inr ⟨i, hi, hbi, rfl⟩))
          · simp only [List.getElem_cons_succ] at hi hbi
            exact Or.inr (Or.inr ⟨j, by omega, Or.inl ⟨i, hi, hbi, by congr 2; omega⟩⟩)
        · rcases j with _ | j
          · exact Or.inl (Or.inr (by simp))
          · exact Or.inr (Or.inr ⟨j, by omega, Or.inr (by congr 2; omega)⟩)
    · simp only [List.length_append, List.length_singleton]
      have hmax_eq : max (max m v.length) (listMax List.length vs) =
          max m (max v.length (listMax List.length vs)) := by omega
      rw [hmax_eq] at hr_len
      have hv_le : v.length ≤ max m (max v.length (listMax List.length vs)) := by omega
      have hdiff : (max m v.length - m) +
          (max m (max v.length (listMax List.length vs)) - max m v.length) =
          max m (max v.length (listMax List.length vs)) - m := by omega
      nlinarith
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hb_nodup, List.nodup_singleton _, fun e he e' he' hee' => ?_⟩, hr_nodup,
        fun e he e' he' hee' => ?_⟩
      · subst hee'
        simp only [List.mem_singleton] at he'
        rcases (hb_mem e).mp he with ⟨c, -, -, rfl | rfl⟩ | ⟨i, -, -, rfl⟩ <;>
          simp only [Prod.mk.injEq, coordVertex, vecVertex, sideVertex] at he' <;>
          cases side <;> simp at he' <;> omega
      · subst hee'
        simp only [List.mem_append, List.mem_singleton] at he
        rcases (hr_mem e).mp he' with ⟨c', hc'1, -, rfl | rfl⟩ |
          ⟨j', -, ⟨i', -, -, rfl⟩ | rfl⟩
        · rcases he with he | hse
          · rcases (hb_mem _).mp he with ⟨c, -, hc2, hce | hce⟩ | ⟨i, -, -, hce⟩ <;>
              simp only [Prod.mk.injEq, coordVertex, vecVertex] at hce <;> omega
          · simp only [Prod.mk.injEq, coordVertex, vecVertex] at hse; omega
        · rcases he with he | hse
          · rcases (hb_mem _).mp he with ⟨c, -, hc2, hce | hce⟩ | ⟨i, -, -, hce⟩ <;>
              simp only [Prod.mk.injEq, coordVertex, vecVertex] at hce <;> omega
          · simp only [Prod.mk.injEq, coordVertex, vecVertex] at hse; omega
        · rcases he with he | hse
          · rcases (hb_mem _).mp he with ⟨c, -, -, hce | hce⟩ | ⟨i, -, -, hce⟩ <;>
              simp only [Prod.mk.injEq, coordVertex, vecVertex] at hce <;> omega
          · simp only [Prod.mk.injEq, coordVertex, vecVertex] at hse; omega
        · rcases he with he | hse
          · rcases (hb_mem _).mp he with ⟨c, -, -, hce | hce⟩ | ⟨i, -, -, hce⟩ <;>
              simp only [Prod.mk.injEq, coordVertex, vecVertex] at hce <;> omega
          · simp only [Prod.mk.injEq, vecVertex] at hse; omega

/-- `toSparseDiameter p` has the exact same edge set as `toDiameter p`. -/
theorem mem_edges_toSparseDiameter_iff (p : List (List Bool) × List (List Bool)) {e : ℕ × ℕ} :
    e ∈ (toSparseDiameter p).edges ↔ e ∈ (toDiameter p).edges := by
  obtain ⟨h1_mem, -, -⟩ := sparseVecsOut_edges_spec false 0 0 p.1
  obtain ⟨h2_mem, -, -⟩ :=
    sparseVecsOut_edges_spec true (listMax List.length p.1) p.1.length p.2
  simp only [toSparseDiameter, toDiameter, List.mem_append, h1_mem, h2_mem, mem_vecsOut,
    endEdges, List.mem_singleton, Nat.zero_add, Nat.zero_le, true_and, Nat.zero_max]
  constructor
  · rintro (((⟨c, hc, hce⟩ | ⟨j, hj, ⟨i, hi, hbi, rfl⟩ | rfl⟩) |
        (⟨c, hc1, hc2, hce⟩ | ⟨j, hj, ⟨i, hi, hbi, rfl⟩ | rfl⟩)) | hc)
    · obtain ⟨w, hw, hcw⟩ := mem_exists_lt_listMax_iff.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      refine Or.inl (Or.inl ⟨j, hj, Or.inl ⟨c, hcw, ?_⟩⟩)
      rcases hce with rfl | rfl <;> simp [bitEdges]
    · exact Or.inl (Or.inl ⟨j, hj, Or.inl ⟨i, hi, by simp [bitEdges, hbi]⟩⟩)
    · exact Or.inl (Or.inl ⟨j, hj, Or.inr rfl⟩)
    · have hc' : c < listMax List.length p.2 := by omega
      obtain ⟨w, hw, hcw⟩ := mem_exists_lt_listMax_iff.mp hc'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      refine Or.inl (Or.inr ⟨j, hj, Or.inl ⟨c, hcw, ?_⟩⟩)
      rcases hce with rfl | rfl <;> simp [bitEdges]
    · exact Or.inl (Or.inr ⟨j, hj, Or.inl ⟨i, hi, by simp [bitEdges, hbi]⟩⟩)
    · exact Or.inl (Or.inr ⟨j, hj, Or.inr rfl⟩)
    · exact Or.inr hc
  · rintro ((⟨j, hj, ⟨i, hi, he⟩ | rfl⟩ | ⟨j, hj, ⟨i, hi, he⟩ | rfl⟩) | hc)
    · have hbe : (e = (0, coordVertex i) ∨ e = (1, coordVertex i)) ∨
          p.1[j][i] = true ∧ e = (coordVertex i, vecVertex j) := by
        cases hb : p.1[j][i] <;> simpa [bitEdges, hb, or_assoc] using he
      rcases hbe with hce | ⟨hbi, rfl⟩
      · have hlt : i < listMax List.length p.1 :=
          mem_exists_lt_listMax_iff.mpr ⟨p.1[j], List.getElem_mem hj, hi⟩
        exact Or.inl (Or.inl (Or.inl ⟨i, hlt, hce⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j, hj, Or.inl ⟨i, hi, hbi, rfl⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, hj, Or.inr rfl⟩))
    · have hbe : (e = (0, coordVertex i) ∨ e = (1, coordVertex i)) ∨
          p.2[j][i] = true ∧ e = (coordVertex i, vecVertex (p.1.length + j)) := by
        cases hb : p.2[j][i] <;> simpa [bitEdges, hb, or_assoc] using he
      rcases hbe with hce | ⟨hbi, rfl⟩
      · by_cases h1 : i < listMax List.length p.1
        · exact Or.inl (Or.inl (Or.inl ⟨i, h1, hce⟩))
        · have hlt2 : i < listMax List.length p.2 :=
            mem_exists_lt_listMax_iff.mpr ⟨p.2[j], List.getElem_mem hj, hi⟩
          exact Or.inl (Or.inr (Or.inl ⟨i, by omega, by omega, hce⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨j, hj, Or.inl ⟨i, hi, hbi, rfl⟩⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨j, hj, Or.inr rfl⟩))
    · exact Or.inr hc

/-- The edge list of `toSparseDiameter p` is duplicate-free. -/
theorem toSparseDiameter_edges_nodup (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).edges.Nodup := by
  obtain ⟨h1_mem, -, h1_nd⟩ := sparseVecsOut_edges_spec false 0 0 p.1
  obtain ⟨h2_mem, -, h2_nd⟩ :=
    sparseVecsOut_edges_spec true (listMax List.length p.1) p.1.length p.2
  simp only [Nat.zero_max] at h1_mem
  simp only [toSparseDiameter, List.nodup_append]
  refine ⟨⟨h1_nd, h2_nd, fun e he e' he' hee' => ?_⟩, by decide, fun e he e' he' hee' => ?_⟩
  · subst hee'
    rcases (h1_mem e).mp he with ⟨c, -, hc2, rfl | rfl⟩ | ⟨j, hj, ⟨i, -, -, rfl⟩ | rfl⟩ <;>
      rcases (h2_mem _).mp he' with ⟨c', hc'1, -, hce | hce⟩ |
        ⟨j', -, ⟨i', -, -, hce⟩ | hce⟩ <;>
      simp only [Prod.mk.injEq, coordVertex, vecVertex, sideVertex] at hce ⊢ <;>
      omega
  · subst hee'
    simp only [constEdges, List.mem_cons, List.not_mem_nil, or_false] at he'
    simp only [List.mem_append] at he
    rcases he with he | he
    · rcases (h1_mem e).mp he with ⟨c, -, -, rfl | rfl⟩ | ⟨j, -, ⟨i, -, -, rfl⟩ | rfl⟩ <;>
        simp only [Prod.mk.injEq, coordVertex, vecVertex, sideVertex] at he' <;> omega
    · rcases (h2_mem e).mp he with ⟨c, -, -, rfl | rfl⟩ | ⟨j, -, ⟨i, -, -, rfl⟩ | rfl⟩ <;>
        simp only [Prod.mk.injEq, coordVertex, vecVertex, sideVertex] at he' <;> omega

/-- Edge-count upper bound for `toSparseDiameter p`. -/
theorem length_toSparseDiameter_edges_le (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).edges.length ≤
      2 * OV.dim p + (p.1.length + p.2.length) * (OV.dim p + 1) + 5 := by
  obtain ⟨-, h1_len, -⟩ := sparseVecsOut_edges_spec false 0 0 p.1
  obtain ⟨-, h2_len, -⟩ :=
    sparseVecsOut_edges_spec true (listMax List.length p.1) p.1.length p.2
  have hconst : constEdges.length = 5 := rfl
  simp only [toSparseDiameter, List.length_append, hconst]
  have hdim : OV.dim p = max (listMax List.length p.1) (listMax List.length p.2) := by
    rw [OV.dim, listMax_append_length]
  rw [← hdim] at h2_len
  have h1d : listMax List.length p.1 ≤ OV.dim p := by rw [hdim]; exact le_max_left _ _
  have hmul : p.1.length * (listMax List.length p.1 + 1) ≤ p.1.length * (OV.dim p + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h1_len' : (sparseVecsOut sparseBitEdges endEdges false 0 0 p.1).length ≤
      2 * listMax List.length p.1 + p.1.length * (OV.dim p + 1) := by
    simp only [Nat.zero_max, Nat.sub_zero] at h1_len
    omega
  have h2d : 2 * listMax List.length p.1 + 2 * (OV.dim p - listMax List.length p.1) =
      2 * OV.dim p := by omega
  nlinarith

/-- Graph isomorphism between `toSparseDiameter p` and `toDiameter p`. -/
def toSparseDiameterIso (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).induced ≃g (toDiameter p).induced where
  toFun u := ⟨u.1, (mem_vertices_toSparseDiameter_iff p).mp u.2⟩
  invFun u := ⟨u.1, (mem_vertices_toSparseDiameter_iff p).mpr u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_toSparseDiameter_iff]
    rfl

/-- **Correctness of the deduplicated diameter gadget**: `toSparseDiameter p` has extended diameter
`3` when `p ∈ OV`, and `2` otherwise. -/
theorem ediam_toSparseDiameter (p : List (List Bool) × List (List Bool)) :
    (toSparseDiameter p).induced.ediam = if p ∈ OV then 3 else 2 := by
  have hiso := toSparseDiameterIso p
  have heq : (toSparseDiameter p).induced.ediam = (toDiameter p).induced.ediam := by
    refine le_antisymm ?_ ?_
    · refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
      rw [← hiso.edist_eq]
      exact SimpleGraph.edist_le_ediam
    · refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
      rw [← hiso.symm.edist_eq]
      exact SimpleGraph.edist_le_ediam
  exact heq.trans (ediam_toDiameter p)

open ComputableInPolyTime in
/-- **Quasi-linear construction of the deduplicated diameter gadget**: `toSparseDiameter` runs in
time `O((L + 1) (log L + 1) ^ D)` on instances encoded in length `L`. -/
theorem exists_computableInO_toSparseDiameter :
    ∃ D : ℕ, ComputableInO toSparseDiameter encOV encGraph
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D)
      (fun p => ((encOV p).length + 1) * (Nat.size (encOV p).length + 1) ^ D) := by
  have hV : ComputableInPolyTime (sparseParseEmit sparseBitVertices endVertices)
      (encPair encSparseParseState encBool) (encList encNat) :=
    computableInPolyTime_sparseParseEmit
      (by unfold sparseBitVertices coordVertex; fun_prop)
      (by unfold endVertices vecVertex; fun_prop)
  have hE : ComputableInPolyTime (sparseParseEmit sparseBitEdges endEdges)
      (encPair encSparseParseState encBool) (encList (encPair encNat encNat)) :=
    computableInPolyTime_sparseParseEmit
      (by unfold sparseBitEdges coordVertex vecVertex; fun_prop)
      (by unfold endEdges sideVertex vecVertex; fun_prop)
  obtain ⟨D₁, h₁⟩ := computableInO_sparseParseRun constVertices hV
  obtain ⟨D₂, h₂⟩ := computableInO_sparseParseRun constEdges hE
  have h := ((h₁.prod h₂).of_encIn_eq (encD := encOV) (fun p => encOV p)
    (fun _ => rfl)).of_enc_eq (g := toSparseDiameter) (encC := encGraph) fun p => by
      simp only [Function.comp_apply, toSparseDiameter, sparseParseRun_encOV]
      rfl
  refine ⟨D₁ + D₂, h.mono 2 (fun p => ?_) (fun p => ?_)⟩ <;>
  · simp only [Function.comp_apply]
    have a₁ := Nat.mul_le_mul_left ((encOV p).length + 1)
      (Nat.pow_le_pow_right (Nat.add_pos_right (Nat.size (encOV p).length) Nat.one_pos)
        (Nat.le_add_right D₁ D₂))
    have a₂ := Nat.mul_le_mul_left ((encOV p).length + 1)
      (Nat.pow_le_pow_right (Nat.add_pos_right (Nat.size (encOV p).length) Nat.one_pos)
        (Nat.le_add_left D₂ D₁))
    omega

end OV

/-! ### Log-sparse graphs -/

/-- A graph `G` is `C`-log-sparse when its vertex and edge lists are duplicate-free and
`|E| ≤ C * |V| * size(|V|) + C`. -/
def Graph.IsLogSparse (C : ℕ) (G : Graph) : Prop :=
  G.vertices.Nodup ∧ G.edges.Nodup ∧
    G.edges.length ≤ C * G.vertices.length * Nat.size G.vertices.length + C

/-- Low-dimensional orthogonal vectors instances map under `OV.toSparseDiameter` to log-sparse
graphs. -/
theorem OV.isLogSparse_toSparseDiameter {c : ℕ} {p : List (List Bool) × List (List Bool)}
    (hd : OV.dim p ≤ c * Nat.size (p.1.length + p.2.length) + c) :
    Graph.IsLogSparse (2 * c + 5) (OV.toSparseDiameter p) := by
  refine ⟨toSparseDiameter_vertices_nodup p, toSparseDiameter_edges_nodup p, ?_⟩
  have hV := length_toSparseDiameter_vertices p
  have hE := length_toSparseDiameter_edges_le p
  set V := (toSparseDiameter p).vertices.length
  have hNV : p.1.length + p.2.length ≤ V := by omega
  have hsz_mono : Nat.size (p.1.length + p.2.length) ≤ Nat.size V := Nat.size_le_size hNV
  have hsz_pos : 1 ≤ Nat.size V := by
    have hV_pos : 0 < V := by omega
    exact Nat.size_pos.mpr hV_pos
  have hd1 : OV.dim p + 1 ≤ (2 * c + 1) * Nat.size V := by
    nlinarith
  have hNV2 : p.1.length + p.2.length + 2 ≤ V := by omega
  nlinarith [Nat.mul_le_mul hNV2 hd1]

/-! ### Linear-time threshold test and diameter approximation -/

/-- Rational diameter approximation on graphs satisfying `P`: `est G = (a, b)` outputs a positive
denominator `b > 0` such that whenever `G` has finite diameter `d`, `d ≤ a / b ≤ ρ * d`. -/
def IsDiameterApproxOn (P : Graph → Prop) (ρ : ℝ) (est : Graph → ℕ × ℕ) : Prop :=
  ∀ G : Graph, P G →
    0 < (est G).2 ∧
      ∀ d : ℕ, G.induced.ediam = d →
        (d : ℝ) ≤ ((est G).1 : ℝ) / ((est G).2 : ℝ) ∧
          ((est G).1 : ℝ) / ((est G).2 : ℝ) ≤ ρ * (d : ℝ)

/-- Rational diameter approximation on all graphs. -/
abbrev IsDiameterApprox (ρ : ℝ) (est : Graph → ℕ × ℕ) : Prop :=
  IsDiameterApproxOn (fun _ => True) ρ est

/-- Linear-time threshold predicate deciding whether the rational number `p.1 / p.2` is strictly
less than `3` (`p.1 < 3 * p.2`). -/
def ltThreeMul (p : ℕ × ℕ) : Bool :=
  decide (p.1 < p.2 + (p.2 + p.2))

/-- `ltThreeMul` is computable in linear time and linear workspace on binary naturals. -/
theorem computableInDegree_ltThreeMul :
    ComputableInDegree ltThreeMul (encPair encNat encNat) encBool 1 1 := by
  have h2 : ComputableInDegree (fun p : ℕ × ℕ => p.2 + p.2)
      (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.natAdd.comp
      ((ComputableInDegree.snd encNat encNat).prod (ComputableInDegree.snd encNat encNat))
  have h3 : ComputableInDegree (fun p : ℕ × ℕ => p.2 + (p.2 + p.2))
      (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.natAdd.comp ((ComputableInDegree.snd encNat encNat).prod h2)
  exact ComputableInDegree.natLt.comp ((ComputableInDegree.fst encNat encNat).prod h3)

/-- **Any `< 3 / 2`-approximation algorithm separates diameter `≤ 2` from diameter `3`** in the
same asymptotic time `O(T)`: for any `ρ < 3 / 2`, composing `est` with `ltThreeMul` accepts every
graph in `P` of diameter at most `2` and rejects every graph in `P` of diameter `3`. -/
theorem ComputableInTimeO.decidableInTimeO_diameterSep_of_approxOn
    {P : Graph → Prop} {ρ : ℝ} (hρ : ρ < 3 / 2)
    {est : Graph → ℕ × ℕ} {T : Graph → ℝ} (hT : ∀ G, 0 ≤ T G)
    (hApprox : IsDiameterApproxOn P ρ est)
    (hComp : ComputableInTimeO est encGraph (encPair encNat encNat) T) :
    ∃ S : Set Graph,
      (∀ G : Graph, P G → G.induced.ediam ≤ 2 → G ∈ S) ∧
      (∀ G : Graph, P G → G.induced.ediam = 3 → G ∉ S) ∧
      DecidableInTimeO S encGraph T := by
  obtain ⟨t, c, hEstO, ht⟩ := hComp.exists_computableInO
  obtain ⟨cL, hcL⟩ := hEstO.length_le
  have hCmp := computableInDegree_ltThreeMul.inO_one.comp hEstO
  refine ⟨{G | ltThreeMul (est G) = true}, fun G hP hle => ?_, fun G hP h3 => ?_, ?_⟩
  · have hne : G.induced.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
    have hd_le : d ≤ 2 := by
      have hle' : (d : ℕ∞) ≤ 2 := hd.le.trans hle
      exact_mod_cast hle'
    obtain ⟨hbpos, hbound⟩ := hApprox G hP
    have hupper := (hbound d hd.symm).2
    have hbR : (0 : ℝ) < ((est G).2 : ℝ) := Nat.cast_pos.mpr hbpos
    have hltR : ((est G).1 : ℝ) < 3 * ((est G).2 : ℝ) := by
      have hmul : ((est G).1 : ℝ) ≤ ρ * (d : ℝ) * ((est G).2 : ℝ) :=
        (div_le_iff₀ hbR).mp hupper
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl | rfl <;> push_cast at hmul ⊢ <;> nlinarith
    have hltN : (est G).1 < (est G).2 + ((est G).2 + (est G).2) := by
      have : ((est G).1 : ℝ) < (((est G).2 + ((est G).2 + (est G).2) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    simp [ltThreeMul, hltN]
  · obtain ⟨hbpos, hbound⟩ := hApprox G hP
    have hlower := (hbound 3 h3).1
    have hbR : (0 : ℝ) < ((est G).2 : ℝ) := Nat.cast_pos.mpr hbpos
    have hgeR : 3 * ((est G).2 : ℝ) ≤ ((est G).1 : ℝ) := by
      have := (le_div_iff₀ hbR).mp hlower
      push_cast at this
      linarith
    have hgeN : (est G).2 + ((est G).2 + (est G).2) ≤ (est G).1 := by
      have : (((est G).2 + ((est G).2 + (est G).2) : ℕ) : ℝ) ≤ ((est G).1 : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    simp only [Set.mem_ofPred_eq, ltThreeMul, decide_eq_true_eq]
    omega
  · refine (DecidableInTimeO.of_computableInO hCmp (fun _ => Iff.rfl) (fun _ => le_rfl)).mono
      ((cL + 1) * c + cL + 1) (fun G => ?_) hT
    have hl : ((encPair encNat encNat (est G)).length : ℝ) ≤ cL * ((t G : ℝ) + 1) := by
      exact_mod_cast hcL G
    have htG := ht G
    have hTG := hT G
    change ((t G + (encPair encNat encNat (est G)).length : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith [(Nat.cast_nonneg cL : (0 : ℝ) ≤ cL), (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

end Cslib.Complexity
