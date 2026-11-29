module

public import CslibFrontier.Computability.Complexity.Classes.PH.OracleClosure
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Sparse Oracles Preserve an Infinite Polynomial Hierarchy

This module proves the relativized sparse-oracle preservation theorem for the polynomial
hierarchy:

* `slotEnc`, `encodeTable`, `slotMem`: fixed-width `(M + 1)`-bit slot table encoding of finite sets
  of short words.
* `exists_tableUnionOracle_bool`: replacing `O ∪ A` oracle queries in a polynomial-time verifier by
  lookup in a fixed-width slot table for `O` plus queries to `A`.
* `bitAlt`, `bitAlt_iff_alternation_drop`: bit-level downward self-reducible evaluation of a
  uniform-block alternating verifier.
* `infinitePH_union_of_sparse`: if `InfinitePH A`, `O ∈ SPARSE encBits`, and
  `A ∈ PWithOracle (O ∪ A) encBits`, then `InfinitePH (O ∪ A)`.
-/

public section

namespace CslibFrontier.Complexity.PH

open Cslib Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Fixed-width slot tables for sparse oracles -/

/-- Fixed-width `(M + 1)`-bit slot encoding of a word `w` (`w.length ≤ M`):
`0^(M - |w|) 1 w`. -/
def slotEnc (M : ℕ) (w : List Bool) : List Bool :=
  List.replicate (M - w.length) false ++ [true] ++ w

theorem length_slotEnc {M : ℕ} {w : List Bool} (hw : w.length ≤ M) :
    (slotEnc M w).length = M + 1 := by
  simp only [slotEnc, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem slotEnc_injective {M : ℕ} {w₁ w₂ : List Bool}
    (_h₁ : w₁.length ≤ M) (_h₂ : w₂.length ≤ M) (heq : slotEnc M w₁ = slotEnc M w₂) :
    w₁ = w₂ := by
  have hget : ∀ (w : List Bool) (i : ℕ), i ≤ M - w.length →
      (slotEnc M w)[i]? = some (decide (i = M - w.length)) := by
    intro w i hi
    unfold slotEnc
    rw [List.append_assoc]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      simp
    · rw [List.getElem?_append_left (by simp [hlt])]
      simp [hlt, Nat.ne_of_lt hlt]
  have hlen : M - w₁.length = M - w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hget w₁ (M - w₁.length) le_rfl
      have h2 := hget w₂ (M - w₁.length) (Nat.le_of_lt hlt)
      rw [heq] at h1
      rw [h1] at h2
      simp [Nat.ne_of_lt hlt] at h2
    · have h1 := hget w₁ (M - w₂.length) (Nat.le_of_lt hgt)
      have h2 := hget w₂ (M - w₂.length) le_rfl
      rw [heq] at h1
      rw [h1] at h2
      simp [Nat.ne_of_lt hgt] at h2
  have hdrop := congrArg (List.drop (M - w₁.length + 1)) heq
  have hdropW : ∀ (w : List Bool),
      (slotEnc M w).drop (M - w.length + 1) = w := by
    intro w
    have hpre : (List.replicate (M - w.length) false ++ [true]).length = M - w.length + 1 := by
      simp
    exact List.drop_left' hpre
  have h1 := hdropW w₁
  have h2 := hdropW w₂
  rw [← hlen] at h2
  rw [h1, h2] at hdrop
  exact hdrop

theorem slotEnc_ne_replicate_false (M : ℕ) (w : List Bool) :
    slotEnc M w ≠ List.replicate (M + 1) false := by
  intro heq
  have hmem : true ∈ slotEnc M w := by simp [slotEnc]
  rw [heq] at hmem
  simp at hmem

/-- Encode a list `ℓ` of at most `K` words of length `≤ M` into a bitstring of exact length
`K * (M + 1)`. -/
def encodeTable (K M : ℕ) (ℓ : List (List Bool)) : List Bool :=
  (ℓ.map (slotEnc M)).flatten ++ List.replicate ((K - ℓ.length) * (M + 1)) false

theorem length_flatten_map_slotEnc {M : ℕ} {ℓ : List (List Bool)}
    (hℓ : ∀ w ∈ ℓ, w.length ≤ M) :
    ((ℓ.map (slotEnc M)).flatten).length = ℓ.length * (M + 1) := by
  induction ℓ with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [length_slotEnc (hℓ w List.mem_cons_self),
      ih (fun u hu => hℓ u (List.mem_cons_of_mem w hu))]
    ring

theorem length_encodeTable {K M : ℕ} {ℓ : List (List Bool)}
    (hK : ℓ.length ≤ K) (hℓ : ∀ w ∈ ℓ, w.length ≤ M) :
    (encodeTable K M ℓ).length = K * (M + 1) := by
  simp only [encodeTable, List.length_append, length_flatten_map_slotEnc hℓ,
    List.length_replicate]
  have : ℓ.length * (M + 1) + (K - ℓ.length) * (M + 1) = (ℓ.length + (K - ℓ.length)) * (M + 1) :=
    (Nat.add_mul _ _ _).symm
  rw [this, Nat.add_sub_of_le hK]

theorem slot_of_encodeTable {K M : ℕ} {ℓ : List (List Bool)}
    (_hK : ℓ.length ≤ K) (hℓ : ∀ w ∈ ℓ, w.length ≤ M) {i : ℕ} (hi : i < K) :
    ((encodeTable K M ℓ).drop (i * (M + 1))).take (M + 1) =
      if h : i < ℓ.length then slotEnc M (ℓ[i]'h) else List.replicate (M + 1) false := by
  by_cases hlt : i < ℓ.length
  · simp only [hlt, ↓reduceDIte]
    have hsplit : ℓ = ℓ.take i ++ [ℓ[i]'hlt] ++ ℓ.drop (i + 1) := by
      simp
    have htakeLen : ((ℓ.take i).map (slotEnc M)).flatten.length = i * (M + 1) := by
      rw [length_flatten_map_slotEnc (fun w hw => hℓ w (List.mem_of_mem_take hw)),
        List.length_take_of_le (Nat.le_of_lt hlt)]
    have hslotLen : (slotEnc M (ℓ[i]'hlt)).length = M + 1 :=
      length_slotEnc (hℓ _ (List.getElem_mem hlt))
    unfold encodeTable
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
      List.append_assoc]
    rw [List.drop_left' htakeLen, List.take_left' hslotLen]
  · simp only [hlt, ↓reduceDIte]
    have hflat : ((ℓ.map (slotEnc M)).flatten).length = ℓ.length * (M + 1) :=
      length_flatten_map_slotEnc hℓ
    have hle : ℓ.length * (M + 1) ≤ i * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold encodeTable
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hflat]; exact hle), List.nil_append,
      hflat, List.drop_replicate, List.take_replicate]
    have hsub : M + 1 ≤ (K - ℓ.length) * (M + 1) - (i * (M + 1) - ℓ.length * (M + 1)) := by
      have h1 : i * (M + 1) - ℓ.length * (M + 1) = (i - ℓ.length) * (M + 1) :=
        (Nat.sub_mul i ℓ.length (M + 1)).symm
      rw [h1]
      have h2 : (K - ℓ.length) * (M + 1) - (i - ℓ.length) * (M + 1) = (K - i) * (M + 1) := by
        rw [← Nat.sub_mul]; congr 1; omega
      rw [h2]
      exact Nat.le_mul_of_pos_left (M + 1) (by omega)
    rw [Nat.min_eq_left hsub]

/-- Check whether `w` (`w.length ≤ M`) appears in any of the `K` fixed-width slots of `table`. -/
def slotMem (K M : ℕ) (table w : List Bool) : Bool :=
  decide (w.length ≤ M) &&
    ((List.replicate K false).zipIdx).any fun p =>
      decide ((table.drop (p.2 * (M + 1))).take (M + 1) = slotEnc M w)

theorem slotMem_encodeTable_iff {K M : ℕ} {ℓ : List (List Bool)}
    (hK : ℓ.length ≤ K) (hℓ : ∀ w ∈ ℓ, w.length ≤ M) {w : List Bool} (hw : w.length ≤ M) :
    slotMem K M (encodeTable K M ℓ) w = true ↔ w ∈ ℓ := by
  simp only [slotMem, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, hw, true_and]
  constructor
  · rintro ⟨⟨b, i⟩, hmem, heq⟩
    have hi : i < K := by
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      have : i < (List.replicate K false).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hmem
        cases hmem
      simpa using this
    rw [slot_of_encodeTable hK hℓ hi] at heq
    split_ifs at heq with hlt
    · have := slotEnc_injective (hℓ _ (List.getElem_mem hlt)) hw heq
      rw [← this]
      exact List.getElem_mem hlt
    · exact absurd heq.symm (slotEnc_ne_replicate_false M w)
  · intro hwMem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwMem
    refine ⟨(false, i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [Nat.lt_of_lt_of_le hi hK]
    · rw [slot_of_encodeTable hK hℓ (Nat.lt_of_lt_of_le hi hK)]
      simp [hi]

theorem computableInPolyTime_slotMem :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) =>
      slotMem x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encBool := by
  let encX := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  have hK : ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) => x.1.1)
      encX encUnary := (ComputableInPolyTime.fst _ _).fst'
  have hM : ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) => x.1.2)
      encX encUnary := (ComputableInPolyTime.fst _ _).snd'
  have hT : ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) => x.2.1)
      encX encBits := (ComputableInPolyTime.snd _ _).fst'
  have hW : ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) => x.2.2)
      encX encBits := (ComputableInPolyTime.snd _ _).snd'
  have hWlen : ComputableInPolyTime (fun x : (ℕ × ℕ) × (List Bool × List Bool) => x.2.2.length)
      encX encUnary := ComputableInPolyTime.length_bits.comp hW
  have hLe : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List Bool × List Bool) => decide (x.2.2.length ≤ x.1.2))
      encX encBool :=
    (ComputableInPolyTime.unary_eq' (ComputableInPolyTime.unary_sub' hWlen hM)
      (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
        simp [Nat.sub_eq_zero_iff_le]
  have hZip : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List Bool × List Bool) => (List.replicate x.1.1 false).zipIdx)
      encX (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp
      (ComputableInPolyTime.replicate (encA := encBool) hK (ComputableInPolyTime.const false))
  have hTest : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) =>
        decide ((y.1.2.1.drop (y.2.2 * (y.1.1.2 + 1))).take (y.1.1.2 + 1) =
          slotEnc y.1.1.2 y.1.2.2))
      (encPair encX (encPair encBool encUnary)) encBool := by
    have hM' : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.1.1.2)
        (encPair encX (encPair encBool encUnary)) encUnary := hM.comp (.fst _ _)
    have hM1 : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.1.1.2 + 1)
        (encPair encX (encPair encBool encUnary)) encUnary :=
      ComputableInPolyTime.unary_add' hM' (ComputableInPolyTime.const 1)
    have hIdx : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.2.2)
        (encPair encX (encPair encBool encUnary)) encUnary := (ComputableInPolyTime.snd _ _).snd'
    have hOff : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.2.2 * (y.1.1.2 + 1))
        (encPair encX (encPair encBool encUnary)) encUnary :=
      ComputableInPolyTime.unary_mul' hIdx hM1
    have hT' : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.1.2.1)
        (encPair encX (encPair encBool encUnary)) encBits := hT.comp (.fst _ _)
    have hW' : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => y.1.2.2)
        (encPair encX (encPair encBool encUnary)) encBits := hW.comp (.fst _ _)
    have hSlice := (hT'.bitsDropWithInput hOff).bitsTakeWithInput hM1
    have hPadLen := ComputableInPolyTime.unary_sub' hM' (ComputableInPolyTime.length_bits.comp hW')
    have hPad : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) =>
          List.replicate (y.1.1.2 - y.1.2.2.length) false)
        (encPair encX (encPair encBool encUnary)) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (encA := encBool) hPadLen
          (ComputableInPolyTime.const false))
    have hSlot : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × (List Bool × List Bool)) × (Bool × ℕ) => slotEnc y.1.1.2 y.1.2.2)
        (encPair encX (encPair encBool encUnary)) encBits :=
      (hPad.bitsAppend (ComputableInPolyTime.const [true])).bitsAppend hW'
    exact ComputableInPolyTime.decide_eq' hSlice hSlot
  have hAny := ComputableInPolyTime.anyWithInput (encIn := encX)
    (encA := encPair encBool encUnary)
    (test := fun x p => decide ((x.2.1.drop (p.2 * (x.1.2 + 1))).take (x.1.2 + 1) =
      slotEnc x.1.2 x.2.2)) hZip hTest
  exact (ComputableInPolyTime.bool_and.comp (hLe.prod hAny)).of_enc_eq fun _ => rfl

/-! ### Replacing `O ∪ A` queries with `(slotMem K M table w) || (w ∈ A)` -/

private def tableReplyStep {k m : ℕ} (machine : Turing.MultiTapePTM k Bool (Fin m) Unit)
    (param : (List Bool × (ℕ × ℕ)) × List Bool) (ans : List Bool) :
    WordQueryComp Unit (List Bool) :=
  let cfg := machine.replayConfig param.1.1 ans
  if (machine.pendingQuery cfg).isSome then
    let req := machine.pendingRequest cfg
    (fun bA => ans ++ [slotMem param.1.2.1 param.1.2.2 param.2 req || bA]) <$> queryBit req
  else
    pure (ans ++ [false])

private theorem isOraclePPTOn_tableReplyStep {k m : ℕ}
    (machine : Turing.MultiTapePTM k Bool (Fin m) Unit) :
    IsOraclePPTOn
      (encPair (encPair (encPair encBits (encPair encUnary encUnary)) encBits) encBits)
      encBits
      (fun pair => OracleComp.interpret ProbOracleComp.query
        (tableReplyStep machine pair.1 pair.2)) := by
  let encP := encPair (encPair encBits (encPair encUnary encUnary)) encBits
  let encPairIn := encPair encP encBits
  have hPar : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool => pair.1)
      encPairIn encP := .fst _ _
  have hAns : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool => pair.2)
      encPairIn encBits := .snd _ _
  have hCfg := machine.replayConfig_pt.comp (hPar.fst'.fst'.prod hAns)
  have hIsQ : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
        (machine.pendingQuery (machine.replayConfig pair.1.1.1 pair.2)).isSome)
      encPairIn encBool :=
    (ComputableInPolyTime.of_finite (encOut := encBool) Option.isSome).comp
      (machine.pendingQuery_pt.comp hCfg)
  have hReq : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
        machine.pendingRequest (machine.replayConfig pair.1.1.1 pair.2))
      encPairIn encBits :=
    machine.pendingRequest_pt.comp hCfg
  have hInTab : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
        slotMem pair.1.1.2.1 pair.1.1.2.2 pair.1.2
          (machine.pendingRequest (machine.replayConfig pair.1.1.1 pair.2)))
      encPairIn encBool :=
    computableInPolyTime_slotMem.comp ((hPar.fst'.snd').prod (hPar.snd'.prod hReq))
  have hQbit := isOraclePPTOn_queryBit hReq
  have hBit : ComputableInPolyTime
      (fun z : (((List Bool × (ℕ × ℕ)) × List Bool) × List Bool) × Bool =>
        slotMem z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2
          (machine.pendingRequest (machine.replayConfig z.1.1.1.1 z.1.2)) || z.2)
      (encPair encPairIn encBool) encBool :=
    ComputableInPolyTime.bool_or' (hInTab.comp (.fst _ _)) (.snd _ _)
  have hSingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    .of_eq fun _ => rfl
  have hPost : ComputableInPolyTime
      (fun z : (((List Bool × (ℕ × ℕ)) × List Bool) × List Bool) × Bool =>
        z.1.2 ++ [slotMem z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2
          (machine.pendingRequest (machine.replayConfig z.1.1.1.1 z.1.2)) || z.2])
      (encPair encPairIn encBool) encBits :=
    (hAns.comp (.fst _ _)).bitsAppend (hSingle.comp hBit)
  have hTrue := hQbit.map_with
    (f := fun pair bA => pair.2 ++
      [slotMem pair.1.1.2.1 pair.1.1.2.2 pair.1.2
        (machine.pendingRequest (machine.replayConfig pair.1.1.1 pair.2)) || bA]) hPost
  refine (IsOraclePPTOn.cond hIsQ hTrue
    (hAns.bitsAppend (ComputableInPolyTime.const [false])).isOraclePPTOn).congr fun pair => ?_
  dsimp only [tableReplyStep]
  split_ifs <;> simp [OracleComp.interpret_map]

/-- Given `f` computable in poly-time relative to `O ∪ A`, there is a poly-time clock `q` and a
function `F` computable in poly-time relative to `A` on `((a, (K, M)), table)` such that whenever
`table` encodes all words in `O` of length `≤ q (|enc a|)` in `K` slots of width `M + 1`,
`F ((a, (K, M)), table) = f a`. -/
theorem exists_tableUnionOracle_bool {O A : Set (List Bool)} {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle (O ∪ A) f enc encBool) :
    ∃ (F : (α × (ℕ × ℕ)) × List Bool → Bool) (q : Polynomial ℕ),
      ComputableInPolyTimeWithOracle A F
        (encPair (encPair enc (encPair encUnary encUnary)) encBits) encBool ∧
      ∀ (a : α) (K M : ℕ) (table : List Bool),
        (∀ w : List Bool, w.length ≤ q.eval (enc a).length →
          (slotMem K M table w = true ↔ w ∈ O)) →
        F ((a, (K, M)), table) = f a := by
  classical
  obtain ⟨k, m, machine, q, hrun⟩ := hf.exists_replayOutput
  let encP := encPair (encPair encBits (encPair encUnary encUnary)) encBits
  have hCount : ComputableInPolyTime
      (fun param : (List Bool × (ℕ × ℕ)) × List Bool => q.eval param.1.1.length)
      encP encUnary :=
    ((ComputableInPolyTime.unary_eval q).comp ComputableInPolyTime.length_bits).comp
      ((ComputableInPolyTime.fst _ _).fst')
  have hBound : PolyBounded (fun param : (List Bool × (ℕ × ℕ)) × List Bool => (encP param).length)
      (fun param => q.eval (encP param).length) :=
    ⟨fun n => q.eval n, PolynomiallyBounded.polynomial_eval q, fun _ => le_rfl⟩
  have hIter := (IsOraclePPTOn.iterateWith_spec (input := encP) (stateEncoding := encBits)
    (step := fun param ans =>
      OracleComp.interpret ProbOracleComp.query (tableReplyStep machine param ans))
    hCount (ComputableInPolyTime.const []) (isOraclePPTOn_tableReplyStep machine)
    (fun _ i ans => ans.length = i) (fun _ => rfl)
    (fun param i ans _ hlen next hnext => by
      dsimp only [tableReplyStep] at hnext
      split_ifs at hnext with hq
      · rw [OracleComp.interpret_map] at hnext
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        simp [hlen]
      · rw [OracleComp.interpret_pure] at hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        simp [hlen])
    hBound
    (fun param i ans hi hlen => by
      simp only [encBits_apply, hlen]
      have hlenLe : param.1.1.length ≤ (encP param).length := by
        simp only [encP, length_encPair, encBits_apply]; omega
      exact hi.trans (q.eval_mono hlenLe))).1
  let runComp : (List Bool × (ℕ × ℕ)) × List Bool → WordQueryComp Unit Bool := fun param =>
    (fun ans => decide (machine.replayOutput param.1.1 ans = [true])) <$>
      OracleComp.iterate (q.eval param.1.1.length) (tableReplyStep machine param) []
  have hPostOut : ComputableInPolyTime
      (fun pair : ((List Bool × (ℕ × ℕ)) × List Bool) × List Bool =>
        decide (machine.replayOutput pair.1.1.1 pair.2 = [true]))
      (encPair encP encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (machine.computableInPolyTime_replayOutput.comp
        ((((ComputableInPolyTime.fst _ _).fst').fst').prod (.snd _ _)))
      (ComputableInPolyTime.const [true])
  let Fraw : (List Bool × (ℕ × ℕ)) × List Bool → Bool := fun param =>
    OracleComp.interpret (m := Id) (languageOracle A) (runComp param)
  have hFraw : ComputableInPolyTimeWithOracle A Fraw encP encBool := by
    refine ⟨runComp, ?_, fun _ => rfl⟩
    simp only [runComp, OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hIter.map_with hPostOut
  let encIn := encPair (encPair enc (encPair encUnary encUnary)) encBits
  have hLift : ComputableInPolyTime
      (fun param : (α × (ℕ × ℕ)) × List Bool => ((enc param.1.1, param.1.2), param.2))
      encIn encP :=
    (((ComputableInPolyTime.of_eq fun _ => rfl).comp
        ((ComputableInPolyTime.fst _ _).fst')).prod
      ((ComputableInPolyTime.fst _ _).snd')).prod (.snd _ _)
  refine ⟨fun param => Fraw ((enc param.1.1, param.1.2), param.2), q,
    hFraw.preprocess hLift, fun a K M table htab => ?_⟩
  have hStepId : ∀ ans : List Bool,
      OracleComp.interpret (m := Id) (languageOracle A)
        (tableReplyStep machine ((enc a, (K, M)), table) ans) =
        ans ++ [let cfg := machine.replayConfig (enc a) ans
          if (machine.pendingQuery cfg).isSome then
            slotMem K M table (machine.pendingRequest cfg) ||
              decide (machine.pendingRequest cfg ∈ A)
          else false] := by
    intro ans
    dsimp only [tableReplyStep]
    split_ifs with hq
    · rw [OracleComp.interpret_map, interpret_queryBit]
      rfl
    · rfl
  have hIterId : ∀ n : ℕ,
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate n (tableReplyStep machine ((enc a, (K, M)), table)) []) =
      machine.oracleReplies (fun w => slotMem K M table w || decide (w ∈ A)) n (enc a) := by
    intro n
    rw [OracleComp.interpret_id_iterate]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hStepId, machine.oracleReplies_succ]
  have hCongr :
      machine.oracleReplies (fun w => slotMem K M table w || decide (w ∈ A))
        (q.eval (enc a).length) (enc a) =
      machine.oracleReplies (fun w => decide (w ∈ O ∪ A))
        (q.eval (enc a).length) (enc a) := by
    refine machine.oracleReplies_congr (enc a) fun w hw => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Set.mem_union, htab w hw.le]
  have hOut : machine.replayOutput (enc a)
      (machine.oracleReplies (fun w => decide (w ∈ O ∪ A)) (q.eval (enc a).length) (enc a)) =
      encBool (f a) := by
    convert hrun a using 2
    congr 1; funext w; simp
  dsimp only [Fraw, runComp]
  rw [OracleComp.interpret_map, hIterId, hCongr]
  change decide (machine.replayOutput (enc a) _ = [true]) = f a
  rw [hOut]
  cases f a <;> simp [encBool_apply]

/-! ### Bit-level alternating tree evaluation (`bitAlt`) and downward self-reducibility -/

/-- Bit-by-bit evaluation of `m` alternating blocks of length `L_n` (`total = m * L_n`), starting
with quantifier `q` on block `0`, from a prefix `pref` with `rem = total - pref.length` left. -/
def bitAlt (L_n total : ℕ) (q : Bool) (P : List Bool → Prop) : ℕ → List Bool → Prop
  | 0, pref => P pref
  | rem + 1, pref =>
    let j := total - (rem + 1)
    let isEx := if Even (j / L_n) then q else !q
    if isEx then
      bitAlt L_n total q P rem (pref ++ [false]) ∨ bitAlt L_n total q P rem (pref ++ [true])
    else
      bitAlt L_n total q P rem (pref ++ [false]) ∧ bitAlt L_n total q P rem (pref ++ [true])

private theorem bitAlt_append_left (L_n total : ℕ) (q : Bool) (P : List Bool → Prop) (rem : ℕ) :
    ∀ a b : List Bool,
      bitAlt L_n total q P rem (a ++ b) ↔ bitAlt L_n total q (fun v => P (a ++ v)) rem b := by
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro a b
    simp only [bitAlt]
    split_ifs <;> first
      | exact or_congr (by simpa [List.append_assoc] using ih a (b ++ [false]))
          (by simpa [List.append_assoc] using ih a (b ++ [true]))
      | exact and_congr (by simpa [List.append_assoc] using ih a (b ++ [false]))
          (by simpa [List.append_assoc] using ih a (b ++ [true]))

private theorem bitAlt_shift_block {L_n m : ℕ} (hL : 0 < L_n) (q : Bool)
    (P : List Bool → Prop) (rem : ℕ) (hrem : rem ≤ m * L_n) (pref : List Bool) :
    bitAlt L_n ((m + 1) * L_n) q P rem pref ↔
      bitAlt L_n (m * L_n) (!q) P rem pref := by
  induction rem generalizing pref with
  | zero => rfl
  | succ rem ih =>
    have hrem' : rem ≤ m * L_n := Nat.le_of_succ_le hrem
    have hdiv : ((m + 1) * L_n - (rem + 1)) / L_n = (m * L_n - (rem + 1)) / L_n + 1 := by
      have h1 : (m + 1) * L_n - (rem + 1) = (m * L_n - (rem + 1)) + L_n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1, Nat.add_div_right _ hL]
    have hpar : (if Even (((m + 1) * L_n - (rem + 1)) / L_n) then q else !q) =
        (if Even ((m * L_n - (rem + 1)) / L_n) then !q else !!q) := by
      rw [hdiv]
      by_cases hEv : Even ((m * L_n - (rem + 1)) / L_n)
      · have hOdd : ¬ Even ((m * L_n - (rem + 1)) / L_n + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hEv
        simp [hEv, hOdd]
      · have hEv' : Even ((m * L_n - (rem + 1)) / L_n + 1) := by
          rw [Nat.even_add_one]; exact hEv
        simp [hEv, hEv']
    simp only [bitAlt, hpar]
    split_ifs <;> first
      | exact or_congr (ih hrem' _) (ih hrem' _)
      | exact and_congr (ih hrem' _) (ih hrem' _)

private theorem bitAlt_within_first_block {L_n m : ℕ} (hL : 0 < L_n) (q : Bool)
    (P : List Bool → Prop) (r : ℕ) (hr : r ≤ L_n) (pref : List Bool) :
    bitAlt L_n ((m + 1) * L_n) q P (r + m * L_n) pref ↔
      if q then
        ∃ u : List Bool, u.length = r ∧ bitAlt L_n (m * L_n) (!q) P (m * L_n) (pref ++ u)
      else
        ∀ u : List Bool, u.length = r → bitAlt L_n (m * L_n) (!q) P (m * L_n) (pref ++ u) := by
  induction r generalizing pref with
  | zero =>
    simp only [Nat.zero_add]
    rw [bitAlt_shift_block hL q P (m * L_n) le_rfl pref]
    cases q <;> simp
  | succ r ih =>
    have hdiv : ((m + 1) * L_n - (r + 1 + m * L_n)) / L_n = 0 := by
      have : (m + 1) * L_n - (r + 1 + m * L_n) < L_n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.div_eq_of_lt this
    have hev : Even (((m + 1) * L_n - (r + 1 + m * L_n)) / L_n) := by rw [hdiv]; exact Even.zero
    have hstep : r + 1 + m * L_n = (r + m * L_n) + 1 := by omega
    rw [hstep]
    simp only [bitAlt, ← hstep, hev, ↓reduceIte]
    rw [ih (Nat.le_of_succ_le hr) (pref ++ [false]), ih (Nat.le_of_succ_le hr) (pref ++ [true])]
    cases q with
    | true =>
      simp only [↓reduceIte]
      constructor
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        · exact ⟨false :: u, by simp [hu], by simpa [List.append_assoc] using h⟩
        · exact ⟨true :: u, by simp [hu], by simpa [List.append_assoc] using h⟩
      · rintro ⟨u, hu, h⟩
        cases u with
        | nil => cases hu
        | cons b u =>
          cases b
          · exact Or.inl ⟨u, by simpa using hu, by simpa [List.append_assoc] using h⟩
          · exact Or.inr ⟨u, by simpa using hu, by simpa [List.append_assoc] using h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨hF, hT⟩ u hu
        cases u with
        | nil => cases hu
        | cons b u =>
          cases b
          · simpa [List.append_assoc] using hF u (by simpa using hu)
          · simpa [List.append_assoc] using hT u (by simpa using hu)
      · intro h
        exact ⟨fun u hu => by simpa [List.append_assoc] using h (false :: u) (by simp [hu]),
          fun u hu => by simpa [List.append_assoc] using h (true :: u) (by simp [hu])⟩

/-- Key equivalence: `bitAlt` from any prefix `pref` (`pref.length ≤ m * L_n`) is identical to
`Alternation q (List.replicate m L_n)` acting on `pref ++ w.drop pref.length`. -/
theorem bitAlt_iff_alternation_drop {L_n : ℕ} (hL : 0 < L_n) (m : ℕ) (q : Bool)
    (P : List Bool → Prop) (pref : List Bool) (hpref : pref.length ≤ m * L_n) :
    bitAlt L_n (m * L_n) q P (m * L_n - pref.length) pref ↔
      Alternation q (List.replicate m L_n) (fun w => P (pref ++ w.drop pref.length)) := by
  induction m generalizing q P pref with
  | zero =>
    have h0 : pref.length = 0 := by omega
    simp [List.eq_nil_of_length_eq_zero h0, bitAlt]
  | succ m ih =>
    by_cases hlt : pref.length < L_n
    · have hrem : (m + 1) * L_n - pref.length = (L_n - pref.length) + m * L_n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hrem, bitAlt_within_first_block hL q P (L_n - pref.length) (Nat.sub_le _ _) pref]
      have hdrop : ∀ (w₀ : List Bool), w₀.length = L_n →
          (Alternation (!q) (List.replicate m L_n)
            (fun v => P (pref ++ (w₀ ++ v).drop pref.length)) ↔
          bitAlt L_n (m * L_n) (!q) P (m * L_n) (pref ++ w₀.drop pref.length)) := by
        intro w₀ hw₀
        have hih := ih (!q) (fun v => P (pref ++ w₀.drop pref.length ++ v)) [] (Nat.zero_le _)
        simp only [List.length_nil, Nat.sub_zero, List.drop_zero, List.nil_append] at hih
        have hbit : bitAlt L_n (m * L_n) (!q) P (m * L_n) (pref ++ w₀.drop pref.length) ↔
            bitAlt L_n (m * L_n) (!q)
              (fun v => P (pref ++ w₀.drop pref.length ++ v)) (m * L_n) [] := by
          simpa using bitAlt_append_left L_n (m * L_n) (!q) P (m * L_n)
            (pref ++ w₀.drop pref.length) []
        rw [hbit, hih]
        exact alternation_congr fun v => by
          rw [List.drop_append_of_le_length (by omega), List.append_assoc]
      cases q with
      | true =>
        simp only [Bool.not_true] at hdrop
        simp only [↓reduceIte, List.replicate_succ, alternation_true_cons, Bool.not_true]
        constructor
        · rintro ⟨u, hu, h⟩
          refine ⟨List.replicate pref.length false ++ u, by simp [hu]; omega, ?_⟩
          rw [hdrop _ (by simp [hu]; omega)]
          simpa [List.drop_append_of_le_length] using h
        · rintro ⟨w₀, hw₀, h⟩
          rw [hdrop w₀ hw₀] at h
          exact ⟨w₀.drop pref.length, by simp [hw₀], h⟩
      | false =>
        simp only [Bool.not_false] at hdrop
        simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ, alternation_false_cons,
          Bool.not_false]
        constructor
        · intro h w₀ hw₀
          rw [hdrop w₀ hw₀]
          exact h (w₀.drop pref.length) (by simp [hw₀])
        · intro h u hu
          have h1 := h (List.replicate pref.length false ++ u) (by simp [hu]; omega)
          rw [hdrop _ (by simp [hu]; omega)] at h1
          simpa [List.drop_append_of_le_length] using h1
    · have hge : L_n ≤ pref.length := Nat.le_of_not_lt hlt
      have hrem : (m + 1) * L_n - pref.length = m * L_n - (pref.length - L_n) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hrem, bitAlt_shift_block hL q P _ (Nat.sub_le _ _) pref]
      have hbit : bitAlt L_n (m * L_n) (!q) P (m * L_n - (pref.length - L_n)) pref ↔
          bitAlt L_n (m * L_n) (!q) (fun v => P (pref.take L_n ++ v))
            (m * L_n - (pref.drop L_n).length) (pref.drop L_n) := by
        rw [List.length_drop]
        simpa [List.take_append_drop] using
          bitAlt_append_left L_n (m * L_n) (!q) P (m * L_n - (pref.length - L_n))
            (pref.take L_n) (pref.drop L_n)
      have hdropLe : (pref.drop L_n).length ≤ m * L_n := by
        rw [List.length_drop]
        rw [Nat.add_mul, Nat.one_mul] at hpref
        omega
      rw [hbit, ih (!q) (fun v => P (pref.take L_n ++ v)) (pref.drop L_n) hdropLe]
      have hEq : ∀ (w₀ : List Bool), w₀.length = L_n →
          (Alternation (!q) (List.replicate m L_n)
            (fun v => P (pref.take L_n ++ (pref.drop L_n ++ v.drop (pref.drop L_n).length))) ↔
          Alternation (!q) (List.replicate m L_n)
            (fun v => P (pref ++ (w₀ ++ v).drop pref.length))) := by
        intro w₀ hw₀
        exact alternation_congr fun v => by
          rw [← List.append_assoc, List.take_append_drop, List.length_drop,
            List.drop_append, List.drop_eq_nil_of_le (as := w₀) (by omega), List.nil_append, hw₀]
      cases q with
      | true =>
        simp only [List.replicate_succ, alternation_true_cons]
        constructor
        · intro h
          exact ⟨List.replicate L_n false, List.length_replicate,
            (hEq _ List.length_replicate).mp h⟩
        · rintro ⟨w₀, hw₀, h⟩
          exact (hEq w₀ hw₀).mpr h
      | false =>
        simp only [List.replicate_succ, alternation_false_cons]
        constructor
        · intro h w₀ hw₀
          exact (hEq w₀ hw₀).mp h
        · intro h
          exact (hEq _ List.length_replicate).mpr
            (h (List.replicate L_n false) List.length_replicate)

/-! ### Helper lemmas for `infinitePH_union_of_sparse` -/

private theorem prefixEval_mem_SigmaPWithOracle {A : Set (List Bool)} {m : ℕ}
    {p : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hpPos : ∀ n, 1 ≤ p.eval n)
    (hV : ComputableInPolyTimeWithOracle A V (encPair encBits encBits) encBool) :
    {z : List Bool × List Bool | z.2.length ≤ m * p.eval z.1.length ∧
      bitAlt (p.eval z.1.length) (m * p.eval z.1.length) true (fun w => V (z.1, w) = true)
        (m * p.eval z.1.length - z.2.length) z.2} ∈
      SigmaPWithOracle A m (encPair encBits encBits) := by
  let encZ := encPair encBits encBits
  let V' : (List Bool × List Bool) × List Bool → Bool := fun y =>
    decide (y.1.2.length ≤ m * p.eval y.1.1.length) &&
      V (y.1.1, y.1.2 ++ y.2.drop y.1.2.length)
  have hV' : ComputableInPolyTimeWithOracle A V' (encPair encZ encBits) encBool := by
    have hX : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.1.1)
        (encPair encZ encBits) encBits := (ComputableInPolyTime.fst _ _).fst'
    have hPref : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.1.2)
        (encPair encZ encBits) encBits := (ComputableInPolyTime.fst _ _).snd'
    have hPrefLen : ComputableInPolyTime
        (fun y : (List Bool × List Bool) × List Bool => y.1.2.length)
        (encPair encZ encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hPref
    have hN : ComputableInPolyTime
        (fun y : (List Bool × List Bool) × List Bool => m * p.eval y.1.1.length)
        (encPair encZ encBits) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const m)
        ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp hX))
    have hLe : ComputableInPolyTime
        (fun y : (List Bool × List Bool) × List Bool =>
          decide (y.1.2.length ≤ m * p.eval y.1.1.length))
        (encPair encZ encBits) encBool :=
      (ComputableInPolyTime.unary_eq' (ComputableInPolyTime.unary_sub' hPrefLen hN)
        (ComputableInPolyTime.const 0)).of_enc_eq fun y => by simp [Nat.sub_eq_zero_iff_le]
    have hDrop := (ComputableInPolyTime.snd _ _).bitsDropWithInput hPrefLen
    have hArg := hX.prod (hPref.bitsAppend hDrop)
    exact ((ComputableInPolyTime.withOracle hLe).prod (hV.preprocess hArg)).map
      ComputableInPolyTime.bool_and
  refine ⟨List.replicate m p,
    fun y => V' (y.1, trimUniformBlocks (List.replicate m p)
      y.1.1.length (p.eval (encZ y.1).length) y.2),
    by simp, ?_, fun z => ?_⟩
  · have hLenX : ComputableInPolyTime
        (fun y : (List Bool × List Bool) × List Bool => y.1.1.length)
        (encPair encZ encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).fst')
    have hLenZ : ComputableInPolyTime
        (fun y : (List Bool × List Bool) × List Bool => p.eval (encZ y.1).length)
        (encPair encZ encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encZ).comp (.fst _ _))
    exact hV'.preprocess ((ComputableInPolyTime.fst _ _).prod
      (computableInPolyTime_trimUniformBlocks (List.replicate m p) hLenX hLenZ (.snd _ _)))
  · have hle : z.1.length ≤ (encZ z).length := by
      simp only [encZ, length_encPair, encBits_apply]; omega
    have htrim := alternation_trimUniformBlocks (ps := List.replicate m p)
      (n := z.1.length) (M := p.eval (encZ z).length)
      (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact p.eval_mono hle)
      (q := true) (P := fun w => V' (z, w) = true)
    simp only [List.length_replicate, List.map_replicate] at htrim ⊢
    rw [htrim]
    by_cases hleN : z.2.length ≤ m * p.eval z.1.length
    · simp only [Set.mem_ofPred_eq, hleN, true_and]
      rw [bitAlt_iff_alternation_drop (hpPos z.1.length) m true _ z.2 hleN]
      exact alternation_congr fun w => by simp [V', hleN]
    · simp only [Set.mem_ofPred_eq, hleN, false_and, false_iff]
      have hfalse : ∀ w, V' (z, w) = false := fun w => by simp [V', hleN]
      have hNoFalse : ∀ (r : ℕ) (q : Bool),
          ¬ Alternation q (List.replicate r (p.eval z.1.length)) (fun _ => False) := by
        intro r
        induction r with
        | zero => intro q; simp
        | succ r ih =>
          intro q
          cases q with
          | true =>
            simp only [List.replicate_succ, alternation_true_cons, not_exists, not_and]
            intro w _; exact ih false
          | false =>
            simp only [List.replicate_succ, alternation_false_cons, not_forall]
            exact ⟨List.replicate (p.eval z.1.length) false, List.length_replicate, ih true⟩
      intro hAlt
      exact hNoFalse m true (hAlt.mono fun w hw => by rw [hfalse w] at hw; cases hw)

private theorem tableSim_mem_SigmaPWithOracle {A : Set (List Bool)} {k : ℕ}
    {rs : List (Polynomial ℕ)} (hrsLen : rs.length = k)
    {F : (((List Bool × List Bool) × List Bool) × (ℕ × ℕ)) × List Bool → Bool}
    (hF : ComputableInPolyTimeWithOracle A F
      (encPair (encPair (encPair (encPair encBits encBits) encBits) (encPair encUnary encUnary))
        encBits) encBool)
    (KPoly MPoly : Polynomial ℕ) :
    {y : (List Bool × List Bool) × List Bool |
      Alternation true
        (rs.map fun r => r.eval (encPair encBits encBits (y.1.1, y.2)).length)
        fun cert => F ((((y.1.1, y.2), cert),
          (KPoly.eval y.1.1.length, MPoly.eval y.1.1.length)), y.1.2) = true} ∈
      SigmaPWithOracle A k (encPair (encPair encBits encBits) encBits) := by
  let encY := encPair (encPair encBits encBits) encBits
  have hleY : ∀ y : (List Bool × List Bool) × List Bool,
      (encPair encBits encBits (y.1.1, y.2)).length ≤ (encY y).length := by
    intro y; simp only [encY, length_encPair, encBits_apply]; omega
  let W_A : ((List Bool × List Bool) × List Bool) × List Bool → Bool := fun z =>
    let cert := truncateBlocks rs (encPair encBits encBits (z.1.1.1, z.1.2)).length
      (encY z.1).length z.2
    F ((((z.1.1.1, z.1.2), cert),
      (KPoly.eval z.1.1.1.length, MPoly.eval z.1.1.1.length)), z.1.1.2)
  have hW_A : ComputableInPolyTimeWithOracle A W_A (encPair encY encBits) encBool := by
    have hX : ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × List Bool => z.1.1.1)
        (encPair encY encBits) encBits := ((ComputableInPolyTime.fst _ _).fst').fst'
    have hTab : ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × List Bool => z.1.1.2)
        (encPair encY encBits) encBits := ((ComputableInPolyTime.fst _ _).fst').snd'
    have hPref : ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × List Bool => z.1.2)
        (encPair encY encBits) encBits := (ComputableInPolyTime.fst _ _).snd'
    have hN : ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × List Bool =>
          (encPair encBits encBits (z.1.1.1, z.1.2)).length)
        (encPair encY encBits) encUnary :=
      (ComputableInPolyTime.encoding_length (encPair encBits encBits)).comp (hX.prod hPref)
    have hM : ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × List Bool => (encY z.1).length)
        (encPair encY encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encY).comp (.fst _ _)
    have hCert := computableInPolyTime_truncateBlocks rs hN hM (.snd _ _)
    have hK := (ComputableInPolyTime.unary_eval KPoly).comp
      (ComputableInPolyTime.length_bits.comp hX)
    have hMP := (ComputableInPolyTime.unary_eval MPoly).comp
      (ComputableInPolyTime.length_bits.comp hX)
    exact hF.preprocess ((((hX.prod hPref).prod hCert).prod (hK.prod hMP)).prod hTab)
  refine ⟨rs, W_A, hrsLen, hW_A, fun y => ?_⟩
  simpa only [W_A, Set.mem_ofPred_eq] using
    (alternation_truncateBlocks (ps := rs) (hleY y) (q := true)
      (P := fun cert => F ((((y.1.1, y.2), cert),
        (KPoly.eval y.1.1.length, MPoly.eval y.1.1.length)), y.1.2) = true)).symm

private theorem alternation_congr_of_length_eq {q : Bool} {ns : List ℕ}
    {P₁ P₂ : List Bool → Prop} (h : ∀ w, w.length = ns.sum → (P₁ w ↔ P₂ w)) :
    Alternation q ns P₁ ↔ Alternation q ns P₂ := by
  induction ns generalizing q P₁ P₂ with
  | nil => simpa using h [] rfl
  | cons n ns ih =>
    cases q with
    | true =>
      simp only [alternation_true_cons]
      exact exists_congr fun u => and_congr_right fun hu =>
        ih fun v hv => h (u ++ v) (by simp [hu, hv])
    | false =>
      simp only [alternation_false_cons]
      exact forall_congr' fun u => imp_congr_right fun hu =>
        ih fun v hv => h (u ++ v) (by simp [hu, hv])

private theorem sum_map_eval_le (rs : List (Polynomial ℕ)) (p : Polynomial ℕ) {a b : ℕ}
    (h : a ≤ p.eval b) :
    (rs.map fun r => r.eval a).sum ≤ ((rs.map fun r => Polynomial.comp r p).sum).eval b := by
  induction rs with
  | nil => simp
  | cons r rs' ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    exact Nat.add_le_add (r.eval_mono h) ih

/-! ### Main Theorem: Sparse Oracles Preserve an Infinite PH -/

/-- **Sparse-oracle preservation of an infinite relativized polynomial hierarchy**:
if `A` has an infinite polynomial hierarchy, `O ∈ SPARSE encBits`, and `A ∈ P^{O ∪ A}`, then
`O ∪ A` also has an infinite polynomial hierarchy. -/
theorem infinitePH_union_of_sparse {A O : Set (List Bool)}
    (hA : InfinitePH A) (hO : O ∈ SPARSE encBits)
    (hAP : A ∈ PWithOracle (O ∪ A) encBits) :
    InfinitePH (O ∪ A) := by
  classical
  intro k heq
  apply hA (k + 2)
  refine Set.Subset.antisymm (SigmaPWithOracle_subset_SigmaPWithOracle_succ A (k + 2) encBits) ?_
  intro L hL
  obtain ⟨p, V, hpPos, hV, hLAlt⟩ := exists_pos_uniform_of_mem_SigmaPWithOracle hL
  let N : List Bool → ℕ := fun x => (k + 3) * p.eval x.length
  let PrefixEval : Set (List Bool × List Bool) :=
    {z | z.2.length ≤ N z.1 ∧
      bitAlt (p.eval z.1.length) (N z.1) true (fun w => V (z.1, w) = true)
        (N z.1 - z.2.length) z.2}
  have hPE_A : PrefixEval ∈ SigmaPWithOracle A (k + 3) (encPair encBits encBits) :=
    prefixEval_mem_SigmaPWithOracle hpPos hV
  have hPE_k : PrefixEval ∈ SigmaPWithOracle (O ∪ A) k (encPair encBits encBits) :=
    SigmaPWithOracle_subset_of_eq_succ heq (k + 3) (encPair encBits encBits)
      (SigmaPWithOracle_subset_of_mem_PWithOracle hAP (k + 3) (encPair encBits encBits) hPE_A)
  obtain ⟨rs, W, hrsLen, hW, hWSpec⟩ := hPE_k
  obtain ⟨F, q, hF, hFSpec⟩ := exists_tableUnionOracle_bool hW
  let lenPairBound : Polynomial ℕ := 2 * Polynomial.X + 1 + Polynomial.C (k + 3) * p
  have hLenZ : ∀ (x pref : List Bool), pref.length ≤ N x →
      (encPair encBits encBits (x, pref)).length ≤ lenPairBound.eval x.length := by
    intro x pref hpref
    simp only [length_encPair, encBits_apply, lenPairBound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_C, N] at hpref ⊢
    omega
  let certLenBound : Polynomial ℕ := (rs.map (·.comp lenPairBound)).sum
  let lenArgBound : Polynomial ℕ := 2 * lenPairBound + 1 + certLenBound
  let MPoly : Polynomial ℕ := q.comp lenArgBound
  obtain ⟨sFn, hsPoly, hsCard⟩ := mem_SPARSE.mp hO
  obtain ⟨cS, dS, hcdS⟩ := polynomiallyBounded_iff_le.mp hsPoly
  let KPoly : Polynomial ℕ := Polynomial.C cS * (MPoly + 1) ^ dS
  let tableLenPoly : Polynomial ℕ := KPoly * (MPoly + 1)
  have hExGoodTable : ∀ x : List Bool, ∃ table : List Bool,
      table.length = tableLenPoly.eval x.length ∧
      ∀ w : List Bool, w.length ≤ MPoly.eval x.length →
        (slotMem (KPoly.eval x.length) (MPoly.eval x.length) table w = true ↔ w ∈ O) := by
    intro x
    set M := MPoly.eval x.length
    set K := KPoly.eval x.length
    have hfin : ({w ∈ O | (encBits w).length ≤ M}).Finite := by
      have hlt : ({w ∈ O | (encBits w).length ≤ M}).encard < ⊤ :=
        lt_of_le_of_lt (hsCard M) (ENat.natCast_lt_top _)
      exact Set.encard_lt_top_iff.mp hlt
    let ℓ : List (List Bool) := hfin.toFinset.toList
    have hℓLen : ℓ.length ≤ K := by
      have h1 : (ℓ.length : ℕ∞) = ({w ∈ O | (encBits w).length ≤ M}).encard := by
        simp only [ℓ, Finset.length_toList, ← Set.encard_coe_eq_coe_finsetCard,
          Set.Finite.coe_toFinset]
      have h2 : (ℓ.length : ℕ∞) ≤ (sFn M : ℕ∞) := h1 ▸ hsCard M
      have h3 : ℓ.length ≤ sFn M := Nat.cast_le.mp h2
      have h4 : sFn M ≤ K := by
        simpa only [K, KPoly, M, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one] using hcdS M
      exact h3.trans h4
    have hℓMem : ∀ w, w ∈ ℓ ↔ w ∈ O ∧ w.length ≤ M := by
      intro w
      simp only [ℓ, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, encBits_apply]
    refine ⟨encodeTable K M ℓ, ?_, fun w hw => ?_⟩
    · rw [length_encodeTable hℓLen (fun w hw' => (hℓMem w).mp hw' |>.2)]
      simp only [tableLenPoly, K, M, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
    · rw [slotMem_encodeTable_iff hℓLen (fun w hw' => (hℓMem w).mp hw' |>.2) hw, hℓMem w]
      exact ⟨And.left, fun h => ⟨h, hw⟩⟩
  let MSet : Set ((List Bool × List Bool) × List Bool) :=
    {y | Alternation true
      (rs.map fun r => r.eval (encPair encBits encBits (y.1.1, y.2)).length)
      fun cert => F ((((y.1.1, y.2), cert),
        (KPoly.eval y.1.1.length, MPoly.eval y.1.1.length)), y.1.2) = true}
  have hMSet_Sigma : MSet ∈ SigmaPWithOracle A k
      (encPair (encPair encBits encBits) encBits) :=
    tableSim_mem_SigmaPWithOracle hrsLen hF KPoly MPoly
  have hMSet_correct : ∀ (x table pref : List Bool),
      (∀ w : List Bool, w.length ≤ MPoly.eval x.length →
        (slotMem (KPoly.eval x.length) (MPoly.eval x.length) table w = true ↔ w ∈ O)) →
      pref.length ≤ N x →
      (((x, table), pref) ∈ MSet ↔ (x, pref) ∈ PrefixEval) := by
    intro x table pref htab hpref
    rw [hWSpec (x, pref)]
    simp only [MSet, Set.mem_ofPred_eq]
    refine alternation_congr_of_length_eq fun cert hcert => ?_
    have hCertLe : cert.length ≤ certLenBound.eval x.length :=
      hcert ▸ sum_map_eval_le rs lenPairBound (hLenZ x pref hpref)
    have hArgLe : (encPair (encPair encBits encBits) encBits ((x, pref), cert)).length ≤
        lenArgBound.eval x.length := by
      have hZ := hLenZ x pref hpref
      rw [length_encPair, encBits_apply]
      simp only [lenArgBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      omega
    have hqLe : q.eval (encPair (encPair encBits encBits) encBits ((x, pref), cert)).length ≤
        MPoly.eval x.length := by
      simpa only [MPoly, Polynomial.eval_comp] using q.eval_mono hArgLe
    rw [hFSpec ((x, pref), cert) (KPoly.eval x.length) (MPoly.eval x.length) table
      (fun w hw => htab w (hw.trans hqLe))]
  let decodePref : List Bool × List Bool → List Bool := fun xu =>
    let n := N xu.1
    let j := (xu.2.take n).count true
    (xu.2.drop n).take j
  have hDecodePref_poly : ComputableInPolyTime decodePref (encPair encBits encBits) encBits := by
    have hN : ComputableInPolyTime (fun xu : List Bool × List Bool => N xu.1)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (k + 3))
        ((ComputableInPolyTime.unary_eval p).comp
          (ComputableInPolyTime.length_bits.comp (.fst _ _)))
    have hU1 := (ComputableInPolyTime.snd _ _).bitsTakeWithInput hN
    have hU2 := (ComputableInPolyTime.snd _ _).bitsDropWithInput hN
    have hJ : ComputableInPolyTime
        (fun xu : List Bool × List Bool => (xu.2.take (N xu.1)).count true)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.countWithInput (encIn := encPair encBits encBits) (encA := encBool)
        ((bits_encList_polyTime encBool).1.comp hU1)
        (ComputableInPolyTime.const true)
    exact hU2.bitsTakeWithInput hJ
  have hDecodePref_le : ∀ x u : List Bool, (decodePref (x, u)).length ≤ N x := by
    intro x u
    dsimp only [decodePref]
    have h1 : ((u.take (N x)).count true) ≤ (u.take (N x)).length := List.count_le_length
    have h2 : (u.take (N x)).length ≤ N x := List.length_take_le _ _
    exact (List.length_take_le _ _).trans (h1.trans h2)
  have hDecodePref_surj : ∀ (x pref : List Bool), pref.length ≤ N x →
      ∃ u : List Bool, u.length = 2 * N x ∧ decodePref (x, u) = pref := by
    intro x pref hpref
    let u₁ := List.replicate pref.length true ++ List.replicate (N x - pref.length) false
    let u₂ := pref ++ List.replicate (N x - pref.length) false
    have hu₁ : u₁.length = N x := by simp [u₁]; omega
    have hu₂ : u₂.length = N x := by simp [u₂]; omega
    refine ⟨u₁ ++ u₂, by simp [hu₁, hu₂]; omega, ?_⟩
    dsimp only [decodePref]
    rw [List.take_left' hu₁, List.drop_left' hu₁]
    have hc : u₁.count true = pref.length := by
      simp [u₁, List.count_append, List.count_replicate]
    rw [hc, List.take_left' rfl]
  let prefOf : (List Bool × List Bool) × List Bool → List Bool := fun z => decodePref (z.1.1, z.2)
  let M_cur : Set ((List Bool × List Bool) × List Bool) :=
    {z | ((z.1.1, z.1.2), prefOf z) ∈ MSet}
  let M_0 : Set ((List Bool × List Bool) × List Bool) :=
    {z | ((z.1.1, z.1.2), prefOf z ++ [false]) ∈ MSet}
  let M_1 : Set ((List Bool × List Bool) × List Bool) :=
    {z | ((z.1.1, z.1.2), prefOf z ++ [true]) ∈ MSet}
  let V_cur : Set ((List Bool × List Bool) × List Bool) :=
    {z | V (z.1.1, prefOf z) = true}
  let AtLeaf : Set ((List Bool × List Bool) × List Bool) :=
    {z | (prefOf z).length = N z.1.1}
  let IsEx : Set ((List Bool × List Bool) × List Bool) :=
    {z | Even ((prefOf z).length / p.eval z.1.1.length)}
  let encZ := encPair (encPair encBits encBits) encBits
  have hPrefOf : ComputableInPolyTime prefOf encZ encBits :=
    hDecodePref_poly.comp (((ComputableInPolyTime.fst _ _).fst').prod (.snd _ _))
  have hMSet_Pi : MSet ∈ PiPWithOracle A (k + 1) encZ :=
    SigmaPWithOracle_subset_PiPWithOracle_succ A k encZ hMSet_Sigma
  have hMSetC_Pi : MSetᶜ ∈ PiPWithOracle A (k + 1) encZ :=
    PiPWithOracle_subset_PiPWithOracle_succ A k encZ (compl_mem_PiPWithOracle_iff.mpr hMSet_Sigma)
  have hInPi_of_red : ∀ (g : ((List Bool × List Bool) × List Bool) →
      ((List Bool × List Bool) × List Bool)),
      ComputableInPolyTime g encZ encZ →
      (g ⁻¹' MSet) ∈ PiPWithOracle A (k + 1) encZ ∧
      (g ⁻¹' MSet)ᶜ ∈ PiPWithOracle A (k + 1) encZ := by
    intro g hg
    exact ⟨PolyTimeReducible.mem_PiPWithOracle ⟨g, hg, fun _ => Iff.rfl⟩ hMSet_Pi,
      PolyTimeReducible.mem_PiPWithOracle ⟨g, hg, fun _ => Iff.rfl⟩ hMSetC_Pi⟩
  have hMcur := hInPi_of_red (fun z => (z.1, prefOf z))
    ((ComputableInPolyTime.fst _ _).prod hPrefOf)
  have hM0 := hInPi_of_red (fun z => (z.1, prefOf z ++ [false]))
    ((ComputableInPolyTime.fst _ _).prod (hPrefOf.bitsAppend (ComputableInPolyTime.const [false])))
  have hM1 := hInPi_of_red (fun z => (z.1, prefOf z ++ [true]))
    ((ComputableInPolyTime.fst _ _).prod (hPrefOf.bitsAppend (ComputableInPolyTime.const [true])))
  have hP_to_Pi : ∀ {S : Set ((List Bool × List Bool) × List Bool)},
      S ∈ PWithOracle A encZ →
      S ∈ PiPWithOracle A (k + 1) encZ ∧ Sᶜ ∈ PiPWithOracle A (k + 1) encZ := by
    intro S hS
    refine ⟨PiPWithOracle_mono (Nat.zero_le (k + 1)) (PiPWithOracle_zero A encZ ▸ hS),
      PiPWithOracle_mono (Nat.zero_le (k + 1)) (PiPWithOracle_zero A encZ ▸ ?_)⟩
    obtain ⟨g, hg, hgS⟩ := hS
    exact ⟨fun z => !g z, hg.map ComputableInPolyTime.bool_not,
      fun z => by simp [Set.mem_compl_iff, hgS z]⟩
  have hVcur := hP_to_Pi (S := V_cur)
    ⟨fun z => V (z.1.1, prefOf z),
      hV.preprocess (((ComputableInPolyTime.fst _ _).fst').prod hPrefOf), fun _ => Iff.rfl⟩
  have hAtLeaf : AtLeaf ∈ PWithOracle A encZ := by
    have hP : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × List Bool =>
          decide ((prefOf z).length = (k + 3) * p.eval z.1.1.length))
        encZ encBool :=
      ComputableInPolyTime.unary_eq'
        (ComputableInPolyTime.length_bits.comp hPrefOf)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (k + 3))
          ((ComputableInPolyTime.unary_eval p).comp
            (ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).fst'))))
    exact ⟨_, ComputableInPolyTime.withOracle hP, fun z => by simp [AtLeaf, N]⟩
  have hAtLeafPi := hP_to_Pi hAtLeaf
  have hIsEx : IsEx ∈ PWithOracle A encZ := by
    have hDiv := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.length_bits.comp hPrefOf)
      ((ComputableInPolyTime.unary_eval p).comp
        (ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).fst')))
    have hMod := ComputableInPolyTime.unary_mod' hDiv (ComputableInPolyTime.const 2)
    have hEv := ComputableInPolyTime.unary_eq' hMod (ComputableInPolyTime.const 0)
    exact ⟨_, ComputableInPolyTime.withOracle hEv, fun z => by simp [IsEx, Nat.even_iff]⟩
  have hIsExPi := hP_to_Pi hIsEx
  have iff_mem_Pi : ∀ {S T : Set ((List Bool × List Bool) × List Bool)},
      S ∈ PiPWithOracle A (k + 1) encZ → Sᶜ ∈ PiPWithOracle A (k + 1) encZ →
      T ∈ PiPWithOracle A (k + 1) encZ → Tᶜ ∈ PiPWithOracle A (k + 1) encZ →
      {z | z ∈ S ↔ z ∈ T} ∈ PiPWithOracle A (k + 1) encZ := by
    intro S T hS hSc hT hTc
    have hEq : {z | z ∈ S ↔ z ∈ T} = (Sᶜ ∪ T) ∩ (S ∪ Tᶜ) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [hEq]
    exact inter_mem_PiPWithOracle (union_mem_PiPWithOracle hSc hT)
      (union_mem_PiPWithOracle hS hTc)
  have hLeafIff := iff_mem_Pi hMcur.1 hMcur.2 hVcur.1 hVcur.2
  have hOrIff : {z | z ∈ M_cur ↔ z ∈ (M_0 ∪ M_1)} ∈ PiPWithOracle A (k + 1) encZ :=
    iff_mem_Pi hMcur.1 hMcur.2
      (union_mem_PiPWithOracle hM0.1 hM1.1)
      (by rw [Set.compl_union]; exact inter_mem_PiPWithOracle hM0.2 hM1.2)
  have hAndIff : {z | z ∈ M_cur ↔ z ∈ (M_0 ∩ M_1)} ∈ PiPWithOracle A (k + 1) encZ :=
    iff_mem_Pi hMcur.1 hMcur.2
      (inter_mem_PiPWithOracle hM0.1 hM1.1)
      (by rw [Set.compl_inter]; exact union_mem_PiPWithOracle hM0.2 hM1.2)
  let StepOK : Set ((List Bool × List Bool) × List Bool) :=
    (AtLeafᶜ ∪ {z | z ∈ M_cur ↔ z ∈ V_cur}) ∩
    ((AtLeaf ∪ IsExᶜ ∪ {z | z ∈ M_cur ↔ z ∈ (M_0 ∪ M_1)}) ∩
     (AtLeaf ∪ IsEx ∪ {z | z ∈ M_cur ↔ z ∈ (M_0 ∩ M_1)}))
  have hStepOK_Pi : StepOK ∈ PiPWithOracle A (k + 1) encZ :=
    inter_mem_PiPWithOracle
      (union_mem_PiPWithOracle hAtLeafPi.2 hLeafIff)
      (inter_mem_PiPWithOracle
        (union_mem_PiPWithOracle (union_mem_PiPWithOracle hAtLeafPi.1 hIsExPi.2) hOrIff)
        (union_mem_PiPWithOracle (union_mem_PiPWithOracle hAtLeafPi.1 hIsExPi.1) hAndIff))
  let uLenPoly : Polynomial ℕ := Polynomial.C (2 * (k + 3)) * p
  let AllSteps : Set (List Bool × List Bool) :=
    {xt | ∀ u : List Bool, u.length = uLenPoly.eval (encPair encBits encBits xt).length →
      (xt, u) ∈ StepOK}
  have hAllSteps_Pi : AllSteps ∈ PiPWithOracle A (k + 1) (encPair encBits encBits) :=
    mem_PiPWithOracle_of_forall (Nat.succ_pos k) hStepOK_Pi uLenPoly
  let RootOK : Set (List Bool × List Bool) := {xt | (xt, []) ∈ MSet}
  have hRootOK_Pi : RootOK ∈ PiPWithOracle A (k + 1) (encPair encBits encBits) :=
    PolyTimeReducible.mem_PiPWithOracle
      ⟨fun xt => (xt, []), (ComputableInPolyTime.id').prod (ComputableInPolyTime.const []),
        fun _ => Iff.rfl⟩ hMSet_Pi
  let GoodTable : Set (List Bool × List Bool) := RootOK ∩ AllSteps
  have hGoodTable_Pi : GoodTable ∈ PiPWithOracle A (k + 1) (encPair encBits encBits) :=
    inter_mem_PiPWithOracle hRootOK_Pi hAllSteps_Pi
  have hL_eq : L = {x | ∃ table : List Bool, table.length = tableLenPoly.eval x.length ∧
      (x, table) ∈ GoodTable} := by
    ext x
    simp only [Set.mem_ofPred_eq, GoodTable, Set.mem_inter_iff, RootOK, AllSteps]
    constructor
    · intro hxL
      obtain ⟨table, htabLen, htab⟩ := hExGoodTable x
      refine ⟨table, htabLen, ?_, ?_⟩
      · rw [hMSet_correct x table [] htab (Nat.zero_le _)]
        refine ⟨Nat.zero_le _, ?_⟩
        rw [bitAlt_iff_alternation_drop (hpPos x.length) (k + 3) true _ [] (Nat.zero_le _)]
        simpa [hLAlt x] using hxL
      · intro u _
        set pref := decodePref (x, u)
        have hprefLe : pref.length ≤ N x := hDecodePref_le x u
        have hcur := hMSet_correct x table pref htab hprefLe
        have hstepPref : ∀ (b : Bool), pref.length < N x →
            (((x, table), pref ++ [b]) ∈ MSet ↔ (x, pref ++ [b]) ∈ PrefixEval) :=
          fun b hlt => hMSet_correct x table (pref ++ [b]) htab (by simp; omega)
        simp only [StepOK, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
          Set.mem_ofPred_eq, AtLeaf, IsEx, M_cur, M_0, M_1, V_cur, prefOf]
        refine ⟨?_, ?_, ?_⟩
        · by_cases hEq : pref.length = N x
          · right
            rw [hcur]
            simp [PrefixEval, hEq, bitAlt, pref]
          · exact Or.inl hEq
        · by_cases hEq : pref.length = N x
          · exact Or.inl (Or.inl hEq)
          · by_cases hEv : Even (pref.length / p.eval x.length)
            · right
              have hlt : pref.length < N x := lt_of_le_of_ne hprefLe hEq
              rw [hcur, hstepPref false hlt, hstepPref true hlt]
              have hrem : N x - pref.length = (N x - (pref.length + 1)) + 1 := by omega
              have hidx : N x - ((N x - (pref.length + 1)) + 1) = pref.length := by omega
              simp only [PrefixEval, Set.mem_ofPred_eq, hprefLe, true_and, List.length_append,
                List.length_singleton, show pref.length + 1 ≤ N x by omega]
              rw [hrem]
              simp [bitAlt, hidx, hEv]
            · exact Or.inl (Or.inr hEv)
        · by_cases hEq : pref.length = N x
          · exact Or.inl (Or.inl hEq)
          · by_cases hEv : Even (pref.length / p.eval x.length)
            · exact Or.inl (Or.inr hEv)
            · right
              have hlt : pref.length < N x := lt_of_le_of_ne hprefLe hEq
              rw [hcur, hstepPref false hlt, hstepPref true hlt]
              have hrem : N x - pref.length = (N x - (pref.length + 1)) + 1 := by omega
              have hidx : N x - ((N x - (pref.length + 1)) + 1) = pref.length := by omega
              simp only [PrefixEval, Set.mem_ofPred_eq, hprefLe, true_and, List.length_append,
                List.length_singleton, show pref.length + 1 ≤ N x by omega]
              rw [hrem]
              simp [bitAlt, hidx, hEv]
    · rintro ⟨table, -, hRoot, hAll⟩
      have hPadU : ∀ pref : List Bool, pref.length ≤ N x →
          ∃ u : List Bool,
            u.length = uLenPoly.eval (encPair encBits encBits (x, table)).length ∧
            decodePref (x, u) = pref := by
        intro pref hpref
        obtain ⟨u₀, hu₀Len, hu₀Dec⟩ := hDecodePref_surj x pref hpref
        have hBig : 2 * N x ≤ uLenPoly.eval (encPair encBits encBits (x, table)).length := by
          have hXle : x.length ≤ (encPair encBits encBits (x, table)).length := by
            simp only [length_encPair, encBits_apply]; omega
          simp only [uLenPoly, N, Polynomial.eval_mul, Polynomial.eval_C]
          have := p.eval_mono hXle
          nlinarith
        let u := u₀ ++ List.replicate
          (uLenPoly.eval (encPair encBits encBits (x, table)).length - 2 * N x) false
        refine ⟨u, ?_, ?_⟩
        · simp only [u, List.length_append, hu₀Len, List.length_replicate]; omega
        dsimp only [decodePref]
        have h1 : u.take (N x) = u₀.take (N x) := by
          simp [u, List.take_append_of_le_length (show N x ≤ u₀.length by omega)]
        have h2 : (u.drop (N x)).take ((u₀.take (N x)).count true) =
            (u₀.drop (N x)).take ((u₀.take (N x)).count true) := by
          have hc : (u₀.take (N x)).count true ≤ (u₀.drop (N x)).length := by
            have := List.count_le_length (a := true) (l := u₀.take (N x))
            have := List.length_take_le (N x) u₀
            simp only [List.length_drop, hu₀Len]; omega
          simp [u, List.drop_append_of_le_length (show N x ≤ u₀.length by omega),
            List.take_append_of_le_length hc]
        rw [h1, h2]
        exact hu₀Dec
      have hInd : ∀ (rem : ℕ) (pref : List Bool), pref.length + rem = N x →
          (((x, table), pref) ∈ MSet ↔
            bitAlt (p.eval x.length) (N x) true (fun w => V (x, w) = true) rem pref) := by
        intro rem
        induction rem with
        | zero =>
          intro pref hlen
          have hEq : pref.length = N x := by omega
          obtain ⟨u, huLen, huDec⟩ := hPadU pref (le_of_eq hEq)
          have hStep := (hAll u huLen).1
          simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, AtLeaf, M_cur, V_cur,
            prefOf, huDec] at hStep
          exact hStep.resolve_left (not_not.mpr hEq)
        | succ rem ih =>
          intro pref hlen
          have hlt : pref.length < N x := by omega
          obtain ⟨u, huLen, huDec⟩ := hPadU pref (Nat.le_of_lt hlt)
          have hStep := (hAll u huLen).2
          have hidx : N x - (rem + 1) = pref.length := by omega
          have h0 := ih (pref ++ [false]) (by simp; omega)
          have h1 := ih (pref ++ [true]) (by simp; omega)
          by_cases hEv : Even (pref.length / p.eval x.length)
          · have hOr := hStep.1
            simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, AtLeaf, IsEx,
              M_cur, M_0, M_1, prefOf, huDec] at hOr
            have hIff := hOr.resolve_left (fun h => h.elim (by omega) (not_not.mpr hEv))
            simp only [bitAlt, hidx, hEv, ↓reduceIte]
            exact hIff.trans (or_congr h0 h1)
          · have hAnd := hStep.2
            simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, AtLeaf, IsEx,
              M_cur, M_0, M_1, prefOf, huDec] at hAnd
            have hIff := hAnd.resolve_left (fun h => h.elim (by omega) hEv)
            simp only [bitAlt, hidx, hEv, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
            exact hIff.trans (and_congr h0 h1)
      have hBitRoot := (hInd (N x) [] (by simp)).mp hRoot
      rw [hLAlt x]
      have hEqAlt := (bitAlt_iff_alternation_drop (hpPos x.length) (k + 3) true
        (fun w => V (x, w) = true) [] (Nat.zero_le _)).mp (by simpa using hBitRoot)
      simpa using hEqAlt
  rw [hL_eq]
  exact mem_SigmaPWithOracle_succ_of_exists_PiPWithOracle hGoodTable_Pi tableLenPoly

end CslibFrontier.Complexity.PH
