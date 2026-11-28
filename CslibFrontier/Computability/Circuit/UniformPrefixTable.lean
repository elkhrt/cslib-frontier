/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Circuit.PrefixTruthTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Polynomial-Time Construction of Prefix Truth-Table Circuits

This module proves that the explicit prefix truth-table generator circuit family `pttCode` and
`pttCircuit` defined in `CslibFrontier.Computability.Circuit.PrefixTruthTable` is uniformly
constructible in polynomial time on a multi-tape Turing machine, under standard Lean axioms.

## Main results

* `CslibFrontier.Circuit.computableInPolyTime_pttCode`: `(1^n, 1^s) ↦ pttCode n s` is computable in
  polynomial time.
* `CslibFrontier.Circuit.computableInPolyTime_pttCircuit_code`: for any polynomial-time
  unary-bounded `s : ℕ → ℕ`, `1^n ↦ (pttCircuit n (s n)).code` is computable in polynomial time.
-/

namespace CslibFrontier.Circuit

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontier.Complexity Turing.MultiTapeTM

public section

/-! ### Uniform polynomial-time construction of `pttCode` and `pttCircuit` -/

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have hfg : f = g := funext h
  exact hfg ▸ hf

private theorem computableInPolyTime_unary_div2 :
    ComputableInPolyTime (fun k : ℕ => k / 2) encUnary encUnary := by
  have h := ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.id'
    (ComputableInPolyTime.binary_shiftRight' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const (encOut := encNat) 1))
  exact h.of_enc_eq fun k => by
    congr 1; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega

private theorem computableInPolyTime_wireBitWidth_unary :
    ComputableInPolyTime wireBitWidth encUnary encUnary :=
  (ComputableInPolyTime.unary_add' ComputableInPolyTime.unary_log_two
    (ComputableInPolyTime.const (encOut := encUnary) 2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compactLen_unary :
    ComputableInPolyTime compactLen encUnary encUnary :=
  (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 5)
      ComputableInPolyTime.id')
    ComputableInPolyTime.unary_log_two).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_two_pow_wireBitWidth :
    ComputableInPolyTime (fun s : ℕ => 2 ^ wireBitWidth s) encUnary encUnary := by
  have hcap : ComputableInPolyTime (fun s : ℕ => 4 * s + 4) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 4)
        ComputableInPolyTime.id')
      (ComputableInPolyTime.const (encOut := encUnary) 4)
  have hpow : ComputableInPolyTime (fun s : ℕ => 2 ^ wireBitWidth s) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp computableInPolyTime_wireBitWidth_unary
  have h := ComputableInPolyTime.binary_min_unary' hcap hpow
  exact h.of_enc_eq fun s => by
    congr 1
    exact (Nat.min_eq_right (two_pow_wireBitWidth_le_add s)).symm

private theorem computableInPolyTime_pttCopySize_unary :
    ComputableInPolyTime pttCopySize encUnary encUnary := by
  have hpow := computableInPolyTime_two_pow_wireBitWidth
  have hm1 : ComputableInPolyTime (fun s : ℕ => 2 ^ wireBitWidth s - 1) encUnary encUnary :=
    ComputableInPolyTime.unary_sub' hpow (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hstep : ComputableInPolyTime pttCopyStepSize encUnary encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 8) hm1)
      (ComputableInPolyTime.const (encOut := encUnary) 18)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' ComputableInPolyTime.id' hstep)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 4)
      hm1)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fixedBits_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => fixedBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2.bits ++ List.replicate p.1 false).take p.1)
      (encPair encUnary encUnary) encBits := by
    have hk := ComputableInPolyTime.natBits.comp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
    have hn := ComputableInPolyTime.fst encUnary encUnary
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hk ((ComputableInPolyTime.bitsReplicate false).comp hn)) hn
  exact h

private lemma length_encGate_le {g : Boolean.Op × List ℕ} {M : ℕ}
    (hlen : g.2.length ≤ 2) (hw : ∀ w ∈ g.2, (encNat w).length ≤ M) :
    (Boolean.encGate g).length ≤ 4 * M + 15 := by
  simp only [Boolean.encGate, Circuit.encGate, length_encPair, Boolean.encOp,
    Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate]
  have hop : g.1.toNat ≤ 4 := by cases g.1 with | const b => cases b <;> decide | _ => decide
  have hlist : (encList encNat g.2).length ≤ g.2.length * (2 * M + 1) :=
    length_encList_le encNat g.2 hw
  have hmul : g.2.length * (2 * M + 1) ≤ 2 * (2 * M + 1) := Nat.mul_le_mul_right _ hlen
  omega

private theorem computableInPolyTime_pttMux2Gates :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => pttMux2Gates q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encList Boolean.encGate) := by
  let encQ := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hq1 := ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)
  have hq2 := ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) encQ encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hq1
  have hsel : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hq1
  have hlo : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp hq2
  have hhi : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp hq2
  have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => ([] : List ℕ))
      encQ (encList encNat) :=
    ComputableInPolyTime.const (encOut := encList encNat) []
  have hmk1 := fun {f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ}
      (hf : ComputableInPolyTime f encQ encNat) =>
    (ComputableInPolyTime.cons encNat).comp (hf.prod hnil)
  have hmk2 := fun {f g : (ℕ × ℕ) × (ℕ × ℕ) → ℕ}
      (hf : ComputableInPolyTime f encQ encNat) (hg : ComputableInPolyTime g encQ encNat) =>
    (ComputableInPolyTime.cons encNat).comp (hf.prod (hmk1 hg))
  have hb1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + 1) encQ encNat :=
    ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (encOut := encNat) 1)
  have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + 2) encQ encNat :=
    ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (encOut := encNat) 2)
  have hg0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (Boolean.Op.not, [q.1.2]))
      encQ Boolean.encGate :=
    ((ComputableInPolyTime.const (encOut := Boolean.encOp) Boolean.Op.not).prod
      (hmk1 hsel)).of_enc_eq fun _ => rfl
  have hg1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (Boolean.Op.and, [q.1.1, q.2.1]))
      encQ Boolean.encGate :=
    ((ComputableInPolyTime.const (encOut := Boolean.encOp) Boolean.Op.and).prod
      (hmk2 hbase hlo)).of_enc_eq fun _ => rfl
  have hg2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (Boolean.Op.and, [q.1.2, q.2.2]))
      encQ Boolean.encGate :=
    ((ComputableInPolyTime.const (encOut := Boolean.encOp) Boolean.Op.and).prod
      (hmk2 hsel hhi)).of_enc_eq fun _ => rfl
  have hg3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (Boolean.Op.or, [q.1.1 + 1, q.1.1 + 2]))
      encQ Boolean.encGate :=
    ((ComputableInPolyTime.const (encOut := Boolean.encOp) Boolean.Op.or).prod
      (hmk2 hb1 hb2)).of_enc_eq fun _ => rfl
  have hgnil : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => ([] : List (Boolean.Op × List ℕ)))
      encQ (encList Boolean.encGate) :=
    ComputableInPolyTime.const (encOut := encList Boolean.encGate) []
  exact ((ComputableInPolyTime.cons Boolean.encGate).comp (hg0.prod
    ((ComputableInPolyTime.cons Boolean.encGate).comp (hg1.prod
      ((ComputableInPolyTime.cons Boolean.encGate).comp (hg2.prod
        ((ComputableInPolyTime.cons Boolean.encGate).comp (hg3.prod hgnil)))))))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_pttMuxLayer_pair :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ =>
        pttMux2Gates (q.1.1.1 + 4 * q.2) q.1.1.2 (q.1.2.getD (2 * q.2) 0)
          (q.1.2.getD (2 * q.2 + 1) 0))
      (encPair (encPair (encPair encNat encNat) (encList encNat)) encUnary)
      (encList Boolean.encGate) := by
  let encP := encPair (encPair encNat encNat) (encList encNat)
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hj := ComputableInPolyTime.snd encP encUnary
  have hjb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.2)
      (encPair encP encUnary) encNat := ComputableInPolyTime.unary_to_binary.comp hj
  have hq11 := (ComputableInPolyTime.fst (encPair encNat encNat) (encList encNat)).comp hq1
  have hb0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1)
      (encPair encP encUnary) encNat := (ComputableInPolyTime.fst encNat encNat).comp hq11
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1 + 4 * q.2)
      (encPair encP encUnary) encNat :=
    ComputableInPolyTime.binary_add' hb0
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 4) hjb)
  have hsel : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.2)
      (encPair encP encUnary) encNat := (ComputableInPolyTime.snd encNat encNat).comp hq11
  have hws' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.2)
      (encPair encP encUnary) (encList encNat) :=
    (ComputableInPolyTime.snd (encPair encNat encNat) (encList encNat)).comp hq1
  have h2j : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => 2 * q.2)
      (encPair encP encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hj
  have h2j1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => 2 * q.2 + 1)
      (encPair encP encUnary) encUnary :=
    ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hlo := ComputableInPolyTime.listGetDWithInput hws' h2j 0
  have hhi := ComputableInPolyTime.listGetDWithInput hws' h2j1 0
  exact polyTime_congr
    (computableInPolyTime_pttMux2Gates.comp ((hbase.prod hsel).prod (hlo.prod hhi)))
    fun _ => by simp only [Function.comp_apply]

private theorem computableInPolyTime_pttMuxLayer_gates :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        (List.range (p.2.length / 2)).flatMap fun j =>
          pttMux2Gates (p.1.1 + 4 * j) p.1.2 (p.2.getD (2 * j) 0) (p.2.getD (2 * j + 1) 0))
      (encPair (encPair encNat encNat) (encList encNat))
      (encList Boolean.encGate) := by
  have hws : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2)
      (encPair (encPair encNat encNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hhalf : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.length / 2)
      (encPair (encPair encNat encNat) (encList encNat)) encUnary :=
    computableInPolyTime_unary_div2.comp ((ComputableInPolyTime.length_list encNat).comp hws)
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => List.range (p.2.length / 2))
      (encPair (encPair encNat encNat) (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hhalf
  exact ComputableInPolyTime.flatMapWithInput
    (encA := encUnary) (encB := Boolean.encGate)
    (encIn := encPair (encPair encNat encNat) (encList encNat))
    (list := fun p => List.range (p.2.length / 2))
    (f := fun p j => pttMux2Gates (p.1.1 + 4 * j) p.1.2 (p.2.getD (2 * j) 0)
      (p.2.getD (2 * j + 1) 0)) hrng computableInPolyTime_pttMuxLayer_pair

private theorem computableInPolyTime_pttMuxLayer_outs :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (List.range (p.2.length / 2)).map fun j => p.1.1 + 4 * j + 3)
      (encPair (encPair encNat encNat) (encList encNat))
      (encList encNat) := by
  let encP := encPair (encPair encNat encNat) (encList encNat)
  have hws : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2) encP (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hhalf : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.length / 2) encP encUnary :=
    computableInPolyTime_unary_div2.comp ((ComputableInPolyTime.length_list encNat).comp hws)
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => List.range (p.2.length / 2))
      encP (encList encUnary) := ComputableInPolyTime.range.comp hhalf
  refine ComputableInPolyTime.mapWithInput hrng ?_
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hj := ComputableInPolyTime.snd encP encUnary
  have hjb := ComputableInPolyTime.unary_to_binary.comp hj
  have hq11 := (ComputableInPolyTime.fst (encPair encNat encNat) (encList encNat)).comp hq1
  have hb0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => q.1.1.1)
      (encPair encP encUnary) encNat := (ComputableInPolyTime.fst encNat encNat).comp hq11
  exact polyTime_congr
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hb0
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 4) hjb))
      (ComputableInPolyTime.const (encOut := encNat) 3))
    fun _ => by simp only [Function.comp_apply]

private theorem computableInPolyTime_pttMuxLayer :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => pttMuxLayer p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encList encNat))
      (encPair (encList Boolean.encGate) (encList encNat)) :=
  computableInPolyTime_pttMuxLayer_gates.prod computableInPolyTime_pttMuxLayer_outs

private theorem computableInPolyTime_pttMuxTreeStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ) × ℕ => pttMuxTreeStep q.1 q.2)
      (encPair (encPair (encPair encNat (encList Boolean.encGate)) (encList encNat)) encNat)
      (encPair (encPair encNat (encList Boolean.encGate)) (encList encNat)) := by
  let encSt := encPair (encPair encNat (encList Boolean.encGate)) (encList encNat)
  have hst := ComputableInPolyTime.fst encSt encNat
  have hsel := ComputableInPolyTime.snd encSt encNat
  have hbg := (ComputableInPolyTime.fst (encPair encNat (encList Boolean.encGate))
    (encList encNat)).comp hst
  have hws := (ComputableInPolyTime.snd (encPair encNat (encList Boolean.encGate))
    (encList encNat)).comp hst
  have hbase := (ComputableInPolyTime.fst encNat (encList Boolean.encGate)).comp hbg
  have hacc := (ComputableInPolyTime.snd encNat (encList Boolean.encGate)).comp hbg
  have hlayer := computableInPolyTime_pttMuxLayer.comp ((hbase.prod hsel).prod hws)
  have hlg := (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp hlayer
  have hlout := (ComputableInPolyTime.snd (encList Boolean.encGate) (encList encNat)).comp hlayer
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list Boolean.encGate).comp hlg)
  have hbase' := ComputableInPolyTime.binary_add' hbase hlen
  have hacc' := (ComputableInPolyTime.listAppend Boolean.encGate).comp (hacc.prod hlg)
  exact (hbase'.prod hacc').prod hlout

private lemma foldl_pttMuxTreeStep_size_bound (base : ℕ) (sels leaves : List ℕ) (i : ℕ) :
    let st := (sels.take i).foldl pttMuxTreeStep ((base, []), leaves)
    st.1.1 ≤ base + 4 * leaves.length ∧
    st.1.2.length ≤ 4 * leaves.length ∧
    st.2.length ≤ leaves.length ∧
    (∀ g ∈ st.1.2, g.2.length ≤ 2 ∧
      ∀ w ∈ g.2, w ≤ max (max base (sels.foldl max 0)) (leaves.foldl max 0) + 4 * leaves.length) ∧
    (∀ w ∈ st.2,
      w ≤ max (max base (sels.foldl max 0)) (leaves.foldl max 0) + 4 * leaves.length) := by
  set M := max (max base (sels.foldl max 0)) (leaves.foldl max 0)
  have hsel_le : ∀ s ∈ sels, s ≤ M := fun s hs => by
    have h1 : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a l ihl =>
        intro acc
        obtain ⟨h1, h2⟩ := ihl (max acc a)
        refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (le_max_right acc x).trans h1
        · exact h2 x hx
    exact ((h1 sels 0).2 s hs).trans ((le_max_right base _).trans (le_max_left _ _))
  have hleaf_le : ∀ w ∈ leaves, w ≤ M := fun w hw => by
    have h1 : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a l ihl =>
        intro acc
        obtain ⟨h1, h2⟩ := ihl (max acc a)
        refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (le_max_right acc x).trans h1
        · exact h2 x hx
    exact ((h1 leaves 0).2 w hw).trans (le_max_right _ _)
  have hgen : ∀ (sl : List ℕ), (∀ s ∈ sl, s ≤ M) →
      let st := sl.foldl pttMuxTreeStep ((base, []), leaves)
      st.1.1 + 4 * st.2.length ≤ base + 4 * leaves.length ∧
      st.1.2.length + 4 * st.2.length ≤ 4 * leaves.length ∧
      st.2.length ≤ leaves.length ∧
      (∀ g ∈ st.1.2, g.2.length ≤ 2 ∧ ∀ w ∈ g.2, w ≤ M + 4 * leaves.length) ∧
      (∀ w ∈ st.2, w ≤ M + 4 * leaves.length) := by
    intro sl hsl
    induction sl using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, by simp, le_rfl, fun _ h => by simp at h, fun w hw =>
        (hleaf_le w hw).trans (Nat.le_add_right _ _)⟩
    | append_singleton sl sel ih =>
      obtain ⟨hb, hg, hwlen, hgw, hww⟩ := ih fun s hs => hsl s (List.mem_append_left _ hs)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := sl.foldl pttMuxTreeStep ((base, []), leaves)
      dsimp only
      rw [pttMuxTreeStep_fst_fst, pttMuxTreeStep_fst_snd, pttMuxTreeStep_snd]
      have hlenL := length_pttMuxLayer st.1.1 sel st.2
      have hselM : sel ≤ M := hsl sel (List.mem_append_right _ (List.mem_singleton_self _))
      have hdiv : 2 * (st.2.length / 2) ≤ st.2.length := Nat.mul_div_le st.2.length 2
      refine ⟨by rw [hlenL.1, hlenL.2]; omega, by rw [List.length_append, hlenL.1, hlenL.2]; omega,
        by rw [hlenL.2]; omega, ?_, ?_⟩
      · intro g hmem
        simp only [List.mem_append] at hmem
        rcases hmem with h1 | h1
        · exact hgw g h1
        · have hbaseM : base ≤ M := (le_max_left _ _).trans (le_max_left _ _)
          exact pttMuxLayer_gates_bounds (B := M + 4 * leaves.length) (by omega)
            (hselM.trans (Nat.le_add_right _ _)) hww h1
      · intro w hw
        have hbaseM : base ≤ M := (le_max_left _ _).trans (le_max_left _ _)
        exact (pttMuxLayer_outs_le hw).trans (by omega)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen (sels.take i) fun s hs => hsel_le s (List.mem_of_mem_take hs)
  exact ⟨by omega, by omega, h3, h4, h5⟩

private theorem computableInPolyTime_pttMuxTree :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => pttMuxTree p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) (encList encNat))
      (encPair (encList Boolean.encGate) encNat) := by
  let encP := encPair (encPair encNat (encList encNat)) (encList encNat)
  let encSt := encPair (encPair encNat (encList Boolean.encGate)) (encList encNat)
  have hbase : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) encP encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encNat (encList encNat)) (encList encNat))
  have hsels : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2) encP
      (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encNat (encList encNat)) (encList encNat))
  have hleaves : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2) encP
      (encList encNat) := ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => ((p.1.1, ([] : List (Boolean.Op × List ℕ))), p.2))
      encP encSt :=
    (hbase.prod (ComputableInPolyTime.const (encOut := encList Boolean.encGate) [])).prod hleaves
  let B : (ℕ × List ℕ) × List ℕ → ℕ := fun p =>
    1000 * ((encP p).length + 1) ^ 2
  have hB : PolyBounded (fun p => (encP p).length) B :=
    PolyBounded.of_forall_le 1000 2 fun _ => le_rfl
  have hfold := ComputableInPolyTime.foldl' (encA := encNat) (encB := encSt)
    (encL := encList encNat) hsels hinit computableInPolyTime_pttMuxTreeStep hB (fun p i _ => by
      obtain ⟨hb, hg, hwlen, hgw, hww⟩ := foldl_pttMuxTreeStep_size_bound p.1.1 p.1.2 p.2 i
      set L := (encP p).length
      have hbase_len : (encNat p.1.1).length ≤ L := by
        dsimp only [L, encP]; simp only [length_encPair]; omega
      have hsels_len : (encList encNat p.1.2).length ≤ L := by
        dsimp only [L, encP]; simp only [length_encPair]; omega
      have hleaves_len : (encList encNat p.2).length ≤ L := by
        dsimp only [L, encP]; simp only [length_encPair]; omega
      have hleaves_card : p.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2).trans
          hleaves_len
      have hmax_size : ∀ (l : List ℕ), (l.foldl max 0).size ≤ (encList encNat l).length := by
        intro l
        have haux : ∀ (acc : ℕ), acc.size ≤ (encList encNat l).length ∨ acc = 0 →
            ∀ x ∈ l, x.size ≤ (encList encNat l).length := fun _ _ x hx => by
          have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l x hx
          rwa [encNat_apply, Nat.size_eq_bits_len] at this
        have hmem : l.foldl max 0 = 0 ∨ l.foldl max 0 ∈ l := by
          have hgen : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = a ∨ l.foldl max a ∈ l := by
            intro l; induction l with
            | nil => intro a; exact Or.inl rfl
            | cons x l ihl =>
              intro a
              rcases ihl (max a x) with h | h
              · rw [List.foldl_cons, h]
                rcases le_total a x with hle | hle
                · right; rw [max_eq_right hle]; exact List.mem_cons_self ..
                · left; exact max_eq_left hle
              · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem _ h
          exact hgen l 0
        rcases hmem with h0 | hm
        · rw [h0]; simp
        · exact haux 0 (Or.inr rfl) _ hm
      set M := max (max p.1.1 (p.1.2.foldl max 0)) (p.2.foldl max 0)
      have hM_size : M.size ≤ L := by
        dsimp only [M]
        have h1 : p.1.1.size ≤ L := by rwa [← Nat.size_eq_bits_len, ← encNat_apply]
        have h2 : (p.1.2.foldl max 0).size ≤ L := (hmax_size p.1.2).trans hsels_len
        have h3 : (p.2.foldl max 0).size ≤ L := (hmax_size p.2).trans hleaves_len
        rcases max_choice (max p.1.1 (p.1.2.foldl max 0)) (p.2.foldl max 0) with h | h
        · rw [h]
          rcases max_choice p.1.1 (p.1.2.foldl max 0) with h' | h' <;> rw [h'] <;> assumption
        · rw [h]; exact h3
      have hbound_enc : ∀ w ≤ M + 4 * p.2.length, (encNat w).length ≤ 5 * L + 2 := by
        intro w hw
        rw [encNat_apply, Nat.size_eq_bits_len]
        calc w.size ≤ (M + 4 * p.2.length).size := Nat.size_le_size hw
          _ ≤ M.size + (4 * p.2.length).size + 1 := Nat.size_add_le M (4 * p.2.length)
          _ ≤ 5 * L + 2 := by
            have h4 : (4 * p.2.length).size ≤ 4 * L :=
              (Nat.size_le_self _).trans (by omega)
            omega
      set st := (p.1.2.take i).foldl pttMuxTreeStep ((p.1.1, []), p.2)
      have hst1_len : (encNat st.1.1).length ≤ 5 * L + 2 :=
        hbound_enc st.1.1 (hb.trans (by
          have : p.1.1 ≤ M := (le_max_left _ _).trans (le_max_left _ _); omega))
      have hst2_len : (encList Boolean.encGate st.1.2).length ≤
          4 * L * (2 * (4 * (5 * L + 2) + 15) + 1) := by
        refine (length_encList_le Boolean.encGate st.1.2 fun g hgm => ?_).trans
          (Nat.mul_le_mul_right _ (hg.trans (by omega)))
        exact length_encGate_le (hgw g hgm).1 fun w hwm => hbound_enc w ((hgw g hgm).2 w hwm)
      have hstw_len : (encList encNat st.2).length ≤ L * (2 * (5 * L + 2) + 1) :=
        (length_encList_le encNat st.2 fun w hwm => hbound_enc w (hww w hwm)).trans
          (Nat.mul_le_mul_right _ (hwlen.trans hleaves_card))
      simp only [encSt, length_encPair, B]
      nlinarith)
  have hfg := (ComputableInPolyTime.snd encNat (encList Boolean.encGate)).comp
    ((ComputableInPolyTime.fst (encPair encNat (encList Boolean.encGate)) (encList encNat)).comp
      hfold)
  have hfw := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
    ((ComputableInPolyTime.snd (encPair encNat (encList Boolean.encGate)) (encList encNat)).comp
      hfold)
  exact hfg.prod hfw

private theorem computableInPolyTime_pttEvalOpGates :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        pttEvalOpGates q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encNat))
      (encList Boolean.encGate) := by
  let encQ :=
    encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encNat)
  have hq1 := ComputableInPolyTime.fst
    (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encNat)
  have hq2 := ComputableInPolyTime.snd
    (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encNat)
  have hq11 := (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)).comp hq1
  have hq12 := (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)).comp hq1
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1)
      encQ encNat := (ComputableInPolyTime.fst encNat encNat).comp hq11
  have hb0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.2)
      encQ encNat := (ComputableInPolyTime.snd encNat encNat).comp hq11
  have hb1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.1)
      encQ encNat := (ComputableInPolyTime.fst encNat encNat).comp hq12
  have hb2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2)
      encQ encNat := (ComputableInPolyTime.snd encNat encNat).comp hq12
  have ha0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (ComputableInPolyTime.fst encNat encNat).comp hq2
  have ha1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      encQ encNat := (ComputableInPolyTime.snd encNat encNat).comp hq2
  have hoff : ∀ c : ℕ, ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1 + c) encQ encNat := fun c =>
    ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (encOut := encNat) c)
  have hnil : ComputableInPolyTime (fun _ : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => ([] : List ℕ))
      encQ (encList encNat) := ComputableInPolyTime.const (encOut := encList encNat) []
  have mk1 := fun {f : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℕ}
      (hf : ComputableInPolyTime f encQ encNat) =>
    (ComputableInPolyTime.cons encNat).comp (hf.prod hnil)
  have mk2 := fun {f g : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ℕ}
      (hf : ComputableInPolyTime f encQ encNat) (hg : ComputableInPolyTime g encQ encNat) =>
    (ComputableInPolyTime.cons encNat).comp (hf.prod (mk1 hg))
  have g1 := fun (op : Boolean.Op) {f} (hf : ComputableInPolyTime f encQ encNat) =>
    (ComputableInPolyTime.const (encOut := Boolean.encOp) op).prod (mk1 hf)
  have g2 := fun (op : Boolean.Op) {f g} (hf : ComputableInPolyTime f encQ encNat)
      (hg : ComputableInPolyTime g encQ encNat) =>
    (ComputableInPolyTime.const (encOut := Boolean.encOp) op).prod (mk2 hf hg)
  have c := fun {g gs} (hg : ComputableInPolyTime g encQ Boolean.encGate)
      (hgs : ComputableInPolyTime gs encQ (encList Boolean.encGate)) =>
    (ComputableInPolyTime.cons Boolean.encGate).comp (hg.prod hgs)
  exact (
    c (g1 .not hb0) <| c (g1 .not hb1) <| c (g1 .not hb2) <| c (g1 .not ha0) <|
    c (g2 .and ha0 ha1) <| c (g2 .or ha0 ha1) <| c (g2 .and hb0 (hoff 1)) <|
    c (g2 .and (hoff 0) hb1) <| c (g2 .and (hoff 7) (hoff 3)) <| c (g2 .and hb0 hb1) <|
    c (g2 .and (hoff 9) (hoff 4)) <| c (g2 .or (hoff 6) (hoff 8)) <|
    c (g2 .or (hoff 11) (hoff 10)) <| c (g2 .and (hoff 2) (hoff 12)) <|
    c (g2 .and (hoff 0) (hoff 1)) <| c (g2 .and hb2 (hoff 14)) <|
    c (g2 .and (hoff 15) (hoff 5)) <| c (g2 .or (hoff 13) (hoff 16)) <|
    ComputableInPolyTime.const (encOut := encList Boolean.encGate) []).of_enc_eq
    fun _ => congrArg _ rfl

private abbrev pttCopyParEnc : ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private abbrev pttCopyStEnc : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ ↪ List Bool :=
  encPair (encPair encNat (encList Boolean.encGate)) (encList encNat)

private abbrev pttCopyInEnc : (ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encNat encUnary)

private theorem computableInPolyTime_pttEvalCopyStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ) =>
        pttEvalCopyStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair pttCopyParEnc pttCopyStEnc) encUnary)
      pttCopyStEnc := by
  let encPar := pttCopyParEnc
  let encSt := pttCopyStEnc
  let encQ := encPair (encPair encPar encSt) encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hpar := (ComputableInPolyTime.fst encPar encSt).comp hq1
  have hst := (ComputableInPolyTime.snd encPar encSt).comp hq1
  have hpar2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hpar
  have hst1 := (ComputableInPolyTime.fst (encPair encNat (encList Boolean.encGate))
    (encList encNat)).comp hst
  have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hpar
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.1.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hpar2
  have hpow : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.1.2.2) encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hpar2
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.2.1.1) encQ encNat :=
    (ComputableInPolyTime.fst encNat (encList Boolean.encGate)).comp hst1
  have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.2.1.2) encQ (encList Boolean.encGate) :=
    (ComputableInPolyTime.snd encNat (encList Boolean.encGate)).comp hst1
  have hvals : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.1.2.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd (encPair encNat (encList Boolean.encGate)) (encList encNat)).comp hst
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.2) encQ encUnary := ComputableInPolyTime.snd _ _
  have hm_bin := ComputableInPolyTime.unary_to_binary.comp hm
  have hoff : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) ×
      List ℕ)) × ℕ => q.2 * (3 + 2 * q.1.1.2.1)) encQ encUnary :=
    ComputableInPolyTime.unary_mul' hi
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 3)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hb))
  have hinW := fun {idx : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ → ℕ}
      (hidx : ComputableInPolyTime idx encQ encUnary) =>
    ((ComputableInPolyTime.unary_lt' hidx hm).ite'
      (ComputableInPolyTime.unary_to_binary.comp hidx) hm_bin).of_enc_eq (g := fun q =>
        pttInputWire q.1.1.1 (idx q)) fun q => by
      congr 1; exact (ite_decide_lt_eq_pttInputWire q.1.1.1 (idx q)).symm
  have hb0 := hinW hoff
  have hb1 := hinW (ComputableInPolyTime.unary_add' hoff
    (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hb2 := hinW (ComputableInPolyTime.unary_add' hoff
    (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hrngB := ComputableInPolyTime.range.comp hb
  have hsels0 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ =>
        (List.range q.1.1.2.1).map fun r =>
          pttInputWire q.1.1.1 (q.2 * (3 + 2 * q.1.1.2.1) + 3 + r))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrngB ?_
    have hp1 := ComputableInPolyTime.fst encQ encUnary
    have hr := ComputableInPolyTime.snd encQ encUnary
    have hoff' := hoff.comp hp1
    have hidx : ComputableInPolyTime (fun p : (((ℕ × ℕ × ℕ) ×
        ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ) × ℕ =>
        p.1.2 * (3 + 2 * p.1.1.1.2.1) + 3 + p.2) (encPair encQ encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hoff' (ComputableInPolyTime.const (encOut := encUnary) 3))
        hr
    have hm' : ComputableInPolyTime (fun p : (((ℕ × ℕ × ℕ) ×
        ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ) × ℕ => p.1.1.1.1)
        (encPair encQ encUnary) encUnary := hm.comp hp1
    exact ((ComputableInPolyTime.unary_lt' hidx hm').ite'
      (ComputableInPolyTime.unary_to_binary.comp hidx)
      (ComputableInPolyTime.unary_to_binary.comp hm')).of_enc_eq fun p => by
        congr 1; exact (ite_decide_lt_eq_pttInputWire _ _).symm
  have hsels1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ =>
        (List.range q.1.1.2.1).map fun r =>
          pttInputWire q.1.1.1 (q.2 * (3 + 2 * q.1.1.2.1) + 3 + q.1.1.2.1 + r))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrngB ?_
    have hp1 := ComputableInPolyTime.fst encQ encUnary
    have hr := ComputableInPolyTime.snd encQ encUnary
    have hoff' := hoff.comp hp1
    have hb' := hb.comp hp1
    have hidx : ComputableInPolyTime (fun p : (((ℕ × ℕ × ℕ) ×
        ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ) × ℕ =>
        p.1.2 * (3 + 2 * p.1.1.1.2.1) + 3 + p.1.1.1.2.1 + p.2)
        (encPair encQ encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hoff'
            (ComputableInPolyTime.const (encOut := encUnary) 3))
          hb')
        hr
    have hm' : ComputableInPolyTime (fun p : (((ℕ × ℕ × ℕ) ×
        ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ) × ℕ => p.1.1.1.1)
        (encPair encQ encUnary) encUnary := hm.comp hp1
    exact ((ComputableInPolyTime.unary_lt' hidx hm').ite'
      (ComputableInPolyTime.unary_to_binary.comp hidx)
      (ComputableInPolyTime.unary_to_binary.comp hm')).of_enc_eq fun p => by
        congr 1; exact (ite_decide_lt_eq_pttInputWire _ _).symm
  have hrep := ComputableInPolyTime.replicate hpow hm_bin
  have hpadded := ComputableInPolyTime.listTakeWithInput
    ((ComputableInPolyTime.listAppend encNat).comp (hvals.prod hrep)) hpow
  have hm0 := computableInPolyTime_pttMuxTree.comp ((hbase.prod hsels0).prod hpadded)
  have hm0g := (ComputableInPolyTime.fst (encList Boolean.encGate) encNat).comp hm0
  have hm0w := (ComputableInPolyTime.snd (encList Boolean.encGate) encNat).comp hm0
  have hbase1 := ComputableInPolyTime.binary_add' hbase
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list Boolean.encGate).comp hm0g))
  have hm1 := computableInPolyTime_pttMuxTree.comp ((hbase1.prod hsels1).prod hpadded)
  have hm1g := (ComputableInPolyTime.fst (encList Boolean.encGate) encNat).comp hm1
  have hm1w := (ComputableInPolyTime.snd (encList Boolean.encGate) encNat).comp hm1
  have hbase2 := ComputableInPolyTime.binary_add' hbase1
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list Boolean.encGate).comp hm1g))
  have hgOp := computableInPolyTime_pttEvalOpGates.comp
    (((hbase2.prod hb0).prod (hb1.prod hb2)).prod (hm0w.prod hm1w))
  have hbase' := ComputableInPolyTime.binary_add' hbase2
    (ComputableInPolyTime.const (encOut := encNat) 18)
  have hwOut := ComputableInPolyTime.binary_add' hbase2
    (ComputableInPolyTime.const (encOut := encNat) 17)
  have hacc1 := (ComputableInPolyTime.listAppend Boolean.encGate).comp (hacc.prod hm0g)
  have hacc2 := (ComputableInPolyTime.listAppend Boolean.encGate).comp (hacc1.prod hm1g)
  have hacc3 := (ComputableInPolyTime.listAppend Boolean.encGate).comp (hacc2.prod hgOp)
  have hvals' := (ComputableInPolyTime.listAppend encNat).comp
    (hvals.prod ((ComputableInPolyTime.cons encNat).comp
      (hwOut.prod (ComputableInPolyTime.const (encOut := encList encNat) []))))
  exact ((hbase'.prod hacc3).prod hvals').of_enc_eq fun _ => congrArg _ rfl

private lemma foldl_pttEvalCopyStep_size_bound (n s base k r : ℕ) :
    let m := compactLen s
    let b := wireBitWidth s
    let pow2b := 2 ^ b
    let st := (List.range r).foldl (pttEvalCopyStep m b pow2b)
      ((base, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
    st.1.1 ≤ base + r * (8 * pow2b + 18) ∧
    st.1.2.length ≤ r * (8 * pow2b + 18) ∧
    st.2.length = n + r ∧
    (∀ g ∈ st.1.2, g.2.length ≤ 2 ∧
      ∀ w ∈ g.2, w ≤ max (m + 2) base + r * (8 * pow2b + 18)) ∧
    (∀ w ∈ st.2, w ≤ max (m + 2) base + r * (8 * pow2b + 18)) := by
  have hfold_max : ∀ (l : List ℕ) (M : ℕ), (∀ x ∈ l, x ≤ M) → l.foldl max 0 ≤ M := by
    intro l M hle
    have hgen : ∀ (l : List ℕ) (a : ℕ), a ≤ M → (∀ x ∈ l, x ≤ M) → l.foldl max a ≤ M := by
      intro l; induction l with
      | nil => intro a ha _; exact ha
      | cons x l ihl =>
        intro a ha hl
        exact ihl (max a x) (max_le ha (hl x (List.mem_cons_self ..)))
          fun y hy => hl y (List.mem_cons_of_mem _ hy)
    exact hgen l 0 (Nat.zero_le M) hle
  set m := compactLen s; set b := wireBitWidth s
  induction r with
  | zero =>
    refine ⟨by simp, by simp, by simp [length_fixedBits], fun _ h => by simp at h, fun w hw => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.mem_map] at hw
    rcases hw with ⟨bit, _, rfl⟩
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      exact (by omega : m ≤ m + 2).trans (le_max_left _ _)
    · simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
      exact (by omega : m + 1 ≤ m + 2).trans (le_max_left _ _)
  | succ r ihr =>
    dsimp only at ihr ⊢
    rcases ihr with ⟨hb_le, hg_len, hv_len, hgw, hvw⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range r).foldl (pttEvalCopyStep m b (2 ^ b))
      ((base, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
    obtain ⟨hst_11, hst_12, hst_2⟩ := pttEvalCopyStep_components m b (2 ^ b) st r
    rw [hst_11, hst_12, hst_2]
    set Mr := max (m + 2) base + r * (8 * 2 ^ b + 18)
    set padded := (st.2 ++ List.replicate (2 ^ b) m).take (2 ^ b)
    set sels0 := (List.range b).map fun r0 => pttInputWire m (r * (3 + 2 * b) + 3 + r0)
    set sels1 := (List.range b).map fun r0 => pttInputWire m (r * (3 + 2 * b) + 3 + b + r0)
    have hpad_len : padded.length = 2 ^ b := by simp [padded, List.length_take]
    have hpad_le : ∀ w ∈ padded, w ≤ Mr := fun w hw => by
      have hmem := List.mem_of_mem_take hw
      simp only [List.mem_append, List.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, rfl⟩
      · exact hvw w h1
      · exact (by omega : m ≤ m + 2).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    have hsel_le : ∀ o, ∀ w ∈ (List.range b).map (fun r0 => pttInputWire m (o + r0)),
        w ≤ Mr := fun o w hw => by
      simp only [List.mem_map] at hw; rcases hw with ⟨r0, _, rfl⟩
      exact (pttInputWire_lt m _).le.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    have hst1_le : st.1.1 ≤ Mr :=
      hb_le.trans (Nat.add_le_add_right (le_max_right _ _) _)
    have hm0 := foldl_pttMuxTreeStep_size_bound st.1.1 sels0 padded sels0.length
    rw [List.take_length] at hm0
    rcases hm0 with ⟨_, hm0_len, _, hm0_gw, hm0_ww⟩
    have hM0 : max (max st.1.1 (sels0.foldl max 0)) (padded.foldl max 0) ≤ Mr :=
      max_le (max_le hst1_le (hfold_max sels0 Mr (hsel_le _))) (hfold_max padded Mr hpad_le)
    have hm0_out : (pttMuxTree st.1.1 sels0 padded).2 ≤ Mr + 4 * 2 ^ b := by
      rcases pttMuxTree_snd_eq_zero_or_mem st.1.1 sels0 padded with h0 | hmem
      · rw [h0]; exact Nat.zero_le _
      · exact (hm0_ww _ hmem).trans (by rw [hpad_len]; omega)
    set base1 := st.1.1 + (pttMuxTree st.1.1 sels0 padded).1.length
    have hbase1_le : base1 ≤ Mr + 4 * 2 ^ b := by
      rw [show base1 = st.1.1 + (pttMuxTree st.1.1 sels0 padded).1.length from rfl,
        pttMuxTree_fst_eq]
      rw [hpad_len] at hm0_len; omega
    have hm1 := foldl_pttMuxTreeStep_size_bound base1 sels1 padded sels1.length
    rw [List.take_length] at hm1
    rcases hm1 with ⟨_, hm1_len, _, hm1_gw, hm1_ww⟩
    have hM1 : max (max base1 (sels1.foldl max 0)) (padded.foldl max 0) ≤ Mr + 4 * 2 ^ b :=
      max_le (max_le hbase1_le
        ((hfold_max sels1 Mr (hsel_le _)).trans (Nat.le_add_right _ _)))
        ((hfold_max padded Mr hpad_le).trans (Nat.le_add_right _ _))
    have hm1_out : (pttMuxTree base1 sels1 padded).2 ≤ Mr + 8 * 2 ^ b := by
      rcases pttMuxTree_snd_eq_zero_or_mem base1 sels1 padded with h0 | hmem
      · rw [h0]; exact Nat.zero_le _
      · exact (hm1_ww _ hmem).trans (by rw [hpad_len]; omega)
    set base2 := base1 + (pttMuxTree base1 sels1 padded).1.length
    have hbase2_le : base2 ≤ Mr + 8 * 2 ^ b := by
      rw [show base2 = base1 + (pttMuxTree base1 sels1 padded).1.length from rfl,
        pttMuxTree_fst_eq]
      rw [hpad_len] at hm1_len; omega
    have hstep_eq : (r + 1) * (8 * 2 ^ b + 18) = r * (8 * 2 ^ b + 18) + (8 * 2 ^ b + 18) := by
      ring
    have hlen_m0 : (pttMuxTree st.1.1 sels0 padded).1.length ≤ 4 * 2 ^ b := by
      rw [pttMuxTree_fst_eq]; rwa [hpad_len] at hm0_len
    have hlen_m1 : (pttMuxTree base1 sels1 padded).1.length ≤ 4 * 2 ^ b := by
      rw [pttMuxTree_fst_eq]; rwa [hpad_len] at hm1_len
    have hlen_m1' :
        (pttMuxTree (st.1.1 + (pttMuxTree st.1.1 sels0 padded).1.length) sels1 padded).1.length ≤
          4 * 2 ^ b := hlen_m1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [base2, base1, sels0, sels1, padded] at hlen_m0 hlen_m1' ⊢
      omega
    · simp only [List.length_append, length_pttEvalOpGates]
      dsimp only [base1, sels0, sels1, padded] at hlen_m0 hlen_m1' ⊢
      omega
    · simp only [List.length_append, List.length_singleton, hv_len]; omega
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · exact ⟨(hgw g hg).1, fun w hw => ((hgw g hg).2 w hw).trans (by omega)⟩
      · exact ⟨(hm0_gw g hg).1, fun w hw =>
          ((hm0_gw g hg).2 w hw).trans (by rw [hpad_len]; omega)⟩
      · exact ⟨(hm1_gw g hg).1, fun w hw =>
          ((hm1_gw g hg).2 w hw).trans (by rw [hpad_len]; omega)⟩
      · have hin : ∀ idx, pttInputWire m idx ≤ Mr := fun idx =>
          (pttInputWire_lt m idx).le.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
        have hgb := pttEvalOpGates_mem_bounds (M := Mr + 8 * 2 ^ b) hbase2_le
          ((hin _).trans (Nat.le_add_right _ _)) ((hin _).trans (Nat.le_add_right _ _))
          ((hin _).trans (Nat.le_add_right _ _)) (hm0_out.trans (by omega)) hm1_out hg
        exact ⟨hgb.1, fun w hw => (hgb.2 w hw).trans (by omega)⟩
    · intro w hw
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact (hvw w hw).trans (by omega)
      · dsimp only [base2, base1, sels0, sels1, padded] at hbase2_le hlen_m0 hlen_m1' ⊢
        omega

private lemma length_pttEvalCopyStep_fold_le (p : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) :
    (pttCopyStEnc
      (((List.range p.1.2).take i).foldl
        (pttEvalCopyStep (compactLen p.1.2) (wireBitWidth p.1.2) (2 ^ wireBitWidth p.1.2))
        ((p.2.1, ([] : List (Boolean.Op × List ℕ))),
          (fixedBits p.1.1 p.2.2).map fun bit =>
            if bit then compactLen p.1.2 + 1 else compactLen p.1.2))).length ≤
      500000 * ((pttCopyInEnc p).length + 1) ^ 4 := by
  set n := p.1.1; set s := p.1.2; set base := p.2.1; set k := p.2.2
  set L := (pttCopyInEnc p).length
  have hnL : n ≤ L := by
    dsimp only [L, pttCopyInEnc, n]
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hsL : s ≤ L := by
    dsimp only [L, pttCopyInEnc, s]
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hbase_len : (encNat base).length ≤ L := by
    dsimp only [L, pttCopyInEnc, base]; simp only [length_encPair]; omega
  have htake : (List.range s).take i = List.range (min i s) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => by simp
  rw [htake]
  set t := min i s
  have ht_le : t ≤ s := Nat.min_le_right i s
  have hpow_le : 2 ^ wireBitWidth s ≤ 4 * s + 4 := two_pow_wireBitWidth_le_add s
  have hm_le : compactLen s ≤ 5 * s * s := compactLen_le_five_sq s
  set m := compactLen s; set b := wireBitWidth s; set pow2b := 2 ^ b
  rcases foldl_pttEvalCopyStep_size_bound n s base k t with ⟨hb_le, hg_len, hv_len, hgw, hvw⟩
  set st := (List.range t).foldl (pttEvalCopyStep m b pow2b)
    ((base, []), (fixedBits n k).map fun bit => if bit then m + 1 else m)
  have hmax_le : max (m + 2) base + t * (8 * pow2b + 18) ≤ base + 90 * (L + 1) ^ 2 := by
    have h1 : m + 2 ≤ 5 * (L + 1) ^ 2 + 2 := by nlinarith
    have h2 : t * (8 * pow2b + 18) ≤ L * (32 * L + 50) :=
      Nat.mul_le_mul (ht_le.trans hsL) (by omega)
    rcases le_total (m + 2) base with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith
  have hbound_enc : ∀ w ≤ max (m + 2) base + t * (8 * pow2b + 18),
      (encNat w).length ≤ 92 * (L + 1) ^ 2 := by
    intro w hw
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hbase_sz : base.size ≤ L := by rwa [← Nat.size_eq_bits_len, ← encNat_apply]
    have h90_sz : (90 * (L + 1) ^ 2).size ≤ 90 * (L + 1) ^ 2 := Nat.size_le_self _
    calc w.size ≤ (base + 90 * (L + 1) ^ 2).size := Nat.size_le_size (hw.trans hmax_le)
      _ ≤ base.size + (90 * (L + 1) ^ 2).size + 1 := Nat.size_add_le _ _
      _ ≤ 92 * (L + 1) ^ 2 := by nlinarith
  have hst1 : (encNat st.1.1).length ≤ 92 * (L + 1) ^ 2 :=
    hbound_enc st.1.1 (hb_le.trans (Nat.add_le_add_right (le_max_right _ _) _))
  have hst2_card : st.1.2.length ≤ 82 * (L + 1) ^ 2 := by
    have h2 : t * (8 * pow2b + 18) ≤ L * (32 * L + 50) :=
      Nat.mul_le_mul (ht_le.trans hsL) (by omega)
    dsimp only [pow2b, b] at h2
    exact hg_len.trans (h2.trans (by nlinarith))
  have hst2 : (encList Boolean.encGate st.1.2).length ≤
      82 * (L + 1) ^ 2 * (2 * (4 * (92 * (L + 1) ^ 2) + 15) + 1) := by
    refine (length_encList_le Boolean.encGate st.1.2 fun g hgm => ?_).trans
      (Nat.mul_le_mul_right _ hst2_card)
    exact length_encGate_le (hgw g hgm).1 fun w hwm => hbound_enc w ((hgw g hgm).2 w hwm)
  have hstv : (encList encNat st.2).length ≤
      (2 * L) * (2 * (92 * (L + 1) ^ 2) + 1) :=
    (length_encList_le encNat st.2 fun w hwm => hbound_enc w (hvw w hwm)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hL2 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (L + 1) ^ 2 = (L + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (L + 1) ^ 2 * (L + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (L + 1) ^ 4 := by ring
  have hL3 : L * (L + 1) ^ 2 ≤ (L + 1) ^ 4 := by nlinarith
  simp only [pttCopyStEnc, length_encPair]
  have hmul4 : (L + 1) ^ 2 * (L + 1) ^ 2 = (L + 1) ^ 4 := by ring
  nlinarith

private def pttEvalCopyStepP (par : ℕ × ℕ × ℕ)
    (st : (ℕ × List (Boolean.Op × List ℕ)) × List ℕ) (i : ℕ) :
    (ℕ × List (Boolean.Op × List ℕ)) × List ℕ :=
  pttEvalCopyStep par.1 par.2.1 par.2.2 st i

private theorem computableInPolyTime_pttEvalCopyGates_fold :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range p.1.2).foldl
          (pttEvalCopyStep (compactLen p.1.2) (wireBitWidth p.1.2) (2 ^ wireBitWidth p.1.2))
          ((p.2.1, []), (fixedBits p.1.1 p.2.2).map fun bit =>
            if bit then compactLen p.1.2 + 1 else compactLen p.1.2))
      pttCopyInEnc pttCopyStEnc := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encNat encUnary)
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encNat encUnary)
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) pttCopyInEnc encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hp1
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) pttCopyInEnc encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hp1
  have hbase : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) pttCopyInEnc encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp hp2
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) pttCopyInEnc encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp hp2
  have hm := computableInPolyTime_compactLen_unary.comp hs
  have hb := computableInPolyTime_wireBitWidth_unary.comp hs
  have hpow := computableInPolyTime_two_pow_wireBitWidth.comp hs
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (compactLen p.1.2, wireBitWidth p.1.2, 2 ^ wireBitWidth p.1.2))
      pttCopyInEnc pttCopyParEnc :=
    polyTime_congr (hm.prod (hb.prod hpow)) fun _ => by simp only [Function.comp_apply]
  have hrngS : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => List.range p.1.2)
      pttCopyInEnc (encList encUnary) :=
    polyTime_congr (ComputableInPolyTime.range.comp hs) fun _ => by simp only [Function.comp_apply]
  have hfb := computableInPolyTime_fixedBits_unary.comp (hn.prod hk)
  have hinitVals : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (fixedBits p.1.1 p.2.2).map fun bit =>
          if bit then compactLen p.1.2 + 1 else compactLen p.1.2)
      pttCopyInEnc (encList encNat) := by
    have hfbL : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => fixedBits p.1.1 p.2.2)
        pttCopyInEnc (encList encBool) :=
      polyTime_congr (ComputableInPolyTime.bitsToList.comp hfb)
        fun _ => by simp only [Function.comp_apply]
    refine ComputableInPolyTime.mapWithInput (encA := encBool) (encB := encNat)
      (encIn := pttCopyInEnc)
      (list := fun p : (ℕ × ℕ) × (ℕ × ℕ) => fixedBits p.1.1 p.2.2)
      (f := fun p bit => if bit then compactLen p.1.2 + 1 else compactLen p.1.2) hfbL ?_
    have hbit := ComputableInPolyTime.snd pttCopyInEnc encBool
    have hm' := ComputableInPolyTime.unary_to_binary.comp
      (hm.comp (ComputableInPolyTime.fst pttCopyInEnc encBool))
    have hm1' := ComputableInPolyTime.binary_add' hm'
      (ComputableInPolyTime.const (encIn := encPair pttCopyInEnc encBool) (encOut := encNat) 1)
    exact polyTime_congr (hbit.ite' hm1' hm') fun _ => by simp only [Function.comp_apply]
  have hnil : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (ℕ × ℕ) => ([] : List (Boolean.Op × List ℕ)))
      pttCopyInEnc (encList Boolean.encGate) :=
    ComputableInPolyTime.const (encIn := pttCopyInEnc) (encOut := encList Boolean.encGate) []
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((p.2.1, ([] : List (Boolean.Op × List ℕ))),
          (fixedBits p.1.1 p.2.2).map fun bit =>
            if bit then compactLen p.1.2 + 1 else compactLen p.1.2))
      pttCopyInEnc pttCopyStEnc :=
    (hbase.prod hnil).prod hinitVals
  have hstepP : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × ((ℕ × List (Boolean.Op × List ℕ)) × List ℕ)) × ℕ =>
        pttEvalCopyStepP q.1.1 q.1.2 q.2)
      (encPair (encPair pttCopyParEnc pttCopyStEnc) encUnary) pttCopyStEnc :=
    polyTime_congr computableInPolyTime_pttEvalCopyStep fun _ => rfl
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => 500000 * ((pttCopyInEnc p).length + 1) ^ 4
  have hB : PolyBounded (fun p => (pttCopyInEnc p).length) B :=
    PolyBounded.of_forall_le 500000 4 fun _ => le_rfl
  have hfold := ComputableInPolyTime.foldlWith (encIn := pttCopyInEnc) (encA := encUnary)
    (encB := pttCopyStEnc) (encL := encList encUnary) (encP := pttCopyParEnc)
    (par := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (compactLen p.1.2, wireBitWidth p.1.2, 2 ^ wireBitWidth p.1.2))
    (list := fun p : (ℕ × ℕ) × (ℕ × ℕ) => List.range p.1.2)
    (init := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((p.2.1, ([] : List (Boolean.Op × List ℕ))),
        (fixedBits p.1.1 p.2.2).map fun bit =>
          if bit then compactLen p.1.2 + 1 else compactLen p.1.2))
    (step := pttEvalCopyStepP)
    hpar hrngS hinit hstepP hB (fun p i _ => by
      have heq : pttEvalCopyStepP (compactLen p.1.2, wireBitWidth p.1.2, 2 ^ wireBitWidth p.1.2) =
          pttEvalCopyStep (compactLen p.1.2) (wireBitWidth p.1.2) (2 ^ wireBitWidth p.1.2) :=
        funext fun _ => funext fun _ => rfl
      rw [heq]
      exact length_pttEvalCopyStep_fold_le p i)
  exact polyTime_congr hfold fun p => by
    have heq : pttEvalCopyStepP (compactLen p.1.2, wireBitWidth p.1.2, 2 ^ wireBitWidth p.1.2) =
        pttEvalCopyStep (compactLen p.1.2) (wireBitWidth p.1.2) (2 ^ wireBitWidth p.1.2) :=
      funext fun _ => funext fun _ => rfl
    rw [heq]

private theorem computableInPolyTime_pttEvalCopyGates :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => pttEvalCopyGates p.1.1 p.1.2 p.2.1 p.2.2)
      pttCopyInEnc
      (encPair (encList Boolean.encGate) encNat) := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encNat encUnary)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) pttCopyInEnc encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hp1
  have hm := computableInPolyTime_compactLen_unary.comp hs
  have hb := computableInPolyTime_wireBitWidth_unary.comp hs
  have hpow := computableInPolyTime_two_pow_wireBitWidth.comp hs
  have hfold := computableInPolyTime_pttEvalCopyGates_fold
  have hst_bg := (ComputableInPolyTime.fst (encPair encNat (encList Boolean.encGate))
    (encList encNat)).comp hfold
  have hst_base := (ComputableInPolyTime.fst encNat (encList Boolean.encGate)).comp hst_bg
  have hst_acc := (ComputableInPolyTime.snd encNat (encList Boolean.encGate)).comp hst_bg
  have hst_vals := (ComputableInPolyTime.snd (encPair encNat (encList Boolean.encGate))
    (encList encNat)).comp hfold
  have hrngB : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => List.range (wireBitWidth p.1.2))
      pttCopyInEnc (encList encUnary) :=
    polyTime_congr (ComputableInPolyTime.range.comp hb) fun _ => by simp only [Function.comp_apply]
  have hselsOut : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range (wireBitWidth p.1.2)).map fun r =>
          pttInputWire (compactLen p.1.2) (p.1.2 * (3 + 2 * wireBitWidth p.1.2) + r))
      pttCopyInEnc (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
      (encIn := pttCopyInEnc)
      (list := fun p : (ℕ × ℕ) × (ℕ × ℕ) => List.range (wireBitWidth p.1.2))
      (f := fun p r =>
        pttInputWire (compactLen p.1.2) (p.1.2 * (3 + 2 * wireBitWidth p.1.2) + r)) hrngB ?_
    have hs' := hs.comp (ComputableInPolyTime.fst pttCopyInEnc encUnary)
    have hm' := hm.comp (ComputableInPolyTime.fst pttCopyInEnc encUnary)
    have hb' := hb.comp (ComputableInPolyTime.fst pttCopyInEnc encUnary)
    have hr := ComputableInPolyTime.snd pttCopyInEnc encUnary
    have hidx : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        q.1.1.2 * (3 + 2 * wireBitWidth q.1.1.2) + q.2) (encPair pttCopyInEnc encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hs'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.const (encIn := encPair pttCopyInEnc encUnary)
              (encOut := encUnary) 3)
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.const (encIn := encPair pttCopyInEnc encUnary)
                (encOut := encUnary) 2)
              hb')))
        hr
    exact polyTime_congr ((ComputableInPolyTime.unary_lt' hidx hm').ite'
      (ComputableInPolyTime.unary_to_binary.comp hidx)
      (ComputableInPolyTime.unary_to_binary.comp hm')) fun q => by
        exact ite_decide_lt_eq_pttInputWire _ _
  have hm_bin := ComputableInPolyTime.unary_to_binary.comp hm
  have hrep := ComputableInPolyTime.replicate (encIn := pttCopyInEnc) (encA := encNat) hpow hm_bin
  have hpaddedOut := ComputableInPolyTime.listTakeWithInput (encIn := pttCopyInEnc) (encA := encNat)
    ((ComputableInPolyTime.listAppend encNat).comp (hst_vals.prod hrep)) hpow
  have hmOut := computableInPolyTime_pttMuxTree.comp ((hst_base.prod hselsOut).prod hpaddedOut)
  have hmOut_g := (ComputableInPolyTime.fst (encList Boolean.encGate) encNat).comp hmOut
  have hmOut_w := (ComputableInPolyTime.snd (encList Boolean.encGate) encNat).comp hmOut
  exact polyTime_congr
    (((ComputableInPolyTime.listAppend Boolean.encGate).comp (hst_acc.prod hmOut_g)).prod hmOut_w)
    fun _ => rfl

/-- **Uniform polynomial-time construction of `pttCode n s`** from `(1^n, 1^s)`. -/
theorem computableInPolyTime_pttCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => pttCode p.1 p.2)
      (encPair encUnary encUnary) Boolean.encCode := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hs := ComputableInPolyTime.snd encUnary encUnary
  have hm := computableInPolyTime_compactLen_unary.comp hs
  have hcsz := computableInPolyTime_pttCopySize_unary.comp hs
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (compactLen p.2 + 1))
      (encPair encUnary encUnary) (encList encUnary) :=
    polyTime_congr
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const (encOut := encUnary) 1)))
      fun _ => by simp only [Function.comp_apply]
  have harg : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        ((q.1.1, q.1.2), (compactLen q.1.2 + 2 + q.2 * pttCopySize q.1.2, q.2)))
      (encPair (encPair encUnary encUnary) encUnary) pttCopyInEnc := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hk := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hm' := hm.comp hq1
    have hcsz' := hcsz.comp hq1
    have hbaseU : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => compactLen q.1.2 + 2 + q.2 * pttCopySize q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const (encOut := encUnary) 2))
        (ComputableInPolyTime.unary_mul' hk hcsz')
    exact polyTime_congr
      (hq1.prod ((ComputableInPolyTime.unary_to_binary.comp hbaseU).prod hk))
      fun _ => by simp only [Function.comp_apply]
  have hcopy := computableInPolyTime_pttEvalCopyGates.comp harg
  have hcopy_g : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (pttEvalCopyGates q.1.1 q.1.2 (compactLen q.1.2 + 2 + q.2 * pttCopySize q.1.2) q.2).1)
      (encPair (encPair encUnary encUnary) encUnary) (encList Boolean.encGate) :=
    polyTime_congr ((ComputableInPolyTime.fst (encList Boolean.encGate) encNat).comp hcopy)
      fun _ => by simp only [Function.comp_apply]
  have hcopy_w : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (pttEvalCopyGates q.1.1 q.1.2 (compactLen q.1.2 + 2 + q.2 * pttCopySize q.1.2) q.2).2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    polyTime_congr ((ComputableInPolyTime.snd (encList Boolean.encGate) encNat).comp hcopy)
      fun _ => by simp only [Function.comp_apply]
  have hbody := ComputableInPolyTime.flatMapWithInput
    (encA := encUnary) (encB := Boolean.encGate) (encIn := encPair encUnary encUnary)
    (list := fun p : ℕ × ℕ => List.range (compactLen p.2 + 1))
    (f := fun p k =>
      (pttEvalCopyGates p.1 p.2 (compactLen p.2 + 2 + k * pttCopySize p.2) k).1) hrng hcopy_g
  have houts := ComputableInPolyTime.mapWithInput
    (encA := encUnary) (encB := encNat) (encIn := encPair encUnary encUnary)
    (list := fun p : ℕ × ℕ => List.range (compactLen p.2 + 1))
    (f := fun p k =>
      (pttEvalCopyGates p.1 p.2 (compactLen p.2 + 2 + k * pttCopySize p.2) k).2) hrng hcopy_w
  have hhdr : ComputableInPolyTime
      (fun _ : ℕ × ℕ => ([(.const false, []), (.const true, [])] : List (Boolean.Op × List ℕ)))
      (encPair encUnary encUnary) (encList Boolean.encGate) :=
    ComputableInPolyTime.const (encOut := encList Boolean.encGate) _
  exact polyTime_congr
    (((ComputableInPolyTime.listAppend Boolean.encGate).comp (hhdr.prod hbody)).prod houts)
    fun _ => rfl

/-- **Uniform polynomial-time construction of `(pttCircuit n (s n)).code`** for any polynomial-time
unary-bounded size function `s : ℕ → ℕ`. -/
theorem computableInPolyTime_pttCircuit_code {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun n => (pttCircuit n (s n)).code) encUnary Boolean.encCode := by
  refine (computableInPolyTime_pttCode.comp
    (ComputableInPolyTime.id'.prod hs)).of_enc_eq fun n => ?_
  simp only [Function.comp_apply, pttCircuit_code]

end

end CslibFrontier.Circuit
