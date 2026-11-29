/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher
public import CslibFrontier.Computability.Kolmogorov.CanonicalMatcher
public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Computability.Kolmogorov.SpaceBounded
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Foundations.Computability.DistinctValues
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Computability.Primrec.List

/-!
# Muchnik's Conditional Compression Theorem via Online Bipartite Matching Extractors

This module proves **Muchnik's conditional compression theorem** by combining conditional and
space-bounded Kolmogorov complexity (`SpaceBounded`), bipartite collision-avoidance and online
layered matching extractors (`BipartiteMatcher`), and canonical computable halving expanders
(`CanonicalMatcher`).

For all `x` and `y` with `n = x.size` and `k = (condUniversal y).complexity x`, there exists a
short compressed fingerprint `p` of binary length at most `k + 4` that is both:

* computable from `x` alone using `O(log n)` advice bits
  (`(condUniversal x).complexity p ≤ 2 * n.size + 2 * n.size.size + O(1)`), and
* sufficient to reconstruct `x` from `(p, y)` using `O(log n)` advice bits
  (`(condUniversal (Nat.pair p y)).complexity x ≤ 2 * n.size + 2 * n.size.size + O(1)`).

We further establish bridges from `condPlain` (`C(x | y)`) and `condSpaceBounded` (`C^s(x | y)`)
into `condUniversal`, apply collision-avoidance hash families, explicit Toeplitz isolation, and
online layered matching directly to the computable space-bounded target set `condSpaceTargetSet`,
and provide concrete non-vacuity witnesses.

## Main results

* `Cslib.Kolmogorov.exists_muchnik_compression`: **Muchnik's conditional compression theorem** for
  plain conditional Kolmogorov complexity `condUniversal`.
* `Cslib.Kolmogorov.exists_muchnik_compression_of_lt_two_pow`: parameterized version for any
  bit-length bound `n` with `x < 2 ^ n`.
* `Cslib.Kolmogorov.exists_ecomplexity_condUniversal_le_condPlain`,
  `Cslib.Kolmogorov.exists_ecomplexity_condUniversal_le_condSpaceBounded`,
  `Cslib.Kolmogorov.exists_muchnik_compression_of_condSpaceBounded`: bridges from `condPlain` and
  `condSpaceBounded` (`C^s(x | y)`) to Muchnik compression.
* `Cslib.Kolmogorov.condSpaceTargetSet_has_unique_witness`,
  `Cslib.Kolmogorov.condSpaceTargetSet_toeplitz_isolated`,
  `Cslib.Kolmogorov.condSpaceTargetSet_online_matched`: collision avoidance, explicit Toeplitz
  isolation, and online layered matching on space-bounded conditional target sets.
* `Cslib.Kolmogorov.toyHash_isCollisionAvoiding`, `Cslib.Kolmogorov.greedyLayerMatch_example`,
  `Cslib.Kolmogorov.muchnik_compression_nonvacuous`: concrete non-vacuity witnesses.
-/

public section

namespace Cslib.Kolmogorov

open Encodable Denumerable
open Cslib.BitString Cslib.Kolmogorov.DescriptionMethod

private theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-! ### Encoder and recovery decoders for Muchnik compression -/

private theorem primrec_nat_size : Primrec Nat.size := by
  have hstep : Primrec₂ fun (n : ℕ) (ak : ℕ × ℕ) =>
      if n < 2 ^ ak.2 then ak.1 else ak.2 + 1 :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.nat_lt.comp Primrec.fst
        (primrec₂_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec fun n : ℕ =>
      (List.range (n + 1)).foldl (fun acc k => if n < 2 ^ k then acc else k + 1) 0 :=
    (Primrec.list_foldl (Primrec.list_range.comp Primrec.succ) (Primrec.const 0) hstep).of_eq
      fun _ => rfl
  refine hfold.of_eq fun n => ?_
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl (fun acc k => if n < 2 ^ k then acc else k + 1) 0 =
        min m n.size := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : n < 2 ^ m
      · have hsz : n.size ≤ m := Nat.size_le.mpr hlt
        simp only [hlt, ↓reduceIte]
        omega
      · have hsz : m < n.size := Nat.lt_size.mpr (Nat.le_of_not_lt hlt)
        simp only [hlt, ↓reduceIte]
        omega
  rw [hgen (n + 1)]
  have hle : n.size ≤ n + 1 := (Nat.size_le_self n).trans (Nat.le_succ n)
  exact Nat.min_eq_right hle

/-- Encoder computing the compressed fingerprint `p` from `x` alone and a `O(log |x|)`-bit advice
string `q`: `false :: _` produces the overflow label `0`, while `true :: selfDelimitingCode j ++ s`
evaluates layer `j` at seed `s` on `x`. -/
private noncomputable def fingerprintDecoder (x : ℕ) (q : List Bool) : ℕ :=
  match q[0]? with
  | none => 0
  | some false => 0
  | some true =>
    let pq := decodeSelfDelimiting q.tail
    let j := pq.1.foldr Nat.bit 0
    let s := pq.2.foldr Nat.bit 0
    let g := canonicalLayerTable x.size j
    8 * 2 ^ j - 7 + g.getD (x * (x.size + 5) + s) 0

private theorem computable₂_fingerprintDecoder : Computable₂ fingerprintDecoder := by
  have hd := primrec_decodeSelfDelimiting.to_comp
  have hsize := primrec_nat_size.to_comp
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec₂_pow.to_comp
  have htail : Computable fun p : ℕ × List Bool => p.2.tail :=
    Primrec.list_tail.to_comp.comp Computable.snd
  have hx : Computable fun p : (ℕ × List Bool) × Bool => p.1.1 :=
    Computable.fst.comp Computable.fst
  have hpq : Computable fun p : (ℕ × List Bool) × Bool => decodeSelfDelimiting p.1.2.tail :=
    hd.comp (htail.comp Computable.fst)
  have hj := Primrec.list_foldr_nat_bit.to_comp.comp (Computable.fst.comp hpq)
  have hs := Primrec.list_foldr_nat_bit.to_comp.comp (Computable.snd.comp hpq)
  have hxs := hsize.comp hx
  have hg := computable₂_canonicalLayerTable.comp hxs hj
  have hidx := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp hx
      (Primrec.nat_add.to_comp.comp hxs (Computable.const 5)))
    hs
  have hval := (Primrec.list_getD 0).to_comp.comp hg hidx
  have hres := Primrec.nat_add.to_comp.comp
    (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (hpow.comp (Computable.const 2) hj))
      (Computable.const 7))
    hval
  have hsome : Computable₂ fun (p : ℕ × List Bool) (b : Bool) =>
      bif b then
        let pq := decodeSelfDelimiting p.2.tail
        let j := pq.1.foldr Nat.bit 0
        let s := pq.2.foldr Nat.bit 0
        let g := canonicalLayerTable p.1.size j
        8 * 2 ^ j - 7 + g.getD (p.1 * (p.1.size + 5) + s) 0
      else 0 :=
    (Computable.cond Computable.snd hres (Computable.const 0)).to₂
  have hhead : Computable fun p : ℕ × List Bool => p.2[0]? :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 0)
  exact Computable₂.mk <| (Computable.option_casesOn hhead (Computable.const 0) hsome).of_eq
    fun ⟨x, q⟩ => by
      unfold fingerprintDecoder
      cases q[0]? with
      | none => rfl
      | some b => cases b <;> rfl

/-- Clocked evaluation of `condUniversal y` on program `p` with fuel `t` via `Code.evaln`. -/
private def condUniversalEvaln (y : ℕ) (p : List Bool) (t : ℕ) : Option ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting p).1.foldr Nat.bit 0)).evaln t
    (Nat.pair y (Encodable.encode (decodeSelfDelimiting p).2))

private theorem primrec_condUniversalEvaln :
    Primrec fun a : (ℕ × List Bool) × ℕ => condUniversalEvaln a.1.1 a.1.2 a.2 := by
  let A := (ℕ × List Bool) × ℕ
  have ha1 : Primrec fun a : A => a.1.1 := Primrec.fst.comp Primrec.fst
  have ha2 : Primrec fun a : A => a.1.2 := Primrec.snd.comp Primrec.fst
  have ha3 : Primrec fun a : A => a.2 := Primrec.snd
  have hd : Primrec fun a : A => decodeSelfDelimiting a.1.2 :=
    primrec_decodeSelfDelimiting.comp ha2
  have hcode : Primrec fun a : A =>
      Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting a.1.2).1.foldr Nat.bit 0) :=
    (Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp hd))
  have harg : Primrec fun a : A =>
      Nat.pair a.1.1 (Encodable.encode (decodeSelfDelimiting a.1.2).2) :=
    Primrec₂.natPair.comp ha1 (Primrec.encode.comp (Primrec.snd.comp hd))
  exact (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair ha3 hcode) harg)).of_eq
    fun _ => rfl

/-- Clocked enumeration event for `{z < 2 ^ n | (condUniversal y).ecomplexity z ≤ k}`. -/
private def condEvent (nky : (ℕ × ℕ) × ℕ) (t : ℕ) : Option ℕ :=
  let n := nky.1.1
  let k := nky.1.2
  let y := nky.2
  (Encodable.decode (α := List Bool) t.unpair.1).bind fun p =>
    if p.length ≤ k then
      (condUniversalEvaln y p t.unpair.2).bind fun z =>
        if z < 2 ^ n then some z else none
    else none

private theorem primrec₂_condEvent : Primrec₂ condEvent := by
  have hz : Primrec₂ fun (a : ((ℕ × ℕ) × ℕ) × ℕ) (z : ℕ) =>
      if z < 2 ^ a.1.1.1 then some z else none :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd
        (primrec₂_pow.comp (Primrec.const 2)
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const none)
  have hp : Primrec₂ fun (a : ((ℕ × ℕ) × ℕ) × ℕ) (p : List Bool) =>
      if p.length ≤ a.1.1.2 then
        (condUniversalEvaln a.1.2 p a.2.unpair.2).bind fun z =>
          if z < 2 ^ a.1.1.1 then some z else none
      else none :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.option_bind
        (primrec_condUniversalEvaln.comp
          (Primrec.pair
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))))
        (hz.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right))
      (Primrec.const none)
  exact Primrec₂.mk <| Primrec.option_bind
    (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))) hp

private theorem exists_condEvent_eq_some_iff {n k y z : ℕ} :
    (∃ t : ℕ, condEvent ((n, k), y) t = some z) ↔
      z < 2 ^ n ∧ (condUniversal y).ecomplexity z ≤ k := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨p, -, ht⟩ := Option.bind_eq_some_iff.mp ht
    split_ifs at ht with hlen
    obtain ⟨z', hz', hlt⟩ := Option.bind_eq_some_iff.mp ht
    split_ifs at hlt with hzn
    have rflz : z' = z := Option.some.inj hlt
    subst rflz
    have hprod : (condUniversal y).Produces p z' :=
      condUniversal_produces_iff.mpr (Nat.Partrec.Code.evaln_complete.mpr ⟨t.unpair.2, hz'⟩)
    exact ⟨hzn, (ecomplexity_le_length hprod).trans (Nat.cast_le.mpr hlen)⟩
  · rintro ⟨hzn, hle⟩
    obtain ⟨p, hp, hlen⟩ :=
      exists_length_eq_ecomplexity (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp (condUniversal_produces_iff.mp hp)
    have hplen : p.length ≤ k := mod_cast hlen.trans_le hle
    exact ⟨Nat.pair (Encodable.encode p) fuel,
      by simp [condEvent, condUniversalEvaln, hplen, hzn, Option.mem_def.mp hfuel]⟩

private def lookupLabel (pairs : List (ℕ × ℕ)) (p : ℕ) : Option ℕ :=
  pairs.foldl (fun acc entry =>
    match acc with
    | some z => some z
    | none => if entry.2 = p then some entry.1 else none) none

private theorem primrec₂_lookupLabel : Primrec₂ lookupLabel := by
  have hstep : Primrec₂ fun (qp : List (ℕ × ℕ) × ℕ) (ae : Option ℕ × (ℕ × ℕ)) =>
      match ae.1 with
      | some z => some z
      | none => if ae.2.2 = qp.2 then some ae.2.1 else none :=
    Primrec₂.mk <| (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const none))
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun ⟨qp, ⟨acc, e⟩⟩ => by
        cases acc <;> rfl
  exact Primrec₂.mk <| (Primrec.list_foldl Primrec.fst (Primrec.const none) hstep).of_eq
    fun _ => rfl

private lemma lookupLabel_eq_some_of_mem {pairs : List (ℕ × ℕ)} {z p : ℕ}
    (hnd : (pairs.map Prod.snd).Nodup) (hmem : (z, p) ∈ pairs) :
    lookupLabel pairs p = some z := by
  have hgen : ∀ (l : List (ℕ × ℕ)),
      (∀ z', (z', p) ∈ l → z' = z) → (z, p) ∈ l →
        l.foldl (fun acc entry =>
          match acc with
          | some u => some u
          | none => if entry.2 = p then some entry.1 else none) none = some z := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ h; simp at h
    | append_singleton l e ih =>
      intro huniq hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases List.mem_append.mp hmem with hm | hm
      · rw [ih (fun z' hz' => huniq z' (List.mem_append_left _ hz')) hm]
      · simp only [List.mem_singleton] at hm
        subst hm
        by_cases hprev : ∃ z', (z', p) ∈ l
        · obtain ⟨z', hz'⟩ := hprev
          have rflz : z' = z := huniq z' (List.mem_append_left _ hz')
          subst rflz
          rw [ih (fun u hu => huniq u (List.mem_append_left _ hu)) hz']
        · have hnone : l.foldl (fun acc entry =>
              match acc with
              | some u => some u
              | none => if entry.2 = p then some entry.1 else none) none = none := by
            clear ih huniq hmem
            revert hprev
            induction l using List.reverseRecOn with
            | nil => intro _; rfl
            | append_singleton l' e' ih' =>
              intro hprev
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
                ih' (fun ⟨u, hu⟩ => hprev ⟨u, List.mem_append_left _ hu⟩)]
              have hne : e'.2 ≠ p := fun heq =>
                hprev ⟨e'.1, List.mem_append_right _ (by cases e'; simp_all)⟩
              simp [hne]
          rw [hnone]
          simp
  refine hgen pairs (fun z' hz' => ?_) hmem
  by_contra hne
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
  obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hz'
  have hij : i ≠ j := fun h => hne (by
    subst h
    have : (z', p) = (z, p) := hej.symm.trans hei
    exact (Prod.mk.inj this).1)
  have hi' : i < (pairs.map Prod.snd).length := by simpa using hi
  have hj' : j < (pairs.map Prod.snd).length := by simpa using hj
  have hsame : (pairs.map Prod.snd)[i]'hi' = (pairs.map Prod.snd)[j]'hj' := by
    simp [hei, hej]
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i, hi'⟩ : Fin (pairs.map Prod.snd).length) = ⟨j, hj'⟩ := hinj hsame
  exact hij (congrArg Fin.val hfin)

private lemma mem_of_lookupLabel_eq_some {pairs : List (ℕ × ℕ)} {z p : ℕ}
    (h : lookupLabel pairs p = some z) : (z, p) ∈ pairs := by
  induction pairs using List.reverseRecOn with
  | nil => simp [lookupLabel] at h
  | append_singleton l e ih =>
    simp only [lookupLabel, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hprev : l.foldl (fun acc entry =>
        match acc with
        | some u => some u
        | none => if entry.2 = p then some entry.1 else none) none with
    | some u =>
      rw [hprev] at h
      have rflz : u = z := Option.some.inj h
      subst rflz
      exact List.mem_append_left _ (ih hprev)
    | none =>
      rw [hprev] at h
      split_ifs at h with heq
      have rflz : e.1 = z := Option.some.inj h
      exact List.mem_append_right _ (by cases e; simp_all)

private noncomputable def recoveryStep (py : ℕ) (q : List Bool) (t : ℕ) : Option ℕ :=
  let p := py.unpair.1
  let y := py.unpair.2
  let nk := decodeSelfDelimiting q
  let n := nk.1.foldr Nat.bit 0
  let k := nk.2.foldr Nat.bit 0
  let xs := Nat.distinctValues (condEvent ((n, k), y)) t
  lookupLabel (onlineLayeredMatchCanonical n (k + 1) xs) p

private noncomputable def recoveryDecoder (py : ℕ) (q : List Bool) : Part ℕ :=
  Nat.rfindOpt (recoveryStep py q)

private theorem partrec₂_recoveryDecoder : Partrec₂ recoveryDecoder := by
  have hd := primrec_decodeSelfDelimiting.to_comp
  have hdv := (Primrec.distinctValues primrec₂_condEvent).to_comp
  have hstep : Computable fun a : (ℕ × List Bool) × ℕ => recoveryStep a.1.1 a.1.2 a.2 := by
    have hpy : Computable fun a : (ℕ × List Bool) × ℕ => a.1.1 :=
      Computable.fst.comp Computable.fst
    have hq : Computable fun a : (ℕ × List Bool) × ℕ => a.1.2 :=
      Computable.snd.comp Computable.fst
    have ht : Computable fun a : (ℕ × List Bool) × ℕ => a.2 := Computable.snd
    have hp := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hpy)
    have hy := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hpy)
    have hnk := hd.comp hq
    have hn := Primrec.list_foldr_nat_bit.to_comp.comp (Computable.fst.comp hnk)
    have hk := Primrec.list_foldr_nat_bit.to_comp.comp (Computable.snd.comp hnk)
    have hxs := hdv.comp (Computable.pair (Computable.pair hn hk) hy) ht
    have hmatch := computable_onlineLayeredMatchCanonical.comp
      (Computable.pair (Computable.pair hn (Computable.succ.comp hk)) hxs)
    exact (primrec₂_lookupLabel.to_comp.comp hmatch hp).of_eq fun _ => rfl
  exact Partrec.rfindOpt hstep.to₂

private lemma exists_complexity_condUniversal_le_size_add :
    ∃ c : ℕ, ∀ x y : ℕ, (condUniversal y).complexity x ≤ x.size + c := by
  obtain ⟨c₁, hc₁⟩ := exists_complexity_condUniversal_le
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_universal_le_of_partrec
    (Computable.partrec Primrec.list_foldr_nat_bit.to_comp)
  refine ⟨c₁ + c₂, fun x y => ?_⟩
  have hu : universal.complexity x ≤ x.size + c₂ := by
    have h := hc₂ x.bits x (by simp)
    rw [← natCast_complexity_universal, Nat.size_eq_bits_len] at h
    exact_mod_cast h
  have hc := hc₁ y x
  omega

private def liftListFin {m : ℕ} : (l : List ℕ) → (∀ z ∈ l, z < m) → List (Fin m)
  | [], _ => []
  | z :: zs, h =>
    ⟨z, h z (List.mem_cons_self)⟩ :: liftListFin zs (fun u hu => h u (List.mem_cons_of_mem _ hu))

private lemma map_val_liftListFin {m : ℕ} (l : List ℕ) (hl : ∀ z ∈ l, z < m) :
    (liftListFin l hl).map Fin.val = l := by
  induction l with
  | nil => rfl
  | cons z zs ih => simp [liftListFin, ih]

private lemma liftListFin_prefix {m : ℕ} {l₁ l₂ : List ℕ} (hpre : l₁ <+: l₂)
    (h₁ : ∀ z ∈ l₁, z < m) (h₂ : ∀ z ∈ l₂, z < m) :
    liftListFin l₁ h₁ <+: liftListFin l₂ h₂ := by
  obtain ⟨r, rfl⟩ := hpre
  induction l₁ with
  | nil => exact List.nil_prefix
  | cons z zs ih =>
    simp only [List.cons_append, liftListFin]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih _ _⟩

/-! ### Muchnik's conditional compression theorem -/

/-- **Muchnik's conditional compression theorem:** there exists a universal constant `c` such that
for all `x` and `y`, letting `n = x.size` and `k = (condUniversal y).complexity x`, there exists a
compressed fingerprint `p` such that:
1. `p < 2 ^ (k + 4)` (equivalently `p.size ≤ k + 4`),
2. `(condUniversal x).complexity p ≤ 2 * n.size + 2 * n.size.size + c` (`p` is computable from `x`
   alone with `O(log n)` advice bits), and
3. `(condUniversal (Nat.pair p y)).complexity x ≤ 2 * n.size + 2 * n.size.size + c` (`x` is
   recoverable from `p` and `y` with `O(log n)` advice bits). -/
theorem exists_muchnik_compression :
    ∃ c : ℕ, ∀ x y : ℕ,
      ∃ p : ℕ,
        p < 2 ^ ((condUniversal y).complexity x + 4) ∧
        (condUniversal x).complexity p ≤ 2 * x.size.size + 2 * x.size.size.size + c ∧
        (condUniversal (Nat.pair p y)).complexity x ≤
          2 * x.size.size + 2 * x.size.size.size + c := by
  obtain ⟨c_enc, hc_enc⟩ :=
    exists_ecomplexity_condUniversal_le_of_partrec₂ computable₂_fingerprintDecoder.partrec₂
  obtain ⟨c_dec, hc_dec⟩ :=
    exists_ecomplexity_condUniversal_le_of_partrec₂ partrec₂_recoveryDecoder
  obtain ⟨c_ub, hc_ub⟩ := exists_complexity_condUniversal_le_size_add
  refine ⟨c_enc + c_dec + 6 * c_ub.size + 32, fun x y => ?_⟩
  set n : ℕ := x.size
  set k : ℕ := (condUniversal y).complexity x
  have hxy : (condUniversal y).ecomplexity x ≤ k := by rw [natCast_complexity_condUniversal]
  have hxn : x < 2 ^ n := Nat.lt_size_self x
  have hk_ub : k ≤ n + c_ub := hc_ub x y
  set T : Set ℕ := {z | ∃ t, condEvent ((n, k), y) t = some z}
  have hT_eq : T = {z | z < 2 ^ n ∧ (condUniversal y).ecomplexity z ≤ k} :=
    Set.ext fun _ => exists_condEvent_eq_some_iff
  have hT_encard : T.encard < 2 ^ (k + 1) := by
    have h1 := (condUniversal y).encard_setOf_ecomplexity_le_lt Function.injective_id k
    have hsub : T ⊆ {z | (condUniversal y).ecomplexity z ≤ k} := fun z hz =>
      (hT_eq ▸ hz).2
    exact (Set.encard_le_encard hsub).trans_lt h1
  have hT_fin_card : T.Finite ∧ T.ncard < 2 ^ (k + 1) := by
    rw [← Set.encard_lt_coe_iff_finite_ncard_lt]
    exact_mod_cast hT_encard
  have hT_fin : T.Finite := hT_fin_card.1
  have hT_card : T.ncard < 2 ^ (k + 1) := hT_fin_card.2
  have hxs_lt : ∀ t z, z ∈ Nat.distinctValues (condEvent ((n, k), y)) t → z < 2 ^ n := by
    intro t z hz
    obtain ⟨j, _, hj⟩ := Nat.mem_distinctValues.mp hz
    exact (exists_condEvent_eq_some_iff.mp ⟨j, hj⟩).1
  have hxs_len : ∀ t, (Nat.distinctValues (condEvent ((n, k), y)) t).length ≤ 2 ^ (k + 1) :=
    fun t => (Nat.length_distinctValues_le_ncard hT_fin t).trans hT_card.le
  obtain ⟨N₀, hN₀_len⟩ := Nat.exists_length_distinctValues_eq_ncard hT_fin
  have hx_mem_N₀ : x ∈ Nat.distinctValues (condEvent ((n, k), y)) N₀ := by
    have hxT : x ∈ T := hT_eq.symm ▸ ⟨hxn, hxy⟩
    have hsub : (Nat.distinctValues (condEvent ((n, k), y)) N₀).toFinset ⊆ hT_fin.toFinset := by
      intro z hz
      obtain ⟨j, _, hj⟩ := Nat.mem_distinctValues.mp (List.mem_toFinset.mp hz)
      exact hT_fin.mem_toFinset.mpr ⟨j, hj⟩
    have hcard_eq : (Nat.distinctValues (condEvent ((n, k), y)) N₀).toFinset.card =
        hT_fin.toFinset.card := by
      rw [List.toFinset_card_of_nodup (Nat.nodup_distinctValues _ _), hN₀_len,
        Set.ncard_eq_toFinset_card _ hT_fin]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    exact List.mem_toFinset.mp (heq ▸ hT_fin.mem_toFinset.mpr hxT)
  let xsN₀_fin : List (Fin (2 ^ n)) :=
    liftListFin (Nat.distinctValues (condEvent ((n, k), y)) N₀) (hxs_lt N₀)
  have hxsN₀_map : xsN₀_fin.map Fin.val = Nat.distinctValues (condEvent ((n, k), y)) N₀ :=
    map_val_liftListFin _ _
  have hxsN₀_nd : xsN₀_fin.Nodup :=
    List.Nodup.of_map Fin.val (hxsN₀_map.symm ▸ Nat.nodup_distinctValues _ _)
  have hxsN₀_len : xsN₀_fin.length ≤ 2 ^ (k + 1) := by
    have := hxs_len N₀
    simpa [← hxsN₀_map] using this
  have hspec := onlineLayeredMatch_spec (canonicalLayeredMatcher n (k + 1)) hxsN₀_nd hxsN₀_len
  have hxfin_mem : (⟨x, hxn⟩ : Fin (2 ^ n)) ∈ xsN₀_fin := by
    have : x ∈ xsN₀_fin.map Fin.val := hxsN₀_map.symm ▸ hx_mem_N₀
    obtain ⟨u, hu, hueq⟩ := List.mem_map.mp this
    have hu_eq : u = ⟨x, hxn⟩ := Fin.ext (by simpa using hueq)
    exact hu_eq ▸ hu
  obtain ⟨hint, lbl, hmem_match⟩ := hspec.1 ⟨x, hxn⟩ hxfin_mem
  let p : ℕ := encodeMatchedLabel lbl
  refine ⟨p, ?_, ?_, ?_⟩
  · have hlt := encodeMatchedLabel_lt lbl
    simpa [p, add_assoc] using hlt
  · rcases hspec.2.1 ⟨x, hxn⟩ hint lbl hmem_match with ⟨_, rfl⟩ | ⟨j, s, _, rfl⟩
    · have hrun := hc_enc x [false] 0 (Part.mem_some_iff.mpr rfl)
      rw [← natCast_complexity_condUniversal] at hrun
      have hnat : (condUniversal x).complexity 0 ≤ [false].length + c_enc := by exact_mod_cast hrun
      simp only [List.length_singleton] at hnat
      simp only [p, encodeMatchedLabel]
      omega
    · let q : List Bool := true :: (selfDelimitingCode j.val.bits ++ s.val.bits)
      have hdec_eval : fingerprintDecoder x q = p := by
        simp only [fingerprintDecoder, q, List.getElem?_cons_zero, List.tail_cons,
          decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, p,
          encodeMatchedLabel, canonicalLayeredMatcher_layer_val, n]
      have hrun := hc_enc x q p (Part.mem_some_iff.mpr hdec_eval.symm)
      rw [← natCast_complexity_condUniversal] at hrun
      have hnat : (condUniversal x).complexity p ≤ q.length + c_enc := by exact_mod_cast hrun
      have hj_le : j.val ≤ n + c_ub := by have := j.isLt; omega
      have hj_size : j.val.size ≤ n.size + c_ub.size + 1 :=
        (Nat.size_le_size hj_le).trans (Nat.size_add_le n c_ub)
      have hj_size_size : j.val.size.size ≤ n.size.size + c_ub.size + 3 := by
        have h1 := Nat.size_le_size hj_size
        have h2 := Nat.size_add_le (n.size + c_ub.size) 1
        have h3 := Nat.size_add_le n.size c_ub.size
        have h4 := Nat.size_le_self c_ub.size
        have h5 : (1 : ℕ).size = 1 := by decide
        omega
      have hs_le : s.val ≤ n + 5 := by have := s.isLt; omega
      have hs_size : s.val.size ≤ n.size + 4 := by
        have h1 := (Nat.size_le_size hs_le).trans (Nat.size_add_le n 5)
        have h5 : (5 : ℕ).size = 3 := by decide
        omega
      have hqlen : q.length = 1 + (j.val.size + (2 * j.val.size.size + 1) + s.val.size) := by
        simp only [q, List.length_cons, List.length_append, length_selfDelimitingCode,
          Nat.size_eq_bits_len]
        omega
      omega
  · let q : List Bool := selfDelimitingCode n.bits ++ k.bits
    have hstep_mono : ∀ {z t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        recoveryStep (Nat.pair p y) q t₁ = some z →
        recoveryStep (Nat.pair p y) q t₂ = some z := by
      intro z t₁ t₂ ht h1
      simp only [recoveryStep, Nat.unpair_pair, q,
        decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits] at h1 ⊢
      let xs₁ := liftListFin (Nat.distinctValues (condEvent ((n, k), y)) t₁) (hxs_lt t₁)
      let xs₂ := liftListFin (Nat.distinctValues (condEvent ((n, k), y)) t₂) (hxs_lt t₂)
      have hm₁ : xs₁.map Fin.val = Nat.distinctValues (condEvent ((n, k), y)) t₁ :=
        map_val_liftListFin _ _
      have hm₂ : xs₂.map Fin.val = Nat.distinctValues (condEvent ((n, k), y)) t₂ :=
        map_val_liftListFin _ _
      have hpre : xs₁ <+: xs₂ :=
        liftListFin_prefix (Nat.distinctValues_prefix _ ht) (hxs_lt t₁) (hxs_lt t₂)
      have hnd₂ : xs₂.Nodup :=
        List.Nodup.of_map Fin.val (hm₂.symm ▸ Nat.nodup_distinctValues _ _)
      have hlen₂ : xs₂.length ≤ 2 ^ (k + 1) := by
        have := hxs_len t₂
        simpa [← hm₂] using this
      have heq₁ := onlineLayeredMatchCanonical_eq n (k + 1) xs₁
      have heq₂ := onlineLayeredMatchCanonical_eq n (k + 1) xs₂
      rw [hm₁] at heq₁
      rw [hm₂] at heq₂
      have hzp₁ : (z, p) ∈ onlineLayeredMatchCanonical n (k + 1)
          (Nat.distinctValues (condEvent ((n, k), y)) t₁) := mem_of_lookupLabel_eq_some h1
      rw [heq₁] at hzp₁
      obtain ⟨entry, hentry₁, hentry_eq⟩ := List.mem_map.mp hzp₁
      have hentry₂ := onlineLayeredMatch_mem_of_prefix
        (canonicalLayeredMatcher n (k + 1)) hpre hnd₂ hlen₂ entry hentry₁
      have hzp₂ : (z, p) ∈ onlineLayeredMatchCanonical n (k + 1)
          (Nat.distinctValues (condEvent ((n, k), y)) t₂) := by
        rw [heq₂]
        exact List.mem_map.mpr ⟨entry, hentry₂, hentry_eq⟩
      have hnd_lbl₂ : ((onlineLayeredMatchCanonical n (k + 1)
          (Nat.distinctValues (condEvent ((n, k), y)) t₂)).map Prod.snd).Nodup := by
        rw [heq₂, List.map_map]
        have hspec₂ := onlineLayeredMatch_spec (canonicalLayeredMatcher n (k + 1)) hnd₂ hlen₂
        simpa only [List.map_map, Function.comp_def] using
          hspec₂.2.2.map encodeMatchedLabel_injective
      exact lookupLabel_eq_some_of_mem hnd_lbl₂ hzp₂
    have hstep_N₀ : recoveryStep (Nat.pair p y) q N₀ = some x := by
      simp only [recoveryStep, Nat.unpair_pair, q,
        decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
      have heqN₀ := onlineLayeredMatchCanonical_eq n (k + 1) xsN₀_fin
      rw [hxsN₀_map] at heqN₀
      have hxp : (x, p) ∈ onlineLayeredMatchCanonical n (k + 1)
          (Nat.distinctValues (condEvent ((n, k), y)) N₀) := by
        rw [heqN₀]
        exact List.mem_map.mpr ⟨(⟨x, hxn⟩, hint, lbl), hmem_match, rfl⟩
      have hnd_lbl : ((onlineLayeredMatchCanonical n (k + 1)
          (Nat.distinctValues (condEvent ((n, k), y)) N₀)).map Prod.snd).Nodup := by
        rw [heqN₀, List.map_map]
        simpa only [List.map_map, Function.comp_def] using
          hspec.2.2.map encodeMatchedLabel_injective
      exact lookupLabel_eq_some_of_mem hnd_lbl hxp
    have hmem_dec : x ∈ recoveryDecoder (Nat.pair p y) q := by
      rw [recoveryDecoder, Nat.rfindOpt_mono (fun hle h => hstep_mono hle h)]
      exact ⟨N₀, hstep_N₀⟩
    have hrun := hc_dec (Nat.pair p y) q x hmem_dec
    rw [← natCast_complexity_condUniversal] at hrun
    have hnat : (condUniversal (Nat.pair p y)).complexity x ≤ q.length + c_dec := by
      exact_mod_cast hrun
    have hk_size : k.size ≤ n.size + c_ub.size + 1 :=
      (Nat.size_le_size hk_ub).trans (Nat.size_add_le n c_ub)
    have hqlen : q.length = n.size + (2 * n.size.size + 1) + k.size := by
      simp only [q, List.length_append, length_selfDelimitingCode, Nat.size_eq_bits_len]
    omega

/-- **Muchnik's conditional compression theorem parameterized by a bit-length bound `n`:**
for any `x < 2 ^ n` and any `y`, there exists a fingerprint `p` of binary length at most
`(condUniversal y).complexity x + 4` whose conditional complexity given `x`, as well as the
conditional complexity of `x` given `(p, y)`, is at most `2 * n.size + 2 * n.size.size + O(1)`. -/
theorem exists_muchnik_compression_of_lt_two_pow :
    ∃ c : ℕ, ∀ (n x y : ℕ), x < 2 ^ n →
      ∃ p : ℕ,
        p < 2 ^ ((condUniversal y).complexity x + 4) ∧
        (condUniversal x).complexity p ≤ 2 * n.size + 2 * n.size.size + c ∧
        (condUniversal (Nat.pair p y)).complexity x ≤ 2 * n.size + 2 * n.size.size + c := by
  obtain ⟨c, hc⟩ := exists_muchnik_compression
  refine ⟨c, fun n x y hxn => ?_⟩
  obtain ⟨p, hp1, hp2, hp3⟩ := hc x y
  have hxle : x.size ≤ n := Nat.size_le.mpr hxn
  have h1 : x.size.size ≤ n.size := Nat.size_le_size hxle
  have h2 : x.size.size.size ≤ n.size.size := Nat.size_le_size h1
  exact ⟨p, hp1, by omega, by omega⟩

/-! ### Bridges from `condPlain` and `condSpaceBounded` (`C^s(x | y)`) -/

private theorem computable_condUniversalTMRunFor :
    Computable fun pyt : List Bool × (List Bool × ℕ) =>
      condUniversalTMRunFor pyt.1 pyt.2.1 pyt.2.2 :=
  computableInPolyTime_condUniversalTMRunFor.isComputable.computable_option_bits
    (Turing.MultiTapeTM.computable_encPair Computable.id
      (Turing.MultiTapeTM.computable_encPair Computable.id Turing.MultiTapeTM.computable_encUnary))

private def condUniversalTMEval (y : ℕ) (p : List Bool) : Part ℕ :=
  (Nat.rfindOpt fun t =>
    (Encodable.decode (α := List Bool) y).bind fun yBits =>
      condUniversalTMRunFor p yBits t).map Encodable.encode

private theorem partrec₂_condUniversalTMEval : Partrec₂ condUniversalTMEval := by
  have hrun : Computable₂ fun (yp : ℕ × List Bool) (t : ℕ) =>
      (Encodable.decode (α := List Bool) yp.1).bind fun yBits =>
        condUniversalTMRunFor yp.2 yBits t :=
    Computable₂.mk <| Computable.option_bind
      (Computable.decode.comp (Computable.fst.comp Computable.fst))
      (computable_condUniversalTMRunFor.comp
        (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Computable.pair Computable.snd (Computable.snd.comp Computable.fst)))).to₂
  exact (Partrec.rfindOpt hrun).map (Computable.encode.comp Computable.snd).to₂

/-- **Conditional invariance bridge from `condPlain` to `condUniversal`:** for every pair of binary
strings `x, y`, `(condUniversal (encode y)).ecomplexity (encode x) ≤ condPlain x y + O(1)`. -/
theorem exists_ecomplexity_condUniversal_le_condPlain :
    ∃ c : ℕ, ∀ x y : List Bool,
      (condUniversal (Encodable.encode y)).ecomplexity (Encodable.encode x) ≤
        condPlain x y + c := by
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ partrec₂_condUniversalTMEval
  refine ⟨c, fun x y => ?_⟩
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (condPlain_ne_top x y)
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hprod
  have heval : Encodable.encode x ∈ condUniversalTMEval (Encodable.encode y) p := by
    rw [condUniversalTMEval, Part.mem_map_iff]
    refine ⟨x, ?_, rfl⟩
    simp only [Encodable.encodek, Option.bind_some]
    rw [Nat.rfindOpt_mono (fun hle h => condUniversalTMRunFor_mono p y hle h)]
    exact ⟨t, Option.mem_def.mp ht⟩
  have hbound := hc (Encodable.encode y) p (Encodable.encode x) heval
  rw [condPlain, ← hlen]
  exact hbound

/-- **Conditional invariance bridge from `condSpaceBounded` (`C^s(x | y)`) to `condUniversal`:**
for every space budget `s` and binary strings `x, y`,
`(condUniversal (encode y)).ecomplexity (encode x) ≤ condSpaceBounded s x y + O(1)`. -/
theorem exists_ecomplexity_condUniversal_le_condSpaceBounded :
    ∃ c : ℕ, ∀ (s : ℕ) (x y : List Bool),
      (condUniversal (Encodable.encode y)).ecomplexity (Encodable.encode x) ≤
        condSpaceBounded s x y + c := by
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_condPlain
  exact ⟨c, fun s x y =>
    (hc x y).trans (add_le_add_left (condPlain_le_condSpaceBounded s x y) c)⟩

/-- **Space-bounded conditional compression via Muchnik's theorem:** if a binary string `x` has
space-bounded conditional complexity `condSpaceBounded s x y ≤ k`, then its encoding `e = encode x`
admits a Muchnik fingerprint `p` of binary length at most `k + O(1)` that is both computable from
`e` alone and sufficient to reconstruct `e` given `(p, encode y)` using `O(log e.size)` advice
bits. -/
theorem exists_muchnik_compression_of_condSpaceBounded :
    ∃ c : ℕ, ∀ (s k : ℕ) (x y : List Bool),
      condSpaceBounded s x y ≤ k →
        let ex := Encodable.encode x
        let ey := Encodable.encode y
        ∃ p : ℕ,
          p < 2 ^ (k + c) ∧
          (condUniversal ex).complexity p ≤ 2 * ex.size.size + 2 * ex.size.size.size + c ∧
          (condUniversal (Nat.pair p ey)).complexity ex ≤
            2 * ex.size.size + 2 * ex.size.size.size + c := by
  obtain ⟨c₁, hc₁⟩ := exists_muchnik_compression
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_condUniversal_le_condSpaceBounded
  refine ⟨max c₁ (c₂ + 4), fun s k x y hsp => ?_⟩
  set ex := Encodable.encode x
  set ey := Encodable.encode y
  obtain ⟨p, hp1, hp2, hp3⟩ := hc₁ ex ey
  have hcomp_le : (condUniversal ey).complexity ex ≤ k + c₂ := by
    have h1 := (hc₂ s x y).trans (add_le_add_left hsp c₂)
    rw [← natCast_complexity_condUniversal] at h1
    exact_mod_cast h1
  refine ⟨p, hp1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)), ?_, ?_⟩
  · have : c₁ ≤ max c₁ (c₂ + 4) := le_max_left _ _
    omega
  · have : c₁ ≤ max c₁ (c₂ + 4) := le_max_left _ _
    omega

/-- **Collision avoidance on space-bounded conditional target sets:** for every `n` and `k`, there
exists a small-seed (`2 * (n + 4)` seeds) collision-avoiding hash family `h` to `8 * 2 ^ (k + 1)`
buckets such that for every space budget `s` and condition `y`, whenever
`condSpaceTargetSet s k y n` is nonempty it contains a uniquely hashed witness. -/
theorem condSpaceTargetSet_has_unique_witness (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ (k + 1)),
      ∀ (s : ℕ) (y : List Bool), (condSpaceTargetSet s k y n).Nonempty →
        HasUniqueWitness h (condSpaceTargetSet s k y n) := by
  obtain ⟨h, hh⟩ := exists_isCollisionAvoiding n (k + 1)
  exact ⟨h, fun s y hne => hh _ hne (card_condSpaceTargetSet_lt s k y n).le⟩

/-- **Explicit Toeplitz isolation on space-bounded conditional target sets:** every `n`-bit string
`x` with `condSpaceBounded s (List.ofFn x) y ≤ k` is isolated within `condSpaceTargetSet s k y n`
by some Boolean Toeplitz hash seed with `(k + 1)`-bit output. -/
theorem condSpaceTargetSet_toeplitz_isolated (s k n : ℕ) (y : List Bool) {x : BitString n}
    (hx : condSpaceBounded s (List.ofFn x) y ≤ k) :
    ∃ seed : (Fin (k + 1 + n - 1) → Bool) × BitString (k + 1),
      IsIsolatedIn (Cslib.Probability.toeplitzHash :
        (Fin (k + 1 + n - 1) → Bool) × BitString (k + 1) → BitString n → BitString (k + 1))
        (condSpaceTargetSet s k y n) x seed :=
  toeplitzHash_exists_isolatedIn n (k + 1)
    (mem_condSpaceTargetSet_iff.mpr hx) (card_condSpaceTargetSet_lt s k y n).le

/-- **Online layered matching on space-bounded conditional target sets:** given any duplicate-free
list `xs` of elements in `Fin (2 ^ n)` of length at most `2 ^ (k + 1)`,
`onlineLayeredMatch (canonicalLayeredMatcher n (k + 1)) xs` injectively assigns every element a
`(k + 4)`-bit label with an `O(log n)`-bit edge hint. -/
theorem condSpaceTargetSet_online_matched (n k : ℕ) {xs : List (Fin (2 ^ n))}
    (hnd : xs.Nodup) (hlen : xs.length ≤ 2 ^ (k + 1)) :
    (∀ x ∈ xs, ∃ hint lbl,
      (x, hint, lbl) ∈ onlineLayeredMatch (canonicalLayeredMatcher n (k + 1)) xs ∧
        encodeMatchedLabel lbl < 2 ^ (k + 4)) ∧
    ((onlineLayeredMatch (canonicalLayeredMatcher n (k + 1)) xs).map
      fun t => encodeMatchedLabel t.2.2).Nodup := by
  have hspec := onlineLayeredMatch_spec (canonicalLayeredMatcher n (k + 1)) hnd hlen
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hint, lbl, hmem⟩ := hspec.1 x hx
    exact ⟨hint, lbl, hmem, by simpa [add_assoc] using encodeMatchedLabel_lt lbl⟩
  · simpa only [List.map_map, Function.comp_def] using
      hspec.2.2.map encodeMatchedLabel_injective

/-! ### Concrete non-vacuity witnesses -/

/-- A concrete 2-seed hash family from `Fin 4` to `Fin 2` separating pairs by low and high bits. -/
def toyHash : Fin 2 → Fin 4 → Fin 2
  | ⟨0, _⟩, x => ⟨x.val % 2, Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩, x => ⟨x.val / 2, by have := x.isLt; omega⟩

/-- Concrete non-vacuity witness for `IsCollisionAvoiding`: `toyHash` avoids collisions on every
nonempty target set `T ⊆ Fin 4` of size at most `2`. -/
theorem toyHash_isCollisionAvoiding : IsCollisionAvoiding toyHash 2 := by
  intro T hTne hTcard
  obtain ⟨x, hx⟩ := hTne
  by_cases h1 : T.card = 1
  · refine ⟨x, hx, ⟨0, by omega⟩, fun z hz _ => Finset.card_le_one.mp h1.le z hz x hx⟩
  · have h2 : T.card = 2 := by
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ T, y ≠ x := by
      have hpos : 0 < (T.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩
    have hT_eq : T = {x, y} := by
      have hsub : ({x, y} : Finset (Fin 4)) ⊆ T := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard_pair : ({x, y} : Finset (Fin 4)).card = 2 := Finset.card_pair hyx.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hsep : ∃ s : Fin 2, toyHash s y ≠ toyHash s x := by
      by_cases hmod : y.val % 2 = x.val % 2
      · refine ⟨⟨1, by omega⟩, fun heq => hyx (Fin.ext ?_)⟩
        have hdiv : y.val / 2 = x.val / 2 := congrArg Fin.val heq
        omega
      · exact ⟨⟨0, by omega⟩, fun heq => hmod (congrArg Fin.val heq)⟩
    obtain ⟨s, hs⟩ := hsep
    refine ⟨x, hx, s, fun z hz heq => ?_⟩
    rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact absurd heq hs

/-- Concrete execution witness for `greedyLayerMatch`: running `greedyLayerMatch toyHash` on the
stream `[0, 2]` matches `0` at seed `0` (hash `0`) and `2` at seed `1` (hash `1`), leaving empty
overflow and distinct matched targets. -/
theorem greedyLayerMatch_example :
    greedyLayerMatch toyHash ([⟨0, by omega⟩, ⟨2, by omega⟩] : List (Fin 4)) =
      ([((⟨0, by omega⟩ : Fin 4), (⟨0, by omega⟩ : Fin 2), (⟨0, by omega⟩ : Fin 2)),
        ((⟨2, by omega⟩ : Fin 4), (⟨1, by omega⟩ : Fin 2), (⟨1, by omega⟩ : Fin 2))], []) := by
  decide

/-- Concrete non-vacuity witness for `exists_muchnik_compression` and `condSpaceBounded`:
instantiating Muchnik's theorem yields a concrete bounded fingerprint for `(0, 0)`, and the empty
string has finite space-bounded conditional complexity given itself. -/
theorem muchnik_compression_nonvacuous :
    (∃ c p : ℕ, p < 2 ^ ((condUniversal 0).complexity 0 + 4) ∧
      (condUniversal 0).complexity p ≤ c ∧
      (condUniversal (Nat.pair p 0)).complexity 0 ≤ c) ∧
    (∃ s k : ℕ, condSpaceBounded s [] [] ≤ k) := by
  constructor
  · obtain ⟨c, hc⟩ := exists_muchnik_compression
    obtain ⟨p, hp1, hp2, hp3⟩ := hc 0 0
    have hsz : (0 : ℕ).size = 0 := by decide
    simp only [hsz, mul_zero, zero_add] at hp2 hp3
    exact ⟨c, p, hp1, hp2, hp3⟩
  · obtain ⟨c_s, c_p, hself⟩ := exists_condSpaceBounded_self_le
    exact ⟨c_s * 2, c_p, by simpa using hself []⟩

end Cslib.Kolmogorov
