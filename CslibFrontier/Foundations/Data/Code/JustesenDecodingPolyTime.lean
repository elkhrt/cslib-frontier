module

public import CslibFrontier.Foundations.Data.Code.JustesenDecoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial-Time Certificates for the Constructive Binary Error-Correcting Code

Proves `ComputableInPolyTime` for all components of `justesenEnc` and `justesenDec` and packages
the resulting constructive constant-rate binary error-correcting code `justesenECC :
EfficientBinaryECC` (`rateConst = 32`, `errFrac = 1 / 2 ^ 40`) on standard Lean axioms.
-/

public section

namespace CslibFrontier

open Cslib Cslib.BitString Cslib.BinaryField
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Polynomial-time certificates for small-regime and utility routines -/

theorem computableInPolyTime_hammingDistList :
    ComputableInPolyTime (fun p : List Bool × List Bool => hammingDistList p.1 p.2)
      (encPair encBits encBits) encUnary := by
  unfold hammingDistList
  have hzip : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.zipWith (fun a b => a != b) p.2)
      (encPair encBits encBits) encBits :=
    bitsZipWith (fun a b => a != b)
  have hcnt : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1.zipWith (fun a b => a != b) p.2).count true)
      (encPair encBits encBits) encUnary := by
    have hlist := (bits_encList_polyTime encBool).1.comp hzip
    exact countWithInput hlist (const true)
  have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length - p.2.length)
      (encPair encBits encBits) encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length - p.1.length)
      (encPair encBits encBits) encUnary := by fun_prop
  exact unary_add.comp ((unary_add.comp (hcnt.prod h1)).prod h2)

theorem computableInPolyTime_repEnc : ComputableInPolyTime repEnc encBits encBits := by
  unfold repEnc
  have hpart1 : ComputableInPolyTime
      (fun x : List Bool => (List.range (31 * x.length)).map fun i => x.getD (i / 31) false)
      encBits encBits := by
    have hlist : ComputableInPolyTime
        (fun x : List Bool => (List.range (31 * x.length)).map fun i => x.getD (i / 31) false)
        encBits (encList encBool) := by
      refine mapWithInput (encA := encUnary) (encB := encBool) (by fun_prop) ?_
      have hdiv : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 / 31)
          (encPair encBits encUnary) encUnary := by
        have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 / 31)
            (encPair encBits encUnary) encNat :=
          binary_div.comp ((unary_to_binary.comp (snd encBits encUnary)).prod (const 31))
        exact binary_to_unary_bounded (bound := fun p : List Bool × ℕ => p.2)
          h1 (snd encBits encUnary) (fun p => Nat.div_le_self p.2 31)
      exact bitsGetDWithInput (fst encBits encUnary) hdiv false
    exact (bits_encList_polyTime encBool).2.comp hlist
  exact bitsAppend hpart1 ((bitsReplicate true).comp (by fun_prop))

theorem computableInPolyTime_repDec : ComputableInPolyTime repDec encBits encBits := by
  unfold repDec
  have hdiv32 : ComputableInPolyTime (fun y : List Bool => y.length / 32) encBits encUnary :=
    binary_to_unary_bounded (bound := List.length)
      (binary_div.comp ((unary_to_binary.comp length_bits).prod (const 32)))
      length_bits (fun y => Nat.div_le_self y.length 32)
  have hlist : ComputableInPolyTime
      (fun y : List Bool =>
        (List.range (y.length / 32)).map fun i =>
          decide (16 ≤ ((y.drop (31 * i)).take 31).count true))
      encBits (encList encBool) := by
    refine mapWithInput (encA := encUnary) (encB := encBool) (range.comp hdiv32) ?_
    have hblk : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1.drop (31 * p.2)).take 31)
        (encPair encBits encUnary) encBits := by fun_prop
    have hcnt : ComputableInPolyTime
        (fun p : List Bool × ℕ => ((p.1.drop (31 * p.2)).take 31).count true)
        (encPair encBits encUnary) encUnary :=
      countWithInput ((bits_encList_polyTime encBool).1.comp hblk) (const true)
    exact unary_le' (const 16) hcnt
  exact (bits_encList_polyTime encBool).2.comp hlist

private def cappedTwoPowStep (cap x : ℕ) : ℕ := min cap (2 * x)

theorem computableInPolyTime_cappedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedTwoPow p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ => cappedTwoPowStep q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
    unfold cappedTwoPowStep
    have h2q : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.2)
        (encPair encUnary encUnary) encUnary :=
      unary_mul.comp ((const 2).prod (snd encUnary encUnary))
    refine (ComputableInPolyTime.ite (unary_le' (fst encUnary encUnary) h2q)
      (fst encUnary encUnary) h2q).of_enc_eq fun q => congrArg encUnary ?_
    by_cases h : q.1 ≤ 2 * q.2
    · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
    · have hge : 2 * q.2 ≤ q.1 := by omega
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hge]
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 1)
      (encPair encUnary encUnary) encUnary := by
    refine (ComputableInPolyTime.ite (unary_le' (fst encUnary encUnary) (const 1))
      (fst encUnary encUnary) (const 1)).of_enc_eq fun p => congrArg encUnary ?_
    by_cases h : p.1 ≤ 1
    · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
    · have hge : 1 ≤ p.1 := by omega
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hge]
  have hiter := (iterateWith_spec (encIn := encPair encUnary encUnary) (encPar := encUnary)
    (encState := encUnary) (par := Prod.fst) (count := Prod.snd) (init := fun p => min p.1 1)
    (step := cappedTwoPowStep)
    (fst encUnary encUnary) (snd encUnary encUnary) hinit hstep
    (fun p _ x => x ≤ p.1) (fun p => Nat.min_le_left _ _)
    (fun p _ _ _ _ => Nat.min_le_left _ _)
    (size := fun p => p.1)
    (.of_forall_le 1 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]; omega)
    (fun p _ x _ hx => by simp only [encUnary_apply, List.length_replicate]; exact hx)).1
  exact hiter.of_enc_eq fun _ => rfl

private def codeDegStep (n best b : ℕ) : ℕ :=
  if best < Nat.log 2 n + 5 then best
  else if 32 ≤ b && n ≤ cappedTwoPow (8 * n + 8) (b - 2) * b then b
  else best

theorem computableInPolyTime_codeDeg : ComputableInPolyTime codeDeg encUnary encUnary := by
  have hlog : ComputableInPolyTime (fun n : ℕ => Nat.log 2 n + 5) encUnary encUnary :=
    unary_add.comp (unary_log_two.prod (const 5))
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => codeDegStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    unfold codeDegStep
    let E := encPair (encPair encUnary encUnary) encUnary
    have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) E encUnary :=
      (fst encUnary encUnary).comp (fst _ _)
    have hbest : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) E encUnary :=
      (snd encUnary encUnary).comp (fst _ _)
    have hb : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) E encUnary := snd _ _
    have hhi : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => Nat.log 2 q.1.1 + 5) E encUnary :=
      hlog.comp hn
    have h8n : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 8 * q.1.1 + 8) E encUnary :=
      unary_add.comp ((unary_mul.comp ((const 8).prod hn)).prod (const 8))
    have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2 - 2) E encUnary :=
      unary_sub.comp (hb.prod (const 2))
    have hcap : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => cappedTwoPow (8 * q.1.1 + 8) (q.2 - 2)) E encUnary :=
      computableInPolyTime_cappedTwoPow.comp (h8n.prod hb2)
    have hprod : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => cappedTwoPow (8 * q.1.1 + 8) (q.2 - 2) * q.2) E encUnary :=
      unary_mul.comp (hcap.prod hb)
    have hcond1 := unary_lt' hbest hhi
    have hcond2 := bool_and' (unary_le' (const 32) hb) (unary_le' hn hprod)
    refine (ComputableInPolyTime.ite hcond1 hbest
      (ComputableInPolyTime.ite hcond2 hb hbest)).of_enc_eq fun q => congrArg encUnary ?_
    simp only [decide_eq_true_eq]
  have hfold := (foldlWith_spec (encIn := encUnary) (encP := encUnary) (encA := encUnary)
    (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun n => List.range (Nat.log 2 n + 5))
    (init := fun n => Nat.log 2 n + 5) (step := codeDegStep)
    id' (range.comp hlog) hlog hstep
    (fun n _ best => best ≤ Nat.log 2 n + 5) (fun _ => le_rfl)
    (fun n _ best b hpref hbest => by
      have hb : b < Nat.log 2 n + 5 := List.mem_range.mp (hpref.subset (by simp))
      unfold codeDegStep
      split_ifs <;> omega)
    (size := fun n => n + 5) (.of_forall_le 5 1 fun n => by
      simp only [encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun n _ best _ hbest => by
      have := Nat.log_le_self 2 n
      simp only [encUnary_apply, List.length_replicate]; omega)).1
  exact hfold.of_enc_eq fun _ => rfl

/-! ### 2. Polynomial-time certificates for `justesenEncLarge` and `justesenDecLarge` -/

private theorem computableInPolyTime_listFlattenBits :
    ComputableInPolyTime (List.flatten (α := Bool)) (encList encBits) encBits := by
  have heq (l : List (List Bool)) : l.flatten = l.foldl (· ++ ·) [] := by
    suffices ∀ acc, acc ++ l.flatten = l.foldl (· ++ ·) acc from by simpa using this []
    induction l with
    | nil => intro acc; simp
    | cons w ws ih =>
      intro acc
      rw [List.flatten_cons, List.foldl_cons, ← List.append_assoc, ih]
  have hflat_le : ∀ l : List (List Bool), l.flatten.length ≤ (encList encBits l).length := by
    intro l
    induction l with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatten_cons, List.length_append, encList_cons, length_frame, encBits_apply]
      omega
  rw [show (List.flatten (α := Bool)) = fun l => l.foldl (· ++ ·) [] from funext heq]
  exact (foldlWith_spec (encIn := encList encBits) (encP := encBool) (encA := encBits)
    (encL := encList encBits) (encB := encBits) (par := fun _ => false) (list := id)
    (init := fun _ => []) (step := fun _ acc w => acc ++ w)
    (const false) id' (const [])
    (bitsAppend ((snd encBool encBits).comp (fst _ _)) (snd _ _))
    (fun _ consumed acc => acc = consumed.flatten)
    (fun _ => rfl)
    (fun _ consumed acc w _ hacc => by rw [hacc, List.flatten_append, List.flatten_singleton])
    (size := fun l => (encList encBits l).length) PolyBounded.self
    (fun l consumed acc hpref hacc => by
      obtain ⟨t, ht⟩ := hpref
      simp only [id_eq] at ht
      rw [hacc]
      have h1 : consumed.flatten.length ≤ l.flatten.length := by
        rw [← ht, List.flatten_append, List.length_append]; omega
      exact h1.trans (hflat_le l))).1

private abbrev WozIn := ((ℕ × ℕ) × List (List (List Bool))) × (List Bool × List Bool)
private abbrev encWozIn : WozIn ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encTable) (encPair encBits encBits)

private def wozStep (p : WozIn) (st : List Bool × ℕ) (a : ℕ) : List Bool × ℕ :=
  let cand := lowBits p.1.1.1 a
  let d := hammingDistList (cand ++ fieldMul p.1.2 p.2.1 cand) p.2.2
  if d < st.2 then (cand, d) else st

private theorem computableInPolyTime_wozencraftDecode :
    ComputableInPolyTime
      (fun p : WozIn => wozencraftDecode p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      encWozIn encBits := by
  have hstep : ComputableInPolyTime
      (fun q : (WozIn × (List Bool × ℕ)) × ℕ => wozStep q.1.1 q.1.2 q.2)
      (encPair (encPair encWozIn (encPair encBits encUnary)) encUnary)
      (encPair encBits encUnary) := by
    unfold wozStep
    let E := encPair (encPair encWozIn (encPair encBits encUnary)) encUnary
    have hp : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.1) E encWozIn :=
      (fst encWozIn _).comp (fst _ _)
    have hst : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.2) E
        (encPair encBits encUnary) :=
      (snd encWozIn _).comp (fst _ _)
    have ha : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.2) E encUnary :=
      snd _ _
    have hb : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.1.1.1.1) E
        encUnary :=
      (fst encUnary encUnary).comp ((fst _ _).comp ((fst _ _).comp hp))
    have htab : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.1.1.2) E
        encTable :=
      (snd _ encTable).comp ((fst _ _).comp hp)
    have hu : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.1.2.1) E
        encBits :=
      (fst encBits encBits).comp ((snd _ _).comp hp)
    have hy : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.1.2.2) E
        encBits :=
      (snd encBits encBits).comp ((snd _ _).comp hp)
    have hst2 : ComputableInPolyTime (fun q : (WozIn × (List Bool × ℕ)) × ℕ => q.1.2.2) E
        encUnary :=
      (snd encBits encUnary).comp hst
    have hcand : ComputableInPolyTime
        (fun q : (WozIn × (List Bool × ℕ)) × ℕ => lowBits q.1.1.1.1.1 q.2) E encBits :=
      bitsLow hb (unary_to_binary.comp ha)
    have hmul := computableInPolyTime_fieldMul' htab hu hcand
    have hd : ComputableInPolyTime
        (fun q : (WozIn × (List Bool × ℕ)) × ℕ =>
          hammingDistList (lowBits q.1.1.1.1.1 q.2 ++
            fieldMul q.1.1.1.2 q.1.1.2.1 (lowBits q.1.1.1.1.1 q.2)) q.1.1.2.2) E encUnary :=
      computableInPolyTime_hammingDistList.comp ((bitsAppend hcand hmul).prod hy)
    refine (ComputableInPolyTime.ite (unary_lt' hd hst2) (hcand.prod hd) hst).of_enc_eq fun q =>
      congrArg (encPair encBits encUnary) ?_
    simp only [decide_eq_true_eq]
  have hb_in : ComputableInPolyTime (fun p : WozIn => p.1.1.1) encWozIn encUnary :=
    (fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hq_in : ComputableInPolyTime (fun p : WozIn => p.1.1.2) encWozIn encUnary :=
    (snd encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have hinit_in : ComputableInPolyTime
      (fun p : WozIn => (List.replicate p.1.1.1 false, 2 * p.1.1.1 + 1))
      encWozIn (encPair encBits encUnary) :=
    ((bitsReplicate false).comp hb_in).prod
      (unary_add.comp ((unary_mul.comp ((const 2).prod hb_in)).prod (const 1)))
  have hfold := (foldlWith_spec (encIn := encWozIn) (encP := encWozIn) (encA := encUnary)
    (encL := encList encUnary) (encB := encPair encBits encUnary) (par := id)
    (list := fun p : WozIn => List.range p.1.1.2)
    (init := fun p => (List.replicate p.1.1.1 false, 2 * p.1.1.1 + 1))
    (step := wozStep)
    id' (range.comp hq_in) hinit_in hstep
    (fun p _ st => st.1.length = p.1.1.1 ∧ st.2 ≤ 2 * p.1.1.1 + 1)
    (fun p => ⟨List.length_replicate .., le_rfl⟩)
    (fun p _ st a _ hst => by
      unfold wozStep
      dsimp only
      split_ifs with hlt
      · exact ⟨length_lowBits .., by omega⟩
      · exact hst)
    (size := fun p => 4 * p.1.1.1 + 2)
    (.of_forall_le 4 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun p _ st _ hst => by
      rw [show encPair encBits encUnary st = encPair encBits encUnary (st.1, st.2) from rfl,
        length_encPair]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      omega)).1
  exact ((fst encBits encUnary).comp hfold).of_enc_eq fun _ => rfl

private abbrev PowIn := (ℕ × ℕ) × (List (List (List Bool)) × List Bool)
private abbrev encPowIn : PowIn ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encTable encBits)

private def bfPowersStep (p : PowIn) (st : List (List Bool) × List Bool) :
    List (List Bool) × List Bool :=
  let next := fieldMul p.2.1 st.2 p.2.2
  (st.1 ++ [next], next)

private theorem computableInPolyTime_bfPowers :
    ComputableInPolyTime
      (fun p : PowIn => bfPowers p.1.1 p.1.2 p.2.1 p.2.2)
      encPowIn (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun q : PowIn × (List (List Bool) × List Bool) => bfPowersStep q.1 q.2)
      (encPair encPowIn (encPair (encList encBits) encBits))
      (encPair (encList encBits) encBits) := by
    unfold bfPowersStep
    let E := encPair encPowIn (encPair (encList encBits) encBits)
    have htab : ComputableInPolyTime (fun q : PowIn × (List (List Bool) × List Bool) => q.1.2.1)
        E encTable :=
      (fst encTable encBits).comp ((snd _ _).comp (fst _ _))
    have hu : ComputableInPolyTime (fun q : PowIn × (List (List Bool) × List Bool) => q.1.2.2)
        E encBits :=
      (snd encTable encBits).comp ((snd _ _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : PowIn × (List (List Bool) × List Bool) => q.2.1)
        E (encList encBits) :=
      (fst (encList encBits) encBits).comp (snd _ _)
    have hcur : ComputableInPolyTime (fun q : PowIn × (List (List Bool) × List Bool) => q.2.2)
        E encBits :=
      (snd (encList encBits) encBits).comp (snd _ _)
    have hnext := computableInPolyTime_fieldMul' htab hcur hu
    have hcons := (ComputableInPolyTime.cons encBits).comp (hnext.prod (const []))
    exact ((ComputableInPolyTime.listAppend encBits).comp (hacc.prod hcons)).prod hnext
  have hb_in : ComputableInPolyTime (fun p : PowIn => p.1.1) encPowIn encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hm_in : ComputableInPolyTime (fun p : PowIn => p.1.2) encPowIn encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hinit : ComputableInPolyTime
      (fun p : PowIn => ([lowBits p.1.1 1], lowBits p.1.1 1))
      encPowIn (encPair (encList encBits) encBits) := by
    have h1 : ComputableInPolyTime (fun p : PowIn => lowBits p.1.1 1) encPowIn encBits :=
      bitsLow hb_in (const 1)
    exact ((ComputableInPolyTime.cons encBits).comp (h1.prod (const []))).prod h1
  have hiter := (iterateWith_spec (encIn := encPowIn) (encPar := encPowIn)
    (encState := encPair (encList encBits) encBits)
    (par := id) (count := fun p : PowIn => p.1.2)
    (init := fun p => ([lowBits p.1.1 1], lowBits p.1.1 1))
    (step := bfPowersStep)
    id' hm_in hinit hstep
    (fun p i st =>
      st.1.length = i + 1 ∧ st.2.length ≤ p.1.1 + p.2.1.length ∧
      ∀ w ∈ st.1, w.length ≤ p.1.1 + p.2.1.length)
    (fun p => ⟨rfl, by rw [length_lowBits]; omega, fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw; rw [length_lowBits]; omega⟩)
    (fun p i st _ hinv => by
      obtain ⟨h1, _, h3⟩ := hinv
      unfold bfPowersStep
      simp only [id_eq]
      refine ⟨by simp [h1], by rw [length_fieldMul]; omega, fun w hw => ?_⟩
      rcases List.mem_append.mp hw with h | h
      · exact h3 w h
      · simp only [List.mem_singleton] at h; subst h; rw [length_fieldMul]; omega)
    (size := fun p =>
      2 * ((p.1.2 + 1) * (2 * (p.1.1 + p.2.1.length) + 1)) + 1 + (p.1.1 + p.2.1.length))
    (by
      have hM : PolyBounded (fun p : PowIn => (encPowIn p).length) (fun p => p.1.2) :=
        .of_forall_le 1 1 fun p => by
          simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]; omega
      have hB : PolyBounded (fun p : PowIn => (encPowIn p).length) (fun p => p.1.1) :=
        .of_forall_le 1 1 fun p => by
          simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]; omega
      have hT : PolyBounded (fun p : PowIn => (encPowIn p).length) (fun p => p.2.1.length) :=
        .of_forall_le 1 1 fun p => by
          have hlen : p.2.1.length ≤ (encTable p.2.1).length :=
            length_le_length_encList (encList encBits) p.2.1
          simp only [length_encPair, pow_one, one_mul]; omega
      have hW := hB.add hT
      exact (((PolyBounded.const 2).mul ((hM.add (.const 1)).mul
        (((PolyBounded.const 2).mul hW).add (.const 1)))).add (.const 1)).add hW)
    (fun p i st hi hinv => by
      obtain ⟨h1, h2, h3⟩ := hinv
      have hL : (encList encBits st.1).length ≤
          (p.1.2 + 1) * (2 * (p.1.1 + p.2.1.length) + 1) := by
        refine (length_encList_le encBits st.1 fun w hw => h3 w hw).trans ?_
        rw [h1]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [show encPair (encList encBits) encBits st =
          encPair (encList encBits) encBits (st.1, st.2) from rfl, length_encPair]
      simp only [encBits_apply]
      omega)).1
  exact ((fst (encList encBits) encBits).comp hiter).of_enc_eq fun _ => rfl

theorem computableInPolyTime_justesenEncLarge :
    ComputableInPolyTime justesenEncLarge encBits encBits := by
  unfold justesenEncLarge
  have hb : ComputableInPolyTime (fun x : List Bool => codeDeg x.length) encBits encUnary :=
    computableInPolyTime_codeDeg.comp length_bits
  have hq : ComputableInPolyTime (fun x : List Bool => cappedTwoPow x.length (codeDeg x.length))
      encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (length_bits.prod hb)
  have hq2 : ComputableInPolyTime
      (fun x : List Bool => cappedTwoPow x.length (codeDeg x.length + 1)) encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (length_bits.prod (unary_add.comp (hb.prod (const 1))))
  have hK : ComputableInPolyTime
      (fun x : List Bool => cappedTwoPow x.length (codeDeg x.length - 2)) encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (length_bits.prod (unary_sub.comp (hb.prod (const 2))))
  have hN : ComputableInPolyTime
      (fun x : List Bool => cappedTwoPow x.length (codeDeg x.length) - 1) encBits encUnary :=
    unary_sub.comp (hq.prod (const 1))
  have htab : ComputableInPolyTime
      (fun x : List Bool =>
        powerMulTable (leastIrreducibleCode (cappedTwoPow x.length (codeDeg x.length + 1))
          (codeDeg x.length)).bits)
      encBits encTable :=
    computableInPolyTime_powerMulTable.comp
      (computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hq2.prod hb)))
  let E1 := encPair encBits encUnary
  let E2 := encPair E1 encUnary
  have hcoeffs : ComputableInPolyTime
      (fun x : List Bool =>
        (List.range (cappedTwoPow x.length (codeDeg x.length - 2))).map fun j =>
          (List.range (codeDeg x.length)).map fun t => x.getD (j * codeDeg x.length + t) false)
      encBits (encList encBits) := by
    refine mapWithInput (encA := encUnary) (encB := encBits) (range.comp hK) ?_
    have hinner : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (List.range (codeDeg p.1.length)).map fun t =>
            p.1.getD (p.2 * codeDeg p.1.length + t) false)
        E1 (encList encBool) := by
      refine mapWithInput (encA := encUnary) (encB := encBool)
        (range.comp (hb.comp (fst encBits encUnary))) ?_
      have hx2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1) E2 encBits :=
        (fst encBits encUnary).comp (fst E1 encUnary)
      have hj2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.2) E2 encUnary :=
        (snd encBits encUnary).comp (fst E1 encUnary)
      have ht2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) E2 encUnary :=
        snd E1 encUnary
      have hidx : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ => q.1.2 * codeDeg q.1.1.length + q.2) E2 encUnary :=
        unary_add.comp ((unary_mul.comp (hj2.prod (hb.comp hx2))).prod ht2)
      exact bitsGetDWithInput hx2 hidx false
    exact (bits_encList_polyTime encBool).2.comp hinner
  have hblocks : ComputableInPolyTime
      (fun x : List Bool =>
        (List.range (cappedTwoPow x.length (codeDeg x.length) - 1)).map fun i =>
          let b := codeDeg x.length
          let tab := powerMulTable (leastIrreducibleCode
            (cappedTwoPow x.length (b + 1)) b).bits
          let coeffs := (List.range (cappedTwoPow x.length (b - 2))).map fun j =>
            (List.range b).map fun t => x.getD (j * b + t) false
          let uBits := lowBits b (i + 1)
          let eval := bfPolyEval b tab coeffs uBits
          eval ++ fieldMul tab uBits eval)
      encBits (encList encBits) := by
    refine mapWithInput (encA := encUnary) (encB := encBits) (range.comp hN) ?_
    have hfst : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) E1 encBits :=
      fst encBits encUnary
    have hsnd : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) E1 encUnary :=
      snd encBits encUnary
    have hb1 := hb.comp hfst
    have htab1 := htab.comp hfst
    have hcoeffs1 := hcoeffs.comp hfst
    have hu : ComputableInPolyTime
        (fun p : List Bool × ℕ => lowBits (codeDeg p.1.length) (p.2 + 1)) E1 encBits :=
      bitsLow hb1 (unary_to_binary.comp (unary_add.comp (hsnd.prod (const 1))))
    have heval : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          bfPolyEval (codeDeg p.1.length)
            (powerMulTable (leastIrreducibleCode
              (cappedTwoPow p.1.length (codeDeg p.1.length + 1)) (codeDeg p.1.length)).bits)
            ((List.range (cappedTwoPow p.1.length (codeDeg p.1.length - 2))).map fun j =>
              (List.range (codeDeg p.1.length)).map fun t =>
                p.1.getD (j * codeDeg p.1.length + t) false)
            (lowBits (codeDeg p.1.length) (p.2 + 1)))
        E1 encBits :=
      (computableInPolyTime_bfPolyEval.comp
        ((hb1.prod htab1).prod (hcoeffs1.prod hu))).of_enc_eq fun _ => rfl
    have hmul := computableInPolyTime_fieldMul' htab1 hu heval
    exact bitsAppend heval hmul
  have hbody := computableInPolyTime_listFlattenBits.comp hblocks
  have h32 : ComputableInPolyTime (fun x : List Bool => 32 * x.length) encBits encUnary :=
    unary_mul.comp ((const 32).prod length_bits)
  have hpad : ComputableInPolyTime
      (fun x : List Bool => List.replicate (32 * x.length -
        (((List.range (cappedTwoPow x.length (codeDeg x.length) - 1)).map fun i =>
          let b := codeDeg x.length
          let tab := powerMulTable (leastIrreducibleCode (cappedTwoPow x.length (b + 1)) b).bits
          let coeffs := (List.range (cappedTwoPow x.length (b - 2))).map fun j =>
            (List.range b).map fun t => x.getD (j * b + t) false
          let uBits := lowBits b (i + 1)
          let eval := bfPolyEval b tab coeffs uBits
          eval ++ fieldMul tab uBits eval).flatten).length) true)
      encBits encBits :=
    (bitsReplicate true).comp (unary_sub.comp (h32.prod (length_bits.comp hbody)))
  exact bitsAppend hbody hpad

theorem computableInPolyTime_justesenDecLarge :
    ComputableInPolyTime justesenDecLarge encBits encBits := by
  unfold justesenDecLarge
  have hn : ComputableInPolyTime (fun y : List Bool => y.length / 32) encBits encUnary :=
    binary_to_unary_bounded (bound := List.length)
      (binary_div.comp ((unary_to_binary.comp length_bits).prod (const 32)))
      length_bits (fun y => Nat.div_le_self y.length 32)
  have hb : ComputableInPolyTime (fun y : List Bool => codeDeg (y.length / 32)) encBits encUnary :=
    computableInPolyTime_codeDeg.comp hn
  have hq : ComputableInPolyTime
      (fun y : List Bool => cappedTwoPow (y.length / 32) (codeDeg (y.length / 32)))
      encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (hn.prod hb)
  have hq2 : ComputableInPolyTime
      (fun y : List Bool => cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) + 1))
      encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (hn.prod (unary_add.comp (hb.prod (const 1))))
  have hK : ComputableInPolyTime
      (fun y : List Bool => cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) - 2))
      encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (hn.prod (unary_sub.comp (hb.prod (const 2))))
  have hb3 : ComputableInPolyTime
      (fun y : List Bool => cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) - 3))
      encBits encUnary :=
    computableInPolyTime_cappedTwoPow.comp (hn.prod (unary_sub.comp (hb.prod (const 3))))
  have he : ComputableInPolyTime
      (fun y : List Bool => 3 * cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) - 3) - 1)
      encBits encUnary :=
    unary_sub.comp ((unary_mul.comp ((const 3).prod hb3)).prod (const 1))
  have hN : ComputableInPolyTime
      (fun y : List Bool => cappedTwoPow (y.length / 32) (codeDeg (y.length / 32)) - 1)
      encBits encUnary :=
    unary_sub.comp (hq.prod (const 1))
  have hC : ComputableInPolyTime
      (fun y : List Bool =>
        2 * (3 * cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) - 3) - 1) +
          cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) - 2))
      encBits encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod he)).prod hK)
  have htab : ComputableInPolyTime
      (fun y : List Bool =>
        powerMulTable (leastIrreducibleCode
          (cappedTwoPow (y.length / 32) (codeDeg (y.length / 32) + 1))
          (codeDeg (y.length / 32))).bits)
      encBits encTable :=
    computableInPolyTime_powerMulTable.comp
      (computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hq2.prod hb)))
  let E1 := encPair encBits encUnary
  let E2 := encPair E1 encUnary
  have hfst : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) E1 encBits :=
    fst encBits encUnary
  have hsnd : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) E1 encUnary :=
    snd encBits encUnary
  have hinner : ComputableInPolyTime
      (fun y : List Bool =>
        let n := y.length / 32
        let b := codeDeg n
        let q := cappedTwoPow n b
        let q2 := cappedTwoPow n (b + 1)
        let tab := powerMulTable (leastIrreducibleCode q2 b).bits
        (List.range (q - 1)).map fun i =>
          wozencraftDecode b q tab (lowBits b (i + 1)) ((y.drop (i * (2 * b))).take (2 * b)))
      encBits (encList encBits) := by
    refine mapWithInput (encA := encUnary) (encB := encBits) (range.comp hN) ?_
    have hb1 := hb.comp hfst
    have hq1 := hq.comp hfst
    have htab1 := htab.comp hfst
    have hu : ComputableInPolyTime
        (fun p : List Bool × ℕ => lowBits (codeDeg (p.1.length / 32)) (p.2 + 1)) E1 encBits :=
      bitsLow hb1 (unary_to_binary.comp (unary_add.comp (hsnd.prod (const 1))))
    have h2b : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * codeDeg (p.1.length / 32))
        E1 encUnary :=
      unary_mul.comp ((const 2).prod hb1)
    have hblk : ComputableInPolyTime
        (fun p : List Bool × ℕ => (p.1.drop (p.2 * (2 * codeDeg (p.1.length / 32)))).take
          (2 * codeDeg (p.1.length / 32))) E1 encBits :=
      bitsTakeWithInput (bitsDropWithInput hfst (unary_mul.comp (hsnd.prod h2b))) h2b
    exact (computableInPolyTime_wozencraftDecode.comp
      (((hb1.prod hq1).prod htab1).prod (hu.prod hblk))).of_enc_eq fun _ => rfl
  have hmat : ComputableInPolyTime
      (fun y : List Bool =>
        let n := y.length / 32
        let b := codeDeg n
        let q := cappedTwoPow n b
        let q2 := cappedTwoPow n (b + 1)
        let K := cappedTwoPow n (b - 2)
        let e := 3 * cappedTwoPow n (b - 3) - 1
        let N := q - 1
        let C := 2 * e + K
        let tab := powerMulTable (leastIrreducibleCode q2 b).bits
        let innerWords := (List.range N).map fun i =>
          wozencraftDecode b q tab (lowBits b (i + 1)) ((y.drop (i * (2 * b))).take (2 * b))
        (List.range N).map fun i =>
          let uBits := lowBits b (i + 1)
          let wi := innerWords.getD i (List.replicate b false)
          let pows := bfPowers b (e + K) tab uBits
          (List.range (C + 1)).map fun j =>
            if j < e + K then pows.getD j (List.replicate b false)
            else if j < C then fieldMul tab wi (pows.getD (j - (e + K)) (List.replicate b false))
            else fieldMul tab wi (pows.getD e (List.replicate b false)))
      encBits encTable := by
    refine mapWithInput (encA := encUnary) (encB := encList encBits) (range.comp hN) ?_
    have hb1 := hb.comp hfst
    have htab1 := htab.comp hfst
    have he1 := he.comp hfst
    have hK1 := hK.comp hfst
    have hC1 := hC.comp hfst
    have heK : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (3 * cappedTwoPow (p.1.length / 32) (codeDeg (p.1.length / 32) - 3) - 1) +
            cappedTwoPow (p.1.length / 32) (codeDeg (p.1.length / 32) - 2)) E1 encUnary :=
      unary_add.comp (he1.prod hK1)
    have hu : ComputableInPolyTime
        (fun p : List Bool × ℕ => lowBits (codeDeg (p.1.length / 32)) (p.2 + 1)) E1 encBits :=
      bitsLow hb1 (unary_to_binary.comp (unary_add.comp (hsnd.prod (const 1))))
    have hwi : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          let n := p.1.length / 32
          let b := codeDeg n
          let q := cappedTwoPow n b
          let q2 := cappedTwoPow n (b + 1)
          let tab := powerMulTable (leastIrreducibleCode q2 b).bits
          ((List.range (q - 1)).map fun i =>
            wozencraftDecode b q tab (lowBits b (i + 1))
              ((p.1.drop (i * (2 * b))).take (2 * b))).getD p.2 (List.replicate b false))
        E1 encBits := by
      have hi' := hinner.comp hfst
      have hget := listGetDWithInput hi' hsnd []
      have hcond := unary_lt' hsnd ((length_list encBits).comp hi')
      have hfb := (bitsReplicate false).comp hb1
      refine (ComputableInPolyTime.ite hcond hget hfb).of_enc_eq fun p => congrArg encBits ?_
      simp only [Function.comp_apply]
      by_cases hlt : p.2 < ((List.range (cappedTwoPow (p.1.length / 32)
          (codeDeg (p.1.length / 32)) - 1)).map fun i =>
          wozencraftDecode (codeDeg (p.1.length / 32))
            (cappedTwoPow (p.1.length / 32) (codeDeg (p.1.length / 32)))
            (powerMulTable (leastIrreducibleCode
              (cappedTwoPow (p.1.length / 32) (codeDeg (p.1.length / 32) + 1))
              (codeDeg (p.1.length / 32))).bits)
            (lowBits (codeDeg (p.1.length / 32)) (i + 1))
            ((p.1.drop (i * (2 * codeDeg (p.1.length / 32)))).take
              (2 * codeDeg (p.1.length / 32)))).length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have hpows : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          let n := p.1.length / 32
          let b := codeDeg n
          let q2 := cappedTwoPow n (b + 1)
          let K := cappedTwoPow n (b - 2)
          let e := 3 * cappedTwoPow n (b - 3) - 1
          let tab := powerMulTable (leastIrreducibleCode q2 b).bits
          bfPowers b (e + K) tab (lowBits b (p.2 + 1))) E1 (encList encBits) :=
      (computableInPolyTime_bfPowers.comp
        ((hb1.prod heK).prod (htab1.prod hu))).of_enc_eq fun _ => rfl
    refine mapWithInput (encA := encUnary) (encB := encBits)
      (range.comp (unary_add.comp (hC1.prod (const 1)))) ?_
    have hfst2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1) E2 E1 :=
      fst E1 encUnary
    have hj2 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) E2 encUnary :=
      snd E1 encUnary
    have hpows' := hpows.comp hfst2
    have hfb' := (bitsReplicate false).comp (hb1.comp hfst2)
    have htab2 := htab1.comp hfst2
    have hwi2 := hwi.comp hfst2
    have heK2 := heK.comp hfst2
    have he2 := he1.comp hfst2
    have hC2 := hC1.comp hfst2
    have hgetP (idx : (List Bool × ℕ) × ℕ → ℕ)
        (hidx : ComputableInPolyTime idx E2 encUnary) :
        ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ =>
            let n := q.1.1.length / 32
            let b := codeDeg n
            let q2 := cappedTwoPow n (b + 1)
            let K := cappedTwoPow n (b - 2)
            let e := 3 * cappedTwoPow n (b - 3) - 1
            let tab := powerMulTable (leastIrreducibleCode q2 b).bits
            (bfPowers b (e + K) tab (lowBits b (q.1.2 + 1))).getD (idx q)
              (List.replicate b false)) E2 encBits := by
      have hget := listGetDWithInput hpows' hidx []
      have hcond := unary_lt' hidx ((length_list encBits).comp hpows')
      refine (ComputableInPolyTime.ite hcond hget hfb').of_enc_eq fun q => congrArg encBits ?_
      simp only [Function.comp_apply]
      by_cases hlt : idx q < (bfPowers (codeDeg (q.1.1.length / 32))
          ((3 * cappedTwoPow (q.1.1.length / 32) (codeDeg (q.1.1.length / 32) - 3) - 1) +
            cappedTwoPow (q.1.1.length / 32) (codeDeg (q.1.1.length / 32) - 2))
          (powerMulTable (leastIrreducibleCode
            (cappedTwoPow (q.1.1.length / 32) (codeDeg (q.1.1.length / 32) + 1))
            (codeDeg (q.1.1.length / 32))).bits)
          (lowBits (codeDeg (q.1.1.length / 32)) (q.1.2 + 1))).length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have h1 := hgetP Prod.snd hj2
    have h2 := computableInPolyTime_fieldMul' htab2 hwi2
      (hgetP (fun q => q.2 - ((3 * cappedTwoPow (q.1.1.length / 32)
        (codeDeg (q.1.1.length / 32) - 3) - 1) +
        cappedTwoPow (q.1.1.length / 32) (codeDeg (q.1.1.length / 32) - 2)))
        (unary_sub.comp (hj2.prod heK2)))
    have h3 := computableInPolyTime_fieldMul' htab2 hwi2
      (hgetP (fun q => 3 * cappedTwoPow (q.1.1.length / 32)
        (codeDeg (q.1.1.length / 32) - 3) - 1) he2)
    refine (ComputableInPolyTime.ite (unary_lt' hj2 heK2) h1
      (ComputableInPolyTime.ite (unary_lt' hj2 hC2) h2 h3)).of_enc_eq fun q =>
      congrArg encBits ?_
    simp only [decide_eq_true_eq, Function.comp_apply]
  have hsol := computableInPolyTime_bfGaussSolve.comp
    (((hb.prod hq).prod hC).prod (htab.prod hmat))
  have heK_y := unary_add.comp (he.prod hK)
  have hqC := listTakeWithInput hsol heK_y
  have heC := listDropWithInput hsol heK_y
  have hmsg := computableInPolyTime_bfPolyDivMonic.comp
    (((hb.prod he).prod hK).prod (htab.prod (hqC.prod heC)))
  exact (bitsTakeWithInput (computableInPolyTime_listFlattenBits.comp hmsg) hn).of_enc_eq
    fun y => by simp only [Function.comp_apply]

/-! ### 3. The combined constructive polynomial-time ECC (`justesenECC`) -/

/-- **Constructive existence of an efficient binary error-correcting code ** on
standard Lean axioms: rate `1 / 32` (`rateConst = 32`) and error tolerance `1 / 2 ^ 40`. -/
def justesenECC : EfficientBinaryECC where
  rateConst := 32
  rateConst_pos := by decide
  errFrac := 1 / 2 ^ 40
  errFrac_pos := by norm_num
  enc := justesenEnc
  dec := justesenDec
  enc_length x := by
    unfold justesenEnc
    split_ifs with h
    · exact length_repEnc x
    · exact length_justesenEncLarge (by omega)
  enc_poly := by
    unfold justesenEnc
    exact (ComputableInPolyTime.ite (unary_le' length_bits (const eccSmallBound))
      computableInPolyTime_repEnc computableInPolyTime_justesenEncLarge).of_enc_eq fun x => by
      simp only [decide_eq_true_eq]
  dec_poly := by
    unfold justesenDec
    have hn : ComputableInPolyTime (fun y : List Bool => y.length / 32) encBits encUnary :=
      binary_to_unary_bounded (bound := List.length)
        (binary_div.comp ((unary_to_binary.comp length_bits).prod (const 32)))
        length_bits (fun y => Nat.div_le_self y.length 32)
    exact (ComputableInPolyTime.ite (unary_le' hn (const eccSmallBound))
      computableInPolyTime_repDec computableInPolyTime_justesenDecLarge).of_enc_eq fun y => by
      simp only [decide_eq_true_eq]
  dec_correct x y hy herr := by
    have hdiv : y.length / 32 = x.length := by rw [hy]; omega
    unfold justesenEnc at herr
    unfold justesenDec
    rw [hdiv]
    split_ifs with h
    · simp only [h, ↓reduceIte] at herr
      have herr1 : hammingDistList (repEnc x) y ≤ 1 := by
        have hq : (hammingDistList (repEnc x) y : ℚ) ≤ 1 := by
          have hle : (x.length : ℚ) ≤ (eccSmallBound : ℚ) := by exact_mod_cast h
          have hbound : (eccSmallBound : ℚ) = 2 ^ 35 := by unfold eccSmallBound; norm_num
          linarith
        exact_mod_cast hq
      exact repDec_repEnc_correct hy herr1
    · simp only [h, ↓reduceIte] at herr
      exact justesenDecLarge_correct (by omega) hy herr
  exists_true_enc x hx := by
    unfold justesenEnc
    split_ifs with h
    · exact exists_true_repEnc hx
    · exact exists_true_justesenEncLarge (by omega)

end CslibFrontier
