/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.LinearAlgebra.ModuloHNF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity of Modulo-`D` Hermite Normal Form

This module proves that `hnfDecide` runs in polynomial time (`isPolyTime_hnfDecide`),
by bounding every intermediate matrix and vector entry during `insertCol`, `buildHNF`, and
`reduceStep` by the modulus `D` and the input column entries.
-/

public section

namespace CslibFrontier.Computability.PolyTime.LinearAlgebra

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem length_encNat_eq_size (m : ℕ) : (encNat m).length = m.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

private theorem length_encList_nat_bounded (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    (encList encNat l).length ≤ l.length * (2 * b.size + 1) := by
  refine length_encList_le encNat l fun x hx => ?_
  rw [length_encNat_eq_size]
  exact Nat.size_le_size (h x hx)

private theorem isPolyTime_initHNF {α : Type} {encIn : α ↪ List Bool}
    {n D : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNat) :
    ComputableInPolyTime (fun x => initHNF (n x) (D x)) encIn (encList (encList encNat)) := by
  simp only [initHNF_eq]
  have hr := unary_range' hn
  refine mapWithInput hr ?_
  have hr2 : ComputableInPolyTime (fun p : α × ℕ => List.range (n p.1))
      (encPair encIn encUnary) (encList encUnary) :=
    hr.comp (fst encIn encUnary)
  refine mapWithInput hr2 ?_
  have hcond : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2 == q.1.2)
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    unary_beq' (snd _ _) ((snd encIn encUnary).comp (fst _ _))
  exact hcond.ite' (hD.comp ((fst encIn encUnary).comp (fst _ _))) (const 0)

private theorem isPolyTime_hnfColStep :
    ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => hnfColStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encPair (encList (encList encNat)) (encList encNat))) encUnary)
      (encPair (encList (encList encNat)) (encList encNat)) := by
  let encS :=
    encPair (encPair encNat (encPair (encList (encList encNat)) (encList encNat))) encUnary
  have hD : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.1) encS encNat :=
    (fst _ _).comp (fst _ _)
  have hL : ComputableInPolyTime (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.2.1)
      encS (encList (encList encNat)) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hw : ComputableInPolyTime (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.2.2)
      encS (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hc : ComputableInPolyTime (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.2)
      encS encUnary :=
    snd _ _
  have hcolC : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.2.1.getD p.2 [])
      encS (encList encNat) :=
    listGetDWithInput hL hc []
  have ha : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => (p.1.2.1.getD p.2 []).getD p.2 0)
      encS encNat :=
    listGetDWithInput hcolC hc 0
  have hb : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.2.2.getD p.2 0)
      encS encNat :=
    listGetDWithInput hw hc 0
  have hbeq : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        p.1.2.2.getD p.2 0 == 0 || p.1.1 == 0 || !decide (p.2 < p.1.2.1.length))
      encS encBool := by
    have hb0 : ComputableInPolyTime
        (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.2.2.getD p.2 0 == 0)
        encS encBool :=
      (decide_eq' hb (const 0)).of_enc_eq fun p => by
        cases h : (p.1.2.2.getD p.2 0 == 0) <;> simp_all
    have hD0 : ComputableInPolyTime
        (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => p.1.1 == 0)
        encS encBool :=
      (decide_eq' hD (const 0)).of_enc_eq fun p => by
        cases h : (p.1.1 == 0) <;> simp_all
    have hclt : ComputableInPolyTime
        (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => !decide (p.2 < p.1.2.1.length))
        encS encBool :=
      bool_not.comp (unary_lt' hc ((length_list (encList encNat)).comp hL))
    exact bool_or.comp ((bool_or.comp (hb0.prod hD0)).prod hclt)
  have hg : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
      encS encNat :=
    binary_gcd' ha hb
  have ha' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        (p.1.2.1.getD p.2 []).getD p.2 0 /
          Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
      encS encNat :=
    binary_div' ha hg
  have hb' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        p.1.2.2.getD p.2 0 /
          Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
      encS encNat :=
    binary_div' hb hg
  have hu : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        BinaryGcd.modInv
          (p.1.2.2.getD p.2 0 /
            Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
          ((p.1.2.1.getD p.2 []).getD p.2 0 /
            Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)))
      encS encNat :=
    binary_modInv' hb' ha'
  have hbu : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        (p.1.2.2.getD p.2 0 /
            Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)) *
          BinaryGcd.modInv
            (p.1.2.2.getD p.2 0 /
              Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
            ((p.1.2.1.getD p.2 []).getD p.2 0 /
              Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)))
      encS encNat :=
    binary_mul.comp (hb'.prod hu)
  have hbu_eq : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        (p.1.2.2.getD p.2 0 /
            Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)) *
          BinaryGcd.modInv
            (p.1.2.2.getD p.2 0 /
              Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
            ((p.1.2.1.getD p.2 []).getD p.2 0 /
              Nat.gcd ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)) == 0)
      encS encBool :=
    (decide_eq' hbu (const 0)).of_enc_eq fun p => by
      cases h : (_ == 0) <;> simp_all
  have hv : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        let colC := p.1.2.1.getD p.2 []
        let a := colC.getD p.2 0
        let b := p.1.2.2.getD p.2 0
        let g := Nat.gcd a b
        let a' := a / g
        let b' := b / g
        let u := BinaryGcd.modInv b' a'
        if b' * u == 0 then (1 : ℤ) else -(((b' * u - 1) / a' : ℕ) : ℤ))
      encS encIntBin :=
    hbu_eq.ite' (const (1 : ℤ))
      (intBin_neg.comp (intBin_natCast.comp
        (binary_div' (binary_sub.comp (hbu.prod (const 1))) ha')))
  have hrng : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ => List.range p.1.2.1.length)
      encS (encList encUnary) :=
    unary_range' ((length_list (encList encNat)).comp hL)
  have hcolC' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        let colC := p.1.2.1.getD p.2 []
        let a := colC.getD p.2 0
        let b := p.1.2.2.getD p.2 0
        let g := Nat.gcd a b
        let a' := a / g
        let b' := b / g
        let u := BinaryGcd.modInv b' a'
        let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
        (List.range p.1.2.1.length).map fun r =>
          if r == p.2 then g
          else ((v * ((colC.getD r 0 : ℕ) : ℤ) +
            (u : ℤ) * ((p.1.2.2.getD r 0 : ℕ) : ℤ)) % (p.1.1 : ℤ)).toNat)
      encS (encList encNat) := by
    refine mapWithInput hrng ?_
    have hrc : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        q.2 == q.1.2) (encPair encS encUnary) encBool :=
      unary_beq' (snd _ _) (hc.comp (fst _ _))
    have hcolr : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        (q.1.1.2.1.getD q.1.2 []).getD q.2 0) (encPair encS encUnary) encNat :=
      listGetDWithInput (hcolC.comp (fst _ _)) (snd _ _) 0
    have hwr : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        q.1.1.2.2.getD q.2 0) (encPair encS encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0
    have hval : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        let p := q.1
        let r := q.2
        let colC := p.1.2.1.getD p.2 []
        let a := colC.getD p.2 0
        let b := p.1.2.2.getD p.2 0
        let g := Nat.gcd a b
        let a' := a / g
        let b' := b / g
        let u := BinaryGcd.modInv b' a'
        let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
        ((v * ((colC.getD r 0 : ℕ) : ℤ) +
          (u : ℤ) * ((p.1.2.2.getD r 0 : ℕ) : ℤ)) % (p.1.1 : ℤ)).toNat)
        (encPair encS encUnary) encNat :=
      intBin_emodNat'
        (intBin_add'
          (intBin_mul' (hv.comp (fst _ _)) (intBin_natCast.comp hcolr))
          (intBin_mul' (intBin_natCast.comp (hu.comp (fst _ _))) (intBin_natCast.comp hwr)))
        (hD.comp (fst _ _))
    exact hrc.ite' (hg.comp (fst _ _)) hval
  have hw' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        let colC := p.1.2.1.getD p.2 []
        let a := colC.getD p.2 0
        let b := p.1.2.2.getD p.2 0
        let g := Nat.gcd a b
        let a' := a / g
        let b' := b / g
        (List.range p.1.2.1.length).map fun r =>
          ((-((b' : ℤ)) * ((colC.getD r 0 : ℕ) : ℤ) +
            (a' : ℤ) * ((p.1.2.2.getD r 0 : ℕ) : ℤ)) % (p.1.1 : ℤ)).toNat)
      encS (encList encNat) := by
    refine mapWithInput hrng ?_
    have hcolr : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        (q.1.1.2.1.getD q.1.2 []).getD q.2 0) (encPair encS encUnary) encNat :=
      listGetDWithInput (hcolC.comp (fst _ _)) (snd _ _) 0
    have hwr : ComputableInPolyTime (fun q : ((ℕ × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
        q.1.1.2.2.getD q.2 0) (encPair encS encUnary) encNat :=
      listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0
    exact intBin_emodNat'
      (intBin_add'
        (intBin_mul' (intBin_neg.comp (intBin_natCast.comp (hb'.comp (fst _ _))))
          (intBin_natCast.comp hcolr))
        (intBin_mul' (intBin_natCast.comp (ha'.comp (fst _ _))) (intBin_natCast.comp hwr)))
      (hD.comp (fst _ _))
  have hL' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℕ) × List ℕ)) × ℕ =>
        p.1.2.1.take p.2 ++ [let colC := p.1.2.1.getD p.2 []
          let a := colC.getD p.2 0
          let b := p.1.2.2.getD p.2 0
          let g := Nat.gcd a b
          let a' := a / g
          let b' := b / g
          let u := BinaryGcd.modInv b' a'
          let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
          (List.range p.1.2.1.length).map fun r =>
            if r == p.2 then g
            else ((v * ((colC.getD r 0 : ℕ) : ℤ) +
              (u : ℤ) * ((p.1.2.2.getD r 0 : ℕ) : ℤ)) % (p.1.1 : ℤ)).toNat] ++
          p.1.2.1.drop (p.2 + 1))
      encS (encList (encList encNat)) := by
    have htake := listTakeWithInput hL hc
    have hdrop := listDropWithInput hL (unary_succ.comp hc)
    have hsing := (cons (encList encNat)).comp (hcolC'.prod (const []))
    exact (listAppend (encList encNat)).comp
      (((listAppend (encList encNat)).comp (htake.prod hsing)).prod hdrop)
  exact (hbeq.ite' (hL.prod hw) (hL'.prod hw')).of_enc_eq fun p => by
    rw [hnfColStep_eq]

private theorem insertCol_inv_post (n D : ℕ) (L₀ : List (List ℕ)) (w₀ : List ℕ) :
    let st := (List.range n).foldl (hnfColStep D) (L₀, w₀)
    st.1.length = L₀.length ∧
    (∀ col ∈ st.1, col ∈ L₀ ∨
      (col.length = L₀.length ∧ ∀ x ∈ col, x ≤ D ∨ ∃ b ∈ w₀, x ≤ b)) := by
  let Inv : List (List ℕ) × List ℕ → Prop := fun st =>
    st.1.length = L₀.length ∧
    (∀ col ∈ st.1, col ∈ L₀ ∨
      (col.length = L₀.length ∧ ∀ x ∈ col, x ≤ D ∨ ∃ b ∈ w₀, x ≤ b)) ∧
    (st.2 = w₀ ∨ (st.2.length = L₀.length ∧ ∀ x ∈ st.2, x ≤ D))
  have hbase : Inv (L₀, w₀) := ⟨rfl, fun _ hc => Or.inl hc, Or.inl rfl⟩
  have hstep : ∀ st c, Inv st → Inv (hnfColStep D st c) := by
    intro st c hst
    rw [hnfColStep_eq]
    by_cases hcond : (st.2.getD c 0 == 0 || D == 0 || !decide (c < st.1.length)) = true
    · simp only [hcond, ↓reduceIte]
      exact hst
    · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt, not_or, not_le] at hcond
      have hb_ne : st.2.getD c 0 ≠ 0 := hcond.1.1
      have hD_pos : 0 < D := Nat.pos_of_ne_zero hcond.1.2
      have hcL : c < st.1.length := hcond.2
      have hcw : c < st.2.length := by
        by_contra h
        rw [List.getD_eq_default _ _ (not_lt.1 h)] at hb_ne
        exact hb_ne rfl
      have hb_mem : st.2.getD c 0 ∈ st.2 := by
        rw [List.getD_eq_getElem _ _ hcw]
        exact List.getElem_mem hcw
      have hg_bound : Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ D ∨
          ∃ b ∈ w₀, Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ b := by
        have hle : Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ st.2.getD c 0 :=
          Nat.gcd_le_right _ (Nat.pos_of_ne_zero hb_ne)
        rcases hst.2.2 with heq | hbd
        · refine Or.inr ⟨st.2.getD c 0, heq ▸ hb_mem, hle⟩
        · exact Or.inl (hle.trans (hbd.2 _ hb_mem))
      have hset : ∀ col : List ℕ,
          st.1.take c ++ [col] ++ st.1.drop (c + 1) = st.1.set c col := fun col => by
        rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd hcL h),
          List.append_assoc, List.cons_append, List.nil_append]
      rw [hset]
      refine ⟨?_, fun col hcol => ?_, Or.inr ⟨by simp [hst.1], fun x hx => ?_⟩⟩
      · rw [List.length_set, hst.1]
      · rcases List.mem_or_eq_of_mem_set hcol with hmem | rfl
        · exact hst.2.1 col hmem
        · refine Or.inr ⟨by simp [hst.1], fun x hx => ?_⟩
          simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨r, _, rfl⟩ := hx
          by_cases hrc : (r == c) = true
          · simp only [hrc, ↓reduceIte]
            exact hg_bound
          · simp only [hrc, ↓reduceIte, Bool.false_eq_true]
            exact Or.inl (Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD_pos)).le)
      · simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨r, _, rfl⟩ := hx
        exact Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD_pos)).le
  have hfold : ∀ (l : List ℕ) st, Inv st → Inv (l.foldl (hnfColStep D) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons a l ih => intro st h; exact ih _ (hstep st a h)
  have hfin := hfold (List.range n) (L₀, w₀) hbase
  exact ⟨hfin.1, hfin.2.1⟩

private theorem isPolyTime_insertCol :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List ℕ) =>
        insertCol q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encNat) (encPair (encList (encList encNat)) (encList encNat)))
      (encList (encList encNat)) := by
  let encP := encPair encUnary encNat
  let encB := encPair (encList (encList encNat)) (encList encNat)
  let encQ := encPair encP encB
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List ℕ) × List ℕ) => q.1.2)
      encQ encNat := (snd _ _).comp (fst _ _)
  have hlist : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ) × List ℕ) => List.range q.1.1)
      encQ (encList encUnary) :=
    unary_range' ((fst _ _).comp (fst _ _))
  have hinit : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (List ℕ) × List ℕ) => q.2)
      encQ encB := snd _ _
  let Inv : ((ℕ × ℕ) × (List (List ℕ) × List ℕ)) → List ℕ → List (List ℕ) × List ℕ → Prop :=
    fun q _ st =>
      st.1.length = q.2.1.length ∧
      (∀ col ∈ st.1, col ∈ q.2.1 ∨
        (col.length = q.2.1.length ∧ ∀ x ∈ col, x ≤ q.1.2 ∨ ∃ b ∈ q.2.2, x ≤ b)) ∧
      (st.2 = q.2.2 ∨ (st.2.length = q.2.1.length ∧ ∀ x ∈ st.2, x ≤ q.1.2))
  have hspec := foldlWith_spec
    (par := fun q : (ℕ × ℕ) × (List (List ℕ) × List ℕ) => q.1.2)
    (list := fun q => List.range q.1.1) (init := fun q => q.2) (step := hnfColStep)
    hpar hlist hinit isPolyTime_hnfColStep Inv
    (fun q => ⟨rfl, fun _ h => Or.inl h, Or.inl rfl⟩)
    (fun q _ st c _ hst => by
      dsimp only [Inv] at hst ⊢
      rw [hnfColStep_eq]
      by_cases hcond : (st.2.getD c 0 == 0 || q.1.2 == 0 || !decide (c < st.1.length)) = true
      · simp only [hcond, ↓reduceIte]
        exact hst
      · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt, not_or, not_le] at hcond
        have hb_ne : st.2.getD c 0 ≠ 0 := hcond.1.1
        have hD_pos : 0 < q.1.2 := Nat.pos_of_ne_zero hcond.1.2
        have hcL : c < st.1.length := hcond.2
        have hcw : c < st.2.length := by
          by_contra h
          rw [List.getD_eq_default _ _ (not_lt.1 h)] at hb_ne
          exact hb_ne rfl
        have hb_mem : st.2.getD c 0 ∈ st.2 := by
          rw [List.getD_eq_getElem _ _ hcw]
          exact List.getElem_mem hcw
        have hg_bound : Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ q.1.2 ∨
            ∃ b ∈ q.2.2, Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ b := by
          have hle : Nat.gcd ((st.1.getD c []).getD c 0) (st.2.getD c 0) ≤ st.2.getD c 0 :=
            Nat.gcd_le_right _ (Nat.pos_of_ne_zero hb_ne)
          rcases hst.2.2 with heq | hbd
          · exact Or.inr ⟨st.2.getD c 0, heq ▸ hb_mem, hle⟩
          · exact Or.inl (hle.trans (hbd.2 _ hb_mem))
        have hset : ∀ col : List ℕ,
            st.1.take c ++ [col] ++ st.1.drop (c + 1) = st.1.set c col := fun col => by
          rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd hcL h),
            List.append_assoc, List.cons_append, List.nil_append]
        rw [hset]
        refine ⟨?_, fun col hcol => ?_, Or.inr ⟨by simp [hst.1], fun x hx => ?_⟩⟩
        · rw [List.length_set, hst.1]
        · rcases List.mem_or_eq_of_mem_set hcol with hmem | rfl
          · exact hst.2.1 col hmem
          · refine Or.inr ⟨by simp [hst.1], fun x hx => ?_⟩
            simp only [List.mem_map, List.mem_range] at hx
            obtain ⟨r, _, rfl⟩ := hx
            by_cases hrc : (r == c) = true
            · simp only [hrc, ↓reduceIte]
              exact hg_bound
            · simp only [hrc, ↓reduceIte, Bool.false_eq_true]
              exact Or.inl (Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD_pos)).le)
        · simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨r, _, rfl⟩ := hx
          exact Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD_pos)).le)
    (size := fun q => 10 * ((encQ q).length + 1) ^ 3 + 10)
    (((PolyBounded.const 10).mul ((PolyBounded.self.add (PolyBounded.const 1)).pow 3)).add
      (PolyBounded.const 10))
    (fun q _ st _ hst => by
      set M := (encQ q).length
      have hL0 : (encList (encList encNat) q.2.1).length ≤ M := by
        dsimp only [M, encQ, encP, encB]
        rw [length_encPair, length_encPair, length_encPair]
        omega
      have hw0 : (encList encNat q.2.2).length ≤ M := by
        dsimp only [M, encQ, encP, encB]
        rw [length_encPair, length_encPair, length_encPair]
        omega
      have hD0 : (encNat q.1.2).length ≤ M := by
        dsimp only [M, encQ, encP, encB]
        rw [length_encPair, length_encPair, length_encPair]
        omega
      have hlenL0 : q.2.1.length ≤ M :=
        (SizedListEncoding.length_le (encA := encList encNat) q.2.1).trans hL0
      have hst1 : (encList (encList encNat) st.1).length ≤
          M * (2 * (M + M * (2 * M + 1)) + 1) := by
        refine (length_encList_le (encList encNat) st.1 (b := M + M * (2 * M + 1)) ?_).trans ?_
        · intro col hcol
          rcases hst.2.1 col hcol with hmem | ⟨hclen, hcx⟩
          · exact (SizedListEncoding.length_elem_le (encA := encList encNat) q.2.1 col hmem).trans
              (hL0.trans (Nat.le_add_right _ _))
          · refine (length_encList_le encNat col (b := M) ?_).trans ?_
            · intro x hx
              rw [length_encNat_eq_size]
              rcases hcx x hx with hxD | ⟨b, hbw, hxb⟩
              · exact (Nat.size_le_size hxD).trans (by rw [← length_encNat_eq_size]; exact hD0)
              · refine (Nat.size_le_size hxb).trans ?_
                rw [← length_encNat_eq_size]
                exact (SizedListEncoding.length_elem_le (encA := encNat) q.2.2 b hbw).trans hw0
            · rw [hclen]
              exact (Nat.mul_le_mul_right _ hlenL0).trans (Nat.le_add_left _ _)
        · exact Nat.mul_le_mul_right _ (hst.1 ▸ hlenL0)
      have hst2 : (encList encNat st.2).length ≤ M + M * (2 * M + 1) := by
        rcases hst.2.2 with heq | ⟨hwlen, hwx⟩
        · rw [heq]; exact hw0.trans (Nat.le_add_right _ _)
        · refine (length_encList_le encNat st.2 (b := M) ?_).trans ?_
          · intro x hx
            rw [length_encNat_eq_size]
            exact (Nat.size_le_size (hwx x hx)).trans (by rw [← length_encNat_eq_size]; exact hD0)
          · rw [hwlen]
            exact (Nat.mul_le_mul_right _ hlenL0).trans (Nat.le_add_left _ _)
      rw [length_encPair]
      nlinarith)
  exact (fst _ _).comp hspec.1

private theorem isPolyTime_buildHNF {α : Type} {encIn : α ↪ List Bool}
    {n D : α → ℕ} {cols : α → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNat)
    (hcols : ComputableInPolyTime cols encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => buildHNF (n x) (D x) (cols x))
      encIn (encList (encList encNat)) := by
  let encP := encPair encUnary encNat
  let Inv : α → List (List ℕ) → List (List ℕ) → Prop := fun x consumed L =>
    L.length = n x ∧
    ∀ col ∈ L, col.length = n x ∧ ∀ a ∈ col, a ≤ D x ∨ ∃ w ∈ consumed, ∃ b ∈ w, a ≤ b
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        insertCol p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encP (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
    let encS := encPair (encPair encP (encList (encList encNat))) (encList encNat)
    have hreassoc : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => (p.1.1, (p.1.2, p.2)))
        encS (encPair encP (encPair (encList (encList encNat)) (encList encNat))) :=
      ((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))
    exact isPolyTime_insertCol.comp hreassoc
  have hspec := foldlWith_spec
    (par := fun x => (n x, D x)) (list := cols) (init := fun x => initHNF (n x) (D x))
    (step := fun p L w => insertCol p.1 p.2 L w)
    (hn.prod hD) hcols (isPolyTime_initHNF hn hD) hstep Inv
    (fun x => by
      refine ⟨by simp [initHNF_eq], fun col hcol => ?_⟩
      simp only [initHNF_eq, List.mem_map, List.mem_range] at hcol
      obtain ⟨c, _, rfl⟩ := hcol
      refine ⟨by simp, fun a ha => ?_⟩
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨r, _, rfl⟩ := ha
      exact Or.inl (by split_ifs <;> omega))
    (fun x consumed L w hpref hL => by
      have hpost := insertCol_inv_post (n x) (D x) L w
      refine ⟨hpost.1.trans hL.1, fun col hcol => ?_⟩
      rcases hpost.2 col hcol with hmem | ⟨hclen, hca⟩
      · obtain ⟨hc1, hc2⟩ := hL.2 col hmem
        refine ⟨hc1, fun a ha => ?_⟩
        rcases hc2 a ha with hD_le | ⟨w0, hw0, hwb⟩
        · exact Or.inl hD_le
        · exact Or.inr ⟨w0, List.mem_append_left [w] hw0, hwb⟩
      · refine ⟨hclen.trans hL.1, fun a ha => ?_⟩
        rcases hca a ha with hD_le | ⟨b, hbw, hab⟩
        · exact Or.inl hD_le
        · exact Or.inr ⟨w, List.mem_append_right consumed (by simp), b, hbw, hab⟩)
    (size := fun x => 10 * ((encIn x).length + (encUnary (n x)).length +
      (encNat (D x)).length + (encList (encList encNat) (cols x)).length + 1) ^ 3 + 10)
    ((PolyBounded.const 10).mul
      ((((PolyBounded.self.add hn.polyBounded_length).add hD.polyBounded_length).add
        hcols.polyBounded_length).add (PolyBounded.const 1) |>.pow 3) |>.add
      (PolyBounded.const 10))
    (fun x consumed L hpref hL => by
      set M := (encIn x).length + (encUnary (n x)).length +
        (encNat (D x)).length + (encList (encList encNat) (cols x)).length
      have hnM : n x ≤ M := by
        have h : (encUnary (n x)).length = n x := by simp [encUnary_apply]
        omega
      have hLlen : (encList (encList encNat) L).length ≤ M * (2 * (M * (2 * M + 1)) + 1) := by
        refine (length_encList_le (encList encNat) L (b := M * (2 * M + 1)) ?_).trans ?_
        · intro col hcol
          obtain ⟨hclen, hca⟩ := hL.2 col hcol
          refine (length_encList_le encNat col (b := M) ?_).trans ?_
          · intro a ha
            rw [length_encNat_eq_size]
            rcases hca a ha with haD | ⟨w, hw_c, b, hbw, hab⟩
            · exact (Nat.size_le_size haD).trans (by rw [← length_encNat_eq_size]; omega)
            · refine (Nat.size_le_size hab).trans ?_
              rw [← length_encNat_eq_size]
              have hw_cols : w ∈ cols x := hpref.subset hw_c
              have hb1 : (encNat b).length ≤ (encList encNat w).length :=
                SizedListEncoding.length_elem_le (encA := encNat) w b hbw
              have hw1 : (encList encNat w).length ≤ (encList (encList encNat) (cols x)).length :=
                SizedListEncoding.length_elem_le (encA := encList encNat) (cols x) w hw_cols
              omega
          · rw [hclen]
            exact Nat.mul_le_mul_right _ hnM
        · rw [hL.1]
          exact Nat.mul_le_mul_right _ hnM
      nlinarith)
  exact hspec.1

private theorem isPolyTime_reduceStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ =>
        reduceStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat (encList (encList encNat)))
        (encPair encBool (encList encNat))) encUnary)
      (encPair encBool (encList encNat)) := by
  let encS := encPair (encPair (encPair encNat (encList (encList encNat)))
    (encPair encBool (encList encNat))) encUnary
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.1.1) encS encNat :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hL : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.1.2)
      encS (encList (encList encNat)) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hst : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.2)
      encS (encPair encBool (encList encNat)) :=
    (snd _ _).comp (fst _ _)
  have hflag : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.2.1) encS encBool :=
    (fst _ _).comp hst
  have hv : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.2.2)
      encS (encList encNat) :=
    (snd _ _).comp hst
  have hc : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.2) encS encUnary :=
    snd _ _
  have hstop : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ =>
        !p.1.2.1 || p.1.1.1 == 0 || !decide (p.2 < p.1.1.2.length))
      encS encBool := by
    have h1 := bool_not.comp hflag
    have h2 : ComputableInPolyTime
        (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.1.1 == 0) encS encBool :=
      (decide_eq' hD (const 0)).of_enc_eq fun p => by
        cases h : (p.1.1.1 == 0) <;> simp_all
    have h3 := bool_not.comp (unary_lt' hc ((length_list (encList encNat)).comp hL))
    exact bool_or.comp ((bool_or.comp (h1.prod h2)).prod h3)
  have hcolC : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.1.2.getD p.2 [])
      encS (encList encNat) :=
    listGetDWithInput hL hc []
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => (p.1.1.2.getD p.2 []).getD p.2 0)
      encS encNat :=
    listGetDWithInput hcolC hc 0
  have hb : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => p.1.2.2.getD p.2 0)
      encS encNat :=
    listGetDWithInput hv hc 0
  have hrem : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ =>
        p.1.2.2.getD p.2 0 % (p.1.1.2.getD p.2 []).getD p.2 0 != 0)
      encS encBool :=
    bool_not.comp ((decide_eq' (binary_mod' hb ha) (const 0)).of_enc_eq fun p => by
      cases h : (_ == 0) <;> simp_all)
  have hq : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ =>
        p.1.2.2.getD p.2 0 / (p.1.1.2.getD p.2 []).getD p.2 0)
      encS encNat :=
    binary_div' hb ha
  have hrng : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ => List.range p.1.1.2.length)
      encS (encList encUnary) :=
    unary_range' ((length_list (encList encNat)).comp hL)
  have hv' : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ =>
        let colC := p.1.1.2.getD p.2 []
        let a := colC.getD p.2 0
        let b := p.1.2.2.getD p.2 0
        let q := b / a
        (List.range p.1.1.2.length).map fun r =>
          ((((p.1.2.2.getD r 0 : ℕ) : ℤ) - (q : ℤ) * ((colC.getD r 0 : ℕ) : ℤ)) %
            (p.1.1.1 : ℤ)).toNat)
      encS (encList encNat) := by
    refine mapWithInput hrng ?_
    have hvr : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ) × ℕ => q.1.1.2.2.getD q.2 0)
        (encPair encS encUnary) encNat :=
      listGetDWithInput (hv.comp (fst _ _)) (snd _ _) 0
    have hcr : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × (Bool × List ℕ)) × ℕ) × ℕ =>
          (q.1.1.1.2.getD q.1.2 []).getD q.2 0)
        (encPair encS encUnary) encNat :=
      listGetDWithInput (hcolC.comp (fst _ _)) (snd _ _) 0
    exact intBin_emodNat'
      (intBin_sub' (intBin_natCast.comp hvr)
        (intBin_mul' (intBin_natCast.comp (hq.comp (fst _ _))) (intBin_natCast.comp hcr)))
      (hD.comp (fst _ _))
  exact (hstop.ite' hst (hrem.ite' ((const false).prod hv) ((const true).prod hv'))).of_enc_eq
    fun p => by rw [reduceStep_eq]

theorem isPolyTime_hnfDecide {α : Type} {encIn : α ↪ List Bool}
    {n D : α → ℕ} {cols : α → List (List ℕ)} {target : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hD : ComputableInPolyTime D encIn encNat)
    (hcols : ComputableInPolyTime cols encIn (encList (encList encNat)))
    (htarget : ComputableInPolyTime target encIn (encList encNat)) :
    ComputableInPolyTime (fun x => hnfDecide (n x) (D x) (cols x) (target x)) encIn encBool := by
  have hL := isPolyTime_buildHNF hn hD hcols
  let Inv : α → List ℕ → Bool × List ℕ → Prop := fun x _ st =>
    st.2 = target x ∨ (st.2.length = (buildHNF (n x) (D x) (cols x)).length ∧ ∀ a ∈ st.2, a ≤ D x)
  have hspec := foldlWith_spec
    (par := fun x => (D x, buildHNF (n x) (D x) (cols x)))
    (list := fun x => List.range (n x))
    (init := fun x => (true, target x))
    (step := fun p st c => reduceStep p.1 p.2 st c)
    (hD.prod hL) (unary_range' hn) ((const true).prod htarget) isPolyTime_reduceStep Inv
    (fun _ => Or.inl rfl)
    (fun x _ st c _ hst => by
      dsimp only [Inv] at hst ⊢
      rw [reduceStep_eq]
      by_cases hcond :
          (!st.1 || D x == 0 || !decide (c < (buildHNF (n x) (D x) (cols x)).length)) = true
      · simp only [hcond, ↓reduceIte]
        exact hst
      · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
        split_ifs
        · exact hst
        · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_false_iff_not,
            not_lt, not_or, not_le] at hcond
          have hD_pos : 0 < D x := Nat.pos_of_ne_zero hcond.1.2
          refine Or.inr ⟨by simp, fun a ha => ?_⟩
          simp only [List.mem_map, List.mem_range] at ha
          obtain ⟨r, _, rfl⟩ := ha
          exact Int.toNat_le.2 (Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD_pos)).le)
    (size := fun x => 10 + 2 * ((encList encNat (target x)).length +
      (encList (encList encNat) (buildHNF (n x) (D x) (cols x))).length *
        (2 * (encNat (D x)).length + 1)))
    ((PolyBounded.const 10).add ((PolyBounded.const 2).mul
      (htarget.polyBounded_length.add (hL.polyBounded_length.mul
        (((PolyBounded.const 2).mul hD.polyBounded_length).add (PolyBounded.const 1))))))
    (fun x _ st _ hst => by
      have hb_le : ∀ b : Bool, (encBool b).length ≤ 1 := fun b => by cases b <;> simp
      have hv_le : (encList encNat st.2).length ≤
          (encList encNat (target x)).length +
            (encList (encList encNat) (buildHNF (n x) (D x) (cols x))).length *
              (2 * (encNat (D x)).length + 1) := by
        rcases hst with h | ⟨hlen, ha⟩
        · rw [h]; exact Nat.le_add_right _ _
        · refine (length_encList_le encNat st.2 (b := (encNat (D x)).length) ?_).trans ?_
          · intro a hmem
            rw [length_encNat_eq_size]
            exact (Nat.size_le_size (ha a hmem)).trans (by rw [← length_encNat_eq_size])
          · rw [hlen]
            have hll := SizedListEncoding.length_le (encA := encList encNat)
              (encL := encList (encList encNat)) (buildHNF (n x) (D x) (cols x))
            exact (Nat.mul_le_mul_right _ hll).trans (Nat.le_add_left _ _)
      rw [length_encPair]
      have := hb_le st.1
      omega)
  exact ((fst _ _).comp hspec.1).of_enc_eq fun x => by
    simp only [hnfDecide_eq, Function.comp_apply]

end CslibFrontier.Computability.PolyTime.LinearAlgebra
