module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Basic.Countable.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Range Concatenation in Small Space

This module proves a general streaming range-concatenation combinator
`computableInTimeAndSpace_rangeFlatMap`: given a length function `n : α → ℕ` and an indexed
bit-string emitter `g : ℕ × α → List Bool` both computable in small space, their concatenation
`a ↦ ((List.range (n a)).map fun i ↦ g (i, a)).flatten` is computable in
`Turing.MultiTapeTM.ComputableInTimeAndSpace` within space linear in the component workspaces plus
`Nat.log2 (n a) + 1` and `Nat.log2 (encA a).length + 1`, without materializing the full output on a
work tape.

It also provides the specialization `computableInTimeAndSpace_ofFn_bool` for streaming Boolean
vectors `a ↦ List.ofFn fun i : Fin (n a) ↦ b (i.val, a)`.

## Main definitions

* `CslibFrontier.Computability.InSpace.bitsToNat`: total little-endian bit-list decoder.

## Main results

* `CslibFrontier.Computability.InSpace.bitsToNat_bits`,
  `CslibFrontier.Computability.InSpace.bitsToNat_inSpace`: correctness and linear-space
  computability of `bitsToNat`.
* `CslibFrontier.Computability.InSpace.computableInTimeAndSpace_rangeFlatMap`: streaming
  concatenation `g (0, a) ++ ⋯ ++ g (n a - 1, a)` in small space.
* `CslibFrontier.Computability.InSpace.computableInTimeAndSpace_ofFn_bool`: streaming Boolean
  vector emission in small space.
-/

public section

namespace CslibFrontier.Computability.InSpace

open Turing MultiTapeTM ComputableInSpace Universal

/-- Decode a little-endian bit list into a natural number (total on all bit lists). -/
@[expose] def bitsToNat (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b ↦ 2 * acc + cond b 1 0) 0

private theorem foldl_bitsToNat_eq (l : List Bool) (acc : ℕ) :
    l.foldl (fun a b ↦ 2 * a + cond b 1 0) acc =
      acc * 2 ^ l.length + l.foldl (fun a b ↦ 2 * a + cond b 1 0) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ', Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * acc + cond b 1 0), ih (cond b 1 0)]
    ring

private theorem foldl_bitsToNat_lt (l : List Bool) :
    l.foldl (fun a b ↦ 2 * a + cond b 1 0) 0 < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons, foldl_bitsToNat_eq]
    simp only [List.length_cons, pow_succ']
    cases b
    · simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_true]; omega

theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases b <;> decide
    · have hnz : Nat.bit b n ≠ 0 := by
        cases b <;> simp [Nat.bit]
        omega
      rw [Nat.bits_append_bit n b (fun h ↦ by omega)]
      simp only [bitsToNat, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change 2 * bitsToNat n.bits + cond b 1 0 = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit]

/-- `bitsToNat` is computable in space linear in the input bit-list length. -/
theorem bitsToNat_inSpace :
    ComputableInSpace bitsToNat encBits encNat fun bs ↦ (encBits bs).length := by
  have hrev : ComputableInSpace (fun bs : List Bool ↦ bs.reverse) encBits (encList encBool)
      fun bs ↦ (encBits bs).length := by
    have hstep : ComputableInSpace (fun p : List Bool × Bool ↦ p.2 :: p.1)
        (encPair (encList encBool) encBool) (encList encBool)
        fun p ↦ (encPair (encList encBool) encBool p).length :=
      budget_cons (snd (encList encBool) encBool) (fst (encList encBool) encBool)
    have hfold_eq (bs : List Bool) :
        bs.foldl (fun acc b ↦ b :: acc) [] = bs.reverse := by
      simp
    have hstate (bs : List Bool) (i : ℕ) (_hi : i ≤ bs.length) :
        (encList encBool ((bs.take i).foldl (fun acc b ↦ b :: acc) [])).length ≤
          3 * bs.length := by
      rw [hfold_eq, length_encList_reverse]
      have h1 : (encList encBool (bs.take i)).length ≤ (bs.take i).length * (2 * 1 + 1) :=
        length_encList_le encBool (bs.take i) (fun _ _ ↦ le_rfl)
      have h2 := List.length_take_le i bs
      omega
    have hspace (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
        (encPair (encList encBool) encBool
          ((bs.take i).foldl (fun acc b ↦ b :: acc) [], bs[i])).length ≤
            8 * ((encBits bs).length + 1) := by
      have hs := hstate bs i hi.le
      enc_len
    have hfl := ComputableInSpace.foldl (encL := encBits)
      (budget_id (.refl _))
      (budget_const (Bs := fun bs : List Bool ↦ (encBits bs).length)
        (encB := encList encBool) ([] : List Bool))
      hstep hspace hstate
    exact (hfl.weaken (.of_le_linear 16 16 fun _ ↦ by simp only [encBits_apply]; omega)).of_enc_eq
      fun bs ↦ by rw [hfold_eq]
  have hstepN : ComputableInSpace (fun p : ℕ × Bool ↦ 2 * p.1 + cond p.2 1 0)
      (encPair encNat encBool) encNat fun p ↦ (encPair encNat encBool p).length := by
    have ha := fst encNat encBool
    have hb := snd encNat encBool
    have hadd := budget_ite hb (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
    exact (budget_natAdd (budget_natMul (budget_const (encB := encNat) 2) ha) hadd).of_enc_eq
      fun p ↦ by cases p.2 <;> rfl
  have hstateN (l : List Bool) (i : ℕ) (hi : i ≤ l.length) :
      (encNat ((l.take i).foldl (fun a b ↦ 2 * a + cond b 1 0) 0)).length ≤
        (encList encBool l).length := by
    have hlt := foldl_bitsToNat_lt (l.take i)
    rw [List.length_take_of_le hi] at hlt
    have hsz : ((l.take i).foldl (fun a b ↦ 2 * a + cond b 1 0) 0).size ≤ i :=
      Nat.size_le.mpr hlt
    have hll := length_le_length_encList encBool l
    rw [length_encNat_eq_size]
    omega
  have hspaceN (l : List Bool) (i : ℕ) (hi : i < l.length) :
      (encPair encNat encBool
        ((l.take i).foldl (fun a b ↦ 2 * a + cond b 1 0) 0, l[i])).length ≤
          4 * ((encList encBool l).length + 1) := by
    have hs := hstateN l i hi.le
    enc_len
  have hfoldN : ComputableInSpace
      (fun l : List Bool ↦ l.foldl (fun a b ↦ 2 * a + cond b 1 0) 0)
      (encList encBool) encNat fun l ↦ (encList encBool l).length :=
    (ComputableInSpace.foldl (encL := encList encBool) (budget_id (.refl _))
      (budget_const (Bs := fun l : List Bool ↦ (encList encBool l).length) (encB := encNat) 0)
      hstepN hspaceN hstateN).weaken
        (.of_le_linear 16 16 fun _ ↦ by omega)
  exact (budget_comp_linear hfoldN hrev).of_enc_eq fun _ ↦ rfl



/-! ### Universal-Machine Step Primitives in Linear Space -/

private theorem inSpace_of_inO {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {T S : α → ℕ} (h : ComputableInO f encA encB T S) :
    ComputableInSpace f encA encB S := by
  obtain ⟨c, hts, hlen⟩ := h
  exact ⟨_, c, hts, hlen⟩

private theorem cfgState_inSpace :
    ComputableInSpace SCfg.state eCfg eSym fun c ↦ (eCfg c).length :=
  inSpace_of_inO state_inO

private theorem cfgInputPos_inSpace :
    ComputableInSpace SCfg.inputPos eCfg encNat fun c ↦ (eCfg c).length := by
  have h1 : ComputableInSpace (fun c : SCfg ↦ (c.state, (c.inputPos, c.workTapes)))
      eCfg (encPair eSym (encPair encNat (encList eTape))) fun c ↦ (eCfg c).length :=
    (budget_id (.refl _)).of_enc_eq fun c ↦ by simp [eCfg_apply]
  have h2 := budget_comp_linear (ComputableInSpace.snd eSym (encPair encNat (encList eTape))) h1
  exact (budget_comp_linear (ComputableInSpace.fst encNat (encList eTape)) h2).of_enc_eq fun _ ↦ rfl

private theorem stepWith_fixed_inSpace (d : Desc) :
    ComputableInSpace (fun p : SCfg × Option ℕ ↦ stepWith d p.1 p.2)
      (encPair eCfg eSym) (encPair eCfg eSym) fun p ↦ (encPair eCfg eSym p).length := by
  have hstep : ComputableInSpace (fun c : WCtx ↦ stepWith c.desc c.cfg c.sym)
      eWCtx (encPair eCfg eSym) fun c ↦ (eWCtx c).length :=
    inSpace_of_inO stepWith_inO
  have harg : ComputableInSpace (fun p : SCfg × Option ℕ ↦ ((d, p.1), p.2))
      (encPair eCfg eSym) eWCtx fun p ↦ (encPair eCfg eSym p).length :=
    budget_prod (budget_prod (budget_const (encB := eDesc) d) (ComputableInSpace.fst eCfg eSym))
      (ComputableInSpace.snd eCfg eSym)
  exact (budget_comp_linear hstep harg).of_enc_eq fun _ ↦ rfl

private theorem eBitOption_inSpace :
    ComputableInSpace (fun rb : Option Bool ↦ rb.map eBit)
      (encOption encBool) eSym fun rb ↦ (encOption encBool rb).length :=
  inSpace_of_inO (ComputableInDegree.of_finite (encIn := encOption encBool) (encMid := eSym)
    (fun rb : Option Bool ↦ rb.map eBit)).inO_one

private theorem eBitSome_inSpace :
    ComputableInSpace (fun b : Bool ↦ some (eBit b))
      encBool eSym fun b ↦ (encBool b).length :=
  inSpace_of_inO (ComputableInDegree.of_finite (encIn := encBool) (encMid := eSym)
    (fun b : Bool ↦ some (eBit b))).inO_one

private theorem symIsSome_inSpace :
    ComputableInSpace (fun o : Option ℕ ↦ o.isSome) eSym encBool fun o ↦ (eSym o).length :=
  inSpace_of_inO (ComputableInDegree.isSome encUnary).inO_one

private theorem symToBit_inSpace :
    ComputableInSpace (fun o : Option ℕ ↦ o.elim false fun v ↦ decide (v ≠ 0))
      eSym encBool fun o ↦ (eSym o).length := by
  have hget : ComputableInSpace (fun o : Option ℕ ↦ o.getD 0) eSym encUnary
      fun o ↦ (eSym o).length :=
    inSpace_of_inO (ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one
  have hz : ComputableInSpace (fun n : ℕ ↦ decide (n = 0)) encUnary encBool
      fun n ↦ (encUnary n).length :=
    inSpace_of_inO ComputableInDegree.unary_isZero.inO_one
  have hnot := budget_ite (budget_comp_linear hz hget)
    (budget_const (encB := encBool) false) (budget_const (encB := encBool) true)
  exact (budget_ite symIsSome_inSpace hnot
    (budget_const (encB := encBool) false)).of_enc_eq fun o ↦ by
    cases o with
    | none => rfl
    | some v => cases v <;> rfl

private theorem symToBits_inSpace :
    ComputableInSpace (fun o : Option ℕ ↦ o.elim [] fun v ↦ [decide (v ≠ 0)])
      eSym encBits fun o ↦ (eSym o).length := by
  have h1 : ComputableInSpace (fun o : Option ℕ ↦ [o.elim false fun v ↦ decide (v ≠ 0)])
      eSym encBits fun o ↦ (eSym o).length :=
    symToBit_inSpace.of_enc_eq fun _ ↦ rfl
  exact (budget_ite symIsSome_inSpace h1 (budget_const (encB := encBits) [])).of_enc_eq fun o ↦ by
    cases o <;> rfl

/-! ### Streaming Range-Concatenation `QueryMachine` -/

private abbrev RangeState : Type := (ℕ × List Bool) × (ℕ × ℕ) × SCfg

private abbrev encRangeState : RangeState ↪ List Bool :=
  encPair (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)

private def rangeInit (dn : Desc) : RangeState :=
  ((0, []), (0, 0), init dn)

private def rangeQuery (st : RangeState) : ℕ :=
  let ((ph, _), (_, i), cfg) := st
  if ph = 0 then
    if cfg.inputPos = 0 then 0 else cfg.inputPos - 1
  else
    let frLen := (MultiTapeTM.frame (encNat i)).length
    if cfg.inputPos ≤ frLen then 0 else cfg.inputPos - 1 - frLen

private def rangeSym (st : RangeState) (rb : Option Bool) : Option ℕ :=
  let ((ph, _), (_, i), cfg) := st
  if ph = 0 then
    if cfg.inputPos = 0 then none else rb.map eBit
  else
    let fr := MultiTapeTM.frame (encNat i)
    if cfg.inputPos = 0 then none
    else if cfg.inputPos ≤ fr.length then some (eBit (fr.getD (cfg.inputPos - 1) false))
    else rb.map eBit

private def rangeNext (dn dg : Desc) (p : RangeState × Option Bool) : RangeState :=
  let (((ph, nBits), (nVal, i), cfg), rb) := p
  let sym := rangeSym ((ph, nBits), (nVal, i), cfg) rb
  if ph = 0 then
    let res := stepWith dn cfg sym
    let nBits' := nBits ++ res.2.elim [] fun v ↦ [decide (v ≠ 0)]
    if res.1.state.isNone then
      let nv := bitsToNat nBits'
      if 0 < nv then ((1, []), (nv, 0), init dg)
      else ((2, []), (0, 0), res.1)
    else
      ((0, nBits'), (0, 0), res.1)
  else if ph = 1 then
    let res := stepWith dg cfg sym
    if res.1.state.isNone then
      if i + 1 < nVal then ((1, []), (nVal, i + 1), init dg)
      else ((2, []), (nVal, i + 1), res.1)
    else
      ((1, []), (nVal, i), res.1)
  else
    ((ph, nBits), (nVal, i), cfg)

private def rangeEmit (dg : Desc) (p : RangeState × Option Bool) : List Bool :=
  let (((ph, nBits), (nVal, i), cfg), rb) := p
  if ph = 1 then
    let sym := rangeSym ((ph, nBits), (nVal, i), cfg) rb
    (stepWith dg cfg sym).2.elim [] fun v ↦ [decide (v ≠ 0)]
  else []

private def rangeHalted (st : RangeState) : Bool :=
  decide (st.1.1 = 2)

private def rangeStreamMachine (dn dg : Desc) : QueryMachine RangeState where
  init := rangeInit dn
  query := rangeQuery
  next := rangeNext dn dg
  emit := rangeEmit dg
  halted := rangeHalted
  finish _ := []

/-! ### Linear-Space Certificates for `rangeStreamMachine` -/

private theorem rangeQuery_inSpace :
    ComputableInSpace rangeQuery encRangeState encNat fun st ↦ (encRangeState st).length := by
  have h1 := ComputableInSpace.fst (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)
  have h2 := ComputableInSpace.snd (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)
  have hph := budget_comp_linear (ComputableInSpace.fst encNat encBits) h1
  have hi := budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (budget_comp_linear (ComputableInSpace.fst (encPair encNat encNat) eCfg) h2)
  have hcfg := budget_comp_linear (ComputableInSpace.snd (encPair encNat encNat) eCfg) h2
  have hpos := budget_comp_linear cfgInputPos_inSpace hcfg
  have hfr := budget_comp_linear (ComputableInSpace.frame encNat) hi
  have hfrLen := budget_comp_linear (inSpace_of_inO ComputableInO.lengthNat) hfr
  have hph0 := budget_natEq hph (budget_const 0)
  have hpos0 := budget_natEq hpos (budget_const 0)
  have hq0 := budget_ite hpos0 (budget_const 0) (budget_natPred hpos)
  have hgt := budget_natLt hfrLen hpos
  have hq1 := budget_ite hgt (budget_natSub (budget_natPred hpos) hfrLen) (budget_const 0)
  exact (budget_ite hph0 hq0 hq1).of_enc_eq fun st ↦ by
    rcases st with ⟨⟨ph, nBits⟩, ⟨nVal, i⟩, cfg⟩
    simp only [rangeQuery, decide_eq_true_eq]
    by_cases h1 : ph = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (MultiTapeTM.frame (encNat i)).length < cfg.inputPos
      · rw [ite_eq_right (show ¬cfg.inputPos ≤ (MultiTapeTM.frame (encNat i)).length by omega),
          ite_eq_left h2]
      · rw [ite_eq_left (show cfg.inputPos ≤ (MultiTapeTM.frame (encNat i)).length by omega),
          ite_eq_right h2]

private theorem rangeSym_inSpace :
    ComputableInSpace (fun p : RangeState × Option Bool ↦ rangeSym p.1 p.2)
      (encPair encRangeState (encOption encBool)) eSym
      fun p ↦ (encPair encRangeState (encOption encBool) p).length := by
  have hst := ComputableInSpace.fst encRangeState (encOption encBool)
  have hrb := ComputableInSpace.snd encRangeState (encOption encBool)
  have h1 := budget_comp_linear
    (ComputableInSpace.fst (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have h2 := budget_comp_linear
    (ComputableInSpace.snd (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have hph := budget_comp_linear (ComputableInSpace.fst encNat encBits) h1
  have hi := budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (budget_comp_linear (ComputableInSpace.fst (encPair encNat encNat) eCfg) h2)
  have hcfg := budget_comp_linear (ComputableInSpace.snd (encPair encNat encNat) eCfg) h2
  have hpos := budget_comp_linear cfgInputPos_inSpace hcfg
  have hfr := budget_comp_linear (ComputableInSpace.frame encNat) hi
  have hfrLen := budget_comp_linear (inSpace_of_inO ComputableInO.lengthNat) hfr
  have hrbSym := budget_comp_linear eBitOption_inSpace hrb
  have hfrBit := budget_comp_linear (bitsGetD false) (budget_prod hfr (budget_natPred hpos))
  have hfrSym := budget_comp_linear eBitSome_inSpace hfrBit
  have hnone : ComputableInSpace (fun _ : RangeState × Option Bool ↦ (none : Option ℕ))
      (encPair encRangeState (encOption encBool)) eSym
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_const (encB := eSym) none
  have hs0 := budget_ite (budget_natEq hpos (budget_const 0)) hnone hrbSym
  have hs1 := budget_ite (budget_natEq hpos (budget_const 0)) hnone
    (budget_ite (budget_natLt hfrLen hpos) hrbSym hfrSym)
  exact (budget_ite (budget_natEq hph (budget_const 0)) hs0 hs1).of_enc_eq fun p ↦ by
    rcases p with ⟨⟨⟨ph, nBits⟩, ⟨nVal, i⟩, cfg⟩, rb⟩
    simp only [rangeSym, decide_eq_true_eq]
    by_cases h1 : ph = 0
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : cfg.inputPos = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (MultiTapeTM.frame (encNat i)).length < cfg.inputPos
        · rw [ite_eq_right (show ¬cfg.inputPos ≤ (MultiTapeTM.frame (encNat i)).length by omega),
            ite_eq_left h3]
        · rw [ite_eq_left (show cfg.inputPos ≤ (MultiTapeTM.frame (encNat i)).length by omega),
            ite_eq_right h3]

private theorem rangeNext_inSpace (dn dg : Desc) :
    ComputableInSpace (rangeNext dn dg)
      (encPair encRangeState (encOption encBool)) encRangeState
      fun p ↦ (encPair encRangeState (encOption encBool) p).length := by
  have hst := ComputableInSpace.fst encRangeState (encOption encBool)
  have h1 := budget_comp_linear
    (ComputableInSpace.fst (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have h2 := budget_comp_linear
    (ComputableInSpace.snd (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have hph := budget_comp_linear (ComputableInSpace.fst encNat encBits) h1
  have hnb := budget_comp_linear (ComputableInSpace.snd encNat encBits) h1
  have hni := budget_comp_linear (ComputableInSpace.fst (encPair encNat encNat) eCfg) h2
  have hnv := budget_comp_linear (ComputableInSpace.fst encNat encNat) hni
  have hi := budget_comp_linear (ComputableInSpace.snd encNat encNat) hni
  have hcfg := budget_comp_linear (ComputableInSpace.snd (encPair encNat encNat) eCfg) h2
  have hsym := rangeSym_inSpace
  have hresN := budget_comp_linear (stepWith_fixed_inSpace dn) (budget_prod hcfg hsym)
  have hcfgN := budget_comp_linear (ComputableInSpace.fst eCfg eSym) hresN
  have houtN := budget_comp_linear (ComputableInSpace.snd eCfg eSym) hresN
  have hbitsN := budget_comp_linear symToBits_inSpace houtN
  have hnb' : ComputableInSpace
      (fun p : RangeState × Option Bool ↦
        p.1.1.2 ++ (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).2.elim [] fun v ↦ [decide (v ≠ 0)])
      (encPair encRangeState (encOption encBool)) encBits
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    ((hnb.append hbitsN fun _ ↦ rfl).weaken ⟨2, fun _ ↦ by dsimp only; omega⟩).of_enc_eq
      fun _ ↦ rfl
  have hhaltN := budget_ite (budget_comp_linear symIsSome_inSpace
    (budget_comp_linear cfgState_inSpace hcfgN))
    (budget_const (encB := encBool) false) (budget_const (encB := encBool) true)
  have hnv' := budget_comp_linear bitsToNat_inSpace hnb'
  have hinitG : ComputableInSpace (fun _ : RangeState × Option Bool ↦ init dg)
      (encPair encRangeState (encOption encBool)) eCfg
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_const (encB := eCfg) (init dg)
  have hnil : ComputableInSpace (fun _ : RangeState × Option Bool ↦ ([] : List Bool))
      (encPair encRangeState (encOption encBool)) encBits
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_const (encB := encBits) []
  have hbr0_done : ComputableInSpace
      (fun p : RangeState × Option Bool ↦
        if decide (0 < bitsToNat (p.1.1.2 ++
            (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).2.elim [] fun v ↦ [decide (v ≠ 0)])) then
          ((1, []), (bitsToNat (p.1.1.2 ++
            (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).2.elim [] fun v ↦ [decide (v ≠ 0)]), 0),
            init dg)
        else
          ((2, []), (0, 0), (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).1))
      (encPair encRangeState (encOption encBool)) encRangeState
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_ite (budget_natLt (budget_const 0) hnv')
      (budget_prod (budget_prod (budget_const 1) hnil)
        (budget_prod (budget_prod hnv' (budget_const 0)) hinitG))
      (budget_prod (budget_prod (budget_const 2) hnil)
        (budget_prod (budget_prod (budget_const 0) (budget_const 0)) hcfgN))
  have hbr0_cont : ComputableInSpace
      (fun p : RangeState × Option Bool ↦
        ((0, p.1.1.2 ++
            (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).2.elim [] fun v ↦ [decide (v ≠ 0)]),
          (0, 0), (stepWith dn p.1.2.2 (rangeSym p.1 p.2)).1))
      (encPair encRangeState (encOption encBool)) encRangeState
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_prod (budget_prod (budget_const 0) hnb')
      (budget_prod (budget_prod (budget_const 0) (budget_const 0)) hcfgN)
  have hbr0 := budget_ite hhaltN hbr0_done hbr0_cont
  have hresG := budget_comp_linear (stepWith_fixed_inSpace dg) (budget_prod hcfg hsym)
  have hcfgG := budget_comp_linear (ComputableInSpace.fst eCfg eSym) hresG
  have hhaltG := budget_ite (budget_comp_linear symIsSome_inSpace
    (budget_comp_linear cfgState_inSpace hcfgG))
    (budget_const (encB := encBool) false) (budget_const (encB := encBool) true)
  have hi1 := budget_natSucc hi
  have hbr1_done : ComputableInSpace
      (fun p : RangeState × Option Bool ↦
        if decide (p.1.2.1.2 + 1 < p.1.2.1.1) then
          ((1, []), (p.1.2.1.1, p.1.2.1.2 + 1), init dg)
        else
          ((2, []), (p.1.2.1.1, p.1.2.1.2 + 1), (stepWith dg p.1.2.2 (rangeSym p.1 p.2)).1))
      (encPair encRangeState (encOption encBool)) encRangeState
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_ite (budget_natLt hi1 hnv)
      (budget_prod (budget_prod (budget_const 1) hnil)
        (budget_prod (budget_prod hnv hi1) hinitG))
      (budget_prod (budget_prod (budget_const 2) hnil)
        (budget_prod (budget_prod hnv hi1) hcfgG))
  have hbr1_cont : ComputableInSpace
      (fun p : RangeState × Option Bool ↦
        ((1, []), (p.1.2.1.1, p.1.2.1.2), (stepWith dg p.1.2.2 (rangeSym p.1 p.2)).1))
      (encPair encRangeState (encOption encBool)) encRangeState
      fun p ↦ (encPair encRangeState (encOption encBool) p).length :=
    budget_prod (budget_prod (budget_const 1) hnil)
      (budget_prod (budget_prod hnv hi) hcfgG)
  have hbr1 := budget_ite hhaltG hbr1_done hbr1_cont
  exact (budget_ite (budget_natEq hph (budget_const 0)) hbr0
    (budget_ite (budget_natEq hph (budget_const 1)) hbr1 hst)).of_enc_eq fun p ↦ by
      rcases p with ⟨⟨⟨ph, nBits⟩, ⟨nVal, i⟩, cfg⟩, rb⟩
      dsimp only [rangeNext]
      by_cases h0 : ph = 0
      · subst h0
        simp only [↓reduceIte, decide_true]
        cases hst0 : (stepWith dn cfg (rangeSym ((0, nBits), (nVal, i), cfg) rb)).1.state with
        | none =>
          simp only [Option.isNone_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq]
        | some _ =>
          simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      · by_cases h1 : ph = 1
        · subst h1
          simp only [show ¬(1 = 0) by decide, ↓reduceIte, decide_false, decide_true,
            Bool.false_eq_true]
          cases hst1 : (stepWith dg cfg (rangeSym ((1, nBits), (nVal, i), cfg) rb)).1.state with
          | none =>
            simp only [Option.isNone_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq]
          | some _ =>
            simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
        · simp only [h0, h1, ↓reduceIte, decide_false, Bool.false_eq_true]

private theorem rangeEmit_inSpace (dg : Desc) :
    ComputableInSpace (rangeEmit dg)
      (encPair encRangeState (encOption encBool)) encBits
      fun p ↦ (encPair encRangeState (encOption encBool) p).length := by
  have hst := ComputableInSpace.fst encRangeState (encOption encBool)
  have h1 := budget_comp_linear
    (ComputableInSpace.fst (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have h2 := budget_comp_linear
    (ComputableInSpace.snd (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)) hst
  have hph := budget_comp_linear (ComputableInSpace.fst encNat encBits) h1
  have hcfg := budget_comp_linear (ComputableInSpace.snd (encPair encNat encNat) eCfg) h2
  have hresG := budget_comp_linear (stepWith_fixed_inSpace dg) (budget_prod hcfg rangeSym_inSpace)
  have houtG := budget_comp_linear (ComputableInSpace.snd eCfg eSym) hresG
  have hbitsG := budget_comp_linear symToBits_inSpace houtG
  exact (budget_ite (budget_natEq hph (budget_const 1)) hbitsG
    (budget_const (encB := encBits) [])).of_enc_eq fun p ↦ by
      rcases p with ⟨⟨⟨ph, nBits⟩, ⟨nVal, i⟩, cfg⟩, rb⟩
      simp only [rangeEmit, decide_eq_true_eq]

private theorem rangeHalted_inSpace :
    ComputableInSpace rangeHalted encRangeState encBool fun st ↦ (encRangeState st).length := by
  have h1 := ComputableInSpace.fst (encPair encNat encBits) (encPair (encPair encNat encNat) eCfg)
  have hph := budget_comp_linear (ComputableInSpace.fst encNat encBits) h1
  exact (budget_natEq hph (budget_const 2)).of_enc_eq fun _ ↦ rfl

private theorem rangeFinish_inSpace :
    ComputableInSpace (fun _ : RangeState ↦ ([] : List Bool)) encRangeState encBits
      fun st ↦ (encRangeState st).length :=
  budget_const (encB := encBits) []

/-! ### Correctness of `rangeStreamMachine` -/

private theorem inputSymbol_map_eBit (w : List Bool) (p : ℕ) :
    inputSymbol (w.map eBit) p =
      if p = 0 then none else (w[p - 1]?).map eBit := by
  unfold inputSymbol
  split_ifs with hp
  · rfl
  · rw [List.head?_drop, List.getElem?_map]

private theorem inputSymbol_pair_eBit (i : ℕ) (w : List Bool) (p : ℕ) :
    inputSymbol ((MultiTapeTM.frame (encNat i) ++ w).map eBit) p =
      let fr := MultiTapeTM.frame (encNat i)
      if p = 0 then none
      else if p ≤ fr.length then some (eBit (fr.getD (p - 1) false))
      else (w[p - 1 - fr.length]?).map eBit := by
  rw [inputSymbol_map_eBit]
  set fr := MultiTapeTM.frame (encNat i)
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    by_cases hle : p ≤ fr.length
    · simp only [hle, ↓reduceIte]
      have hlt : p - 1 < fr.length := by omega
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.map_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    · simp only [hle, ↓reduceIte]
      rw [List.getElem?_append_right (by omega)]

private theorem eBit_ne_zero_eq (b : Bool) : decide (eBit b ≠ 0) = b := by
  cases b <;> rfl

private theorem map_decide_ne_zero_map_eBit (l : List Bool) :
    (l.map eBit).map (fun v ↦ decide (v ≠ 0)) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, eBit_ne_zero_eq, ih]

private def emitFromRange (dn dg : Desc) (w : List Bool) (st : RangeState) (t : ℕ) : List Bool :=
  let M := rangeStreamMachine dn dg
  ((List.range t).map fun j ↦
    if M.halted (M.runFrom w st j) then []
    else M.emit (M.runFrom w st j, M.read w (M.runFrom w st j))).flatten

private theorem emitFromRange_add (dn dg : Desc) (w : List Bool) (st : RangeState) (t₁ t₂ : ℕ) :
    emitFromRange dn dg w st (t₁ + t₂) =
      emitFromRange dn dg w st t₁ ++
        emitFromRange dn dg w ((rangeStreamMachine dn dg).runFrom w st t₁) t₂ := by
  unfold emitFromRange
  dsimp only
  rw [List.range_add, List.map_append, List.flatten_append, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, QueryMachine.runFrom_add]

private theorem emitFromRange_one (dn dg : Desc) (w : List Bool) (st : RangeState)
    (hnh : (rangeStreamMachine dn dg).halted st = false) :
    emitFromRange dn dg w st 1 =
      (rangeStreamMachine dn dg).emit (st, (rangeStreamMachine dn dg).read w st) := by
  simp [emitFromRange, hnh]

private structure RangeRun (dn dg : Desc) (w : List Bool) (B : ℕ)
    (s₀ s₁ : RangeState) (out : List Bool) where
  steps : ℕ
  run_eq : (rangeStreamMachine dn dg).runFrom w s₀ steps = s₁
  pre_not_halted : ∀ j < steps,
    (rangeStreamMachine dn dg).halted ((rangeStreamMachine dn dg).runFrom w s₀ j) = false
  emit_eq : emitFromRange dn dg w s₀ steps = out
  bounded : ∀ j ≤ steps, (encRangeState ((rangeStreamMachine dn dg).runFrom w s₀ j)).length ≤ B

private def RangeRun.refl {dn dg w B s} (hb : (encRangeState s).length ≤ B) :
    RangeRun dn dg w B s s [] where
  steps := 0
  run_eq := rfl
  pre_not_halted := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  emit_eq := rfl
  bounded := fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact hb

private def RangeRun.step {dn dg w B s₀ s₁ out}
    (hnh : (rangeStreamMachine dn dg).halted s₀ = false)
    (hnext : (rangeStreamMachine dn dg).next (s₀, (rangeStreamMachine dn dg).read w s₀) = s₁)
    (hemit : (rangeStreamMachine dn dg).emit (s₀, (rangeStreamMachine dn dg).read w s₀) = out)
    (hb0 : (encRangeState s₀).length ≤ B) (hb1 : (encRangeState s₁).length ≤ B) :
    RangeRun dn dg w B s₀ s₁ out where
  steps := 1
  run_eq := by simp [QueryMachine.runFrom, QueryMachine.step, hnh, hnext]
  pre_not_halted := fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact hnh
  emit_eq := by rw [emitFromRange_one dn dg w s₀ hnh, hemit]
  bounded := fun j hj ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hb0
    · simpa [QueryMachine.runFrom, QueryMachine.step, hnh, hnext] using hb1

private def RangeRun.trans {dn dg w B s₀ s₁ s₂ out₁ out₂}
    (r₁ : RangeRun dn dg w B s₀ s₁ out₁) (r₂ : RangeRun dn dg w B s₁ s₂ out₂) :
    RangeRun dn dg w B s₀ s₂ (out₁ ++ out₂) where
  steps := r₁.steps + r₂.steps
  run_eq := by rw [QueryMachine.runFrom_add, r₁.run_eq, r₂.run_eq]
  pre_not_halted := fun j hj ↦ by
    by_cases h1 : j < r₁.steps
    · exact r₁.pre_not_halted j h1
    · have hj' : j = r₁.steps + (j - r₁.steps) := by omega
      rw [hj', QueryMachine.runFrom_add, r₁.run_eq]
      exact r₂.pre_not_halted (j - r₁.steps) (by omega)
  emit_eq := by rw [emitFromRange_add, r₁.run_eq, r₁.emit_eq, r₂.emit_eq]
  bounded := fun j hj ↦ by
    by_cases h1 : j ≤ r₁.steps
    · exact r₁.bounded j h1
    · have hj' : j = r₁.steps + (j - r₁.steps) := by omega
      rw [hj', QueryMachine.runFrom_add, r₁.run_eq]
      exact r₂.bounded (j - r₁.steps) (by omega)

private def RangeRun.of_out {dn dg w B s₀ s₁ out₁ out₂}
    (r : RangeRun dn dg w B s₀ s₁ out₁) (heq : out₁ = out₂) :
    RangeRun dn dg w B s₀ s₁ out₂ :=
  heq ▸ r

private theorem encRangeState_length_le (ph : ℕ) (nBits : List Bool) (nVal i : ℕ) (cfg : SCfg)
    (hph : ph ≤ 2) :
    (encRangeState ((ph, nBits), (nVal, i), cfg)).length ≤
      4 * nBits.length + 4 * (encNat nVal).length + 2 * (encNat i).length +
        (eCfg cfg).length + 32 := by
  have eph : (encNat ph).length ≤ 2 := (length_encNat_mono hph).trans (by decide)
  enc_len [encRangeState]

private def phase0RangeRun (dn dg : Desc) (w : List Bool) (nv u B : ℕ)
    (hu_pos : 0 < u)
    (hhalt : ∀ r, (run dn (w.map eBit) r).state = none ↔ u ≤ r)
    (hout : (simulate dn (w.map eBit) u).1 = (encNat nv).map eBit)
    (hB : 4 * (encNat nv).length + 4 * (encNat nv).length + 2 * (encNat 0).length +
      max (cfgSpace dn (w.map eBit) u) (eCfg (init dg)).length + 32 ≤ B) :
    RangeRun dn dg w B (rangeInit dn)
      (if 0 < nv then ((1, []), (nv, 0), init dg) else ((2, []), (0, 0), run dn (w.map eBit) u))
      [] := by
  set x := w.map eBit
  let prefBits (k : ℕ) : List Bool :=
    (((List.range k).map fun j ↦ (step dn x (run dn x j)).2.toList).flatten).map
      fun v ↦ decide (v ≠ 0)
  have hpref_len (k : ℕ) (hk : k ≤ u) : (prefBits k).length ≤ (encNat nv).length := by
    have hsub : ((List.range k).map fun j ↦ (step dn x (run dn x j)).2.toList).flatten.length ≤
        ((List.range u).map fun j ↦ (step dn x (run dn x j)).2.toList).flatten.length := by
      rw [show u = k + (u - k) by omega, List.range_add, List.map_append, List.flatten_append,
        List.length_append]
      exact Nat.le_add_right _ _
    have htot : ((List.range u).map fun j ↦ (step dn x (run dn x j)).2.toList).flatten.length =
        (encNat nv).length := by
      have := congrArg Prod.fst (simulate_eq dn x u)
      dsimp only at this
      rw [← this, hout, List.length_map]
    simp only [prefBits, List.length_map]
    omega
  have hpref_u : prefBits u = encNat nv := by
    have h1 := congrArg Prod.fst (simulate_eq dn x u)
    dsimp only at h1
    simp only [prefBits, ← h1, hout, map_decide_ne_zero_map_eBit]
  have hpref_step (j : ℕ) :
      prefBits j ++ (step dn x (run dn x j)).2.elim [] (fun v ↦ [decide (v ≠ 0)]) =
        prefBits (j + 1) := by
    simp only [prefBits, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.map_append]
    congr 1
    cases (step dn x (run dn x j)).2 <;> rfl
  have hsym_eq (j : ℕ) :
      rangeSym ((0, prefBits j), (0, 0), run dn x j)
        ((rangeStreamMachine dn dg).read w ((0, prefBits j), (0, 0), run dn x j)) =
      inputSymbol x (run dn x j).inputPos := by
    simp only [rangeSym, rangeStreamMachine, QueryMachine.read, rangeQuery, ↓reduceIte,
      inputSymbol_map_eBit, x]
    split_ifs <;> rfl
  have hbound_mid (k : ℕ) (hk : k ≤ u) :
      (encRangeState ((0, prefBits k), (0, 0), run dn x k)).length ≤ B := by
    have h1 := encRangeState_length_le 0 (prefBits k) 0 0 (run dn x k) (by decide)
    have h2 := hpref_len k hk
    have h3 : (eCfg (run dn x k)).length ≤ cfgSpace dn x u := length_eCfg_le_cfgSpace dn x hk
    have h0 : (encNat 0).length ≤ (encNat nv).length := length_encNat_mono (Nat.zero_le nv)
    have hm : cfgSpace dn x u ≤ max (cfgSpace dn x u) (eCfg (init dg)).length := le_max_left _ _
    omega
  have hmid : ∀ k ≤ u - 1,
      RangeRun dn dg w B (rangeInit dn) ((0, prefBits k), (0, 0), run dn x k) [] := by
    intro k hk
    induction k with
    | zero =>
      exact RangeRun.refl (hbound_mid 0 (Nat.zero_le u))
    | succ k ih =>
      have hne : (run dn x (k + 1)).state ≠ none := by
        intro h
        have := (hhalt (k + 1)).mp h
        omega
      have hisNone : (run dn x (k + 1)).state.isNone = false :=
        Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr hne)
      have hstep_eq : stepWith dn (run dn x k) (inputSymbol x (run dn x k).inputPos) =
          step dn x (run dn x k) := (step_eq_stepWith dn x (run dn x k)).symm
      have hrun_succ : (step dn x (run dn x k)).1 = run dn x (k + 1) := (run_succ dn x k).symm
      have hs : RangeRun dn dg w B ((0, prefBits k), (0, 0), run dn x k)
          ((0, prefBits (k + 1)), (0, 0), run dn x (k + 1)) [] :=
        RangeRun.step rfl
          (by
            change rangeNext dn dg (((0, prefBits k), (0, 0), run dn x k),
              (rangeStreamMachine dn dg).read w ((0, prefBits k), (0, 0), run dn x k)) = _
            simp only [rangeNext, ↓reduceIte, hsym_eq k, hstep_eq, hrun_succ, hisNone,
              Bool.false_eq_true, hpref_step k])
          (by simp [rangeStreamMachine, rangeEmit])
          (hbound_mid k (by omega)) (hbound_mid (k + 1) (by omega))
      exact ((ih (by omega)).trans hs).of_out rfl
  have hlast_isNone : (run dn x u).state.isNone = true :=
    Option.isNone_iff_eq_none.mpr ((hhalt u).mpr le_rfl)
  have hstep_last : stepWith dn (run dn x (u - 1)) (inputSymbol x (run dn x (u - 1)).inputPos) =
      step dn x (run dn x (u - 1)) := (step_eq_stepWith dn x (run dn x (u - 1))).symm
  have hrun_last : (step dn x (run dn x (u - 1))).1 = run dn x u := by
    rw [show u = (u - 1) + 1 by omega, run_succ]
    simp
  have hpref_last : prefBits (u - 1) ++
      (step dn x (run dn x (u - 1))).2.elim [] (fun v ↦ [decide (v ≠ 0)]) = encNat nv := by
    rw [hpref_step (u - 1), show u - 1 + 1 = u by omega, hpref_u]
  have hbits_nv : bitsToNat (encNat nv) = nv := bitsToNat_bits nv
  have hbound_end :
      (encRangeState (if 0 < nv then ((1, []), (nv, 0), init dg)
        else ((2, []), (0, 0), run dn x u))).length ≤ B := by
    split_ifs
    · have h1 := encRangeState_length_le 1 [] nv 0 (init dg) (by decide)
      have hm : (eCfg (init dg)).length ≤ max (cfgSpace dn x u) (eCfg (init dg)).length :=
        le_max_right _ _
      simp only [List.length_nil] at h1; omega
    · have h1 := encRangeState_length_le 2 [] 0 0 (run dn x u) (by decide)
      have h3 : (eCfg (run dn x u)).length ≤ cfgSpace dn x u := length_eCfg_le_cfgSpace dn x le_rfl
      have h0 : (encNat 0).length ≤ (encNat nv).length := length_encNat_mono (Nat.zero_le nv)
      have hm : cfgSpace dn x u ≤ max (cfgSpace dn x u) (eCfg (init dg)).length := le_max_left _ _
      simp only [List.length_nil] at h1; omega
  have rfin : RangeRun dn dg w B ((0, prefBits (u - 1)), (0, 0), run dn x (u - 1))
      (if 0 < nv then ((1, []), (nv, 0), init dg) else ((2, []), (0, 0), run dn x u)) [] :=
    RangeRun.step rfl
      (by
        change rangeNext dn dg (((0, prefBits (u - 1)), (0, 0), run dn x (u - 1)),
          (rangeStreamMachine dn dg).read w ((0, prefBits (u - 1)), (0, 0), run dn x (u - 1))) = _
        simp only [rangeNext, ↓reduceIte, hsym_eq (u - 1), hstep_last, hrun_last, hlast_isNone,
          hpref_last, hbits_nv])
      (by simp [rangeStreamMachine, rangeEmit])
      (hbound_mid (u - 1) (by omega)) hbound_end
  exact ((hmid (u - 1) le_rfl).trans rfin).of_out rfl

private def phase1IterRun (dn dg : Desc) (w : List Bool) (nv i u B : ℕ) (out : List Bool)
    (_hi : i < nv) (hu_pos : 0 < u)
    (hhalt : ∀ r, (run dg ((MultiTapeTM.frame (encNat i) ++ w).map eBit) r).state = none ↔ u ≤ r)
    (hout : (simulate dg ((MultiTapeTM.frame (encNat i) ++ w).map eBit) u).1 = out.map eBit)
    (hB : 4 * (encNat nv).length + 2 * (encNat (i + 1)).length +
      max (cfgSpace dg ((MultiTapeTM.frame (encNat i) ++ w).map eBit) u)
        (eCfg (init dg)).length + 32 ≤ B) :
    RangeRun dn dg w B ((1, []), (nv, i), init dg)
      (if i + 1 < nv then ((1, []), (nv, i + 1), init dg)
       else ((2, []), (nv, i + 1), run dg ((MultiTapeTM.frame (encNat i) ++ w).map eBit) u))
      out := by
  set y := (MultiTapeTM.frame (encNat i) ++ w).map eBit
  let emitPref (k : ℕ) : List Bool :=
    (((List.range k).map fun j ↦ (step dg y (run dg y j)).2.toList).flatten).map
      fun v ↦ decide (v ≠ 0)
  have hemit_u : emitPref u = out := by
    have h1 := congrArg Prod.fst (simulate_eq dg y u)
    dsimp only at h1
    simp only [emitPref, ← h1, hout, map_decide_ne_zero_map_eBit]
  have hemit_step (j : ℕ) :
      emitPref j ++ (step dg y (run dg y j)).2.elim [] (fun v ↦ [decide (v ≠ 0)]) =
        emitPref (j + 1) := by
    simp only [emitPref, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.map_append]
    congr 1
    cases (step dg y (run dg y j)).2 <;> rfl
  have hsym_eq (j : ℕ) :
      rangeSym ((1, []), (nv, i), run dg y j)
        ((rangeStreamMachine dn dg).read w ((1, []), (nv, i), run dg y j)) =
      inputSymbol y (run dg y j).inputPos := by
    simp only [rangeSym, rangeStreamMachine, QueryMachine.read, rangeQuery, Nat.one_ne_zero,
      ↓reduceIte, inputSymbol_pair_eBit, y]
    split_ifs <;> rfl
  have hi_le : (encNat i).length ≤ (encNat (i + 1)).length := length_encNat_mono (Nat.le_succ i)
  have hbound_mid (k : ℕ) (hk : k ≤ u) :
      (encRangeState ((1, []), (nv, i), run dg y k)).length ≤ B := by
    have h1 := encRangeState_length_le 1 [] nv i (run dg y k) (by decide)
    have h3 : (eCfg (run dg y k)).length ≤ cfgSpace dg y u := length_eCfg_le_cfgSpace dg y hk
    have hm : cfgSpace dg y u ≤ max (cfgSpace dg y u) (eCfg (init dg)).length := le_max_left _ _
    simp only [List.length_nil] at h1; omega
  have hmid : ∀ k ≤ u - 1,
      RangeRun dn dg w B ((1, []), (nv, i), init dg) ((1, []), (nv, i), run dg y k)
        (emitPref k) := by
    intro k hk
    induction k with
    | zero =>
      exact RangeRun.refl (hbound_mid 0 (Nat.zero_le u))
    | succ k ih =>
      have hne : (run dg y (k + 1)).state ≠ none := by
        intro h
        have := (hhalt (k + 1)).mp h
        omega
      have hisNone : (run dg y (k + 1)).state.isNone = false :=
        Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr hne)
      have hstep_eq : stepWith dg (run dg y k) (inputSymbol y (run dg y k).inputPos) =
          step dg y (run dg y k) := (step_eq_stepWith dg y (run dg y k)).symm
      have hrun_succ : (step dg y (run dg y k)).1 = run dg y (k + 1) := (run_succ dg y k).symm
      have hs : RangeRun dn dg w B ((1, []), (nv, i), run dg y k)
          ((1, []), (nv, i), run dg y (k + 1))
          ((step dg y (run dg y k)).2.elim [] fun v ↦ [decide (v ≠ 0)]) :=
        RangeRun.step rfl
          (by
            change rangeNext dn dg (((1, []), (nv, i), run dg y k),
              (rangeStreamMachine dn dg).read w ((1, []), (nv, i), run dg y k)) = _
            simp only [rangeNext, Nat.one_ne_zero, ↓reduceIte, hsym_eq k, hstep_eq, hrun_succ,
              hisNone, Bool.false_eq_true])
          (by
            change rangeEmit dg (((1, []), (nv, i), run dg y k),
              (rangeStreamMachine dn dg).read w ((1, []), (nv, i), run dg y k)) = _
            simp only [rangeEmit, ↓reduceIte, hsym_eq k, hstep_eq])
          (hbound_mid k (by omega)) (hbound_mid (k + 1) (by omega))
      exact ((ih (by omega)).trans hs).of_out (hemit_step k)
  have hlast_isNone : (run dg y u).state.isNone = true :=
    Option.isNone_iff_eq_none.mpr ((hhalt u).mpr le_rfl)
  have hstep_last : stepWith dg (run dg y (u - 1)) (inputSymbol y (run dg y (u - 1)).inputPos) =
      step dg y (run dg y (u - 1)) := (step_eq_stepWith dg y (run dg y (u - 1))).symm
  have hrun_last : (step dg y (run dg y (u - 1))).1 = run dg y u := by
    rw [show u = (u - 1) + 1 by omega, run_succ]
    simp
  have hbound_end :
      (encRangeState (if i + 1 < nv then ((1, []), (nv, i + 1), init dg)
        else ((2, []), (nv, i + 1), run dg y u))).length ≤ B := by
    split_ifs
    · have h1 := encRangeState_length_le 1 [] nv (i + 1) (init dg) (by decide)
      have hm : (eCfg (init dg)).length ≤ max (cfgSpace dg y u) (eCfg (init dg)).length :=
        le_max_right _ _
      simp only [List.length_nil] at h1; omega
    · have h1 := encRangeState_length_le 2 [] nv (i + 1) (run dg y u) (by decide)
      have h3 : (eCfg (run dg y u)).length ≤ cfgSpace dg y u := length_eCfg_le_cfgSpace dg y le_rfl
      have hm : cfgSpace dg y u ≤ max (cfgSpace dg y u) (eCfg (init dg)).length := le_max_left _ _
      simp only [List.length_nil] at h1; omega
  have rfin : RangeRun dn dg w B ((1, []), (nv, i), run dg y (u - 1))
      (if i + 1 < nv then ((1, []), (nv, i + 1), init dg)
       else ((2, []), (nv, i + 1), run dg y u))
      ((step dg y (run dg y (u - 1))).2.elim [] fun v ↦ [decide (v ≠ 0)]) :=
    RangeRun.step rfl
      (by
        change rangeNext dn dg (((1, []), (nv, i), run dg y (u - 1)),
          (rangeStreamMachine dn dg).read w ((1, []), (nv, i), run dg y (u - 1))) = _
        simp only [rangeNext, Nat.one_ne_zero, ↓reduceIte, hsym_eq (u - 1), hstep_last, hrun_last,
          hlast_isNone])
      (by
        change rangeEmit dg (((1, []), (nv, i), run dg y (u - 1)),
          (rangeStreamMachine dn dg).read w ((1, []), (nv, i), run dg y (u - 1))) = _
        simp only [rangeEmit, ↓reduceIte, hsym_eq (u - 1), hstep_last])
      (hbound_mid (u - 1) (by omega)) hbound_end
  exact ((hmid (u - 1) le_rfl).trans rfin).of_out (by
    rw [hemit_step (u - 1), show u - 1 + 1 = u by omega, hemit_u])

private theorem length_encNat_add_one_le_log2 (m : ℕ) :
    (encNat (m + 1)).length ≤ Nat.log2 m + 2 := by
  rw [length_encNat_eq_size, Nat.log2_eq_size_sub_one]
  have hlt : m + 1 < 2 ^ (m.size + 1) := by
    have := Nat.lt_size_self m
    rw [pow_succ']; omega
  have hsz := Nat.size_le.mpr hlt
  omega

/-- **Streaming range concatenation in small space**: if `n : α → ℕ` and
`g : ℕ × α → List Bool` are computable within space `sn` and `sg`, and `S : α → ℕ` dominates
`sn a`, `sg (i, a)` for all `i < n a`, `log₂ (n a + 1)`, `log₂ (|encA a| + 1)`, and `1`, then
`a ↦ ((List.range (n a)).map fun i ↦ g (i, a)).flatten` is computable in space `O(S a)` without
materializing the full concatenated output in workspace. -/
theorem computableInTimeAndSpace_rangeFlatMap {α : Type} {encA : α ↪ List Bool}
    {n : α → ℕ} {g : ℕ × α → List Bool} {tn sn : α → ℕ} {tg sg : ℕ × α → ℕ} {S : α → ℕ}
    (hn : ComputableInTimeAndSpace n encA encNat tn sn)
    (hg : ComputableInTimeAndSpace g (encPair encNat encA) encBits tg sg)
    (hSn : ∀ a, sn a ≤ S a)
    (hSg : ∀ a i, i < n a → sg (i, a) ≤ S a)
    (hSlogN : ∀ a, Nat.log2 (n a) ≤ S a)
    (hSlogA : ∀ a, Nat.log2 (encA a).length ≤ S a)
    (hSpos : ∀ a, 1 ≤ S a) :
    ∃ t c, ComputableInTimeAndSpace
      (fun a ↦ ((List.range (n a)).map fun i ↦ g (i, a)).flatten)
      encA encBits t fun a ↦ c * S a := by
  obtain ⟨kn, Sn, _, tmn, htmn⟩ := hn
  obtain ⟨kg, Sg, _, tmg, htmg⟩ := hg
  let := Fintype.ofFinite Sn
  let := Fintype.ofFinite Sg
  obtain ⟨en, hen⟩ := Countable.exists_injective_nat Sn
  obtain ⟨eg, heg⟩ := Countable.exists_injective_nat Sg
  set dn := desc ⟨en, hen⟩ eBit tmn
  set dg := desc ⟨eg, heg⟩ eBit tmg
  choose un _ hun using fun a ↦ exists_haltsAt_of_runsInTime (htmn a).2.1
  choose ug _ hug using fun p ↦ exists_haltsAt_of_runsInTime (htmg p).2.1
  let K : ℕ := 12 * descLen dn + 12 * descLen dg + 11 * descLen dg + 200
  have hInitG : (eCfg (init dg)).length ≤ 11 * descLen dg + 6 := length_eCfg_init_le dg
  have hB_phase0 (a : α) :
      4 * (encNat (n a)).length + 4 * (encNat (n a)).length + 2 * (encNat 0).length +
        max (cfgSpace dn ((encA a).map eBit) (un a)) (eCfg (init dg)).length + 32 ≤
      14 * K * S a := by
    have hcs := cfgSpace_desc_le ⟨en, hen⟩ tmn (encA a) (htmn a).2.2 (un a)
    have hna : (encNat (n a)).length ≤ S a + 1 :=
      (length_encNat_le_log2 le_rfl).trans (by have := hSlogN a; omega)
    have hea : (encNat ((encA a).length + 1)).length ≤ S a + 2 :=
      (length_encNat_add_one_le_log2 _).trans (by have := hSlogA a; omega)
    have hsn := hSn a
    have hs1 := hSpos a
    have h0 : (encNat 0).length = 0 := rfl
    have hcs_le : cfgSpace dn ((encA a).map eBit) (un a) ≤
        (12 * descLen dn + 40) * (2 * S a + 3) :=
      hcs.trans (Nat.mul_le_mul_left _ (by omega))
    have hmax_le : max (cfgSpace dn ((encA a).map eBit) (un a)) (eCfg (init dg)).length ≤
        12 * K * S a := by
      apply max_le
      · have h1 : 2 * S a + 3 ≤ 5 * S a := by omega
        have h2 : (12 * descLen dn + 40) * (2 * S a + 3) ≤ (12 * descLen dn + 40) * (5 * S a) :=
          Nat.mul_le_mul_left _ h1
        have h3 : 12 * descLen dn + 40 ≤ K := by dsimp only [K]; omega
        have h4 : (12 * descLen dn + 40) * (5 * S a) ≤ K * (5 * S a) := Nat.mul_le_mul_right _ h3
        linarith
      · dsimp only [K]; nlinarith
    dsimp only [K] at hmax_le ⊢
    nlinarith
  have hB_phase1 (a : α) (i : ℕ) (hi : i < n a) :
      4 * (encNat (n a)).length + 2 * (encNat (i + 1)).length +
        max (cfgSpace dg ((MultiTapeTM.frame (encNat i) ++ encA a).map eBit) (ug (i, a)))
          (eCfg (init dg)).length + 32 ≤ 14 * K * S a := by
    have hcs := cfgSpace_desc_le ⟨eg, heg⟩ tmg (encPair encNat encA (i, a))
      (htmg (i, a)).2.2 (ug (i, a))
    have hna : (encNat (n a)).length ≤ S a + 1 :=
      (length_encNat_le_log2 le_rfl).trans (by have := hSlogN a; omega)
    have hi1 : (encNat (i + 1)).length ≤ S a + 1 :=
      (length_encNat_mono hi).trans hna
    have hpair_len : (encPair encNat encA (i, a)).length + 1 ≤
        2 * (S a + 1) + (encA a).length + 2 := by
      have hi0 : (encNat i).length ≤ S a + 1 := (length_encNat_mono hi.le).trans hna
      simp only [length_encPair]; omega
    have hepair : (encNat ((encPair encNat encA (i, a)).length + 1)).length ≤ 3 * S a + 6 := by
      have hlog1 : Nat.log2 (2 * (S a + 1) + (encA a).length + 2) ≤
          2 * S a + 4 := by
        have hA_lt : (encA a).length < 2 ^ (Nat.log2 (encA a).length + 1) := Nat.lt_log2_self
        have hS_lt : 2 * (S a + 1) + 2 < 2 ^ (S a + 3) := by
          have : S a + 2 < 2 ^ (S a + 2) := Nat.lt_two_pow_self
          rw [pow_succ']; omega
        have h2a : 2 ^ (Nat.log2 (encA a).length + 1) ≤ 2 ^ (S a + 3) :=
          Nat.pow_le_pow_right (by decide) (by have := hSlogA a; omega)
        have hsum_lt : 2 * (S a + 1) + (encA a).length + 2 < 2 ^ (S a + 4) := by
          rw [pow_succ']; omega
        rw [Nat.log2_eq_size_sub_one]
        have hsz := Nat.size_le.mpr hsum_lt
        omega
      calc (encNat ((encPair encNat encA (i, a)).length + 1)).length
          ≤ (encNat (2 * (S a + 1) + (encA a).length + 2)).length := length_encNat_mono hpair_len
        _ ≤ Nat.log2 (2 * (S a + 1) + (encA a).length + 2) + 1 := length_encNat_le_log2 le_rfl
        _ ≤ 3 * S a + 6 := by omega
    have hsg := hSg a i hi
    have hs1 := hSpos a
    have hcs_le : cfgSpace dg ((encPair encNat encA (i, a)).map eBit) (ug (i, a)) ≤
        (12 * descLen dg + 40) * (4 * S a + 7) :=
      hcs.trans (Nat.mul_le_mul_left _ (by omega))
    have hmax_le : max (cfgSpace dg ((MultiTapeTM.frame (encNat i) ++ encA a).map eBit)
        (ug (i, a))) (eCfg (init dg)).length ≤ 12 * K * S a := by
      apply max_le
      · change cfgSpace dg ((encPair encNat encA (i, a)).map eBit) (ug (i, a)) ≤ _
        have h1 : 4 * S a + 7 ≤ 11 * S a := by omega
        have h2 : (12 * descLen dg + 40) * (4 * S a + 7) ≤ (12 * descLen dg + 40) * (11 * S a) :=
          Nat.mul_le_mul_left _ h1
        have h3 : 12 * descLen dg + 40 ≤ K := by dsimp only [K]; omega
        have h4 : (12 * descLen dg + 40) * (11 * S a) ≤ K * (11 * S a) := Nat.mul_le_mul_right _ h3
        linarith
      · dsimp only [K]; nlinarith
    dsimp only [K] at hmax_le ⊢
    nlinarith
  have hfull (a : α) :
      Σ stEnd, PLift (rangeHalted stEnd = true) ×
        RangeRun dn dg (encA a) (14 * K * S a) (rangeInit dn) stEnd
          (((List.range (n a)).map fun i ↦ g (i, a)).flatten) := by
    have r0 := phase0RangeRun dn dg (encA a) (n a) (un a) (14 * K * S a) (haltsAt_pos (hun a))
      (run_desc_halted _ tmn (encA a) (hun a))
      (simulate_desc_output _ tmn (encA a) (htmn a).1 (hun a)) (hB_phase0 a)
    by_cases hnpos : 0 < n a
    · rw [ite_eq_left hnpos] at r0
      have hloop : ∀ m ≤ n a - 1,
          RangeRun dn dg (encA a) (14 * K * S a) ((1, []), (n a, 0), init dg)
            ((1, []), (n a, m), init dg)
            (((List.range m).map fun i ↦ g (i, a)).flatten) := by
        intro m hm
        induction m with
        | zero =>
          exact RangeRun.refl (by
            have h1 := encRangeState_length_le 1 [] (n a) 0 (init dg) (by decide)
            have := hB_phase0 a
            have hm' : (eCfg (init dg)).length ≤
                max (cfgSpace dn ((encA a).map eBit) (un a)) (eCfg (init dg)).length :=
              le_max_right _ _
            simp only [List.length_nil] at h1; omega)
        | succ m ih =>
          have ri := phase1IterRun dn dg (encA a) (n a) m (ug (m, a)) (14 * K * S a) (g (m, a))
            (by omega) (haltsAt_pos (hug (m, a)))
            (run_desc_halted _ tmg (encPair encNat encA (m, a)) (hug (m, a)))
            (simulate_desc_output _ tmg (encPair encNat encA (m, a)) (htmg (m, a)).1 (hug (m, a)))
            (hB_phase1 a m (by omega))
          rw [ite_eq_left (show m + 1 < n a by omega)] at ri
          exact ((ih (by omega)).trans ri).of_out (by
            simp [List.range_succ, List.map_append, List.flatten_append])
      have rlast := phase1IterRun dn dg (encA a) (n a) (n a - 1) (ug (n a - 1, a)) (14 * K * S a)
        (g (n a - 1, a)) (by omega) (haltsAt_pos (hug (n a - 1, a)))
        (run_desc_halted _ tmg (encPair encNat encA (n a - 1, a)) (hug (n a - 1, a)))
        (simulate_desc_output _ tmg (encPair encNat encA (n a - 1, a))
          (htmg (n a - 1, a)).1 (hug (n a - 1, a)))
        (hB_phase1 a (n a - 1) (by omega))
      rw [ite_eq_right (show ¬n a - 1 + 1 < n a by omega)] at rlast
      refine ⟨_, ⟨rfl⟩, (r0.trans ((hloop (n a - 1) le_rfl).trans rlast)).of_out ?_⟩
      simp only [List.nil_append]
      conv_rhs => rw [show n a = (n a - 1) + 1 by omega, List.range_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton]
    · rw [ite_eq_right hnpos] at r0
      have hn0 : n a = 0 := by omega
      exact ⟨_, ⟨rfl⟩, r0.of_out (by simp [hn0])⟩
  let M := rangeStreamMachine dn dg
  have hlog : ∀ a, Nat.log2 (encA a).length + 1 ≤ 2 * S a := fun a ↦ by
    have := hSlogA a; have := hSpos a; omega
  obtain ⟨t, c, hts⟩ := M.computableInSpace (enc := encA) (encOut := encBits)
    (encS := encRangeState)
    rangeQuery_inSpace (rangeNext_inSpace dn dg) (rangeEmit_inSpace dg)
    rangeHalted_inSpace rangeFinish_inSpace
    (fun a ↦ (hfull a).2.2.steps)
    (fun a ↦ by
      change rangeHalted (M.runFrom (encA a) (rangeInit dn) (hfull a).2.2.steps) = true
      rw [(hfull a).2.2.run_eq]
      exact (hfull a).2.1.down)
    (fun a j hj ↦ (hfull a).2.2.pre_not_halted j hj)
    (fun a ↦ by
      rw [QueryMachine.output]
      have hf : M.finish (M.run (encA a) (hfull a).2.2.steps) = [] := rfl
      rw [hf, List.append_nil]
      exact ((hfull a).2.2.emit_eq).symm)
    (fun a ↦ 2 * S a) hlog ⟨7 * K, fun a j hj ↦ by
      have hb := (hfull a).2.2.bounded j hj
      change (encRangeState (M.runFrom (encA a) (rangeInit dn) j)).length ≤ 7 * K * (2 * S a)
      linarith⟩
  exact ⟨t, 2 * c, hts.mono (fun _ ↦ le_rfl) fun a ↦ by ring_nf; omega⟩

/-- Specialization of `computableInTimeAndSpace_rangeFlatMap` to emitting a list of `n a` Boolean
values `List.ofFn fun i : Fin (n a) ↦ b (i.val, a)` in small space. -/
theorem computableInTimeAndSpace_ofFn_bool {α : Type} {encA : α ↪ List Bool}
    {n : α → ℕ} {b : ℕ × α → Bool} {tn sn : α → ℕ} {tb sb : ℕ × α → ℕ} {S : α → ℕ}
    (hn : ComputableInTimeAndSpace n encA encNat tn sn)
    (hb : ComputableInTimeAndSpace b (encPair encNat encA) encBool tb sb)
    (hSn : ∀ a, sn a ≤ S a)
    (hSb : ∀ a i, i < n a → sb (i, a) ≤ S a)
    (hSlogN : ∀ a, Nat.log2 (n a) ≤ S a)
    (hSlogA : ∀ a, Nat.log2 (encA a).length ≤ S a)
    (hSpos : ∀ a, 1 ≤ S a) :
    ∃ t c, ComputableInTimeAndSpace
      (fun a ↦ List.ofFn fun i : Fin (n a) ↦ b (i.val, a))
      encA encBits t fun a ↦ c * S a := by
  have hbg : ComputableInTimeAndSpace (fun p : ℕ × α ↦ [b p])
      (encPair encNat encA) encBits tb sb := by
    obtain ⟨k, State, _, tm, htm⟩ := hb
    exact ⟨k, State, inferInstance, tm, fun p ↦ htm p⟩
  obtain ⟨t, c, hts⟩ := computableInTimeAndSpace_rangeFlatMap hn hbg hSn hSb hSlogN hSlogA hSpos
  obtain ⟨k, State, _, tm, htm⟩ := hts
  refine ⟨t, c, k, State, inferInstance, tm, fun a ↦ ?_⟩
  have heq : ((List.range (n a)).map fun i ↦ [b (i, a)]).flatten =
      List.ofFn fun i : Fin (n a) ↦ b (i.val, a) := by
    have hflat : ((List.range (n a)).map fun j ↦ [b (j, a)]).flatten =
        (List.range (n a)).map fun j ↦ b (j, a) := by
      induction (List.range (n a)) with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hflat]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  simpa only [encBits_apply, heq] using htm a

end CslibFrontier.Computability.InSpace
