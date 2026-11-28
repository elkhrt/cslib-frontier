/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.HistreeCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.LinearWordOps

/-!
# Clamped Multi-Tape Realizations of History-Tree Walks, Descent, and Pass-2 Scanning

This module constructs unconditionally length-clamped multi-tape Turing machine realizations (in
`Turing.MultiTapeTM.ComputableInO`) of the four generator-querying subroutines required by
history-tree comparison:

1. `ggmWalkClamped`: GGM tree traversal in `O((m + 1) * (T + 1))` time and `O(T + 1)` space.
2. `diagLeafClamped`: diagonal leaf target `flipHead (ggmWalk v v)` in `O((m + 1) * (T + 1))` time.
3. `descendDisagreeClamped`: subtree disagreement resolution in `O((m + 1) * (T + 1))` time.
4. `walkDisagreeClamped`: Pass-2 single-pass streaming scan along `π₁.node` in
   `O((m + 1) * (T + 1))` time.

Each clamped routine agrees identically with its mathematical specification from `HistreeOrder` and
`HistreeCompare` on valid inputs, all proved under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.ggmWalkClamped`: length-clamped GGM walk using binary counted iteration.
* `CslibFrontier.Complexity.diagLeafClamped`: length-clamped diagonal leaf target.
* `CslibFrontier.Complexity.descendDisagreeClamped`: length-clamped subtree disagreement resolver.
* `CslibFrontier.Complexity.walkDisagreeClamped`: length-clamped Pass-2 streaming walk.

## Main results

* `CslibFrontier.Complexity.ggmWalkClamped_eq`,
  `CslibFrontier.Complexity.computableInO_ggmWalkClamped`: exactness and `O((m + 1) * (T + 1))`
  complexity of `ggmWalkClamped`.
* `CslibFrontier.Complexity.diagLeafClamped_eq`,
  `CslibFrontier.Complexity.computableInO_diagLeafClamped`: exactness and `O((m + 1) * (T + 1))`
  complexity of `diagLeafClamped`.
* `CslibFrontier.Complexity.descendDisagreeClamped_eq`,
  `CslibFrontier.Complexity.computableInO_descendDisagreeClamped`: exactness and
  `O((m + 1) * (T + 1))` complexity of `descendDisagreeClamped`.
* `CslibFrontier.Complexity.walkDisagreeClamped_eq`,
  `CslibFrontier.Complexity.computableInO_walkDisagreeClamped`: exactness and
  `O((m + 1) * (T + 1))` complexity of `walkDisagreeClamped`.

-/

namespace CslibFrontier.Complexity

open Cslib Turing Turing.MultiTapeTM

public section

/-! ### Clamped GGM tree walk and diagonal leaf target -/

/-- One clamped GGM walk step on state `((n, mVal), (curX, remPath))`. -/
@[expose] def ggmWalkStepClamped (F : ℕ → List Bool → List Bool)
    (st : (ℕ × ℕ) × (List Bool × List Bool)) : (ℕ × ℕ) × (List Bool × List Bool) :=
  let n := st.1.1
  let mVal := st.1.2
  let curX := st.2.1
  let remPath := st.2.2
  if remPath.isEmpty then st
  else
    let out := F n (curX.take mVal)
    let nextX := (if remPath.headD false then out.drop mVal else out.take mVal).take mVal
    ((n, mVal), (nextX, remPath.tail))

/-- Length-clamped GGM walk from root label `r` along `path` at instance `n`. -/
@[expose] def ggmWalkClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (r path : List Bool) : List Bool :=
  ((ggmWalkStepClamped F)^[(path.take (m n)).length]
    ((n, m n), (r.take (m n), path.take (m n)))).2.1

/-- Length-clamped diagonal leaf target `flipHead (ggmWalkClamped m F n v v)`. -/
@[expose] def diagLeafClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (v : List Bool) : List Bool :=
  flipHead (ggmWalkClamped m F n v v)

@[simp] theorem ggmWalkClamped_nil (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (r : List Bool) : ggmWalkClamped m F n r [] = r.take (m n) := by
  simp [ggmWalkClamped]

private lemma ggmWalkStepClamped_inv (F : ℕ → List Bool → List Bool)
    (n mVal : ℕ) (r path : List Bool) (k : ℕ) :
    let st := (ggmWalkStepClamped F)^[k] ((n, mVal), (r.take mVal, path.take mVal))
    st.1.1 = n ∧ st.1.2 = mVal ∧ st.2.1.length ≤ mVal ∧ st.2.2.length ≤ mVal := by
  induction k with
  | zero => exact ⟨rfl, rfl, List.length_take_le _ _, List.length_take_le _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases hst : (ggmWalkStepClamped F)^[k] ((n, mVal), (r.take mVal, path.take mVal)) with
      ⟨⟨n', m'⟩, ⟨cx, rp⟩⟩
    rw [hst] at ih
    dsimp only at ih
    rcases ih with ⟨rfl, rfl, hcx, hrp⟩
    dsimp only [ggmWalkStepClamped]
    split_ifs
    · exact ⟨rfl, rfl, hcx, hrp⟩
    all_goals exact ⟨rfl, rfl, List.length_take_le _ _, by simp only [List.length_tail]; omega⟩

/-- On valid lengths (`r.length = m n`, `path.length ≤ m n`), `ggmWalkClamped` equals `ggmWalk`. -/
theorem ggmWalkClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {r path : List Bool} (hr : r.length = m n) (hp : path.length ≤ m n) :
    ggmWalkClamped m F n r path = ggmWalk (m n) (F n) r path := by
  have haux : ∀ p : List Bool, ∀ x : List Bool, x.length = m n →
      ((ggmWalkStepClamped F)^[p.length] ((n, m n), (x, p))).2.1 = ggmWalk (m n) (F n) x p := by
    intro p
    induction p with
    | nil => intro x _; rfl
    | cons b p ih =>
      intro x hx
      rw [List.length_cons, Function.iterate_succ_apply]
      have hstep : ggmWalkStepClamped F ((n, m n), (x, b :: p)) =
          ((n, m n), (if b then splitRight (m n) (F n) x else splitLeft (m n) (F n) x, p)) := by
        dsimp only [ggmWalkStepClamped]
        rw [List.take_of_length_le hx.le]
        have hlen : (F n x).length = 2 * m n := hF x hx
        cases b
        · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons, List.take_take, min_self]
          rfl
        · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons]
          have hd : ((F n x).drop (m n)).length = m n := by simp [hlen]; omega
          rw [List.take_of_length_le hd.le]
          rfl
      rw [hstep, ggmWalk_cons]
      refine ih _ ?_
      cases b
      · exact length_splitLeft hF hx
      · exact length_splitRight hF hx
  unfold ggmWalkClamped
  rw [List.take_of_length_le hr.le, List.take_of_length_le hp]
  exact haux path r hr

/-- On valid leaf paths (`v.length = m n`), `diagLeafClamped` equals `diagLeaf`. -/
theorem diagLeafClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {v : List Bool} (hv : v.length = m n) :
    diagLeafClamped m F n v = diagLeaf (m n) (F n) v := by
  change flipHead (ggmWalkClamped m F n v v) = flipHead (ggmWalk (m n) (F n) v v)
  rw [ggmWalkClamped_eq hF hv hv.le]

/-- **`O((m + 1) * (T + 1))` computability of `ggmWalkClamped`**. -/
theorem computableInO_ggmWalkClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (fun q : ℕ × List Bool × List Bool => ggmWalkClamped m F q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits
      (fun q => (m q.1 + 1) * (T q.1 + 1) + q.2.1.length + q.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.length + 1) := by
  let encIn := encPair encUnary (encPair encBits encBits)
  let encB := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  obtain ⟨CF, hCF⟩ := hF.length_le
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n
        have := length_encNat_le_self (m n)
        omega
  have hn_in := ComputableInO.fst encUnary (encPair encBits encBits)
  have hrp_in := ComputableInO.snd encUnary (encPair encBits encBits)
  have hr_in := (ComputableInO.fst encBits encBits).comp hrp_in
  have hp_in := (ComputableInO.snd encBits encBits).comp hrp_in
  have hmu_in := hm_u.comp hn_in
  have hr_cl := computableInO_takeBits.comp (hr_in.prod hmu_in)
  have hp_cl := computableInO_takeBits.comp (hp_in.prod hmu_in)
  have hcnt : ComputableInO (fun q : ℕ × List Bool × List Bool => (q.2.2.take (m q.1)).length)
      encIn encNat
      (fun q => T q.1 + q.2.1.length + q.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.length + 1) := by
    refine (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hp_cl)).mono 32
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate]
        have h1 := hm_le q.1
        have h2 : (q.2.2.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        omega
  have hinit : ComputableInO
      (fun q : ℕ × List Bool × List Bool =>
        ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.take (m q.1))))
      encIn encB
      (fun q => T q.1 + q.2.1.length + q.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.length + 1) := by
    refine ((hn_in.prod hmu_in).prod (hr_cl.prod hp_cl)).mono 64
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate]
        have h1 := hm_le q.1
        omega
  have hstep : ComputableInO (ggmWalkStepClamped F) encB encB
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.length + 1)
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.length + 1) := by
    have hnm := ComputableInO.fst (encPair encUnary encUnary) (encPair encBits encBits)
    have hxr := ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)
    have hn := (ComputableInO.fst encUnary encUnary).comp hnm
    have hm := (ComputableInO.snd encUnary encUnary).comp hnm
    have hcx := (ComputableInO.fst encBits encBits).comp hxr
    have hrp := (ComputableInO.snd encBits encBits).comp hxr
    have hemp := computableInO_bitsIsEmpty.comp hrp
    have hhd := (computableInO_bitsHeadD false).comp hrp
    have htl := computableInO_bitsTail.comp hrp
    have hcx_cl := computableInO_takeBits.comp (hcx.prod hm)
    have hout := hF.comp (hn.prod hcx_cl)
    have hL := computableInO_takeBits.comp (hout.prod hm)
    have hR := computableInO_dropBits.comp (hout.prod hm)
    have hbr := hhd.ite hR hL
    have hnx := computableInO_takeBits.comp (hbr.prod hm)
    have hupd := hnm.prod (hnx.prod htl)
    have hite := hemp.ite (ComputableInO.id' (encMid := encB)) hupd
    refine (hite.of_enc_eq fun _ => rfl).mono (64 * CF + 128)
      (fun st => ?_) (fun st => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, encB]
        have hcl : (st.2.1.take st.1.2).length ≤ st.2.1.length := List.length_take_le' _ _
        have hFlen : (F st.1.1 (st.2.1.take st.1.2)).length ≤
            CF * (T st.1.1 + (st.2.1.take st.1.2).length + 1 + 1) := by
          simpa [encBits_apply] using hCF (st.1.1, st.2.1.take st.1.2)
        have h1 : ((F st.1.1 (st.2.1.take st.1.2)).take st.1.2).length ≤
            (F st.1.1 (st.2.1.take st.1.2)).length := List.length_take_le' _ _
        have h2 : ((F st.1.1 (st.2.1.take st.1.2)).drop st.1.2).length ≤
            (F st.1.1 (st.2.1.take st.1.2)).length := by simp
        have h3 : (st.2.2.tail).length ≤ st.2.2.length := by simp
        split_ifs <;> nlinarith
  have hiter := ComputableInO.iterate hcnt hinit hstep
    (R := fun q => 16 * (T q.1 + 1)) (Q := fun q => 16 * (T q.1 + 1))
    (B := fun q => 32 * (T q.1 + 1))
    (fun q k _ => by
      rcases ggmWalkStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le q.1; rw [h1, h2]; omega)
    (fun q k _ => by
      rcases ggmWalkStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le q.1; rw [h1, h2]; omega)
    (fun q k _ => by
      rcases ggmWalkStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2 k with ⟨h1, h2, h3, h4⟩
      have := hm_le q.1
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, encB,
        h1, h2]
      omega)
  have hout := ((ComputableInO.fst encBits encBits).comp
    (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hiter
  refine (hout.of_enc_eq fun _ => rfl).mono 256 (fun q => ?_) (fun q => ?_)
  · have hmT := hm_le q.1
    have hcnt_le : (q.2.2.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
    have hsq : ((encNat (q.2.2.take (m q.1)).length).length + 1) ^ 2 ≤ 32 * (T q.1 + 1) :=
      (length_encNat_add_one_sq_le _).trans (by omega)
    have hmul : ((q.2.2.take (m q.1)).length + 1) *
        (16 * (T q.1 + 1) + 32 * (T q.1 + 1) +
          ((encNat (q.2.2.take (m q.1)).length).length + 1) ^ 2) ≤
        80 * ((m q.1 + 1) * (T q.1 + 1)) := by
      have h1 : 16 * (T q.1 + 1) + 32 * (T q.1 + 1) +
          ((encNat (q.2.2.take (m q.1)).length).length + 1) ^ 2 ≤ 80 * (T q.1 + 1) := by omega
      calc ((q.2.2.take (m q.1)).length + 1) * _
          ≤ (m q.1 + 1) * (80 * (T q.1 + 1)) := Nat.mul_le_mul (by omega) h1
        _ = 80 * ((m q.1 + 1) * (T q.1 + 1)) := by ring
    have hstF := ggmWalkStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2 (q.2.2.take (m q.1)).length
    have hbf : ((encPair (encPair encUnary encUnary) (encPair encBits encBits))
        ((ggmWalkStepClamped F)^[(q.2.2.take (m q.1)).length]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.take (m q.1))))).length ≤
        32 * (T q.1 + 1) := by
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
        hstF.1, hstF.2.1]
      have := hstF.2.2.1; have := hstF.2.2.2; omega
    have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hsnd : (encPair encBits encBits
        ((ggmWalkStepClamped F)^[(q.2.2.take (m q.1)).length]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.take (m q.1)))).2).length ≤
        32 * (T q.1 + 1) := by
      simp only [length_encPair, encBits_apply]
      have := hstF.2.2.1; have := hstF.2.2.2; omega
    omega
  · have hmT := hm_le q.1
    have hcnt_le : (q.2.2.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
    have hnl : (encNat (q.2.2.take (m q.1)).length).length ≤ T q.1 :=
      (length_encNat_le_self _).trans (by omega)
    have hstF := ggmWalkStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2 (q.2.2.take (m q.1)).length
    have hbf : ((encPair (encPair encUnary encUnary) (encPair encBits encBits))
        ((ggmWalkStepClamped F)^[(q.2.2.take (m q.1)).length]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.take (m q.1))))).length ≤
        32 * (T q.1 + 1) := by
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate,
        hstF.1, hstF.2.1]
      have := hstF.2.2.1; have := hstF.2.2.2; omega
    have hsnd : (encPair encBits encBits
        ((ggmWalkStepClamped F)^[(q.2.2.take (m q.1)).length]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.take (m q.1)))).2).length ≤
        32 * (T q.1 + 1) := by
      simp only [length_encPair, encBits_apply]
      have := hstF.2.2.1; have := hstF.2.2.2; omega
    omega

/-- **`O((m + 1) * (T + 1))` computability of `diagLeafClamped`**. -/
theorem computableInO_diagLeafClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (fun p : ℕ × List Bool => diagLeafClamped m F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => (m p.1 + 1) * (T p.1 + 1) + p.2.length + 1)
      (fun p => T p.1 + p.2.length + 1) := by
  have hn := ComputableInO.fst encUnary encBits
  have hv := ComputableInO.snd encUnary encBits
  have hw := (computableInO_ggmWalkClamped hm_le hm_comp hF).comp (hn.prod (hv.prod hv))
  have hfl := computableInO_flipHead.comp hw
  refine (hfl.of_enc_eq fun _ => rfl).mono 16 (fun p => ?_) (fun p => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate]
      have h1 := hm_le p.1
      have hst := ggmWalkStepClamped_inv F p.1 (m p.1) p.2 p.2 (p.2.take (m p.1)).length
      have hwl : (ggmWalkClamped m F p.1 p.2 p.2).length ≤ m p.1 := hst.2.2.1
      have hT : T p.1 + 1 ≤ (m p.1 + 1) * (T p.1 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega

/-! ### Clamped subtree disagreement descent -/

/-- One clamped disagreement-descent step on state `((n, mVal), (v, x₁, x₂, done))`. -/
@[expose] def descendStepClamped (F : ℕ → List Bool → List Bool)
    (st : (ℕ × ℕ) × (List Bool × List Bool × List Bool × Option Bool)) :
    (ℕ × ℕ) × (List Bool × List Bool × List Bool × Option Bool) :=
  let n := st.1.1
  let mVal := st.1.2
  let v := st.2.1
  let x₁ := st.2.2.1
  let x₂ := st.2.2.2.1
  let done := st.2.2.2.2
  if done.isSome || decide (mVal ≤ v.length) then st
  else
    let out₁ := F n (x₁.take mVal)
    let l₁ := out₁.take mVal
    let r₁ := (out₁.drop mVal).take mVal
    let out₂ := F n (x₂.take mVal)
    let l₂ := out₂.take mVal
    let r₂ := (out₂.drop mVal).take mVal
    if l₁ ≠ l₂ then ((n, mVal), (v ++ [false], l₁, l₂, none))
    else if r₁ ≠ r₂ then ((n, mVal), (v ++ [true], r₁, r₂, none))
    else ((n, mVal), (v, x₁, x₂, some (lexLT x₁ x₂)))

/-- Length-clamped subtree disagreement resolver. -/
@[expose] def descendDisagreeClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (r a₁ a₂ : List Bool) : Bool :=
  let r' := r.take (m n)
  let st := (descendStepClamped F)^[m n - r'.length]
    ((n, m n), (r', a₁.take (m n), a₂.take (m n), none))
  match st.2.2.2.2 with
  | some b => b
  | none =>
    let t := diagLeafClamped m F n st.2.1
    if st.2.2.1 = t then true
    else if st.2.2.2.1 = t then false
    else lexLT st.2.2.1 st.2.2.2.1

private lemma descendStepClamped_inv (F : ℕ → List Bool → List Bool)
    (n mVal : ℕ) (r a₁ a₂ : List Bool) (k : ℕ) :
    let st := (descendStepClamped F)^[k]
      ((n, mVal), (r.take mVal, a₁.take mVal, a₂.take mVal, none))
    st.1.1 = n ∧ st.1.2 = mVal ∧
    st.2.1.length ≤ mVal ∧ st.2.2.1.length ≤ mVal ∧ st.2.2.2.1.length ≤ mVal := by
  induction k with
  | zero =>
    exact ⟨rfl, rfl, List.length_take_le _ _, List.length_take_le _ _, List.length_take_le _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases hst : (descendStepClamped F)^[k]
        ((n, mVal), (r.take mVal, a₁.take mVal, a₂.take mVal, none)) with
      ⟨⟨n', m'⟩, ⟨v, x₁, x₂, done⟩⟩
    rw [hst] at ih
    dsimp only at ih
    rcases ih with ⟨rfl, rfl, hv, hx1, hx2⟩
    dsimp only [descendStepClamped]
    split_ifs with hstop _ _
    · exact ⟨rfl, rfl, hv, hx1, hx2⟩
    · have hlt : v.length < m' := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hstop
        exact hstop.2
      exact ⟨rfl, rfl, by simp; omega, List.length_take_le _ _, List.length_take_le _ _⟩
    · have hlt : v.length < m' := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hstop
        exact hstop.2
      exact ⟨rfl, rfl, by simp; omega, List.length_take_le _ _, List.length_take_le _ _⟩
    · exact ⟨rfl, rfl, hv, hx1, hx2⟩

/-- On valid inputs (`r.length ≤ m n`, `a₁.length = a₂.length = m n`), `descendDisagreeClamped`
agrees identically with `descendDisagree`. -/
theorem descendDisagreeClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {r a₁ a₂ : List Bool} (hr : r.length ≤ m n) (ha1 : a₁.length = m n) (ha2 : a₂.length = m n) :
    descendDisagreeClamped m F n r a₁ a₂ = descendDisagree (m n) (F n) r a₁ a₂ := by
  have hiter : ∀ k ≤ m n - r.length,
      let stC := (descendStepClamped F)^[k] ((n, m n), (r, a₁, a₂, none))
      let stM := (descendStep (m n) (F n))^[k] (r, a₁, a₂, none)
      stC.1 = (n, m n) ∧ stC.2 = stM ∧
      stM.2.1.length = m n ∧ stM.2.2.1.length = m n ∧
      (stM.2.2.2 = none → stM.1.length = r.length + k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, ha1, ha2, fun _ => by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨h1, h2, hx1, hx2, hlen⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hstM : (descendStep (m n) (F n))^[k] (r, a₁, a₂, none) with ⟨v, x₁, x₂, done⟩
      have hstC : (descendStepClamped F)^[k] ((n, m n), (r, a₁, a₂, none)) =
          ((n, m n), (v, x₁, x₂, done)) := Prod.ext h1 (h2.trans hstM)
      rw [hstC]
      rw [hstM] at hx1 hx2 hlen
      dsimp only at hx1 hx2 hlen
      cases done with
      | some b =>
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · simp [descendStepClamped, descendStep_some]
        · simpa [descendStep_some] using hx1
        · simpa [descendStep_some] using hx2
        · intro h; simp [descendStep_some] at h
      | none =>
        have hvlt : v.length < m n := by have := hlen rfl; omega
        have hF1 : (F n x₁).length = 2 * m n := hF x₁ hx1
        have hF2 : (F n x₂).length = 2 * m n := hF x₂ hx2
        have hstop : (Option.isSome (none : Option Bool) || decide (m n ≤ v.length)) = false := by
          simp [not_le.mpr hvlt]
        have hstepC : descendStepClamped F ((n, m n), (v, x₁, x₂, none)) =
            ((n, m n), descendStep (m n) (F n) (v, x₁, x₂, none)) := by
          change (if (Option.isSome (none : Option Bool) || decide (m n ≤ v.length)) = true
            then _ else _) = ((n, m n), if v.length < m n then _ else _)
          simp only [hstop, Bool.false_eq_true, ↓reduceIte, hvlt]
          have hd1 : ((F n x₁).drop (m n)).length ≤ m n := by simp [hF1]; omega
          have hd2 : ((F n x₂).drop (m n)).length ≤ m n := by simp [hF2]; omega
          rw [List.take_of_length_le hx1.le, List.take_of_length_le hx2.le,
            List.take_of_length_le hd1, List.take_of_length_le hd2]
          split_ifs <;> rfl
        rw [hstepC]
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩
        · change (if v.length < m n then _ else (v, x₁, x₂, none)).2.1.length = m n
          rw [ite_eq_left_of_eq_true _ _ (eq_true hvlt)]
          dsimp only
          split_ifs
          · simp [hF1]; omega
          · simp [hF1]; omega
          · exact hx1
        · change (if v.length < m n then _ else (v, x₁, x₂, none)).2.2.1.length = m n
          rw [ite_eq_left_of_eq_true _ _ (eq_true hvlt)]
          dsimp only
          split_ifs
          · simp [hF2]; omega
          · simp [hF2]; omega
          · exact hx2
        · intro hnone
          change (if v.length < m n then _ else (v, x₁, x₂, none)).2.2.2 = none at hnone
          change (if v.length < m n then _ else (v, x₁, x₂, none)).1.length = r.length + (k + 1)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hvlt)] at hnone ⊢
          dsimp only at hnone ⊢
          split_ifs at hnone ⊢
          · simp [hlen rfl]; omega
          · simp [hlen rfl]; omega
  rcases hiter (m n - r.length) le_rfl with ⟨_, hst_eq, _, _, hlen⟩
  change (let r' := r.take (m n)
    let st := (descendStepClamped F)^[m n - r'.length]
      ((n, m n), (r', a₁.take (m n), a₂.take (m n), none))
    match st.2.2.2.2 with
    | some b => b
    | none =>
      let t := diagLeafClamped m F n st.2.1
      if st.2.2.1 = t then true else if st.2.2.2.1 = t then false else lexLT st.2.2.1 st.2.2.2.1) =
    (let st := (descendStep (m n) (F n))^[m n - r.length] (r, a₁, a₂, none)
    match st.2.2.2 with
    | some b => b
    | none =>
      let t := diagLeaf (m n) (F n) st.1
      if st.2.1 = t then true else if st.2.2.1 = t then false else lexLT st.2.1 st.2.2.1)
  dsimp only
  rw [List.take_of_length_le hr, List.take_of_length_le ha1.le, List.take_of_length_le ha2.le,
    hst_eq]
  cases hdone : ((descendStep (m n) (F n))^[m n - r.length] (r, a₁, a₂, none)).2.2.2 with
  | some b => rfl
  | none =>
    have hveq : ((descendStep (m n) (F n))^[m n - r.length] (r, a₁, a₂, none)).1.length = m n := by
      have := hlen hdone; omega
    dsimp only
    rw [diagLeafClamped_eq hF hveq]

private theorem computableInO_descendStepClamped {T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (descendStepClamped F)
      (encPair (encPair encUnary encUnary)
        (encPair encBits (encPair encBits (encPair encBits (encOption encBool)))))
      (encPair (encPair encUnary encUnary)
        (encPair encBits (encPair encBits (encPair encBits (encOption encBool)))))
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.1.length +
        st.2.2.2.1.length + 1)
      (fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.1.length +
        st.2.2.2.1.length + 1) := by
  let encSt := encPair encBits (encPair encBits (encPair encBits (encOption encBool)))
  let encB := encPair (encPair encUnary encUnary) encSt
  obtain ⟨CF, hCF⟩ := hF.length_le
  have hnm := ComputableInO.fst (encPair encUnary encUnary) encSt
  have hst := ComputableInO.snd (encPair encUnary encUnary) encSt
  have hn := (ComputableInO.fst encUnary encUnary).comp hnm
  have hm := (ComputableInO.snd encUnary encUnary).comp hnm
  have hv := (ComputableInO.fst encBits (encPair encBits (encPair encBits
    (encOption encBool)))).comp hst
  have hst1 := (ComputableInO.snd encBits (encPair encBits (encPair encBits
    (encOption encBool)))).comp hst
  have hx1 := (ComputableInO.fst encBits (encPair encBits (encOption encBool))).comp hst1
  have hst2 := (ComputableInO.snd encBits (encPair encBits (encOption encBool))).comp hst1
  have hx2 := (ComputableInO.fst encBits (encOption encBool)).comp hst2
  have hdone := (ComputableInO.snd encBits (encOption encBool)).comp hst2
  have hstop := ComputableInO.or' hdone.optionIsSome (computableInO_natLe_linear.comp
    ((ComputableInO.unaryToNat.comp hm).prod
      (ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hv))))
  have hout1 := hF.comp (hn.prod (computableInO_takeBits.comp (hx1.prod hm)))
  have hout2 := hF.comp (hn.prod (computableInO_takeBits.comp (hx2.prod hm)))
  have hl1 := computableInO_takeBits.comp (hout1.prod hm)
  have hr1 := computableInO_takeBits.comp ((computableInO_dropBits.comp (hout1.prod hm)).prod hm)
  have hl2 := computableInO_takeBits.comp (hout2.prod hm)
  have hr2 := computableInO_takeBits.comp ((computableInO_dropBits.comp (hout2.prod hm)).prod hm)
  have hneL := ComputableInO.not' (computableInO_eqWords_linear.comp (hl1.prod hl2))
  have hneR := ComputableInO.not' (computableInO_eqWords_linear.comp (hr1.prod hr2))
  have hnone := ComputableInO.constZero (encIn := encB) (encMid := encOption encBool) none
  have hvf := ComputableInO.bitsAppend' hv
    (ComputableInO.constZero (encIn := encB) (encMid := encBits) [false])
  have hvt := ComputableInO.bitsAppend' hv
    (ComputableInO.constZero (encIn := encB) (encMid := encBits) [true])
  have hlex := computableInO_lexLT.comp (hx1.prod hx2)
  have hbrL := hnm.prod (hvf.prod (hl1.prod (hl2.prod hnone)))
  have hbrR := hnm.prod (hvt.prod (hr1.prod (hr2.prod hnone)))
  have hbrE := hnm.prod (hv.prod (hx1.prod (hx2.prod (ComputableInO.some'.comp_linear hlex))))
  let B : ((ℕ × ℕ) × (List Bool × List Bool × List Bool × Option Bool)) → ℕ :=
    fun st => T st.1.1 + st.1.1 + st.1.2 + st.2.1.length + st.2.2.1.length +
      st.2.2.2.1.length + 1
  have hF_bd : ∀ st : (ℕ × ℕ) × (List Bool × List Bool × List Bool × Option Bool),
      (F st.1.1 (st.2.2.1.take st.1.2)).length ≤ CF * (2 * B st) ∧
      (F st.1.1 (st.2.2.2.1.take st.1.2)).length ≤ CF * (2 * B st) ∧
      (encOption encBool st.2.2.2.2).length ≤ 2 := fun st => by
    have ht1 : (st.2.2.1.take st.1.2).length ≤ st.2.2.1.length := List.length_take_le' _ _
    have ht2 : (st.2.2.2.1.take st.1.2).length ≤ st.2.2.2.1.length := List.length_take_le' _ _
    refine ⟨?_, ?_, ?_⟩
    · have h := hCF (st.1.1, st.2.2.1.take st.1.2); simp only [encBits_apply] at h
      exact h.trans (Nat.mul_le_mul_left CF (by dsimp [B]; omega))
    · have h := hCF (st.1.1, st.2.2.2.1.take st.1.2); simp only [encBits_apply] at h
      exact h.trans (Nat.mul_le_mul_left CF (by dsimp [B]; omega))
    · cases st.2.2.2.2 <;> simp [encOption_none, encOption_some, encBool_apply]
  have hbrL_m := hbrL.mono (T' := fun st => CF * (2 * B st) + B st)
    (S' := fun st => CF * (2 * B st) + B st) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encB, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.1.take st.1.2))
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.2.1.take st.1.2))
      dsimp only [B] at hF1 hF2 ⊢; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.1.take st.1.2))
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.2.1.take st.1.2))
      dsimp only [B] at hF1 hF2 ⊢; omega)
  have hbrR_m := hbrR.mono (T' := fun st => CF * (2 * B st) + B st)
    (S' := fun st => CF * (2 * B st) + B st) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encB, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have : ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2)
      have : ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2)
      dsimp only [B] at hF1 hF2 ⊢; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have : ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2)
      have : ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2)
      dsimp only [B] at hF1 hF2 ⊢; omega)
  have hbrE_m := hbrE.mono (T' := fun st => CF * (2 * B st) + B st)
    (S' := fun st => CF * (2 * B st) + B st) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      have hdl := (hF_bd st).2.2; dsimp only [B]; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      have hdl := (hF_bd st).2.2; dsimp only [B]; omega)
  have hneL_m := hneL.mono (T' := fun st => CF * (2 * B st) + B st)
    (S' := fun st => CF * (2 * B st) + B st) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.1.take st.1.2))
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.2.1.take st.1.2))
      dsimp only [B] at hF1 hF2 ⊢; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.1.take st.1.2))
      have := List.length_take_le' st.1.2 (F st.1.1 (st.2.2.2.1.take st.1.2))
      dsimp only [B] at hF1 hF2 ⊢; omega)
  have hneR_m := hneR.mono (T' := fun st => CF * (2 * B st) + B st)
    (S' := fun st => CF * (2 * B st) + B st) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have : ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2)
      have : ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2)
      dsimp only [B] at hF1 hF2 ⊢; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      rcases hF_bd st with ⟨hF1, hF2, hdl⟩
      have := List.length_take_le' st.1.2 st.2.2.1; have := List.length_take_le' st.1.2 st.2.2.2.1
      have : ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.1.take st.1.2)).drop st.1.2)
      have : ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2).length ≤
          (F st.1.1 (st.2.2.2.1.take st.1.2)).length := by simp
      have := List.length_take_le' st.1.2 ((F st.1.1 (st.2.2.2.1.take st.1.2)).drop st.1.2)
      dsimp only [B] at hF1 hF2 ⊢; omega)
  have hstop_m := hstop.mono (T' := B) (S' := B) 128 (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      have := length_encNat_le_self st.1.2; have := length_encNat_le_self st.2.1.length
      have hdl := (hF_bd st).2.2; dsimp only [B]; omega) (fun st => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encSt]
      have := length_encNat_le_self st.1.2; have := length_encNat_le_self st.2.1.length
      have hdl := (hF_bd st).2.2; dsimp only [B]; omega)
  have hbody2 := hneR_m.ite hbrR_m hbrE_m
  have hbody := hneL_m.ite hbrL_m hbody2
  have hall := hstop_m.ite (ComputableInO.id' (encMid := encB)) hbody
  have hne_eq : ∀ u v : List Bool, (!decide (u = v)) = decide (u ≠ v) := fun u v => by
    by_cases h : u = v <;> simp [h]
  refine (hall.of_enc_eq fun st => by
    congr 1; dsimp only [Function.comp_apply, descendStepClamped]
    simp only [hne_eq, decide_eq_true_eq]).mono
      (64 * CF + 64) (fun st => ?_) (fun st => ?_) <;>
    · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, encB, encSt]
      have hdl := (hF_bd st).2.2
      set Y := B st
      have hB_ge : st.1.1 + st.1.2 + st.2.1.length + st.2.2.1.length + st.2.2.2.1.length ≤ Y := by
        dsimp only [Y, B]; omega
      have hRhs : (64 * CF + 64) * (Y + 1) =
          32 * (CF * (2 * Y)) + 64 * CF + 64 * Y + 64 := by ring
      rw [hRhs]
      split_ifs <;> omega

/-- **`O((m + 1) * (T + 1))` computability of `descendDisagreeClamped`**. -/
theorem computableInO_descendDisagreeClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × List Bool × List Bool × List Bool =>
        descendDisagreeClamped m F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary (encPair encBits (encPair encBits encBits))) encBool
      (fun q => (m q.1 + 1) * (T q.1 + 1) + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1) := by
  let encIn := encPair encUnary (encPair encBits (encPair encBits encBits))
  let encSt := encPair encBits (encPair encBits (encPair encBits (encOption encBool)))
  let encB := encPair (encPair encUnary encUnary) encSt
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hn_in := ComputableInO.fst encUnary (encPair encBits (encPair encBits encBits))
  have hrest := ComputableInO.snd encUnary (encPair encBits (encPair encBits encBits))
  have hr_in := (ComputableInO.fst encBits (encPair encBits encBits)).comp hrest
  have ha_in := (ComputableInO.snd encBits (encPair encBits encBits)).comp hrest
  have ha1_in := (ComputableInO.fst encBits encBits).comp ha_in
  have ha2_in := (ComputableInO.snd encBits encBits).comp ha_in
  have hmu_in := hm_u.comp hn_in
  have hmb_in := hm_comp.comp hn_in
  have hr_cl := computableInO_takeBits.comp (hr_in.prod hmu_in)
  have ha1_cl := computableInO_takeBits.comp (ha1_in.prod hmu_in)
  have ha2_cl := computableInO_takeBits.comp (ha2_in.prod hmu_in)
  have hcnt : ComputableInO (fun q : ℕ × List Bool × List Bool × List Bool =>
      m q.1 - (q.2.1.take (m q.1)).length) encIn encNat
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1) := by
    have hrl := ComputableInO.unaryToNat.comp (ComputableInO.bitsLengthUnary' hr_cl)
    refine (computableInO_natSub_linear.comp (hmb_in.prod hrl)).mono 64
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate]
        have h1 := hm_le q.1
        have h2 : (q.2.1.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        have h3 := length_encNat_le_self (m q.1)
        have h4 := (length_encNat_le_self (q.2.1.take (m q.1)).length).trans h2
        omega
  have hinit : ComputableInO
      (fun q : ℕ × List Bool × List Bool × List Bool =>
        ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1), q.2.2.2.take (m q.1), none)))
      encIn encB
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1.length + q.2.2.2.length + 1) := by
    have hnone := ComputableInO.constZero (encIn := encIn) (encMid := encOption encBool) none
    refine ((hn_in.prod hmu_in).prod (hr_cl.prod (ha1_cl.prod (ha2_cl.prod hnone)))).mono 128
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, encIn]
        have h1 := hm_le q.1
        omega
  have hstep := computableInO_descendStepClamped hF
  have hiter := ComputableInO.iterate hcnt hinit hstep
    (R := fun q => 16 * (T q.1 + 1)) (Q := fun q => 16 * (T q.1 + 1))
    (B := fun q => 64 * (T q.1 + 1))
    (fun q k _ => by
      rcases descendStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2.1 q.2.2.2 k with
        ⟨h1, h2, h3, h4, h5⟩
      have := hm_le q.1; rw [h1, h2]; omega)
    (fun q k _ => by
      rcases descendStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2.1 q.2.2.2 k with
        ⟨h1, h2, h3, h4, h5⟩
      have := hm_le q.1; rw [h1, h2]; omega)
    (fun q k _ => by
      rcases descendStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2.1 q.2.2.2 k with
        ⟨h1, h2, h3, h4, h5⟩
      have := hm_le q.1
      have hdl : (encOption encBool
          ((descendStepClamped F)^[k]
            ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1),
              q.2.2.2.take (m q.1), none))).2.2.2.2).length ≤ 2 := by
        cases ((descendStepClamped F)^[k] _).2.2.2.2 <;>
          simp [encOption_none, encOption_some, encBool_apply]
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, encB, encSt,
        h1, h2]
      omega)
  have hst_out := (ComputableInO.snd (encPair encUnary encUnary) encSt).comp hiter
  have hv_out := (ComputableInO.fst encBits (encPair encBits (encPair encBits
    (encOption encBool)))).comp hst_out
  have hst1_out := (ComputableInO.snd encBits (encPair encBits (encPair encBits
    (encOption encBool)))).comp hst_out
  have hx1_out := (ComputableInO.fst encBits (encPair encBits (encOption encBool))).comp hst1_out
  have hst2_out := (ComputableInO.snd encBits (encPair encBits (encOption encBool))).comp hst1_out
  have hx2_out := (ComputableInO.fst encBits (encOption encBool)).comp hst2_out
  have hdone_out := (ComputableInO.snd encBits (encOption encBool)).comp hst2_out
  have hdiag := (computableInO_diagLeafClamped hm_le hm_comp hF).comp (hn_in.prod hv_out)
  have heq1 := computableInO_eqWords_linear.comp (hx1_out.prod hdiag)
  have heq2 := computableInO_eqWords_linear.comp (hx2_out.prod hdiag)
  have hlex_out := computableInO_lexLT.comp (hx1_out.prod hx2_out)
  have hleaf := heq1.ite (ComputableInO.constZero true)
    (heq2.ite (ComputableInO.constZero false) hlex_out)
  have hfin := hdone_out.optionIsSome.ite (hdone_out.optionGetD false) hleaf
  have hopt_match : ∀ (o : Option Bool) (d : Bool),
      (if o.isSome = true then o.getD false else d) = match o with | some b => b | none => d := by
    intro o d; cases o <;> rfl
  refine (hfin.of_enc_eq fun q => by
    simp only [Function.comp_apply, descendDisagreeClamped, hopt_match, decide_eq_true_eq]).mono
      1024 (fun q => ?_) (fun q => ?_)
  · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, encIn, encSt]
    have hmT := hm_le q.1
    set c := m q.1 - (q.2.1.take (m q.1)).length
    have hcle : c ≤ m q.1 := Nat.sub_le _ _
    have hsq : ((encNat c).length + 1) ^ 2 ≤ 32 * (T q.1 + 1) :=
      (length_encNat_add_one_sq_le _).trans (by omega)
    have hmul : (c + 1) * (16 * (T q.1 + 1) + 64 * (T q.1 + 1) + ((encNat c).length + 1) ^ 2) ≤
        112 * ((m q.1 + 1) * (T q.1 + 1)) := by
      have h1 : 16 * (T q.1 + 1) + 64 * (T q.1 + 1) + ((encNat c).length + 1) ^ 2 ≤
          112 * (T q.1 + 1) := by omega
      calc (c + 1) * _ ≤ (m q.1 + 1) * (112 * (T q.1 + 1)) := Nat.mul_le_mul (by omega) h1
        _ = 112 * ((m q.1 + 1) * (T q.1 + 1)) := by ring
    have hstF := descendStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2.1 q.2.2.2 c
    have hdl : (encOption encBool
        ((descendStepClamped F)^[c]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1),
            q.2.2.2.take (m q.1), none))).2.2.2.2).length ≤ 2 := by
      cases ((descendStepClamped F)^[c] _).2.2.2.2 <;>
        simp [encOption_none, encOption_some, encBool_apply]
    have hdg : (diagLeafClamped m F q.1 ((descendStepClamped F)^[c]
        ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1),
          q.2.2.2.take (m q.1), none))).2.1).length ≤ m q.1 := by
      change (flipHead (ggmWalkClamped m F q.1 _ _)).length ≤ m q.1
      rw [length_flipHead]
      exact (ggmWalkStepClamped_inv F q.1 (m q.1) _ _ _).2.2.1
    have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h1 := hstF.1; have h2 := hstF.2.1
    have h3 := hstF.2.2.1; have h4 := hstF.2.2.2.1; have h5 := hstF.2.2.2.2
    rw [h1, h2]
    split_ifs <;> omega
  · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, encSt]
    have hmT := hm_le q.1
    set c := m q.1 - (q.2.1.take (m q.1)).length
    have hcle : c ≤ m q.1 := Nat.sub_le _ _
    have hnl : (encNat c).length ≤ T q.1 := (length_encNat_le_self _).trans (by omega)
    have hstF := descendStepClamped_inv F q.1 (m q.1) q.2.1 q.2.2.1 q.2.2.2 c
    have hdl : (encOption encBool
        ((descendStepClamped F)^[c]
          ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1),
            q.2.2.2.take (m q.1), none))).2.2.2.2).length ≤ 2 := by
      cases ((descendStepClamped F)^[c] _).2.2.2.2 <;>
        simp [encOption_none, encOption_some, encBool_apply]
    have hdg : (diagLeafClamped m F q.1 ((descendStepClamped F)^[c]
        ((q.1, m q.1), (q.2.1.take (m q.1), q.2.2.1.take (m q.1),
          q.2.2.2.take (m q.1), none))).2.1).length ≤ m q.1 := by
      change (flipHead (ggmWalkClamped m F q.1 _ _)).length ≤ m q.1
      rw [length_flipHead]
      exact (ggmWalkStepClamped_inv F q.1 (m q.1) _ _ _).2.2.1
    have h1 := hstF.1; have h2 := hstF.2.1
    have h3 := hstF.2.2.1; have h4 := hstF.2.2.2.1; have h5 := hstF.2.2.2.2
    rw [h1, h2]
    split_ifs <;> omega

/-! ### Clamped Pass-2 streaming walk along `π₁.node` -/

/-- State type for the Pass-2 streaming walk along `π₁.node`. -/
abbrev WalkStreamState :=
  ((ℕ × ℕ) × (List Bool × List Bool)) ×
    (List Bool × Option (List Bool × List Bool × List Bool))

/-- Canonical encoding of `WalkStreamState`. -/
@[expose] def encWalkStreamState : WalkStreamState ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits (encOption (encPair encBits (encPair encBits encBits))))

/-- One clamped streaming step for Pass 2. -/
@[expose] def walkDisagreeStepClamped (F : ℕ → List Bool → List Bool)
    (p : WalkStreamState × List Bool) : WalkStreamState :=
  let st := p.1
  let z := p.2
  let n := st.1.1.1
  let mVal := st.1.1.2
  let uPref := st.1.2.1
  let uRem := st.1.2.2
  let c := st.2.1
  let found := st.2.2
  if uRem.isEmpty || found.isSome then st
  else
    let b := uRem.headD false
    let out := F n (c.take mVal)
    let c₀ := out.take mVal
    let c₁ := (out.drop mVal).take mVal
    let uPref' := (uPref ++ [b]).take mVal
    let z' := z.take mVal
    if b then
      if z' ≠ c₀ then
        (((n, mVal), (uPref', uRem.tail)), (c₁, some (uPref.take mVal ++ [false], z', c₀)))
      else
        (((n, mVal), (uPref', uRem.tail)), (c₁, none))
    else
      (((n, mVal), (uPref', uRem.tail)), (c₀, none))

/-- Length-clamped single-pass streaming realization of Pass 2 (`walkDisagreeAux`). -/
@[expose] def walkDisagreeClamped (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (u₁ : List Bool) (d : ℕ) (zs₁ : List (List Bool)) (cInit : List Bool) :
    List Bool × Option (List Bool × List Bool × List Bool) :=
  let init : WalkStreamState :=
    (((n, m n), ((u₁.take (d + 1)).take (m n), (u₁.drop (d + 1)).take (m n))),
      (cInit.take (m n), none))
  let zsRem := (zs₁.drop (d + 1)).take (m n)
  (zsRem.foldl (fun s z => walkDisagreeStepClamped F (s, z)) init).2

private lemma walkStream_inv_general (F : ℕ → List Bool → List Bool)
    (st₀ : WalkStreamState) (zs : List (List Bool)) (j : ℕ) :
    let st := streamState st₀ (walkDisagreeStepClamped F) zs j
    st.1.1.1 = st₀.1.1.1 ∧ st.1.1.2 = st₀.1.1.2 ∧
    (st = st₀ ∨
      (st.1.2.1.length ≤ st₀.1.1.2 ∧ st.1.2.2.length ≤ st₀.1.2.2.length ∧
       st.2.1.length ≤ st₀.1.1.2 ∧
       match st.2.2 with
       | none => True
       | some (r, a₁, a₂) =>
         r.length ≤ st₀.1.1.2 + 1 ∧ a₁.length ≤ st₀.1.1.2 ∧ a₂.length ≤ st₀.1.1.2)) := by
  have haux : ∀ (l : List (List Bool)) (st : WalkStreamState),
      st.1.1.1 = st₀.1.1.1 → st.1.1.2 = st₀.1.1.2 →
      (st = st₀ ∨
        (st.1.2.1.length ≤ st₀.1.1.2 ∧ st.1.2.2.length ≤ st₀.1.2.2.length ∧
         st.2.1.length ≤ st₀.1.1.2 ∧
         match st.2.2 with
         | none => True
         | some (r, a₁, a₂) =>
           r.length ≤ st₀.1.1.2 + 1 ∧ a₁.length ≤ st₀.1.1.2 ∧ a₂.length ≤ st₀.1.1.2)) →
      let res := l.foldl (fun s z => walkDisagreeStepClamped F (s, z)) st
      res.1.1.1 = st₀.1.1.1 ∧ res.1.1.2 = st₀.1.1.2 ∧
      (res = st₀ ∨
        (res.1.2.1.length ≤ st₀.1.1.2 ∧ res.1.2.2.length ≤ st₀.1.2.2.length ∧
         res.2.1.length ≤ st₀.1.1.2 ∧
         match res.2.2 with
         | none => True
         | some (r, a₁, a₂) =>
           r.length ≤ st₀.1.1.2 + 1 ∧ a₁.length ≤ st₀.1.1.2 ∧ a₂.length ≤ st₀.1.1.2)) := by
    intro l
    induction l with
    | nil => intro st h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons z l ih =>
      intro st h1 h2 h3
      rw [List.foldl_cons]
      have hur : st.1.2.2.length ≤ st₀.1.2.2.length := by
        rcases h3 with rfl | ⟨_, h, _, _⟩
        · exact le_rfl
        · exact h
      refine ih _ ?_ ?_ ?_
      · dsimp only [walkDisagreeStepClamped]
        split_ifs <;> exact h1
      · dsimp only [walkDisagreeStepClamped]
        split_ifs <;> exact h2
      · dsimp only [walkDisagreeStepClamped]
        split_ifs
        · exact h3
        · right
          refine ⟨by rw [← h2]; exact List.length_take_le _ _,
            by simp only [List.length_tail]; omega,
            by rw [← h2]; exact List.length_take_le _ _,
            ⟨by simp only [List.length_append, List.length_singleton]
                have := List.length_take_le st.1.1.2 st.1.2.1; omega,
             by rw [← h2]; exact List.length_take_le _ _,
             by rw [← h2]; exact List.length_take_le _ _⟩⟩
        all_goals
          exact Or.inr ⟨by rw [← h2]; exact List.length_take_le _ _,
            by simp only [List.length_tail]; omega,
            by rw [← h2]; exact List.length_take_le _ _, trivial⟩
  exact haux (zs.take j) st₀ rfl rfl (Or.inl rfl)

/-- Output component length bounds for `walkDisagreeClamped`. -/
theorem walkDisagreeClamped_lens (m : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (n : ℕ) (u₁ : List Bool) (d : ℕ) (zs₁ : List (List Bool)) (cInit : List Bool) :
    let res := walkDisagreeClamped m F n u₁ d zs₁ cInit
    res.1.length ≤ m n ∧
    match res.2 with
    | none => True
    | some (r, a₁, a₂) => r.length ≤ m n + 1 ∧ a₁.length ≤ m n ∧ a₂.length ≤ m n := by
  let st₀ : WalkStreamState :=
    (((n, m n), ((u₁.take (d + 1)).take (m n), (u₁.drop (d + 1)).take (m n))),
      (cInit.take (m n), none))
  let zsRem := (zs₁.drop (d + 1)).take (m n)
  have h := walkStream_inv_general F st₀ zsRem zsRem.length
  have hfold : streamState st₀ (walkDisagreeStepClamped F) zsRem zsRem.length =
      zsRem.foldl (fun s z => walkDisagreeStepClamped F (s, z)) st₀ := by simp [streamState]
  rw [hfold] at h
  dsimp only [walkDisagreeClamped]
  rcases h.2.2 with heq | ⟨_, _, hc, hfd⟩
  · rw [heq]; exact ⟨List.length_take_le _ _, trivial⟩
  · exact ⟨hc, hfd⟩

/-- Exactness of `walkDisagreeClamped` on valid inputs. -/
theorem walkDisagreeClamped_eq {m : ℕ → ℕ} {F : ℕ → List Bool → List Bool} {n : ℕ}
    (hF : ∀ x, x.length = m n → (F n x).length = 2 * m n)
    {u₁ cInit : List Bool} {d : ℕ} {zs₁ : List (List Bool)}
    (hu : u₁.length < m n) (hd : d < u₁.length)
    (hzlen : zs₁.length = m n) (hz : ∀ z ∈ zs₁, z.length = m n) (hc : cInit.length = m n) :
    walkDisagreeClamped m F n u₁ d zs₁ cInit =
      walkDisagreeAux (m n) (F n) u₁ zs₁ (d + 1) (u₁.length - (d + 1)) cInit none := by
  have hfold_idle : ∀ (l : List (List Bool)) (st : WalkStreamState),
      (st.1.2.2.isEmpty || st.2.2.isSome) = true →
      l.foldl (fun s z => walkDisagreeStepClamped F (s, z)) st = st := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons z l ih =>
      intro st hidle
      rw [List.foldl_cons]
      have hs : walkDisagreeStepClamped F (st, z) = st := by
        dsimp only [walkDisagreeStepClamped]; rw [hidle]; rfl
      rw [hs, ih st hidle]
  have haux : ∀ rem i c, i + rem = u₁.length → c.length = m n →
      ((zs₁.drop i).foldl (fun s z => walkDisagreeStepClamped F (s, z))
        (((n, m n), (u₁.take i, u₁.drop i)), (c, none))).2 =
      walkDisagreeAux (m n) (F n) u₁ zs₁ i rem c none := by
    intro rem
    induction rem with
    | zero =>
      intro i c hi _
      rw [walkDisagreeAux_zero, hfold_idle]
      simp [List.drop_eq_nil_iff.mpr (by omega : u₁.length ≤ i)]
    | succ rem ih =>
      intro i c hi hclen
      have hilt : i < u₁.length := by omega
      have hiz : i < zs₁.length := by omega
      have hu_drop : u₁.drop i = u₁[i]'hilt :: u₁.drop (i + 1) :=
        List.drop_eq_getElem_cons hilt
      have hz_drop : zs₁.drop i = zs₁[i]'hiz :: zs₁.drop (i + 1) :=
        List.drop_eq_getElem_cons hiz
      have hzi_len : (zs₁[i]'hiz).length = m n := hz _ (List.getElem_mem hiz)
      have hFlen : (F n c).length = 2 * m n := hF c hclen
      have hc0_len : ((F n c).take (m n)).length = m n := by simp [hFlen]; omega
      have hc1_len : ((F n c).drop (m n)).length = m n := by simp [hFlen]; omega
      have hup_succ : u₁.take i ++ [u₁[i]'hilt] = u₁.take (i + 1) :=
        (List.take_succ_eq_append_getElem hilt).symm
      have hup_len : (u₁.take (i + 1)).length ≤ m n :=
        (List.length_take_le' _ _).trans hu.le
      have hget_u : u₁.getD i false = u₁[i]'hilt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
      have hget_z : zs₁.getD i [] = zs₁[i]'hiz := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiz, Option.getD_some]
      rw [hz_drop, List.foldl_cons]
      have hstep_eq : walkDisagreeStepClamped F
          ((((n, m n), (u₁.take i, u₁.drop i)), (c, none)), zs₁[i]'hiz) =
          if u₁[i]'hilt then
            if zs₁[i]'hiz ≠ (F n c).take (m n) then
              (((n, m n), (u₁.take (i + 1), u₁.drop (i + 1))),
                ((F n c).drop (m n), some (u₁.take i ++ [false], zs₁[i]'hiz, (F n c).take (m n))))
            else
              (((n, m n), (u₁.take (i + 1), u₁.drop (i + 1))), ((F n c).drop (m n), none))
          else
            (((n, m n), (u₁.take (i + 1), u₁.drop (i + 1))), ((F n c).take (m n), none)) := by
        dsimp only [walkDisagreeStepClamped]
        rw [hu_drop]
        have hup_i : (u₁.take i).length ≤ m n := (List.length_take_le' _ _).trans hu.le
        simp only [List.isEmpty_cons, Option.isSome_none, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, List.headD_cons, List.tail_cons, List.take_of_length_le hclen.le,
          List.take_of_length_le hc1_len.le, List.take_of_length_le hzi_len.le, hup_succ,
          List.take_of_length_le hup_len, List.take_of_length_le hup_i]
      rw [hstep_eq]
      change _ = (let out := F n c
        let c₀ := out.take (m n)
        let c₁ := out.drop (m n)
        if u₁.getD i false = true then
          let z := zs₁.getD i []
          if z ≠ c₀ then
            walkDisagreeAux (m n) (F n) u₁ zs₁ (i + 1) rem c₁
              (some (u₁.take i ++ [false], z, c₀))
          else walkDisagreeAux (m n) (F n) u₁ zs₁ (i + 1) rem c₁ none
        else walkDisagreeAux (m n) (F n) u₁ zs₁ (i + 1) rem c₀ none)
      dsimp only
      rw [hget_u, hget_z]
      cases u₁[i]'hilt
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) ((F n c).take (m n)) (by omega) hc0_len
      · simp only [↓reduceIte]
        by_cases hne : zs₁[i]'hiz ≠ (F n c).take (m n)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hne),
            ite_eq_left_of_eq_true _ _ (eq_true hne), hfold_idle]
          · cases rem with
            | zero => rfl
            | succ rem => rfl
          · simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
          exact ih (i + 1) ((F n c).drop (m n)) (by omega) hc1_len
  unfold walkDisagreeClamped
  dsimp only
  have h1 : (u₁.take (d + 1)).length ≤ m n := (List.length_take_le' _ _).trans hu.le
  have h2 : (u₁.drop (d + 1)).length ≤ m n := by simp; omega
  have h3 : (zs₁.drop (d + 1)).length ≤ m n := by simp [hzlen]
  rw [List.take_of_length_le h1, List.take_of_length_le h2, List.take_of_length_le hc.le,
    List.take_of_length_le h3]
  exact haux (u₁.length - (d + 1)) (d + 1) cInit (by omega) hc

private lemma sum_elem_len_le_encList_walk (l : List (List Bool)) :
    ∑ j ∈ Finset.range l.length, (l[j]!.length + 1) ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
    omega

private lemma length_encList_drop_le_walk (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.drop k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with | zero => simp | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

private lemma length_encList_take_le_walk (l : List (List Bool)) (k : ℕ) :
    (encList encBits (l.take k)).length ≤ (encList encBits l).length := by
  induction l generalizing k with
  | nil => simp [encList_nil]
  | cons a l ih =>
    cases k with | zero => simp [encList_nil] | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      exact Nat.add_le_add_left (ih k) _

private lemma length_encWalkStreamState_le {n mVal : ℕ} {st : WalkStreamState}
    (h1 : st.1.1.1 = n) (h2 : st.1.1.2 = mVal)
    (h3 : st.1.2.1.length ≤ mVal) (h4 : st.1.2.2.length ≤ mVal) (h5 : st.2.1.length ≤ mVal)
    (h6 : match st.2.2 with
      | none => True
      | some (r, a₁, a₂) => r.length ≤ mVal + 1 ∧ a₁.length ≤ mVal ∧ a₂.length ≤ mVal) :
    (encWalkStreamState st).length ≤ 32 * (n + mVal + 1) := by
  rcases st with ⟨⟨⟨n', m'⟩, ⟨up, ur⟩⟩, ⟨cx, fd⟩⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1; subst h2
  have hfd : (encOption (encPair encBits (encPair encBits encBits)) fd).length ≤ 8 * m' + 10 := by
    cases fd with
    | none => simp [encOption_none]
    | some val =>
      rcases val with ⟨r, a₁, a₂⟩
      rcases h6 with ⟨hr, ha1, ha2⟩
      simp only [encOption_some, List.length_cons, length_encPair, encBits_apply]
      omega
  change (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    (encPair encBits (encOption (encPair encBits (encPair encBits encBits)))) _).length ≤ _
  simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
  omega

private lemma length_encWalkStreamState_stream_le (F : ℕ → List Bool → List Bool)
    (st₀ : WalkStreamState) (zs : List (List Bool)) (j : ℕ) :
    (encWalkStreamState (streamState st₀ (walkDisagreeStepClamped F) zs j)).length ≤
      (encWalkStreamState st₀).length + 32 * (st₀.1.1.1 + st₀.1.1.2 + 1) := by
  rcases walkStream_inv_general F st₀ zs j with ⟨h1, h2, h3⟩
  rcases h3 with heq | ⟨hup, hur, hc, hfd⟩
  · rw [heq]; omega
  · set st := streamState st₀ (walkDisagreeStepClamped F) zs j
    have hfd_len : (encOption (encPair encBits (encPair encBits encBits)) st.2.2).length ≤
        8 * st₀.1.1.2 + 10 := by
      cases hfd_eq : st.2.2 with
      | none => simp [encOption_none]
      | some val =>
        rw [hfd_eq] at hfd
        rcases val with ⟨r, a₁, a₂⟩
        rcases hfd with ⟨hr, ha1, ha2⟩
        simp only [encOption_some, List.length_cons, length_encPair, encBits_apply]
        omega
    have hur0 : 2 * st₀.1.2.2.length ≤ (encWalkStreamState st₀).length := by
      change 2 * st₀.1.2.2.length ≤
        (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
          (encPair encBits (encOption (encPair encBits (encPair encBits encBits)))) st₀).length
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
      omega
    change (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
      (encPair encBits (encOption (encPair encBits (encPair encBits encBits)))) st).length ≤ _
    simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, h1, h2]
    omega

private theorem computableInO_walkDisagreeStepClamped {T : ℕ → ℕ}
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO (walkDisagreeStepClamped F)
      (encPair encWalkStreamState encBits) encWalkStreamState
      (fun p => T p.1.1.1.1 + (encWalkStreamState p.1).length + p.2.length + 1)
      (fun p => T p.1.1.1.1 + (encWalkStreamState p.1).length + p.2.length + 1) := by
  let encS := encWalkStreamState
  let encOut := encPair encBits (encOption (encPair encBits (encPair encBits encBits)))
  obtain ⟨CF, hCF⟩ := hF.length_le
  have hs := ComputableInO.fst encS encBits
  have hz := ComputableInO.snd encS encBits
  have hL := (ComputableInO.fst (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    encOut).comp hs
  have hR := (ComputableInO.snd (encPair (encPair encUnary encUnary) (encPair encBits encBits))
    encOut).comp hs
  have hnm := (ComputableInO.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp hL
  have hupr := (ComputableInO.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp hL
  have hn := (ComputableInO.fst encUnary encUnary).comp hnm
  have hm := (ComputableInO.snd encUnary encUnary).comp hnm
  have hup := (ComputableInO.fst encBits encBits).comp hupr
  have hur := (ComputableInO.snd encBits encBits).comp hupr
  have hc := (ComputableInO.fst encBits
    (encOption (encPair encBits (encPair encBits encBits)))).comp hR
  have hfd := (ComputableInO.snd encBits
    (encOption (encPair encBits (encPair encBits encBits)))).comp hR
  have hstop := ComputableInO.or' (computableInO_bitsIsEmpty.comp hur) hfd.optionIsSome
  have hb := (computableInO_bitsHeadD false).comp hur
  have hurt := computableInO_bitsTail.comp hur
  have hout := hF.comp (hn.prod (computableInO_takeBits.comp (hc.prod hm)))
  have hc0 := computableInO_takeBits.comp (hout.prod hm)
  have hc1 := computableInO_takeBits.comp ((computableInO_dropBits.comp (hout.prod hm)).prod hm)
  have hbsing :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid :=
      encBits) fun b => [b]).inO_one).comp_linear hb
  have hup' := computableInO_takeBits.comp ((ComputableInO.bitsAppend' hup hbsing).prod hm)
  have hz' := computableInO_takeBits.comp (hz.prod hm)
  have hne := ComputableInO.not' (computableInO_eqWords_linear.comp (hz'.prod hc0))
  have hupf := ComputableInO.bitsAppend' (computableInO_takeBits.comp (hup.prod hm))
    (ComputableInO.constZero (encIn := encPair encS encBits) (encMid := encBits) [false])
  have hsome_fd := ComputableInO.some'.comp_linear (hupf.prod (hz'.prod hc0))
  have hnone_fd := ComputableInO.constZero (encIn := encPair encS encBits)
    (encMid := encOption (encPair encBits (encPair encBits encBits))) none
  have hL' := hnm.prod (hup'.prod hurt)
  have hst_hit := hL'.prod (hc1.prod hsome_fd)
  have hst_ok := hL'.prod (hc1.prod hnone_fd)
  have hst_f := hL'.prod (hc0.prod hnone_fd)
  have hbody := hb.ite (hne.ite hst_hit hst_ok) hst_f
  have hall := hstop.ite hs hbody
  have hne_eq : ∀ u v : List Bool, (!decide (u = v)) = decide (u ≠ v) := fun u v => by
    by_cases h : u = v <;> simp [h]
  refine (hall.of_enc_eq fun p => by
    congr 1; dsimp only [Function.comp_apply, walkDisagreeStepClamped]
    simp only [hne_eq, decide_eq_true_eq]).mono
      (512 * CF + 1024) (fun p => ?_) (fun p => ?_) <;>
    · have hS_parts : p.1.1.1.1 + p.1.1.1.2 + p.1.1.2.1.length + p.1.1.2.2.length +
          p.1.2.1.length +
          (encOption (encPair encBits (encPair encBits encBits)) p.1.2.2).length ≤
          (encWalkStreamState p.1).length := by
        change _ ≤ (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits))
          (encPair encBits (encOption (encPair encBits (encPair encBits encBits)))) p.1).length
        simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
        omega
      simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, List.length_append, List.length_singleton, encS, encOut]
      set Y := T p.1.1.1.1 + (encWalkStreamState p.1).length + p.2.length + 1
      have hc_cl : (p.1.2.1.take p.1.1.1.2).length ≤ p.1.2.1.length := List.length_take_le' _ _
      have hFlen : (F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).length ≤ CF * (2 * Y) := by
        have h := hCF (p.1.1.1.1, p.1.2.1.take p.1.1.1.2)
        simp only [encBits_apply] at h
        exact h.trans (Nat.mul_le_mul_left CF (by omega))
      have hc0_le : ((F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).take p.1.1.1.2).length ≤
          (F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).length := List.length_take_le' _ _
      have hc1d_le : ((F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).drop p.1.1.1.2).length ≤
          (F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).length := by simp
      have hc1_le : (((F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).drop p.1.1.1.2).take
          p.1.1.1.2).length ≤ ((F p.1.1.1.1 (p.1.2.1.take p.1.1.1.2)).drop p.1.1.1.2).length :=
        List.length_take_le' _ _
      have hup1 : ((p.1.1.2.1 ++ [p.1.1.2.2.headD false]).take p.1.1.1.2).length ≤
          p.1.1.2.1.length + 1 := (List.length_take_le' _ _).trans (by simp)
      have hup2 : (p.1.1.2.1.take p.1.1.1.2).length ≤ p.1.1.2.1.length := List.length_take_le' _ _
      have hurt_le : p.1.1.2.2.tail.length ≤ p.1.1.2.2.length := by simp
      have hz_le : (p.2.take p.1.1.1.2).length ≤ p.2.length := List.length_take_le' _ _
      have hRhs : (512 * CF + 1024) * (Y + 1) =
          256 * (CF * (2 * Y)) + 512 * CF + 1024 * Y + 1024 := by ring
      rw [hRhs]
      split_ifs <;> omega

private theorem computableInO_walkStreamPair {T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun p : WalkStreamState × List (List Bool) =>
        (p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1).2)
      (encPair encWalkStreamState (encList encBits))
      (encPair encBits (encOption (encPair encBits (encPair encBits encBits))))
      (fun p => (p.2.length + 1) * (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 +
        p.1.1.1.2 + 1) + (encList encBits p.2).length)
      (fun p => T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        (encList encBits p.2).length + 1) := by
  let encOut := encPair encBits (encOption (encPair encBits (encPair encBits encBits)))
  have hnextO := computableInO_walkDisagreeStepClamped hF
  have hfinO : ComputableInO (fun st : WalkStreamState => st.2) encWalkStreamState encOut
      (fun st => (encWalkStreamState st).length + 1)
      (fun st => (encWalkStreamState st).length + 1) :=
    (ComputableInO.snd (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encOut).mono
      2 (fun _ => by simp only [encWalkStreamState, encOut]; omega)
      (fun _ => by simp only [encWalkStreamState, encOut]; omega)
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encPair encWalkStreamState encBits)
      (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO hfinO
  let D := 128 * (cN + cE + 1)
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : WalkStreamState × List (List Bool) =>
      (p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1).2)
    (encIn := encPair encWalkStreamState (encList encBits)) (encOut := encOut)
    (encA := encBits) (encS := encWalkStreamState) (encE := encUnit) (encF := encOut)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun p => by simp [streamEmit_const_nil, streamState, encUnit_apply])
    (roundCost := fun p j =>
      D * (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        p.2[j]!.length + 1))
    (sMax := fun p =>
      D * (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
        (encList encBits p.2).length + 1))
    (lMax := fun p =>
      (encWalkStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
        (encList encBits p.2).length)
    (fun p j hj => by
      have hi0 := walkStream_inv_general F p.1 p.2 j
      have hl0 := length_encWalkStreamState_stream_le F p.1 p.2 j
      have hl1 := length_encWalkStreamState_stream_le F p.1 p.2 (j + 1)
      have hget : p.2[j]! = p.2[j] := by simp [hj]
      simp only [length_encPair, encBits_apply, hi0.1, hget, D]
      nlinarith)
    (fun p j hj => by
      have hi0 := walkStream_inv_general F p.1 p.2 j
      have hl0 := length_encWalkStreamState_stream_le F p.1 p.2 j
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [hi0.1, D]
      nlinarith)
    (fun p j _ => by
      have hl0 := length_encWalkStreamState_stream_le F p.1 p.2 j
      omega)
    (fun p j hj => by
      have ha : p.2[j].length ≤ (encList encBits p.2).length :=
        length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply]; omega)
  rcases hc with ⟨kC, SC, hfinC, tmC, htmC⟩
  refine ComputableInO.of_bounds
    ⟨kC, SC, hfinC, tmC, fun p => (htmC p).computesInTimeAndSpace⟩
    ((c + 1) * (64 * cF + 64 * D + 256) + 1) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have hsum_el := sum_elem_len_le_encList_walk p.2
    set B := T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 + 1
    have hsum_le : ∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1) ≤
        D * (p.2.length * B + (encList encBits p.2).length) := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left D ?_
      calc ∑ j ∈ Finset.range p.2.length, (B - 1 + p.2[j]!.length + 1)
          = (∑ _j ∈ Finset.range p.2.length, B) +
            (∑ j ∈ Finset.range p.2.length, p.2[j]!.length) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by omega
        _ ≤ p.2.length * B + (encList encBits p.2).length := by
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
              refine Nat.add_le_add_left ?_ _
              exact (Finset.sum_le_sum fun j _ => Nat.le_succ _).trans hsum_el
    have hsum_eq :
        ∑ j ∈ Finset.range p.2.length,
          D * (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            p.2[j]!.length + 1) =
        ∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1) :=
      rfl
    have hstF := length_encWalkStreamState_stream_le F p.1 p.2 p.2.length
    have hB_le : B ≤ (p.2.length + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
    have hPB_le : p.2.length * B ≤ (p.2.length + 1) * B :=
      Nat.mul_le_mul_right B (Nat.le_succ _)
    set P := (p.2.length + 1) * B
    have hB_def : T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 + 1 = B :=
      rfl
    simp only [length_encPair]
    rw [hsum_eq]
    have hinner :
        cF * ((encWalkStreamState (streamState p.1 (walkDisagreeStepClamped F) p.2
          p.2.length)).length + 1 + 1) +
        (2 * (encWalkStreamState p.1).length + 1 + (encList encBits p.2).length) +
        (∑ j ∈ Finset.range p.2.length, D * (B - 1 + p.2[j]!.length + 1)) +
        ((encWalkStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
          (encList encBits p.2).length) + 1 ≤
        (64 * cF + 64 * D + 256) * (P + (encList encBits p.2).length + 1) := by
      nlinarith
    calc c * _ ≤ (c + 1) * ((64 * cF + 64 * D + 256) * _) := Nat.mul_le_mul (Nat.le_succ c) hinner
      _ = ((c + 1) * (64 * cF + 64 * D + 256)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ ((c + 1) * (64 * cF + 64 * D + 256) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hstF := length_encWalkStreamState_stream_le F p.1 p.2 p.2.length
    have hinner :
        cF * ((encWalkStreamState (streamState p.1 (walkDisagreeStepClamped F) p.2
          p.2.length)).length + 1 + 1) +
        D * (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
          (encList encBits p.2).length + 1) +
        ((encWalkStreamState p.1).length + 32 * (p.1.1.1.1 + p.1.1.1.2 + 1) +
          (encList encBits p.2).length) + 1 ≤
        (64 * cF + 64 * D + 256) *
          (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            (encList encBits p.2).length + 1 + 1) := by
      nlinarith
    calc c * _ ≤ (c + 1) * ((64 * cF + 64 * D + 256) * _) := Nat.mul_le_mul (Nat.le_succ c) hinner
      _ = ((c + 1) * (64 * cF + 64 * D + 256)) * _ := (Nat.mul_assoc ..).symm
      _ ≤ ((c + 1) * (64 * cF + 64 * D + 256) + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · have hstF := length_encWalkStreamState_stream_le F p.1 p.2 p.2.length
    have hout_le :
        (encOut (p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1).2).length ≤
        (encWalkStreamState
          (streamState p.1 (walkDisagreeStepClamped F) p.2 p.2.length)).length := by
      have hst_eq : streamState p.1 (walkDisagreeStepClamped F) p.2 p.2.length =
          p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1 := by
        simp [streamState]
      rw [hst_eq]
      change (encOut (p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1).2).length ≤
        (encPair (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encOut _).length
      simp only [length_encPair]
      omega
    have hinner : (encOut (p.2.foldl (fun s z => walkDisagreeStepClamped F (s, z)) p.1).2).length ≤
        (64 * cF + 64 * D + 256) *
          (T p.1.1.1.1 + (encWalkStreamState p.1).length + p.1.1.1.1 + p.1.1.1.2 +
            (encList encBits p.2).length + 1 + 1) := by
      nlinarith
    exact hinner.trans (Nat.mul_le_mul_right _ (by nlinarith))

/-- **`O((m + 1) * (T + 1))` streaming computability of `walkDisagreeClamped`**. -/
theorem computableInO_walkDisagreeClamped {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ComputableInO
      (fun q : ℕ × List Bool × ℕ × List (List Bool) × List Bool =>
        walkDisagreeClamped m F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encPair encUnary (encPair encBits (encPair encUnary (encPair (encList encBits) encBits))))
      (encPair encBits (encOption (encPair encBits (encPair encBits encBits))))
      (fun q => (m q.1 + 1) * (T q.1 + 1) + q.2.1.length + q.2.2.1 +
        (encList encBits q.2.2.2.1).length + q.2.2.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1 +
        (encList encBits q.2.2.2.1).length + q.2.2.2.2.length + 1) := by
  let encS := encWalkStreamState
  let encIn := encPair encUnary (encPair encBits (encPair encUnary
    (encPair (encList encBits) encBits)))
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hgPair := computableInO_walkStreamPair hF
  have hn_in := ComputableInO.fst encUnary (encPair encBits (encPair encUnary
    (encPair (encList encBits) encBits)))
  have hr1 := ComputableInO.snd encUnary (encPair encBits (encPair encUnary
    (encPair (encList encBits) encBits)))
  have hu_in := (ComputableInO.fst encBits (encPair encUnary
    (encPair (encList encBits) encBits))).comp hr1
  have hr2 := (ComputableInO.snd encBits (encPair encUnary
    (encPair (encList encBits) encBits))).comp hr1
  have hd_in := (ComputableInO.fst encUnary (encPair (encList encBits) encBits)).comp hr2
  have hr3 := (ComputableInO.snd encUnary (encPair (encList encBits) encBits)).comp hr2
  have hzs_in := (ComputableInO.fst (encList encBits) encBits).comp hr3
  have hc_in := (ComputableInO.snd (encList encBits) encBits).comp hr3
  have hmu_in := hm_u.comp hn_in
  have hd1 := ComputableInO.unarySucc'.comp hd_in
  have hup := computableInO_takeBits.comp
    ((computableInO_takeBits.comp (hu_in.prod hd1)).prod hmu_in)
  have hur := computableInO_takeBits.comp
    ((computableInO_dropBits.comp (hu_in.prod hd1)).prod hmu_in)
  have hc_cl := computableInO_takeBits.comp (hc_in.prod hmu_in)
  have hnone := ComputableInO.constZero (encIn := encIn)
    (encMid := encOption (encPair encBits (encPair encBits encBits))) none
  have hinit_q := ((hn_in.prod hmu_in).prod (hup.prod hur)).prod (hc_cl.prod hnone)
  have hzs_rem := ComputableInO.take' (ComputableInO.drop' hzs_in hd1) hmu_in
  have hprep : ComputableInO
      (fun q : ℕ × List Bool × ℕ × List (List Bool) × List Bool =>
        ((((q.1, m q.1), ((q.2.1.take (q.2.2.1 + 1)).take (m q.1),
          (q.2.1.drop (q.2.2.1 + 1)).take (m q.1))), (q.2.2.2.2.take (m q.1), none)),
          (q.2.2.2.1.drop (q.2.2.1 + 1)).take (m q.1)))
      encIn (encPair encS (encList encBits))
      (fun q => T q.1 + q.2.1.length + q.2.2.1 +
        (encList encBits q.2.2.2.1).length + q.2.2.2.2.length + 1)
      (fun q => T q.1 + q.2.1.length + q.2.2.1 +
        (encList encBits q.2.2.2.1).length + q.2.2.2.2.length + 1) := by
    refine (hinit_q.prod hzs_rem).mono 256 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate, encIn]
        have hmT := hm_le q.1
        have hzd := length_encList_drop_le_walk q.2.2.2.1 (q.2.2.1 + 1)
        have hzt := (length_encList_take_le_walk _ (m q.1)).trans hzd
        have hut : (q.2.1.take (q.2.2.1 + 1)).length ≤ q.2.1.length := List.length_take_le' _ _
        have hud : (q.2.1.drop (q.2.2.1 + 1)).length ≤ q.2.1.length := by simp
        have h1 : ((q.2.1.take (q.2.2.1 + 1)).take (m q.1)).length ≤ m q.1 :=
          List.length_take_le _ _
        have h2 : ((q.2.1.drop (q.2.2.1 + 1)).take (m q.1)).length ≤ m q.1 :=
          List.length_take_le _ _
        have h3 : (q.2.2.2.2.take (m q.1)).length ≤ m q.1 := List.length_take_le _ _
        omega
  refine ((hgPair.comp hprep).of_enc_eq fun _ => rfl).mono 1024 (fun q => ?_) (fun q => ?_) <;>
    · dsimp only
      have hmT := hm_le q.1
      set st0 : WalkStreamState :=
        (((q.1, m q.1), ((q.2.1.take (q.2.2.1 + 1)).take (m q.1),
          (q.2.1.drop (q.2.2.1 + 1)).take (m q.1))), (q.2.2.2.2.take (m q.1), none))
      have hst0 : (encWalkStreamState st0).length ≤ 32 * (T q.1 + 1) :=
        (length_encWalkStreamState_le (n := q.1) (mVal := m q.1) rfl rfl (List.length_take_le _ _)
          (List.length_take_le _ _) (List.length_take_le _ _) trivial).trans (by omega)
      have hrem_len : ((q.2.2.2.1.drop (q.2.2.1 + 1)).take (m q.1)).length ≤ m q.1 :=
        List.length_take_le _ _
      have hrem_enc : (encList encBits ((q.2.2.2.1.drop (q.2.2.1 + 1)).take (m q.1))).length ≤
          (encList encBits q.2.2.2.1).length :=
        (length_encList_take_le_walk _ _).trans (length_encList_drop_le_walk _ _)
      have hmul : (((q.2.2.2.1.drop (q.2.2.1 + 1)).take (m q.1)).length + 1) *
          (T q.1 + (encWalkStreamState st0).length + q.1 + m q.1 + 1) ≤
          64 * ((m q.1 + 1) * (T q.1 + 1)) := by
        calc _ ≤ (m q.1 + 1) * (64 * (T q.1 + 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 64 * ((m q.1 + 1) * (T q.1 + 1)) := by ring
      have hTle : T q.1 + 1 ≤ (m q.1 + 1) * (T q.1 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega

end

end CslibFrontier.Complexity
