/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Kolmogorov.MKtP
public import Mathlib.Data.ENat.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound

/-!
# Randomized, Zero-Error, and Nondeterministic Time-Bounded Kolmogorov Complexity

This module extends the multi-tape universal Turing machine framework with a clocked two-input
evaluator `universalTM2EvalFor` supporting an explicit bottom (`⊥`) output symbol, and defines
three standard variants of Levin's time-bounded Kolmogorov complexity `Kt`:

- `randLevinKt` (`rKt`): randomized time-bounded Kolmogorov complexity, requiring a program `p`
  and step budget `s > 0` whose two-input evaluation on a uniform random string `w ∈ {0,1}^s`
  outputs `x` within `s` steps with probability at least `2/3`.
- `zeroErrLevinKt` (`zKt`): zero-error time-bounded Kolmogorov complexity, additionally requiring
  every `w ∈ {0,1}^s` to output either `x` or `⊥` within `s` steps.
- `nondetLevinKt` (`nKt`): nondeterministic time-bounded Kolmogorov complexity, requiring some
  witness `w ∈ {0,1}^s` to output `x` and every `w ∈ {0,1}^s` to output either `x` or `⊥` within
  `s` steps.

## Main results

- `computableInPolyTime_universalTM2EvalFor`: polynomial-time computability of the clocked
  two-input universal evaluator.
- `length_le_of_universalTM2EvalFor` and `universalTM2EvalFor_eq_of_take`: bounded output length
  and prefix-independence for clocked universal runs.
- `randLevinKt_le_natCast_iff`, `zeroErrLevinKt_le_natCast_iff`, `nondetLevinKt_le_natCast_iff`,
  and `nondetLevinKt_le_natCast_iff_two_pow`: threshold characterizations.
- `randLevinKt_le_zeroErrLevinKt`, `nondetLevinKt_le_zeroErrLevinKt`, and
  `zeroErrLevinKt_le_levinKt_add_one`: fundamental comparison inequalities.
- `eq_of_nondetLevinKt_witness`, `encard_setOf_nondetLevinKt_le_lt`, and
  `encard_setOf_zeroErrLevinKt_le_lt`: unique-target and counting bounds showing that strictly
  fewer than `2^(n - 1)` strings of length `n ≥ 2` have `nKt(x) ≤ n - 1` or `zKt(x) ≤ n - 1`.
-/

@[expose] public section

namespace CslibFrontier.Computability.Kolmogorov

open _root_.Cslib.BitString
open _root_.Cslib.Kolmogorov
open _root_.Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.Universal

/-- Clocked two-input universal evaluator with explicit `⊥` output:
- `[]` never halts (`none`).
- `false :: p'` ignores the auxiliary tape `w` and runs `universalTMRunFor p' t`.
- `true :: p'` runs `unframe p'` on `encPair (dropFrame p', w)` for `t` steps, interpreting
  `some (true :: y)` as `some (some y)` and any other halted output as `some none` (`⊥`). -/
def universalTM2EvalFor (p w : List Bool) (t : ℕ) : Option (Option (List Bool)) :=
  match p with
  | [] => none
  | false :: p' => (universalTMRunFor p' t).map some
  | true :: p' =>
    match universalTMRunFor (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w)) t with
    | none => none
    | some (true :: y) => some (some y)
    | some _ => some none

@[simp]
theorem universalTM2EvalFor_zero (p w : List Bool) :
    universalTM2EvalFor p w 0 = none := by
  cases p with
  | nil => rfl
  | cons b p' => cases b <;> simp [universalTM2EvalFor, universalTMRunFor_zero]

theorem universalTM2EvalFor_mono (p w : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {out : Option (List Bool)} (h : universalTM2EvalFor p w t₁ = some out) :
    universalTM2EvalFor p w t₂ = some out := by
  cases p with
  | nil => simp [universalTM2EvalFor] at h
  | cons b p' =>
    cases b with
    | false =>
      simp only [universalTM2EvalFor, Option.map_eq_some_iff] at h ⊢
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, universalTMRunFor_mono p' ht hy, rfl⟩
    | true =>
      dsimp only [universalTM2EvalFor] at h ⊢
      set q := frame (unframe p') ++ encPair encBits encBits (dropFrame p', w)
      cases h1 : universalTMRunFor q t₁ with
      | none => simp [h1] at h
      | some z =>
        rw [h1] at h
        have h2 : universalTMRunFor q t₂ = some z := universalTMRunFor_mono q ht h1
        rw [h2]
        exact h

@[fun_prop]
theorem computableInPolyTime_universalTM2EvalFor :
    ComputableInPolyTime
      (fun arg : List Bool × List Bool × ℕ => universalTM2EvalFor arg.1 arg.2.1 arg.2.2)
      (encPair encBits (encPair encBits encUnary)) (encOption (encOption encBits)) := by
  let hp : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.1)
      (encPair encBits (encPair encBits encUnary)) encBits :=
    ComputableInPolyTime.fst encBits (encPair encBits encUnary)
  let hw : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.2.1)
      (encPair encBits (encPair encBits encUnary)) encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp
      (ComputableInPolyTime.snd encBits (encPair encBits encUnary))
  let ht : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.2.2)
      (encPair encBits (encPair encBits encUnary)) encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp
      (ComputableInPolyTime.snd encBits (encPair encBits encUnary))
  let hhead : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.1.headD false)
      (encPair encBits (encPair encBits encUnary)) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hp
  let htail : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.1.tail)
      (encPair encBits (encPair encBits encUnary)) encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hp
  let hnil : ComputableInPolyTime (fun a : List Bool × List Bool × ℕ => a.1.isEmpty)
      (encPair encBits (encPair encBits encUnary)) encBool :=
    ComputableInPolyTime.bitsIsEmpty.comp hp
  have hdet : ComputableInPolyTime
      (fun a : List Bool × List Bool × ℕ => (universalTMRunFor a.1.tail a.2.2).map some)
      (encPair encBits (encPair encBits encUnary)) (encOption (encOption encBits)) := by
    have hr := (htail.prod ht).trans computableInPolyTime_universalTMRunFor
    exact ComputableInPolyTime.optionMapWithInput (f := fun _ y => some y) hr
      ((ComputableInPolyTime.snd (encPair encBits (encPair encBits encUnary)) encBits).trans
        (ComputableInPolyTime.optionSome encBits))
  have hq : ComputableInPolyTime
      (fun a : List Bool × List Bool × ℕ =>
        frame (unframe a.1.tail) ++ encPair encBits encBits (dropFrame a.1.tail, a.2.1))
      (encPair encBits (encPair encBits encUnary)) encBits := by
    have h1 : ComputableInPolyTime
        (fun a : List Bool × List Bool × ℕ => frame (unframe a.1.tail))
        (encPair encBits (encPair encBits encUnary)) encBits :=
      ComputableInPolyTime.frame.comp (ComputableInPolyTime.unframe.comp htail)
    have h2 : ComputableInPolyTime
        (fun a : List Bool × List Bool × ℕ => encPair encBits encBits (dropFrame a.1.tail, a.2.1))
        (encPair encBits (encPair encBits encUnary)) encBits :=
      ((ComputableInPolyTime.dropFrame.comp htail).prod hw).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bitsAppend h1 h2
  have hrun := (hq.prod ht).trans computableInPolyTime_universalTMRunFor
  have hnd : ComputableInPolyTime
      (fun a : List Bool × List Bool × ℕ =>
        (universalTMRunFor
          (frame (unframe a.1.tail) ++ encPair encBits encBits (dropFrame a.1.tail, a.2.1))
          a.2.2).map
          (fun out : List Bool =>
            match out with
            | true :: y => some y
            | _ => none))
      (encPair encBits (encPair encBits encUnary)) (encOption (encOption encBits)) := by
    have his : ComputableInPolyTime (fun l : List Bool => l.headD false && !l.isEmpty)
        encBits encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
        (ComputableInPolyTime.bool_not.comp ComputableInPolyTime.bitsIsEmpty)
    have hsnd := ComputableInPolyTime.snd (encPair encBits (encPair encBits encUnary)) encBits
    have hbranch : ComputableInPolyTime
        (fun p : (List Bool × List Bool × ℕ) × List Bool =>
          if p.2.headD false && !p.2.isEmpty then some p.2.tail else none)
        (encPair (encPair encBits (encPair encBits encUnary)) encBits)
        (encOption encBits) :=
      ComputableInPolyTime.ite'
        (his.comp hsnd)
        ((ComputableInPolyTime.optionSome encBits).comp
          ((ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hsnd))
        (ComputableInPolyTime.const (encOut := encOption encBits) none)
    have hmap := ComputableInPolyTime.optionMapWithInput
      (f := fun _ (l : List Bool) =>
        if l.headD false && !l.isEmpty then some l.tail else none)
      hrun hbranch
    convert hmap using 1
    funext a
    congr 1
    funext out
    cases out with
    | nil => simp
    | cons b y => cases b <;> simp
  have hmain := ComputableInPolyTime.ite' hnil
    (ComputableInPolyTime.const (encOut := encOption (encOption encBits)) none)
    (ComputableInPolyTime.ite' hhead hnd hdet)
  convert hmain using 1
  funext ⟨p, w, t⟩
  cases p with
  | nil => simp [universalTM2EvalFor]
  | cons b p' =>
    cases b with
    | false => simp [universalTM2EvalFor]
    | true =>
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        List.tail_cons, universalTM2EvalFor]
      cases universalTMRunFor (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w)) t
        with
      | none => rfl
      | some out => cases out with
        | nil => rfl
        | cons b y => cases b <;> rfl

/-- Bounded output length: after `t` steps under `universalTMRunFor`, any emitted string has
length at most `t`. -/
theorem length_le_of_universalTMRunFor {p x : List Bool} {t : ℕ}
    (h : universalTMRunFor p t = some x) : x.length ≤ t := by
  obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp h
  have hinv := (Universal.inv_iterate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).2.1
  have hsim : (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).1 =
      ((stepOut (decodeDesc (unframe p)) ((dropFrame p).map eBit))^[t]
        (init (decodeDesc (unframe p)), [])).2 := rfl
  rw [hout] at hsim
  simp only [List.length_map]
  rw [← hsim] at hinv
  exact hinv

/-- Bounded output length for `universalTM2EvalFor`. -/
theorem length_le_of_universalTM2EvalFor {p w x : List Bool} {t : ℕ}
    (h : universalTM2EvalFor p w t = some (some x)) : x.length ≤ t := by
  cases p with
  | nil => simp [universalTM2EvalFor] at h
  | cons b p' =>
    cases b with
    | false =>
      simp only [universalTM2EvalFor, Option.map_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact length_le_of_universalTMRunFor hy
    | true =>
      dsimp only [universalTM2EvalFor] at h
      set q := frame (unframe p') ++ encPair encBits encBits (dropFrame p', w)
      cases hq : universalTMRunFor q t with
      | none => simp [hq] at h
      | some out =>
        rw [hq] at h
        cases out with
        | nil => simp at h
        | cons hd tl =>
          cases hd with
          | false => simp at h
          | true =>
            simp only [Option.some.injEq] at h
            subst h
            have hle := length_le_of_universalTMRunFor hq
            simp only [List.length_cons] at hle
            omega

private theorem simulate_take_input (d : Desc) (x₁ x₂ : List ℕ) (t : ℕ)
    (htake : ∀ i < t + 1, x₁[i]? = x₂[i]?) :
    ∀ k ≤ t,
      ((stepOut d x₁)^[k] (init d, [])).1 = ((stepOut d x₂)^[k] (init d, [])).1 ∧
      ((stepOut d x₁)^[k] (init d, [])).2 = ((stepOut d x₂)^[k] (init d, [])).2 ∧
      ((stepOut d x₁)^[k] (init d, [])).1.inputPos ≤ k + 1 := by
  intro k hk
  induction k with
  | zero => simp [init]
  | succ k ih =>
    obtain ⟨hc, ho, hip⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set s₁ := (stepOut d x₁)^[k] (init d, [])
    set s₂ := (stepOut d x₂)^[k] (init d, [])
    have hs : s₂.1 = s₁.1 := hc.symm
    have hhead_drop : ∀ (l : List ℕ) (m : ℕ), (l.drop m).head? = l[m]? := by
      intro l m
      induction m generalizing l with
      | zero => cases l <;> rfl
      | succ m ih => cases l <;> simp [ih]
    have hpos : Universal.inputSymbol x₁ s₁.1.inputPos =
        Universal.inputSymbol x₂ s₁.1.inputPos := by
      simp only [Universal.inputSymbol]
      rcases h0 : s₁.1.inputPos with _ | m
      · rfl
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hhead_drop]
        have hm : m < t + 1 := by omega
        exact htake m hm
    have hkey : ∀ q, s₁.1.key x₁ q = s₁.1.key x₂ q := by
      intro q
      simp only [SCfg.key, hpos]
    have hstep : Universal.step d x₁ s₁.1 = Universal.step d x₂ s₁.1 := by
      unfold Universal.step
      rcases s₁.1.state with _ | q
      · rfl
      · simp only [hkey]
        cases d.table.find? (·.1 = s₁.1.key x₂ q) with
        | none => rfl
        | some e => simp only [Act.apply, moveInput, hpos]
    have hmv (pos : ℕ) (sym : Option ℕ) (m : SignType) :
        moveInput pos sym m ≤ pos + 1 := by
      cases m with
      | zero => simp [moveInput]
      | neg => simp [moveInput]; omega
      | pos => simp only [moveInput]; split_ifs <;> omega
    have hpos_next : ((stepOut d x₁ s₁).1).inputPos ≤ k + 1 + 1 := by
      dsimp only [stepOut, Universal.step]
      rcases s₁.1.state with _ | q
      · simp only
        exact Nat.le_trans hip (Nat.le_succ _)
      · simp only
        cases d.table.find? (·.1 = s₁.1.key x₁ q) with
        | none =>
          simp only
          exact Nat.le_trans hip (Nat.le_succ _)
        | some e =>
          simp only [Act.apply]
          exact Nat.le_trans (hmv _ _ _) (Nat.add_le_add_right hip 1)
    refine ⟨?_, ?_, hpos_next⟩
    · dsimp only [stepOut]
      rw [hs, hstep]
    · dsimp only [stepOut]
      rw [hs, hstep, ho]

/-- Prefix independence of `universalTM2EvalFor`: within `t` steps, the universal simulator can
only inspect the first `t` bits of the auxiliary tape `w`. -/
theorem universalTM2EvalFor_eq_of_take (p : List Bool) {w₁ w₂ : List Bool} {t : ℕ}
    (htake : w₁.take t = w₂.take t) :
    universalTM2EvalFor p w₁ t = universalTM2EvalFor p w₂ t := by
  cases p with
  | nil => rfl
  | cons b p' =>
    cases b with
    | false => rfl
    | true =>
      dsimp only [universalTM2EvalFor]
      have hdrop :
          dropFrame (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₁)) =
            frame (dropFrame p') ++ w₁ := by
        rw [dropFrame_frame_append, encPair_apply, encBits_apply]
        rfl
      have hdrop2 :
          dropFrame (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₂)) =
            frame (dropFrame p') ++ w₂ := by
        rw [dropFrame_frame_append, encPair_apply, encBits_apply]
        rfl
      have hunf1 :
          unframe (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₁)) =
            unframe p' :=
        unframe_frame_append (unframe p') _
      have hunf2 :
          unframe (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₂)) =
            unframe p' :=
        unframe_frame_append (unframe p') _
      have hfa : 1 ≤ (frame (dropFrame p')).length := by
        rw [length_frame]
        omega
      have heq_take : ∀ i < t + 1,
          ((frame (dropFrame p') ++ w₁).map eBit)[i]? =
            ((frame (dropFrame p') ++ w₂).map eBit)[i]? := by
        intro i hi
        simp only [List.getElem?_map, List.getElem?_append]
        split_ifs with hlt
        · rfl
        · have hge : (frame (dropFrame p')).length ≤ i := Nat.le_of_not_lt hlt
          have hi' : i - (frame (dropFrame p')).length < t := by omega
          have h1 := congrArg (fun l : List Bool => l[i - (frame (dropFrame p')).length]?) htake
          simp only [List.getElem?_take, hi', ↓reduceIte] at h1
          rw [h1]
      have hsim := simulate_take_input (decodeDesc (unframe p'))
        ((frame (dropFrame p') ++ w₁).map eBit)
        ((frame (dropFrame p') ++ w₂).map eBit) t heq_take t le_rfl
      have hrun :
          universalTMRunFor (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₁)) t =
            universalTMRunFor
              (frame (unframe p') ++ encPair encBits encBits (dropFrame p', w₂)) t := by
        simp only [universalTMRunFor, Desc.runFor, simulate, hunf1, hunf2, hdrop, hdrop2]
        rw [hsim.1, hsim.2.1]
      rw [hrun]

/-- Randomized time-bounded Kolmogorov complexity `rKt(x)`: minimum of `|p| + ⌈log₂ t⌉` over
programs `p` and step budgets `t > 0` such that at least `2/3` of `w ∈ {0,1}^t` cause `U(p, w)`
to output `x` within `t` steps. -/
noncomputable def randLevinKt (x : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ) (p : List Bool),
    @ite ℕ∞ (0 < s ∧
        2 * 2 ^ s ≤ 3 * (Finset.univ.filter fun w : Fin s → Bool =>
          universalTM2EvalFor p (List.ofFn w) s = some (some x)).card)
      (Classical.propDecidable _) (p.length + Nat.clog 2 s : ℕ∞) ⊤

/-- Zero-error time-bounded Kolmogorov complexity `zKt(x)`: minimum of `|p| + ⌈log₂ t⌉` over
programs `p` and step budgets `t > 0` such that every `w ∈ {0,1}^t` makes `U(p, w)` output `x`
or `⊥` within `t` steps, and at least `2/3` of `w ∈ {0,1}^t` output `x`. -/
noncomputable def zeroErrLevinKt (x : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ) (p : List Bool),
    @ite ℕ∞ (0 < s ∧
        (∀ w : List Bool, w.length = s →
          universalTM2EvalFor p w s = some (some x) ∨ universalTM2EvalFor p w s = some none) ∧
        2 * 2 ^ s ≤ 3 * (Finset.univ.filter fun w : Fin s → Bool =>
          universalTM2EvalFor p (List.ofFn w) s = some (some x)).card)
      (Classical.propDecidable _) (p.length + Nat.clog 2 s : ℕ∞) ⊤

/-- Nondeterministic time-bounded Kolmogorov complexity `nKt(x)`: minimum of `|p| + ⌈log₂ t⌉` over
programs `p` and step budgets `t > 0` such that some `w ∈ {0,1}^t` outputs `x` within `t` steps
and every `w ∈ {0,1}^t` outputs `x` or `⊥` within `t` steps. -/
noncomputable def nondetLevinKt (x : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ) (p : List Bool),
    @ite ℕ∞ (0 < s ∧
        (∃ w : List Bool, w.length = s ∧ universalTM2EvalFor p w s = some (some x)) ∧
        (∀ w : List Bool, w.length = s →
          universalTM2EvalFor p w s = some (some x) ∨ universalTM2EvalFor p w s = some none))
      (Classical.propDecidable _) (p.length + Nat.clog 2 s : ℕ∞) ⊤

/-- Threshold characterization of `randLevinKt`. -/
theorem randLevinKt_le_natCast_iff {x : List Bool} {k : ℕ} :
    randLevinKt x ≤ k ↔
      ∃ (p : List Bool) (s : ℕ), 0 < s ∧
        2 * 2 ^ s ≤ 3 * (Finset.univ.filter fun w : Fin s → Bool =>
          universalTM2EvalFor p (List.ofFn w) s = some (some x)).card ∧
        p.length + Nat.clog 2 s ≤ k := by
  classical
  rw [randLevinKt, ← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨s, p, h⟩
    split_ifs at h with hp
    · have h' : p.length + Nat.clog 2 s < k + 1 := by exact_mod_cast h
      exact ⟨p, s, hp.1, hp.2, Nat.lt_add_one_iff.mp h'⟩
    · simp at h
  · rintro ⟨p, s, hs, hprob, hle⟩
    refine ⟨s, p, ?_⟩
    split_ifs with h2
    · exact_mod_cast Nat.lt_add_one_of_le hle
    · exact absurd ⟨hs, hprob⟩ h2

/-- Threshold characterization of `zeroErrLevinKt`. -/
theorem zeroErrLevinKt_le_natCast_iff {x : List Bool} {k : ℕ} :
    zeroErrLevinKt x ≤ k ↔
      ∃ (p : List Bool) (s : ℕ), 0 < s ∧
        (∀ w : List Bool, w.length = s →
          universalTM2EvalFor p w s = some (some x) ∨ universalTM2EvalFor p w s = some none) ∧
        2 * 2 ^ s ≤ 3 * (Finset.univ.filter fun w : Fin s → Bool =>
          universalTM2EvalFor p (List.ofFn w) s = some (some x)).card ∧
        p.length + Nat.clog 2 s ≤ k := by
  classical
  rw [zeroErrLevinKt, ← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨s, p, h⟩
    split_ifs at h with hp
    · have h' : p.length + Nat.clog 2 s < k + 1 := by exact_mod_cast h
      exact ⟨p, s, hp.1, hp.2.1, hp.2.2, Nat.lt_add_one_iff.mp h'⟩
    · simp at h
  · rintro ⟨p, s, hs, hze, hprob, hle⟩
    refine ⟨s, p, ?_⟩
    split_ifs with h2
    · exact_mod_cast Nat.lt_add_one_of_le hle
    · exact absurd ⟨hs, hze, hprob⟩ h2

/-- Threshold characterization of `nondetLevinKt`. -/
theorem nondetLevinKt_le_natCast_iff {x : List Bool} {k : ℕ} :
    nondetLevinKt x ≤ k ↔
      ∃ (p : List Bool) (s : ℕ), 0 < s ∧
        (∃ w : List Bool, w.length = s ∧ universalTM2EvalFor p w s = some (some x)) ∧
        (∀ w : List Bool, w.length = s →
          universalTM2EvalFor p w s = some (some x) ∨ universalTM2EvalFor p w s = some none) ∧
        p.length + Nat.clog 2 s ≤ k := by
  classical
  rw [nondetLevinKt, ← ENat.lt_add_one_iff (ENat.natCast_ne_top k), iInf_lt_iff]
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨s, p, h⟩
    split_ifs at h with hp
    · have h' : p.length + Nat.clog 2 s < k + 1 := by exact_mod_cast h
      exact ⟨p, s, hp.1, hp.2.1, hp.2.2, Nat.lt_add_one_iff.mp h'⟩
    · simp at h
  · rintro ⟨p, s, hs, hex, hall, hle⟩
    refine ⟨s, p, ?_⟩
    split_ifs with h2
    · exact_mod_cast Nat.lt_add_one_of_le hle
    · exact absurd ⟨hs, hex, hall⟩ h2

/-- Exponential-step witness characterization of `nondetLevinKt`. -/
theorem nondetLevinKt_le_natCast_iff_two_pow {x : List Bool} {k : ℕ} :
    nondetLevinKt x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        (∃ w : List Bool, w.length = 2 ^ (k - p.length) ∧
          universalTM2EvalFor p w (2 ^ (k - p.length)) = some (some x)) ∧
        (∀ w : List Bool, w.length = 2 ^ (k - p.length) →
          universalTM2EvalFor p w (2 ^ (k - p.length)) = some (some x) ∨
          universalTM2EvalFor p w (2 ^ (k - p.length)) = some none) := by
  constructor
  · intro h
    obtain ⟨p, s, hs, ⟨w, hwlen, hwx⟩, hall, hle⟩ := nondetLevinKt_le_natCast_iff.mp h
    have hpk : p.length ≤ k := by omega
    have hs2 : s ≤ 2 ^ (k - p.length) := (Nat.clog_le_iff_le_pow one_lt_two).mp (by omega)
    refine ⟨p, hpk, ?_, ?_⟩
    · refine ⟨w ++ List.replicate (2 ^ (k - p.length) - s) false, ?_, ?_⟩
      · simp [hwlen, hs2]
      · have htake : (w ++ List.replicate (2 ^ (k - p.length) - s) false).take s = w.take s := by
          rw [List.take_left' hwlen, List.take_of_length_le hwlen.le]
        have heval := universalTM2EvalFor_eq_of_take p (t := s) htake
        exact universalTM2EvalFor_mono p _ hs2 (heval.trans hwx)
    · intro w' hw'
      have htake_len : (w'.take s).length = s := by simp [hw', hs2]
      rcases hall (w'.take s) htake_len with hgood | hbot
      · left
        have heval := universalTM2EvalFor_eq_of_take p (w₁ := w') (w₂ := w'.take s) (t := s)
          (by simp)
        rw [← heval] at hgood
        exact universalTM2EvalFor_mono p _ hs2 hgood
      · right
        have heval := universalTM2EvalFor_eq_of_take p (w₁ := w') (w₂ := w'.take s) (t := s)
          (by simp)
        rw [← heval] at hbot
        exact universalTM2EvalFor_mono p _ hs2 hbot
  · rintro ⟨p, hpk, hex, hall⟩
    refine nondetLevinKt_le_natCast_iff.mpr
      ⟨p, 2 ^ (k - p.length), Nat.one_le_two_pow, hex, hall, ?_⟩
    rw [Nat.clog_pow _ _ one_lt_two]
    omega

/-- `rKt(x) ≤ zKt(x)`. -/
theorem randLevinKt_le_zeroErrLevinKt (x : List Bool) : randLevinKt x ≤ zeroErrLevinKt x := by
  classical
  refine le_iInf₂ fun s p => ?_
  split_ifs with h1
  · refine le_trans (iInf₂_le s p) ?_
    split_ifs with h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.2⟩ h2
  · exact le_top

/-- `nKt(x) ≤ zKt(x)`. -/
theorem nondetLevinKt_le_zeroErrLevinKt (x : List Bool) : nondetLevinKt x ≤ zeroErrLevinKt x := by
  classical
  refine le_iInf₂ fun s p => ?_
  split_ifs with h1
  · have hpos : 0 < (Finset.univ.filter fun w : Fin s → Bool =>
        universalTM2EvalFor p (List.ofFn w) s = some (some x)).card := by
      have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hw
    refine le_trans (iInf₂_le s p) ?_
    split_ifs with h2
    · exact le_rfl
    · exact absurd ⟨h1.1, ⟨List.ofFn w, List.length_ofFn, hw.2⟩, h1.2.1⟩ h2
  · exact le_top

/-- `zKt(x) ≤ Kt(x) + 1`. -/
theorem zeroErrLevinKt_le_levinKt_add_one (x : List Bool) :
    zeroErrLevinKt x ≤ levinKt x + 1 := by
  obtain ⟨p, s, hs, hp, heq⟩ := exists_length_add_clog_eq_levinKt x
  rw [← heq, ← Nat.cast_one, ← Nat.cast_add]
  refine zeroErrLevinKt_le_natCast_iff.mpr ⟨false :: p, s, hs, ?_, ?_, by simp; omega⟩
  · intro w _
    left
    have hp' : universalTMRunFor p s = some x := hp
    simp only [universalTM2EvalFor, hp', Option.map_some]
  · have hp' : universalTMRunFor p s = some x := hp
    have : (Finset.univ.filter fun w : Fin s → Bool =>
        universalTM2EvalFor (false :: p) (List.ofFn w) s = some (some x)) = Finset.univ := by
      ext w
      simp [universalTM2EvalFor, hp']
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega

/-- Unique-target property of `nKt`: a single program `p` can witness `nKt(x)` for at most one
string `x`, regardless of step budget. -/
theorem eq_of_nondetLevinKt_witness {p x₁ x₂ : List Bool} {s₁ s₂ : ℕ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hex₁ : ∃ w : List Bool, w.length = s₁ ∧ universalTM2EvalFor p w s₁ = some (some x₁))
    (hall₁ : ∀ w : List Bool, w.length = s₁ →
      universalTM2EvalFor p w s₁ = some (some x₁) ∨ universalTM2EvalFor p w s₁ = some none)
    (hex₂ : ∃ w : List Bool, w.length = s₂ ∧ universalTM2EvalFor p w s₂ = some (some x₂))
    (hall₂ : ∀ w : List Bool, w.length = s₂ →
      universalTM2EvalFor p w s₂ = some (some x₂) ∨ universalTM2EvalFor p w s₂ = some none) :
    x₁ = x₂ := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂ x₁ x₂
  · exact (this hs₂ hs₁ hex₂ hall₂ hex₁ hall₁ (le_of_not_ge hle)).symm
  obtain ⟨w₁, hw₁, hx₁⟩ := hex₁
  let w₂ := w₁ ++ List.replicate (s₂ - s₁) false
  have hw₂len : w₂.length = s₂ := by simp [w₂, hw₁, hle]
  have htake : w₂.take s₁ = w₁.take s₁ := by
    rw [List.take_left' hw₁, List.take_of_length_le hw₁.le]
  have h1 : universalTM2EvalFor p w₂ s₁ = some (some x₁) := by
    have hev := universalTM2EvalFor_eq_of_take p htake
    exact hev.trans hx₁
  have h2 : universalTM2EvalFor p w₂ s₂ = some (some x₁) := universalTM2EvalFor_mono p w₂ hle h1
  rcases hall₂ w₂ hw₂len with hx | hbot
  · rw [h2] at hx
    exact Option.some.inj (Option.some.inj hx)
  · simp [h2] at hbot

private theorem encard_setOf_length_lt (m : ℕ) :
    {p : List Bool | p.length < m}.encard < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : {p : List Bool | p.length < m + 1} =
        {p : List Bool | p.length < m} ∪ {p : List Bool | p.length = m} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [hsplit]
    have hunion : ({p : List Bool | p.length < m} ∪ {p : List Bool | p.length = m}).encard ≤
        {p : List Bool | p.length < m}.encard + {p : List Bool | p.length = m}.encard :=
      Set.encard_union_le _ _
    have hpow := _root_.Cslib.BitString.encard_setOf_length_eq m
    have heq : {p : List Bool | p.length < m}.encard + ((2 ^ m : ℕ) : ℕ∞) <
        ((2 ^ m : ℕ) : ℕ∞) + ((2 ^ m : ℕ) : ℕ∞) :=
      WithTop.add_lt_add_right (ENat.natCast_ne_top (2 ^ m)) ih
    have h2 : ((2 ^ m : ℕ) : ℕ∞) + ((2 ^ m : ℕ) : ℕ∞) = 2 ^ (m + 1) := by
      norm_cast
      ring
    rw [hpow] at hunion
    exact hunion.trans_lt (h2 ▸ heq)

/-- Strictly fewer than `2 ^ (n - 1)` strings of length `n ≥ 2` have `nKt(x) ≤ n - 1`. -/
theorem encard_setOf_nondetLevinKt_le_lt {n : ℕ} (hn : 2 ≤ n) :
    {x : List Bool | x.length = n ∧ nondetLevinKt x ≤ (n - 1 : ℕ)}.encard < 2 ^ (n - 1) := by
  classical
  let S : Set (List Bool) := {x | x.length = n ∧ nondetLevinKt x ≤ (n - 1 : ℕ)}
  let witnessP (x : List Bool) : List Bool :=
    if hx : x ∈ S then
      Classical.choose (nondetLevinKt_le_natCast_iff.mp hx.2)
    else []
  have hwP_inj : Set.InjOn witnessP S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h₁ := Classical.choose_spec (nondetLevinKt_le_natCast_iff.mp hx₁.2)
    have h₂ := Classical.choose_spec (nondetLevinKt_le_natCast_iff.mp hx₂.2)
    dsimp only [witnessP] at heq
    rw [dite_eq_left_of_eq_true (eq_true hx₁), dite_eq_left_of_eq_true (eq_true hx₂)] at heq
    obtain ⟨s₁, hs₁, hex₁, hall₁, _⟩ := h₁
    obtain ⟨s₂, hs₂, hex₂, hall₂, _⟩ := h₂
    rw [heq] at hex₁ hall₁
    exact eq_of_nondetLevinKt_witness hs₁ hs₂ hex₁ hall₁ hex₂ hall₂
  have hwP_sub : witnessP '' S ⊆ {p : List Bool | p.length < n - 1} := by
    rintro p ⟨x, hx, rfl⟩
    dsimp only [witnessP]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    obtain ⟨s, _, ⟨w, _, hwx⟩, _, hle⟩ :=
      Classical.choose_spec (nondetLevinKt_le_natCast_iff.mp hx.2)
    have hxlen : x.length ≤ s := length_le_of_universalTM2EvalFor hwx
    have hx_n : x.length = n := hx.1
    have hs2 : 2 ≤ s := by omega
    have hclog2 : Nat.clog 2 2 ≤ Nat.clog 2 s := Nat.clog_mono_right 2 hs2
    have hclog : 1 ≤ Nat.clog 2 s := (by decide : 1 ≤ Nat.clog 2 2).trans hclog2
    change (Classical.choose (nondetLevinKt_le_natCast_iff.mp hx.2)).length < n - 1
    omega
  have hinj_card : S.encard = (witnessP '' S).encard := (hwP_inj.encard_image).symm
  rw [show {x : List Bool | x.length = n ∧ nondetLevinKt x ≤ (n - 1 : ℕ)} = S from rfl, hinj_card]
  exact (Set.encard_le_encard hwP_sub).trans_lt (encard_setOf_length_lt (n - 1))

/-- Strictly fewer than `2 ^ (n - 1)` strings of length `n ≥ 2` have `zKt(x) ≤ n - 1`. -/
theorem encard_setOf_zeroErrLevinKt_le_lt {n : ℕ} (hn : 2 ≤ n) :
    {x : List Bool | x.length = n ∧ zeroErrLevinKt x ≤ (n - 1 : ℕ)}.encard < 2 ^ (n - 1) := by
  refine (Set.encard_le_encard ?_).trans_lt (encard_setOf_nondetLevinKt_le_lt hn)
  intro x ⟨hx, hle⟩
  exact ⟨hx, (nondetLevinKt_le_zeroErrLevinKt x).trans hle⟩

end CslibFrontier.Computability.Kolmogorov
