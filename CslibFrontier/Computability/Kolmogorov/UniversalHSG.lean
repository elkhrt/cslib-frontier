module

public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.MKtP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Hitting Set Generators, Space-Bounded `KS`, and Oracle `K^{t, A}` Complexity

This module develops resource-bounded Kolmogorov complexity companions on top of the universal
multi-tape Turing machine simulator `Turing.MultiTapeTM.Universal` from `CslibFrontier`, strictly
under standard Lean axioms:

* Exact step lower bound for `universalTMRunFor` (`output_length_le_of_mem_universalTMRunFor`) and
  consequent `Nat.clog 2 x.length ≤ levinKtNat x` lower bound.
* Binary-query oracle multi-tape Turing machine descriptions `BinaryOracleDesc`, the universal
  oracle description method `oracleUniversalTM A`, and oracle time-bounded Kolmogorov complexity
  `oracleTimeBoundedAt t A x` ($K^{t, A}(x)$).
* Space-bounded Kolmogorov complexity `spaceBounded x` ($\mathrm{KS}(x)$) defined via the exact
  work-tape space metric `Turing.MultiTapeTM.Universal.simSpace`.
* Universal time-bounded hitting set generator `universalTimeHSG` ($\mathrm{Ht}^s$) and universal
  space-bounded hitting set generator `universalSpaceHSG` ($\mathrm{HS}^s$), together with their
  universality theorems.

## Main definitions

* `CslibFrontier.Computability.Kolmogorov.BinaryOracleDesc`: multi-tape Turing machine description
  with a write-only
  binary oracle query tape.
* `CslibFrontier.Computability.Kolmogorov.oracleTimeBoundedAt`: time-$t$ $A$-oracle Kolmogorov
  complexity $K^{t, A}(x)$
  in `ℕ∞`.
* `CslibFrontier.Computability.Kolmogorov.spaceBounded`: space-bounded Kolmogorov complexity
  $\mathrm{KS}(x)$ in `ℕ∞`.
* `CslibFrontier.Computability.Kolmogorov.universalTimeHSG`: universal time-bounded hitting set
  generator
  $\mathrm{Ht}_n^s : \{0,1\}^{s(n)+1} \to \{0,1\}^n$.
* `CslibFrontier.Computability.Kolmogorov.universalSpaceHSG`: universal space-bounded hitting set
  generator
  $\mathrm{HS}_n^s : \{0,1\}^{s(n)+1} \to \{0,1\}^n$.

## Main results

* `CslibFrontier.Computability.Kolmogorov.output_length_le_of_mem_universalTMRunFor`: a `t`-step
  universal simulation
  emits at most `t` bits.
* `CslibFrontier.Computability.Kolmogorov.clog_length_le_levinKt`: $\lceil \log_2 |x| \rceil \le
  \mathrm{Kt}(x)$.
* `CslibFrontier.Computability.Kolmogorov.mem_range_universalTimeHSG_of_levinKt_le`: universality
  of $\mathrm{Ht}^s$.
* `CslibFrontier.Computability.Kolmogorov.mem_range_universalSpaceHSG_of_spaceBounded_le`:
  universality of
  $\mathrm{HS}^s$.
* `CslibFrontier.Computability.Kolmogorov.card_filter_oracleTimeBoundedAt_lt`: fewer than $2^r$
  strings of length $n$
  satisfy $K^{t, A}(x) < r$.
-/

public section

namespace CslibFrontier.Computability.Kolmogorov

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Output length bound for the universal multi-tape simulator -/

private theorem length_stepOut_snd_le (d : Desc) (x : List ℕ) (c : SCfg × List ℕ) :
    (stepOut d x c).2.length ≤ c.2.length + 1 := by
  simp only [stepOut, List.length_append]
  cases (step d x c.1).2 <;> simp

private theorem length_iterate_stepOut_snd_le (d : Desc) (x : List ℕ) :
    ∀ t : ℕ, ((stepOut d x)^[t] (Universal.init d, [])).2.length ≤ t
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (length_stepOut_snd_le d x _).trans (Nat.add_le_add_right
      (length_iterate_stepOut_snd_le d x t) 1)

/-- Any output emitted by `universalTMRunFor p t` has length at most `t`. -/
theorem output_length_le_of_mem_universalTMRunFor {p x : List Bool} {t : ℕ}
    (h : x ∈ universalTMRunFor p t) : x.length ≤ t := by
  obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp h
  rw [List.length_map]
  have hlen := length_iterate_stepOut_snd_le (decodeDesc (unframe p)) ((dropFrame p).map eBit) t
  have h1 : (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).1 = out := by
    rw [hout]
  rw [← h1]
  exact hlen

/-- Every bit string `x` satisfies `Nat.clog 2 x.length ≤ levinKtNat x` because printing `x`
requires at least `x.length` output steps. -/
theorem clog_length_le_levinKtNat (x : List Bool) : Nat.clog 2 x.length ≤ levinKtNat x := by
  obtain ⟨p, s, _, hrun, heq⟩ := exists_length_add_clog_eq_levinKtNat x
  have hlen : x.length ≤ s := output_length_le_of_mem_universalTMRunFor hrun
  calc Nat.clog 2 x.length ≤ Nat.clog 2 s := Nat.clog_mono_right 2 hlen
    _ ≤ p.length + Nat.clog 2 s := Nat.le_add_left _ _
    _ = levinKtNat x := heq

/-- `ℕ∞` form of `clog_length_le_levinKtNat`. -/
theorem clog_length_le_levinKt (x : List Bool) : (Nat.clog 2 x.length : ℕ∞) ≤ levinKt x := by
  rw [← natCast_levinKtNat]
  exact_mod_cast clog_length_le_levinKtNat x

/-! ### Seed decoding `d 0 1^t` and universal hitting set generators -/

/-- Split a seed `w : List Bool` at its last `false` bit into `(d, t)` corresponding to `d 0 1^t`.
If no `false` bit occurs, returns `([], w.length)`. -/
@[expose] def splitSeed (w : List Bool) : List Bool × ℕ :=
  match w.reverse.dropWhile (· == true) with
  | [] => ([], w.length)
  | _ :: rest => (rest.reverse, (w.reverse.takeWhile (· == true)).length)

/-- `splitSeed` recovers `(d, t)` from `d ++ [false] ++ List.replicate t true`. -/
theorem splitSeed_append_false_replicate (d : List Bool) (t : ℕ) :
    splitSeed (d ++ [false] ++ List.replicate t true) = (d, t) := by
  have hrev : (d ++ [false] ++ List.replicate t true).reverse =
      List.replicate t true ++ (false :: d.reverse) := by
    simp [List.reverse_append, List.append_assoc]
  have hdrop : (List.replicate t true ++ (false :: d.reverse)).dropWhile (· == true) =
      false :: d.reverse := by
    induction t with
    | zero => simp
    | succ t ih => simp [List.replicate_succ]
  have htake : (List.replicate t true ++ (false :: d.reverse)).takeWhile (· == true) =
      List.replicate t true := by
    induction t with
    | zero => simp
    | succ t ih => simp [List.replicate_succ]
  simp only [splitSeed, hrev, hdrop, htake, List.reverse_reverse, List.length_replicate]

/-- Convert a `List Bool` of length `n` to a `BitString n`, defaulting to `false` if the length
differs. -/
@[expose] def listToBitString (n : ℕ) (w : List Bool) : BitString n :=
  if h : w.length = n then fun i => w[i.val]'(h.symm ▸ i.isLt) else fun _ => false

/-- `listToBitString` on a list of exact length `n` agrees with `List.ofFn` inverse. -/
theorem listToBitString_ofFn {n : ℕ} (x : BitString n) :
    listToBitString n (List.ofFn x) = x := by
  unfold listToBitString
  rw [dite_eq_left (List.length_ofFn)]
  funext i
  simp

/-- `List.ofFn` after `listToBitString n` recovers any list of exact length `n`. -/
theorem ofFn_listToBitString {n : ℕ} {w : List Bool} (h : w.length = n) :
    List.ofFn (listToBitString n w) = w := by
  apply List.ext_getElem
  · exact List.length_ofFn.trans h.symm
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, listToBitString, dite_eq_left h]

/-- Coordinate evaluation of `listToBitString` when the input list has length `n`. -/
theorem listToBitString_eq_getElem {n : ℕ} {w : List Bool} (h : w.length = n) (i : Fin n) :
    listToBitString n w i = w[i.val]'(h.symm ▸ i.isLt) := by
  simp only [listToBitString, dite_eq_left h]

/-- Coordinate evaluation of `listToBitString` when the input list does not have length `n`. -/
theorem listToBitString_eq_false_of_ne {n : ℕ} {w : List Bool} (h : w.length ≠ n) (i : Fin n) :
    listToBitString n w i = false := by
  simp only [listToBitString, dite_eq_right h]

/-- Universal time-bounded hitting set generator $\mathrm{Ht}_n^s : \{0,1\}^{s(n)+1} \to \{0,1\}^n$.
On seed `z` encoding `d 0 1^t` (padded on the right of `1^t` or directly via `splitSeed`), it runs
`universalTMRunFor d (2 ^ t)` and outputs the result when it has length `n` (else `0^n`). -/
@[expose] def universalTimeHSG (s : ℕ → ℕ) (n : ℕ) (z : BitString (s n + 1)) : BitString n :=
  let dt := splitSeed (List.ofFn z)
  match universalTMRunFor dt.1 (2 ^ dt.2) with
  | some y => listToBitString n y
  | none => fun _ => false

/-- **Universality of $\mathrm{Ht}^s$ (coverage).**
Every `x : BitString n` with `levinKt (List.ofFn x) ≤ s n` lies in the image of
`universalTimeHSG s n`. -/
theorem mem_range_universalTimeHSG_of_levinKt_le (s : ℕ → ℕ) {n : ℕ} {x : BitString n}
    (hkt : levinKt (List.ofFn x) ≤ s n) :
    x ∈ Set.range (universalTimeHSG s n) := by
  obtain ⟨p, hp_len, hrun⟩ := levinKt_le_natCast_iff_exists_runFor_two_pow.mp hkt
  set t := s n - p.length
  have hlen : (p ++ [false] ++ List.replicate t true).length = s n + 1 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate, t]
    omega
  let z : BitString (s n + 1) := listToBitString (s n + 1) (p ++ [false] ++ List.replicate t true)
  refine ⟨z, ?_⟩
  have hz : List.ofFn z = p ++ [false] ++ List.replicate t true := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans hlen.symm
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, z, listToBitString, dite_eq_left hlen]
  unfold universalTimeHSG
  rw [hz, splitSeed_append_false_replicate]
  dsimp only
  have hrun' : universalTMRunFor p (2 ^ t) = some (List.ofFn x) := by
    simpa [universalTM_runFor, Option.mem_def, t] using hrun
  rw [hrun']
  exact listToBitString_ofFn x

/-! ### Space-bounded Kolmogorov complexity (`KS`) and universal space-bounded HSG (`HS`) -/

/-- A universal machine description `d` is binary-tape if every work-tape write instruction only
writes binary symbols in `{0, 1}` (matching binary-alphabet multi-tape Turing machines). -/
def IsBinaryTapeDesc (d : Desc) : Prop :=
  ∀ e ∈ d.table, ∀ ta ∈ e.2.workTapes, (ta.1.getD none).getD 0 ≤ 1

/-- Every binary-alphabet `MultiTapeTM k Bool State` encoded via `Universal.desc eS eBit tm`
satisfies `IsBinaryTapeDesc`. -/
theorem isBinaryTapeDesc_desc_eBit {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : Turing.MultiTapeTM k Bool State) :
    IsBinaryTapeDesc (Universal.desc eS eBit tm) := by
  intro e he ta hta
  rcases List.mem_map.mp he with ⟨⟨q, inp, work⟩, _, rfl⟩
  simp only [Act.ofAction, List.mem_ofFn] at hta
  rcases hta with ⟨i, rfl⟩
  simp only [Turing.Action.map]
  cases ((tm.tr q inp work).workTapes i).1 with
  | none => simp
  | some o =>
    cases o with
    | none => simp
    | some b => cases b <;> decide

private theorem tape_val_le_one_apply {t : Universal.Tape}
    (hv : ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 1) {a : TapeAct}
    (ha : (a.1.getD none).getD 0 ≤ 1) :
    ∀ o ∈ (t.apply a).left ++ (t.apply a).right, o.getD 0 ≤ 1 := by
  obtain ⟨w, m⟩ := a
  have hheadD : ∀ {l : List (Option ℕ)}, (∀ o ∈ l, o.getD 0 ≤ 1) → (l.headD none).getD 0 ≤ 1 := by
    intro l hl
    cases l with
    | nil => simp
    | cons o _ => exact hl o (List.mem_cons_self ..)
  have hv' : ∀ o ∈ (w.elim t t.write).left ++ (w.elim t t.write).right, o.getD 0 ≤ 1 := by
    rcases w with _ | o
    · exact hv
    · intro o' ho'
      simp only [Option.elim, Universal.Tape.write, List.mem_append, List.mem_cons] at ho'
      rcases ho' with ho' | rfl | ho'
      · exact hv o' (List.mem_append_left _ ho')
      · exact ha
      · exact hv o' (List.mem_append_right _ (List.mem_of_mem_tail ho'))
  have hvl : ∀ o ∈ (w.elim t t.write).left, o.getD 0 ≤ 1 :=
    fun o ho => hv' o (List.mem_append_left _ ho)
  have hvr : ∀ o ∈ (w.elim t t.write).right, o.getD 0 ≤ 1 :=
    fun o ho => hv' o (List.mem_append_right _ ho)
  rcases m with _ | _ | _
  · exact hv'
  · intro o ho
    simp only [Universal.Tape.apply, Universal.Tape.move, List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | ho
    · exact hvl o (List.mem_of_mem_tail ho)
    · exact hheadD hvl
    · exact hvr o ho
  · intro o ho
    simp only [Universal.Tape.apply, Universal.Tape.move, Universal.Tape.read, List.mem_append,
      List.mem_cons] at ho
    rcases ho with (rfl | ho) | ho
    · exact hheadD hvr
    · exact hvl o ho
    · exact hvr o (List.mem_of_mem_tail ho)

private theorem workTapes_val_le_one {d : Desc} (hd : IsBinaryTapeDesc d) (x : List ℕ) (j : ℕ) :
    ∀ t ∈ (Universal.run d x j).workTapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 1 := by
  induction j with
  | zero =>
    intro t ht
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
    simp
  | succ j ih =>
    rw [run_succ]
    intro t' ht'
    generalize hcfg : Universal.run d x j = c at ih ht'
    unfold Universal.step at ht'
    cases hst : c.state with
    | none =>
      simp only [hst] at ht'
      exact ih t' ht'
    | some q =>
      simp only [hst] at ht'
      cases hfind : d.table.find? (·.1 = c.key x q) with
      | none =>
        simp only [hfind] at ht'
        exact ih t' ht'
      | some entry =>
        simp only [hfind, Act.apply] at ht'
        have hmem : entry ∈ d.table := List.mem_of_find?_eq_some hfind
        have happ : ∀ (ts : List Universal.Tape) (as : List TapeAct),
            (∀ t ∈ ts, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 1) →
            (∀ a ∈ as, (a.1.getD none).getD 0 ≤ 1) →
            ∀ t' ∈ applyTapes ts as, ∀ o ∈ t'.left ++ t'.right, o.getD 0 ≤ 1 := by
          intro ts
          induction ts with
          | nil => intro as _ _ t' ht'; cases as <;> simp [applyTapes] at ht'
          | cons t ts iht =>
            intro as hts has t' ht'
            cases as with
            | nil =>
              simp only [applyTapes, List.mem_cons] at ht'
              rcases ht' with rfl | ht'
              · exact hts _ (List.mem_cons_self ..)
              · exact hts t' (List.mem_cons_of_mem _ ht')
            | cons a as =>
              simp only [applyTapes, List.mem_cons] at ht'
              rcases ht' with rfl | ht'
              · exact tape_val_le_one_apply (hts _ (List.mem_cons_self ..))
                  (has _ (List.mem_cons_self ..))
              · exact iht as (fun u hu => hts u (List.mem_cons_of_mem _ hu))
                  (fun b hb => has b (List.mem_cons_of_mem _ hb)) t' ht'
        exact happ c.workTapes entry.2.workTapes ih (fun a ha => hd entry hmem a ha) t' ht'

private theorem covered_run (d : Desc) (x : List ℕ) (j i : ℕ) :
    ((Universal.run d x j).workTapes.getD i .blank).Covered (visited d x j i) := by
  induction j with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;> simp [Universal.run, Universal.init,
      Universal.Tape.blank] at hk
  | succ j ih =>
    obtain ⟨a, ha⟩ := step_tape d x (Universal.run d x j) i
    rw [run_succ, ha]
    refine (ih.mono (visited_mono d x (Nat.le_succ j) i)).apply
      (visited_mono d x (Nat.le_succ j) i (headAt_mem d x j i)) a ?_
    rw [← ha, ← run_succ]
    exact headAt_mem d x (j + 1) i

private theorem mem_visited_run (d : Desc) (x : List ℕ) (j i : ℕ) {z : ℤ}
    (hz : min 0 (headAt d x j i) ≤ z ∧ z ≤ max 0 (headAt d x j i)) :
    z ∈ visited d x j i := by
  induction j generalizing z with
  | zero =>
    rw [headAt_zero] at hz
    rw [show z = 0 by omega, ← headAt_zero d x i]
    exact headAt_mem d x 0 i
  | succ j ih =>
    obtain ⟨a, ha⟩ := step_tape d x (Universal.run d x j) i
    have hstep : headAt d x (j + 1) i = headAt d x j i - 1 ∨
        headAt d x (j + 1) i = headAt d x j i ∨ headAt d x (j + 1) i = headAt d x j i + 1 := by
      simp only [headAt, run_succ, ha]
      exact head_apply _ a
    by_cases h : z = headAt d x (j + 1) i
    · exact h ▸ headAt_mem d x (j + 1) i
    · exact visited_mono d x (Nat.le_succ j) i (ih (by omega))

private theorem natAbs_headAt_lt_run (d : Desc) (x : List ℕ) (j i : ℕ) :
    (headAt d x j i).natAbs < (visited d x j i).card := by
  have := Finset.card_le_card
    (s := Finset.Icc (min 0 (headAt d x j i)) (max 0 (headAt d x j i)))
    (t := visited d x j i) fun z hz => mem_visited_run d x j i (Finset.mem_Icc.mp hz)
  rw [Int.card_Icc] at this
  omega

private theorem covered_length_le {t : Universal.Tape} {V : Finset ℤ} (h : t.Covered V) :
    t.left.length + t.right.length ≤ V.card := by
  let f : ℕ → ℤ := fun k => if k < t.left.length then t.head - 1 - k
    else t.head + (k - t.left.length : ℕ)
  have := Finset.card_le_card_of_injOn f (s := Finset.range (t.left.length + t.right.length))
    (t := V) (fun k hk => by
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      simp only [Finset.mem_coe, f]
      split_ifs with h'
      · exact h.left k h'
      · exact h.right _ (by omega))
    (fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio, f] at ha hb hab
      split_ifs at hab <;> omega)
  simpa using this

private theorem length_eTape_le_binary {t : Universal.Tape} {V : Finset ℤ} (hc : t.Covered V)
    (hh : t.head.natAbs < V.card) (hv : ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 1) :
    (eTape t).length ≤ 21 * V.card := by
  have h1 := length_encIntUnary_le t.head
  have h2 := length_cells_le (D := 1) fun o ho => hv o (List.mem_append_left t.right ho)
  have h3 := length_cells_le (D := 1) fun o ho => hv o (List.mem_append_right t.left ho)
  have h4 := covered_length_le hc
  simp only [eTape_apply, length_encPair]
  omega

/-- **Linear configuration-size bound for binary-tape universal descriptions:** when `d` only
writes symbols in `{0, 1}`, every reachable configuration `run d x j` has encoded length
at most `2 * descLen d + 2 * |(x.length + 1)| + 43 * simSpace d x j + 4` (strictly linear in
`descLen d + simSpace`, without the `descLen d * simSpace` cross term). -/
theorem length_eCfg_le_of_isBinaryTapeDesc {d : Desc} (hd : IsBinaryTapeDesc d)
    (x : List ℕ) (j : ℕ) :
    (eCfg (Universal.run d x j)).length ≤
      2 * descLen d + 2 * (encNat (x.length + 1)).length + 43 * simSpace d x j + 4 := by
  have hinv := (inv_iterate d x j).1
  have hst : (eSym (Universal.run d x j).state).length ≤ descLen d + 1 :=
    length_eSym_le hinv.state
  have hinp : (encNat (Universal.run d x j).inputPos).length ≤ (encNat (x.length + 1)).length :=
    length_encNat_mono hinv.inputPos
  have hk : (Universal.run d x j).workTapes.length = d.tapes := length_run_workTapes d x j
  have hbin := workTapes_val_le_one hd x j
  have htapes_le : d.tapes ≤ simSpace d x j := by
    calc d.tapes = ∑ _i ∈ Finset.range d.tapes, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range d.tapes, (visited d x j i).card :=
        Finset.sum_le_sum fun i _ =>
          Finset.card_pos.mpr ⟨headAt d x j i, headAt_mem d x j i⟩
  have heList : ∀ (l : List Universal.Tape),
      (encList eTape l).length =
        ∑ i ∈ Finset.range l.length, (2 * (eTape (l.getD i .blank)).length + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [encList_cons, List.length_append, length_frame, ih, List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [add_comm]
  have hwork : (encList eTape (Universal.run d x j).workTapes).length ≤
      42 * simSpace d x j + d.tapes := by
    rw [heList, hk]
    have hsum : ∑ i ∈ Finset.range d.tapes,
          (2 * (eTape ((Universal.run d x j).workTapes.getD i .blank)).length + 1) ≤
        ∑ i ∈ Finset.range d.tapes, (42 * (visited d x j i).card + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_lt : i < d.tapes := Finset.mem_range.mp hi
      have hi' : i < (Universal.run d x j).workTapes.length := hk ▸ hi_lt
      have ht_mem : (Universal.run d x j).workTapes.getD i .blank ∈
          (Universal.run d x j).workTapes := by
        rw [List.getD_eq_getElem _ _ hi']
        exact List.getElem_mem hi'
      have htb := length_eTape_le_binary (covered_run d x j i) (natAbs_headAt_lt_run d x j i)
        (hbin _ ht_mem)
      omega
    refine hsum.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [simSpace]
  have hcfg_eq : (eCfg (Universal.run d x j)).length =
      2 * (eSym (Universal.run d x j).state).length + 1 +
        (2 * (encNat (Universal.run d x j).inputPos).length + 1 +
          (encList eTape (Universal.run d x j).workTapes).length) := by
    simp only [eCfg_apply, length_encPair]
  omega

/-- **Exponential-in-space halting clock for binary-tape descriptions:** if a binary-tape
description halts in `t` steps using `simSpace ≤ s` work-tape cells, it already halts with the
same output by step `2 ^ (2 * descLen d + 2 * (encNat (x.length + 1)).length + 43 * s + 5)`. -/
theorem exists_time_le_two_pow_of_isBinaryTapeDesc {d : Desc} (hd : IsBinaryTapeDesc d)
    (x : List ℕ) {t s : ℕ} (hsp : simSpace d x t ≤ s) (hhalt : (universal (d, x, t)).2 = true) :
    ∃ t₀ ≤ 2 ^ (2 * descLen d + 2 * (encNat (x.length + 1)).length + 43 * s + 5),
      simSpace d x t₀ ≤ s ∧ universal (d, x, t₀) = universal (d, x, t) := by
  classical
  have hex : ∃ k, (Universal.run d x k).state.isNone = true := ⟨t, hhalt⟩
  let t₀ := Nat.find hex
  have ht₀ : (Universal.run d x t₀).state.isNone = true := Nat.find_spec hex
  have ht₀_le : t₀ ≤ t := Nat.find_min' hex hhalt
  have ht₀_sp : simSpace d x t₀ ≤ s := (simSpace_mono d x ht₀_le).trans hsp
  let b := 2 * descLen d + 2 * (encNat (x.length + 1)).length + 43 * s + 4
  have hcfg_le : ∀ k < t₀, (eCfg (Universal.run d x (k + 1))).length ≤ b := by
    intro k hk
    have hk_sp : simSpace d x (k + 1) ≤ s := (simSpace_mono d x (by omega)).trans ht₀_sp
    have hlin := length_eCfg_le_of_isBinaryTapeDesc hd x (k + 1)
    dsimp only [b]
    omega
  have hlt_false : ∀ {i j}, i < j → j < t₀ →
      Universal.run d x (i + 1) = Universal.run d x (j + 1) → False := by
    intro i j hlt hj hcfg
    have hshift : Universal.run d x (i + 1 + (t₀ - (j + 1))) = Universal.run d x t₀ := by
      rw [← step_fst_iterate_run d x (i + 1), hcfg, step_fst_iterate_run d x (j + 1),
        Nat.add_sub_of_le (by omega)]
    exact Nat.find_min hex (show i + 1 + (t₀ - (j + 1)) < t₀ by omega) (hshift ▸ ht₀)
  have hinj : Set.InjOn (fun k => eCfg (Universal.run d x (k + 1))) ↑(Finset.range t₀) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hlt_false hlt hj (eCfg.injective hij))
    · rfl
    · exact False.elim (hlt_false hgt hi (eCfg.injective hij.symm))
  have hsub : (Finset.range t₀).image (fun k => eCfg (Universal.run d x (k + 1))) ⊆
      Cslib.BitString.shortWords b :=
    Finset.image_subset_iff.mpr fun k hk =>
      Cslib.BitString.mem_shortWords.mpr (hcfg_le k (Finset.mem_range.mp hk))
  have ht₀_pow : t₀ ≤ 2 ^ (b + 1) := by
    calc t₀ = (Finset.range t₀).card := (Finset.card_range t₀).symm
      _ = ((Finset.range t₀).image (fun k => eCfg (Universal.run d x (k + 1)))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Cslib.BitString.shortWords b).card := Finset.card_le_card hsub
      _ ≤ 2 ^ (b + 1) := (Cslib.BitString.card_shortWords_lt b).le
  exact ⟨t₀, ht₀_pow, ht₀_sp, (universal_eq_of_snd d x ht₀ ht₀_le).symm⟩

/-- Clocked binary-tape universal run with an explicit work-tape space bound `b`: outputs `x` if
the binary-alphabet described machine halts in some `t` steps with `simSpace ≤ b`. -/
def universalTMSpaceProduces (p : List Bool) (b : ℕ) (x : List Bool) : Prop :=
  IsBinaryTapeDesc (decodeDesc (unframe p)) ∧
  ∃ t : ℕ, x ∈ universalTMRunFor p t ∧
    simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ b

/-- Unfolding characterization of `universalTMSpaceProduces`. -/
theorem universalTMSpaceProduces_iff {p x : List Bool} {b : ℕ} :
    universalTMSpaceProduces p b x ↔
      IsBinaryTapeDesc (decodeDesc (unframe p)) ∧
      ∃ t : ℕ, x ∈ universalTMRunFor p t ∧
        simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ b :=
  Iff.rfl

/-- Space-bounded Kolmogorov complexity $\mathrm{KS}(x)$:
`inf { |p| + b | binary-tape U(p) outputs x using at most b work-tape cells }`. -/
noncomputable def spaceBounded (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (b : ℕ) (_ : universalTMSpaceProduces p b x), ((p.length + b : ℕ) : ℕ∞)

/-- Natural-number value of `spaceBounded x`. -/
noncomputable def spaceBoundedNat (x : List Bool) : ℕ :=
  (spaceBounded x).toNat

/-- Witness characterization of `spaceBounded x ≤ k`. -/
theorem spaceBounded_le_natCast_iff {x : List Bool} {k : ℕ} :
    spaceBounded x ≤ k ↔
      ∃ (p : List Bool) (b : ℕ), universalTMSpaceProduces p b x ∧ p.length + b ≤ k := by
  unfold spaceBounded
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k)]
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨p, b, hprod, hlt⟩
    refine ⟨p, b, hprod, ?_⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlt
    exact hlt
  · rintro ⟨p, b, hprod, hle⟩
    refine ⟨p, b, hprod, ?_⟩
    rw [← Nat.cast_add_one, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]
    exact hle

/-- Witness characterization of `spaceBounded x ≤ k` using remaining space `k - p.length`. -/
theorem spaceBounded_le_natCast_iff_sub {x : List Bool} {k : ℕ} :
    spaceBounded x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ universalTMSpaceProduces p (k - p.length) x := by
  rw [spaceBounded_le_natCast_iff]
  constructor
  · rintro ⟨p, b, ⟨hbin, t, hrun, hsp⟩, hle⟩
    exact ⟨p, by omega, hbin, t, hrun, hsp.trans (by omega)⟩
  · rintro ⟨p, hp, hprod⟩
    exact ⟨p, k - p.length, hprod, by omega⟩

/-- Monotonicity of `universalTMSpaceProduces` in the space budget. -/
theorem universalTMSpaceProduces_mono {p x : List Bool} {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : universalTMSpaceProduces p b₁ x) :
    universalTMSpaceProduces p b₂ x := by
  obtain ⟨hbin, t, hrun, hsp⟩ := h
  exact ⟨hbin, t, hrun, hsp.trans hb⟩

/-- Plain Kolmogorov complexity bounds `KS(x)` from below. -/
theorem plain_le_spaceBounded (x : List Bool) : plain x ≤ spaceBounded x := by
  refine le_iInf fun p => le_iInf fun b => le_iInf fun ⟨_, t, hrun, _⟩ => ?_
  have h1 : plain x ≤ (p.length : ℕ∞) :=
    (plain_le_timeBoundedAt t x).trans (universalTM.etimeBoundedComplexity_le_length hrun)
  exact h1.trans (by exact_mod_cast Nat.le_add_right p.length b)

/-- At most `2 ^ r - 1` strings of length `n` have `spaceBounded x < r`. -/
theorem card_filter_spaceBounded_lt (n r : ℕ) :
    (Finset.univ.filter fun x : BitString n => spaceBounded (List.ofFn x) < r).card < 2 ^ r := by
  have hsub : (Finset.univ.filter fun x : BitString n => spaceBounded (List.ofFn x) < r) ⊆
      Finset.univ.filter fun x : BitString n => plain (List.ofFn x) < r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (plain_le_spaceBounded _).trans_lt hx
  have hcard : {x : List Bool | x.length = n ∧ plain x < r}.encard < 2 ^ r := by
    have h := universalTM.encard_setOf_ecomplexity_lt r
    have hsub1 : {x : List Bool | x.length = n ∧ plain x < r} ⊆ {x : List Bool | plain x < r} :=
      fun _ hx => hx.2
    exact (Set.encard_le_encard hsub1).trans_lt h
  have hfin : (Finset.univ.filter fun x : BitString n => plain (List.ofFn x) < r).card < 2 ^ r := by
    have hinj : Function.Injective (List.ofFn (α := Bool) (n := n)) := List.ofFn_injective
    have himg : ((Finset.univ.filter fun x : BitString n => plain (List.ofFn x) < r).image
        List.ofFn : Set (List Bool)) ⊆ {x : List Bool | x.length = n ∧ plain x < r} := by
      rintro y hy
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨List.length_ofFn, hx.2⟩
    have h1 := Set.encard_le_encard himg
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj] at h1
    exact_mod_cast h1.trans_lt hcard
  exact (Finset.card_le_card hsub).trans_lt hfin

/-- Universal space-bounded hitting set generator
$\mathrm{HS}_n^s : \{0,1\}^{s(n)+1} \to \{0,1\}^n$.
On seed `z` decoding to `(d, b)` via `splitSeed`, if `U(d)` halts within work-tape space `b` and
emits a string of length `n`, it outputs that string; otherwise it outputs `0^n`. -/
noncomputable def universalSpaceHSG (s : ℕ → ℕ) (n : ℕ) (z : BitString (s n + 1)) :
    BitString n :=
  letI := Classical.propDecidable
  let db := splitSeed (List.ofFn z)
  if h : ∃ y : List Bool, y.length = n ∧ universalTMSpaceProduces db.1 db.2 y then
    listToBitString n h.choose
  else
    fun _ => false

/-- Determinism of `universalTMSpaceProduces`: a given program produces at most one string. -/
theorem universalTMSpaceProduces_unique {d x y : List Bool} {b₀ : ℕ}
    (hx : universalTMSpaceProduces d b₀ x) (hy : universalTMSpaceProduces d b₀ y) : x = y := by
  obtain ⟨_, t₁, h₁, _⟩ := hx
  obtain ⟨_, t₂, h₂, _⟩ := hy
  exact universalTM.eq_of_mem_runFor h₁ h₂

/-- **Universality of $\mathrm{HS}^s$ (coverage).**
Every `x : BitString n` with `spaceBounded (List.ofFn x) ≤ s n` lies in the image of
`universalSpaceHSG s n`. -/
theorem mem_range_universalSpaceHSG_of_spaceBounded_le (s : ℕ → ℕ) {n : ℕ} {x : BitString n}
    (hks : spaceBounded (List.ofFn x) ≤ s n) :
    x ∈ Set.range (universalSpaceHSG s n) := by
  obtain ⟨p, hp_len, hprod⟩ := spaceBounded_le_natCast_iff_sub.mp hks
  set b := s n - p.length
  have hlen : (p ++ [false] ++ List.replicate b true).length = s n + 1 := by
    simp only [List.length_append, List.length_singleton, List.length_replicate, b]
    omega
  let z : BitString (s n + 1) := listToBitString (s n + 1) (p ++ [false] ++ List.replicate b true)
  refine ⟨z, ?_⟩
  have hz : List.ofFn z = p ++ [false] ++ List.replicate b true := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans hlen.symm
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, z, listToBitString, dite_eq_left hlen]
  unfold universalSpaceHSG
  rw [hz, splitSeed_append_false_replicate]
  dsimp only
  have hex : ∃ y : List Bool, y.length = n ∧ universalTMSpaceProduces p b y :=
    ⟨List.ofFn x, List.length_ofFn, hprod⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = List.ofFn x :=
    universalTMSpaceProduces_unique hex.choose_spec.2 hprod
  rw [heq]
  exact listToBitString_ofFn x

/-! ### Binary-query oracle multi-tape Turing machines and `K^{t, A}` -/

/-- A local instruction of a deterministic multi-tape machine with a binary oracle query tape. -/
inductive BinaryOracleInstr where
  /-- Apply an ordinary tape action and optionally append a bit to the query tape. -/
  | step (action : Act) (queryBit : Option Bool)
  /-- Query whether the current binary query tape belongs to the oracle, clear the query tape,
  and branch to `yes` or `no`. -/
  | query (yes no : ℕ)
deriving Inhabited

/-- Description of a deterministic multi-tape oracle Turing machine with binary queries. -/
structure BinaryOracleDesc where
  /-- Number of work tapes. -/
  tapes : ℕ
  /-- Initial control state. -/
  initial : ℕ
  /-- Transition table keyed by scanned symbols. -/
  table : List (Key × BinaryOracleInstr)
deriving Inhabited

namespace BinaryOracleDesc

/-- Configuration of a binary-query oracle machine. -/
structure Config where
  /-- Ordinary control state, input head, and work tapes. -/
  ordinary : SCfg
  /-- Bits written to the current query tape. -/
  queryTape : List Bool
  /-- Output emitted so far. -/
  output : List ℕ
deriving Inhabited

/-- Initial configuration. -/
@[expose] def init (M : BinaryOracleDesc) : Config :=
  ⟨Universal.init ⟨M.tapes, M.initial, []⟩, [], []⟩

/-- Apply one `BinaryOracleInstr` relative to oracle `A : Set (List Bool)`. -/
noncomputable def applyInstr (A : Set (List Bool)) (x : List ℕ) (c : Config) :
    BinaryOracleInstr → Config
  | .step action qbit =>
    ⟨action.apply x c.ordinary, c.queryTape ++ qbit.toList, c.output ++ action.output.toList⟩
  | .query yes no =>
    letI := Classical.propDecidable
    ⟨{ c.ordinary with state := some (if c.queryTape ∈ A then yes else no) }, [], c.output⟩

/-- One step of `M` on input `x` with oracle `A`. -/
noncomputable def step (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ)
    (c : Config) : Config :=
  match c.ordinary.state with
  | none => c
  | some q =>
    match M.table.find? (·.1 = c.ordinary.key x q) with
    | none => { c with ordinary := { c.ordinary with state := none } }
    | some entry => applyInstr A x c entry.2

/-- Run `M` with oracle `A` on input `x` for `t` steps. -/
noncomputable def runFor (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ)
    (t : ℕ) : Config :=
  (M.step A x)^[t] M.init

/-- Stepping with `.step` applies the action and appends any query/output bits. -/
theorem applyInstr_step (A : Set (List Bool)) (x : List ℕ) (c : Config)
    (action : Act) (qbit : Option Bool) :
    applyInstr A x c (.step action qbit) =
      ⟨action.apply x c.ordinary, c.queryTape ++ qbit.toList, c.output ++ action.output.toList⟩ :=
  by unfold applyInstr; rfl

/-- Stepping with `.query` on a string inside `A` transitions to `yes` and clears the query tape. -/
theorem applyInstr_query_mem {A : Set (List Bool)} {x : List ℕ} {c : Config}
    (h : c.queryTape ∈ A) (yes no : ℕ) :
    applyInstr A x c (.query yes no) =
      ⟨{ c.ordinary with state := some yes }, [], c.output⟩ := by
  unfold applyInstr
  simp [h]

/-- Stepping with `.query` on a string outside `A` transitions to `no` and clears the query tape. -/
theorem applyInstr_query_not_mem {A : Set (List Bool)} {x : List ℕ} {c : Config}
    (h : c.queryTape ∉ A) (yes no : ℕ) :
    applyInstr A x c (.query yes no) =
      ⟨{ c.ordinary with state := some no }, [], c.output⟩ := by
  unfold applyInstr
  simp [h]

/-- Unfolding `step` at an active control state `some q`. -/
theorem step_of_state_some (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ) {c : Config}
    {q : ℕ} (hq : c.ordinary.state = some q) :
    M.step A x c =
      match M.table.find? (·.1 = c.ordinary.key x q) with
      | none => { c with ordinary := { c.ordinary with state := none } }
      | some entry => applyInstr A x c entry.2 := by
  unfold step
  rw [hq]
  rfl

/-- Running for zero steps leaves the machine in `M.init`. -/
theorem runFor_zero (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ) :
    M.runFor A x 0 = M.init := by
  unfold runFor; rfl

/-- Running for `t + 1` steps applies `M.step` after `t` steps. -/
theorem runFor_succ (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ) (t : ℕ) :
    M.runFor A x (t + 1) = M.step A x (M.runFor A x t) := by
  unfold runFor
  exact Function.iterate_succ_apply' (M.step A x) t M.init

/-- Halted configurations are absorbing. -/
theorem step_halted (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ) {c : Config}
    (h : c.ordinary.state = none) : M.step A x c = c := by
  simp [step, h]

/-- Halted configurations persist under extra steps. -/
theorem runFor_eq_of_halted (M : BinaryOracleDesc) (A : Set (List Bool)) (x : List ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (h : (M.runFor A x t₁).ordinary.state = none) :
    M.runFor A x t₂ = M.runFor A x t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsucc : M.runFor A x (t₁ + (k + 1)) = M.step A x (M.runFor A x (t₁ + k)) := by
      unfold runFor
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [hsucc, ih, M.step_halted A x h]

/-- Embed an ordinary `Universal.Desc` as a `BinaryOracleDesc` that never queries the oracle. -/
@[expose] def ofDesc (d : Desc) : BinaryOracleDesc where
  tapes := d.tapes
  initial := d.q₀
  table := d.table.map fun kv => (kv.1, .step kv.2 none)

/-- `ofDesc` simulates `Universal.simulate` with identical step count and output for every oracle.
-/
theorem runFor_ofDesc (d : Desc) (A : Set (List Bool)) (x : List ℕ) (t : ℕ) :
    ((ofDesc d).runFor A x t).ordinary = ((stepOut d x)^[t] (Universal.init d, [])).1 ∧
    ((ofDesc d).runFor A x t).output = ((stepOut d x)^[t] (Universal.init d, [])).2 := by
  induction t with
  | zero => simp [runFor, init, ofDesc, Universal.init]
  | succ t ih =>
    have hM_succ : (ofDesc d).runFor A x (t + 1) =
        (ofDesc d).step A x ((ofDesc d).runFor A x t) := by
      unfold runFor
      rw [Function.iterate_succ_apply']
    have hU_succ : (stepOut d x)^[t + 1] (Universal.init d, []) =
        stepOut d x ((stepOut d x)^[t] (Universal.init d, [])) :=
      Function.iterate_succ_apply' _ _ _
    have hstep :
        (ofDesc d).step A x ((ofDesc d).runFor A x t) =
          ⟨(Universal.step d x ((ofDesc d).runFor A x t).ordinary).1,
            ((ofDesc d).runFor A x t).queryTape,
            ((ofDesc d).runFor A x t).output ++
              (Universal.step d x ((ofDesc d).runFor A x t).ordinary).2.toList⟩ := by
      set cfg := (ofDesc d).runFor A x t
      unfold step Universal.step ofDesc
      cases hst : cfg.ordinary.state with
      | none => simp
      | some q =>
        simp only [List.find?_map, Function.comp_def]
        cases hfind : d.table.find? (·.1 = cfg.ordinary.key x q) with
        | none => simp
        | some e => simp [applyInstr]
    rw [hM_succ, hstep, hU_succ, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

end BinaryOracleDesc

/-- Injective bit-string encoding of a single `BinaryOracleInstr`, using unary state labels so that
every state number is bounded by the encoded instruction length. -/
def encOracleInstr : BinaryOracleInstr ↪ List Bool where
  toFun
    | .step act qb =>
      encSum (encPair (encOption encBool) Universal.eAct) (encPair encUnary encUnary)
        (.inl (qb, act))
    | .query yes no =>
      encSum (encPair (encOption encBool) Universal.eAct) (encPair encUnary encUnary)
        (.inr (yes, no))
  inj' a b h := by
    cases a <;> cases b
    · have h' := (encSum (encPair (encOption encBool) Universal.eAct)
        (encPair encUnary encUnary)).injective h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      rw [h'.1, h'.2]
    · simp at h
    · simp at h
    · have h' := (encSum (encPair (encOption encBool) Universal.eAct)
        (encPair encUnary encUnary)).injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      rw [h'.1, h'.2]

/-- Unfolding `encOracleInstr` on `.step`. -/
theorem encOracleInstr_step (act : Act) (qb : Option Bool) :
    encOracleInstr (.step act qb) =
      encSum (encPair (encOption encBool) Universal.eAct) (encPair encUnary encUnary)
        (.inl (qb, act)) := by
  unfold encOracleInstr; rfl

/-- Unfolding `encOracleInstr` on `.query`. -/
theorem encOracleInstr_query (yes no : ℕ) :
    encOracleInstr (.query yes no) =
      encSum (encPair (encOption encBool) Universal.eAct) (encPair encUnary encUnary)
        (.inr (yes, no)) := by
  unfold encOracleInstr; rfl

/-- Injective bit-string encoding of a `Key × BinaryOracleInstr` transition entry. -/
abbrev encOracleEntry : Key × BinaryOracleInstr ↪ List Bool :=
  encPair Universal.eKey encOracleInstr

/-- Injective bit-string encoding of a `BinaryOracleDesc`, using unary tape count and initial state
(matching `Turing.MultiTapeTM.Universal.eDesc`). -/
def encBinaryOracleDesc : BinaryOracleDesc ↪ List Bool where
  toFun M :=
    encPair encUnary (encPair encUnary (encList encOracleEntry)) (M.tapes, (M.initial, M.table))
  inj' M₁ M₂ h := by
    have h' := (encPair encUnary (encPair encUnary (encList encOracleEntry))).injective h
    simp only [Prod.mk.injEq] at h'
    cases M₁; cases M₂; simp_all

/-- Unfolding `encBinaryOracleDesc` on a binary oracle description. -/
theorem encBinaryOracleDesc_apply (M : BinaryOracleDesc) :
    encBinaryOracleDesc M =
      encPair encUnary (encPair encUnary (encList encOracleEntry))
        (M.tapes, (M.initial, M.table)) := by
  unfold encBinaryOracleDesc; rfl

/-- Decode a `BinaryOracleDesc` from a bit string: leading `false` decodes an ordinary `Desc` via
`Universal.decodeDesc`; leading `true` decodes an oracle description. -/
noncomputable def decodeBinaryOracleDesc (bits : List Bool) : BinaryOracleDesc :=
  match bits with
  | false :: rest => BinaryOracleDesc.ofDesc (decodeDesc rest)
  | true :: rest =>
    letI := Classical.propDecidable
    if h : ∃ M : BinaryOracleDesc, encBinaryOracleDesc M = rest then
      h.choose
    else
      default
  | [] => BinaryOracleDesc.ofDesc (decodeDesc [])

/-- Unfolding `decodeBinaryOracleDesc` on `[]`. -/
theorem decodeBinaryOracleDesc_nil :
    decodeBinaryOracleDesc [] = BinaryOracleDesc.ofDesc (decodeDesc []) := by
  unfold decodeBinaryOracleDesc; rfl

/-- Unfolding `decodeBinaryOracleDesc` on `false :: rest`. -/
theorem decodeBinaryOracleDesc_cons_false (rest : List Bool) :
    decodeBinaryOracleDesc (false :: rest) = BinaryOracleDesc.ofDesc (decodeDesc rest) := by
  unfold decodeBinaryOracleDesc; rfl

/-- Unfolding `decodeBinaryOracleDesc` on `true :: encBinaryOracleDesc M`. -/
theorem decodeBinaryOracleDesc_cons_true_enc (M : BinaryOracleDesc) :
    decodeBinaryOracleDesc (true :: encBinaryOracleDesc M) = M := by
  simp only [decodeBinaryOracleDesc]
  have hex : ∃ M' : BinaryOracleDesc, encBinaryOracleDesc M' = encBinaryOracleDesc M := ⟨M, rfl⟩
  rw [dite_eq_left hex]
  exact encBinaryOracleDesc.injective hex.choose_spec

/-- Unfolding `decodeBinaryOracleDesc` on an invalid `true :: rest`. -/
theorem decodeBinaryOracleDesc_cons_true_of_not_exists {rest : List Bool}
    (h : ¬∃ M : BinaryOracleDesc, encBinaryOracleDesc M = rest) :
    decodeBinaryOracleDesc (true :: rest) = default := by
  simp only [decodeBinaryOracleDesc]
  rw [dite_eq_right h]

/-- Clocked evaluation of a binary program `p` with oracle `A` for `t` steps.
A leading `true :: true :: rest` in `unframe p` parses a deterministic post-processor `post` and
inner program length `len`, runs the first `len` bits of `dropFrame p` recursively with oracle `A`,
and passes `frame out ++ (dropFrame p).drop len` to `post` within the remaining step budget;
all other frames execute `decodeBinaryOracleDesc (unframe p)` directly. -/
noncomputable def oracleUniversalTMRunFor (A : Set (List Bool)) :
    List Bool → ℕ → Option (List Bool)
  | p, t =>
    match unframe p with
    | true :: true :: rest =>
      let postBits := unframe rest
      let len := BitString.binaryValue (dropFrame rest)
      let payload := dropFrame p
      let inner := payload.take len
      let aux := payload.drop len
      if _hlt : inner.length < p.length then
        letI := Classical.propDecidable
        if hex : ∃ t₁ ≤ t, (oracleUniversalTMRunFor A inner t₁).isSome then
          let t₁ := Nat.find hex
          match oracleUniversalTMRunFor A inner t₁ with
          | some out =>
            let sim := simulate (decodeDesc postBits) ((frame out ++ aux).map eBit) (t - t₁)
            if sim.2 then some (sim.1.map (· != 0)) else none
          | none => none
        else none
      else none
    | true :: false :: true :: rest =>
      let M := decodeBinaryOracleDesc rest
      let payload := dropFrame p
      let n := BitString.binaryValue (unframe payload)
      let c := BitString.binaryValue (dropFrame payload)
      letI := Classical.propDecidable
      if 2 ^ n * (2 ^ (c * n + c) + n + 1) ≤ t then
        if ∀ j : Fin (2 ^ n),
            (M.runFor A ((BitString.lowBits n j.val).map eBit) (2 ^ (c * n + c))).ordinary.state =
              none then
          some (List.ofFn fun j : Fin (2 ^ n) =>
            decide ((M.runFor A ((BitString.lowBits n j.val).map eBit)
              (2 ^ (c * n + c))).output = [eBit true]))
        else none
      else none
    | true :: false :: false :: rest =>
      let M := decodeBinaryOracleDesc rest
      let cfg := M.runFor A ((dropFrame p).map eBit) t
      if cfg.ordinary.state.isNone then some (cfg.output.map (· != 0)) else none
    | _ =>
      let M := decodeBinaryOracleDesc (unframe p)
      let cfg := M.runFor A ((dropFrame p).map eBit) t
      if cfg.ordinary.state.isNone then some (cfg.output.map (· != 0)) else none
termination_by p _ => p.length
decreasing_by all_goals exact _hlt

/-- Equation lemma for `oracleUniversalTMRunFor`. -/
theorem oracleUniversalTMRunFor_eq (A : Set (List Bool)) (p : List Bool) (t : ℕ) :
    oracleUniversalTMRunFor A p t =
      match unframe p with
      | true :: true :: rest =>
        let postBits := unframe rest
        let len := BitString.binaryValue (dropFrame rest)
        let payload := dropFrame p
        let inner := payload.take len
        let aux := payload.drop len
        if _hlt : inner.length < p.length then
          letI := Classical.propDecidable
          if hex : ∃ t₁ ≤ t, (oracleUniversalTMRunFor A inner t₁).isSome then
            let t₁ := Nat.find hex
            match oracleUniversalTMRunFor A inner t₁ with
            | some out =>
              let sim := simulate (decodeDesc postBits) ((frame out ++ aux).map eBit) (t - t₁)
              if sim.2 then some (sim.1.map (· != 0)) else none
            | none => none
          else none
        else none
      | true :: false :: true :: rest =>
        let M := decodeBinaryOracleDesc rest
        let payload := dropFrame p
        let n := BitString.binaryValue (unframe payload)
        let c := BitString.binaryValue (dropFrame payload)
        letI := Classical.propDecidable
        if 2 ^ n * (2 ^ (c * n + c) + n + 1) ≤ t then
          if ∀ j : Fin (2 ^ n),
              (M.runFor A ((BitString.lowBits n j.val).map eBit)
                (2 ^ (c * n + c))).ordinary.state = none then
            some (List.ofFn fun j : Fin (2 ^ n) =>
              decide ((M.runFor A ((BitString.lowBits n j.val).map eBit)
                (2 ^ (c * n + c))).output = [eBit true]))
          else none
        else none
      | true :: false :: false :: rest =>
        let M := decodeBinaryOracleDesc rest
        let cfg := M.runFor A ((dropFrame p).map eBit) t
        if cfg.ordinary.state.isNone then some (cfg.output.map (· != 0)) else none
      | _ =>
        let M := decodeBinaryOracleDesc (unframe p)
        let cfg := M.runFor A ((dropFrame p).map eBit) t
        if cfg.ordinary.state.isNone then some (cfg.output.map (· != 0)) else none := by
  rw [oracleUniversalTMRunFor]
  rfl

private theorem simulate_mono (d : Desc) (x : List ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {out : List ℕ} (h : simulate d x t₁ = (out, true)) : simulate d x t₂ = (out, true) := by
  have h1 := BinaryOracleDesc.runFor_ofDesc d ∅ x t₁
  have h2 := BinaryOracleDesc.runFor_ofDesc d ∅ x t₂
  have hst : ((BinaryOracleDesc.ofDesc d).runFor ∅ x t₁).ordinary.state = none := by
    rw [h1.1]
    exact Option.isNone_iff_eq_none.mp (congrArg Prod.snd h)
  have heq := (BinaryOracleDesc.ofDesc d).runFor_eq_of_halted ∅ x ht hst
  have hord : ((stepOut d x)^[t₂] (Universal.init d, [])).1 =
      ((stepOut d x)^[t₁] (Universal.init d, [])).1 := by
    rw [← h2.1, heq, h1.1]
  have hout : ((stepOut d x)^[t₂] (Universal.init d, [])).2 =
      ((stepOut d x)^[t₁] (Universal.init d, [])).2 := by
    rw [← h2.2, heq, h1.2]
  dsimp only [simulate] at h ⊢
  rw [hord, hout]
  exact h

/-- Monotonicity of `oracleUniversalTMRunFor` in the step count `t`. -/
theorem oracleUniversalTMRunFor_mono (A : Set (List Bool)) (p : List Bool) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) {x : List Bool} (h : x ∈ oracleUniversalTMRunFor A p t₁) :
    x ∈ oracleUniversalTMRunFor A p t₂ := by
  rw [oracleUniversalTMRunFor] at h ⊢
  cases hunf : unframe p with
  | nil =>
    simp only [hunf] at h ⊢
    split_ifs at h with h1
    · have hnone :
          ((decodeBinaryOracleDesc []).runFor A ((dropFrame p).map eBit) t₁).ordinary.state =
            none := Option.isNone_iff_eq_none.mp h1
      have heq := (decodeBinaryOracleDesc []).runFor_eq_of_halted A
        ((dropFrame p).map eBit) ht hnone
      rw [heq, h1]
      exact h
    · exact absurd h (Option.not_mem_none x)
  | cons b₁ r₁ =>
    cases b₁ with
    | false =>
      simp only [hunf] at h ⊢
      split_ifs at h with h1
      · have hnone :
            ((decodeBinaryOracleDesc (false :: r₁)).runFor A
              ((dropFrame p).map eBit) t₁).ordinary.state = none :=
          Option.isNone_iff_eq_none.mp h1
        have heq := (decodeBinaryOracleDesc (false :: r₁)).runFor_eq_of_halted A
          ((dropFrame p).map eBit) ht hnone
        rw [heq, h1]
        exact h
      · exact absurd h (Option.not_mem_none x)
    | true =>
      cases r₁ with
      | nil =>
        simp only [hunf] at h ⊢
        split_ifs at h with h1
        · have hnone :
              ((decodeBinaryOracleDesc [true]).runFor A
                ((dropFrame p).map eBit) t₁).ordinary.state = none :=
            Option.isNone_iff_eq_none.mp h1
          have heq := (decodeBinaryOracleDesc [true]).runFor_eq_of_halted A
            ((dropFrame p).map eBit) ht hnone
          rw [heq, h1]
          exact h
        · exact absurd h (Option.not_mem_none x)
      | cons b₂ rest =>
        cases b₂ with
        | false =>
          cases rest with
          | nil =>
            simp only [hunf] at h ⊢
            split_ifs at h with h1
            · have hnone :
                  ((decodeBinaryOracleDesc [true, false]).runFor A
                    ((dropFrame p).map eBit) t₁).ordinary.state = none :=
                Option.isNone_iff_eq_none.mp h1
              have heq := (decodeBinaryOracleDesc [true, false]).runFor_eq_of_halted A
                ((dropFrame p).map eBit) ht hnone
              rw [heq, h1]
              exact h
            · exact absurd h (Option.not_mem_none x)
          | cons b₃ rest' =>
            cases b₃ with
            | false =>
              simp only [hunf] at h ⊢
              split_ifs at h with h1
              · have hnone :
                    ((decodeBinaryOracleDesc rest').runFor A
                      ((dropFrame p).map eBit) t₁).ordinary.state = none :=
                  Option.isNone_iff_eq_none.mp h1
                have heq :=
                  (decodeBinaryOracleDesc rest').runFor_eq_of_halted A
                    ((dropFrame p).map eBit) ht hnone
                rw [heq, h1]
                exact h
              · exact absurd h (Option.not_mem_none x)
            | true =>
              simp only [hunf] at h ⊢
              split_ifs at h with hbud hall
              · rw [ite_eq_left (hbud.trans ht), ite_eq_left hall]
                exact h
              · exact absurd h (Option.not_mem_none x)
              · exact absurd h (Option.not_mem_none x)
        | true =>
          simp only [hunf] at h ⊢
          let := Classical.propDecidable
          split_ifs at h with hlt hex
          · have hex₂ : ∃ s ≤ t₂,
                (oracleUniversalTMRunFor A
                  ((dropFrame p).take (BitString.binaryValue (dropFrame rest))) s).isSome := by
              obtain ⟨s, hs, hsome⟩ := hex
              exact ⟨s, hs.trans ht, hsome⟩
            rw [dite_eq_left hlt, dite_eq_left hex₂]
            have hfind_eq : Nat.find hex₂ = Nat.find hex := by
              apply le_antisymm
              · exact Nat.find_min' hex₂ ⟨(Nat.find_spec hex).1.trans ht, (Nat.find_spec hex).2⟩
              · by_contra hltf
                push Not at hltf
                have hle1 : Nat.find hex₂ ≤ t₁ := (le_of_lt hltf).trans (Nat.find_spec hex).1
                have := Nat.find_min hex hltf
                exact this ⟨hle1, (Nat.find_spec hex₂).2⟩
            rw [hfind_eq]
            cases hout : oracleUniversalTMRunFor A
                ((dropFrame p).take (BitString.binaryValue (dropFrame rest))) (Nat.find hex) with
            | none => simp [hout] at h
            | some out =>
              simp only [hout] at h ⊢
              split_ifs at h with hsim
              · have hsim_eq : simulate (decodeDesc (unframe rest))
                    ((frame out ++
                      (dropFrame p).drop (BitString.binaryValue (dropFrame rest))).map eBit)
                    (t₁ - Nat.find hex) =
                    ((simulate (decodeDesc (unframe rest))
                      ((frame out ++
                        (dropFrame p).drop (BitString.binaryValue (dropFrame rest))).map eBit)
                      (t₁ - Nat.find hex)).1, true) :=
                  Prod.ext rfl hsim
                have hmon := simulate_mono _ _ (Nat.sub_le_sub_right ht _) hsim_eq
                rw [hmon]
                simpa using h
              · exact absurd h (Option.not_mem_none x)
          · exact absurd h (Option.not_mem_none x)
          · exact absurd h (Option.not_mem_none x)

/-- Universal multi-tape oracle description method `U^A`. -/
noncomputable def oracleUniversalTM (A : Set (List Bool)) : DescriptionMethod (List Bool) where
  run p := ⟨oracleUniversalTMRunFor A p, fun t _ hx =>
    oracleUniversalTMRunFor_mono A p t.le_succ hx⟩

/-- Time-$t$ $A$-oracle Kolmogorov complexity $K^{t, A}(x)$ in `ℕ∞`. -/
noncomputable def oracleTimeBoundedAt (t : ℕ) (A : Set (List Bool)) (x : List Bool) : ℕ∞ :=
  (oracleUniversalTM A).etimeBoundedComplexity t x

/-- Natural-number value of $K^{t, A}(x)$. -/
noncomputable def oracleTimeBoundedAtNat (t : ℕ) (A : Set (List Bool)) (x : List Bool) : ℕ :=
  (oracleTimeBoundedAt t A x).toNat

/-- Antitonicity of $K^{t, A}(x)$ in the time bound `t`. -/
theorem oracleTimeBoundedAt_anti {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Set (List Bool))
    (x : List Bool) : oracleTimeBoundedAt t₂ A x ≤ oracleTimeBoundedAt t₁ A x :=
  (oracleUniversalTM A).etimeBoundedComplexity_mono ht

/-- Witness characterization of `oracleTimeBoundedAt t A x ≤ k`. -/
theorem oracleTimeBoundedAt_le_natCast_iff {t : ℕ} {A : Set (List Bool)} {x : List Bool}
    {k : ℕ} :
    oracleTimeBoundedAt t A x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ x ∈ oracleUniversalTMRunFor A p t :=
  (oracleUniversalTM A).etimeBoundedComplexity_le_natCast_iff

/-- Fewer than `2 ^ r` strings of length `n` satisfy $K^{t, A}(x) < r$. -/
theorem card_filter_oracleTimeBoundedAt_lt (t : ℕ) (A : Set (List Bool)) (n r : ℕ) :
    (Finset.univ.filter fun x : BitString n => oracleTimeBoundedAt t A (List.ofFn x) < r).card <
      2 ^ r := by
  have h := (oracleUniversalTM A).encard_setOf_etimeBoundedComplexity_lt t r
  have hinj : Function.Injective (List.ofFn (α := Bool) (n := n)) := List.ofFn_injective
  have himg : ((Finset.univ.filter fun x : BitString n =>
      oracleTimeBoundedAt t A (List.ofFn x) < r).image List.ofFn : Set (List Bool)) ⊆
      {x : List Bool | oracleTimeBoundedAt t A x < r} := by
    rintro y hy
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hx.2
  have h1 := Set.encard_le_encard himg
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj] at h1
  exact_mod_cast h1.trans_lt h

private theorem two_mul_length_unframe_add_length_dropFrame_le :
    ∀ p : List Bool, 2 * (unframe p).length + (dropFrame p).length ≤ p.length
  | [] => by simp [unframe, dropFrame]
  | [false] => by simp [unframe, dropFrame]
  | [true] => by simp [unframe, dropFrame]
  | false :: b :: v => by simp [unframe, dropFrame]
  | true :: b :: v => by
    have ih := two_mul_length_unframe_add_length_dropFrame_le v
    simp only [unframe, dropFrame, List.length_cons]
    omega

/-- Every ordinary `universalTM` program embeds into `oracleUniversalTM A` with a fixed `3`-bit
frame overhead (`false` tag inside `frame`), so $K^{t, A}(x) \le K^t(x) + 3$ for every oracle
`A`. -/
theorem oracleTimeBoundedAt_le_timeBoundedAt_add_three (t : ℕ) (A : Set (List Bool))
    (x : List Bool) : oracleTimeBoundedAt t A x ≤ timeBoundedAt t x + 3 := by
  by_cases htop : timeBoundedAt t x = ⊤
  · rw [htop]; simp
  · obtain ⟨p, hrun, hlen⟩ := universalTM.exists_length_eq_etimeBoundedComplexity htop
    let p' := frame (false :: unframe p) ++ dropFrame p
    have hrun' : x ∈ oracleUniversalTMRunFor A p' t := by
      rw [oracleUniversalTMRunFor]
      have hunf : unframe p' = false :: unframe p := unframe_frame_append _ _
      have hdrop : dropFrame p' = dropFrame p := dropFrame_frame_append _ _
      rw [hunf, hdrop]
      have hsim := BinaryOracleDesc.runFor_ofDesc (decodeDesc (unframe p)) A
        ((dropFrame p).map eBit) t
      simp only [decodeBinaryOracleDesc, hsim.1, hsim.2]
      obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
      have hout1 : ((stepOut (decodeDesc (unframe p)) ((dropFrame p).map eBit))^[t]
          (Universal.init (decodeDesc (unframe p)), [])).2 = out :=
        congrArg Prod.fst hout
      have hout2 : ((stepOut (decodeDesc (unframe p)) ((dropFrame p).map eBit))^[t]
          (Universal.init (decodeDesc (unframe p)), [])).1.state.isNone = true :=
        congrArg Prod.snd hout
      simp only [hout2, hout1, ↓reduceIte, Option.mem_def]
    have hplen : p'.length ≤ p.length + 3 := by
      have hpf : p'.length = 2 * (unframe p).length + 3 + (dropFrame p).length := by
        simp [p', length_frame]
        omega
      have horig := two_mul_length_unframe_add_length_dropFrame_le p
      omega
    have hle1 : oracleTimeBoundedAt t A x ≤ (p'.length : ℕ∞) :=
      (oracleUniversalTM A).etimeBoundedComplexity_le_length hrun'
    have hle2 : (p'.length : ℕ∞) ≤ (p.length : ℕ∞) + 3 := by exact_mod_cast hplen
    rw [hlen] at hle2
    exact hle1.trans hle2

/-- Post-processing an oracle-produced string `x` together with an unframed auxiliary string `aux`
by a finite-state multi-tape Turing machine `tm` adds `aux.length + O(log s)` bits to `K^{t, A}`
and `T` steps to the time bound. -/
theorem oracleTimeBoundedAt_comp_multiTapeTM {k : ℕ} {State : Type} [Finite State]
    (eS : State ↪ ℕ) (tm : Turing.MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (t T s : ℕ) (x aux y : List Bool),
      oracleTimeBoundedAt t A x ≤ s →
      tm.runFor (frame x ++ aux) T = some y →
      oracleTimeBoundedAt (t + T) A y ≤ (s + aux.length + 2 * Nat.clog 2 (s + 1) + c : ℕ) := by
  have : Fintype State := Fintype.ofFinite State
  let dPost : List Bool := Universal.eDesc (Universal.desc eS Universal.eBit tm)
  refine ⟨4 * dPost.length + 7, fun A t T s x aux y hkx htm => ?_⟩
  obtain ⟨p, hplen, hrunp⟩ := oracleTimeBoundedAt_le_natCast_iff.mp hkx
  let w : ℕ := Nat.clog 2 (p.length + 1)
  have hplt : p.length < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_succ_self p.length) (Nat.le_pow_clog one_lt_two (p.length + 1))
  let lenBits : List Bool := Cslib.BitString.binaryWord w p.length
  have hlenBits : lenBits.length = w := Cslib.BitString.length_binaryWord hplt
  let rest : List Bool := frame dPost ++ lenBits
  let p' : List Bool := frame (true :: true :: rest) ++ (p ++ aux)
  have hrun' : y ∈ oracleUniversalTMRunFor A p' (t + T) := by
    rw [oracleUniversalTMRunFor]
    have hunf : unframe p' = true :: true :: rest := unframe_frame_append _ _
    have hdrop : dropFrame p' = p ++ aux := dropFrame_frame_append _ _
    rw [hunf, hdrop]
    dsimp only
    have hrest_unf : unframe rest = dPost := unframe_frame_append _ _
    have hrest_drop : dropFrame rest = lenBits := dropFrame_frame_append _ _
    have hval : Cslib.BitString.binaryValue (dropFrame rest) = p.length := by
      rw [hrest_drop]
      exact Cslib.BitString.binaryValue_binaryWord w p.length
    rw [hval, List.take_left, List.drop_left]
    have hltp : p.length < p'.length := by
      simp only [p', List.length_append, length_frame]
      omega
    let := Classical.propDecidable
    have hex : ∃ t₁ ≤ t + T, (oracleUniversalTMRunFor A p t₁).isSome :=
      ⟨t, Nat.le_add_right t T, by simp [Option.mem_def] at hrunp; simp [hrunp]⟩
    rw [dite_eq_left hltp, dite_eq_left hex]
    have ht₁_le : Nat.find hex ≤ t :=
      Nat.find_min' hex ⟨Nat.le_add_right t T, by simp [Option.mem_def] at hrunp; simp [hrunp]⟩
    have hsome1 : (oracleUniversalTMRunFor A p (Nat.find hex)).isSome := (Nat.find_spec hex).2
    obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp hsome1
    have hx₁_eq : x₁ = x := by
      have hm := oracleUniversalTMRunFor_mono A p ht₁_le (Option.mem_def.mpr hx₁)
      rw [Option.mem_def] at hm hrunp
      rw [hm] at hrunp
      exact Option.some.inj hrunp
    subst hx₁_eq
    simp only [hx₁, hrest_unf]
    have hsimT : universalTMRunFor (frame dPost ++ (frame x₁ ++ aux)) T = some y := by
      rw [universalTMRunFor_frame_eDesc_append eS tm (frame x₁ ++ aux) T]
      exact htm
    obtain ⟨out, hout, hout_map⟩ := mem_universalTMRunFor_iff.mp (Option.mem_def.mpr hsimT)
    have hunf_d : unframe (frame dPost ++ (frame x₁ ++ aux)) = dPost := unframe_frame_append _ _
    have hdrop_d : dropFrame (frame dPost ++ (frame x₁ ++ aux)) = frame x₁ ++ aux :=
      dropFrame_frame_append _ _
    rw [hunf_d, hdrop_d] at hout
    have hT_le : T ≤ t + T - Nat.find hex :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm T]; exact Nat.add_le_add_right ht₁_le T)
    have hsim_sub := simulate_mono (decodeDesc dPost) ((frame x₁ ++ aux).map eBit) hT_le hout
    simp only [hsim_sub, ↓reduceIte, Option.mem_def, Option.some.injEq]
    convert hout_map
  have hp'_len : p'.length ≤ s + aux.length + 2 * Nat.clog 2 (s + 1) + (4 * dPost.length + 7) := by
    have hclog_mono : w ≤ Nat.clog 2 (s + 1) := Nat.clog_mono_right 2 (by omega)
    have hcalc : p'.length = p.length + aux.length + 2 * w + (4 * dPost.length + 7) := by
      simp only [p', rest, List.length_append, List.length_cons, length_frame, hlenBits]
      omega
    omega
  exact oracleTimeBoundedAt_le_natCast_iff.mpr ⟨p', hp'_len, hrun'⟩

/-- Every `BinaryOracleDesc` running in time `2 ^ (c * |x| + c)` with oracle `A` generates the
length-`2 ^ n` truth table of its decided language `L` in oracle time `2 ^ ((c + 3) * n + c + 3)`
with description length `O(log (n + 2))`. -/
theorem oracleTimeBoundedAt_truthTable_of_binaryOracleDesc
    (A L : Set (List Bool)) (M : BinaryOracleDesc) (c : ℕ)
    (hM : ∀ x : List Bool,
      let cfg := M.runFor A (x.map eBit) (2 ^ (c * x.length + c))
      cfg.ordinary.state = none ∧ (x ∈ L ↔ cfg.output = [eBit true])) :
    ∃ c₀ : ℕ, ∀ n : ℕ,
      letI := Classical.decPred (· ∈ L)
      let tt : List Bool := List.ofFn fun j : Fin (2 ^ n) =>
        decide (BitString.lowBits n j.val ∈ L)
      oracleTimeBoundedAt (2 ^ ((c + 3) * n + c + 3)) A tt ≤
        (c₀ * Nat.clog 2 (n + 2) + c₀ : ℕ) := by
  classical
  let mBits : List Bool := true :: encBinaryOracleDesc M
  have hdecM : decodeBinaryOracleDesc mBits = M := decodeBinaryOracleDesc_cons_true_enc M
  let c₀ : ℕ := 2 * mBits.length + c.bits.length + 16
  refine ⟨c₀, fun n => ?_⟩
  let tt : List Bool := List.ofFn fun j : Fin (2 ^ n) =>
    decide (BitString.lowBits n j.val ∈ L)
  let p : List Bool :=
    frame (true :: false :: true :: mBits) ++ (frame n.bits.reverse ++ c.bits.reverse)
  have hrun : tt ∈ oracleUniversalTMRunFor A p (2 ^ ((c + 3) * n + c + 3)) := by
    rw [oracleUniversalTMRunFor]
    have hunf : unframe p = true :: false :: true :: mBits := unframe_frame_append _ _
    have hdrop : dropFrame p = frame n.bits.reverse ++ c.bits.reverse := dropFrame_frame_append _ _
    rw [hunf, hdrop]
    dsimp only
    rw [unframe_frame_append, dropFrame_frame_append, BitString.binaryValue_reverse_bits,
      BitString.binaryValue_reverse_bits, hdecM]
    have hbud : 2 ^ n * (2 ^ (c * n + c) + n + 1) ≤ 2 ^ ((c + 3) * n + c + 3) := by
      have hn2 : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le.trans (by
        have := Nat.lt_two_pow_self (n := n + 1); omega)
      have hsum : 2 ^ (c * n + c) + n + 1 ≤ 2 ^ (c * n + c + n + 2) := by
        have h1 : 2 ^ (c * n + c) ≤ 2 ^ (c * n + c + n + 1) :=
          Nat.pow_le_pow_right two_pos (by omega)
        have h2 : n + 1 ≤ 2 ^ (c * n + c + n + 1) :=
          hn2.trans (Nat.pow_le_pow_right two_pos (by omega))
        rw [show c * n + c + n + 2 = (c * n + c + n + 1) + 1 by omega, pow_succ]
        omega
      calc 2 ^ n * (2 ^ (c * n + c) + n + 1)
          ≤ 2 ^ n * 2 ^ (c * n + c + n + 2) := Nat.mul_le_mul_left _ hsum
        _ = 2 ^ (n + (c * n + c + n + 2)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((c + 3) * n + c + 3) := Nat.pow_le_pow_right two_pos (by nlinarith)
    have hall : ∀ j : Fin (2 ^ n),
        (M.runFor A ((BitString.lowBits n j.val).map eBit) (2 ^ (c * n + c))).ordinary.state =
          none := fun j => by
      have hlen : (BitString.lowBits n j.val).length = n := BitString.length_lowBits n j.val
      simpa [hlen] using (hM (BitString.lowBits n j.val)).1
    rw [ite_eq_left hbud, ite_eq_left hall]
    simp only [Option.mem_def, Option.some.injEq, tt]
    congr 1; funext j
    have hlen : (BitString.lowBits n j.val).length = n := BitString.length_lowBits n j.val
    exact decide_eq_decide.mpr (by simpa [hlen] using (hM (BitString.lowBits n j.val)).2.symm)
  have hplen : p.length ≤ c₀ * Nat.clog 2 (n + 2) + c₀ := by
    have hnsz : n.bits.length ≤ Nat.clog 2 (n + 2) := by
      have hsz : n.bits.length = n.size := Nat.size_eq_bits_len n
      rw [hsz, Nat.size_le]
      exact (Nat.lt_add_of_pos_right (by omega : 0 < 2)).trans_le
        (Nat.le_pow_clog one_lt_two (n + 2))
    have hlen_p : p.length =
        2 * (mBits.length + 3) + 1 + (2 * n.bits.length + 1 + c.bits.length) := by
      simp [p, length_frame]; omega
    have hclog1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos one_lt_two (by omega)
    dsimp only [c₀]
    nlinarith
  exact oracleTimeBoundedAt_le_natCast_iff.mpr ⟨p, hplen, hrun⟩

/-- Running a binary oracle machine `M` via the `true :: false :: false :: _` frame prefix directly
computes `M.runFor A (x.map eBit) t` without colliding with composite or truth-table frames,
yielding `oracleTimeBoundedAt t A y ≤ x.length + 2 * (encBinaryOracleDesc M).length + 9`. -/
theorem oracleTimeBoundedAt_of_binaryOracleDesc (A : Set (List Bool))
    (M : BinaryOracleDesc) (x y : List Bool) (t : ℕ)
    (hhalt : (M.runFor A (x.map eBit) t).ordinary.state = none)
    (hout : (M.runFor A (x.map eBit) t).output.map (· != 0) = y) :
    oracleTimeBoundedAt t A y ≤
      (x.length + 2 * (encBinaryOracleDesc M).length + 9 : ℕ) := by
  let hdr : List Bool := true :: false :: false :: true :: encBinaryOracleDesc M
  let p : List Bool := frame hdr ++ x
  have hrun : y ∈ oracleUniversalTMRunFor A p t := by
    rw [oracleUniversalTMRunFor_eq]
    have hunf : unframe p = hdr := unframe_frame_append _ _
    have hdrop : dropFrame p = x := dropFrame_frame_append _ _
    rw [hunf, hdrop]
    dsimp only [hdr]
    rw [decodeBinaryOracleDesc_cons_true_enc, Option.isNone_iff_eq_none.mpr hhalt]
    simp [hout]
  have hlen : p.length ≤ x.length + 2 * (encBinaryOracleDesc M).length + 9 := by
    simp only [p, hdr, List.length_append, length_frame, List.length_cons]
    omega
  exact oracleTimeBoundedAt_le_natCast_iff.mpr ⟨p, hlen, hrun⟩

end CslibFrontier.Computability.Kolmogorov
