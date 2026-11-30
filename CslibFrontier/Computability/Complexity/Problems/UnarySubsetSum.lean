module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime

/-!
# Unary subset sum is in P

Under binary number encoding `Cslib.Complexity.encSubsetSum`, `Cslib.Complexity.SubsetSum` is
`NP`-complete (`Cslib.Complexity.SubsetSum_npComplete`), because the standard dynamic-programming
algorithm takes time polynomial in the target magnitude rather than its bit-length. Under unary
encoding of the candidate numbers and target (`Cslib.Complexity.encUnarySubsetSum`), the same
Boolean dynamic program runs in polynomial time on a multi-tape Turing machine, placing unary
subset sum in `P` (`Cslib.Complexity.SubsetSum.mem_P_unary`).

## Main definitions

* `Cslib.Complexity.encUnarySubsetSum`: unary encoding of `SubsetSumInstance` as a framed list of
  unary natural numbers paired with a unary target.
* `Cslib.Complexity.SubsetSum.boolStep`, `Cslib.Complexity.SubsetSum.boolTable`,
  `Cslib.Complexity.SubsetSum.unaryDecider`: Boolean dynamic-programming step, reachability table
  of length `target + 1`, and polynomial-time decider.

## Main results

* `Cslib.Complexity.SubsetSum.boolTable_getD_iff`: entry `j ≤ target` of `boolTable xs target` is
  `true` iff some subsequence of `xs` sums to `j`.
* `Cslib.Complexity.SubsetSum.unaryDecider_eq_true_iff`: `unaryDecider` decides `SubsetSum`.
* `Cslib.Complexity.SubsetSum.computableInPolyTime_boolTable`: `boolTable` is computable in
  polynomial time with respect to unary encodings.
* `Cslib.Complexity.SubsetSum.mem_P_unary`: `SubsetSum ∈ P encUnarySubsetSum`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open scoped List

/-- Unary encoding of `SubsetSumInstance`: the list of candidate numbers encoded as a framed list
of unary naturals, paired with the target encoded in unary. -/
def encUnarySubsetSum : SubsetSumInstance ↪ List Bool :=
  { toFun := fun x => encPair (encList encUnary) encUnary (x.numbers, x.target)
    inj' := by
      intro x y h
      have hp := (encPair (encList encUnary) encUnary).injective h
      cases x; cases y
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rfl }

namespace SubsetSum

private theorem encUnary_numbers_polyTime :
    ComputableInPolyTime SubsetSumInstance.numbers encUnarySubsetSum (encList encUnary) :=
  (ComputableInPolyTime.fst (encList encUnary) encUnary).comp
    (ComputableInPolyTime.of_eq (encIn := encUnarySubsetSum)
      (encOut := encPair (encList encUnary) encUnary) fun _ => rfl)

private theorem encUnary_target_polyTime :
    ComputableInPolyTime SubsetSumInstance.target encUnarySubsetSum encUnary :=
  (ComputableInPolyTime.snd (encList encUnary) encUnary).comp
    (ComputableInPolyTime.of_eq (encIn := encUnarySubsetSum)
      (encOut := encPair (encList encUnary) encUnary) fun _ => rfl)

/-- One Boolean dynamic-programming step with horizon `t`: updates reachability vector
`dp : List Bool` of length `t + 1` with item weight `s`. -/
@[expose] def boolStep (t : ℕ) (dp : List Bool) (s : ℕ) : List Bool :=
  (List.range (t + 1)).map fun j =>
    dp.getD j false || (decide (s ≤ j) && dp.getD (j - s) false)

/-- Boolean subset-sum DP table of length `t + 1` after processing candidate list `xs`. -/
@[expose] def boolTable (xs : List ℕ) (t : ℕ) : List Bool :=
  xs.foldl (boolStep t) (true :: List.replicate t false)

/-- Polynomial-time decider for unary `SubsetSum`. -/
@[expose] def unaryDecider (x : SubsetSumInstance) : Bool :=
  (boolTable x.numbers x.target).getD x.target false

private lemma boolStep_length (t : ℕ) (dp : List Bool) (s : ℕ) :
    (boolStep t dp s).length = t + 1 := by
  simp [boolStep]

private lemma boolTable_length (xs : List ℕ) (t : ℕ) :
    (boolTable xs t).length = t + 1 := by
  unfold boolTable
  suffices ∀ (acc : List Bool), acc.length = t + 1 →
      (xs.foldl (boolStep t) acc).length = t + 1 by
    exact this _ (by simp)
  induction xs with
  | nil => intro acc h; exact h
  | cons a rest ih =>
    intro acc _
    exact ih (boolStep t acc a) (boolStep_length t acc a)

private lemma boolStep_getD (t : ℕ) (dp : List Bool) (s j : ℕ) (hj : j ≤ t) :
    (boolStep t dp s).getD j false =
      (dp.getD j false || (decide (s ≤ j) && dp.getD (j - s) false)) := by
  have hjlt : j < t + 1 := by omega
  rw [List.getD_eq_getElem?_getD, boolStep, List.getElem?_map, List.getElem?_range hjlt]
  rfl

/-- Exact characterization of `boolTable`: for every `j ≤ t`, entry `j` is `true` iff some
subsequence of `xs` sums to `j`. -/
theorem boolTable_getD_iff (xs : List ℕ) (t : ℕ) :
    ∀ j ≤ t, (boolTable xs t).getD j false = true ↔ ∃ S, S <+ xs ∧ S.sum = j := by
  induction xs using List.reverseRecOn with
  | nil =>
    intro j hj
    dsimp only [boolTable, List.foldl_nil]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, true_iff]
      exact ⟨[], List.Sublist.slnil, rfl⟩
    | succ k =>
      have hk : k < t := by omega
      rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp only [hk, ↓reduceIte, Option.getD_some, Bool.false_eq_true, false_iff]
      rintro ⟨S, hS, hsum⟩
      rw [List.sublist_nil.mp hS] at hsum
      simp at hsum
  | append_singleton rest a ih =>
    intro j hj
    rw [boolTable, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (boolStep t (boolTable rest t) a).getD j false = true ↔ _
    rw [boolStep_getD t _ a j hj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih j hj]
    constructor
    · rintro (⟨S, hS, hsum⟩ | ⟨haj, hprev⟩)
      · exact ⟨S, hS.trans (List.sublist_append_left rest [a]), hsum⟩
      · obtain ⟨S, hS, hsum⟩ := (ih (j - a) (by omega)).mp hprev
        refine ⟨S ++ [a], hS.append (List.Sublist.refl [a]), ?_⟩
        rw [List.sum_append, List.sum_singleton, hsum]
        omega
    · rintro ⟨S, hS, hsum⟩
      obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
      rcases List.sublist_singleton.mp hS₂ with rfl | rfl
      · left
        exact ⟨S₁, hS₁, by simpa using hsum⟩
      · right
        rw [List.sum_append, List.sum_singleton] at hsum
        refine ⟨by omega, (ih (j - a) (by omega)).mpr ⟨S₁, hS₁, by omega⟩⟩

/-- `unaryDecider` decides `SubsetSum`. -/
theorem unaryDecider_eq_true_iff (x : SubsetSumInstance) :
    unaryDecider x = true ↔ x ∈ SubsetSum := by
  rw [unaryDecider, boolTable_getD_iff x.numbers x.target x.target le_rfl,
    mem_SubsetSum_iff_sublist]

private theorem computableInPolyTime_boolStep :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => boolStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encBits := by
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (List.range (p.1.1 + 1)).map fun j =>
          p.1.2.getD j false || (decide (p.2 ≤ j) && p.1.2.getD (j - p.2) false))
      (encPair (encPair encUnary encBits) encUnary) (encList encBool) := by
    refine ComputableInPolyTime.mapWith
      (encP := encPair (encPair encUnary encBits) encUnary) (encA := encUnary) (encB := encBool)
      (par := id) (list := fun p => List.range (p.1.1 + 1))
      (f := fun q => q.1.1.2.getD q.2 false ||
        (decide (q.1.2 ≤ q.2) && q.1.1.2.getD (q.2 - q.1.2) false))
      ?_ ComputableInPolyTime.id' (by fun_prop)
    have hdp : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBits := by fun_prop
    have hj : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary := by fun_prop
    have hs : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary := by fun_prop
    have h1 := ComputableInPolyTime.bitsGetDWithInput hdp hj false
    have h2 := ComputableInPolyTime.unary_le' hs hj
    have h3 := ComputableInPolyTime.bitsGetDWithInput hdp
      (ComputableInPolyTime.unary_sub' hj hs) false
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `boolTable` is computable in polynomial time when both the candidate numbers and the target are
encoded in unary. -/
theorem computableInPolyTime_boolTable :
    ComputableInPolyTime (fun p : List ℕ × ℕ => boolTable p.1 p.2)
      (encPair (encList encUnary) encUnary) encBits := by
  have hpar : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
      (encPair (encList encUnary) encUnary) encUnary := by fun_prop
  have hlist : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime (fun p : List ℕ × ℕ => true :: List.replicate p.2 false)
      (encPair (encList encUnary) encUnary) encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
      ((ComputableInPolyTime.bitsReplicate false).comp hpar)
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) (encP := encUnary) hpar hlist hinit computableInPolyTime_boolStep
    (B := fun p => p.2 + 1) ?_ ?_
  · refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have hlen := length_le_encPair_right (encList encUnary) encUnary p
    simp only [encUnary_apply, List.length_replicate, pow_one, Nat.one_mul] at hlen ⊢
    omega
  · intro p i _
    simp only [encBits_apply]
    have := boolTable_length (p.1.take i) p.2
    unfold boolTable at this
    omega

/-- **Unary subset sum is in `P`**: `SubsetSum` with unary-encoded numbers and target is decidable
in polynomial time on a multi-tape Turing machine. -/
theorem mem_P_unary : SubsetSum ∈ P encUnarySubsetSum := by
  refine ⟨unaryDecider, ?_, fun x => (unaryDecider_eq_true_iff x).symm⟩
  have htab : ComputableInPolyTime
      (fun x : SubsetSumInstance => boolTable x.numbers x.target)
      encUnarySubsetSum encBits :=
    computableInPolyTime_boolTable.comp
      (encUnary_numbers_polyTime.prod encUnary_target_polyTime)
  exact ComputableInPolyTime.bitsGetDWithInput htab encUnary_target_polyTime false

end SubsetSum

end Cslib.Complexity
