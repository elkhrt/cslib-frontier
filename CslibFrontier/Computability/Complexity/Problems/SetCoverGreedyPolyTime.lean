module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists

/-!
# Polynomial-Time Unweighted Greedy Set Cover

Provides an executable polynomial-time unweighted greedy Set Cover algorithm
`greedySetCover : SetSystem → List ℕ`, proves exact agreement with `SetSystem.greedyIndices`,
certifies polynomial-time computability (`computableInPolyTime_greedySetCover`), and establishes
the `(1 + ln |U|)`-approximation guarantee for `minSetCover`
(`minSetCover_isApprox_greedySetCover`).
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Unweighted Greedy Set Cover -/

/-- Deduplicate a list of natural numbers preserving first occurrence order. -/
def dedupNat (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

private theorem mem_dedupNat {l : List ℕ} {x : ℕ} : x ∈ dedupNat l ↔ x ∈ l :=
  mem_selectDistinct_replicate

private theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  nodup_selectDistinct _ _

private theorem length_dedupNat (l : List ℕ) : (dedupNat l).length = l.toFinset.card :=
  length_selectDistinct_replicate l

private theorem toFinset_dedupNat (l : List ℕ) : (dedupNat l).toFinset = l.toFinset := by
  ext x; simp [mem_dedupNat]

private theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  fun_prop

/-- Number of elements of `R` covered by `A`. When `R` is `Nodup`, equals
`(A.toFinset ∩ R.toFinset).card`. -/
def coverGain (R A : List ℕ) : ℕ :=
  (R.filter fun u => decide (u ∈ A)).length

private theorem coverGain_eq_card_inter {R A : List ℕ} (hR : R.Nodup) :
    coverGain R A = (A.toFinset ∩ R.toFinset).card := by
  unfold coverGain
  rw [← List.toFinset_card_of_nodup (hR.filter _)]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter, and_comm]

/-- Scan `List.range S.sets.length` to pick the earliest index maximizing `coverGain R (S.sets[i])`,
returning `(bestIdx, bestGain)` (with `bestGain = 0` iff no set hits `R`). -/
def bestGreedyPair (S : SetSystem) (R : List ℕ) : ℕ × ℕ :=
  (List.range S.sets.length).foldl
    (fun acc i =>
      let g := coverGain R (S.sets.getD i [])
      if acc.2 < g then (i, g) else acc)
    (0, 0)

/-- One round of executable unweighted greedy Set Cover on state `(R, chosenRev)`. -/
def greedyStep (S : SetSystem) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let bp := bestGreedyPair S st.1
  if bp.2 = 0 then st
  else (st.1.filter fun u => !decide (u ∈ S.sets.getD bp.1 []), bp.1 :: st.2)

/-- Executable polynomial-time unweighted greedy Set Cover matching `SetSystem.greedyIndices`. -/
def greedySetCover (S : SetSystem) : List ℕ :=
  let R₀ := dedupNat S.ground
  ((greedyStep S)^[R₀.length] (R₀, [])).2.reverse

private theorem bestGreedyPair_foldl_props (S : SetSystem) (R : List ℕ) (n : ℕ) :
    let res := (List.range n).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    (∀ i < n, coverGain R (S.sets.getD i []) ≤ res.2) ∧
      (res.2 = 0 ↔ ∀ i < n, coverGain R (S.sets.getD i []) = 0) ∧
      (0 < res.2 →
        res.1 < n ∧ res.2 = coverGain R (S.sets.getD res.1 []) ∧
          ∀ j < res.1, coverGain R (S.sets.getD j []) < res.2) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    exact ⟨fun _ h => by omega, ⟨fun _ _ h => by omega, fun _ => trivial⟩, fun h => by omega⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hmax, hzero, hpos⟩ := ih
    set acc := (List.range n).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    dsimp only
    split_ifs with hlt
    · refine ⟨fun i hi => ?_, ?_, fun _ => ⟨Nat.lt_succ_self n, rfl, fun j hj => ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
        · exact (hmax i hin).trans hlt.le
        · exact le_rfl
      · constructor
        · intro h0; omega
        · intro hall; exact hall n (Nat.lt_succ_self n)
      · exact (hmax j hj).trans_lt hlt
    · have hle : coverGain R (S.sets.getD n []) ≤ acc.2 := not_lt.1 hlt
      refine ⟨fun i hi => ?_, ?_, fun hp => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
        · exact hmax i hin
        · exact hle
      · constructor
        · intro h0 i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
          · exact hzero.1 h0 i hin
          · omega
        · intro hall
          exact hzero.2 fun i hin => hall i (Nat.lt_succ_of_lt hin)
      · obtain ⟨h1, h2, h3⟩ := hpos hp
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem idxOf_lt_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (hp : l.Pairwise (· < ·)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) :
    l.idxOf a < l.idxOf b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 ha with rfl | hax
    · rcases List.mem_cons.1 hb with rfl | hbx
      · exact absurd hab (lt_irrefl _)
      · have hne : a ≠ b := ne_of_lt hab
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
    · rcases List.mem_cons.1 hb with rfl | hbx
      · exact absurd (hp.1 a hax) (not_lt_of_gt hab)
      · have hne1 : x ≠ a := ne_of_lt (hp.1 a hax)
        have hne2 : x ≠ b := ne_of_lt (hp.1 b hbx)
        simp only [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2]
        exact Nat.succ_lt_succ (ih hp.2 hax hbx)

private theorem pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- `bestGreedyPair S R` agrees identically with `Cslib.Algorithms.Lean.SetCover.bestSet` for unit
weights on `List.finRange S.sets.length`. -/
private theorem bestGreedyPair_spec_bestSet (S : SetSystem) {R : List ℕ} (hR : R.Nodup) :
    let bp := bestGreedyPair S R
    let bs := Cslib.Algorithms.Lean.SetCover.bestSet
      (fun i : Fin S.sets.length => S.sets[i].toFinset)
      (fun _ => (1 : ℝ)) (List.finRange S.sets.length) R.toFinset
    (bp.2 = 0 ↔ bs = none) ∧
      ∀ (i : Fin S.sets.length), bs = some i → bp.1 = i.1 ∧ 0 < bp.2 := by
  dsimp only [bestGreedyPair]
  obtain ⟨hmax, hzero, hpos⟩ := bestGreedyPair_foldl_props S R S.sets.length
  set bp := (List.range S.sets.length).foldl
    (fun acc i =>
      let g := coverGain R (S.sets.getD i [])
      if acc.2 < g then (i, g) else acc)
    (0, 0)
  have hgain (i : Fin S.sets.length) :
      coverGain R (S.sets.getD i.1 []) = (S.sets[i].toFinset ∩ R.toFinset).card := by
    rw [List.getD_eq_getElem _ _ i.isLt, coverGain_eq_card_inter hR, Fin.getElem_fin]
  have hnone : bp.2 = 0 ↔
      Cslib.Algorithms.Lean.SetCover.bestSet
        (fun i : Fin S.sets.length => S.sets[i].toFinset)
        (fun _ => (1 : ℝ)) (List.finRange S.sets.length) R.toFinset = none := by
    rw [Cslib.Algorithms.Lean.SetCover.bestSet_eq_none_iff, hzero]
    constructor
    · intro h j _
      rw [← Finset.card_eq_zero, ← hgain j]
      exact h j.1 j.isLt
    · intro h i hi
      rw [hgain ⟨i, hi⟩, h ⟨i, hi⟩ (List.mem_finRange _), Finset.card_empty]
  refine ⟨hnone, fun i hbs => ?_⟩
  have hbp_pos : 0 < bp.2 := by
    by_contra h0
    have heq0 : bp.2 = 0 := by omega
    rw [hnone.1 heq0] at hbs
    cases hbs
  obtain ⟨hbp_lt, hbp_gain, hbp_first⟩ := hpos hbp_pos
  obtain ⟨_, hi_ne, hi_min⟩ := Cslib.Algorithms.Lean.SetCover.bestSet_spec hbs
  have hi_pos : 0 < coverGain R (S.sets.getD i.1 []) := by
    rw [hgain i]
    exact hi_ne.card_pos
  have hbp_ne : ((S.sets[bp.1]'hbp_lt).toFinset ∩ R.toFinset).Nonempty := by
    rw [← Finset.card_pos, ← Fin.getElem_fin (i := ⟨bp.1, hbp_lt⟩), ← hgain ⟨bp.1, hbp_lt⟩,
      ← hbp_gain]
    exact hbp_pos
  have hcost_le := hi_min ⟨bp.1, hbp_lt⟩ (List.mem_finRange _) hbp_ne
  simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, ← hgain] at hcost_le
  have hbp_le_i : bp.2 ≤ coverGain R (S.sets.getD i.1 []) := by
    rw [hbp_gain]
    have h1 : (0 : ℝ) < coverGain R (S.sets.getD i.1 []) := by exact_mod_cast hi_pos
    have h2 : (0 : ℝ) < coverGain R (S.sets.getD bp.1 []) := by
      rw [← hbp_gain]; exact_mod_cast hbp_pos
    have hreal : (coverGain R (S.sets.getD bp.1 []) : ℝ) ≤ coverGain R (S.sets.getD i.1 []) :=
      (one_div_le_one_div h1 h2).1 hcost_le
    exact_mod_cast hreal
  have hi_le_bp : coverGain R (S.sets.getD i.1 []) ≤ bp.2 := hmax i.1 i.isLt
  have hgain_eq : coverGain R (S.sets.getD i.1 []) = bp.2 := le_antisymm hi_le_bp hbp_le_i
  have hbp_le_idx : bp.1 ≤ i.1 := by
    by_contra hlt
    push Not at hlt
    have := hbp_first i.1 hlt
    omega
  have hi_le_idx : i.1 ≤ bp.1 := by
    by_contra hlt
    push Not at hlt
    let L := (List.finRange S.sets.length).filter fun j =>
      decide (S.sets[j].toFinset ∩ R.toFinset).Nonempty
    have hpair : L.Pairwise (· < ·) := (pairwise_lt_finRange S.sets.length).filter _
    have hmem_bp : (⟨bp.1, hbp_lt⟩ : Fin S.sets.length) ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hbp_ne
    have hmem_i : i ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hi_ne
    have hidx_lt : L.idxOf ⟨bp.1, hbp_lt⟩ < L.idxOf i :=
      idxOf_lt_of_pairwise_lt hpair hmem_bp hmem_i hlt
    have harg := (List.argmin_eq_some_iff.1 hbs).2.2 ⟨bp.1, hbp_lt⟩ hmem_bp
    have hcost_eq :
        Cslib.Algorithms.Lean.SetCover.costPerUncovered
          (fun j : Fin S.sets.length => S.sets[j].toFinset) (fun _ => (1 : ℝ)) R.toFinset
          ⟨bp.1, hbp_lt⟩ ≤
        Cslib.Algorithms.Lean.SetCover.costPerUncovered
          (fun j : Fin S.sets.length => S.sets[j].toFinset) (fun _ => (1 : ℝ)) R.toFinset i := by
      simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, ← hgain, hgain_eq, ← hbp_gain]
      exact le_rfl
    have hidx_le : L.idxOf i ≤ L.idxOf ⟨bp.1, hbp_lt⟩ := harg hcost_eq
    omega
  exact ⟨le_antisymm hbp_le_idx hi_le_idx, hbp_pos⟩

private theorem greedyStep_iterate_eq_greedyLoop (S : SetSystem) (k : ℕ) :
    ∀ (R acc : List ℕ), R.Nodup →
      (((greedyStep S)^[k] (R, acc)).2.reverse =
        acc.reverse ++
          (Cslib.Algorithms.Lean.SetCover.greedyLoop
            (fun i : Fin S.sets.length => S.sets[i].toFinset) (fun _ => (1 : ℝ))
            (List.finRange S.sets.length) k R.toFinset).map Fin.val) := by
  induction k with
  | zero =>
    intro R acc _
    simp [Cslib.Algorithms.Lean.SetCover.greedyLoop]
  | succ k ih =>
    intro R acc hR
    rw [Function.iterate_succ_apply]
    unfold Cslib.Algorithms.Lean.SetCover.greedyLoop
    obtain ⟨hnone, hsome⟩ := bestGreedyPair_spec_bestSet S hR
    cases hbs : Cslib.Algorithms.Lean.SetCover.bestSet
        (fun i : Fin S.sets.length => S.sets[i].toFinset) (fun _ => (1 : ℝ))
        (List.finRange S.sets.length) R.toFinset with
    | none =>
      have h0 : (bestGreedyPair S R).2 = 0 := hnone.2 hbs
      have hstep0 : greedyStep S (R, acc) = (R, acc) := by
        simp [greedyStep, h0]
      rw [hstep0]
      simp only [List.map_nil, List.append_nil]
      have hfix : ∀ m : ℕ, (greedyStep S)^[m] (R, acc) = (R, acc) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm, hstep0]
      rw [hfix k]
    | some i =>
      obtain ⟨hidx, hpos⟩ := hsome i hbs
      have hne0 : (bestGreedyPair S R).2 ≠ 0 := by omega
      let R' := R.filter fun u => !decide (u ∈ S.sets.getD i.1 [])
      have hstep1 : greedyStep S (R, acc) = (R', i.1 :: acc) := by
        simp [greedyStep, hne0, hidx, R']
      rw [hstep1]
      have hR'_nodup : R'.Nodup := hR.filter _
      have hR'_finset : R'.toFinset = R.toFinset \ S.sets[i].toFinset := by
        ext u
        simp only [R', List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not, Finset.mem_sdiff, List.getD_eq_getElem _ _ i.isLt,
          Fin.getElem_fin]
      rw [ih R' (i.1 :: acc) hR'_nodup, hR'_finset]
      simp [List.reverse_cons]

/-- **`greedySetCover S` equals `S.greedyIndices.map Fin.val`** identically on every `SetSystem`. -/
theorem greedySetCover_eq_greedyIndices (S : SetSystem) :
    greedySetCover S = S.greedyIndices.map Fin.val := by
  unfold greedySetCover SetSystem.greedyIndices Cslib.Algorithms.Lean.SetCover.greedy
  dsimp only
  have hlen : (dedupNat S.ground).length = S.ground.toFinset.card := length_dedupNat S.ground
  have h := greedyStep_iterate_eq_greedyLoop S (dedupNat S.ground).length
    (dedupNat S.ground) [] (nodup_dedupNat S.ground)
  rw [toFinset_dedupNat, hlen] at h
  rw [hlen]
  simpa using h

/-- `greedySetCover` returns a valid cover list on every coverable `SetSystem`. -/
theorem greedySetCover_isCoverList {S : SetSystem} (hS : S.Coverable) :
    S.isCoverList (greedySetCover S) = true := by
  rw [greedySetCover_eq_greedyIndices, SetSystem.isCoverList_eq_true_iff]
  refine ⟨fun i hi => ?_, fun u hu => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact j.isLt
  · obtain ⟨j, hj, huj⟩ := S.greedyIndices_isCover hS u hu
    exact ⟨j.1, List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩, j.isLt, huj⟩

/-- `greedySetCover` achieves the `(1 + Real.log |U|)` approximation ratio on `minSetCover`. -/
theorem greedySetCover_length_le_one_add_log {S : SetSystem} (hS : S.Coverable) :
    ((greedySetCover S).length : ℝ) ≤ (1 + Real.log S.ground.toFinset.card) * S.optCoverSize := by
  rw [greedySetCover_eq_greedyIndices, List.length_map]
  exact S.greedyIndices_length_le_one_add_log hS

/-! ### Polynomial-Time Computability of `greedySetCover` -/

private theorem computableInPolyTime_coverGain :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => coverGain p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encUnary := by
  unfold coverGain
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.1.filter fun u => decide (u ∈ p.2))
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
    filterWithInput (fst _ _)
      (decide_mem ((snd (encList encNat) (encList encNat)).comp' (fst _ _)) (snd _ _))
  exact (length_list encNat).comp' hfilt

private theorem bestGreedyPair_foldl_fst_le (S : SetSystem) (R : List ℕ) (m : ℕ) :
    ((List.range m).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).1 ≤ m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    split_ifs
    · exact Nat.le_succ m
    · exact ihm.trans (Nat.le_succ m)

private theorem bestGreedyPair_foldl_bound (S : SetSystem) (R : List ℕ) (k : ℕ)
    (hk : k ≤ S.sets.length) :
    let acc := ((List.range S.sets.length).take k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    acc.1 ≤ S.sets.length ∧ acc.2 ≤ R.length := by
  have htake : (List.range S.sets.length).take k = List.range k := by
    rw [List.take_range, Nat.min_eq_left hk]
  rw [htake]
  obtain ⟨_, _, hpos⟩ := bestGreedyPair_foldl_props S R k
  have h1 : ((List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).1 ≤ S.sets.length := (bestGreedyPair_foldl_fst_le S R k).trans hk
  have h2 : ((List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)).2 ≤ R.length := by
    set acc := (List.range k).foldl
      (fun acc i =>
        let g := coverGain R (S.sets.getD i [])
        if acc.2 < g then (i, g) else acc)
      (0, 0)
    rcases Nat.eq_zero_or_pos acc.2 with h0 | hp
    · omega
    · obtain ⟨_, heq, _⟩ := hpos hp
      rw [heq]
      exact List.length_filter_le _ _
  exact ⟨h1, h2⟩

private theorem computableInPolyTime_bestGreedyPair :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => bestGreedyPair p.1 p.2)
      (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary) := by
  unfold bestGreedyPair
  have hlist : ComputableInPolyTime
      (fun p : SetSystem × List ℕ => List.range p.1.sets.length)
      (encPair encSetSystem (encList encNat)) (encList encUnary) := by fun_prop
  have hsets : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.sets)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encNatSetList := by fun_prop
  have hR : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary := by fun_prop
  have hacc : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encPair encUnary encUnary) := by fun_prop
  have hacc2 : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary := by fun_prop
  have hAi : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.sets.getD q.2 [])
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encList encNat) :=
    listGetDWithInput hsets hi []
  have hg : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ =>
        coverGain q.1.1.2 (q.1.1.1.sets.getD q.2 []))
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      encUnary :=
    computableInPolyTime_coverGain.comp' (hR.prod hAi)
  have hstep : ComputableInPolyTime
      (fun q : ((SetSystem × List ℕ) × (ℕ × ℕ)) × ℕ =>
        let g := coverGain q.1.1.2 (q.1.1.1.sets.getD q.2 [])
        if q.1.2.2 < g then (q.2, g) else q.1.2)
      (encPair (encPair (encPair encSetSystem (encList encNat)) (encPair encUnary encUnary))
        encUnary)
      (encPair encUnary encUnary) :=
    ite_decide (unary_lt' hacc2 hg) (hi.prod hg) hacc
  have hB : PolyBounded
      (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
      (fun p : SetSystem × List ℕ => 2 * (p.1.sets.length + p.2.length) + 10) := by
    have h1 : PolyBounded
        (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
        (fun p => (encUnary p.1.sets.length).length) :=
      (by fun_prop : ComputableInPolyTime (fun p : SetSystem × List ℕ => p.1.sets.length)
        (encPair encSetSystem (encList encNat)) encUnary).polyBounded_length
    have h2 : PolyBounded
        (fun p : SetSystem × List ℕ => (encPair encSetSystem (encList encNat) p).length)
        (fun p => (encUnary p.2.length).length) :=
      (by fun_prop : ComputableInPolyTime (fun p : SetSystem × List ℕ => p.2.length)
        (encPair encSetSystem (encList encNat)) encUnary).polyBounded_length
    exact (((PolyBounded.const 2).mul (h1.add h2)).add (PolyBounded.const 10)).mono fun p => by
      simp only [encUnary_apply, List.length_replicate]
      omega
  exact foldlWith (par := fun p => p) id' hlist (const (0, 0)) hstep hB fun p i hi_le => by
    rw [List.length_range] at hi_le
    obtain ⟨h1, h2⟩ := bestGreedyPair_foldl_bound p.1 p.2 i hi_le
    dsimp only at h1 h2 ⊢
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

private def greedyStepCore (st : List ℕ × List ℕ) (bp : ℕ × ℕ) (A : List ℕ) : List ℕ × List ℕ :=
  if bp.2 = 0 then st else (st.1.filter fun u => !decide (u ∈ A), bp.1 :: st.2)

private theorem computableInPolyTime_greedyStepCore :
    ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => greedyStepCore q.1 q.2.1 q.2.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair (encList encNat) (encList encUnary)) := by
  unfold greedyStepCore
  have hst : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair (encList encNat) (encList encUnary)) := fst _ _
  have hR : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) := (fst _ _).comp' hst
  have hch : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.1.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encUnary) := (snd _ _).comp' hst
  have hbp : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.1)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encPair encUnary encUnary) := (fst _ _).comp' (snd _ _)
  have hA : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) := (snd _ _).comp' (snd _ _)
  have hcond : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => decide (q.2.1.2 = 0))
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat))) encBool :=
    decide_eq' hbp.snd' (const 0)
  have hR' : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) =>
        q.1.1.filter fun u => !decide (u ∈ q.2.2))
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encNat) :=
    filterWithInput (test := fun q u => !decide (u ∈ q.2.2)) hR
      (bool_not.comp' (decide_mem (hA.comp' (fst _ _)) (snd _ _)))
  have hch' : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => q.2.1.1 :: q.1.2)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encPair encUnary encUnary) (encList encNat)))
      (encList encUnary) :=
    cons' hbp.fst' hch
  have hres := ite_decide (condition := fun q => q.2.1.2 = 0) hcond hst (hR'.prod hch')
  exact hres

private theorem computableInPolyTime_greedyStep :
    ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => greedyStep p.1 p.2)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary)))
      (encPair (encList encNat) (encList encUnary)) := by
  have heq : (fun p : SetSystem × (List ℕ × List ℕ) => greedyStep p.1 p.2) =
      (fun p : SetSystem × (List ℕ × List ℕ) =>
        greedyStepCore p.2 (bestGreedyPair p.1 p.2.1)
          (p.1.sets.getD (bestGreedyPair p.1 p.2.1).1 [])) := by
    funext p; rfl
  rw [heq]
  have hS : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.1)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) encSetSystem :=
    fst _ _
  have hst : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.2)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary)))
      (encPair (encList encNat) (encList encUnary)) := snd _ _
  have hR : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.2.1)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) (encList encNat) :=
    (fst _ _).comp' hst
  have hsets : ComputableInPolyTime (fun p : SetSystem × (List ℕ × List ℕ) => p.1.sets)
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) encNatSetList :=
    computableInPolyTime_setSystemSets.comp' hS
  have hbp := computableInPolyTime_bestGreedyPair.comp' (hS.prod hR)
  have hA : ComputableInPolyTime
      (fun p : SetSystem × (List ℕ × List ℕ) => p.1.sets.getD (bestGreedyPair p.1 p.2.1).1 [])
      (encPair encSetSystem (encPair (encList encNat) (encList encUnary))) (encList encNat) :=
    listGetDWithInput hsets hbp.fst' []
  have hres := computableInPolyTime_greedyStepCore.comp' (hst.prod (hbp.prod hA))
  exact hres

private theorem greedyStep_iterate_inv (S : SetSystem) (R₀ : List ℕ) (k : ℕ) :
    let st := (greedyStep S)^[k] (R₀, [])
    List.Sublist st.1 R₀ ∧ st.2.length ≤ k ∧ ∀ i ∈ st.2, i ≤ S.sets.length := by
  induction k with
  | zero => exact ⟨List.Sublist.refl _, le_rfl, fun _ h => by cases h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hsub, hlen, hmem⟩ := ih
    set st := (greedyStep S)^[k] (R₀, [])
    dsimp only [greedyStep]
    split_ifs with h0
    · exact ⟨hsub, hlen.trans (Nat.le_succ k), hmem⟩
    · have hbp1 : (bestGreedyPair S st.1).1 ≤ S.sets.length :=
        bestGreedyPair_foldl_fst_le S st.1 S.sets.length
      refine ⟨(List.filter_sublist).trans hsub, by simp; omega, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi'
      · exact hbp1
      · exact hmem i hi'

/-- **`greedySetCover` is computable in polynomial time** (unary output list `encList encUnary`
and hence binary `encList encNat`). -/
@[fun_prop]
theorem computableInPolyTime_greedySetCover_unary :
    ComputableInPolyTime greedySetCover encSetSystem (encList encUnary) := by
  unfold greedySetCover
  have hR0 : ComputableInPolyTime (fun S : SetSystem => dedupNat S.ground)
      encSetSystem (encList encNat) :=
    computableInPolyTime_dedupNat.comp' computableInPolyTime_setSystemGround
  have hcount : ComputableInPolyTime (fun S : SetSystem => (dedupNat S.ground).length)
      encSetSystem encUnary :=
    (length_list encNat).comp' hR0
  have hinit : ComputableInPolyTime (fun S : SetSystem => (dedupNat S.ground, ([] : List ℕ)))
      encSetSystem (encPair (encList encNat) (encList encUnary)) :=
    hR0.prod (const [])
  have hB : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
      (fun S : SetSystem =>
        2 * (encList encNat (dedupNat S.ground)).length + 1 +
          ((dedupNat S.ground).length * (2 * S.sets.length + 2) + 2)) := by
    have h1 := hR0.polyBounded_length
    have h2 : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
        (fun S => (encUnary (dedupNat S.ground).length).length) := hcount.polyBounded_length
    have h3 : PolyBounded (fun S : SetSystem => (encSetSystem S).length)
        (fun S => (encUnary S.sets.length).length) :=
      ((length_list (encList encNat)).comp' computableInPolyTime_setSystemSets).polyBounded_length
    exact (((PolyBounded.const 2).mul h1).add (PolyBounded.const 1) |>.add
      ((h2.mul (((PolyBounded.const 2).mul h3).add (PolyBounded.const 2))).add
        (PolyBounded.const 2))).mono fun S => by
        simp only [encUnary_apply, List.length_replicate]
        nlinarith
  have hiter : ComputableInPolyTime
      (fun S : SetSystem => (greedyStep S)^[(dedupNat S.ground).length] (dedupNat S.ground, []))
      encSetSystem (encPair (encList encNat) (encList encUnary)) :=
    iterateWith id' hcount hinit computableInPolyTime_greedyStep hB fun S i hi => by
      obtain ⟨hsub, hlen, hmem⟩ := greedyStep_iterate_inv S (dedupNat S.ground) i
      set st := (greedyStep S)^[i] (dedupNat S.ground, [])
      have hst1 : (encList encNat st.1).length ≤ (encList encNat (dedupNat S.ground)).length :=
        length_encList_sublist encNat hsub
      have hst2 : (encList encUnary st.2).length ≤
          (dedupNat S.ground).length * (2 * S.sets.length + 2) + 2 := by
        have hbound_el : ∀ x ∈ st.2, (encUnary x).length ≤ S.sets.length := fun x hx => by
          simp only [encUnary_apply, List.length_replicate]
          exact hmem x hx
        have hlen_le : (encList encUnary st.2).length ≤
            st.2.length * (2 * S.sets.length + 2) + 1 :=
          (length_encList_le encUnary st.2 hbound_el).trans (by
            have : st.2.length * (2 * S.sets.length + 1) ≤
                st.2.length * (2 * S.sets.length + 2) := Nat.mul_le_mul_left _ (by omega)
            omega)
        have hmul : st.2.length * (2 * S.sets.length + 2) ≤
            (dedupNat S.ground).length * (2 * S.sets.length + 2) :=
          Nat.mul_le_mul_right _ (hlen.trans hi)
        omega
      simp only [length_encPair]
      omega
  exact (listReverse encUnary).comp' ((snd (encList encNat) (encList encUnary)).comp' hiter)

/-- **`greedySetCover` is computable in polynomial time** with binary index output
`encList encNat`. -/
@[fun_prop]
theorem computableInPolyTime_greedySetCover :
    ComputableInPolyTime greedySetCover encSetSystem (encList encNat) := by
  have h : ComputableInPolyTime
      (fun S : SetSystem => (greedySetCover S).map fun n => n) encSetSystem (encList encNat) :=
    mapWithInput computableInPolyTime_greedySetCover_unary
      (unary_to_binary.comp' (snd encSetSystem encUnary))
  convert h using 1
  funext S
  simp

/-- **`greedySetCover` is a polynomial-time `(1 + ln |U|)`-approximation algorithm for
`minSetCover`**. -/
theorem minSetCover_isApprox_greedySetCover :
    minSetCover.IsApprox (fun S => 1 + Real.log S.ground.toFinset.card) greedySetCover := by
  intro S hS
  refine ⟨greedySetCover_isCoverList hS, ?_⟩
  simpa [minSetCover] using greedySetCover_length_le_one_add_log hS

end CslibFrontier.Complexity
