module

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import Cslib.Foundations.Data.BitString
import Mathlib.Tactic.Linarith

/-!
# Pippenger–Fischer Hierarchical Oblivious Stacks and Tapes

Implements the hierarchical oblivious stack data structure (Pippenger–Fischer) and the
resulting oblivious two-stack representation of bi-infinite work tapes and clamped read-only input
tapes.

A hierarchical stack of height `L` maintains `L + 1` buffers `level 0, ..., level L`, where level
`j` stores between `0` and `5` chunks of `2 ^ j` two-bit cells. After each time step `t ≥ 1`,
levels `j < L` with `2 ^ j ∣ t` are rebalanced in increasing order by either pulling one
`2 ^ (j + 1)`-chunk from level `j + 1` into two `2 ^ j`-chunks at level `j` (when level `j` holds
at most `1` chunk) or merging two `2 ^ j`-chunks from level `j` into one `2 ^ (j + 1)`-chunk at
level `j + 1` (when level `j` holds at least `4` chunks). This oblivious schedule keeps every
level's chunk count inside `{1, 2, 3, 4}` before any transfer and `{2, 3}` immediately after
rebalancing, preserving the concatenated stack contents for all `t < 2 ^ L`.

## Main definitions

* `CslibFrontier.Circuits.Boolean.Cell`: two-bit tape cell alphabet (`00` blank / left boundary,
  `01` false, `10` true, `11` right boundary).
* `CslibFrontier.Circuits.Boolean.LevelBuf`: single level buffer holding up to `5` chunks of `2 ^ j`
  cells.
* `CslibFrontier.Circuits.Boolean.HierStack`: height-`L` hierarchical oblivious stack with level-0
  operations (`HierStack.applyOp`) and oblivious rebalancing (`HierStack.rebalanceStep`).
* `CslibFrontier.Circuits.Boolean.ObliviousTape`: oblivious two-stack representation of a tape with
  current head cell, left stack, and right stack.
* `CslibFrontier.Circuits.Boolean.WorkTapeRel`, `CslibFrontier.Circuits.Boolean.InputTapeRel`:
  semantic agreement invariants between `ObliviousTape` and bi-infinite work tapes or clamped input
  tapes.

## Main results

* `CslibFrontier.Circuits.Boolean.rebalancePair_toList`: adjacent-level rebalancing preserves
  contents.
* `CslibFrontier.Circuits.Boolean.stackInv_step`: one push/pop/noop step followed by oblivious
  rebalancing preserves both `StackInv` and the logical stack sequence for `t + 1 < 2 ^ L`.
* `CslibFrontier.Circuits.Boolean.workTapeRel_step`: `ObliviousTape.stepWork` faithfully simulates a
  bi-infinite work tape step.
* `CslibFrontier.Circuits.Boolean.inputTapeRel_step`: `ObliviousTape.stepInput` faithfully simulates
  a clamped read-only input tape step.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Turing

/-! ### Two-bit cell alphabet -/

/-- Two-bit cell alphabet used by both work tapes and the clamped read-only input tape:
`(false, false)` is blank / left boundary, `(false, true)` is `false`, `(true, false)` is `true`,
and `(true, true)` is the right input boundary. -/
abbrev Cell := Bool × Bool

/-- Blank / left-boundary cell `(false, false)`. -/
@[expose] def cellBlank : Cell := (false, false)

/-- Bit-`false` cell `(false, true)`. -/
@[expose] def cellFalse : Cell := (false, true)

/-- Bit-`true` cell `(true, false)`. -/
@[expose] def cellTrue : Cell := (true, false)

/-- Right-boundary cell `(true, true)` for clamped read-only input tapes. -/
@[expose] def cellRightBound : Cell := (true, true)

/-- First bit of `cellBlank`. -/
@[simp] theorem cellBlank_fst : cellBlank.1 = false := rfl

/-- Second bit of `cellBlank`. -/
@[simp] theorem cellBlank_snd : cellBlank.2 = false := rfl

/-- First bit of `cellFalse`. -/
@[simp] theorem cellFalse_fst : cellFalse.1 = false := rfl

/-- Second bit of `cellFalse`. -/
@[simp] theorem cellFalse_snd : cellFalse.2 = true := rfl

/-- First bit of `cellTrue`. -/
@[simp] theorem cellTrue_fst : cellTrue.1 = true := rfl

/-- Second bit of `cellTrue`. -/
@[simp] theorem cellTrue_snd : cellTrue.2 = false := rfl

/-- First bit of `cellRightBound`. -/
@[simp] theorem cellRightBound_fst : cellRightBound.1 = true := rfl

/-- Second bit of `cellRightBound`. -/
@[simp] theorem cellRightBound_snd : cellRightBound.2 = true := rfl

/-- Encode an optional work-tape symbol into a two-bit `Cell`. -/
@[expose] def workCellOfOpt : Option Bool → Cell
  | none => cellBlank
  | some false => cellFalse
  | some true => cellTrue

/-- Encoding `none` yields `cellBlank`. -/
@[simp] theorem workCellOfOpt_none : workCellOfOpt none = cellBlank := rfl

/-- Encoding `some false` yields `cellFalse`. -/
@[simp] theorem workCellOfOpt_some_false : workCellOfOpt (some false) = cellFalse := rfl

/-- Encoding `some true` yields `cellTrue`. -/
@[simp] theorem workCellOfOpt_some_true : workCellOfOpt (some true) = cellTrue := rfl

/-- Decode a two-bit work-tape `Cell` back to `Option Bool`. -/
@[expose] def optOfWorkCell : Cell → Option Bool
  | (false, true) => some false
  | (true, false) => some true
  | _ => none

/-- Decoding after encoding recovers any optional work-tape symbol. -/
@[simp] theorem optOfWorkCell_workCellOfOpt (o : Option Bool) :
    optOfWorkCell (workCellOfOpt o) = o := by
  rcases o with _ | (_ | _) <;> rfl

/-- Decode a two-bit input-tape `Cell` to `Option Bool` (both boundaries decode to `none`). -/
@[expose] def inputOptOfCell : Cell → Option Bool
  | (false, true) => some false
  | (true, false) => some true
  | _ => none

/-! ### Level buffers and adjacent-level rebalancing -/

/-- A single buffer at level `j` of a hierarchical stack: `cnt ∈ Fin 6` active chunks among `5`
slots of length `2 ^ j`. -/
@[ext]
structure LevelBuf (j : ℕ) where
  /-- Number of currently occupied slots (from `0` to `5`). -/
  cnt : Fin 6
  /-- Five chunk slots, each storing `2 ^ j` cells. -/
  slot : Fin 5 → Fin (2 ^ j) → Cell

/-- Transporting a `LevelBuf` along an index equality preserves its `cnt` field. -/
theorem cast_levelBuf_cnt {m n : ℕ} (h : m = n) (b : LevelBuf m) :
    (h ▸ b : LevelBuf n).cnt = b.cnt := by
  subst h; rfl

/-- Semantic contents of a level-`j` buffer: concatenation of its first `cnt` chunks. -/
@[expose] def LevelBuf.toList {j : ℕ} (b : LevelBuf j) : List Cell :=
  ((List.finRange 5).take b.cnt.val).flatMap fun r => List.ofFn (b.slot r)

/-- Transporting a `LevelBuf` along an index equality preserves `toList`. -/
theorem cast_levelBuf_toList {m n : ℕ} (h : m = n) (b : LevelBuf m) :
    (h ▸ b : LevelBuf n).toList = b.toList := by
  subst h; rfl

/-- First half of a `2 ^ (j + 1)`-chunk. -/
@[expose] def splitChunkLo {j : ℕ} (c : Fin (2 ^ (j + 1)) → Cell) : Fin (2 ^ j) → Cell :=
  fun i => c ⟨i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Second half of a `2 ^ (j + 1)`-chunk. -/
@[expose] def splitChunkHi {j : ℕ} (c : Fin (2 ^ (j + 1)) → Cell) : Fin (2 ^ j) → Cell :=
  fun i => c ⟨2 ^ j + i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Merge two `2 ^ j`-chunks into a single `2 ^ (j + 1)`-chunk. -/
@[expose] def mergeChunks {j : ℕ} (lo hi : Fin (2 ^ j) → Cell) : Fin (2 ^ (j + 1)) → Cell :=
  fun i =>
    if h : i.val < 2 ^ j then lo ⟨i.val, h⟩
    else hi ⟨i.val - 2 ^ j, by
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
      have hlt := i.isLt
      omega⟩

/-- Evaluation of `splitChunkLo` at index `i`. -/
theorem splitChunkLo_val {j : ℕ} (c : Fin (2 ^ (j + 1)) → Cell) (i : Fin (2 ^ j)) :
    splitChunkLo c i = c ⟨i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩ := rfl

/-- Evaluation of `splitChunkHi` at index `i`. -/
theorem splitChunkHi_val {j : ℕ} (c : Fin (2 ^ (j + 1)) → Cell) (i : Fin (2 ^ j)) :
    splitChunkHi c i = c ⟨2 ^ j + i.val, by have hi := i.isLt; rw [Nat.pow_succ]; omega⟩ := rfl

/-- First half of `mergeChunks lo hi`. -/
theorem mergeChunks_of_lt {j : ℕ} (lo hi : Fin (2 ^ j) → Cell) (i : Fin (2 ^ (j + 1)))
    (hlt : i.val < 2 ^ j) : mergeChunks lo hi i = lo ⟨i.val, hlt⟩ :=
  dite_eq_left hlt

/-- Second half of `mergeChunks lo hi`. -/
theorem mergeChunks_of_ge {j : ℕ} (lo hi : Fin (2 ^ j) → Cell) (i : Fin (2 ^ (j + 1)))
    (hge : ¬ i.val < 2 ^ j) :
    mergeChunks lo hi i = hi ⟨i.val - 2 ^ j, by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
      have := i.isLt
      omega⟩ :=
  dite_eq_right hge

private lemma ofFn_splitChunk_append {j : ℕ} (c : Fin (2 ^ (j + 1)) → Cell) :
    List.ofFn (splitChunkLo c) ++ List.ofFn (splitChunkHi c) = List.ofFn c := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
  refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
    fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₂
  by_cases hi : i < 2 ^ j
  · rw [List.getElem_append_left (by simp [hi])]
    simp [splitChunkLo]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, splitChunkHi]
    congr 1
    apply Fin.ext
    dsimp
    omega

private lemma ofFn_mergeChunks {j : ℕ} (lo hi : Fin (2 ^ j) → Cell) :
    List.ofFn (mergeChunks lo hi) = List.ofFn lo ++ List.ofFn hi := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'
  refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
    fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  by_cases hi : i < 2 ^ j
  · rw [List.getElem_append_left (by simp [hi])]
    simp [mergeChunks, hi]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [mergeChunks, hi]

/-- Rebalance a pair of adjacent levels `(b₀, b₁)` at heights `j` and `j + 1`. -/
@[expose] def rebalancePair {j : ℕ} (b₀ : LevelBuf j) (b₁ : LevelBuf (j + 1)) :
    LevelBuf j × LevelBuf (j + 1) :=
  if hlo : b₀.cnt.val ≤ 1 then
    let c₀' : Fin 6 := ⟨b₀.cnt.val + 2, by omega⟩
    let c₁' : Fin 6 := ⟨b₁.cnt.val - 1, by omega⟩
    let s₀' : Fin 5 → Fin (2 ^ j) → Cell := fun r i =>
      if r.val < b₀.cnt.val then b₀.slot r i
      else if r.val = b₀.cnt.val then splitChunkLo (b₁.slot 0) i
      else if r.val = b₀.cnt.val + 1 then splitChunkHi (b₁.slot 0) i
      else cellBlank
    let s₁' : Fin 5 → Fin (2 ^ (j + 1)) → Cell := fun r i =>
      if h : r.val + 1 < 5 then b₁.slot ⟨r.val + 1, h⟩ i else cellBlank
    (⟨c₀', s₀'⟩, ⟨c₁', s₁'⟩)
  else if hhi : 4 ≤ b₀.cnt.val then
    let c₀' : Fin 6 := ⟨b₀.cnt.val - 2, by omega⟩
    let c₁' : Fin 6 := ⟨min 5 (b₁.cnt.val + 1), by omega⟩
    let merged := mergeChunks (b₀.slot ⟨b₀.cnt.val - 2, by omega⟩)
      (b₀.slot ⟨b₀.cnt.val - 1, by omega⟩)
    let s₀' : Fin 5 → Fin (2 ^ j) → Cell := b₀.slot
    let s₁' : Fin 5 → Fin (2 ^ (j + 1)) → Cell := fun r i =>
      if r.val = 0 then merged i
      else b₁.slot ⟨r.val - 1, by omega⟩ i
    (⟨c₀', s₀'⟩, ⟨c₁', s₁'⟩)
  else
    (b₀, b₁)

/-- After rebalancing `(b₀, b₁)`, the lower level holds `2` or `3` chunks. -/
theorem rebalancePair_cnt_fst {j : ℕ} (b₀ : LevelBuf j) (b₁ : LevelBuf (j + 1)) :
    2 ≤ (rebalancePair b₀ b₁).1.cnt.val ∧ (rebalancePair b₀ b₁).1.cnt.val ≤ 3 := by
  unfold rebalancePair
  split_ifs <;> dsimp <;> omega

/-- Rebalancing `(b₀, b₁)` changes the upper level's chunk count by at most `1`. -/
theorem rebalancePair_cnt_snd {j : ℕ} (b₀ : LevelBuf j) (b₁ : LevelBuf (j + 1))
    (h₁ : 1 ≤ b₁.cnt.val ∧ b₁.cnt.val ≤ 4) :
    (rebalancePair b₀ b₁).2.cnt.val ≤ b₁.cnt.val + 1 ∧
      b₁.cnt.val ≤ (rebalancePair b₀ b₁).2.cnt.val + 1 := by
  unfold rebalancePair
  split_ifs <;> dsimp <;> omega

/-- Lower-level chunk count after `rebalancePair` when `b₀.cnt ≤ 1`. -/
theorem rebalancePair_fst_cnt_of_le_one {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : b₀.cnt.val ≤ 1) : (rebalancePair b₀ b₁).1.cnt = ⟨b₀.cnt.val + 2, by omega⟩ := by
  simp [rebalancePair, h]

/-- Lower-level chunk count after `rebalancePair` when `4 ≤ b₀.cnt`. -/
theorem rebalancePair_fst_cnt_of_ge_four {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : 4 ≤ b₀.cnt.val) : (rebalancePair b₀ b₁).1.cnt = ⟨b₀.cnt.val - 2, by omega⟩ := by
  simp [rebalancePair, show ¬ b₀.cnt.val ≤ 1 by omega, h]

/-- Lower-level chunk count after `rebalancePair` when `2 ≤ b₀.cnt ≤ 3`. -/
theorem rebalancePair_fst_cnt_of_mid {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (hlo : ¬ b₀.cnt.val ≤ 1) (hhi : ¬ 4 ≤ b₀.cnt.val) :
    (rebalancePair b₀ b₁).1.cnt = b₀.cnt := by
  simp [rebalancePair, hlo, hhi]

/-- Upper-level chunk count after `rebalancePair` when `b₀.cnt ≤ 1`. -/
theorem rebalancePair_snd_cnt_of_le_one {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : b₀.cnt.val ≤ 1) : (rebalancePair b₀ b₁).2.cnt = ⟨b₁.cnt.val - 1, by omega⟩ := by
  simp [rebalancePair, h]

/-- Upper-level chunk count after `rebalancePair` when `4 ≤ b₀.cnt`. -/
theorem rebalancePair_snd_cnt_of_ge_four {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : 4 ≤ b₀.cnt.val) :
    (rebalancePair b₀ b₁).2.cnt = ⟨min 5 (b₁.cnt.val + 1), by omega⟩ := by
  simp [rebalancePair, show ¬ b₀.cnt.val ≤ 1 by omega, h]

/-- Upper-level chunk count after `rebalancePair` when `2 ≤ b₀.cnt ≤ 3`. -/
theorem rebalancePair_snd_cnt_of_mid {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (hlo : ¬ b₀.cnt.val ≤ 1) (hhi : ¬ 4 ≤ b₀.cnt.val) :
    (rebalancePair b₀ b₁).2.cnt = b₁.cnt := by
  simp [rebalancePair, hlo, hhi]

/-- Lower-level slots after `rebalancePair` when `b₀.cnt ≤ 1`. -/
theorem rebalancePair_fst_slot_of_le_one {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : b₀.cnt.val ≤ 1) (r : Fin 5) (i : Fin (2 ^ j)) :
    (rebalancePair b₀ b₁).1.slot r i =
      if r.val < b₀.cnt.val then b₀.slot r i
      else if r.val = b₀.cnt.val then splitChunkLo (b₁.slot 0) i
      else if r.val = b₀.cnt.val + 1 then splitChunkHi (b₁.slot 0) i
      else cellBlank := by
  simp [rebalancePair, h]

/-- Lower-level slots are unchanged by `rebalancePair` when `¬ b₀.cnt ≤ 1`. -/
theorem rebalancePair_fst_slot_of_not_le_one {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : ¬ b₀.cnt.val ≤ 1) (r : Fin 5) (i : Fin (2 ^ j)) :
    (rebalancePair b₀ b₁).1.slot r i = b₀.slot r i := by
  unfold rebalancePair
  split_ifs <;> rfl

/-- Upper-level slots after `rebalancePair` when `b₀.cnt ≤ 1`. -/
theorem rebalancePair_snd_slot_of_le_one {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : b₀.cnt.val ≤ 1) (r : Fin 5) (i : Fin (2 ^ (j + 1))) :
    (rebalancePair b₀ b₁).2.slot r i =
      if hr : r.val + 1 < 5 then b₁.slot ⟨r.val + 1, hr⟩ i else cellBlank := by
  simp [rebalancePair, h]

/-- Upper-level slots after `rebalancePair` when `4 ≤ b₀.cnt`. -/
theorem rebalancePair_snd_slot_of_ge_four {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (h : 4 ≤ b₀.cnt.val) (r : Fin 5) (i : Fin (2 ^ (j + 1))) :
    (rebalancePair b₀ b₁).2.slot r i =
      if r.val = 0 then
        mergeChunks (b₀.slot ⟨b₀.cnt.val - 2, by omega⟩)
          (b₀.slot ⟨b₀.cnt.val - 1, by omega⟩) i
      else b₁.slot ⟨r.val - 1, by omega⟩ i := by
  simp [rebalancePair, show ¬ b₀.cnt.val ≤ 1 by omega, h]

/-- Upper-level slots are unchanged by `rebalancePair` when `2 ≤ b₀.cnt ≤ 3`. -/
theorem rebalancePair_snd_slot_of_mid {j : ℕ} {b₀ : LevelBuf j} (b₁ : LevelBuf (j + 1))
    (hlo : ¬ b₀.cnt.val ≤ 1) (hhi : ¬ 4 ≤ b₀.cnt.val) (r : Fin 5) (i : Fin (2 ^ (j + 1))) :
    (rebalancePair b₀ b₁).2.slot r i = b₁.slot r i := by
  simp [rebalancePair, hlo, hhi]

private lemma take_finRange_succ (m : ℕ) (hm : m < 5) :
    (List.finRange 5).take (m + 1) = (List.finRange 5).take m ++ [⟨m, hm⟩] := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [List.finRange, List.take]

private lemma flatMap_take_finRange_congr {α : Type*} {m : ℕ} {f g : Fin 5 → List α}
    (h : ∀ r : Fin 5, r.val < m → f r = g r) :
    ((List.finRange 5).take m).flatMap f = ((List.finRange 5).take m).flatMap g := by
  apply List.flatMap_congr
  intro r hr
  have hidx : r.val < m := by
    rcases List.getElem_of_mem hr with ⟨i, hi, hri⟩
    rw [List.length_take, List.length_finRange] at hi
    rw [List.getElem_take, List.getElem_finRange] at hri
    have hval : r.val = i := congrArg Fin.val hri.symm
    omega
  exact h r hidx

private lemma flatMap_take_finRange_shift {α : Type*} {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (f : Fin 5 → List α) :
    ((List.finRange 5).take m).flatMap f =
      f 0 ++ ((List.finRange 5).take (m - 1)).flatMap
        (fun r => if h : r.val + 1 < 5 then f ⟨r.val + 1, h⟩ else []) := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [List.finRange, List.flatMap, List.take]

/-- Rebalancing two adjacent levels preserves their concatenated contents whenever the upper level
has count in `{1, 2, 3, 4}`. -/
theorem rebalancePair_toList {j : ℕ} (b₀ : LevelBuf j) (b₁ : LevelBuf (j + 1))
    (h₁ : 1 ≤ b₁.cnt.val ∧ b₁.cnt.val ≤ 4) :
    (rebalancePair b₀ b₁).1.toList ++ (rebalancePair b₀ b₁).2.toList =
      b₀.toList ++ b₁.toList := by
  unfold rebalancePair
  split_ifs with hlo hhi
  · dsimp only [LevelBuf.toList]
    have htake0 : (List.finRange 5).take (b₀.cnt.val + 2) =
        (List.finRange 5).take b₀.cnt.val ++
          [⟨b₀.cnt.val, by omega⟩, ⟨b₀.cnt.val + 1, by omega⟩] := by
      rw [take_finRange_succ (b₀.cnt.val + 1) (by omega),
        take_finRange_succ b₀.cnt.val (by omega)]
      simp
    rw [htake0, List.flatMap_append]
    have hpre : ((List.finRange 5).take b₀.cnt.val).flatMap
        (fun r => List.ofFn (fun i =>
          if r.val < b₀.cnt.val then b₀.slot r i
          else if r.val = b₀.cnt.val then splitChunkLo (b₁.slot 0) i
          else if r.val = b₀.cnt.val + 1 then splitChunkHi (b₁.slot 0) i
          else cellBlank)) =
        ((List.finRange 5).take b₀.cnt.val).flatMap (fun r => List.ofFn (b₀.slot r)) :=
      flatMap_take_finRange_congr fun r hr => by simp [hr]
    rw [hpre]
    have hmid : ([⟨b₀.cnt.val, by omega⟩, ⟨b₀.cnt.val + 1, by omega⟩] : List (Fin 5)).flatMap
        (fun r => List.ofFn (fun i =>
          if r.val < b₀.cnt.val then b₀.slot r i
          else if r.val = b₀.cnt.val then splitChunkLo (b₁.slot 0) i
          else if r.val = b₀.cnt.val + 1 then splitChunkHi (b₁.slot 0) i
          else cellBlank)) = List.ofFn (b₁.slot 0) := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, lt_self_iff_false,
        ↓reduceIte, show ¬ (b₀.cnt.val + 1 < b₀.cnt.val) by omega,
        show b₀.cnt.val + 1 ≠ b₀.cnt.val by omega]
      exact ofFn_splitChunk_append (b₁.slot 0)
    rw [hmid, List.append_assoc]
    congr 1
    rw [flatMap_take_finRange_shift h₁.1 (by omega) (fun r => List.ofFn (b₁.slot r))]
    congr 1
    refine flatMap_take_finRange_congr fun r hr => ?_
    have hr5 : r.val + 1 < 5 := by omega
    simp [hr5]
  · dsimp only [LevelBuf.toList]
    have hmin : min 5 (b₁.cnt.val + 1) = b₁.cnt.val + 1 := by omega
    rw [hmin]
    have htake0 : (List.finRange 5).take b₀.cnt.val =
        (List.finRange 5).take (b₀.cnt.val - 2) ++
          [⟨b₀.cnt.val - 2, by omega⟩, ⟨b₀.cnt.val - 1, by omega⟩] := by
      have h1 : b₀.cnt.val = (b₀.cnt.val - 2) + 2 := by omega
      conv_lhs => rw [h1]
      rw [take_finRange_succ ((b₀.cnt.val - 2) + 1) (by omega),
        take_finRange_succ (b₀.cnt.val - 2) (by omega)]
      simp only [List.append_assoc, List.singleton_append]
      congr 2
      congr 1
      apply Fin.ext; dsimp; omega
    rw [htake0, List.flatMap_append]
    rw [flatMap_take_finRange_shift (by omega : 1 ≤ b₁.cnt.val + 1)
      (by omega : b₁.cnt.val + 1 ≤ 5)]
    simp only [Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [ofFn_mergeChunks]
    simp only [List.append_assoc]
    congr 3
    refine flatMap_take_finRange_congr fun r hr => ?_
    have hr5 : r.val + 1 < 5 := by omega
    simp [hr5]
  · rfl

/-! ### Hierarchical oblivious stack -/

/-- Hierarchical stack of height `L` (levels `0, 1, ..., L`). -/
@[ext]
structure HierStack (L : ℕ) where
  /-- Level buffer at height `j ∈ Fin (L + 1)`. -/
  level : (j : Fin (L + 1)) → LevelBuf j.val

/-- Concatenated logical contents of a hierarchical stack from level `0` through level `L`. -/
@[expose] def HierStack.toList {L : ℕ} (s : HierStack L) : List Cell :=
  (List.finRange (L + 1)).flatMap fun j => (s.level j).toList

/-- Elementary operation applied at level `0` of a hierarchical stack. -/
inductive StackOp where
  /-- Leave the stack unchanged. -/
  | noop
  /-- Push a single cell onto level `0`. -/
  | push (c : Cell)
  /-- Pop the top cell from level `0`. -/
  | pop

/-- Apply a stack operation to level `0` (leaving levels `1 .. L` untouched). -/
@[expose] def HierStack.applyOp {L : ℕ} (op : StackOp) (s : HierStack L) : HierStack L where
  level j :=
    if hj : j.val = 0 then
      let b0 : LevelBuf 0 := hj ▸ s.level j
      let b0' : LevelBuf 0 := match op with
        | .noop => b0
        | .push c =>
          ⟨⟨min 5 (b0.cnt.val + 1), by omega⟩, fun r i =>
            if r.val = 0 then c else b0.slot ⟨r.val - 1, by omega⟩ i⟩
        | .pop =>
          ⟨⟨b0.cnt.val - 1, by omega⟩, fun r i =>
            if h : r.val + 1 < 5 then b0.slot ⟨r.val + 1, h⟩ i else cellBlank⟩
      hj.symm ▸ b0'
    else s.level j

/-- Peek the top element of a hierarchical stack (slot `0` of level `0`). -/
@[expose] def HierStack.top {L : ℕ} (s : HierStack L) : Cell :=
  (s.level ⟨0, Nat.zero_lt_succ L⟩).slot 0 0

/-- `StackOp.noop` leaves level `0` unchanged. -/
theorem HierStack.applyOp_noop_level_zero {L : ℕ} (s : HierStack L) :
    (s.applyOp .noop).level ⟨0, Nat.zero_lt_succ L⟩ = s.level ⟨0, Nat.zero_lt_succ L⟩ := rfl

/-- Level-`0` chunk count after `StackOp.push`. -/
theorem HierStack.applyOp_push_level_zero_cnt {L : ℕ} (c : Cell) (s : HierStack L) :
    ((s.applyOp (.push c)).level ⟨0, Nat.zero_lt_succ L⟩).cnt =
      ⟨min 5 ((s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val + 1), by omega⟩ := rfl

/-- Level-`0` chunk count after `StackOp.pop`. -/
theorem HierStack.applyOp_pop_level_zero_cnt {L : ℕ} (s : HierStack L) :
    ((s.applyOp .pop).level ⟨0, Nat.zero_lt_succ L⟩).cnt =
      ⟨(s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val - 1, by omega⟩ := rfl

/-- Level-`0` slots after `StackOp.push`. -/
theorem HierStack.applyOp_push_level_zero_slot {L : ℕ} (c : Cell) (s : HierStack L)
    (r : Fin 5) (i : Fin (2 ^ 0)) :
    ((s.applyOp (.push c)).level ⟨0, Nat.zero_lt_succ L⟩).slot r i =
      if r.val = 0 then c else (s.level ⟨0, Nat.zero_lt_succ L⟩).slot ⟨r.val - 1, by omega⟩ i := rfl

/-- Level-`0` slots after `StackOp.pop`. -/
theorem HierStack.applyOp_pop_level_zero_slot {L : ℕ} (s : HierStack L)
    (r : Fin 5) (i : Fin (2 ^ 0)) :
    ((s.applyOp .pop).level ⟨0, Nat.zero_lt_succ L⟩).slot r i =
      if h : r.val + 1 < 5 then (s.level ⟨0, Nat.zero_lt_succ L⟩).slot ⟨r.val + 1, h⟩ i
      else cellBlank := rfl

/-- `HierStack.applyOp` leaves every level `j ≠ 0` unchanged. -/
theorem HierStack.applyOp_level_of_ne_zero {L : ℕ} (op : StackOp) (s : HierStack L)
    {j : Fin (L + 1)} (hj : j.val ≠ 0) :
    (s.applyOp op).level j = s.level j := by
  simp only [HierStack.applyOp, hj, ↓reduceDIte]

private lemma finRange_succ_eq_cons (L : ℕ) :
    List.finRange (L + 1) =
      ⟨0, Nat.zero_lt_succ L⟩ :: (List.finRange L).map Fin.succ := by
  simp [List.finRange_succ]

/-- `StackOp.noop` preserves `HierStack.toList`. -/
theorem HierStack.toList_applyOp_noop {L : ℕ} (s : HierStack L) :
    (s.applyOp .noop).toList = s.toList := by
  unfold HierStack.toList
  apply List.flatMap_congr
  intro j _
  simp only [HierStack.applyOp]
  split_ifs with hj
  · rw [cast_levelBuf_toList, cast_levelBuf_toList]
  · rfl

/-- `StackOp.push c` prepends `c` to `HierStack.toList` when level `0` has room (`cnt ≤ 4`). -/
theorem HierStack.toList_applyOp_push {L : ℕ} (c : Cell) (s : HierStack L)
    (h0 : (s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ≤ 4) :
    (s.applyOp (.push c)).toList = c :: s.toList := by
  simp only [HierStack.toList, finRange_succ_eq_cons, List.flatMap_cons]
  have htail : ((List.finRange L).map Fin.succ).flatMap
      (fun j => ((s.applyOp (.push c)).level j).toList) =
      ((List.finRange L).map Fin.succ).flatMap (fun j => (s.level j).toList) := by
    apply List.flatMap_congr
    intro j hj
    rcases List.mem_map.1 hj with ⟨j', _, rfl⟩
    simp [HierStack.applyOp]
  rw [htail, ← List.cons_append]
  congr 1
  simp only [HierStack.applyOp, ↓reduceDIte, LevelBuf.toList]
  have hmin : min 5 ((s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val + 1) =
      (s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val + 1 := by omega
  rw [hmin, flatMap_take_finRange_shift (by omega) (by omega)]
  simp only [Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel]
  have h00 : List.ofFn (fun _ : Fin (2 ^ 0) => c) = [c] := by
    simp [List.ofFn_succ]
  rw [h00, List.singleton_append]
  congr 1
  refine flatMap_take_finRange_congr fun r hr => ?_
  have hr5 : r.val + 1 < 5 := by omega
  simp [hr5]

/-- `StackOp.pop` removes `s.top` from `HierStack.toList` when level `0` is nonempty (`1 ≤ cnt`). -/
theorem HierStack.toList_applyOp_pop {L : ℕ} (s : HierStack L)
    (h0 : 1 ≤ (s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val) :
    s.toList = s.top :: (s.applyOp .pop).toList := by
  simp only [HierStack.toList, finRange_succ_eq_cons, List.flatMap_cons]
  have htail : ((List.finRange L).map Fin.succ).flatMap
      (fun j => ((s.applyOp .pop).level j).toList) =
      ((List.finRange L).map Fin.succ).flatMap (fun j => (s.level j).toList) := by
    apply List.flatMap_congr
    intro j hj
    rcases List.mem_map.1 hj with ⟨j', _, rfl⟩
    simp [HierStack.applyOp]
  rw [htail, ← List.cons_append]
  congr 1
  simp only [HierStack.applyOp, ↓reduceDIte, LevelBuf.toList, HierStack.top]
  rw [flatMap_take_finRange_shift h0
    (by have := (s.level ⟨0, Nat.zero_lt_succ L⟩).cnt.isLt; omega)]
  have h00 : List.ofFn ((s.level ⟨0, Nat.zero_lt_succ L⟩).slot 0) =
      [(s.level ⟨0, Nat.zero_lt_succ L⟩).slot 0 0] := by
    simp [List.ofFn_succ]
    rfl
  rw [h00, List.singleton_append]
  congr 1
  refine flatMap_take_finRange_congr fun r hr => ?_
  have hr5 : r.val + 1 < 5 := by omega
  simp [hr5]

/-- Rebalance level `j` with `j + 1` inside `HierStack L` (for `j < L`). -/
@[expose] def HierStack.rebalanceAt {L : ℕ} (j : ℕ) (hj : j < L) (s : HierStack L) :
    HierStack L where
  level i :=
    if hi0 : i.val = j then
      hi0.symm ▸ (rebalancePair (s.level ⟨j, by omega⟩) (s.level ⟨j + 1, by omega⟩)).1
    else if hi1 : i.val = j + 1 then
      hi1.symm ▸ (rebalancePair (s.level ⟨j, by omega⟩) (s.level ⟨j + 1, by omega⟩)).2
    else s.level i

/-- Level `i` after `rebalanceAt j` when `i.val = j`. -/
theorem HierStack.rebalanceAt_level_eq {L : ℕ} (j : ℕ) (hj : j < L) (s : HierStack L)
    {i : Fin (L + 1)} (hi : i.val = j) :
    (s.rebalanceAt j hj).level i =
      hi.symm ▸ (rebalancePair (s.level ⟨j, by omega⟩) (s.level ⟨j + 1, by omega⟩)).1 := by
  simp [HierStack.rebalanceAt, hi]

/-- Level `i` after `rebalanceAt j` when `i.val = j + 1`. -/
theorem HierStack.rebalanceAt_level_succ {L : ℕ} (j : ℕ) (hj : j < L) (s : HierStack L)
    {i : Fin (L + 1)} (hi : i.val = j + 1) :
    (s.rebalanceAt j hj).level i =
      hi.symm ▸ (rebalancePair (s.level ⟨j, by omega⟩) (s.level ⟨j + 1, by omega⟩)).2 := by
  simp [HierStack.rebalanceAt, hi]

/-- Level `i` is unchanged by `rebalanceAt j` when `i.val ≠ j` and `i.val ≠ j + 1`. -/
theorem HierStack.rebalanceAt_level_ne {L : ℕ} (j : ℕ) (hj : j < L) (s : HierStack L)
    {i : Fin (L + 1)} (hi0 : i.val ≠ j) (hi1 : i.val ≠ j + 1) :
    (s.rebalanceAt j hj).level i = s.level i := by
  simp [HierStack.rebalanceAt, hi0, hi1]

private lemma finRange_split_pair {L j : ℕ} (hj : j < L) :
    List.finRange (L + 1) =
      (List.finRange (L + 1)).take j ++ [⟨j, by omega⟩, ⟨j + 1, by omega⟩] ++
        (List.finRange (L + 1)).drop (j + 2) := by
  have hmid : ((List.finRange (L + 1)).drop j).take 2 =
      [⟨j, by omega⟩, ⟨j + 1, by omega⟩] := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
    simp only [List.length_cons, List.length_nil] at hi₂
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp
  have hdrop : (List.finRange (L + 1)).drop j =
      [⟨j, by omega⟩, ⟨j + 1, by omega⟩] ++ (List.finRange (L + 1)).drop (j + 2) := by
    rw [← hmid, ← List.drop_drop, List.take_append_drop]
  conv_lhs => rw [← List.take_append_drop j (List.finRange (L + 1)), hdrop]
  rw [List.append_assoc]

/-- Rebalancing at level `j` preserves `HierStack.toList` when level `j + 1` has count in
`{1, 2, 3, 4}`. -/
theorem HierStack.toList_rebalanceAt {L : ℕ} (j : ℕ) (hj : j < L) (s : HierStack L)
    (h1 : 1 ≤ (s.level ⟨j + 1, by omega⟩).cnt.val ∧ (s.level ⟨j + 1, by omega⟩).cnt.val ≤ 4) :
    (s.rebalanceAt j hj).toList = s.toList := by
  unfold HierStack.toList
  rw [finRange_split_pair hj, List.flatMap_append, List.flatMap_append,
    List.flatMap_append, List.flatMap_append]
  have hpre : ((List.finRange (L + 1)).take j).flatMap
      (fun i => ((s.rebalanceAt j hj).level i).toList) =
      ((List.finRange (L + 1)).take j).flatMap (fun i => (s.level i).toList) := by
    apply List.flatMap_congr
    intro i hi
    rcases List.getElem_of_mem hi with ⟨r, hr, hri⟩
    rw [List.length_take, List.length_finRange] at hr
    rw [List.getElem_take, List.getElem_finRange] at hri
    have hval : i.val = r := congrArg Fin.val hri.symm
    have hiv : i.val < j := by omega
    simp [HierStack.rebalanceAt, show i.val ≠ j by omega, show i.val ≠ j + 1 by omega]
  have hpost : ((List.finRange (L + 1)).drop (j + 2)).flatMap
      (fun i => ((s.rebalanceAt j hj).level i).toList) =
      ((List.finRange (L + 1)).drop (j + 2)).flatMap (fun i => (s.level i).toList) := by
    apply List.flatMap_congr
    intro i hi
    rcases List.getElem_of_mem hi with ⟨r, hr, hri⟩
    rw [List.getElem_drop, List.getElem_finRange] at hri
    have hval : i.val = j + 2 + r := congrArg Fin.val hri.symm
    have hiv : j + 2 ≤ i.val := by omega
    simp [HierStack.rebalanceAt, show i.val ≠ j by omega, show i.val ≠ j + 1 by omega]
  rw [hpre, hpost]
  congr 1
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, HierStack.rebalanceAt,
    ↓reduceDIte, show j + 1 ≠ j by omega]
  exact rebalancePair_toList (s.level ⟨j, by omega⟩) (s.level ⟨j + 1, by omega⟩) h1

/-- Rebalance levels `0 .. k - 1` in order for those `j` with `2 ^ j ∣ t`. -/
@[expose] def HierStack.rebalancePrefix {L : ℕ} (t : ℕ) : (k : ℕ) → k ≤ L → HierStack L →
    HierStack L
  | 0, _, s => s
  | k + 1, hk, s =>
    let s' := s.rebalancePrefix t k (by omega)
    if 2 ^ k ∣ t then s'.rebalanceAt k (by omega) else s'

/-- `rebalancePrefix` on `0` levels is the identity. -/
@[simp] theorem HierStack.rebalancePrefix_zero {L : ℕ} (t : ℕ) (s : HierStack L) :
    s.rebalancePrefix t 0 (Nat.zero_le L) = s := rfl

/-- Recursive step equation for `rebalancePrefix` at `k + 1`. -/
@[simp] theorem HierStack.rebalancePrefix_succ {L : ℕ} (t k : ℕ) (hk : k + 1 ≤ L)
    (s : HierStack L) :
    s.rebalancePrefix t (k + 1) hk =
      if 2 ^ k ∣ t then (s.rebalancePrefix t k (by omega)).rebalanceAt k (by omega)
      else s.rebalancePrefix t k (by omega) := rfl

/-- Full oblivious post-step rebalancing after step `t` (`t ≥ 1`). -/
@[expose] def HierStack.rebalanceStep {L : ℕ} (t : ℕ) (s : HierStack L) : HierStack L :=
  s.rebalancePrefix t L le_rfl

/-- Count invariant at time `t` (`0 ≤ t < 2 ^ L`) for `HierStack L`. -/
def StackInv {L : ℕ} (t : ℕ) (s : HierStack L) : Prop :=
  ∀ j : Fin (L + 1),
    if j.val = 0 then 2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
    else if t % 2 ^ j.val < 2 ^ (j.val - 1) then
      2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
    else
      1 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 4

private def StackInvMid {L : ℕ} (t k : ℕ) (s : HierStack L) : Prop :=
  ∀ j : Fin (L + 1),
    if j.val < k then
      if j.val = 0 then 2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
      else if (t + 1) % 2 ^ j.val < 2 ^ (j.val - 1) then
        2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
      else
        1 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 4
    else if j.val = k then
      if k = 0 then 1 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 4
      else if 2 ^ k ∣ t + 1 then True
      else if (t + 1) % 2 ^ k < 2 ^ (k - 1) then
        2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
      else
        1 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 4
    else
      if t % 2 ^ j.val < 2 ^ (j.val - 1) then
        2 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 3
      else
        1 ≤ (s.level j).cnt.val ∧ (s.level j).cnt.val ≤ 4

private lemma mod_succ_div_cases {t j : ℕ} (hj : 1 ≤ j) :
    (2 ^ j ∣ t + 1 → (t + 1) % 2 ^ j = 0) ∧
    (¬ 2 ^ j ∣ t + 1 →
      (2 ^ (j - 1) ∣ t + 1 → t % 2 ^ j < 2 ^ (j - 1) ∧ 2 ^ (j - 1) ≤ (t + 1) % 2 ^ j) ∧
      (¬ 2 ^ (j - 1) ∣ t + 1 →
        (t % 2 ^ j < 2 ^ (j - 1) ↔ (t + 1) % 2 ^ j < 2 ^ (j - 1)))) := by
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [Nat.pow_succ']
  have hp : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _
  have hdvd_pow : 2 ^ (j - 1) ∣ 2 ^ j := by rw [hpow]; exact dvd_mul_left _ _
  refine ⟨fun h => Nat.mod_eq_zero_of_dvd h, fun hndvd => ?_⟩
  have hmod_ne : (t + 1) % 2 ^ j ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hstep : (t + 1) % 2 ^ j = t % 2 ^ j + 1 := by
    have hlt := Nat.mod_lt t (show 0 < 2 ^ j by omega)
    by_cases htop : t % 2 ^ j + 1 = 2 ^ j
    · exfalso
      apply hmod_ne
      rw [Nat.add_mod, show 1 % 2 ^ j = 1 from Nat.mod_eq_of_lt (by omega), htop, Nat.mod_self]
    · rw [Nat.add_mod, show 1 % 2 ^ j = 1 from Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro hdvd
    have hm : (t + 1) % 2 ^ j = 2 ^ (j - 1) := by
      have hlt := Nat.mod_lt (t + 1) (show 0 < 2 ^ j by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : 2 ^ (j - 1) ∣ (t + 1) % 2 ^ j := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd_pow]
        exact Nat.mod_eq_zero_of_dvd ⟨q, hq⟩
      obtain ⟨r, hr⟩ := hdiv
      have hr0 : r ≠ 0 := by rintro rfl; simp only [mul_zero] at hr; exact hmod_ne hr
      have hr2 : r < 2 := by nlinarith
      have hr1 : r = 1 := by omega
      subst hr1; omega
    omega
  · intro hndvd'
    have hm_ne : (t + 1) % 2 ^ j ≠ 2 ^ (j - 1) := by
      intro heq
      apply hndvd'
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd (t + 1) hdvd_pow, heq, Nat.mod_self]
    omega

private lemma stackInv_applyOp_mid0 {L t : ℕ} {s : HierStack L} (hinv : StackInv t s)
    (op : StackOp) : StackInvMid t 0 (s.applyOp op) := by
  intro j
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hj := hinv j
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte] at hj ⊢
    simp only [HierStack.applyOp, hj0, ↓reduceDIte]
    cases op with
    | noop =>
      rw [cast_levelBuf_cnt, cast_levelBuf_cnt]
      omega
    | push c =>
      rw [cast_levelBuf_cnt]
      dsimp
      rw [cast_levelBuf_cnt]
      omega
    | pop =>
      rw [cast_levelBuf_cnt]
      dsimp
      rw [cast_levelBuf_cnt]
      omega
  · simp only [hj0, ↓reduceIte] at hj ⊢
    simp only [HierStack.applyOp, hj0, ↓reduceDIte]
    exact hj

private lemma rebalancePrefix_inv_and_toList {L t : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ L) (s : HierStack L), StackInvMid t 0 s →
      StackInvMid t k (s.rebalancePrefix (t + 1) k hk) ∧
        (s.rebalancePrefix (t + 1) k hk).toList = s.toList
  | 0, _, s, hs => ⟨hs, rfl⟩
  | k + 1, hk, s, hs => by
    obtain ⟨hmid, hlist⟩ := rebalancePrefix_inv_and_toList k (by omega) s hs
    dsimp only [HierStack.rebalancePrefix]
    set s' := s.rebalancePrefix (t + 1) k (by omega)
    have hsucc : ∀ j : Fin (L + 1), j.val = k + 1 →
        if t % 2 ^ (k + 1) < 2 ^ k then 2 ≤ (s'.level j).cnt.val ∧ (s'.level j).cnt.val ≤ 3
        else 1 ≤ (s'.level j).cnt.val ∧ (s'.level j).cnt.val ≤ 4 := by
      intro j hj
      have h := hmid j
      simp only [hj, show ¬ (k + 1 < k) by omega, show k + 1 ≠ k by omega, ↓reduceIte,
        Nat.add_sub_cancel] at h
      exact h
    have hsucc_bound : 1 ≤ (s'.level ⟨k + 1, by omega⟩).cnt.val ∧
        (s'.level ⟨k + 1, by omega⟩).cnt.val ≤ 4 := by
      have h := hsucc ⟨k + 1, by omega⟩ rfl
      split_ifs at h <;> omega
    split_ifs with hdvd
    · refine ⟨?_, (s'.toList_rebalanceAt k (by omega) hsucc_bound).trans hlist⟩
      intro j
      by_cases hjk : j.val < k
      · have h := hmid j
        simp only [hjk, show j.val < k + 1 by omega, ↓reduceIte] at h ⊢
        simp only [HierStack.rebalanceAt, show j.val ≠ k by omega,
          show j.val ≠ k + 1 by omega, ↓reduceDIte]
        exact h
      · by_cases hjeq : j.val = k
        · simp only [show j.val < k + 1 by omega, ↓reduceIte]
          have hreb : 2 ≤ ((s'.rebalanceAt k (by omega)).level j).cnt.val ∧
              ((s'.rebalanceAt k (by omega)).level j).cnt.val ≤ 3 := by
            simp only [HierStack.rebalanceAt, hjeq, ↓reduceDIte, cast_levelBuf_cnt]
            exact rebalancePair_cnt_fst _ _
          split_ifs <;> omega
        · by_cases hj1 : j.val = k + 1
          · simp only [hj1, lt_self_iff_false, ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, Nat.add_sub_cancel]
            by_cases hdvd1 : 2 ^ (k + 1) ∣ t + 1
            · simp only [hdvd1, ↓reduceIte]
            · simp only [hdvd1, ↓reduceIte]
              have hcase :=
                ((mod_succ_div_cases (t := t) (j := k + 1) (by omega)).2 hdvd1).1 hdvd
              simp only [Nat.add_sub_cancel] at hcase
              have hnotlt : ¬ ((t + 1) % 2 ^ (k + 1) < 2 ^ k) := by omega
              simp only [hnotlt, ↓reduceIte]
              have hs1 := hsucc ⟨k + 1, by omega⟩ rfl
              simp only [hcase.1, ↓reduceIte] at hs1
              have hrb := rebalancePair_cnt_snd (s'.level ⟨k, by omega⟩)
                (s'.level ⟨k + 1, by omega⟩) hsucc_bound
              have heq : ((s'.rebalanceAt k (by omega)).level j).cnt.val =
                  (rebalancePair (s'.level ⟨k, by omega⟩)
                    (s'.level ⟨k + 1, by omega⟩)).2.cnt.val := by
                simp only [HierStack.rebalanceAt, hj1, Nat.succ_ne_self, ↓reduceDIte,
                  cast_levelBuf_cnt]
              rw [heq]; omega
          · have h := hmid j
            simp only [show ¬ (j.val < k) by omega, show ¬ (j.val < k + 1) by omega, hjeq, hj1,
              ↓reduceIte] at h ⊢
            simp only [HierStack.rebalanceAt, hjeq, hj1, ↓reduceDIte]
            exact h
    · refine ⟨?_, hlist⟩
      intro j
      by_cases hjk : j.val < k
      · have h := hmid j
        simp only [hjk, show j.val < k + 1 by omega, ↓reduceIte] at h ⊢
        exact h
      · by_cases hjeq : j.val = k
        · have h := hmid j
          have hk0 : k ≠ 0 := by intro hk0; subst hk0; exact hdvd (one_dvd _)
          simp only [hjeq, lt_self_iff_false, Nat.lt_succ_self, hk0, hdvd, ↓reduceIte] at h ⊢
          exact h
        · by_cases hj1 : j.val = k + 1
          · have hdvd1 : ¬ (2 ^ (k + 1) ∣ t + 1) := fun h1 =>
              hdvd (dvd_trans (by rw [Nat.pow_succ]; exact dvd_mul_right _ _) h1)
            have hcase :=
              ((mod_succ_div_cases (t := t) (j := k + 1) (by omega)).2 hdvd1).2 hdvd
            simp only [Nat.add_sub_cancel] at hcase
            have hs1 := hsucc j hj1
            simp only [hj1, lt_self_iff_false, ↓reduceIte, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, hdvd1, Nat.add_sub_cancel]
            by_cases hlt : t % 2 ^ (k + 1) < 2 ^ k
            · simp only [hlt, ↓reduceIte] at hs1
              simp only [hcase.mp hlt, ↓reduceIte]
              exact hs1
            · simp only [hlt, ↓reduceIte] at hs1
              simp only [show ¬ ((t + 1) % 2 ^ (k + 1) < 2 ^ k) from mt hcase.mpr hlt,
                ↓reduceIte]
              exact hs1
          · have h := hmid j
            simp only [show ¬ (j.val < k) by omega, show ¬ (j.val < k + 1) by omega, hjeq, hj1,
              ↓reduceIte] at h ⊢
            exact h

/-- One full step (apply `op` at level `0`, then rebalance at `t + 1`) preserves `StackInv` and
the logical stack sequence for all `t + 1 < 2 ^ L`. -/
theorem stackInv_step {L t : ℕ} (ht : t + 1 < 2 ^ L) {s : HierStack L}
    (hinv : StackInv t s) (op : StackOp) :
    StackInv (t + 1) ((s.applyOp op).rebalanceStep (t + 1)) ∧
      ((s.applyOp op).rebalanceStep (t + 1)).toList = (s.applyOp op).toList := by
  obtain ⟨hmid, hlist⟩ := rebalancePrefix_inv_and_toList L le_rfl (s.applyOp op)
    (stackInv_applyOp_mid0 hinv op)
  refine ⟨fun j => ?_, hlist⟩
  have h := hmid j
  by_cases hjL : j.val < L
  · simp only [hjL, ↓reduceIte] at h ⊢
    exact h
  · have hjeq : j.val = L := by have := j.isLt; omega
    have hL0 : L ≠ 0 := by intro h0; subst h0; simp at ht
    have hndvd : ¬ (2 ^ L ∣ t + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos t) ht
    simp only [hjeq, lt_self_iff_false, hL0, hndvd, ↓reduceIte] at h ⊢
    exact h

/-- Pack a cell sequence `f : ℕ → Cell` into `HierStack L` with `cnt = 2` at every level `j ≤ L`. -/
@[expose] def HierStack.init (L : ℕ) (f : ℕ → Cell) : HierStack L where
  level j :=
    ⟨⟨2, by omega⟩, fun r i =>
      if r.val < 2 then f (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + i.val)
      else cellBlank⟩

/-- Every level of `HierStack.init L f` starts with `cnt = 2`. -/
@[simp] theorem HierStack.init_level_cnt (L : ℕ) (f : ℕ → Cell) (j : Fin (L + 1)) :
    ((HierStack.init L f).level j).cnt = ⟨2, by omega⟩ := rfl

/-- Occupied initial slots (`r < 2`) of `HierStack.init L f`. -/
theorem HierStack.init_level_slot_of_lt (L : ℕ) (f : ℕ → Cell) (j : Fin (L + 1))
    {r : Fin 5} (hr : r.val < 2) (i : Fin (2 ^ j.val)) :
    ((HierStack.init L f).level j).slot r i =
      f (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + i.val) := by
  simp [HierStack.init, hr]

/-- Unoccupied initial slots (`¬ r < 2`) of `HierStack.init L f` are blank. -/
theorem HierStack.init_level_slot_of_ge (L : ℕ) (f : ℕ → Cell) (j : Fin (L + 1))
    {r : Fin 5} (hr : ¬ r.val < 2) (i : Fin (2 ^ j.val)) :
    ((HierStack.init L f).level j).slot r i = cellBlank := by
  simp [HierStack.init, hr]

/-- The freshly initialized hierarchical stack satisfies `StackInv 0`. -/
theorem HierStack.stackInv_init (L : ℕ) (f : ℕ → Cell) : StackInv 0 (HierStack.init L f) := by
  intro j
  simp only [HierStack.init]
  split_ifs <;> omega

private lemma LevelBuf.toList_init_level (f : ℕ → Cell) (j : ℕ) :
    ((⟨⟨2, by omega⟩, fun r i =>
      if r.val < 2 then f (2 * (2 ^ j - 1) + r.val * 2 ^ j + i.val)
      else cellBlank⟩ : LevelBuf j)).toList =
      (List.range (2 * 2 ^ j)).map fun m => f (2 * (2 ^ j - 1) + m) := by
  simp only [LevelBuf.toList]
  have htake : (List.finRange 5).take 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := by decide
  rw [htake]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, show (0 : ℕ) < 2 by omega,
    show (1 : ℕ) < 2 by omega, ↓reduceIte, zero_mul, add_zero, one_mul]
  refine List.ext_getElem (by simp; omega) fun m h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₂
  by_cases hm : m < 2 ^ j
  · rw [List.getElem_append_left (by simp [hm])]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 1; omega

private lemma HierStack.toList_init_aux (f : ℕ → Cell) :
    ∀ k : ℕ, ((List.range k).flatMap fun j =>
      (List.range (2 * 2 ^ j)).map fun m => f (2 * (2 ^ j - 1) + m)) =
      (List.range (2 * (2 ^ k - 1))).map f
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, HierStack.toList_init_aux f k]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit : 2 * (2 ^ (k + 1) - 1) = 2 * (2 ^ k - 1) + 2 * 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rw [hsplit, List.range_add, List.map_append, List.map_map]
    rfl

/-- `HierStack.init L f` stores the first `2 * (2 ^ (L + 1) - 1)` values of `f`. -/
theorem HierStack.toList_init (L : ℕ) (f : ℕ → Cell) :
    (HierStack.init L f).toList = (List.range (2 * (2 ^ (L + 1) - 1))).map f := by
  have hmap : (List.finRange (L + 1)).map Fin.val = List.range (L + 1) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  have h1 : (HierStack.init L f).toList =
      (List.range (L + 1)).flatMap fun j =>
        (List.range (2 * 2 ^ j)).map fun m => f (2 * (2 ^ j - 1) + m) := by
    unfold HierStack.toList
    rw [← hmap, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    exact LevelBuf.toList_init_level f j.val
  rw [h1, HierStack.toList_init_aux]

/-! ### Oblivious two-stack tapes -/

/-- Oblivious tape of height `L`: current cell `cur`, left stack `left` (head `- 1` at top),
and right stack `right` (head `+ 1` at top). -/
@[ext]
structure ObliviousTape (L : ℕ) where
  /-- Cell currently under the tape head. -/
  cur : Cell
  /-- Cells to the left of the head, ordered closest-first. -/
  left : HierStack L
  /-- Cells to the right of the head, ordered closest-first. -/
  right : HierStack L

/-- Initialize an `ObliviousTape` from its initial head cell and left/right cell streams. -/
@[expose, simps] def ObliviousTape.init (L : ℕ) (cur : Cell) (leftFn rightFn : ℕ → Cell) :
    ObliviousTape L :=
  ⟨cur, HierStack.init L leftFn, HierStack.init L rightFn⟩

/-- Apply a write-and-move step on a work tape followed by oblivious rebalancing at `t + 1`. -/
@[expose] def ObliviousTape.stepWork {L : ℕ} (t : ℕ) (writeOpt : Option Cell) (dir : SignType)
    (tp : ObliviousTape L) : ObliviousTape L :=
  let c := writeOpt.getD tp.cur
  match dir with
  | .zero =>
    ⟨c, (tp.left.applyOp .noop).rebalanceStep (t + 1),
      (tp.right.applyOp .noop).rebalanceStep (t + 1)⟩
  | .pos =>
    ⟨tp.right.top, (tp.left.applyOp (.push c)).rebalanceStep (t + 1),
      (tp.right.applyOp .pop).rebalanceStep (t + 1)⟩
  | .neg =>
    ⟨tp.left.top, (tp.left.applyOp .pop).rebalanceStep (t + 1),
      (tp.right.applyOp (.push c)).rebalanceStep (t + 1)⟩

/-- Current cell after stationary `stepWork`. -/
theorem ObliviousTape.stepWork_zero_cur {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) : (tp.stepWork t w .zero).cur = w.getD tp.cur := rfl

/-- Current cell after rightward `stepWork`. -/
theorem ObliviousTape.stepWork_pos_cur {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) : (tp.stepWork t w .pos).cur = tp.right.top := rfl

/-- Current cell after leftward `stepWork`. -/
theorem ObliviousTape.stepWork_neg_cur {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) : (tp.stepWork t w .neg).cur = tp.left.top := rfl

/-- Left stack after stationary `stepWork`. -/
theorem ObliviousTape.stepWork_zero_left {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .zero).left = (tp.left.applyOp .noop).rebalanceStep (t + 1) := rfl

/-- Left stack after rightward `stepWork`. -/
theorem ObliviousTape.stepWork_pos_left {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .pos).left = (tp.left.applyOp (.push (w.getD tp.cur))).rebalanceStep (t + 1) :=
  rfl

/-- Left stack after leftward `stepWork`. -/
theorem ObliviousTape.stepWork_neg_left {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .neg).left = (tp.left.applyOp .pop).rebalanceStep (t + 1) := rfl

/-- Right stack after stationary `stepWork`. -/
theorem ObliviousTape.stepWork_zero_right {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .zero).right = (tp.right.applyOp .noop).rebalanceStep (t + 1) := rfl

/-- Right stack after rightward `stepWork`. -/
theorem ObliviousTape.stepWork_pos_right {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .pos).right = (tp.right.applyOp .pop).rebalanceStep (t + 1) := rfl

/-- Right stack after leftward `stepWork`. -/
theorem ObliviousTape.stepWork_neg_right {L : ℕ} (t : ℕ) (w : Option Cell)
    (tp : ObliviousTape L) :
    (tp.stepWork t w .neg).right =
      (tp.right.applyOp (.push (w.getD tp.cur))).rebalanceStep (t + 1) := rfl

/-- Apply clamped read-only movement on the input tape followed by rebalancing at `t + 1`. -/
@[expose] def ObliviousTape.stepInput {L : ℕ} (t : ℕ) (dir : SignType) (tp : ObliviousTape L) :
    ObliviousTape L :=
  let effDir : SignType :=
    match dir with
    | .neg => if tp.cur = cellBlank then .zero else .neg
    | .pos => if tp.cur = cellRightBound then .zero else .pos
    | .zero => .zero
  tp.stepWork t none effDir

/-- Stationary `stepInput` reduces to stationary read-only `stepWork`. -/
theorem ObliviousTape.stepInput_zero {L : ℕ} (t : ℕ) (tp : ObliviousTape L) :
    tp.stepInput t .zero = tp.stepWork t none .zero := rfl

/-- Rightward `stepInput` clamps at `cellRightBound`. -/
theorem ObliviousTape.stepInput_pos {L : ℕ} (t : ℕ) (tp : ObliviousTape L) :
    tp.stepInput t .pos =
      tp.stepWork t none (if tp.cur = cellRightBound then .zero else .pos) := rfl

/-- Leftward `stepInput` clamps at `cellBlank`. -/
theorem ObliviousTape.stepInput_neg {L : ℕ} (t : ℕ) (tp : ObliviousTape L) :
    tp.stepInput t .neg =
      tp.stepWork t none (if tp.cur = cellBlank then .zero else .neg) := rfl

/-- Semantic agreement invariant between an `ObliviousTape L` and a bi-infinite work tape
`tape : ℤ → Option Bool` centered at head position `pos : ℤ` within `radius` cells. -/
def WorkTapeRel {L : ℕ} (t radius : ℕ) (tape : ℤ → Option Bool) (pos : ℤ)
    (tp : ObliviousTape L) : Prop :=
  StackInv t tp.left ∧ StackInv t tp.right ∧
    tp.cur = workCellOfOpt (tape pos) ∧
    radius ≤ tp.left.toList.length ∧ radius ≤ tp.right.toList.length ∧
    (∀ i < radius, tp.left.toList[i]?.getD cellBlank = workCellOfOpt (tape (pos - (i + 1)))) ∧
    (∀ i < radius, tp.right.toList[i]?.getD cellBlank = workCellOfOpt (tape (pos + (i + 1))))

/-- Under `WorkTapeRel`, the current cell equals `workCellOfOpt (tape pos)`. -/
theorem WorkTapeRel.cur_eq {L t radius : ℕ} {tape : ℤ → Option Bool} {pos : ℤ}
    {tp : ObliviousTape L} (h : WorkTapeRel t radius tape pos tp) :
    tp.cur = workCellOfOpt (tape pos) :=
  h.2.2.1

/-- A blank `ObliviousTape.init` satisfies `WorkTapeRel 0 radius` whenever
`radius ≤ 2 * (2 ^ (L + 1) - 1)`. -/
theorem workTapeRel_init {L : ℕ} (radius : ℕ) (hr : radius ≤ 2 * (2 ^ (L + 1) - 1)) :
    WorkTapeRel 0 radius (fun _ => none) 0
      (ObliviousTape.init L cellBlank (fun _ => cellBlank) (fun _ => cellBlank)) := by
  refine ⟨HierStack.stackInv_init L (fun _ => cellBlank),
    HierStack.stackInv_init L (fun _ => cellBlank), rfl, ?_, ?_, ?_, ?_⟩
  · simpa [ObliviousTape.init, HierStack.toList_init] using hr
  · simpa [ObliviousTape.init, HierStack.toList_init] using hr
  · intro i hi
    simp [ObliviousTape.init, HierStack.toList_init, show i < 2 * (2 ^ (L + 1) - 1) by omega,
      workCellOfOpt]
  · intro i hi
    simp [ObliviousTape.init, HierStack.toList_init, show i < 2 * (2 ^ (L + 1) - 1) by omega,
      workCellOfOpt]

/-- `ObliviousTape.stepWork` preserves `WorkTapeRel` while shrinking `radius` by `1`. -/
theorem workTapeRel_step {L t radius : ℕ} (ht : t + 1 < 2 ^ L)
    {tape : ℤ → Option Bool} {pos : ℤ} {tp : ObliviousTape L}
    (hrel : WorkTapeRel t (radius + 1) tape pos tp)
    (writeOpt : Option (Option Bool)) (dir : SignType) :
    WorkTapeRel (t + 1) radius
      (match writeOpt with | none => tape | some s => Function.update tape pos s)
      (pos + dir)
      (tp.stepWork t (writeOpt.map workCellOfOpt) dir) := by
  rcases hrel with ⟨hL, hR, hcur, hlenL, hlenR, hgetL, hgetR⟩
  have hc : (writeOpt.map workCellOfOpt).getD tp.cur =
      workCellOfOpt
        ((match writeOpt with | none => tape | some s => Function.update tape pos s) pos) := by
    cases writeOpt with
    | none => simpa using hcur
    | some s => simp
  have hne : ∀ (d : ℤ), d ≠ 0 →
      (match writeOpt with | none => tape | some s => Function.update tape pos s) (pos + d) =
        tape (pos + d) := by
    intro d hd
    cases writeOpt with
    | none => rfl
    | some s => simp [Function.update_of_ne (show pos + d ≠ pos by omega)]
  have hL0 : 2 ≤ (tp.left.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ∧
      (tp.left.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ≤ 3 := by
    simpa using hL ⟨0, Nat.zero_lt_succ L⟩
  have hR0 : 2 ≤ (tp.right.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ∧
      (tp.right.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ≤ 3 := by
    simpa using hR ⟨0, Nat.zero_lt_succ L⟩
  cases dir with
  | zero =>
    obtain ⟨hL', hLl⟩ := stackInv_step ht hL .noop
    obtain ⟨hR', hRl⟩ := stackInv_step ht hR .noop
    rw [HierStack.toList_applyOp_noop] at hLl hRl
    refine ⟨hL', hR', by simpa [ObliviousTape.stepWork, SignType.cast] using hc,
      by simp [ObliviousTape.stepWork, hLl]; omega,
      by simp [ObliviousTape.stepWork, hRl]; omega, ?_, ?_⟩
    · intro i hi
      simp only [ObliviousTape.stepWork, hLl, SignType.cast, add_zero]
      rw [hgetL i (by omega)]
      have := hne (-(i + 1 : ℤ)) (by omega)
      simpa [sub_eq_add_neg] using congrArg workCellOfOpt this.symm
    · intro i hi
      simp only [ObliviousTape.stepWork, hRl, SignType.cast, add_zero]
      rw [hgetR i (by omega)]
      exact congrArg workCellOfOpt (hne (i + 1 : ℤ) (by omega)).symm
  | pos =>
    obtain ⟨hL', hLl⟩ := stackInv_step ht hL (.push ((writeOpt.map workCellOfOpt).getD tp.cur))
    obtain ⟨hR', hRl⟩ := stackInv_step ht hR .pop
    rw [HierStack.toList_applyOp_push _ _ (by omega)] at hLl
    have hRpop := HierStack.toList_applyOp_pop tp.right (by omega)
    have htop : tp.right.top = workCellOfOpt (tape (pos + 1)) := by
      have h0 := hgetR 0 (by omega)
      rw [hRpop] at h0
      simpa using h0
    refine ⟨hL', hR', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ObliviousTape.stepWork, SignType.cast]
      rw [htop]
      exact congrArg workCellOfOpt (hne 1 (by omega)).symm
    · simp only [ObliviousTape.stepWork, hLl, List.length_cons]; omega
    · simp only [ObliviousTape.stepWork, hRl]
      have : tp.right.toList.length = (tp.right.applyOp .pop).toList.length + 1 := by
        rw [hRpop, List.length_cons]
      omega
    · intro i hi
      simp only [ObliviousTape.stepWork, hLl, SignType.cast]
      cases i with
      | zero =>
        simpa [show pos + 1 - (0 + 1 : ℤ) = pos by omega] using hc
      | succ i =>
        simp only [List.getElem?_cons_succ]
        rw [hgetL i (by omega)]
        have hpos : pos + 1 - ((i + 1 : ℕ) + 1 : ℤ) = pos + (-(i + 1 : ℤ)) := by omega
        rw [hpos, hne (-(i + 1 : ℤ)) (by omega)]
        exact congrArg workCellOfOpt (congrArg tape (by omega))
    · intro i hi
      simp only [ObliviousTape.stepWork, hRl, SignType.cast]
      have hget := hgetR (i + 1) (by omega)
      rw [hRpop] at hget
      simp only [List.getElem?_cons_succ] at hget
      rw [hget]
      have hpos : pos + 1 + ((i : ℤ) + 1) = pos + ((i + 1 : ℕ) + 1 : ℤ) := by omega
      rw [hpos, hne ((i + 1 : ℕ) + 1 : ℤ) (by omega)]
  | neg =>
    obtain ⟨hL', hLl⟩ := stackInv_step ht hL .pop
    obtain ⟨hR', hRl⟩ := stackInv_step ht hR (.push ((writeOpt.map workCellOfOpt).getD tp.cur))
    rw [HierStack.toList_applyOp_push _ _ (by omega)] at hRl
    have hLpop := HierStack.toList_applyOp_pop tp.left (by omega)
    have htop : tp.left.top = workCellOfOpt (tape (pos - 1)) := by
      have h0 := hgetL 0 (by omega)
      rw [hLpop] at h0
      simpa using h0
    refine ⟨hL', hR', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ObliviousTape.stepWork, SignType.cast]
      rw [htop]
      have hpos : pos + (-1 : ℤ) = pos - 1 := by omega
      rw [hpos]
      have := hne (-1) (by omega)
      simpa [sub_eq_add_neg] using congrArg workCellOfOpt this.symm
    · simp only [ObliviousTape.stepWork, hLl]
      have : tp.left.toList.length = (tp.left.applyOp .pop).toList.length + 1 := by
        rw [hLpop, List.length_cons]
      omega
    · simp only [ObliviousTape.stepWork, hRl, List.length_cons]; omega
    · intro i hi
      simp only [ObliviousTape.stepWork, hLl, SignType.cast]
      have hget := hgetL (i + 1) (by omega)
      rw [hLpop] at hget
      simp only [List.getElem?_cons_succ] at hget
      rw [hget]
      have hpos : pos + (-1 : ℤ) - ((i : ℤ) + 1) = pos + (-((i + 1 : ℕ) + 1 : ℤ)) := by omega
      rw [hpos, hne (-((i + 1 : ℕ) + 1 : ℤ)) (by omega)]
      exact congrArg workCellOfOpt (congrArg tape (by omega))
    · intro i hi
      simp only [ObliviousTape.stepWork, hRl, SignType.cast]
      cases i with
      | zero =>
        simpa [show pos + (-1 : ℤ) + (0 + 1 : ℤ) = pos by omega] using hc
      | succ i =>
        simp only [List.getElem?_cons_succ]
        rw [hgetR i (by omega)]
        have hpos : pos + (-1 : ℤ) + ((i + 1 : ℕ) + 1 : ℤ) = pos + ((i : ℤ) + 1) := by omega
        rw [hpos, hne ((i : ℤ) + 1) (by omega)]

/-- Input-tape cell at integer index `z : ℤ` for input `x : BitString n`:
`z ≤ 0` is `cellBlank` (left boundary), `1 ≤ z ≤ n` is `x[z - 1]`, `z ≥ n + 1` is
`cellRightBound`. -/
@[expose] def inputCell {n : ℕ} (x : BitString n) (z : ℤ) : Cell :=
  if h1 : z ≤ 0 then cellBlank
  else if h2 : z ≤ n then workCellOfOpt (some (x ⟨z.toNat - 1, by omega⟩))
  else cellRightBound

/-- Left-boundary evaluation of `inputCell`. -/
theorem inputCell_of_le_zero {n : ℕ} (x : BitString n) {z : ℤ} (h : z ≤ 0) :
    inputCell x z = cellBlank :=
  dite_eq_left h

/-- Interior evaluation of `inputCell`. -/
theorem inputCell_of_pos_le {n : ℕ} (x : BitString n) {z : ℤ} (h1 : ¬ z ≤ 0) (h2 : z ≤ n) :
    inputCell x z = workCellOfOpt (some (x ⟨z.toNat - 1, by omega⟩)) := by
  simp [inputCell, h1, h2]

/-- Right-boundary evaluation of `inputCell`. -/
theorem inputCell_of_gt {n : ℕ} (x : BitString n) {z : ℤ} (h1 : ¬ z ≤ 0) (h2 : ¬ z ≤ n) :
    inputCell x z = cellRightBound := by
  simp [inputCell, h1, h2]

/-- Decoding `inputCell x pos.val` matches `Cfg.inputSymbol` on `List.ofFn x`. -/
theorem inputOptOfCell_inputCell {n : ℕ} (x : BitString n) (pos : Fin (n + 2)) :
    inputOptOfCell (inputCell x pos.val) =
      if h₁ : pos = 0 then none
      else if h₂ : pos = ⟨n + 1, by omega⟩ then none
      else some (x ⟨pos.val - 1, by
        have hlt := pos.isLt
        have h0 : pos.val ≠ 0 := fun h => h₁ (Fin.ext h)
        have h1 : pos.val ≠ n + 1 := fun h => h₂ (Fin.ext h)
        omega⟩) := by
  unfold inputCell
  by_cases h0 : pos = 0
  · simp [h0, inputOptOfCell, cellBlank]
  · have hpos0 : pos.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hp0 : ¬ ((pos.val : ℤ) ≤ 0) := by omega
    by_cases hlast : pos = ⟨n + 1, by omega⟩
    · have hpv : pos.val = n + 1 := congrArg Fin.val hlast
      have hp1 : ¬ ((pos.val : ℤ) ≤ n) := by omega
      rw [dite_eq_right hp0, dite_eq_right hp1]
      simp only [hlast, ↓reduceDIte]
      split_ifs <;> rfl
    · have hpv : pos.val ≠ n + 1 := fun heq => hlast (Fin.ext heq)
      have hp1 : (pos.val : ℤ) ≤ n := by have := pos.isLt; omega
      simp only [h0, hlast, ↓reduceDIte, hp0, hp1]
      have hidx : (⟨((pos.val : ℤ)).toNat - 1, by omega⟩ : Fin n) =
          ⟨pos.val - 1, by have := pos.isLt; omega⟩ := by
        apply Fin.ext; simp
      rw [hidx]
      cases x ⟨pos.val - 1, by have := pos.isLt; omega⟩ <;> rfl

/-- Semantic agreement invariant between an `ObliviousTape L` and a clamped read-only input tape
holding `x : BitString n` at head position `pos : Fin (n + 2)`. -/
def InputTapeRel {L n : ℕ} (t radius : ℕ) (x : BitString n) (pos : Fin (n + 2))
    (tp : ObliviousTape L) : Prop :=
  StackInv t tp.left ∧ StackInv t tp.right ∧
    tp.cur = inputCell x pos.val ∧
    radius ≤ tp.left.toList.length ∧ radius ≤ tp.right.toList.length ∧
    (∀ i < radius, tp.left.toList[i]?.getD cellBlank = inputCell x ((pos.val : ℤ) - (i + 1))) ∧
    (∀ i < radius, tp.right.toList[i]?.getD cellBlank = inputCell x ((pos.val : ℤ) + (i + 1)))

/-- Under `InputTapeRel`, the current cell equals `inputCell x pos.val`. -/
theorem InputTapeRel.cur_eq {L n t radius : ℕ} {x : BitString n} {pos : Fin (n + 2)}
    {tp : ObliviousTape L} (h : InputTapeRel t radius x pos tp) :
    tp.cur = inputCell x pos.val :=
  h.2.2.1

/-- Initializing an `ObliviousTape` with `inputCell x` satisfies `InputTapeRel 0 radius`. -/
theorem inputTapeRel_init {L n : ℕ} (radius : ℕ) (hr : radius ≤ 2 * (2 ^ (L + 1) - 1))
    (x : BitString n) :
    InputTapeRel 0 radius x (1 : Fin (n + 2))
      (ObliviousTape.init L (inputCell x 1)
        (fun i => inputCell x (1 - (i + 1 : ℤ)))
        (fun i => inputCell x (1 + (i + 1 : ℤ)))) := by
  refine ⟨HierStack.stackInv_init L (fun i => inputCell x (1 - (i + 1 : ℤ))),
    HierStack.stackInv_init L (fun i => inputCell x (1 + (i + 1 : ℤ))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [ObliviousTape.init]
  · simpa [ObliviousTape.init, HierStack.toList_init] using hr
  · simpa [ObliviousTape.init, HierStack.toList_init] using hr
  · intro i hi
    simp [ObliviousTape.init, HierStack.toList_init,
      show i < 2 * (2 ^ (L + 1) - 1) by omega]
  · intro i hi
    simp [ObliviousTape.init, HierStack.toList_init,
      show i < 2 * (2 ^ (L + 1) - 1) by omega]

/-- `ObliviousTape.stepInput` faithfully simulates clamped input-head movement `moveInputPos`. -/
theorem inputTapeRel_step {L n t radius : ℕ} (ht : t + 1 < 2 ^ L)
    {x : BitString n} {pos : Fin (n + 2)} {tp : ObliviousTape L}
    (hrel : InputTapeRel t (radius + 1) x pos tp) (dir : SignType) :
    InputTapeRel (t + 1) radius x (moveInputPos pos dir) (tp.stepInput t dir) := by
  rcases hrel with ⟨hL, hR, hcur, hlenL, hlenR, hgetL, hgetR⟩
  have hL0 : 2 ≤ (tp.left.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ∧
      (tp.left.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ≤ 3 := by
    simpa using hL ⟨0, Nat.zero_lt_succ L⟩
  have hR0 : 2 ≤ (tp.right.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ∧
      (tp.right.level ⟨0, Nat.zero_lt_succ L⟩).cnt.val ≤ 3 := by
    simpa using hR ⟨0, Nat.zero_lt_succ L⟩
  have hblank_iff : tp.cur = cellBlank ↔ pos.val = 0 := by
    rw [hcur]; unfold inputCell
    by_cases h0 : pos.val = 0
    · simp [h0]
    · have hp0 : ¬ ((pos.val : ℤ) ≤ 0) := by omega
      by_cases h1 : (pos.val : ℤ) ≤ n
      · rw [dite_eq_right hp0, dite_eq_left h1]
        simp only [h0, iff_false]
        generalize x ⟨((pos.val : ℤ)).toNat - 1, _⟩ = b
        cases b <;> decide
      · rw [dite_eq_right hp0, dite_eq_right h1]
        simp only [h0, iff_false]
        decide
  have hright_iff : tp.cur = cellRightBound ↔ pos.val = n + 1 := by
    rw [hcur]; unfold inputCell
    by_cases hlast : pos.val = n + 1
    · have hp0 : ¬ ((pos.val : ℤ) ≤ 0) := by omega
      have hp1 : ¬ ((pos.val : ℤ) ≤ n) := by omega
      rw [dite_eq_right hp0, dite_eq_right hp1]
      simp only [hlast]
    · by_cases h0 : (pos.val : ℤ) ≤ 0
      · rw [dite_eq_left h0]
        simp only [hlast, iff_false]
        decide
      · have h1 : (pos.val : ℤ) ≤ n := by have := pos.isLt; omega
        rw [dite_eq_right h0, dite_eq_left h1]
        simp only [hlast, iff_false]
        generalize x ⟨((pos.val : ℤ)).toNat - 1, _⟩ = b
        cases b <;> decide
  cases dir with
  | zero =>
    obtain ⟨hL', hLl⟩ := stackInv_step ht hL .noop
    obtain ⟨hR', hRl⟩ := stackInv_step ht hR .noop
    rw [HierStack.toList_applyOp_noop] at hLl hRl
    have hmp : moveInputPos pos .zero = pos := moveInputPos_zero pos
    simp only [ObliviousTape.stepInput, ObliviousTape.stepWork, Option.getD_none, hmp]
    exact ⟨hL', hR', hcur, by rw [hLl]; omega, by rw [hRl]; omega,
      fun i hi => by rw [hLl]; exact hgetL i (by omega),
      fun i hi => by rw [hRl]; exact hgetR i (by omega)⟩
  | pos =>
    by_cases hrb : tp.cur = cellRightBound
    · have hpos : pos = ⟨n + 1, by omega⟩ := Fin.ext (hright_iff.mp hrb)
      have hmp : moveInputPos pos .pos = pos := by
        rw [hpos]; exact moveInputPos_rightBoundary
      obtain ⟨hL', hLl⟩ := stackInv_step ht hL .noop
      obtain ⟨hR', hRl⟩ := stackInv_step ht hR .noop
      rw [HierStack.toList_applyOp_noop] at hLl hRl
      simp only [ObliviousTape.stepInput, hrb, ↓reduceIte, ObliviousTape.stepWork,
        Option.getD_none, hmp]
      exact ⟨hL', hR', hrb.symm.trans hcur, by rw [hLl]; omega, by rw [hRl]; omega,
        fun i hi => by rw [hLl]; exact hgetL i (by omega),
        fun i hi => by rw [hRl]; exact hgetR i (by omega)⟩
    · have hpos : pos.val ≠ n + 1 := mt hright_iff.mpr hrb
      have hmp : ((moveInputPos pos .pos).val : ℤ) = (pos.val : ℤ) + 1 := by
        rw [moveInputPos_pos_of_ne_right pos hpos]; simp
      obtain ⟨hL', hLl⟩ := stackInv_step ht hL (.push tp.cur)
      obtain ⟨hR', hRl⟩ := stackInv_step ht hR .pop
      rw [HierStack.toList_applyOp_push _ _ (by omega)] at hLl
      have hRpop := HierStack.toList_applyOp_pop tp.right (by omega)
      have htop : tp.right.top = inputCell x ((pos.val : ℤ) + 1) := by
        have h0 := hgetR 0 (by omega); rw [hRpop] at h0; simpa using h0
      simp only [ObliviousTape.stepInput, hrb, ↓reduceIte, ObliviousTape.stepWork, Option.getD_none]
      refine ⟨hL', hR', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmp]; exact htop
      · rw [hLl, List.length_cons]; omega
      · rw [hRl]
        have : tp.right.toList.length = (tp.right.applyOp .pop).toList.length + 1 := by
          rw [hRpop, List.length_cons]
        omega
      · intro i hi
        rw [hLl, hmp]
        cases i with
        | zero => simpa [show (pos.val : ℤ) + 1 - (0 + 1 : ℤ) = pos.val by omega] using hcur
        | succ i =>
          simp only [List.getElem?_cons_succ]
          rw [hgetL i (by omega)]
          congr 1; omega
      · intro i hi
        rw [hRl, hmp]
        have hget := hgetR (i + 1) (by omega)
        rw [hRpop] at hget
        simp only [List.getElem?_cons_succ] at hget
        rw [hget]
        congr 1; omega
  | neg =>
    by_cases hlb : tp.cur = cellBlank
    · have hpos : pos = 0 := Fin.ext (hblank_iff.mp hlb)
      have hmp : moveInputPos pos .neg = pos := by
        rw [hpos]; exact moveInputPos_leftBoundary
      obtain ⟨hL', hLl⟩ := stackInv_step ht hL .noop
      obtain ⟨hR', hRl⟩ := stackInv_step ht hR .noop
      rw [HierStack.toList_applyOp_noop] at hLl hRl
      simp only [ObliviousTape.stepInput, hlb, ↓reduceIte, ObliviousTape.stepWork,
        Option.getD_none, hmp]
      exact ⟨hL', hR', hlb.symm.trans hcur, by rw [hLl]; omega, by rw [hRl]; omega,
        fun i hi => by rw [hLl]; exact hgetL i (by omega),
        fun i hi => by rw [hRl]; exact hgetR i (by omega)⟩
    · have hpos : pos ≠ 0 := fun h0 => hlb (hblank_iff.mpr (congrArg Fin.val h0))
      have hposv : 1 ≤ pos.val := by
        have := mt hblank_iff.mpr hlb; omega
      have hmp : ((moveInputPos pos .neg).val : ℤ) = (pos.val : ℤ) - 1 := by
        rw [moveInputPos_neg_of_ne_left pos hpos]; dsimp; omega
      obtain ⟨hL', hLl⟩ := stackInv_step ht hL .pop
      obtain ⟨hR', hRl⟩ := stackInv_step ht hR (.push tp.cur)
      rw [HierStack.toList_applyOp_push _ _ (by omega)] at hRl
      have hLpop := HierStack.toList_applyOp_pop tp.left (by omega)
      have htop : tp.left.top = inputCell x ((pos.val : ℤ) - 1) := by
        have h0 := hgetL 0 (by omega); rw [hLpop] at h0; simpa using h0
      simp only [ObliviousTape.stepInput, hlb, ↓reduceIte, ObliviousTape.stepWork, Option.getD_none]
      refine ⟨hL', hR', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmp]; exact htop
      · rw [hLl]
        have : tp.left.toList.length = (tp.left.applyOp .pop).toList.length + 1 := by
          rw [hLpop, List.length_cons]
        omega
      · rw [hRl, List.length_cons]; omega
      · intro i hi
        rw [hLl, hmp]
        have hget := hgetL (i + 1) (by omega)
        rw [hLpop] at hget
        simp only [List.getElem?_cons_succ] at hget
        rw [hget]
        congr 1; omega
      · intro i hi
        rw [hRl, hmp]
        cases i with
        | zero => simpa [show (pos.val : ℤ) - 1 + (0 + 1 : ℤ) = pos.val by omega] using hcur
        | succ i =>
          simp only [List.getElem?_cons_succ]
          rw [hgetR i (by omega)]
          congr 1; omega

end CslibFrontier.Circuits.Boolean
