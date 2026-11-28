module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Rectangle Lower Bounds and Approximate Majority Covers for `XOR-Missing-String`

Defines the total two-party search problems `Missing-String` and `XOR-Missing-String`, finite
combinatorial rectangles (`CombRect`), leaf-rectangle partitions of deterministic communication
protocols (`protocolToRects`), and Approximate Majority Covers (`AMC`, `AMCSolves`). Proves
exponential non-solution subrectangle lower bounds for `XOR-Missing-String` (single-candidate,
auxiliary-input fiber/density, multi-candidate list, and true/false-positive rectangle trade-offs).

## Main definitions

* `CslibFrontier.Computability.Communication.MissingStringSol`,
  `CslibFrontier.Computability.Communication.XorMissingStringSol`: total search relations.
* `CslibFrontier.Computability.Communication.CombRect`,
  `CslibFrontier.Computability.Communication.protocolToRects`: finite combinatorial rectangles and
  leaf partitions of `Cslib.Communication.Protocol`.
* `CslibFrontier.Computability.Communication.AMC`,
  `CslibFrontier.Computability.Communication.AMCSolves`: Approximate Majority Covers.

## Main results

* `CslibFrontier.Computability.Communication.xorMissingString_total`: totality for `m ^ 2 < 2 ^ n`.
* `CslibFrontier.Computability.Communication.xorMissingString_rect_nonSolution_subrect`:
  non-solution density lower bound in large rectangles for a single candidate string.
* `CslibFrontier.Computability.Communication.xorMissingString_rect_nonSolution_aux_density`:
  auxiliary-input density trade-off for rectangles.
* `CslibFrontier.Computability.Communication.xorMissingString_rect_list_nonSolution`:
  multi-candidate list-solving rectangle lower bound.
* `CslibFrontier.Computability.Communication.socratic_robust_ma_xorMissingString_lb`:
  true/false-positive rectangle trade-off for robust verification protocols.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.BitString Cslib.Communication

/-! ## 0. Search Problems: `Missing-String` and `XOR-Missing-String` -/

/-- A search problem `R` over `𝒳 × 𝒴` with output type `𝒪` is total if every input pair
admits at least one valid solution. -/
def IsTotalSearch {𝒳 𝒴 𝒪 : Type*} (R : 𝒳 → 𝒴 → 𝒪 → Prop) : Prop :=
  ∀ X Y, ∃ s, R X Y s

/-- Valid solutions to `Missing-String(n, m)`: strings `s ∈ {0, 1}^n` absent from the list
`X : Fin m → BitString n`. -/
def MissingStringSol (n m : ℕ) (X : Fin m → BitString n) (s : BitString n) : Prop :=
  ∀ i : Fin m, X i ≠ s

/-- Characterizing membership in `MissingStringSol`. -/
theorem missingStringSol_iff {n m : ℕ} {X : Fin m → BitString n} {s : BitString n} :
    MissingStringSol n m X s ↔ ∀ i : Fin m, X i ≠ s :=
  Iff.rfl

instance instDecidableMissingStringSol (n m : ℕ) (X : Fin m → BitString n) (s : BitString n) :
    Decidable (MissingStringSol n m X s) :=
  decidable_of_iff (∀ i : Fin m, X i ≠ s) missingStringSol_iff.symm

/-- `Missing-String(n, m)` is total whenever `m < 2 ^ n`. -/
theorem missingString_total {n m : ℕ} (hmn : m < 2 ^ n) (X : Fin m → BitString n) :
    ∃ s : BitString n, MissingStringSol n m X s := by
  classical
  let bad : Finset (BitString n) := Finset.univ.image X
  have hbad : bad.card < (Finset.univ : Finset (BitString n)).card := by
    calc
      bad.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ < 2 ^ n := hmn
      _ = (Finset.univ : Finset (BitString n)).card := by simp [BitString]
  have hne : ((Finset.univ : Finset (BitString n)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hbad (Finset.card_le_card hsub))
  rcases hne with ⟨s, hs⟩
  rw [Finset.mem_sdiff] at hs
  exact ⟨s, fun i hi ↦ hs.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩

/-- Bitwise XOR of two `n`-bit strings. -/
def bitXor {n : ℕ} (x y : BitString n) : BitString n :=
  fun k ↦ xor (x k) (y k)

/-- Coordinatewise formula for `bitXor`. -/
theorem bitXor_apply {n : ℕ} (x y : BitString n) (k : Fin n) :
    bitXor x y k = xor (x k) (y k) := by
  unfold bitXor
  rfl

/-- `bitXor` is commutative. -/
theorem bitXor_comm {n : ℕ} (x y : BitString n) : bitXor x y = bitXor y x := by
  funext k
  exact Bool.xor_comm (x k) (y k)

/-- `bitXor` is self-cancelling on the left: `x ⊕ (x ⊕ y) = y`. -/
@[simp]
theorem bitXor_cancel_left {n : ℕ} (x y : BitString n) : bitXor x (bitXor x y) = y := by
  funext k
  simp only [bitXor_apply]
  cases x k <;> cases y k <;> rfl

/-- `bitXor x y = s` if and only if `y = bitXor x s`. -/
theorem bitXor_eq_iff_eq_bitXor {n : ℕ} (x y s : BitString n) :
    bitXor x y = s ↔ y = bitXor x s := by
  constructor
  · rintro rfl
    exact (bitXor_cancel_left x y).symm
  · rintro rfl
    exact bitXor_cancel_left x s

/-- Valid solutions to `XOR-Missing-String(n, m)`: strings `s ∈ {0, 1}^n` not equal to
`X i ⊕ Y j` for any `i, j ∈ Fin m`. -/
def XorMissingStringSol (n m : ℕ) (X Y : Fin m → BitString n) (s : BitString n) : Prop :=
  ∀ i j : Fin m, bitXor (X i) (Y j) ≠ s

/-- Characterizing membership in `XorMissingStringSol`. -/
theorem xorMissingStringSol_iff {n m : ℕ} {X Y : Fin m → BitString n} {s : BitString n} :
    XorMissingStringSol n m X Y s ↔ ∀ i j : Fin m, bitXor (X i) (Y j) ≠ s :=
  Iff.rfl

instance instDecidableXorMissingStringSol (n m : ℕ) (X Y : Fin m → BitString n)
    (s : BitString n) : Decidable (XorMissingStringSol n m X Y s) :=
  decidable_of_iff (∀ i j : Fin m, bitXor (X i) (Y j) ≠ s) xorMissingStringSol_iff.symm

/-- `XOR-Missing-String(n, m)` is a total search problem whenever `m ^ 2 < 2 ^ n`. -/
theorem xorMissingString_total {n m : ℕ} (hmn : m * m < 2 ^ n) :
    IsTotalSearch (XorMissingStringSol n m) := by
  classical
  intro X Y
  let bad : Finset (BitString n) :=
    Finset.univ.image fun p : Fin m × Fin m ↦ bitXor (X p.1) (Y p.2)
  have hbad : bad.card < (Finset.univ : Finset (BitString n)).card := by
    calc
      bad.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_image_le
      _ = m * m := by simp
      _ < 2 ^ n := hmn
      _ = (Finset.univ : Finset (BitString n)).card := by simp [BitString]
  have hne : ((Finset.univ : Finset (BitString n)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hbad (Finset.card_le_card hsub))
  rcases hne with ⟨s, hs⟩
  rw [Finset.mem_sdiff] at hs
  exact ⟨s, fun i j hij ↦ hs.2 (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hij⟩)⟩


/-! ## 1. Combinatorial Rectangles and Leaf Partitions of `Cslib.Communication.Protocol` -/

/-- A finite combinatorial rectangle `fstSet × sndSet ⊆ 𝒳 × 𝒴`. -/
@[ext]
structure CombRect (𝒳 𝒴 : Type*) where
  /-- Alice's side of the rectangle. -/
  fstSet : Finset 𝒳
  /-- Bob's side of the rectangle. -/
  sndSet : Finset 𝒴

/-- Membership of a pair `(x, y)` in a combinatorial rectangle `R`. -/
def CombRect.Mem {𝒳 𝒴 : Type*} (R : CombRect 𝒳 𝒴) (p : 𝒳 × 𝒴) : Prop :=
  p.1 ∈ R.fstSet ∧ p.2 ∈ R.sndSet

/-- Characterizing membership in a `CombRect`. -/
theorem CombRect.mem_iff {𝒳 𝒴 : Type*} {R : CombRect 𝒳 𝒴} {p : 𝒳 × 𝒴} :
    R.Mem p ↔ p.1 ∈ R.fstSet ∧ p.2 ∈ R.sndSet :=
  Iff.rfl

instance CombRect.instDecidableMem {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (R : CombRect 𝒳 𝒴) (p : 𝒳 × 𝒴) : Decidable (R.Mem p) :=
  decidable_of_iff (p.1 ∈ R.fstSet ∧ p.2 ∈ R.sndSet) CombRect.mem_iff.symm

/-- Number of pairs `|fstSet| * |sndSet|` in a combinatorial rectangle. -/
def CombRect.card {𝒳 𝒴 : Type*} (R : CombRect 𝒳 𝒴) : ℕ :=
  R.fstSet.card * R.sndSet.card

/-- Expansion of `CombRect.card`. -/
theorem CombRect.card_eq {𝒳 𝒴 : Type*} (R : CombRect 𝒳 𝒴) :
    R.card = R.fstSet.card * R.sndSet.card := by
  rfl

/-- Extract the finite list of leaf rectangles `(R_i, out_i)` from a `Cslib.Communication.Protocol`
on finite input domains. -/
noncomputable def protocolToRects {𝒳 𝒴 β : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (P : Protocol 𝒳 𝒴 β) : List (CombRect 𝒳 𝒴 × β) :=
  open scoped Classical in
  (List.finRange P.leafCount).map fun i ↦
    (⟨Finset.univ.filter (· ∈ P.leafAlice i), Finset.univ.filter (· ∈ P.leafBob i)⟩,
      P.leafOutput i)

/-- A protocol of depth `d` produces at most `2 ^ d` leaf rectangles. -/
theorem length_protocolToRects_le {𝒳 𝒴 β : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (P : Protocol 𝒳 𝒴 β) :
    (protocolToRects P).length ≤ 2 ^ P.depth := by
  unfold protocolToRects
  rw [List.length_map, List.length_finRange]
  exact P.leafCount_le_two_pow_depth

/-- Counting leaf rectangles matching a predicate on `(x, y)` gives the indicator of `P.run x y`. -/
theorem count_protocolToRects_filter {𝒳 𝒴 β : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (P : Protocol 𝒳 𝒴 β) (Q : β → Bool) (x : 𝒳) (y : 𝒴) :
    ((protocolToRects P).filter fun ro ↦ decide (ro.1.Mem (x, y)) && Q ro.2).length =
      if Q (P.run x y) then 1 else 0 := by
  classical
  unfold protocolToRects
  rw [List.filter_map, List.length_map]
  have hpred : ∀ i : Fin P.leafCount,
      (fun ro : CombRect 𝒳 𝒴 × β ↦ decide (ro.1.Mem (x, y)) && Q ro.2)
        (⟨Finset.univ.filter (· ∈ P.leafAlice i), Finset.univ.filter (· ∈ P.leafBob i)⟩,
          P.leafOutput i) =
      (decide (P.leaf x y = i) && Q (P.leafOutput i)) := by
    intro i
    dsimp only
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, CombRect.mem_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Protocol.leaf_eq_iff.symm
  have hfilt :
      List.filter ((fun ro : CombRect 𝒳 𝒴 × β ↦ decide (ro.1.Mem (x, y)) && Q ro.2) ∘
        fun i : Fin P.leafCount ↦
          (⟨Finset.univ.filter (· ∈ P.leafAlice i), Finset.univ.filter (· ∈ P.leafBob i)⟩,
            P.leafOutput i))
        (List.finRange P.leafCount) =
      (List.finRange P.leafCount).filter fun i ↦ decide (P.leaf x y = i) && Q (P.leafOutput i) :=
    List.filter_congr fun i _ ↦ hpred i
  rw [hfilt]
  have hnodup : ((List.finRange P.leafCount).filter fun i ↦
      decide (P.leaf x y = i) && Q (P.leafOutput i)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [Protocol.run_eq_leafOutput_leaf]
  by_cases hQ : Q (P.leafOutput (P.leaf x y)) = true
  · have hset :
        ((List.finRange P.leafCount).filter fun i ↦
          decide (P.leaf x y = i) && Q (P.leafOutput i)).toFinset = {P.leaf x y} := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, hQ⟩
    rw [hset, Finset.card_singleton, ite_eq_left hQ]
  · have hset :
        ((List.finRange P.leafCount).filter fun i ↦
          decide (P.leaf x y = i) && Q (P.leafOutput i)).toFinset = ∅ := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hi⟩
      exact hQ hi
    rw [hset, Finset.card_empty, ite_eq_right hQ]

/-! ## 2. Combinatorial Rectangle Lower Bounds for `XOR-Missing-String` -/

private theorem exists_max_mem {α : Type*} (w : α → ℕ) :
    ∀ (S : Finset α), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, w x ≤ w m := by
  intro S
  classical
  refine Finset.induction_on S (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
  intro a s _ ih _
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨a, Finset.mem_insert_self a ∅, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx0
    · exact le_rfl
    · exact (Finset.notMem_empty x hx0).elim
  · obtain ⟨m, hm, hmax⟩ := ih hne
    by_cases ham : w m ≤ w a
    · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_rfl
      · exact le_trans (hmax x hxs) ham
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · omega
      · exact hmax x hxs

private noncomputable def sortDescAux {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (k : ℕ) (S : Finset α), S.card = k → List α
  | 0, _, _ => []
  | k + 1, S, hcard =>
      let hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let m := Classical.choose (exists_max_mem w S hne)
      let hm : m ∈ S := (Classical.choose_spec (exists_max_mem w S hne)).1
      m :: sortDescAux w k (S.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)

private theorem sortDescAux_spec {α : Type*} [DecidableEq α] (w : α → ℕ) :
    ∀ (k : ℕ) (S : Finset α) (hcard : S.card = k),
      (sortDescAux w k S hcard).length = k ∧
        (sortDescAux w k S hcard).Nodup ∧
        (∀ x : α, x ∈ sortDescAux w k S hcard ↔ x ∈ S) ∧
        (sortDescAux w k S hcard).Pairwise (fun u v ↦ w v ≤ w u)
  | 0, S, hcard => by
      have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hemp
      simp [sortDescAux]
  | k + 1, S, hcard => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let m := Classical.choose (exists_max_mem w S hne)
      have hspec := Classical.choose_spec (exists_max_mem w S hne)
      have hm : m ∈ S := hspec.1
      have hmax : ∀ x ∈ S, w x ≤ w m := hspec.2
      have hcard' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hm]; omega
      obtain ⟨hlen, hnodup, hmem, hpair⟩ := sortDescAux_spec w k (S.erase m) hcard'
      have heq : sortDescAux w (k + 1) S hcard = m :: sortDescAux w k (S.erase m) hcard' := rfl
      rw [heq]
      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h ↦ (Finset.notMem_erase m S) ((hmem m).mp h), hnodup⟩
      · intro x
        rw [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxS⟩)
          · exact hm
          · exact hxS
        · intro hxS
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨hxm, hxS⟩
      · rw [List.pairwise_cons]
        exact ⟨fun v hv ↦ hmax v (Finset.mem_of_mem_erase ((hmem v).mp hv)), hpair⟩

private theorem pairwise_getElem_le {α : Type*} {w : α → ℕ} {l : List α}
    (hp : l.Pairwise (fun u v ↦ w v ≤ w u)) :
    ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j → w l[j] ≤ w l[i] := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a tl ih =>
    rw [List.pairwise_cons] at hp
    rcases hp with ⟨ha, htl⟩
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j' =>
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ha (tl[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih htl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Occurrence sub-family `𝒳_u = {X ∈ X_set | ∃ i, X i = u}`. -/
def xorOccSubfamily {n m : ℕ} (X_set : Finset (Fin m → BitString n)) (u : BitString n) :
    Finset (Fin m → BitString n) :=
  X_set.filter fun X ↦ ∃ i : Fin m, X i = u

/-- **Sorted occurrence lower bound**: if `lx` lists all `2^n` strings in `BitString n` in
non-increasing order of `|𝒳_u|`, then for every `0`-based index `idx < 2^n`,
`|X_set| ≤ idx ^ m + (2 ^ n - idx) * |𝒳_{lx[idx]}|`. -/
theorem sorted_occ_lb {n m : ℕ} (X_set : Finset (Fin m → BitString n))
    (lx : List (BitString n)) (hlen : lx.length = 2 ^ n) (hnodup : lx.Nodup)
    (huniv : ∀ u : BitString n, u ∈ lx)
    (hsorted : lx.Pairwise fun u v ↦
      (xorOccSubfamily X_set v).card ≤ (xorOccSubfamily X_set u).card)
    (idx : Fin (2 ^ n)) :
    X_set.card ≤
      idx.val ^ m + (2 ^ n - idx.val) * (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card := by
  classical
  let Spref : Finset (BitString n) := (lx.take idx.val).toFinset
  let Ssuff : Finset (BitString n) := (lx.drop idx.val).toFinset
  have hSpref_card : Spref.card = idx.val := by
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take]
    omega
  have hSsuff_card : Ssuff.card = 2 ^ n - idx.val := by
    rw [List.toFinset_card_of_nodup hnodup.drop, List.length_drop, hlen]
  let Xpref := X_set.filter fun X ↦ ∀ j : Fin m, X j ∈ Spref
  let Xtail := X_set.filter fun X ↦ ¬∀ j : Fin m, X j ∈ Spref
  have hpart : X_set.card = Xpref.card + Xtail.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hpref_le : Xpref.card ≤ idx.val ^ m := by
    let emb : {X // X ∈ Xpref} → (Fin m → {u // u ∈ Spref}) :=
      fun X j ↦ ⟨X.1 j, (Finset.mem_filter.mp X.2).2 j⟩
    have hemb_inj : Function.Injective emb := by
      intro X₁ X₂ heq
      apply Subtype.ext
      funext j
      exact congrArg Subtype.val (congrFun heq j)
    calc
      Xpref.card = Fintype.card {X // X ∈ Xpref} := (Fintype.card_coe Xpref).symm
      _ ≤ Fintype.card (Fin m → {u // u ∈ Spref}) := Fintype.card_le_of_injective emb hemb_inj
      _ = Spref.card ^ m := by simp [Fintype.card_coe]
      _ = idx.val ^ m := by rw [hSpref_card]
  have htail_sub : Xtail ⊆ Ssuff.biUnion (xorOccSubfamily X_set) := by
    intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hX_in, hnot⟩
    push Not at hnot
    rcases hnot with ⟨j, hj⟩
    have hu_all : X j ∈ lx := huniv (X j)
    rw [← List.take_append_drop idx.val lx, List.mem_append] at hu_all
    rcases hu_all with htake | hdrop
    · exact absurd (List.mem_toFinset.mpr htake) hj
    · exact Finset.mem_biUnion.mpr ⟨X j, List.mem_toFinset.mpr hdrop,
        Finset.mem_filter.mpr ⟨hX_in, j, rfl⟩⟩
  have hdrop_le : ∀ u ∈ Ssuff,
      (xorOccSubfamily X_set u).card ≤
        (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card := by
    intro u hu
    rw [List.mem_toFinset] at hu
    obtain ⟨k, hk, hu_eq⟩ := List.getElem_of_mem hu
    have hk_lt : idx.val + k < lx.length := by
      have hk' := hk
      rw [List.length_drop] at hk'
      omega
    have hget : (lx.drop idx.val)[k]'hk = lx[idx.val + k]'hk_lt := by
      simp [List.getElem_drop]
    rw [← hu_eq, hget]
    exact pairwise_getElem_le hsorted (by omega) hk_lt (by omega)
  have htail_le :
      Xtail.card ≤
        (2 ^ n - idx.val) * (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card := by
    calc
      Xtail.card ≤ (Ssuff.biUnion (xorOccSubfamily X_set)).card := Finset.card_le_card htail_sub
      _ ≤ ∑ u ∈ Ssuff, (xorOccSubfamily X_set u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Ssuff, (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card :=
        Finset.sum_le_sum hdrop_le
      _ = Ssuff.card * (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card := by simp
      _ = (2 ^ n - idx.val) * (xorOccSubfamily X_set (lx[idx.val]'(by omega))).card := by
        rw [hSsuff_card]
  omega

private theorem rect_zero_subrect {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X_set Y_set : Finset (Fin m → BitString n))
    (hsize : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * (X_set.card * Y_set.card)) :
    ∃ u : BitString n,
      X_set.card * Y_set.card ≤
        2 ^ (2 * n + 2) * ((xorOccSubfamily X_set u).card * (xorOccSubfamily Y_set u).card) := by
  classical
  let A := X_set.card
  let B := Y_set.card
  have hcard_space : Fintype.card (Fin m → BitString n) = 2 ^ (n * m) := by
    simp [BitString, Nat.pow_mul]
  have hpow_nm : (2 ^ n) ^ m = 2 ^ (n * m) := (Nat.pow_mul 2 n m).symm
  have hA_ub : A ≤ 2 ^ (n * m) := by
    calc
      A ≤ (Finset.univ : Finset (Fin m → BitString n)).card := Finset.card_le_univ _
      _ = 2 ^ (n * m) := by rw [Finset.card_univ, hcard_space]
  have hex_i : ∃ i : ℕ, 1 ≤ i ∧ A < 2 * i ^ m := by
    refine ⟨2 ^ n, Nat.one_le_pow n 2 (by decide), ?_⟩
    rw [hpow_nm]
    have hpos : 0 < 2 ^ (n * m) := Nat.pos_of_ne_zero (by positivity)
    omega
  let iStar : ℕ := Nat.find hex_i
  have hi_spec : 1 ≤ iStar ∧ A < 2 * iStar ^ m := Nat.find_spec hex_i
  have hi_le : iStar ≤ 2 ^ n := by
    refine Nat.find_min' hex_i ⟨Nat.one_le_pow n 2 (by decide), ?_⟩
    rw [hpow_nm]
    have hpos : 0 < 2 ^ (n * m) := Nat.pos_of_ne_zero (by positivity)
    omega
  have hi_prev : 2 * (iStar - 1) ^ m ≤ A := by
    by_cases hi1 : iStar = 1
    · rw [hi1, Nat.sub_self, Nat.zero_pow (by omega : 0 < m), Nat.mul_zero]
      exact Nat.zero_le A
    · have hlt : iStar - 1 < iStar := by omega
      have hmin := Nat.find_min hex_i hlt
      push Not at hmin
      exact hmin (by omega)
  have hB_lb : 2 * (2 ^ n - iStar) ^ m ≤ B := by
    by_contra hB_lt
    push Not at hB_lt
    have hAB_lt : A * B < 4 * (iStar * (2 ^ n - iStar)) ^ m := by
      calc
        A * B < (2 * iStar ^ m) * (2 * (2 ^ n - iStar) ^ m) :=
          Nat.mul_lt_mul_of_lt_of_lt hi_spec.2 hB_lt
        _ = 4 * (iStar ^ m * (2 ^ n - iStar) ^ m) := by ring
        _ = 4 * (iStar * (2 ^ n - iStar)) ^ m := by rw [Nat.mul_pow]
    let n' := n - 1
    have hn_eq : n = n' + 1 := (Nat.sub_add_cancel hn).symm
    let H := 2 ^ n'
    have h2n : 2 ^ n = 2 * H := by rw [hn_eq, Nat.pow_succ]; ring
    have hamgm : iStar * (2 ^ n - iStar) ≤ H ^ 2 := by
      rw [h2n]
      have hi2H : iStar ≤ 2 * H := by rw [← h2n]; exact hi_le
      zify [hi2H]
      nlinarith [sq_nonneg ((iStar : ℤ) - H)]
    have hprod_bound : 2 * (iStar * (2 ^ n - iStar)) ≤ 2 ^ (2 * n) := by
      have h4H : 4 * H ^ 2 = 2 ^ (2 * n) := by
        rw [show 2 * n = 2 * n' + 2 by omega, Nat.pow_add]
        dsimp [H]
        rw [← Nat.pow_mul]
        ring
      omega
    have hpow_le : (2 * (iStar * (2 ^ n - iStar))) ^ m ≤ 2 ^ (2 * n * m) := by
      calc
        (2 * (iStar * (2 ^ n - iStar))) ^ m ≤ (2 ^ (2 * n)) ^ m :=
          Nat.pow_le_pow_left hprod_bound m
        _ = 2 ^ (2 * n * m) := (Nat.pow_mul 2 (2 * n) m).symm
    have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    have hmul_lt : 2 ^ m * (A * B) < 4 * 2 ^ (2 * n * m) := by
      calc
        2 ^ m * (A * B) < 2 ^ m * (4 * (iStar * (2 ^ n - iStar)) ^ m) :=
          Nat.mul_lt_mul_of_pos_left hAB_lt h2m_pos
        _ = 4 * (2 ^ m * (iStar * (2 ^ n - iStar)) ^ m) := by ring
        _ = 4 * (2 * (iStar * (2 ^ n - iStar))) ^ m := by rw [← Nat.mul_pow]
        _ ≤ 4 * 2 ^ (2 * n * m) := Nat.mul_le_mul_left 4 hpow_le
    dsimp [A, B] at hmul_lt
    omega
  have huniv_card : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by
    simp [BitString]
  let lx := sortDescAux (fun u ↦ (xorOccSubfamily X_set u).card) (2 ^ n) Finset.univ huniv_card
  let ly := sortDescAux (fun u ↦ (xorOccSubfamily Y_set u).card) (2 ^ n) Finset.univ huniv_card
  obtain ⟨hlx_len0, hlx_nodup, hlx_mem, hlx_pair⟩ :=
    sortDescAux_spec (fun u ↦ (xorOccSubfamily X_set u).card) (2 ^ n) Finset.univ huniv_card
  obtain ⟨hly_len0, hly_nodup, hly_mem, hly_pair⟩ :=
    sortDescAux_spec (fun u ↦ (xorOccSubfamily Y_set u).card) (2 ^ n) Finset.univ huniv_card
  have hlx_len : lx.length = 2 ^ n := hlx_len0
  have hly_len : ly.length = 2 ^ n := hly_len0
  let Px : Finset (BitString n) := (lx.take iStar).toFinset
  let Py : Finset (BitString n) := (ly.take (2 ^ n - iStar + 1)).toFinset
  have hPx_card : Px.card = iStar := by
    rw [List.toFinset_card_of_nodup hlx_nodup.take, List.length_take]
    omega
  have hPy_card : Py.card = 2 ^ n - iStar + 1 := by
    rw [List.toFinset_card_of_nodup hly_nodup.take, List.length_take]
    omega
  have hinter_ne : (Px ∩ Py).Nonempty := by
    apply Finset.card_pos.mp
    have hunion_le : (Px ∪ Py).card ≤ 2 ^ n := by
      calc
        (Px ∪ Py).card ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ _
        _ = 2 ^ n := huniv_card
    have hadd := Finset.card_union_add_card_inter Px Py
    omega
  rcases hinter_ne with ⟨u, hu⟩
  rcases Finset.mem_inter.mp hu with ⟨huPx, huPy⟩
  rw [List.mem_toFinset] at huPx huPy
  obtain ⟨kx, hkx, hu_eq_x⟩ := List.getElem_of_mem huPx
  obtain ⟨ky, hky, hu_eq_y⟩ := List.getElem_of_mem huPy
  have hkx_lt : kx < iStar := by
    have hkx' := hkx
    rw [List.length_take] at hkx'
    exact lt_of_lt_of_le hkx' (Nat.min_le_left _ _)
  have hky_lt : ky < 2 ^ n - iStar + 1 := by
    have hky' := hky
    rw [List.length_take] at hky'
    exact lt_of_lt_of_le hky' (Nat.min_le_left _ _)
  have hkx_len : kx < lx.length := by omega
  have hky_len : ky < ly.length := by omega
  let idxX : Fin (2 ^ n) := ⟨iStar - 1, by omega⟩
  let idxY : Fin (2 ^ n) := ⟨2 ^ n - iStar, by omega⟩
  have hidxX_len : idxX.val < lx.length := by dsimp [idxX]; omega
  have hidxY_len : idxY.val < ly.length := by dsimp [idxY]; omega
  have hux_get : lx[kx]'hkx_len = u := by
    have htake_get : (lx.take iStar)[kx]'hkx = lx[kx]'hkx_len := by simp [List.getElem_take]
    exact htake_get.symm.trans hu_eq_x
  have huy_get : ly[ky]'hky_len = u := by
    have htake_get : (ly.take (2 ^ n - iStar + 1))[ky]'hky = ly[ky]'hky_len := by
      simp [List.getElem_take]
    exact htake_get.symm.trans hu_eq_y
  have hcx_ge :
      (xorOccSubfamily X_set (lx[idxX.val]'hidxX_len)).card ≤ (xorOccSubfamily X_set u).card := by
    rw [← hux_get]
    exact pairwise_getElem_le hlx_pair hkx_len hidxX_len (by dsimp [idxX]; omega)
  have hcy_ge :
      (xorOccSubfamily Y_set (ly[idxY.val]'hidxY_len)).card ≤ (xorOccSubfamily Y_set u).card := by
    rw [← huy_get]
    exact pairwise_getElem_le hly_pair hky_len hidxY_len (by dsimp [idxY]; omega)
  have hclaimX := sorted_occ_lb X_set lx hlx_len hlx_nodup
    (fun v ↦ (hlx_mem v).mpr (Finset.mem_univ v)) hlx_pair idxX
  have hclaimY := sorted_occ_lb Y_set ly hly_len hly_nodup
    (fun v ↦ (hly_mem v).mpr (Finset.mem_univ v)) hly_pair idxY
  have hA_le_cx : A ≤ 2 * 2 ^ n * (xorOccSubfamily X_set u).card := by
    have h1 : (2 ^ n - idxX.val) * (xorOccSubfamily X_set (lx[idxX.val]'hidxX_len)).card ≤
        2 ^ n * (xorOccSubfamily X_set u).card :=
      Nat.mul_le_mul (by omega) hcx_ge
    have hi_prev' : 2 * (iStar - 1) ^ m ≤ X_set.card := hi_prev
    have hmul2 : 2 * 2 ^ n * (xorOccSubfamily X_set u).card =
        2 * (2 ^ n * (xorOccSubfamily X_set u).card) := by ring
    change X_set.card ≤ _ at hclaimX ⊢
    dsimp only [idxX] at hclaimX h1
    omega
  have hB_le_cy : B ≤ 2 * 2 ^ n * (xorOccSubfamily Y_set u).card := by
    have h1 : (2 ^ n - idxY.val) * (xorOccSubfamily Y_set (ly[idxY.val]'hidxY_len)).card ≤
        2 ^ n * (xorOccSubfamily Y_set u).card :=
      Nat.mul_le_mul (by omega) hcy_ge
    have hB_lb' : 2 * (2 ^ n - iStar) ^ m ≤ Y_set.card := hB_lb
    have hmul2 : 2 * 2 ^ n * (xorOccSubfamily Y_set u).card =
        2 * (2 ^ n * (xorOccSubfamily Y_set u).card) := by ring
    change Y_set.card ≤ _ at hclaimY ⊢
    dsimp only [idxY] at hclaimY h1
    omega
  refine ⟨u, ?_⟩
  calc
    A * B ≤ (2 * 2 ^ n * (xorOccSubfamily X_set u).card) *
              (2 * 2 ^ n * (xorOccSubfamily Y_set u).card) :=
      Nat.mul_le_mul hA_le_cx hB_le_cy
    _ = (4 * (2 ^ n * 2 ^ n)) *
          ((xorOccSubfamily X_set u).card * (xorOccSubfamily Y_set u).card) := by ring
    _ = 2 ^ (2 * n + 2) *
          ((xorOccSubfamily X_set u).card * (xorOccSubfamily Y_set u).card) := by
      congr 1
      rw [← Nat.pow_add, show n + n = 2 * n by omega, Nat.pow_add]
      ring

/-- **Single-candidate rectangle lower bound**: for `1 ≤ n`, `1 ≤ m`, any rectangle
`X_set × Y_set` of density at least `4 * 2^{-m}` (`4 * 2^{2nm} ≤ 2^m * |X_set| * |Y_set|`),
and any candidate string `s : BitString n`, there is a subrectangle `X' × Y' ⊆ X_set × Y_set`
of relative density `≥ 2^{-(2n + 2)}` on which `s` is never a solution to
`XOR-Missing-String(n, m)`. -/
theorem xorMissingString_rect_nonSolution_subrect {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X_set Y_set : Finset (Fin m → BitString n))
    (hsize : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * (X_set.card * Y_set.card))
    (s : BitString n) :
    ∃ X' ⊆ X_set, ∃ Y' ⊆ Y_set,
      X_set.card * Y_set.card ≤ 2 ^ (2 * n + 2) * (X'.card * Y'.card) ∧
        ∀ X ∈ X', ∀ Y ∈ Y', ¬XorMissingStringSol n m X Y s := by
  classical
  let shift : (Fin m → BitString n) → (Fin m → BitString n) :=
    fun X i ↦ bitXor (X i) s
  have hshift_inv : ∀ X : Fin m → BitString n, shift (shift X) = X := by
    intro X
    funext i
    dsimp [shift]
    rw [bitXor_comm, bitXor_comm (X i), bitXor_cancel_left]
  have hshift_inj : Function.Injective shift := Function.Involutive.injective hshift_inv
  let X_sh := X_set.image shift
  have hX_sh_card : X_sh.card = X_set.card := Finset.card_image_of_injective _ hshift_inj
  have hsize_sh : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * (X_sh.card * Y_set.card) := by
    rwa [hX_sh_card]
  obtain ⟨u, hu_size⟩ := rect_zero_subrect hn hm X_sh Y_set hsize_sh
  let X' := (xorOccSubfamily X_sh u).image shift
  let Y' := xorOccSubfamily Y_set u
  refine ⟨X', ?_, Y', Finset.filter_subset _ _, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨Z, hZ, rfl⟩
    have hZ_in : Z ∈ X_sh := (Finset.mem_filter.mp hZ).1
    rcases Finset.mem_image.mp hZ_in with ⟨W, hW, rfl⟩
    rwa [hshift_inv]
  · rw [Finset.card_image_of_injective _ hshift_inj]
    rwa [← hX_sh_card]
  · intro X hX Y hY hsol
    rcases Finset.mem_image.mp hX with ⟨Z, hZ, rfl⟩
    rcases (Finset.mem_filter.mp hZ).2 with ⟨i, hi⟩
    rcases (Finset.mem_filter.mp hY).2 with ⟨j, hj⟩
    apply (xorMissingStringSol_iff.mp hsol) i j
    dsimp [shift]
    rw [hi, hj]
    funext k
    simp only [bitXor_apply]
    cases u k <;> cases s k <;> rfl

/-- **Auxiliary-input rectangle lower bound (exact fiber form)**: for any finite
auxiliary input types `AuxX, AuxY`, any rectangle `R_A × R_B ⊆ ((Fin m → BitString n) × AuxX) ×
((Fin m → BitString n) × AuxY)`, and any candidate string `s : BitString n`, the non-solution
count `bad = {(p, q) ∈ R_A × R_B | ¬XorMissingStringSol n m p.1 q.1 s}` satisfies
`2 ^ m * (|R_A| * |R_B|) ≤ 4 * |AuxX| * |AuxY| * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * |bad|`.
-/
theorem xorMissingString_rect_nonSolution_aux {n m : ℕ} {AuxX AuxY : Type*}
    [Fintype AuxX] [Fintype AuxY] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (R_A : Finset ((Fin m → BitString n) × AuxX))
    (R_B : Finset ((Fin m → BitString n) × AuxY))
    (s : BitString n) :
    let bad := (R_A ×ˢ R_B).filter fun pq ↦ ¬XorMissingStringSol n m pq.1.1 pq.2.1 s
    2 ^ m * (R_A.card * R_B.card) ≤
      4 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) +
        2 ^ m * 2 ^ (2 * n + 2) * bad.card := by
  classical
  let fiberA (ax : AuxX) : Finset (Fin m → BitString n) :=
    (R_A.filter fun p ↦ p.2 = ax).image Prod.fst
  let fiberB (ay : AuxY) : Finset (Fin m → BitString n) :=
    (R_B.filter fun q ↦ q.2 = ay).image Prod.fst
  have hfiberA_card : ∀ ax : AuxX, (fiberA ax).card = (R_A.filter fun p ↦ p.2 = ax).card := by
    intro ax
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    have hp2 : p.2 = ax := (Finset.mem_filter.mp hp).2
    have hq2 : q.2 = ax := (Finset.mem_filter.mp hq).2
    exact Prod.ext heq (hp2.trans hq2.symm)
  have hfiberB_card : ∀ ay : AuxY, (fiberB ay).card = (R_B.filter fun q ↦ q.2 = ay).card := by
    intro ay
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    have hp2 : p.2 = ay := (Finset.mem_filter.mp hp).2
    have hq2 : q.2 = ay := (Finset.mem_filter.mp hq).2
    exact Prod.ext heq (hp2.trans hq2.symm)
  have hsumA : ∑ ax : AuxX, (fiberA ax).card = R_A.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_A) (t := Finset.univ)
      (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    rw [hfiberA_card, Finset.card_eq_sum_ones]
  have hsumB : ∑ ay : AuxY, (fiberB ay).card = R_B.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_B) (t := Finset.univ)
      (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ay _ ↦ ?_
    rw [hfiberB_card, Finset.card_eq_sum_ones]
  let bad := (R_A ×ˢ R_B).filter fun pq ↦ ¬XorMissingStringSol n m pq.1.1 pq.2.1 s
  let badFiber (ax : AuxX) (ay : AuxY) :
      Finset ((Fin m → BitString n) × (Fin m → BitString n)) :=
    (fiberA ax ×ˢ fiberB ay).filter fun xy ↦ ¬XorMissingStringSol n m xy.1 xy.2 s
  have hbad_sum : ∑ ax : AuxX, ∑ ay : AuxY, (badFiber ax ay).card = bad.card := by
    have hfib : ∑ a : AuxX × AuxY, (bad.filter fun pq ↦ (pq.1.2, pq.2.2) = a).card = bad.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := bad) (t := Finset.univ)
        (g := fun pq ↦ (pq.1.2, pq.2.2)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_eq_sum_ones]
    rw [← Fintype.sum_prod_type', ← hfib]
    refine Finset.sum_congr rfl fun ⟨ax, ay⟩ _ ↦ ?_
    refine Finset.card_bij (fun xy _ ↦ ((xy.1, ax), (xy.2, ay))) ?_ ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hprod, hnsol⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, hp1⟩
      rcases Finset.mem_image.mp hy with ⟨q, hq, hq1⟩
      rcases Finset.mem_filter.mp hp with ⟨hpA, hp2⟩
      rcases Finset.mem_filter.mp hq with ⟨hqB, hq2⟩
      have hp_eq : p = (xy.1, ax) := Prod.ext hp1 hp2
      have hq_eq : q = (xy.2, ay) := Prod.ext hq1 hq2
      rw [hp_eq] at hpA
      rw [hq_eq] at hqB
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpA, hqB⟩, hnsol⟩,
        rfl⟩
    · intro xy₁ _ xy₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.2.1
    · intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hbad_pq, haux⟩
      rcases Finset.mem_filter.mp hbad_pq with ⟨hprod, hnsol⟩
      rcases Finset.mem_product.mp hprod with ⟨hpA, hqB⟩
      rcases Prod.mk.inj haux with ⟨hp2, hq2⟩
      refine ⟨(pq.1.1, pq.2.1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hnsol⟩
        · exact Finset.mem_image.mpr ⟨pq.1, Finset.mem_filter.mpr ⟨hpA, hp2⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨pq.2, Finset.mem_filter.mpr ⟨hqB, hq2⟩, rfl⟩
      · exact Prod.ext (Prod.ext rfl hp2.symm) (Prod.ext rfl hq2.symm)
  have hper_fiber : ∀ (ax : AuxX) (ay : AuxY),
      2 ^ m * ((fiberA ax).card * (fiberB ay).card) ≤
        4 * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * (badFiber ax ay).card := by
    intro ax ay
    by_cases hlarge : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * ((fiberA ax).card * (fiberB ay).card)
    · obtain ⟨X', hX', Y', hY', hcard, hnsol⟩ :=
        xorMissingString_rect_nonSolution_subrect hn hm (fiberA ax) (fiberB ay) hlarge s
      have hsub : X' ×ˢ Y' ⊆ badFiber ax ay := by
        intro ⟨X, Y⟩ hXY
        rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX' hX, hY' hY⟩, hnsol X hX Y hY⟩
      have hle : X'.card * Y'.card ≤ (badFiber ax ay).card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub
      have hmul : 2 ^ m * ((fiberA ax).card * (fiberB ay).card) ≤
          2 ^ m * 2 ^ (2 * n + 2) * (badFiber ax ay).card := by
        calc
          2 ^ m * ((fiberA ax).card * (fiberB ay).card)
            ≤ 2 ^ m * (2 ^ (2 * n + 2) * (badFiber ax ay).card) :=
              Nat.mul_le_mul_left (2 ^ m) (le_trans hcard (Nat.mul_le_mul_left _ hle))
          _ = 2 ^ m * 2 ^ (2 * n + 2) * (badFiber ax ay).card := by ring
      exact le_trans hmul (Nat.le_add_left _ _)
    · omega
  have hprod_sum :
      ∑ ax : AuxX, ∑ ay : AuxY, ((fiberA ax).card * (fiberB ay).card) = R_A.card * R_B.card := by
    rw [← hsumA, ← hsumB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    rw [Finset.mul_sum]
  calc
    2 ^ m * (R_A.card * R_B.card)
      = ∑ ax : AuxX, ∑ ay : AuxY, 2 ^ m * ((fiberA ax).card * (fiberB ay).card) := by
          rw [← hprod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ax _ ↦ ?_
          rw [Finset.mul_sum]
    _ ≤ ∑ ax : AuxX, ∑ ay : AuxY,
          (4 * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * (badFiber ax ay).card) :=
        Finset.sum_le_sum fun ax _ ↦ Finset.sum_le_sum fun ay _ ↦ hper_fiber ax ay
    _ = (∑ _ax : AuxX, ∑ _ay : AuxY, 4 * 2 ^ (2 * n * m)) +
          2 ^ m * 2 ^ (2 * n + 2) * ∑ ax : AuxX, ∑ ay : AuxY, (badFiber ax ay).card := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 4 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) +
          2 ^ m * 2 ^ (2 * n + 2) * bad.card := by
        rw [hbad_sum]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

/-- **Auxiliary-input rectangle lower bound (density form)**: if `R_A × R_B` has density at
least `8 * 2^{-m}` (`8 * |AuxX| * |AuxY| * 2^{2nm} ≤ 2^m * |R_A| * |R_B|`), then `s` fails on at
least a `2^{-(2n + 3)}` fraction of `R_A × R_B`. -/
theorem xorMissingString_rect_nonSolution_aux_density {n m : ℕ} {AuxX AuxY : Type*}
    [Fintype AuxX] [Fintype AuxY] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (R_A : Finset ((Fin m → BitString n) × AuxX))
    (R_B : Finset ((Fin m → BitString n) × AuxY))
    (hsize : 8 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) ≤
      2 ^ m * (R_A.card * R_B.card))
    (s : BitString n) :
    let bad := (R_A ×ˢ R_B).filter fun pq ↦ ¬XorMissingStringSol n m pq.1.1 pq.2.1 s
    R_A.card * R_B.card ≤ 2 ^ (2 * n + 3) * bad.card := by
  have htr := xorMissingString_rect_nonSolution_aux hn hm R_A R_B s
  set bad := (R_A ×ˢ R_B).filter fun pq ↦ ¬XorMissingStringSol n m pq.1.1 pq.2.1 s
  have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have h1 : 2 ^ m * (R_A.card * R_B.card) ≤ 2 ^ m * (2 ^ (2 * n + 3) * bad.card) := by
    have hpow : 2 ^ (2 * n + 3) = 2 * 2 ^ (2 * n + 2) := by
      rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.pow_succ]
      ring
    rw [hpow]
    linarith
  exact Nat.le_of_mul_le_mul_left h1 h2m_pos

/-- **Auxiliary-input rectangle lower bound (single subrectangle)**: if `R_A × R_B`
has density at least `8 * 2^{-m}`, there is a single string `u : BitString n` such that filtering
Alice's side to tuples containing `u ⊕ s` and Bob's side to tuples containing `u` yields a
subrectangle of relative density `≥ 2^{-(3n + 3)}` on which `s` is never a solution. Crucially,
the filtering predicate depends only on the `Fin m → BitString n` coordinates (preserving product
structure on `AuxX, AuxY`). -/
theorem xorMissingString_rect_nonSolution_aux_subrect {n m : ℕ} {AuxX AuxY : Type*}
    [Fintype AuxX] [Fintype AuxY] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (R_A : Finset ((Fin m → BitString n) × AuxX))
    (R_B : Finset ((Fin m → BitString n) × AuxY))
    (hsize : 8 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) ≤
      2 ^ m * (R_A.card * R_B.card))
    (s : BitString n) :
    open scoped Classical in
    ∃ u : BitString n,
      let R_A' := R_A.filter fun p ↦ ∃ i : Fin m, p.1 i = bitXor u s
      let R_B' := R_B.filter fun q ↦ ∃ j : Fin m, q.1 j = u
      R_A.card * R_B.card ≤ 2 ^ (3 * n + 3) * (R_A'.card * R_B'.card) ∧
        ∀ p ∈ R_A', ∀ q ∈ R_B', ¬XorMissingStringSol n m p.1 q.1 s := by
  classical
  let shift : (Fin m → BitString n) → (Fin m → BitString n) :=
    fun X i ↦ bitXor (X i) s
  have hshift_inv : ∀ X : Fin m → BitString n, shift (shift X) = X := by
    intro X
    funext i
    dsimp [shift]
    rw [bitXor_comm, bitXor_comm (X i), bitXor_cancel_left]
  have hshift_inj : Function.Injective shift := Function.Involutive.injective hshift_inv
  let fiberA (ax : AuxX) : Finset (Fin m → BitString n) :=
    (R_A.filter fun p ↦ p.2 = ax).image Prod.fst
  let fiberB (ay : AuxY) : Finset (Fin m → BitString n) :=
    (R_B.filter fun q ↦ q.2 = ay).image Prod.fst
  let R_A' (u : BitString n) : Finset ((Fin m → BitString n) × AuxX) :=
    R_A.filter fun p ↦ ∃ i : Fin m, p.1 i = bitXor u s
  let R_B' (u : BitString n) : Finset ((Fin m → BitString n) × AuxY) :=
    R_B.filter fun q ↦ ∃ j : Fin m, q.1 j = u
  let fA (ax : AuxX) (u : BitString n) : Finset (Fin m → BitString n) :=
    (fiberA ax).filter fun X ↦ ∃ i : Fin m, X i = bitXor u s
  let fB (ay : AuxY) (u : BitString n) : Finset (Fin m → BitString n) :=
    xorOccSubfamily (fiberB ay) u
  have hsumA : ∑ ax : AuxX, (fiberA ax).card = R_A.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_A) (t := Finset.univ)
      (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hsumB : ∑ ay : AuxY, (fiberB ay).card = R_B.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_B) (t := Finset.univ)
      (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ay _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hsumA' : ∀ u : BitString n, ∑ ax : AuxX, (fA ax u).card = (R_A' u).card := by
    intro u
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_A' u)
      (t := Finset.univ) (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun X _ ↦ (X, ax)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXfib, hex⟩
      rcases Finset.mem_image.mp hXfib with ⟨p, hp, hp1⟩
      rcases Finset.mem_filter.mp hp with ⟨hpA, hp2⟩
      have hp_eq : p = (X, ax) := Prod.ext hp1 hp2
      rw [hp_eq] at hpA
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpA, hex⟩, rfl⟩
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA', hp2⟩
      rcases Finset.mem_filter.mp hpA' with ⟨hpA, hex⟩
      refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpA, hp2⟩, rfl⟩, hex⟩, Prod.ext rfl hp2.symm⟩
  have hsumB' : ∀ u : BitString n, ∑ ay : AuxY, (fB ay u).card = (R_B' u).card := by
    intro u
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R_B' u)
      (t := Finset.univ) (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ay _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun Y _ ↦ (Y, ay)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
    · intro Y hY
      rcases Finset.mem_filter.mp hY with ⟨hYfib, hex⟩
      rcases Finset.mem_image.mp hYfib with ⟨q, hq, hq1⟩
      rcases Finset.mem_filter.mp hq with ⟨hqB, hq2⟩
      have hq_eq : q = (Y, ay) := Prod.ext hq1 hq2
      rw [hq_eq] at hqB
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqB, hex⟩, rfl⟩
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqB', hq2⟩
      rcases Finset.mem_filter.mp hqB' with ⟨hqB, hex⟩
      refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hqB, hq2⟩, rfl⟩, hex⟩, Prod.ext rfl hq2.symm⟩
  have hper_fiber : ∀ (ax : AuxX) (ay : AuxY),
      2 ^ m * ((fiberA ax).card * (fiberB ay).card) ≤
        4 * 2 ^ (2 * n * m) +
          2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (fA ax u).card * (fB ay u).card := by
    intro ax ay
    by_cases hlarge : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * ((fiberA ax).card * (fiberB ay).card)
    · let X_sh := (fiberA ax).image shift
      have hX_sh_card : X_sh.card = (fiberA ax).card :=
        Finset.card_image_of_injective _ hshift_inj
      obtain ⟨uStar, huStar⟩ := rect_zero_subrect hn hm X_sh (fiberB ay) (by rwa [hX_sh_card])
      have hfA_card : (xorOccSubfamily X_sh uStar).card = (fA ax uStar).card := by
        refine Finset.card_bij (fun Z _ ↦ shift Z) ?_
          (fun _ _ _ _ h ↦ hshift_inj h) ?_
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZsh, ⟨i, hi⟩⟩
          rcases Finset.mem_image.mp hZsh with ⟨X, hX, rfl⟩
          rw [hshift_inv]
          refine Finset.mem_filter.mpr ⟨hX, ⟨i, ?_⟩⟩
          have : bitXor (X i) s = uStar := hi
          have h1 := congrArg (fun b ↦ bitXor b s) this
          rw [bitXor_comm (bitXor (X i) s), bitXor_comm (X i), bitXor_cancel_left] at h1
          exact h1
        · intro X hX
          rcases Finset.mem_filter.mp hX with ⟨hXfib, ⟨i, hi⟩⟩
          refine ⟨shift X, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨X, hXfib, rfl⟩, ⟨i, ?_⟩⟩,
            hshift_inv X⟩
          change bitXor (X i) s = uStar
          rw [hi, bitXor_comm uStar s, bitXor_comm s uStar, bitXor_comm (bitXor uStar s),
            bitXor_comm uStar, bitXor_cancel_left]
      rw [hX_sh_card, hfA_card] at huStar
      have hle_sum : (fA ax uStar).card * (fB ay uStar).card ≤
          ∑ u : BitString n, (fA ax u).card * (fB ay u).card :=
        Finset.single_le_sum (f := fun u : BitString n ↦ (fA ax u).card * (fB ay u).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ uStar)
      have hmul : 2 ^ m * ((fiberA ax).card * (fiberB ay).card) ≤
          2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (fA ax u).card * (fB ay u).card := by
        calc
          2 ^ m * ((fiberA ax).card * (fiberB ay).card)
            ≤ 2 ^ m * (2 ^ (2 * n + 2) * ((fA ax uStar).card * (fB ay uStar).card)) :=
              Nat.mul_le_mul_left _ huStar
          _ ≤ 2 ^ m * (2 ^ (2 * n + 2) * ∑ u : BitString n, (fA ax u).card * (fB ay u).card) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle_sum)
          _ = 2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (fA ax u).card * (fB ay u).card := by
              ring
      exact le_trans hmul (Nat.le_add_left _ _)
    · omega
  have hprod_sum :
      ∑ ax : AuxX, ∑ ay : AuxY, ((fiberA ax).card * (fiberB ay).card) = R_A.card * R_B.card := by
    rw [← hsumA, ← hsumB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ax _ ↦ ?_
    rw [Finset.mul_sum]
  have hprod_sum' :
      ∑ ax : AuxX, ∑ ay : AuxY, (∑ u : BitString n, (fA ax u).card * (fB ay u).card) =
        ∑ u : BitString n, (R_A' u).card * (R_B' u).card := by
    calc
      ∑ ax : AuxX, ∑ ay : AuxY, ∑ u : BitString n, (fA ax u).card * (fB ay u).card
        = ∑ ax : AuxX, ∑ u : BitString n, ∑ ay : AuxY, (fA ax u).card * (fB ay u).card :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : BitString n, ∑ ax : AuxX, ∑ ay : AuxY, (fA ax u).card * (fB ay u).card :=
          Finset.sum_comm
      _ = ∑ u : BitString n, (R_A' u).card * (R_B' u).card := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← hsumA' u, ← hsumB' u, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ax _ ↦ ?_
          rw [Finset.mul_sum]
  have htotal :
      2 ^ m * (R_A.card * R_B.card) ≤
        4 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) +
          2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (R_A' u).card * (R_B' u).card := by
    calc
      2 ^ m * (R_A.card * R_B.card)
        = ∑ ax : AuxX, ∑ ay : AuxY, 2 ^ m * ((fiberA ax).card * (fiberB ay).card) := by
            rw [← hprod_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ax _ ↦ ?_
            rw [Finset.mul_sum]
      _ ≤ ∑ ax : AuxX, ∑ ay : AuxY,
            (4 * 2 ^ (2 * n * m) +
              2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (fA ax u).card * (fB ay u).card) :=
          Finset.sum_le_sum fun ax _ ↦ Finset.sum_le_sum fun ay _ ↦ hper_fiber ax ay
      _ = (∑ _ax : AuxX, ∑ _ay : AuxY, 4 * 2 ^ (2 * n * m)) +
            2 ^ m * 2 ^ (2 * n + 2) *
              ∑ ax : AuxX, ∑ ay : AuxY, ∑ u : BitString n, (fA ax u).card * (fB ay u).card := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * (Fintype.card AuxX * Fintype.card AuxY) * 2 ^ (2 * n * m) +
            2 ^ m * 2 ^ (2 * n + 2) * ∑ u : BitString n, (R_A' u).card * (R_B' u).card := by
          rw [hprod_sum']
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have hsum_lb : R_A.card * R_B.card ≤
      2 ^ (2 * n + 3) * ∑ u : BitString n, (R_A' u).card * (R_B' u).card := by
    have h1 : 2 ^ m * (R_A.card * R_B.card) ≤
        2 ^ m * (2 ^ (2 * n + 3) * ∑ u : BitString n, (R_A' u).card * (R_B' u).card) := by
      have hpow : 2 ^ (2 * n + 3) = 2 * 2 ^ (2 * n + 2) := by
        rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.pow_succ]; ring
      rw [hpow]; linarith
    exact Nat.le_of_mul_le_mul_left h1 h2m_pos
  have hne_u : (Finset.univ : Finset (BitString n)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨u, _, hu_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (BitString n))
      (fun u ↦ (R_A' u).card * (R_B' u).card) hne_u
  have hsum_le_max : ∑ v : BitString n, (R_A' v).card * (R_B' v).card ≤
      2 ^ n * ((R_A' u).card * (R_B' u).card) := by
    calc
      ∑ v : BitString n, (R_A' v).card * (R_B' v).card
        ≤ ∑ _v : BitString n, (R_A' u).card * (R_B' u).card :=
          Finset.sum_le_sum fun v _ ↦ hu_max v (Finset.mem_univ _)
      _ = 2 ^ n * ((R_A' u).card * (R_B' u).card) := by
          simp [BitString]
  refine ⟨u, ?_, ?_⟩
  · calc
      R_A.card * R_B.card
        ≤ 2 ^ (2 * n + 3) * (2 ^ n * ((R_A' u).card * (R_B' u).card)) :=
          le_trans hsum_lb (Nat.mul_le_mul_left _ hsum_le_max)
      _ = 2 ^ (3 * n + 3) * ((R_A' u).card * (R_B' u).card) := by
          rw [← mul_assoc, ← Nat.pow_add]
          congr 2
          omega
  · intro p hp q hq hsol
    rcases (Finset.mem_filter.mp hp).2 with ⟨i, hi⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨j, hj⟩
    apply (xorMissingStringSol_iff.mp hsol) i j
    rw [hi, hj]
    funext k
    simp only [bitXor_apply]
    cases u k <;> cases s k <;> rfl

/-- **Multi-candidate rectangle lower bound**: iterating the single-candidate bound over `cands` of
`k` candidate strings produces a subrectangle of density `≥ 2^{-(2n + 2) * |cands|}` on which every
string in `cands` fails `XOR-Missing-String(n, m)`. -/
theorem xorMissingString_rect_list_nonSolution {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (cands : List (BitString n))
    (X_set Y_set : Finset (Fin m → BitString n))
    (hsize : 4 * 2 ^ (2 * n * m + (2 * n + 2) * cands.length) ≤
      2 ^ m * (X_set.card * Y_set.card)) :
    ∃ X' ⊆ X_set, ∃ Y' ⊆ Y_set,
      X_set.card * Y_set.card ≤ 2 ^ ((2 * n + 2) * cands.length) * (X'.card * Y'.card) ∧
        ∀ s ∈ cands, ∀ X ∈ X', ∀ Y ∈ Y', ¬XorMissingStringSol n m X Y s := by
  induction cands generalizing X_set Y_set with
  | nil =>
    exact ⟨X_set, Finset.Subset.refl _, Y_set, Finset.Subset.refl _, by simp,
      fun _ hs ↦ (List.not_mem_nil hs).elim⟩
  | cons s tl ih =>
    simp only [List.length_cons] at hsize ⊢
    have hsize1 : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * (X_set.card * Y_set.card) := by
      refine le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) ?_)) hsize
      omega
    obtain ⟨X₁, hX₁_sub, Y₁, hY₁_sub, hcard₁, hbad₁⟩ :=
      xorMissingString_rect_nonSolution_subrect hn hm X_set Y_set hsize1 s
    have hsize_tl : 4 * 2 ^ (2 * n * m + (2 * n + 2) * tl.length) ≤
        2 ^ m * (X₁.card * Y₁.card) := by
      have hfactor : 0 < 2 ^ (2 * n + 2) := Nat.pos_of_ne_zero (by positivity)
      apply Nat.le_of_mul_le_mul_left _ hfactor
      calc
        2 ^ (2 * n + 2) * (4 * 2 ^ (2 * n * m + (2 * n + 2) * tl.length))
          = 4 * 2 ^ (2 * n * m + (2 * n + 2) * (tl.length + 1)) := by
            have hexp : (2 * n + 2) + (2 * n * m + (2 * n + 2) * tl.length) =
                2 * n * m + (2 * n + 2) * (tl.length + 1) := by ring
            rw [← hexp, Nat.pow_add]
            ring
        _ ≤ 2 ^ m * (X_set.card * Y_set.card) := hsize
        _ ≤ 2 ^ m * (2 ^ (2 * n + 2) * (X₁.card * Y₁.card)) := Nat.mul_le_mul_left _ hcard₁
        _ = 2 ^ (2 * n + 2) * (2 ^ m * (X₁.card * Y₁.card)) := by ring
    obtain ⟨X', hX'_sub, Y', hY'_sub, hcard_tl, hbad_tl⟩ := ih X₁ Y₁ hsize_tl
    refine ⟨X', Finset.Subset.trans hX'_sub hX₁_sub, Y', Finset.Subset.trans hY'_sub hY₁_sub,
      ?_, ?_⟩
    · calc
        X_set.card * Y_set.card ≤ 2 ^ (2 * n + 2) * (X₁.card * Y₁.card) := hcard₁
        _ ≤ 2 ^ (2 * n + 2) * (2 ^ ((2 * n + 2) * tl.length) * (X'.card * Y'.card)) :=
          Nat.mul_le_mul_left _ hcard_tl
        _ = (2 ^ (2 * n + 2) * 2 ^ ((2 * n + 2) * tl.length)) * (X'.card * Y'.card) := by ring
        _ = 2 ^ ((2 * n + 2) * (tl.length + 1)) * (X'.card * Y'.card) := by
          congr 1
          rw [← Nat.pow_add]
          ring_nf
    · intro s' hs' X hX Y hY
      rcases List.mem_cons.mp hs' with rfl | hstl
      · exact hbad₁ X (hX'_sub hX) Y (hY'_sub hY)
      · exact hbad_tl s' hstl X hX Y hY

/-! ## 3. Approximate Majority Covers (`AMC`) and `PostBPP` Communication Protocols -/

/-- Approximate Majority Cover (AMC): a finite list
(list) of labeled combinatorial rectangles `(R, s)`. -/
abbrev AMC (𝒳 𝒴 α : Type*) := List (CombRect 𝒳 𝒴 × α)

/-- `amc` solves search relation `Sol` with conditional error at most `ε`. -/
def AMCSolves {𝒳 𝒴 α : Type*} (Sol : 𝒳 → 𝒴 → α → Prop) (ε : ℝ) (amc : AMC 𝒳 𝒴 α) : Prop :=
  open scoped Classical in
  ∀ (X : 𝒳) (Y : 𝒴),
    0 < (amc.filter fun rs ↦ rs.1.Mem (X, Y)).length ∧
      (1 - ε) * ((amc.filter fun rs ↦ rs.1.Mem (X, Y)).length : ℝ) ≤
        ((amc.filter fun rs ↦ rs.1.Mem (X, Y) ∧ Sol X Y rs.2).length : ℝ)

/-- Unfolding characterization of `AMCSolves`. -/
theorem amcSolves_iff {𝒳 𝒴 α : Type*} {Sol : 𝒳 → 𝒴 → α → Prop} {ε : ℝ}
    {amc : AMC 𝒳 𝒴 α} :
    AMCSolves Sol ε amc ↔
      open scoped Classical in
      ∀ (X : 𝒳) (Y : 𝒴),
        0 < (amc.filter fun rs ↦ rs.1.Mem (X, Y)).length ∧
          (1 - ε) * ((amc.filter fun rs ↦ rs.1.Mem (X, Y)).length : ℝ) ≤
            ((amc.filter fun rs ↦ rs.1.Mem (X, Y) ∧ Sol X Y rs.2).length : ℝ) := by
  rfl

/-- Double-counting pairs `(x, y)` across all rectangles in an `AMC`. -/
theorem amc_double_count_bool {𝒳 𝒴 α : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (amc : AMC 𝒳 𝒴 α) (Pred : 𝒳 → 𝒴 → α → Bool) :
    (∑ p : 𝒳 × 𝒴, (amc.filter fun rs ↦ decide (rs.1.Mem p) && Pred p.1 p.2 rs.2).length) =
      (amc.map fun rs ↦
        ((rs.1.fstSet ×ˢ rs.1.sndSet).filter fun p ↦ Pred p.1 p.2 rs.2 = true).card).sum := by
  induction amc with
  | nil => simp
  | cons rs tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : ∀ p : 𝒳 × 𝒴,
        ((rs :: tl).filter fun x ↦ decide (x.1.Mem p) && Pred p.1 p.2 x.2).length =
          (if rs.1.Mem p ∧ Pred p.1 p.2 rs.2 = true then 1 else 0) +
            (tl.filter fun x ↦ decide (x.1.Mem p) && Pred p.1 p.2 x.2).length := by
      intro p
      simp only [List.filter_cons]
      by_cases h : rs.1.Mem p ∧ Pred p.1 p.2 rs.2 = true
      · simp only [h.1, h.2, decide_true, Bool.true_and, ↓reduceIte, and_self, List.length_cons]
        omega
      · have hb : (decide (rs.1.Mem p) && Pred p.1 p.2 rs.2) = false := by
          cases hd : decide (rs.1.Mem p) <;> cases hp : Pred p.1 p.2 rs.2 <;> simp_all
        simp only [hb, Bool.false_eq_true, ↓reduceIte, h, Nat.zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    have hset : (Finset.univ.filter fun p : 𝒳 × 𝒴 ↦ rs.1.Mem p ∧ Pred p.1 p.2 rs.2 = true) =
        (rs.1.fstSet ×ˢ rs.1.sndSet).filter fun p ↦ Pred p.1 p.2 rs.2 = true := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      simp [CombRect.mem_iff]
    rw [← Finset.card_filter, hset]

/-! ## 7. Rectangle Trade-Off for Socratic / Robust-`MA` Verifiers -/

/-- **Rectangle true/false-positive trade-off (`socratic_robust_ma_xorMissingString_lb`)**:
any collection `maRects` of labeled combinatorial rectangles covering a set `Solved` of
`XOR-Missing-String(n, m)` instances (`1 ≤ n`, `1 ≤ m`) satisfies
`2 ^ m * |Solved| ≤ 4 * |maRects| * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * totalFalsePositives`
(division-free form). -/
theorem socratic_robust_ma_xorMissingString_lb {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (maRects : AMC (Fin m → BitString n) (Fin m → BitString n) (BitString n))
    (Solved : Finset ((Fin m → BitString n) × (Fin m → BitString n)))
    (hcov : ∀ p ∈ Solved, ∃ rs ∈ maRects, rs.1.Mem p) :
    let totalFalsePositives : ℕ :=
      (maRects.map fun rs ↦
        ((rs.1.fstSet ×ˢ rs.1.sndSet).filter
          fun (p : (Fin m → BitString n) × (Fin m → BitString n)) ↦
            ¬XorMissingStringSol n m p.1 p.2 rs.2).card).sum
    2 ^ m * Solved.card ≤
      4 * maRects.length * 2 ^ (2 * n * m) +
        2 ^ m * 2 ^ (2 * n + 2) * totalFalsePositives := by
  classical
  let 𝒳 := Fin m → BitString n
  let rectWrong (rs : CombRect 𝒳 𝒳 × BitString n) : ℕ :=
    ((rs.1.fstSet ×ˢ rs.1.sndSet).filter fun (p : 𝒳 × 𝒳) ↦
      ¬XorMissingStringSol n m p.1 p.2 rs.2).card
  have hSolved_le_sum : Solved.card ≤ (maRects.map fun rs ↦ rs.1.card).sum := by
    have hsub : Solved ⊆ maRects.toFinset.biUnion (fun rs ↦ rs.1.fstSet ×ˢ rs.1.sndSet) := by
      intro p hp
      rcases hcov p hp with ⟨rs, hrs, hmem⟩
      exact Finset.mem_biUnion.mpr ⟨rs, List.mem_toFinset.mpr hrs, Finset.mem_product.mpr hmem⟩
    calc
      Solved.card ≤ (maRects.toFinset.biUnion (fun rs ↦ rs.1.fstSet ×ˢ rs.1.sndSet)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ rs ∈ maRects.toFinset, (rs.1.fstSet ×ˢ rs.1.sndSet).card := Finset.card_biUnion_le
      _ ≤ (maRects.map fun rs ↦ (rs.1.fstSet ×ˢ rs.1.sndSet).card).sum := by
        clear hcov hsub Solved
        induction maRects with
        | nil => simp
        | cons a tl ih =>
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases ha : a ∈ tl.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            omega
          · rw [Finset.sum_insert ha]
            omega
      _ = (maRects.map fun rs ↦ rs.1.card).sum := by
        simp [CombRect.card, Finset.card_product]
  have hper_rect : ∀ rs ∈ maRects,
      2 ^ m * rs.1.card ≤ 4 * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * rectWrong rs := by
    intro rs _
    by_cases hlarge : 4 * 2 ^ (2 * n * m) ≤ 2 ^ m * rs.1.card
    · obtain ⟨X', hX', Y', hY', hsub_card, hbad⟩ :=
        xorMissingString_rect_nonSolution_subrect hn hm rs.1.fstSet rs.1.sndSet hlarge rs.2
      have hwrong_ge : X'.card * Y'.card ≤ rectWrong rs := by
        have hsub : X' ×ˢ Y' ⊆ (rs.1.fstSet ×ˢ rs.1.sndSet).filter
            (fun (p : 𝒳 × 𝒳) ↦ ¬XorMissingStringSol n m p.1 p.2 rs.2) := by
          intro ⟨X, Y⟩ hXY
          rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX' hX, hY' hY⟩, hbad X hX Y hY⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_product] at hc
        refine le_trans hc (Finset.card_le_card fun p hp ↦ ?_)
        simp only [Finset.mem_filter] at hp ⊢
        exact hp
      have hcard_le : rs.1.card ≤ 2 ^ (2 * n + 2) * rectWrong rs :=
        le_trans hsub_card (Nat.mul_le_mul_left _ hwrong_ge)
      have hmul := Nat.mul_le_mul_left (2 ^ m) hcard_le
      rw [← Nat.mul_assoc] at hmul
      omega
    · omega
  have hlist_sum : ∀ l : AMC 𝒳 𝒳 (BitString n),
      (∀ rs ∈ l, 2 ^ m * rs.1.card ≤
        4 * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * rectWrong rs) →
      2 ^ m * (l.map fun rs ↦ rs.1.card).sum ≤
        4 * l.length * 2 ^ (2 * n * m) + 2 ^ m * 2 ^ (2 * n + 2) * (l.map rectWrong).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hhd := hl hd List.mem_cons_self
      have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem hd hx)
      have hlhs : 2 ^ m * (hd.1.card + (tl.map fun rs ↦ rs.1.card).sum) =
          2 ^ m * hd.1.card + 2 ^ m * (tl.map fun rs ↦ rs.1.card).sum := Nat.mul_add _ _ _
      have hrhs1 : 4 * (tl.length + 1) * 2 ^ (2 * n * m) =
          4 * 2 ^ (2 * n * m) + 4 * tl.length * 2 ^ (2 * n * m) := by ring
      have hrhs2 : 2 ^ m * 2 ^ (2 * n + 2) * (rectWrong hd + (tl.map rectWrong).sum) =
          2 ^ m * 2 ^ (2 * n + 2) * rectWrong hd +
            2 ^ m * 2 ^ (2 * n + 2) * (tl.map rectWrong).sum := Nat.mul_add _ _ _
      omega
  have hfinal := le_trans (Nat.mul_le_mul_left (2 ^ m) hSolved_le_sum)
    (hlist_sum maRects hper_rect)
  refine le_trans hfinal (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  have hcongr : (maRects.map rectWrong) =
      (maRects.map fun rs ↦
        ((rs.1.fstSet ×ˢ rs.1.sndSet).filter
          fun (p : (Fin m → BitString n) × (Fin m → BitString n)) ↦
            ¬XorMissingStringSol n m p.1 p.2 rs.2).card) := by
    refine List.map_congr_left fun rs _ ↦ congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter]
  rw [hcongr]


end CslibFrontier.Computability.Communication
