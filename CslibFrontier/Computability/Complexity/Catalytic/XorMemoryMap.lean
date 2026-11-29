module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# XOR Memory Mapping and Reversible Single-Bit Updates

Formalizes the binary XOR parity map `memMap k : (Fin (2 ^ k) → Bool) → (Fin k → Bool)` used in
catalytic space simulation, where coordinate `j` of `memMap k τ` is the parity of `τ z` over all
`z : Fin (2 ^ k)` whose `j`-th binary bit is `1`.

## Main definitions

* `flipAt`: toggle a single coordinate of a Boolean vector.
* `memMap`: `k`-bit parity projection of a `2 ^ k`-bit block.
* `finToBits` / `bitsToFin`: binary-expansion bijection between `Fin (2 ^ k)` and `Fin k → Bool`.
* `initBlock`: initialize a `2 ^ k`-bit block to `memMap k = 0` via at most one bit flip.
* `applyPowFlips`: apply a sequence of power-of-two coordinate flips to a `2 ^ k`-bit block.

## Main results

* `memMap_flipAt`: flipping coordinate `y` of `τ` XORs `memMap k τ` with the binary expansion of
  `y`.
* `memMap_flipAt_pow`: flipping coordinate `2 ^ j` of `τ` flips precisely bit `j` of `memMap k τ`.
* `memMap_initBlock` and `hammingDist_initBlock`: every `2 ^ k`-bit block can be mapped to a
  block with zero parity projection at Hamming distance at most `1`.
* `mem_trajectory_restore`: any sequence of single-bit updates on a `2 ^ k`-bit block whose parity
  projection also changes by one bit per step and returns to its initial value must restore the
  entire `2 ^ k`-bit block identically.
* `applyPowFlips_restore`: applying power-of-two flips whose parity returns `memMap` to its
  initial value restores the entire `2 ^ k`-bit block.
-/

@[expose] public section

namespace CslibFrontier.Computability.Complexity.Catalytic

open Finset

/-! ### Single-coordinate bit flips -/

/-- Flip a single bit at coordinate `y` of a binary vector `τ : Fin n → Bool`. -/
def flipAt {n : ℕ} (τ : Fin n → Bool) (y : Fin n) : Fin n → Bool :=
  Function.update τ y (!τ y)

@[simp]
lemma flipAt_apply_self {n : ℕ} (τ : Fin n → Bool) (y : Fin n) :
    flipAt τ y y = !τ y := by
  simp [flipAt]

@[simp]
lemma flipAt_apply_ne {n : ℕ} (τ : Fin n → Bool) {y z : Fin n} (h : z ≠ y) :
    flipAt τ y z = τ z := by
  simp [flipAt, h]

@[simp]
lemma flipAt_flipAt_self {n : ℕ} (τ : Fin n → Bool) (y : Fin n) :
    flipAt (flipAt τ y) y = τ := by
  ext z
  by_cases h : z = y
  · subst h; simp
  · simp [h]

lemma flipAt_comm {n : ℕ} (τ : Fin n → Bool) (y₁ y₂ : Fin n) :
    flipAt (flipAt τ y₁) y₂ = flipAt (flipAt τ y₂) y₁ := by
  ext z
  by_cases h1 : z = y₁ <;> by_cases h2 : z = y₂ <;> simp_all

lemma hammingDist_flipAt_self {n : ℕ} (τ : Fin n → Bool) (y : Fin n) :
    hammingDist τ (flipAt τ y) = 1 := by
  rw [hammingDist]
  have hsub : (Finset.univ.filter fun i : Fin n => τ i ≠ flipAt τ y i) = {y} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h : z = y
    · subst h; simp
    · simp [h]
  rw [hsub, card_singleton]

/-! ### Binary parity map `memMap` -/

/-- Convert a Boolean to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma boolToZMod2_false : boolToZMod2 false = 0 := rfl
@[simp] lemma boolToZMod2_true : boolToZMod2 true = 1 := rfl

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma boolToZMod2_not (a : Bool) :
    boolToZMod2 (!a) = boolToZMod2 a + 1 := by
  cases a <;> decide

lemma boolToZMod2_inj : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Parity projection `memMap k τ : Fin k → Bool`, whose `j`-th bit is the XOR of `τ z` over all
indices `z : Fin (2 ^ k)` with `z.val.testBit j.val = true`. -/
def memMap (k : ℕ) (τ : Fin (2 ^ k) → Bool) : Fin k → Bool :=
  fun j => decide ((∑ z : Fin (2 ^ k), if z.val.testBit j.val then boolToZMod2 (τ z) else 0) = 1)

lemma boolToZMod2_memMap (k : ℕ) (τ : Fin (2 ^ k) → Bool) (j : Fin k) :
    boolToZMod2 (memMap k τ j) =
      ∑ z : Fin (2 ^ k), if z.val.testBit j.val then boolToZMod2 (τ z) else 0 := by
  change boolToZMod2 (decide ((∑ z : Fin (2 ^ k),
    if z.val.testBit j.val then boolToZMod2 (τ z) else 0) = 1)) = _
  generalize hs : (∑ z : Fin (2 ^ k), if z.val.testBit j.val then boolToZMod2 (τ z) else 0) = s
  have hs01 : s = 0 ∨ s = 1 := by
    fin_cases s
    · left; rfl
    · right; rfl
  rcases hs01 with rfl | rfl <;> simp [boolToZMod2]

/-- Binary representation of `y : Fin (2 ^ k)` as a `k`-bit vector. -/
def finToBits (k : ℕ) (y : Fin (2 ^ k)) : Fin k → Bool :=
  fun j => y.val.testBit j.val

/-- Convert a `k`-bit vector `v : Fin k → Bool` back to `Fin (2 ^ k)`. -/
def bitsToFin (k : ℕ) (v : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨∑ j : Fin k, if v j then 2 ^ j.val else 0, by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : (∑ i : Fin k, if v i.castSucc then 2 ^ i.val else 0) < 2 ^ k :=
        ih (fun i => v i.castSucc)
      have h2 : (if v (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
      rw [pow_succ']
      omega⟩

lemma finToBits_injective (k : ℕ) : Function.Injective (finToBits k) := by
  intro x y h
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hx := Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_of_not_lt hi)))
    have hy := Nat.testBit_lt_two_pow (y.isLt.trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_of_not_lt hi)))
    rw [hx, hy]

lemma testBit_bitsToFin (k : ℕ) (v : Fin k → Bool) (j : Fin k) :
    (bitsToFin k v).val.testBit j.val = v j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [bitsToFin, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt : (∑ i : Fin k, if v i.castSucc then 2 ^ i.val else 0) < 2 ^ k :=
      (bitsToFin k (fun i => v i.castSucc)).isLt
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.val_last]
      split_ifs with hv
      · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, Bool.not_false]
        exact hv.symm
      · rw [add_zero, Nat.testBit_lt_two_pow hlt]
        exact (Bool.eq_false_iff.mpr hv).symm
    | cast i =>
      rw [Fin.val_castSucc]
      split_ifs with hv
      · rw [add_comm, Nat.testBit_two_pow_add_gt i.isLt]
        exact ih (fun m => v m.castSucc) i
      · rw [add_zero]
        exact ih (fun m => v m.castSucc) i

lemma finToBits_bitsToFin (k : ℕ) (v : Fin k → Bool) :
    finToBits k (bitsToFin k v) = v := by
  ext j
  exact testBit_bitsToFin k v j

lemma bitsToFin_finToBits (k : ℕ) (y : Fin (2 ^ k)) :
    bitsToFin k (finToBits k y) = y :=
  finToBits_injective k (finToBits_bitsToFin k (finToBits k y))

/-- Flipping coordinate `y` of `τ` XORs `memMap k τ` with the binary expansion of `y`. -/
theorem memMap_flipAt (k : ℕ) (τ : Fin (2 ^ k) → Bool) (y : Fin (2 ^ k)) :
    memMap k (flipAt τ y) = fun j => xor (memMap k τ j) (y.val.testBit j.val) := by
  ext j
  apply boolToZMod2_inj
  rw [boolToZMod2_xor, boolToZMod2_memMap, boolToZMod2_memMap]
  have hsplit (f : Fin (2 ^ k) → ZMod 2) :
      (∑ z : Fin (2 ^ k), f z) = f y + ∑ z ∈ Finset.univ.erase y, f z :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ y)).symm
  rw [hsplit, hsplit]
  have hrest : (∑ z ∈ Finset.univ.erase y,
      if z.val.testBit j.val then boolToZMod2 (flipAt τ y z) else 0) =
      ∑ z ∈ Finset.univ.erase y,
        if z.val.testBit j.val then boolToZMod2 (τ z) else 0 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [flipAt_apply_ne _ (Finset.ne_of_mem_erase hz)]
  rw [hrest]
  by_cases hy : y.val.testBit j.val = true
  · simp only [hy, ↓reduceIte, flipAt_apply_self, boolToZMod2_not, boolToZMod2_true]
    ring
  · simp only [Bool.not_eq_true] at hy
    simp [hy]

/-- Flipping coordinate `2 ^ j` of `τ` flips precisely coordinate `j` of `memMap k τ`. -/
theorem memMap_flipAt_pow (k : ℕ) (τ : Fin (2 ^ k) → Bool) (j : Fin k) :
    memMap k (flipAt τ ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.isLt⟩) =
      flipAt (memMap k τ) j := by
  rw [memMap_flipAt]
  ext i
  by_cases hi : i = j
  · subst hi; simp [Nat.testBit_two_pow_self]
  · have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [hne, hi]

/-! ### Single-flip zero initialization -/

/-- Initialize a `2 ^ k`-bit block `τ` so that `memMap k (initBlock k τ) = fun _ => false`,
flipping coordinate `bitsToFin k (memMap k τ)` if it is nonzero. -/
def initBlock (k : ℕ) (τ : Fin (2 ^ k) → Bool) : Fin (2 ^ k) → Bool :=
  let y := bitsToFin k (memMap k τ)
  if y.val = 0 then τ else flipAt τ y

theorem memMap_initBlock (k : ℕ) (τ : Fin (2 ^ k) → Bool) :
    memMap k (initBlock k τ) = fun _ => false := by
  dsimp only [initBlock]
  split_ifs with h0
  · ext j
    have htb : (bitsToFin k (memMap k τ)).val.testBit j.val = false := by
      rw [h0]; simp
    simpa [testBit_bitsToFin] using htb
  · rw [memMap_flipAt]
    ext j
    rw [testBit_bitsToFin]
    cases memMap k τ j <;> rfl

theorem hammingDist_initBlock (k : ℕ) (τ : Fin (2 ^ k) → Bool) :
    hammingDist τ (initBlock k τ) ≤ 1 := by
  dsimp only [initBlock]
  split_ifs
  · simp
  · rw [hammingDist_flipAt_self]

/-! ### Reversibility of single-bit `memMap` trajectories -/

/-- If a sequence `τ₀, …, τ_t ∈ {0, 1}^{2^k}` updates one coordinate per step in such a way that
`memMap k (τ i)` also changes in exactly one coordinate per step, and
`memMap k (τ (Fin.last t)) = memMap k (τ 0)`, then `τ (Fin.last t) = τ 0`. -/
theorem mem_trajectory_restore {k t : ℕ} (τ : Fin (t + 1) → Fin (2 ^ k) → Bool)
    (hstep_tau : ∀ i : Fin t, hammingDist (τ i.castSucc) (τ i.succ) = 1)
    (hstep_mem : ∀ i : Fin t,
      hammingDist (memMap k (τ i.castSucc)) (memMap k (τ i.succ)) = 1)
    (hend : memMap k (τ (Fin.last t)) = memMap k (τ 0)) :
    τ (Fin.last t) = τ 0 := by
  have hex_tau : ∀ i : Fin t, ∃ β : Fin (2 ^ k), τ i.succ = flipAt (τ i.castSucc) β := by
    intro i
    have hd := hstep_tau i
    rw [hammingDist, Finset.card_eq_one] at hd
    obtain ⟨β, hβ⟩ := hd
    refine ⟨β, ?_⟩
    ext z
    by_cases hz : z = β
    · rw [hz]
      have hmem : β ∈ Finset.univ.filter (fun x => τ i.castSucc x ≠ τ i.succ x) := by
        rw [hβ]; exact Finset.mem_singleton_self β
      have hne : τ i.castSucc β ≠ τ i.succ β := (Finset.mem_filter.mp hmem).2
      rw [flipAt_apply_self]
      cases h1 : τ i.castSucc β <;> cases h2 : τ i.succ β <;> simp_all
    · have hnmem : z ∉ Finset.univ.filter (fun x => τ i.castSucc x ≠ τ i.succ x) := by
        rw [hβ, Finset.mem_singleton]; exact hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnmem
      rw [flipAt_apply_ne _ hz, hnmem]
  choose β hβ using hex_tau
  have hβ_pow : ∀ i : Fin t, ∃ b : Fin k,
      β i = ⟨2 ^ b.val, Nat.pow_lt_pow_right (by norm_num) b.isLt⟩ := by
    intro i
    have hm := hstep_mem i
    rw [hβ i, memMap_flipAt, hammingDist, Finset.card_eq_one] at hm
    obtain ⟨b, hb⟩ := hm
    have htest : ∀ j : Fin k, (β i).val.testBit j.val = decide (j = b) := by
      intro j
      have hj : j ∈ ({b} : Finset (Fin k)) ↔
          j ∈ Finset.univ.filter (fun x => memMap k (τ i.castSucc) x ≠
            xor (memMap k (τ i.castSucc) x) ((β i).val.testBit x.val)) := by
        rw [hb]
      simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hjb : j = b
      · have := hj.mp hjb
        cases htb : (β i).val.testBit j.val <;> simp_all
      · have hnot : ¬(memMap k (τ i.castSucc) j ≠
            xor (memMap k (τ i.castSucc) j) ((β i).val.testBit j.val)) := by
          intro h; exact hjb (hj.mpr h)
        cases htb : (β i).val.testBit j.val <;> simp_all
    refine ⟨b, ?_⟩
    apply finToBits_injective k
    ext j
    simp [finToBits, htest j, Nat.testBit_two_pow, eq_comm, Fin.ext_iff]
  choose b hb using hβ_pow
  have hmem_telescopes : ∀ s : Fin (t + 1), ∀ j : Fin k,
      boolToZMod2 (memMap k (τ s) j) = boolToZMod2 (memMap k (τ 0) j) +
        ∑ i : Fin t, if i.val < s.val ∧ b i = j then (1 : ZMod 2) else 0 := by
    intro s j
    induction s using Fin.induction with
    | zero => simp
    | succ s ih =>
      have hs := hβ s
      have hms : memMap k (τ s.succ) = flipAt (memMap k (τ s.castSucc)) (b s) := by
        rw [hs, hb s, memMap_flipAt_pow]
      have hstep_j : boolToZMod2 (memMap k (τ s.succ) j) =
          boolToZMod2 (memMap k (τ s.castSucc) j) + if b s = j then (1 : ZMod 2) else 0 := by
        rw [hms]
        by_cases hbj : b s = j
        · subst hbj; simp [boolToZMod2_not]
        · rw [flipAt_apply_ne _ (Ne.symm hbj)]; simp [hbj]
      rw [hstep_j, ih]
      have hsum_step : (∑ i : Fin t, if i.val < s.succ.val ∧ b i = j then (1 : ZMod 2) else 0) =
          (∑ i : Fin t, if i.val < s.castSucc.val ∧ b i = j then (1 : ZMod 2) else 0) +
            if b s = j then (1 : ZMod 2) else 0 := by
        have hsing : (if b s = j then (1 : ZMod 2) else 0) =
            ∑ i : Fin t, if i = s ∧ b i = j then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro i _ his; simp [his]
          · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h1 : i.val < s.val <;> by_cases h2 : i = s
        · subst h2; omega
        · have hlt : i.val < s.val + 1 := Nat.lt_succ_of_lt h1
          simp [h1, hlt, h2]
        · subst h2; simp
        · have hnlt : ¬(i.val < s.val + 1) := by
            intro h; exact h2 (Fin.ext (by omega))
          simp [h1, hnlt, h2]
      rw [hsum_step]
      ring
  have hparity_b : ∀ j : Fin k, (∑ i : Fin t, if b i = j then (1 : ZMod 2) else 0) = 0 := by
    intro j
    have h0 := hmem_telescopes (Fin.last t) j
    rw [hend] at h0
    have hsum_eq : (∑ i : Fin t, if i.val < (Fin.last t).val ∧ b i = j then (1 : ZMod 2) else 0) =
        ∑ i : Fin t, if b i = j then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    rw [hsum_eq] at h0
    exact left_eq_add.mp h0
  have htau_telescopes : ∀ s : Fin (t + 1), ∀ z : Fin (2 ^ k),
      boolToZMod2 (τ s z) = boolToZMod2 (τ 0 z) +
        ∑ i : Fin t, if i.val < s.val ∧ β i = z then (1 : ZMod 2) else 0 := by
    intro s z
    induction s using Fin.induction with
    | zero => simp
    | succ s ih =>
      have hstep_z : boolToZMod2 (τ s.succ z) =
          boolToZMod2 (τ s.castSucc z) + if β s = z then (1 : ZMod 2) else 0 := by
        rw [hβ s]
        by_cases hbz : β s = z
        · subst hbz; simp [boolToZMod2_not]
        · rw [flipAt_apply_ne _ (Ne.symm hbz)]; simp [hbz]
      rw [hstep_z, ih]
      have hsum_step : (∑ i : Fin t, if i.val < s.succ.val ∧ β i = z then (1 : ZMod 2) else 0) =
          (∑ i : Fin t, if i.val < s.castSucc.val ∧ β i = z then (1 : ZMod 2) else 0) +
            if β s = z then (1 : ZMod 2) else 0 := by
        have hsing : (if β s = z then (1 : ZMod 2) else 0) =
            ∑ i : Fin t, if i = s ∧ β i = z then (1 : ZMod 2) else 0 := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro i _ his; simp [his]
          · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h1 : i.val < s.val <;> by_cases h2 : i = s
        · subst h2; omega
        · have hlt : i.val < s.val + 1 := Nat.lt_succ_of_lt h1
          simp [h1, hlt, h2]
        · subst h2; simp
        · have hnlt : ¬(i.val < s.val + 1) := by
            intro h; exact h2 (Fin.ext (by omega))
          simp [h1, hnlt, h2]
      rw [hsum_step]
      ring
  ext z
  apply boolToZMod2_inj
  rw [htau_telescopes (Fin.last t) z]
  have hsum_z :
      (∑ i : Fin t, if i.val < (Fin.last t).val ∧ β i = z then (1 : ZMod 2) else 0) = 0 := by
    have hsimp : (∑ i : Fin t, if i.val < (Fin.last t).val ∧ β i = z then (1 : ZMod 2) else 0) =
        ∑ i : Fin t, if β i = z then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsimp]
    by_cases hz : ∃ j : Fin k, z = ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.isLt⟩
    · obtain ⟨j, rfl⟩ := hz
      have hcongr : (∑ i : Fin t,
          if β i = ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.isLt⟩ then
            (1 : ZMod 2) else 0) =
          ∑ i : Fin t, if b i = j then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · have : 2 ^ (b i).val = 2 ^ j.val := congrArg Fin.val h
          have heq := Nat.pow_right_injective (by norm_num) this
          exact Fin.ext heq
        · subst h; rfl
      rw [hcongr]
      exact hparity_b j
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hne : β i ≠ z := fun h => hz ⟨b i, h ▸ hb i⟩
      simp [hne]
  rw [hsum_z, add_zero]

/-- Apply a list of power-of-two coordinate flips `2 ^ j` sequentially to a `2 ^ k`-bit block. -/
def applyPowFlips (k : ℕ) (τ : Fin (2 ^ k) → Bool) : List (Fin k) → Fin (2 ^ k) → Bool
  | [] => τ
  | j :: js =>
    applyPowFlips k
      (flipAt τ ⟨2 ^ j.val, Nat.pow_lt_pow_right (by norm_num) j.isLt⟩) js

/-- Applying any list of power-of-two flips that returns `memMap` to its starting value restores
the entire `2 ^ k`-bit block identically. -/
theorem applyPowFlips_restore (k : ℕ) (τ : Fin (2 ^ k) → Bool) (js : List (Fin k))
    (hend : memMap k (applyPowFlips k τ js) = memMap k τ) :
    applyPowFlips k τ js = τ := by
  let seq : Fin (js.length + 1) → Fin (2 ^ k) → Bool := fun s =>
    applyPowFlips k τ (js.take s.val)
  have htake_succ : ∀ (i : Fin js.length),
      applyPowFlips k τ (js.take (i.val + 1)) =
        flipAt (applyPowFlips k τ (js.take i.val))
          ⟨2 ^ (js[i.val]).val, Nat.pow_lt_pow_right (by norm_num) (js[i.val]).isLt⟩ := by
    intro i
    rw [List.take_succ_eq_append_getElem i.isLt]
    suffices h : ∀ (l : List (Fin k)) (x : Fin k) (v : Fin (2 ^ k) → Bool),
        applyPowFlips k v (l ++ [x]) =
          flipAt (applyPowFlips k v l) ⟨2 ^ x.val, Nat.pow_lt_pow_right (by norm_num) x.isLt⟩ by
      exact h _ _ _
    intro l x
    induction l with
    | nil => intro v; rfl
    | cons a l ih => intro v; exact ih _
  have hrest := mem_trajectory_restore (k := k) (t := js.length) seq
    (fun i => by
      dsimp only [seq]
      rw [Fin.val_succ, Fin.val_castSucc, htake_succ i, hammingDist_flipAt_self])
    (fun i => by
      dsimp only [seq]
      rw [Fin.val_succ, Fin.val_castSucc, htake_succ i, memMap_flipAt_pow, hammingDist_flipAt_self])
    (by simpa [seq, applyPowFlips] using hend)
  simpa [seq, applyPowFlips] using hrest

end CslibFrontier.Computability.Complexity.Catalytic
