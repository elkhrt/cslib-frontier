module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reduced Row Echelon Form Over Arbitrary Fields

Constructive Gaussian elimination to reduced row echelon form (RREF) over an arbitrary field `F`
with decidable equality, acting on matrices `Fin R → Fin C → F` across any prefix `elimCols ≤ C`
of columns.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.RrefState`: Gaussian elimination state tracking
  the next pivot row, working matrix, and recorded `(row, col)` pivot pairs.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.findPivotRow`: first nonzero row at or below
  `start` in a given column.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.rrefStep`: single column elimination step
  (row swap, pivot normalization, and above/below elimination).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.matRref`: full RREF over columns `0 .. elimCols`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.RrefInv`: structural RREF invariant (pivot unit
  columns, row ordering, column uniqueness, and zero rows below `nextRow`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.rrefFreeVec`: canonical kernel basis vector
  associated with a non-pivot column.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.rrefPartSol`: particular solution extracted from
  an augmented RREF state `[B | rhs]`.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.matRref_hom_iff`: elementary row operations
  preserve exact homogeneous solution spaces.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.matRref_inv`: `matRref` maintains `RrefInv`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.rrefFreeVec_mem_ker`: each free-column vector
  lies in the exact kernel of the original matrix.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.matRref_affine_decomp`: every solution of a
  linear system `B *ᵥ x = rhs` decomposes as a particular solution plus a linear combination of the
  free-column kernel vectors.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.card_freeCols_le_finrank_ker`: linear
  independence of the free-column kernel vectors yields `#freeCols ≤ finrank (ker B)`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

open Finset
open scoped BigOperators

/-- State of Gaussian elimination over `Fin R → Fin C → F`: current next pivot row `nextRow`,
current matrix `mat`, and pivot list `pivots` storing `(row, col)` pairs in order. -/
structure RrefState (F : Type*) (R C : ℕ) where
  /-- Next available row index for a new pivot. -/
  nextRow : ℕ
  /-- Current row-reduced matrix. -/
  mat : Fin R → Fin C → F
  /-- Recorded `(row, col)` pivot positions in discovery order. -/
  pivots : List (Fin R × Fin C)

/-- Find the first row `r ≥ start` with `mat r c ≠ 0`. -/
@[expose] def findPivotRow {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (mat : Fin R → Fin C → F) (start : ℕ) (c : Fin C) : Option (Fin R) :=
  ((List.range R).find? fun r => decide (start ≤ r) &&
    if h : r < R then decide (mat ⟨r, h⟩ c ≠ 0) else false).bind fun r =>
      if h : r < R then some ⟨r, h⟩ else none

/-- Specification of `findPivotRow` when it returns `some r₀`. -/
theorem findPivotRow_some_spec {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    {mat : Fin R → Fin C → F} {start : ℕ} {c : Fin C}
    {r₀ : Fin R} (h : findPivotRow mat start c = some r₀) :
    start ≤ (r₀ : ℕ) ∧ mat r₀ c ≠ 0 := by
  unfold findPivotRow at h
  cases hf : List.find? _ (List.range R) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    have hr_mem : r < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hr_pred := List.find?_some hf
    simp only [Option.bind_some, dite_eq_left hr_mem, Option.some.injEq] at h
    subst h
    simp only [dite_eq_left hr_mem, Bool.and_eq_true, decide_eq_true_eq] at hr_pred
    exact hr_pred

/-- Specification of `findPivotRow` when it returns `none`. -/
theorem findPivotRow_none_spec {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    {mat : Fin R → Fin C → F} {start : ℕ} {c : Fin C}
    (h : findPivotRow mat start c = none) (r : Fin R) (hr : start ≤ (r : ℕ)) :
    mat r c = 0 := by
  unfold findPivotRow at h
  cases hf : List.find? _ (List.range R) with
  | some k =>
    have hk_lt : k < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    rw [hf] at h
    simp [hk_lt] at h
  | none =>
    have hnone := List.find?_eq_none.mp hf (r : ℕ) (List.mem_range.mpr r.2)
    simp only [hr, decide_true, Bool.true_and, dite_eq_left r.2, Fin.eta,
      decide_eq_true_eq, not_not] at hnone
    exact hnone

/-- One column elimination step of RREF on column `c`. -/
@[expose] def rrefStep {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (st : RrefState F R C) (c : Fin C) : RrefState F R C :=
  if hnr : st.nextRow < R then
    match findPivotRow st.mat st.nextRow c with
    | none => st
    | some r₀ =>
      let rPiv : Fin R := ⟨st.nextRow, hnr⟩
      let mSwap : Fin R → Fin C → F := fun r j =>
        if r = rPiv then st.mat r₀ j else if r = r₀ then st.mat rPiv j else st.mat r j
      let pivVal : F := mSwap rPiv c
      let mNorm : Fin R → Fin C → F := fun r j =>
        if r = rPiv then pivVal⁻¹ * mSwap rPiv j else mSwap r j
      let mElim : Fin R → Fin C → F := fun r j =>
        if r = rPiv then mNorm rPiv j else mNorm r j - mNorm r c * mNorm rPiv j
      ⟨st.nextRow + 1, mElim, st.pivots ++ [(rPiv, c)]⟩
  else st

/-- Run RREF across the first `elimCols` columns (`elimCols ≤ C`). -/
@[expose] def matRref {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (mat : Fin R → Fin C → F) (elimCols : ℕ) (he : elimCols ≤ C) :
    RrefState F R C :=
  (List.finRange elimCols).foldl (fun st c => rrefStep st (Fin.castLE he c)) ⟨0, mat, []⟩

/-- Elementary row operations preserve the homogeneous system `∀ r, ∑ j, mat r j * x j = 0`. -/
theorem rrefStep_hom_iff {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (st : RrefState F R C) (c : Fin C) (x : Fin C → F) :
    (∀ r : Fin R, ∑ j : Fin C, (rrefStep st c).mat r j * x j = 0) ↔
      (∀ r : Fin R, ∑ j : Fin C, st.mat r j * x j = 0) := by
  by_cases hnr : st.nextRow < R
  · cases hfp : findPivotRow st.mat st.nextRow c with
    | none =>
      have hst : rrefStep st c = st := by simp only [rrefStep, dite_eq_left hnr, hfp]
      rw [hst]
    | some r₀ =>
      have hpiv_ne : st.mat r₀ c ≠ 0 := (findPivotRow_some_spec hfp).2
      let rPiv : Fin R := ⟨st.nextRow, hnr⟩
      let mSwap : Fin R → Fin C → F := fun r j =>
        if r = rPiv then st.mat r₀ j else if r = r₀ then st.mat rPiv j else st.mat r j
      have hswap_iff : (∀ r, ∑ j, mSwap r j * x j = 0) ↔ (∀ r, ∑ j, st.mat r j * x j = 0) := by
        constructor
        · intro h r
          by_cases h1 : r = r₀
          · subst h1; simpa [mSwap] using h rPiv
          · by_cases h2 : r = rPiv
            · subst h2; simpa [mSwap, Ne.symm h1] using h r₀
            · simpa [mSwap, h1, h2] using h r
        · intro h r
          dsimp only [mSwap]
          split_ifs
          · exact h r₀
          · exact h rPiv
          · exact h r
      have hpiv_swap : mSwap rPiv c = st.mat r₀ c := by simp [mSwap]
      let mNorm : Fin R → Fin C → F := fun r j =>
        if r = rPiv then (mSwap rPiv c)⁻¹ * mSwap rPiv j else mSwap r j
      have hnorm_iff : (∀ r, ∑ j, mNorm r j * x j = 0) ↔ (∀ r, ∑ j, mSwap r j * x j = 0) := by
        constructor
        · intro h r
          by_cases hr : r = rPiv
          · subst hr
            have h1 := h rPiv
            simp only [mNorm, ↓reduceIte, mul_assoc, ← Finset.mul_sum] at h1
            exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hpiv_swap ▸ hpiv_ne))
          · simpa [mNorm, hr] using h r
        · intro h r
          by_cases hr : r = rPiv
          · subst hr
            simp only [mNorm, ↓reduceIte, mul_assoc, ← Finset.mul_sum, h rPiv, mul_zero]
          · simpa [mNorm, hr] using h r
      let mElim : Fin R → Fin C → F := fun r j =>
        if r = rPiv then mNorm rPiv j else mNorm r j - mNorm r c * mNorm rPiv j
      have helim_iff : (∀ r, ∑ j, mElim r j * x j = 0) ↔ (∀ r, ∑ j, mNorm r j * x j = 0) := by
        constructor
        · intro h r
          have hp0 : ∑ j, mNorm rPiv j * x j = 0 := by simpa [mElim] using h rPiv
          by_cases hr : r = rPiv
          · exact hr ▸ hp0
          · have h1 := h r
            simp only [mElim, hr, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, mul_assoc,
              ← Finset.mul_sum, hp0, mul_zero, sub_zero] at h1
            exact h1
        · intro h r
          by_cases hr : r = rPiv
          · subst hr; simpa [mElim] using h rPiv
          · simp only [mElim, hr, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, mul_assoc,
              ← Finset.mul_sum, h r, h rPiv, mul_zero, sub_zero]
      have hst : rrefStep st c = ⟨st.nextRow + 1, mElim, st.pivots ++ [(rPiv, c)]⟩ := by
        unfold rrefStep
        rw [dite_eq_left hnr, hfp]
      rw [hst]
      exact helim_iff.trans (hnorm_iff.trans hswap_iff)
  · have hst : rrefStep st c = st := by simp only [rrefStep, dite_eq_right hnr]
    rw [hst]

/-- `matRref` preserves the exact homogeneous solution space. -/
theorem matRref_hom_iff {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (mat : Fin R → Fin C → F) {elimCols : ℕ} (he : elimCols ≤ C) (x : Fin C → F) :
    (∀ r : Fin R, ∑ j : Fin C, (matRref mat elimCols he).mat r j * x j = 0) ↔
      (∀ r : Fin R, ∑ j : Fin C, mat r j * x j = 0) := by
  unfold matRref
  suffices ∀ (cs : List (Fin elimCols)) (st : RrefState F R C),
      (∀ r, ∑ j, (cs.foldl (fun s c => rrefStep s (Fin.castLE he c)) st).mat r j * x j = 0) ↔
        (∀ r, ∑ j, st.mat r j * x j = 0) from
    this (List.finRange elimCols) ⟨0, mat, []⟩
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih =>
    intro st
    rw [List.foldl_cons, ih, rrefStep_hom_iff]

/-- Structural RREF invariant after processing columns `0 .. k - 1`. -/
structure RrefInv {F : Type*} [Field F] {R C : ℕ} (st : RrefState F R C) (k : ℕ) : Prop where
  /-- `nextRow` never exceeds the number of rows. -/
  nextRow_le : st.nextRow ≤ R
  /-- Exactly `nextRow` pivots have been recorded. -/
  pivots_len : st.pivots.length = st.nextRow
  /-- The `i`-th recorded pivot sits in row `i`. -/
  pivots_row : ∀ (i : ℕ) (hi : i < st.pivots.length), (st.pivots[i].1 : ℕ) = i
  /-- All recorded pivot columns lie strictly before `k`. -/
  pivots_col_lt : ∀ p ∈ st.pivots, (p.2 : ℕ) < k
  /-- Recorded pivot columns are pairwise distinct. -/
  pivots_col_nodup : (st.pivots.map Prod.snd).Nodup
  /-- Every pivot column is a standard unit basis vector. -/
  pivot_unit : ∀ p ∈ st.pivots, ∀ r : Fin R, st.mat r p.2 = if r = p.1 then 1 else 0
  /-- All entries below `nextRow` in columns `< k` vanish. -/
  zero_below : ∀ (r : Fin R) (c : Fin C), st.nextRow ≤ (r : ℕ) → (c : ℕ) < k → st.mat r c = 0

/-- Initial RREF state satisfies `RrefInv _ 0`. -/
theorem rrefInv_init {F : Type*} [Field F] {R C : ℕ} (mat : Fin R → Fin C → F) :
    RrefInv (⟨0, mat, []⟩ : RrefState F R C) 0 where
  nextRow_le := Nat.zero_le R
  pivots_len := rfl
  pivots_row _ hi := by simp at hi
  pivots_col_lt _ hp := by simp at hp
  pivots_col_nodup := List.nodup_nil
  pivot_unit _ hp := by simp at hp
  zero_below _ _ _ hc := by omega

/-- `rrefStep` advances `RrefInv` from column `k` to `k + 1`. -/
theorem rrefInv_step {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    {st : RrefState F R C} {k : ℕ} (hk : k < C) (hinv : RrefInv st k) :
    RrefInv (rrefStep st ⟨k, hk⟩) (k + 1) := by
  by_cases hnr : st.nextRow < R
  · cases hfp : findPivotRow st.mat st.nextRow ⟨k, hk⟩ with
    | none =>
      have hst : rrefStep st ⟨k, hk⟩ = st := by simp only [rrefStep, dite_eq_left hnr, hfp]
      rw [hst]
      refine ⟨hinv.nextRow_le, hinv.pivots_len, hinv.pivots_row,
        fun p hp => Nat.lt_succ_of_lt (hinv.pivots_col_lt p hp), hinv.pivots_col_nodup,
        hinv.pivot_unit, fun r c hr hc => ?_⟩
      by_cases hck : (c : ℕ) < k
      · exact hinv.zero_below r c hr hck
      · have hceq : c = ⟨k, hk⟩ := Fin.ext (show (c : ℕ) = k by omega)
        subst hceq
        exact findPivotRow_none_spec hfp r hr
    | some r₀ =>
      obtain ⟨hr₀_ge, hr₀_ne⟩ := findPivotRow_some_spec hfp
      let rPiv : Fin R := ⟨st.nextRow, hnr⟩
      let mSwap : Fin R → Fin C → F := fun r j =>
        if r = rPiv then st.mat r₀ j else if r = r₀ then st.mat rPiv j else st.mat r j
      have hpiv_val : mSwap rPiv ⟨k, hk⟩ = st.mat r₀ ⟨k, hk⟩ := by simp [mSwap]
      let mNorm : Fin R → Fin C → F := fun r j =>
        if r = rPiv then (mSwap rPiv ⟨k, hk⟩)⁻¹ * mSwap rPiv j else mSwap r j
      let mElim : Fin R → Fin C → F := fun r j =>
        if r = rPiv then mNorm rPiv j else mNorm r j - mNorm r ⟨k, hk⟩ * mNorm rPiv j
      have hst : rrefStep st ⟨k, hk⟩ = ⟨st.nextRow + 1, mElim, st.pivots ++ [(rPiv, ⟨k, hk⟩)]⟩ := by
        unfold rrefStep
        rw [dite_eq_left hnr, hfp]
      rw [hst]
      have hmNorm_piv_k : mNorm rPiv ⟨k, hk⟩ = 1 := by
        simp only [mNorm, ↓reduceIte, inv_mul_cancel₀ (hpiv_val ▸ hr₀_ne)]
      have hmNorm_old_piv : ∀ p ∈ st.pivots, ∀ r : Fin R,
          mNorm r p.2 = if r = p.1 then 1 else 0 := by
        intro p hp r
        have hp_lt : (p.1 : ℕ) < st.nextRow := by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have := hinv.pivots_row i hi; have := hinv.pivots_len; omega
        have hp_ne_piv : p.1 ≠ rPiv := fun h => by
          have h1 := congrArg Fin.val h; dsimp [rPiv] at h1; omega
        have hp_ne_r₀ : p.1 ≠ r₀ := fun h => by
          have h1 := congrArg Fin.val h; omega
        have hswap_p : mSwap r p.2 = if r = p.1 then 1 else 0 := by
          dsimp only [mSwap]
          by_cases h1 : r = rPiv
          · rw [ite_eq_left h1, hinv.pivot_unit p hp r₀, ite_eq_right hp_ne_r₀.symm,
              ite_eq_right (h1 ▸ hp_ne_piv.symm)]
          · rw [ite_eq_right h1]
            by_cases h2 : r = r₀
            · rw [ite_eq_left h2, hinv.pivot_unit p hp rPiv, ite_eq_right hp_ne_piv.symm,
                ite_eq_right (h2 ▸ hp_ne_r₀.symm)]
            · rw [ite_eq_right h2, hinv.pivot_unit p hp r]
        dsimp only [mNorm]
        by_cases h1 : r = rPiv
        · rw [ite_eq_left h1,
            show mSwap rPiv p.2 = 0 by
              dsimp only [mSwap]
              rw [ite_eq_left rfl, hinv.pivot_unit p hp r₀, ite_eq_right hp_ne_r₀.symm],
            mul_zero, ite_eq_right (h1 ▸ hp_ne_piv.symm)]
        · rw [ite_eq_right h1, hswap_p]
      have hcol_new_notMem : ⟨k, hk⟩ ∉ st.pivots.map Prod.snd := by
        intro hm
        obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hm
        have h1 := hinv.pivots_col_lt p hp
        have h2 : (p.2 : ℕ) = k := congrArg Fin.val hpk
        omega
      refine ⟨by dsimp only; omega, by simp [hinv.pivots_len], fun i hi => ?_, fun p hp => ?_, ?_,
        ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.pivots.length
        · dsimp only; rw [List.getElem_append_left hlt]; exact hinv.pivots_row i hlt
        · have heq : i = st.pivots.length := by omega
          subst heq
          simp [hinv.pivots_len, rPiv]
      · simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact Nat.lt_succ_of_lt (hinv.pivots_col_lt p hp)
        · exact Nat.lt_succ_self k
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hinv.pivots_col_nodup, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; intro h; subst h; exact hcol_new_notMem ha⟩
      · intro p hp r
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · have hp_lt : (p.1 : ℕ) < st.nextRow := by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
            have := hinv.pivots_row i hi; have := hinv.pivots_len; omega
          have hp_ne_piv : p.1 ≠ rPiv := fun h => by
            have h1 := congrArg Fin.val h; dsimp [rPiv] at h1; omega
          dsimp only [mElim]
          by_cases h1 : r = rPiv
          · rw [ite_eq_left h1, hmNorm_old_piv p hp rPiv, ite_eq_right hp_ne_piv.symm,
              ite_eq_right (h1 ▸ hp_ne_piv.symm)]
          · rw [ite_eq_right h1, hmNorm_old_piv p hp r, hmNorm_old_piv p hp rPiv,
              ite_eq_right hp_ne_piv.symm, mul_zero, sub_zero]
        · dsimp only [mElim]
          by_cases h1 : r = rPiv
          · rw [ite_eq_left h1, ite_eq_left h1, hmNorm_piv_k]
          · rw [ite_eq_right h1, ite_eq_right h1, hmNorm_piv_k, mul_one, sub_self]
      · intro r c hr hc
        dsimp only at hr
        have hr_ne_piv : r ≠ rPiv := fun h => by
          have h1 := congrArg Fin.val h; dsimp [rPiv] at h1; omega
        by_cases hck : (c : ℕ) < k
        · have hm0 : mNorm r c = 0 := by
            dsimp only [mNorm, mSwap]
            rw [ite_eq_right hr_ne_piv, ite_eq_right hr_ne_piv]
            split_ifs
            · exact hinv.zero_below rPiv c le_rfl hck
            · exact hinv.zero_below r c (by omega) hck
          have hmp0 : mNorm rPiv c = 0 := by
            simp only [mNorm, mSwap, ↓reduceIte, hinv.zero_below r₀ c hr₀_ge hck, mul_zero]
          dsimp only [mElim]
          rw [ite_eq_right hr_ne_piv, hm0, hmp0, mul_zero, sub_zero]
        · have hceq : c = ⟨k, hk⟩ := Fin.ext (show (c : ℕ) = k by omega)
          subst hceq
          dsimp only [mElim]
          rw [ite_eq_right hr_ne_piv, hmNorm_piv_k, mul_one, sub_self]
  · have hst : rrefStep st ⟨k, hk⟩ = st := by simp only [rrefStep, dite_eq_right hnr]
    rw [hst]
    refine ⟨hinv.nextRow_le, hinv.pivots_len, hinv.pivots_row,
      fun p hp => Nat.lt_succ_of_lt (hinv.pivots_col_lt p hp), hinv.pivots_col_nodup,
      hinv.pivot_unit, fun r _ hr _ => by have := r.2; omega⟩

/-- `matRref mat elimCols he` satisfies the full `RrefInv` invariant on columns `< elimCols`. -/
theorem matRref_inv {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (mat : Fin R → Fin C → F) {elimCols : ℕ} (he : elimCols ≤ C) :
    RrefInv (matRref mat elimCols he) elimCols := by
  unfold matRref
  suffices ∀ (k : ℕ) (hk : k ≤ elimCols),
      RrefInv ((List.finRange k).foldl
        (fun st c => rrefStep st (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩) k from
    this elimCols le_rfl
  intro k
  induction k with
  | zero => intro _; exact rrefInv_init mat
  | succ k ih =>
    intro hk
    have hfin : List.finRange (k + 1) =
        (List.finRange k).map (Fin.castSucc) ++ [Fin.last k] := by
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      simp only [List.getElem_finRange]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik])]
        simp
      · have heq : i = k := by simp at hi1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap_fold :
        ((List.finRange k).map Fin.castSucc).foldl
          (fun st c => rrefStep st (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩ =
        (List.finRange k).foldl
          (fun st c => rrefStep st (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c))
          ⟨0, mat, []⟩ := by
      clear ih
      suffices ∀ (l : List (Fin k)) (init : RrefState F R C),
          (l.map Fin.castSucc).foldl (fun st c => rrefStep st (Fin.castLE (hk.trans he) c)) init =
            l.foldl (fun st c => rrefStep st (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c))
              init from this (List.finRange k) ⟨0, mat, []⟩
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ih' => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih' _
    rw [hmap_fold]
    exact rrefInv_step (by omega : k < C) (ih (Nat.le_succ k |>.trans hk))

/-- Look up the pivot row corresponding to column `j` in `st.pivots`. -/
@[expose] def pivotRowOfCol {F : Type*} {R C : ℕ} (st : RrefState F R C) (j : Fin C) :
    Option (Fin R) :=
  (st.pivots.find? fun p => decide (p.2 = j)).map Prod.fst

/-- If `pivotRowOfCol st j = some r`, then `(r, j)` is a recorded pivot. -/
theorem pivotRowOfCol_some_mem {F : Type*} {R C : ℕ} {st : RrefState F R C} {j : Fin C} {r : Fin R}
    (h : pivotRowOfCol st j = some r) : (r, j) ∈ st.pivots := by
  unfold pivotRowOfCol at h
  cases hf : st.pivots.find? (fun p => decide (p.2 = j)) with
  | none => simp [hf] at h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [decide_eq_true_eq] at hpred
    rcases p with ⟨r', j'⟩
    dsimp only at h hpred
    subst h; subst hpred; exact hmem

/-- Under `RrefInv`, every recorded pivot `(r, j)` is recovered by `pivotRowOfCol st j = some r`. -/
theorem pivotRowOfCol_eq_some_of_mem {F : Type*} [Field F] {R C : ℕ} {st : RrefState F R C}
    {k : ℕ} (hinv : RrefInv st k) {r : Fin R} {j : Fin C} (hm : (r, j) ∈ st.pivots) :
    pivotRowOfCol st j = some r := by
  unfold pivotRowOfCol
  cases hf : st.pivots.find? (fun p => decide (p.2 = j)) with
  | none =>
    have := List.find?_eq_none.mp hf (r, j) hm
    simp at this
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hf
    have hp_col : p.2 = j := by simpa using List.find?_some hf
    have huniq : p = (r, j) := by
      obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hp_mem
      obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hm
      have hcols : (st.pivots.map Prod.snd)[i₁]'(by simpa) =
          (st.pivots.map Prod.snd)[i₂]'(by simpa) := by
        simp [h1, h2, hp_col]
      have hfin : (⟨i₁, by simpa using hi₁⟩ : Fin (st.pivots.map Prod.snd).length) =
          ⟨i₂, by simpa using hi₂⟩ :=
        (List.nodup_iff_injective_getElem.mp hinv.pivots_col_nodup) hcols
      have hi_eq : i₁ = i₂ := congrArg Fin.val hfin
      subst hi_eq
      rw [← h1, h2]
    simp [huniq]

/-- `pivotRowOfCol st j = none` iff `j` is a non-pivot (free) column. -/
theorem pivotRowOfCol_none_iff {F : Type*} {R C : ℕ} {st : RrefState F R C} {j : Fin C} :
    pivotRowOfCol st j = none ↔ j ∉ st.pivots.map Prod.snd := by
  unfold pivotRowOfCol
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp only [decide_eq_true_eq, List.mem_map, not_exists, not_and]

/-- Homogeneous kernel vector attached to a non-pivot column `cStar : Fin C`: sets entry `cStar`
to `1`, each pivot column `p.2` to `-st.mat p.1 cStar`, and all other non-pivot columns to `0`. -/
@[expose] def rrefFreeVec {F : Type*} [Field F] {R C : ℕ} (st : RrefState F R C) (cStar : Fin C) :
    Fin C → F := fun j =>
  if j = cStar then 1
  else match pivotRowOfCol st j with
  | some r => -st.mat r cStar
  | none => 0

/-- A free-column kernel vector has entry `1` at its own column. -/
theorem rrefFreeVec_self {F : Type*} [Field F] {R C : ℕ} (st : RrefState F R C) (cStar : Fin C) :
    rrefFreeVec st cStar cStar = 1 := by simp [rrefFreeVec]

/-- A free-column kernel vector vanishes at every other free column. -/
theorem rrefFreeVec_other_free {F : Type*} [Field F] {R C : ℕ} {st : RrefState F R C}
    {c₁ c₂ : Fin C} (hne : c₂ ≠ c₁) (hfree : c₂ ∉ st.pivots.map Prod.snd) :
    rrefFreeVec st c₁ c₂ = 0 := by
  simp [rrefFreeVec, hne, pivotRowOfCol_none_iff.mpr hfree]

/-- Every free-column vector `rrefFreeVec (matRref mat elimCols he) cStar` lies in `ker mat`. -/
theorem rrefFreeVec_mem_ker {F : Type*} [Field F] [DecidableEq F] {R C : ℕ}
    (mat : Fin R → Fin C → F) {elimCols : ℕ} (he : elimCols ≤ C)
    {cStar : Fin C} (hc_lt : (cStar : ℕ) < elimCols)
    (hc_free : cStar ∉ (matRref mat elimCols he).pivots.map Prod.snd) :
    ∀ r : Fin R, ∑ j : Fin C, mat r j * rrefFreeVec (matRref mat elimCols he) cStar j = 0 := by
  set st := matRref mat elimCols he
  have hinv : RrefInv st elimCols := matRref_inv mat he
  rw [← matRref_hom_iff mat he]
  intro r
  by_cases hr : (r : ℕ) < st.nextRow
  · have hi : (r : ℕ) < st.pivots.length := by rw [hinv.pivots_len]; exact hr
    let p := st.pivots[(r : ℕ)]'hi
    have hp_mem : p ∈ st.pivots := List.getElem_mem hi
    have hp_r : p.1 = r := Fin.ext (hinv.pivots_row (r : ℕ) hi)
    have hp_mem' : (r, p.2) ∈ st.pivots := by rwa [← hp_r]
    have hpc_ne : p.2 ≠ cStar := fun h => hc_free (List.mem_map.mpr ⟨p, hp_mem, h⟩)
    have hterm : ∀ j : Fin C,
        st.mat r j * rrefFreeVec st cStar j =
          if j = cStar then st.mat r cStar
          else if j = p.2 then -st.mat r cStar else 0 := fun j => by
      by_cases hjc : j = cStar
      · subst hjc; simp [rrefFreeVec]
      · simp only [hjc, ↓reduceIte, rrefFreeVec]
        cases hpj : pivotRowOfCol st j with
        | none =>
          have hne : j ≠ p.2 := fun h => by
            subst h; have := pivotRowOfCol_eq_some_of_mem hinv hp_mem'; simp [hpj] at this
          simp [hne]
        | some r' =>
          have hmem' := pivotRowOfCol_some_mem hpj
          rw [hinv.pivot_unit (r', j) hmem' r]
          by_cases hrr' : r = r'
          · subst hrr'
            have hjp : j = p.2 := by
              obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp hmem'
              have hir : i' = (r : ℕ) := by
                have := hinv.pivots_row i' hi'; rw [hget'] at this; exact this.symm
              subst hir
              have : (r, j) = p := hget'.symm
              exact congrArg Prod.snd this
            simp [hjp]
          · have hjp : j ≠ p.2 := fun h => by
              subst h
              have h1 := pivotRowOfCol_eq_some_of_mem hinv hp_mem'
              rw [hpj] at h1
              exact hrr' (Option.some.inj h1).symm
            rw [ite_eq_right hrr', zero_mul, ite_eq_right hjp]
    change ∑ j : Fin C, st.mat r j * rrefFreeVec st cStar j = 0
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cStar)]
    simp only [↓reduceIte]
    have hrest : (∑ j ∈ Finset.univ.erase cStar,
        if j = cStar then st.mat r cStar else if j = p.2 then -st.mat r cStar else 0) =
        -st.mat r cStar := by
      rw [Finset.sum_eq_single p.2]
      · simp [hpc_ne]
      · intro j hj hjp
        have hjc : j ≠ cStar := (Finset.mem_erase.mp hj).1
        simp [hjc, hjp]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hpc_ne, Finset.mem_univ _⟩) hnot
    rw [hrest, add_neg_cancel]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) < elimCols
    · rw [hinv.zero_below r j (by omega) hj, zero_mul]
    · have hne : j ≠ cStar := fun h => by subst h; omega
      have hfree : j ∉ st.pivots.map Prod.snd := fun hm => by
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        have := hinv.pivots_col_lt p hp; subst hpe; omega
      rw [rrefFreeVec_other_free hne hfree, mul_zero]

/-- Particular solution vector for an augmented system `[B | rhs]` (`C = K + 1`, `elimCols = K`). -/
@[expose] def rrefPartSol {F : Type*} [Zero F] {R K : ℕ} (st : RrefState F R (K + 1)) :
    Fin K → F := fun j =>
  match pivotRowOfCol st (Fin.castSucc j) with
  | some r => st.mat r (Fin.last K)
  | none => 0

/-- Exact affine characterization of solutions to `B *ᵥ x = rhs`: if `st = matRref aug K` where
`aug` places `B` in columns `0 .. K - 1` and `-rhs` in column `K`, then every solution `x`
decomposes into the particular solution plus a linear combination of the free-column kernel
vectors. -/
theorem matRref_affine_decomp {F : Type*} [Field F] [DecidableEq F] {R K : ℕ}
    (B : Fin R → Fin K → F) (rhs : Fin R → F)
    (x : Fin K → F) (hsol : ∀ r : Fin R, ∑ j : Fin K, B r j * x j = rhs r) :
    let aug : Fin R → Fin (K + 1) → F := fun r => Fin.snoc (B r) (-rhs r)
    let st := matRref aug K (Nat.le_succ K)
    ∀ j : Fin K,
      x j = (match pivotRowOfCol st (Fin.castSucc j) with
              | some r => -st.mat r (Fin.last K)
              | none => 0) +
        ∑ c ∈ Finset.univ.filter (fun c : Fin K => Fin.castSucc c ∉ st.pivots.map Prod.snd),
          x c * rrefFreeVec st (Fin.castSucc c) (Fin.castSucc j) := by
  intro aug st j
  have hinv : RrefInv st K := matRref_inv aug (Nat.le_succ K)
  let xAug : Fin (K + 1) → F := Fin.snoc x 1
  have haug0 : ∀ r : Fin R, ∑ k : Fin (K + 1), aug r k * xAug k = 0 := fun r => by
    rw [Fin.sum_univ_castSucc]
    simp only [aug, xAug, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    rw [hsol r, add_neg_cancel]
  have hst0 : ∀ r : Fin R, ∑ k : Fin (K + 1), st.mat r k * xAug k = 0 :=
    (matRref_hom_iff aug (Nat.le_succ K) xAug).mpr haug0
  cases hpj : pivotRowOfCol st (Fin.castSucc j) with
  | none =>
    have hj_free : Fin.castSucc j ∉ st.pivots.map Prod.snd := pivotRowOfCol_none_iff.mp hpj
    simp only [zero_add]
    rw [Finset.sum_eq_single j]
    · rw [rrefFreeVec_self, mul_one]
    · intro c _ hcj
      rw [rrefFreeVec_other_free (Fin.castSucc_injective K |>.ne hcj.symm) hj_free, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_free⟩) hnot
  | some r =>
    have hmem := pivotRowOfCol_some_mem hpj
    have hrow := hst0 r
    rw [Fin.sum_univ_castSucc] at hrow
    simp only [xAug, Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hrow
    have hsplit : ∑ c : Fin K, st.mat r (Fin.castSucc c) * x c =
        x j + ∑ c ∈ Finset.univ.filter (fun c : Fin K => Fin.castSucc c ∉ st.pivots.map Prod.snd),
          st.mat r (Fin.castSucc c) * x c := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : Fin K => Fin.castSucc c ∈ st.pivots.map Prod.snd)]
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [hinv.pivot_unit (r, Fin.castSucc j) hmem r, ite_eq_left rfl, one_mul]
      · intro c hc hcj
        have hcm : Fin.castSucc c ∈ st.pivots.map Prod.snd := (Finset.mem_filter.mp hc).2
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hcm
        rw [← hpe, hinv.pivot_unit p hp r]
        have hrne : r ≠ p.1 := fun h => by
          obtain ⟨i₁, hi₁, hg₁⟩ := List.mem_iff_getElem.mp hmem
          obtain ⟨i₂, hi₂, hg₂⟩ := List.mem_iff_getElem.mp hp
          have hi1 : i₁ = (r : ℕ) := by
            have := hinv.pivots_row i₁ hi₁; rw [hg₁] at this; exact this.symm
          have hi2 : i₂ = (p.1 : ℕ) := by
            have := hinv.pivots_row i₂ hi₂; rw [hg₂] at this; exact this.symm
          have hi_eq : i₁ = i₂ := by rw [hi1, hi2, h]
          have hpeq : (r, Fin.castSucc j) = p := by subst hi_eq; rw [← hg₁, hg₂]
          exact hcj (Fin.castSucc_injective K (hpe.symm.trans (congrArg Prod.snd hpeq).symm))
        rw [ite_eq_right hrne, zero_mul]
      · intro hnot
        have hj_in : Fin.castSucc j ∈ st.pivots.map Prod.snd :=
          List.mem_map.mpr ⟨(r, Fin.castSucc j), hmem, rfl⟩
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_in⟩) hnot
    rw [hsplit] at hrow
    have hrhs_term : ∑ c ∈ Finset.univ.filter
        (fun c : Fin K => Fin.castSucc c ∉ st.pivots.map Prod.snd),
          x c * rrefFreeVec st (Fin.castSucc c) (Fin.castSucc j) =
        -(∑ c ∈ Finset.univ.filter
          (fun c : Fin K => Fin.castSucc c ∉ st.pivots.map Prod.snd),
            st.mat r (Fin.castSucc c) * x c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hfree := (Finset.mem_filter.mp hc).2
      have hne : Fin.castSucc j ≠ Fin.castSucc c := fun h =>
        hfree (h ▸ List.mem_map.mpr ⟨(r, Fin.castSucc j), hmem, rfl⟩)
      simp only [rrefFreeVec, hne, ↓reduceIte, hpj]
      ring
    rw [hrhs_term]
    exact eq_add_neg_of_add_eq (eq_neg_of_add_eq_zero_left (by linear_combination hrow))

/-- The free-column kernel vectors are linearly independent, so `#freeCols ≤ finrank (ker B)`. -/
theorem card_freeCols_le_finrank_ker {F : Type*} [Field F] [DecidableEq F] {R K : ℕ}
    (B : Fin R → Fin K → F) :
    (Finset.univ.filter (fun c : Fin K =>
      c ∉ (matRref B K le_rfl).pivots.map Prod.snd)).card ≤
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (Matrix.of B))) := by
  set st := matRref B K le_rfl
  set freeS := Finset.univ.filter (fun c : Fin K => c ∉ st.pivots.map Prod.snd)
  let v : ↥freeS → LinearMap.ker (Matrix.mulVecLin (Matrix.of B)) := fun c =>
    ⟨rrefFreeVec st c.1, by
      rw [LinearMap.mem_ker]
      ext r
      change ∑ j : Fin K, B r j * rrefFreeVec st c.1 j = 0
      exact rrefFreeVec_mem_ker B le_rfl c.1.2 (Finset.mem_filter.mp c.2).2 r⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have h0 : ∑ i : ↥freeS, g i * (v i).1 c.1 = 0 := by
      have h1 := congrFun (congrArg Subtype.val hg) c.1
      simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] using h1
    rw [Finset.sum_eq_single c] at h0
    · simpa [v, rrefFreeVec_self] using h0
    · intro c' _ hne
      have hne1 : c.1 ≠ c'.1 := fun h => hne (Subtype.ext h.symm)
      rw [show (v c').1 c.1 = 0 from
        rrefFreeVec_other_free hne1 (Finset.mem_filter.mp c.2).2, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  simpa [Fintype.card_coe] using hli.fintype_card_le_finrank

end CslibFrontier.Foundations.LinearAlgebra.Matrix
