/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Domich–Kannan–Trotter Modulo-`D` Lower-Triangular Hermite Normal Form

This module implements and verifies a polynomial-time decision procedure `hnfDecide n D cols target`
for integer lattice membership modulo a positive integer modulus `D`:
`target ∈ span_ℤ(cols) + D • ℤ^n`.

Every intermediate matrix column and residual vector maintains entries bounded by `D` (`O(n log D)`
bits per column, `O(n² log D)` total state size), avoiding intermediate coefficient swell while
retaining exact lattice equivalence via unimodular `2 × 2` extended-Euclidean column updates.
-/

public section

namespace CslibFrontier.Computability.PolyTime.LinearAlgebra

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Lattice span modulo `D` -/

/-- Membership of `v : Fin n → ℤ` in `span_ℤ(cols) + D • ℤ^n`. -/
@[expose] def InLatticeMod (n D : ℕ) (cols : List (List ℕ)) (v : Fin n → ℤ) : Prop :=
  ∃ (coeffs : List ℤ) (q : Fin n → ℤ),
    ∀ r : Fin n,
      v r = ((coeffs.zip cols).map fun p => p.1 * ((p.2.getD r.1 0 : ℕ) : ℤ)).sum +
        (D : ℤ) * q r

private theorem sum_zip_eq_finset_sum (coeffs : List ℤ) (cols : List (List ℕ)) (r : ℕ) :
    ((coeffs.zip cols).map fun p => p.1 * ((p.2.getD r 0 : ℕ) : ℤ)).sum =
      ∑ i : Fin cols.length, coeffs.getD i.1 0 * (((cols[i.1]'i.isLt).getD r 0 : ℕ) : ℤ) := by
  induction cols generalizing coeffs with
  | nil => simp
  | cons col cols' ih =>
    cases coeffs with
    | nil =>
      simp only [List.zip_nil_left, List.map_nil, List.sum_nil, List.length_cons,
        Fin.sum_univ_succ, List.getD_nil, zero_mul, zero_add]
      have h := ih []
      simp only [List.zip_nil_left, List.map_nil, List.sum_nil, List.getD_nil, zero_mul] at h
      exact h
    | cons a cs =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
        List.getD_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih cs]

theorem inLatticeMod_of_mod_eq {n D : ℕ} {cols : List (List ℕ)} {v w : Fin n → ℤ}
    (h : ∀ r : Fin n, v r ≡ w r [ZMOD (D : ℤ)]) :
    InLatticeMod n D cols v ↔ InLatticeMod n D cols w := by
  suffices key : ∀ u₁ u₂ : Fin n → ℤ, (∀ r, u₁ r ≡ u₂ r [ZMOD (D : ℤ)]) →
      InLatticeMod n D cols u₁ → InLatticeMod n D cols u₂ by
    exact ⟨key v w h, key w v fun r => (h r).symm⟩
  intro u₁ u₂ hu ⟨coeffs, q, hq⟩
  choose k hk using fun r => (Int.modEq_iff_dvd.1 (hu r))
  refine ⟨coeffs, fun r => q r + k r, fun r => ?_⟩
  have hr := hq r
  have hkr := hk r
  linarith

theorem inLatticeMod_zero {n D : ℕ} {cols : List (List ℕ)} :
    InLatticeMod n D cols 0 :=
  ⟨[], 0, fun _ => by simp⟩

theorem inLatticeMod_add {n D : ℕ} {cols : List (List ℕ)} {v w : Fin n → ℤ}
    (hv : InLatticeMod n D cols v) (hw : InLatticeMod n D cols w) :
    InLatticeMod n D cols (v + w) := by
  obtain ⟨c₁, q₁, h₁⟩ := hv
  obtain ⟨c₂, q₂, h₂⟩ := hw
  refine ⟨(List.range cols.length).map (fun i => c₁.getD i 0 + c₂.getD i 0), q₁ + q₂, fun r => ?_⟩
  have hr1 := h₁ r
  have hr2 := h₂ r
  rw [sum_zip_eq_finset_sum] at hr1 hr2 ⊢
  have hsum : (∑ i : Fin cols.length,
      ((List.range cols.length).map (fun j => c₁.getD j 0 + c₂.getD j 0)).getD i.1 0 *
        ((cols[i.1].getD r.1 0 : ℕ) : ℤ)) =
      (∑ i : Fin cols.length, c₁.getD i.1 0 * ((cols[i.1].getD r.1 0 : ℕ) : ℤ)) +
      (∑ i : Fin cols.length, c₂.getD i.1 0 * ((cols[i.1].getD r.1 0 : ℕ) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    ring
  rw [hsum]
  simp only [Pi.add_apply]
  linarith

theorem inLatticeMod_smul {n D : ℕ} {cols : List (List ℕ)} {v : Fin n → ℤ} (k : ℤ)
    (hv : InLatticeMod n D cols v) : InLatticeMod n D cols (fun r => k * v r) := by
  obtain ⟨coeffs, q, hq⟩ := hv
  refine ⟨coeffs.map (k * ·), fun r => k * q r, fun r => ?_⟩
  have hr := hq r
  rw [sum_zip_eq_finset_sum] at hr ⊢
  have hsum : (∑ i : Fin cols.length,
      (coeffs.map (k * ·)).getD i.1 0 * ((cols[i.1].getD r.1 0 : ℕ) : ℤ)) =
      k * ∑ i : Fin cols.length, coeffs.getD i.1 0 * ((cols[i.1].getD r.1 0 : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < coeffs.length
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
      ring
    · rw [List.getD_eq_default _ _ (by simp [not_lt.1 hi]),
        List.getD_eq_default _ _ (not_lt.1 hi)]
      ring
  dsimp only
  rw [hsum, hr]
  ring

theorem inLatticeMod_of_mem {n D : ℕ} {cols : List (List ℕ)} {col : List ℕ}
    (hmem : col ∈ cols) : InLatticeMod n D cols (fun r => (col.getD r.1 0 : ℤ)) := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨List.replicate idx 0 ++ [1], 0, fun r => ?_⟩
  rw [sum_zip_eq_finset_sum]
  have hsum : (∑ i : Fin cols.length,
      (List.replicate idx (0 : ℤ) ++ [1]).getD i.1 0 * ((cols[i.1].getD r.1 0 : ℕ) : ℤ)) =
      ((cols[idx]).getD r.1 0 : ℤ) := by
    rw [Finset.sum_eq_single ⟨idx, hidx⟩]
    · have hlen : idx < (List.replicate idx (0 : ℤ) ++ [1]).length := by simp
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_right (by simp)]
      simp
    · intro b _ hb
      have hne : b.1 ≠ idx := fun h => hb (Fin.ext h)
      by_cases hlt : b.1 < idx
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hlt])]
        simp
      · have hgt : idx < b.1 := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
        rw [List.getD_eq_default _ _ (by simp; omega)]
        simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp

theorem inLatticeMod_col_range {n D : ℕ} {cols : List (List ℕ)}
    {c : ℕ} (hc : c < cols.length) :
    InLatticeMod n D cols (fun r => ((cols.getD c []).getD r.1 0 : ℤ)) := by
  rw [List.getD_eq_getElem _ _ hc]
  exact inLatticeMod_of_mem (List.getElem_mem hc)

theorem inLatticeMod_of_sublist_span {n D : ℕ} {cols₁ cols₂ : List (List ℕ)}
    (hgen : ∀ col ∈ cols₁, InLatticeMod n D cols₂ (fun r => (col.getD r.1 0 : ℤ)))
    {v : Fin n → ℤ} (hv : InLatticeMod n D cols₁ v) :
    InLatticeMod n D cols₂ v := by
  obtain ⟨coeffs, q, hq⟩ := hv
  have hsum_mem : InLatticeMod n D cols₂ fun r =>
      ((coeffs.zip cols₁).map fun p => p.1 * ((p.2.getD r.1 0 : ℕ) : ℤ)).sum := by
    clear hq
    induction coeffs generalizing cols₁ with
    | nil => exact inLatticeMod_zero
    | cons a cs ih =>
      cases cols₁ with
      | nil => exact inLatticeMod_zero
      | cons col cols₁' =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        exact inLatticeMod_add (inLatticeMod_smul a (hgen col List.mem_cons_self))
          (ih fun c hc => hgen c (List.mem_cons_of_mem col hc))
  obtain ⟨c', q', hc'⟩ := hsum_mem
  refine ⟨c', fun r => q' r + q r, fun r => ?_⟩
  have hcr := hc' r
  dsimp only at hcr
  rw [hq r, hcr]
  ring

private theorem inLatticeMod_multiples_D {n D : ℕ} {cols : List (List ℕ)} {v : Fin n → ℤ}
    (hv : ∀ r : Fin n, (D : ℤ) ∣ v r) : InLatticeMod n D cols v := by
  choose q hq using hv
  exact ⟨[], q, fun r => by simp [hq r]⟩

/-! ### Modulo-`D` HNF algorithm -/

/-- Initial lower-triangular HNF matrix `D • I_n`. -/
@[expose] def initHNF (n D : ℕ) : List (List ℕ) :=
  (List.range n).map fun c => (List.range n).map fun r => if r == c then D else 0

theorem initHNF_eq (n D : ℕ) :
    initHNF n D =
      (List.range n).map fun c => (List.range n).map fun r => if r == c then D else 0 :=
  rfl

/-- Single column-reduction step of DKT mod-`D` HNF at pivot row/column `c`. -/
@[expose] def hnfColStep (D : ℕ) (st : List (List ℕ) × List ℕ) (c : ℕ) :
    List (List ℕ) × List ℕ :=
  let L := st.1
  let w := st.2
  let colC := L.getD c []
  let a := colC.getD c 0
  let b := w.getD c 0
  if b == 0 || D == 0 || !decide (c < L.length) then (L, w)
  else
    let g := Nat.gcd a b
    let a' := a / g
    let b' := b / g
    let u := BinaryGcd.modInv b' a'
    let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
    let colC' := (List.range L.length).map fun r =>
      if r == c then g
      else ((v * ((colC.getD r 0 : ℕ) : ℤ) + (u : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
    let w' := (List.range L.length).map fun r =>
      ((-((b' : ℤ)) * ((colC.getD r 0 : ℕ) : ℤ) +
        (a' : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
    let L' := L.take c ++ [colC'] ++ L.drop (c + 1)
    (L', w')

theorem hnfColStep_eq (D : ℕ) (st : List (List ℕ) × List ℕ) (c : ℕ) :
    hnfColStep D st c =
      let L := st.1
      let w := st.2
      let colC := L.getD c []
      let a := colC.getD c 0
      let b := w.getD c 0
      if b == 0 || D == 0 || !decide (c < L.length) then (L, w)
      else
        let g := Nat.gcd a b
        let a' := a / g
        let b' := b / g
        let u := BinaryGcd.modInv b' a'
        let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
        let colC' := (List.range L.length).map fun r =>
          if r == c then g
          else ((v * ((colC.getD r 0 : ℕ) : ℤ) + (u : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) %
            (D : ℤ)).toNat
        let w' := (List.range L.length).map fun r =>
          ((-((b' : ℤ)) * ((colC.getD r 0 : ℕ) : ℤ) +
            (a' : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
        let L' := L.take c ++ [colC'] ++ L.drop (c + 1)
        (L', w') :=
  rfl

/-- Insert one generator column `w` into the mod-`D` HNF `L`. -/
@[expose] def insertCol (n D : ℕ) (L : List (List ℕ)) (w : List ℕ) : List (List ℕ) :=
  ((List.range n).foldl (hnfColStep D) (L, w)).1

/-- Build the mod-`D` lower-triangular HNF of generator columns `cols`. -/
@[expose] def buildHNF (n D : ℕ) (cols : List (List ℕ)) : List (List ℕ) :=
  cols.foldl (insertCol n D) (initHNF n D)

/-- Single coordinate check/elimination step against lower-triangular HNF `L`. -/
@[expose] def reduceStep (D : ℕ) (L : List (List ℕ)) (st : Bool × List ℕ) (c : ℕ) :
    Bool × List ℕ :=
  if !st.1 || D == 0 || !decide (c < L.length) then st
  else
    let colC := L.getD c []
    let a := colC.getD c 0
    let b := st.2.getD c 0
    if b % a != 0 then (false, st.2)
    else
      let q := b / a
      (true, (List.range L.length).map fun r =>
        ((((st.2.getD r 0 : ℕ) : ℤ) - (q : ℤ) * ((colC.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat)

theorem reduceStep_eq (D : ℕ) (L : List (List ℕ)) (st : Bool × List ℕ) (c : ℕ) :
    reduceStep D L st c =
      if !st.1 || D == 0 || !decide (c < L.length) then st
      else
        let colC := L.getD c []
        let a := colC.getD c 0
        let b := st.2.getD c 0
        if b % a != 0 then (false, st.2)
        else
          let q := b / a
          (true, (List.range L.length).map fun r =>
            ((((st.2.getD r 0 : ℕ) : ℤ) - (q : ℤ) * ((colC.getD r 0 : ℕ) : ℤ)) %
              (D : ℤ)).toNat) :=
  rfl

/-- Decide modulo-`D` lattice span membership of `target` in `cols`. -/
@[expose] def hnfDecide (n D : ℕ) (cols : List (List ℕ)) (target : List ℕ) : Bool :=
  let L := buildHNF n D cols
  ((List.range n).foldl (reduceStep D L) (true, target)).1

theorem hnfDecide_eq (n D : ℕ) (cols : List (List ℕ)) (target : List ℕ) :
    hnfDecide n D cols target =
      let L := buildHNF n D cols
      ((List.range n).foldl (reduceStep D L) (true, target)).1 :=
  rfl

/-! ### Correctness invariants for DKT modulo-`D` HNF -/

private structure ValidHNF (n D : ℕ) (cols : List (List ℕ)) (L : List (List ℕ)) : Prop where
  len : L.length = n
  col_len : ∀ c < n, (L.getD c []).length = n
  lower_zero : ∀ c < n, ∀ r < c, (L.getD c []).getD r 0 = 0
  diag_pos : ∀ c < n, 1 ≤ (L.getD c []).getD c 0
  diag_dvd : ∀ c < n, (L.getD c []).getD c 0 ∣ D
  entries_le : ∀ c < n, ∀ r < n, (L.getD c []).getD r 0 ≤ D
  span_L_sub_cols : ∀ c < n, InLatticeMod n D cols (fun r => ((L.getD c []).getD r 0 : ℤ))
  span_cols_sub_L : ∀ col ∈ cols, InLatticeMod n D L (fun r => (col.getD r 0 : ℤ))
  closure : ∀ c < n, InLatticeMod n D (L.drop (c + 1))
    (fun r => (((D / (L.getD c []).getD c 0 : ℕ) : ℤ) * ((L.getD c []).getD r 0 : ℤ)))

private theorem getD_initHNF (n D c r : ℕ) (hc : c < n) (hr : r < n) :
    ((initHNF n D).getD c []).getD r 0 = if r = c then D else 0 := by
  dsimp only [initHNF]
  have hcol : List.getD
      ((List.range n).map fun c => (List.range n).map fun r => if r == c then D else 0)
      c [] = (List.range n).map fun r => if r == c then D else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getElem_range]
  rw [hcol, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
  simp [beq_iff_eq]

private theorem validHNF_init {n D : ℕ} (hD : 0 < D) :
    ValidHNF n D [] (initHNF n D) := by
  refine
    { len := by simp [initHNF]
      col_len := fun c hc => by
        dsimp only [initHNF]
        rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, List.getElem_range]
        simp
      lower_zero := fun c hc r hrc => by
        rw [getD_initHNF n D c r hc (hrc.trans hc)]
        split_ifs with h
        · omega
        · rfl
      diag_pos := fun c hc => by
        rw [getD_initHNF n D c c hc hc]
        simp only [↓reduceIte]
        exact hD
      diag_dvd := fun c hc => by
        rw [getD_initHNF n D c c hc hc]
        simp
      entries_le := fun c hc r hr => by
        rw [getD_initHNF n D c r hc hr]
        split_ifs <;> omega
      span_L_sub_cols := fun c hc => inLatticeMod_multiples_D fun r => by
        rw [getD_initHNF n D c r.1 hc r.isLt]
        split_ifs <;> simp
      span_cols_sub_L := fun col hcol => by simp at hcol
      closure := fun c hc => by
        have hdiag : ((initHNF n D).getD c []).getD c 0 = D := by
          rw [getD_initHNF n D c c hc hc]
          simp
        rw [hdiag, Nat.div_self hD]
        exact inLatticeMod_multiples_D fun r => by
          rw [getD_initHNF n D c r.1 hc r.isLt]
          split_ifs <;> simp }

private theorem getD_set_slice {α : Type*} (L : List α) {c : ℕ} (hc : c < L.length) (x : α)
    (d : α) (j : ℕ) :
    (L.take c ++ [x] ++ L.drop (c + 1)).getD j d = if j = c then x else L.getD j d := by
  have hset : L.take c ++ [x] ++ L.drop (c + 1) = L.set c x := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd hc h),
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hset]
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
      List.getElem_set]
    by_cases hcj : c = j
    · simp [hcj]
    · simp [hcj, Ne.symm hcj]
  · have hne : j ≠ c := by omega
    rw [List.getD_eq_default _ _ (by simpa using not_lt.1 hj),
      List.getD_eq_default _ _ (not_lt.1 hj)]
    split_ifs with h
    · exact absurd h hne
    · rfl

private theorem drop_set_slice {α : Type*} (L : List α) {c k : ℕ} (hc : c < L.length) (x : α)
    (hk : c + 1 ≤ k) :
    (L.take c ++ [x] ++ L.drop (c + 1)).drop k = L.drop k := by
  have hset : L.take c ++ [x] ++ L.drop (c + 1) = L.set c x := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd hc h),
      List.append_assoc, List.cons_append, List.nil_append]
  rw [hset]
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [List.getElem_drop]
  rw [List.getElem_set_ne]
  omega

private theorem bezout_modInv_eq {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    let g := Nat.gcd a b
    let a' := a / g
    let b' := b / g
    let u := BinaryGcd.modInv b' a'
    let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
    (b' : ℤ) * (u : ℤ) + (a' : ℤ) * v = 1 := by
  intro g a' b' u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha' : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hcop : Nat.Coprime b' a' := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_div_gcd_div_gcd hg
  have hmod : b' * u ≡ 1 [MOD a'] := BinaryGcd.mul_modInv_modEq_one ha' hcop
  by_cases hbu : b' * u = 0
  · have hv : v = 1 := by simp [v, hbu]
    rw [hbu] at hmod
    have ha1 : a' = 1 := Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.1 hmod.symm)
    rw [hv, ha1]
    norm_cast
    simp [hbu]
  · have h1 : 1 ≤ b' * u := Nat.pos_of_ne_zero hbu
    have hbu_ne : (b' * u == 0) = false := beq_false_of_ne hbu
    have hv : v = -(((b' * u - 1) / a' : ℕ) : ℤ) := by
      simp [v, hbu_ne]
    have hdvd : a' ∣ (b' * u - 1) := (Nat.modEq_iff_dvd' h1).1 hmod.symm
    have hmul := Nat.mul_div_cancel' hdvd
    rw [hv]
    have hmulZ : ((a' : ℤ) * (((b' * u - 1) / a' : ℕ) : ℤ)) = ((b' * u - 1 : ℕ) : ℤ) := by
      exact_mod_cast hmul
    calc
      (b' : ℤ) * (u : ℤ) + (a' : ℤ) * (-(((b' * u - 1) / a' : ℕ) : ℤ))
          = (b' * u : ℤ) - ((a' : ℤ) * (((b' * u - 1) / a' : ℕ) : ℤ)) := by ring
      _ = (b' * u : ℤ) - ((b' * u - 1 : ℕ) : ℤ) := by rw [hmulZ]
      _ = 1 := by omega

private structure ValidInsertPrefix (n D : ℕ) (cols₀ : List (List ℕ)) (w₀ : List ℕ)
    (L₀ : List (List ℕ)) (k : ℕ) (st : List (List ℕ) × List ℕ) : Prop where
  len : st.1.length = n
  col_len : ∀ c < n, (st.1.getD c []).length = n
  lower_zero : ∀ c < n, ∀ r < c, (st.1.getD c []).getD r 0 = 0
  diag_pos : ∀ c < n, 1 ≤ (st.1.getD c []).getD c 0
  diag_dvd : ∀ c < n, (st.1.getD c []).getD c 0 ∣ D
  entries_le : ∀ c < n, ∀ r < n, (st.1.getD c []).getD r 0 ≤ D
  span_L_sub : ∀ c < n, InLatticeMod n D (cols₀ ++ [w₀]) (fun r => ((st.1.getD c []).getD r 0 : ℤ))
  span_w_sub : InLatticeMod n D (cols₀ ++ [w₀]) (fun r => (st.2.getD r.1 0 : ℤ))
  span_cols_sub : ∀ col ∈ cols₀ ++ [w₀],
    InLatticeMod n D (st.1 ++ [st.2]) (fun r => (col.getD r 0 : ℤ))
  drop_eq : st.1.drop k = L₀.drop k
  w_len : st.2.length = n
  w_lt : ∀ r < n, st.2.getD r 0 < D
  w_zero : ∀ r < k, st.2.getD r 0 = 0
  closure_hi : ∀ c, k ≤ c → c < n → InLatticeMod n D (st.1.drop (c + 1))
    (fun r => (((D / (st.1.getD c []).getD c 0 : ℕ) : ℤ) * ((st.1.getD c []).getD r 0 : ℤ)))
  closure_lo : ∀ c < k, c < n → InLatticeMod n D (st.1.drop (c + 1) ++ [st.2])
    (fun r => (((D / (st.1.getD c []).getD c 0 : ℕ) : ℤ) * ((st.1.getD c []).getD r 0 : ℤ)))

private theorem validInsertPrefix_step {n D k : ℕ} (hD : 0 < D) {cols₀ : List (List ℕ)}
    {w₀ : List ℕ} {L₀ : List (List ℕ)} (hk : k < n) {st : List (List ℕ) × List ℕ}
    (hinv : ValidInsertPrefix n D cols₀ w₀ L₀ k st) :
    ValidInsertPrefix n D cols₀ w₀ L₀ (k + 1) (hnfColStep D st k) := by
  let L := st.1
  let w := st.2
  have hkL : k < L.length := hinv.len.symm ▸ hk
  dsimp only [hnfColStep]
  have hD0 : (D == 0) = false := beq_false_of_ne hD.ne'
  have hcL_eq : decide (k < L.length) = true := decide_eq_true hkL
  by_cases hbw : w.getD k 0 = 0
  · simp only [L, w, hbw, beq_self_eq_true, hD0, hcL_eq, Bool.not_true, Bool.or_false,
      ↓reduceIte]
    have hdrop1 : L.drop (k + 1) = L₀.drop (k + 1) := by
      have h := congrArg (List.drop 1) hinv.drop_eq
      simpa [List.drop_drop, Nat.add_comm] using h
    refine
      { len := hinv.len
        col_len := hinv.col_len
        lower_zero := hinv.lower_zero
        diag_pos := hinv.diag_pos
        diag_dvd := hinv.diag_dvd
        entries_le := hinv.entries_le
        drop_eq := hdrop1
        w_len := hinv.w_len
        w_lt := hinv.w_lt
        w_zero := fun r hr => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · exact hinv.w_zero r hlt
          · exact hbw
        span_L_sub := hinv.span_L_sub
        span_w_sub := hinv.span_w_sub
        span_cols_sub := hinv.span_cols_sub
        closure_hi := fun c hck hcn => hinv.closure_hi c (by omega) hcn
        closure_lo := fun c hck hcn => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hck with hlt | rfl
          · exact hinv.closure_lo c hlt hcn
          · exact inLatticeMod_of_sublist_span
              (fun col hcol => inLatticeMod_of_mem (List.mem_append_left [w] hcol))
              (hinv.closure_hi c le_rfl hcn) }
  · have hbw_ne : (w.getD k 0 == 0) = false := beq_false_of_ne hbw
    simp only [L, w, hbw_ne, hD0, hcL_eq, Bool.not_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    set colK := L.getD k []
    set a := colK.getD k 0
    set b := w.getD k 0
    have ha_pos : 0 < a := hinv.diag_pos k hk
    have ha_dvd : a ∣ D := hinv.diag_dvd k hk
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hbw
    have hb_lt : b < D := hinv.w_lt k hk
    set g := Nat.gcd a b
    set a' := a / g
    set b' := b / g
    set u := BinaryGcd.modInv b' a'
    let v : ℤ := if b' * u == 0 then 1 else -(((b' * u - 1) / a' : ℕ) : ℤ)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_dvd_D : g ∣ D := hg_dvd_a.trans ha_dvd
    have hg_le_b : g ≤ b := Nat.gcd_le_right a hb_pos
    have hg_lt_D : g < D := hg_le_b.trans_lt hb_lt
    have hbez : (b' : ℤ) * (u : ℤ) + (a' : ℤ) * v = 1 := bezout_modInv_eq ha_pos hb_pos
    have ha_eq : a = a' * g := (Nat.div_mul_cancel hg_dvd_a).symm
    have hb_eq : b = b' * g := (Nat.div_mul_cancel hg_dvd_b).symm
    let colK' := (List.range L.length).map fun r =>
      if r == k then g
      else ((v * ((colK.getD r 0 : ℕ) : ℤ) + (u : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
    let w' := (List.range L.length).map fun r =>
      ((-((b' : ℤ)) * ((colK.getD r 0 : ℕ) : ℤ) +
        (a' : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
    let L' := L.take k ++ [colK'] ++ L.drop (k + 1)
    have hL'_len : L'.length = n := by
      have hset : L' = L.set k colK' := by
        rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.2 (fun h => absurd hkL h)]
        simp [L']
      rw [hset, List.length_set, hinv.len]
    have hLlen : L.length = n := hinv.len
    have hcolK'_len : colK'.length = n := by simp [colK', hLlen]
    have hw'_len : w'.length = n := by simp [w', hLlen]
    have hcolK'_get : ∀ r < n, colK'.getD r 0 = if r = k then g else
        ((v * ((colK.getD r 0 : ℕ) : ℤ) + (u : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat := by
      intro r hr
      rw [List.getD_eq_getElem _ _ (hcolK'_len.symm ▸ hr), List.getElem_map,
        List.getElem_range]
      simp [beq_iff_eq]
    have hw'_get : ∀ r < n, w'.getD r 0 =
        ((-((b' : ℤ)) * ((colK.getD r 0 : ℕ) : ℤ) +
          (a' : ℤ) * ((w.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat := by
      intro r hr
      rw [List.getD_eq_getElem _ _ (hw'_len.symm ▸ hr), List.getElem_map,
        List.getElem_range]
    have hL'_get : ∀ c, L'.getD c [] = if c = k then colK' else L.getD c [] :=
      getD_set_slice L hkL colK' []
    have hcolK'_mod : ∀ r : Fin n,
        (colK'.getD r.1 0 : ℤ) ≡
          v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
      intro r
      rw [hcolK'_get r.1 r.isLt]
      split_ifs with hrk
      · subst hrk
        change (g : ℤ) ≡ v * (a : ℤ) + (u : ℤ) * (b : ℤ) [ZMOD (D : ℤ)]
        have hlin : v * (a : ℤ) + (u : ℤ) * (b : ℤ) = (g : ℤ) := by
          have haZ : (a : ℤ) = (a' : ℤ) * (g : ℤ) := by exact_mod_cast ha_eq
          have hbZ : (b : ℤ) = (b' : ℤ) * (g : ℤ) := by exact_mod_cast hb_eq
          rw [haZ, hbZ]
          linear_combination (g : ℤ) * hbez
        rw [hlin]
      · have hnn : 0 ≤ (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) % (D : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.2 hD.ne')
        rw [Int.toNat_of_nonneg hnn]
        exact Int.mod_modEq _ _
    have hw'_mod : ∀ r : Fin n,
        (w'.getD r.1 0 : ℤ) ≡
          -((b' : ℤ)) * (colK.getD r.1 0 : ℤ) + (a' : ℤ) * (w.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
      intro r
      rw [hw'_get r.1 r.isLt]
      have hnn : 0 ≤ (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) +
          (a' : ℤ) * (w.getD r.1 0 : ℤ)) % (D : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.2 hD.ne')
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have hdrop1 : L'.drop (k + 1) = L₀.drop (k + 1) := by
      rw [drop_set_slice L hkL colK' le_rfl]
      have h := congrArg (List.drop 1) hinv.drop_eq
      simpa [List.drop_drop, Nat.add_comm] using h
    have hdrop_lt : ∀ c, c < k →
        ∀ col ∈ L.drop (c + 1) ++ [w],
          InLatticeMod n D (L'.drop (c + 1) ++ [w']) (fun r => (col.getD r.1 0 : ℤ)) := by
      intro c hck col hcol
      have hpair_K_gen : ∀ xs : List (List ℕ), colK' ∈ xs → w' ∈ xs →
          InLatticeMod n D xs (fun r => (colK.getD r.1 0 : ℤ)) := by
        intro xs hmem_colK' hmem_w'
        have hlin : ∀ r : Fin n,
            (colK.getD r.1 0 : ℤ) ≡
              (a' : ℤ) * (colK'.getD r.1 0 : ℤ) +
                (-(u : ℤ)) * (w'.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
          intro r
          have hadd := ((hcolK'_mod r).mul_left (a' : ℤ)).add ((hw'_mod r).mul_left (-(u : ℤ)))
          have hid : (a' : ℤ) * (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) +
              (-(u : ℤ)) * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) +
                (a' : ℤ) * (w.getD r.1 0 : ℤ)) =
              (colK.getD r.1 0 : ℤ) := by
            linear_combination (colK.getD r.1 0 : ℤ) * hbez
          rw [hid] at hadd
          exact hadd.symm
        exact (inLatticeMod_of_mod_eq hlin).2
          (inLatticeMod_add (inLatticeMod_smul (a' : ℤ) (inLatticeMod_of_mem hmem_colK'))
            (inLatticeMod_smul (-(u : ℤ)) (inLatticeMod_of_mem hmem_w')))
      have hpair_W_gen : ∀ xs : List (List ℕ), colK' ∈ xs → w' ∈ xs →
          InLatticeMod n D xs (fun r => (w.getD r.1 0 : ℤ)) := by
        intro xs hmem_colK' hmem_w'
        have hlin : ∀ r : Fin n,
            (w.getD r.1 0 : ℤ) ≡
              (b' : ℤ) * (colK'.getD r.1 0 : ℤ) + v * (w'.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
          intro r
          have hadd := ((hcolK'_mod r).mul_left (b' : ℤ)).add ((hw'_mod r).mul_left v)
          have hid : (b' : ℤ) * (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) +
              v * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) + (a' : ℤ) * (w.getD r.1 0 : ℤ)) =
              (w.getD r.1 0 : ℤ) := by
            linear_combination (w.getD r.1 0 : ℤ) * hbez
          rw [hid] at hadd
          exact hadd.symm
        exact (inLatticeMod_of_mod_eq hlin).2
          (inLatticeMod_add (inLatticeMod_smul (b' : ℤ) (inLatticeMod_of_mem hmem_colK'))
            (inLatticeMod_smul v (inLatticeMod_of_mem hmem_w')))
      simp only [List.mem_append, List.mem_singleton] at hcol
      rcases hcol with hcol | rfl
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hcol
        have hj' : j < L.length - (c + 1) := by simpa [List.length_drop] using hj
        have hjL : c + 1 + j < L.length := by omega
        rw [List.getElem_drop]
        by_cases hjk : c + 1 + j = k
        · have hcol_eq : L[c + 1 + j]'hjL = colK := by
            rw [← List.getD_eq_getElem L [] hjL, hjk]
          rw [hcol_eq]
          refine hpair_K_gen _ (List.mem_append_left [w'] ?_)
            (List.mem_append_right _ (List.mem_singleton.2 rfl))
          rw [List.mem_iff_getElem]
          refine ⟨k - (c + 1), by simp [hL'_len]; omega, ?_⟩
          have hk_idx : c + 1 + (k - (c + 1)) = k := by omega
          rw [List.getElem_drop, ← List.getD_eq_getElem L' [] (by rw [hL'_len, hk_idx]; exact hk),
            hk_idx, hL'_get k, ite_eq_left_iff.2 (fun h => absurd rfl h)]
        · refine inLatticeMod_of_mem (List.mem_append_left [w'] ?_)
          rw [List.mem_iff_getElem]
          refine ⟨j, by simp [hL'_len, hLlen] at *; omega, ?_⟩
          rw [List.getElem_drop]
          have hlt' : c + 1 + j < L'.length := by rw [hL'_len, ← hLlen]; omega
          rw [← List.getD_eq_getElem _ [] hlt', hL'_get (c + 1 + j),
            ite_eq_right_iff.2 (fun h => absurd h hjk)]
          rw [List.getD_eq_getElem _ [] hjL]
      · refine hpair_W_gen _ (List.mem_append_left [w'] ?_)
          (List.mem_append_right _ (List.mem_singleton.2 rfl))
        rw [List.mem_iff_getElem]
        refine ⟨k - (c + 1), by simp [hL'_len]; omega, ?_⟩
        have hk_idx : c + 1 + (k - (c + 1)) = k := by omega
        rw [List.getElem_drop, ← List.getD_eq_getElem L' [] (by rw [hL'_len, hk_idx]; exact hk),
          hk_idx, hL'_get k, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    refine
      { len := hL'_len
        col_len := fun c hc => by
          rw [hL'_get c]
          split_ifs
          · exact hcolK'_len
          · exact hinv.col_len c hc
        lower_zero := fun c hc r hrc => by
          rw [hL'_get c]
          split_ifs with hck
          · subst hck
            rw [hcolK'_get r (hrc.trans hc),
              ite_eq_right_iff.2 (fun h => absurd h (Nat.ne_of_lt hrc)),
              hinv.lower_zero c hc r hrc, hinv.w_zero r hrc]
            simp
          · exact hinv.lower_zero c hc r hrc
        diag_pos := fun c hc => by
          rw [hL'_get c]
          split_ifs with hck
          · subst hck
            rw [hcolK'_get c hc, ite_eq_left_iff.2 (fun h => absurd rfl h)]
            exact hg_pos
          · exact hinv.diag_pos c hc
        diag_dvd := fun c hc => by
          rw [hL'_get c]
          split_ifs with hck
          · subst hck
            rw [hcolK'_get c hc]
            simpa using hg_dvd_D
          · exact hinv.diag_dvd c hc
        entries_le := fun c hc r hr => by
          rw [hL'_get c]
          split_ifs with hck
          · subst hck
            rw [hcolK'_get r hr]
            split_ifs
            · exact hg_lt_D.le
            · have hmod_lt : (v * (colK.getD r 0 : ℤ) + (u : ℤ) * (w.getD r 0 : ℤ)) % (D : ℤ) < D :=
                Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD)
              omega
          · exact hinv.entries_le c hc r hr
        drop_eq := hdrop1
        w_len := hw'_len
        w_lt := fun r hr => by
          rw [hw'_get r hr]
          have hmod_lt : (-((b' : ℤ)) * (colK.getD r 0 : ℤ) +
              (a' : ℤ) * (w.getD r 0 : ℤ)) % (D : ℤ) < D :=
            Int.emod_lt_of_pos _ (Int.natCast_pos.2 hD)
          omega
        w_zero := fun r hr => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · rw [hw'_get r (hlt.trans hk), hinv.lower_zero k hk r hlt, hinv.w_zero r hlt]
            simp
          · rw [hw'_get r hk]
            have haZ : (colK.getD r 0 : ℤ) = (a' : ℤ) * (g : ℤ) := by exact_mod_cast ha_eq
            have hbZ : (w.getD r 0 : ℤ) = (b' : ℤ) * (g : ℤ) := by exact_mod_cast hb_eq
            rw [haZ, hbZ]
            have hz : -((b' : ℤ)) * ((a' : ℤ) * (g : ℤ)) +
                (a' : ℤ) * ((b' : ℤ) * (g : ℤ)) = 0 := by ring
            rw [hz]
            simp
        span_L_sub := fun c hc => by
          rw [hL'_get c]
          split_ifs with hck
          · subst hck
            exact (inLatticeMod_of_mod_eq hcolK'_mod).2
              (inLatticeMod_add (inLatticeMod_smul v (hinv.span_L_sub c hc))
                (inLatticeMod_smul (u : ℤ) hinv.span_w_sub))
          · exact hinv.span_L_sub c hc
        span_w_sub := (inLatticeMod_of_mod_eq hw'_mod).2
          (inLatticeMod_add (inLatticeMod_smul (-((b' : ℤ))) (hinv.span_L_sub k hk))
            (inLatticeMod_smul (a' : ℤ) hinv.span_w_sub))
        span_cols_sub := fun col hcol => by
          have hsub : InLatticeMod n D (L ++ [w]) (fun r => (col.getD r.1 0 : ℤ)) :=
            hinv.span_cols_sub col hcol
          have hmem_colK'_L : colK' ∈ L' ++ [w'] := by
            refine List.mem_append_left [w'] ?_
            rw [List.mem_iff_getElem]
            refine ⟨k, hL'_len.symm ▸ hk, ?_⟩
            rw [← List.getD_eq_getElem _ [] (hL'_len.symm ▸ hk), hL'_get k]
            simp
          have hmem_w'_L : w' ∈ L' ++ [w'] := List.mem_append_right _ (List.mem_singleton.2 rfl)
          refine inLatticeMod_of_sublist_span (fun c0 hc0 => ?_) hsub
          simp only [List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hc0 | rfl
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc0
            by_cases hjk : j = k
            · subst hjk
              have hlin : ∀ r : Fin n,
                  ((L[j]).getD r.1 0 : ℤ) ≡
                    (a' : ℤ) * (colK'.getD r.1 0 : ℤ) +
                      (-(u : ℤ)) * (w'.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
                intro r
                have h1 := ((hcolK'_mod r).mul_left (a' : ℤ)).add
                  ((hw'_mod r).mul_left (-(u : ℤ)))
                have hcol_eq : colK.getD r.1 0 = (L[j]).getD r.1 0 := by
                  rw [← List.getD_eq_getElem _ [] hj]
                have hid : (a' : ℤ) * (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) +
                    (-(u : ℤ)) * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) +
                      (a' : ℤ) * (w.getD r.1 0 : ℤ)) =
                    ((L[j]).getD r.1 0 : ℤ) := by
                  rw [← hcol_eq]
                  linear_combination (colK.getD r.1 0 : ℤ) * hbez
                rw [hid] at h1
                exact h1.symm
              exact (inLatticeMod_of_mod_eq hlin).2
                (inLatticeMod_add (inLatticeMod_smul (a' : ℤ) (inLatticeMod_of_mem hmem_colK'_L))
                  (inLatticeMod_smul (-(u : ℤ)) (inLatticeMod_of_mem hmem_w'_L)))
            · exact inLatticeMod_of_mem (List.mem_append_left [w'] (by
                rw [List.mem_iff_getElem]
                refine ⟨j, hL'_len.symm ▸ (hinv.len ▸ hj), ?_⟩
                rw [← List.getD_eq_getElem _ [] (hL'_len.symm ▸ (hinv.len ▸ hj)),
                  hL'_get j, ite_eq_right_iff.2 (fun h => absurd h hjk),
                  List.getD_eq_getElem _ [] hj]))
          · have hlin : ∀ r : Fin n,
                (w.getD r.1 0 : ℤ) ≡
                  (b' : ℤ) * (colK'.getD r.1 0 : ℤ) + v * (w'.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
              intro r
              have h1 := ((hcolK'_mod r).mul_left (b' : ℤ)).add ((hw'_mod r).mul_left v)
              have hid : (b' : ℤ) * (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) +
                  v * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) + (a' : ℤ) * (w.getD r.1 0 : ℤ)) =
                  (w.getD r.1 0 : ℤ) := by
                linear_combination (w.getD r.1 0 : ℤ) * hbez
              rw [hid] at h1
              exact h1.symm
            exact (inLatticeMod_of_mod_eq hlin).2
              (inLatticeMod_add (inLatticeMod_smul (b' : ℤ) (inLatticeMod_of_mem hmem_colK'_L))
                (inLatticeMod_smul v (inLatticeMod_of_mem hmem_w'_L)))
        closure_hi := fun c hck hcn => by
          have hck_eq : L'.getD c [] = L.getD c [] := by
            rw [hL'_get c, ite_eq_right_iff.2 (fun h => by omega)]
          have hdrop_c : L'.drop (c + 1) = L.drop (c + 1) :=
            drop_set_slice L hkL colK' (by omega)
          rw [hck_eq, hdrop_c]
          exact hinv.closure_hi c (by omega) hcn
        closure_lo := fun c hck hcn => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hck with hlt | rfl
          · rw [hL'_get c, ite_eq_right_iff.2 (fun h => absurd h (Nat.ne_of_lt hlt))]
            exact inLatticeMod_of_sublist_span (hdrop_lt c hlt) (hinv.closure_lo c hlt hcn)
          · have hdrop_c : L'.drop (c + 1) = L.drop (c + 1) :=
              drop_set_slice L hkL colK' le_rfl
            rw [hL'_get c, ite_eq_left_iff.2 (fun h => absurd rfl h),
              hcolK'_get c hk, ite_eq_left_iff.2 (fun h => absurd rfl h), hdrop_c]
            have ha' : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha_pos) hg_pos
            have hD_div : D / g = a' * (D / a) := by
              obtain ⟨m, rfl⟩ := ha_dvd
              have hm_a : (a * m) / a = m := Nat.mul_div_cancel_left m ha_pos
              rw [hm_a, ha_eq, Nat.mul_assoc, Nat.mul_comm g m, ← Nat.mul_assoc,
                Nat.mul_div_cancel _ hg_pos]
            rw [hD_div]
            have hlin : ∀ r : Fin n,
                (((a' * (D / a) : ℕ) : ℤ) * (colK'.getD r.1 0 : ℤ)) ≡
                  (((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ)) +
                    (((D / a : ℕ) : ℤ) * (u : ℤ)) * (w'.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
              intro r
              have hrhs_mod : ((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ) +
                  ((D / a : ℕ) : ℤ) * (u : ℤ) * (w'.getD r.1 0 : ℤ) ≡
                  ((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ) +
                    ((D / a : ℕ) : ℤ) * (u : ℤ) * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) +
                      (a' : ℤ) * (w.getD r.1 0 : ℤ)) [ZMOD (D : ℤ)] :=
                Int.ModEq.add_left _ ((hw'_mod r).mul_left (((D / a : ℕ) : ℤ) * (u : ℤ)))
              have hrhs_id : ((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ) +
                  ((D / a : ℕ) : ℤ) * (u : ℤ) * (-((b' : ℤ)) * (colK.getD r.1 0 : ℤ) +
                    (a' : ℤ) * (w.getD r.1 0 : ℤ)) =
                  ((D / a : ℕ) : ℤ) * (a' : ℤ) *
                    (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) := by
                linear_combination -((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ) * hbez
              have hfin : ((D / a : ℕ) : ℤ) * (a' : ℤ) *
                  (v * (colK.getD r.1 0 : ℤ) + (u : ℤ) * (w.getD r.1 0 : ℤ)) ≡
                  (((a' * (D / a) : ℕ) : ℤ) * (colK'.getD r.1 0 : ℤ)) [ZMOD (D : ℤ)] := by
                have hmul := ((hcolK'_mod r).symm.mul_left (a' : ℤ)).mul_left ((D / a : ℕ) : ℤ)
                convert hmul using 1 <;> [ring; (push_cast; ring)]
              rw [hrhs_id] at hrhs_mod
              exact hfin.symm.trans hrhs_mod.symm
            exact (inLatticeMod_of_mod_eq hlin).2
              (inLatticeMod_add
                (inLatticeMod_of_sublist_span
                  (fun col hcol => inLatticeMod_of_mem (List.mem_append_left [w'] hcol))
                  (hinv.closure_hi c le_rfl hcn))
                (inLatticeMod_smul (((D / a : ℕ) : ℤ) * (u : ℤ))
                  (inLatticeMod_of_mem (List.mem_append_right _ (List.mem_singleton.2 rfl))))) }

private theorem insertCol_valid {n D : ℕ} (hD : 0 < D) {cols : List (List ℕ)}
    {L : List (List ℕ)} {w : List ℕ} (hL : ValidHNF n D cols L)
    (hw_len : w.length = n) (hw_lt : ∀ r < n, w.getD r 0 < D) :
    ValidHNF n D (cols ++ [w]) (insertCol n D L w) := by
  have hbase : ValidInsertPrefix n D cols w L 0 (L, w) :=
    { len := hL.len
      col_len := hL.col_len
      lower_zero := hL.lower_zero
      diag_pos := hL.diag_pos
      diag_dvd := hL.diag_dvd
      entries_le := hL.entries_le
      drop_eq := rfl
      w_len := hw_len
      w_lt := hw_lt
      w_zero := fun r hr => absurd hr (Nat.not_lt_zero r)
      span_L_sub := fun c hc =>
        inLatticeMod_of_sublist_span
          (fun col hcol => inLatticeMod_of_mem (List.mem_append_left [w] hcol))
          (hL.span_L_sub_cols c hc)
      span_w_sub := inLatticeMod_of_mem (List.mem_append_right cols (by simp))
      span_cols_sub := fun col hcol => by
        simp only [List.mem_append, List.mem_singleton] at hcol
        rcases hcol with hcol | rfl
        · exact inLatticeMod_of_sublist_span
            (fun c hc => inLatticeMod_of_mem (List.mem_append_left [w] hc))
            (hL.span_cols_sub_L col hcol)
        · exact inLatticeMod_of_mem (List.mem_append_right L (by simp))
      closure_hi := fun c _ hc => hL.closure c hc
      closure_lo := fun c hc _ => absurd hc (Nat.not_lt_zero c) }
  have hfold : ∀ k ≤ n, ValidInsertPrefix n D cols w L k
      ((List.range k).foldl (hnfColStep D) (L, w)) := by
    intro k hk
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact validInsertPrefix_step hD hk (ih (Nat.le_of_succ_le hk))
  have hfinal := hfold n le_rfl
  dsimp only [insertCol]
  let st := (List.range n).foldl (hnfColStep D) (L, w)
  have hw0 : ∀ r : Fin n, (st.2.getD r.1 0 : ℤ) = 0 := fun r => by
    rw [hfinal.w_zero r.1 r.isLt]
    rfl
  have hdrop_w : ∀ v : Fin n → ℤ,
      InLatticeMod n D (st.1 ++ [st.2]) v → InLatticeMod n D st.1 v := fun v hv =>
    inLatticeMod_of_sublist_span (fun col hcol => by
      simp only [List.mem_append, List.mem_singleton] at hcol
      rcases hcol with hcol | rfl
      · exact inLatticeMod_of_mem hcol
      · refine (inLatticeMod_of_mod_eq (fun r => ?_)).2 inLatticeMod_zero
        rw [hw0 r]; rfl) hv
  have hdrop_w_drop : ∀ (c : ℕ) (v : Fin n → ℤ),
      InLatticeMod n D (st.1.drop (c + 1) ++ [st.2]) v →
      InLatticeMod n D (st.1.drop (c + 1)) v := fun c v hv =>
    inLatticeMod_of_sublist_span (fun col hcol => by
      simp only [List.mem_append, List.mem_singleton] at hcol
      rcases hcol with hcol | rfl
      · exact inLatticeMod_of_mem hcol
      · refine (inLatticeMod_of_mod_eq (fun r => ?_)).2 inLatticeMod_zero
        rw [hw0 r]; rfl) hv
  exact
    { len := hfinal.len
      col_len := hfinal.col_len
      lower_zero := hfinal.lower_zero
      diag_pos := hfinal.diag_pos
      diag_dvd := hfinal.diag_dvd
      entries_le := hfinal.entries_le
      span_L_sub_cols := hfinal.span_L_sub
      span_cols_sub_L := fun col hcol => hdrop_w _ (hfinal.span_cols_sub col hcol)
      closure := fun c hc => hdrop_w_drop c _ (hfinal.closure_lo c hc hc) }

private theorem buildHNF_valid {n D : ℕ} (hD : 0 < D) (cols : List (List ℕ))
    (hlen : ∀ col ∈ cols, col.length = n) (hlt : ∀ col ∈ cols, ∀ r < n, col.getD r 0 < D) :
    ValidHNF n D cols (buildHNF n D cols) := by
  have hrev : ∀ pref suf : List (List ℕ), cols = pref ++ suf →
      (∀ col ∈ pref, col.length = n) →
      (∀ col ∈ pref, ∀ r < n, col.getD r 0 < D) →
      ValidHNF n D pref (pref.foldl (insertCol n D) (initHNF n D)) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro _ _ _ _
      simpa [buildHNF] using validHNF_init hD
    | append_singleton pref col ih =>
      intro suf heq hlen_p hlt_p
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact insertCol_valid hD
        (ih (col :: suf) (by simpa [List.append_assoc] using heq)
          (fun c hc => hlen_p c (List.mem_append_left [col] hc))
          (fun c hc => hlt_p c (List.mem_append_left [col] hc)))
        (hlen_p col (List.mem_append_right pref (by simp)))
        (hlt_p col (List.mem_append_right pref (by simp)))
  simpa [buildHNF] using hrev cols [] (by simp) hlen hlt

private theorem coord_eq_zero_of_inLatticeMod_drop {n D : ℕ} {L : List (List ℕ)}
    {cols : List (List ℕ)} (hL : ValidHNF n D cols L) {k : ℕ} (hk : k < n) {v : Fin n → ℤ}
    (hv : InLatticeMod n D (L.drop (k + 1)) v) :
    ((D : ℤ) ∣ v ⟨k, hk⟩) := by
  obtain ⟨coeffs, q, hq⟩ := hv
  have hsum : ((coeffs.zip (L.drop (k + 1))).map
      fun p => p.1 * ((p.2.getD k 0 : ℕ) : ℤ)).sum = 0 := by
    rw [sum_zip_eq_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [List.getElem_drop]
    have hi : k + 1 + i.1 < n := by
      have hi' := i.isLt
      simp [hL.len] at hi'
      omega
    have hlo : (L[k + 1 + i.1]'(hL.len.symm ▸ hi)).getD k 0 = 0 := by
      rw [← List.getD_eq_getElem _ [] (hL.len.symm ▸ hi)]
      exact hL.lower_zero (k + 1 + i.1) hi k (by omega)
    rw [hlo]
    simp
  have hk_eq := hq ⟨k, hk⟩
  rw [hsum, zero_add] at hk_eq
  exact ⟨q ⟨k, hk⟩, hk_eq⟩

private theorem inLatticeMod_head_elim {n D : ℕ} (_hD : 0 < D) {L : List (List ℕ)}
    {cols : List (List ℕ)} (hL : ValidHNF n D cols L) {k : ℕ} (hk : k < n)
    {w : List ℕ} {w' : Fin n → ℤ}
    (hdiv : (L.getD k []).getD k 0 ∣ w.getD k 0)
    (hw' : ∀ r : Fin n, w' r ≡
      (w.getD r.1 0 : ℤ) -
        ((w.getD k 0 / (L.getD k []).getD k 0 : ℕ) : ℤ) *
          ((L.getD k []).getD r.1 0 : ℤ) [ZMOD (D : ℤ)]) :
    InLatticeMod n D (L.drop (k + 1)) w' ↔
      InLatticeMod n D (L.drop k) (fun r => (w.getD r.1 0 : ℤ)) := by
  let colK := L.getD k []
  let a := colK.getD k 0
  let b := w.getD k 0
  let q := b / a
  have ha_pos : 0 < a := hL.diag_pos k hk
  have ha_dvd : a ∣ D := hL.diag_dvd k hk
  have hb_eq : b = q * a := (Nat.div_mul_cancel hdiv).symm
  have hdrop : L.drop k = colK :: L.drop (k + 1) := by
    have hkL : k < L.length := hL.len.symm ▸ hk
    rw [List.drop_eq_getElem_cons hkL, ← List.getD_eq_getElem L [] hkL]
  constructor
  · intro hw'_mem
    have hw_mod : ∀ r : Fin n, (w.getD r.1 0 : ℤ) ≡
        w' r + (q : ℤ) * (colK.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := fun r => by
      have h1 := (hw' r).symm.add_right ((q : ℤ) * (colK.getD r.1 0 : ℤ))
      convert h1 using 1
      ring
    refine (inLatticeMod_of_mod_eq hw_mod).2 (inLatticeMod_add ?_ ?_)
    · exact inLatticeMod_of_sublist_span
        (fun col hcol => inLatticeMod_of_mem (hdrop ▸ List.mem_cons_of_mem colK hcol))
        hw'_mem
    · exact inLatticeMod_smul (q : ℤ)
        (inLatticeMod_of_mem (hdrop ▸ List.mem_cons_self))
  · intro ⟨coeffs, qv, hqv⟩
    let m : ℤ := coeffs.getD 0 0
    have hu_mem : InLatticeMod n D (L.drop (k + 1))
        (fun r => (w.getD r.1 0 : ℤ) - m * (colK.getD r.1 0 : ℤ)) := by
      refine ⟨coeffs.drop 1, qv, fun r => ?_⟩
      have hr := hqv r
      rw [hdrop] at hr
      cases coeffs with
      | nil =>
        simp only [List.zip_nil_left, List.map_nil, List.sum_nil, zero_add] at hr
        simpa [m, List.getD_eq_getElem?_getD] using hr
      | cons c0 cs =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
          List.drop_succ_cons, List.drop_zero] at hr ⊢
        have hm0 : m = c0 := by simp [m]
        rw [hm0]
        linarith
    obtain ⟨t, ht⟩ := coord_eq_zero_of_inLatticeMod_drop hL hk hu_mem
    have hm_rel : ((b : ℤ) - m * (a : ℤ)) = (D : ℤ) * t := ht
    have hD_div : (D : ℤ) = ((D / a : ℕ) : ℤ) * (a : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel ha_dvd).symm
    have hmq_mul : ((q : ℤ) - m) * (a : ℤ) = (t * ((D / a : ℕ) : ℤ)) * (a : ℤ) := by
      have hbZ : (b : ℤ) = (q : ℤ) * (a : ℤ) := by exact_mod_cast hb_eq
      calc
        ((q : ℤ) - m) * (a : ℤ) = (b : ℤ) - m * (a : ℤ) := by rw [hbZ]; ring
        _ = (D : ℤ) * t := hm_rel
        _ = (t * ((D / a : ℕ) : ℤ)) * (a : ℤ) := by rw [hD_div]; ring
    have ha_ne : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.2 ha_pos.ne'
    have hmq : m - (q : ℤ) = (-t) * ((D / a : ℕ) : ℤ) := by
      have h' := mul_right_cancel₀ ha_ne hmq_mul
      linarith
    have hw'_lin : ∀ r : Fin n, w' r ≡
        ((w.getD r.1 0 : ℤ) - m * (colK.getD r.1 0 : ℤ)) +
          (-t) * (((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ)) [ZMOD (D : ℤ)] := by
      intro r
      refine (hw' r).trans ?_
      have hid : (w.getD r.1 0 : ℤ) - (q : ℤ) * (colK.getD r.1 0 : ℤ) =
          ((w.getD r.1 0 : ℤ) - m * (colK.getD r.1 0 : ℤ)) +
            (-t) * (((D / a : ℕ) : ℤ) * (colK.getD r.1 0 : ℤ)) := by
        linear_combination (colK.getD r.1 0 : ℤ) * hmq
      rw [hid]
    exact (inLatticeMod_of_mod_eq hw'_lin).2
      (inLatticeMod_add hu_mem (inLatticeMod_smul (-t) (hL.closure k hk)))

theorem hnfDecide_iff {n D : ℕ} (hD : 0 < D) (cols : List (List ℕ)) (target : List ℕ)
    (hlen : ∀ col ∈ cols, col.length = n) (hlt : ∀ col ∈ cols, ∀ r < n, col.getD r 0 < D) :
    hnfDecide n D cols target = true ↔
      InLatticeMod n D cols (fun r => (target.getD r.1 0 : ℤ)) := by
  let L := buildHNF n D cols
  have hL : ValidHNF n D cols L := buildHNF_valid hD cols hlen hlt
  have hspan_equiv : ∀ v : Fin n → ℤ, InLatticeMod n D L v ↔ InLatticeMod n D cols v :=
    fun v => ⟨inLatticeMod_of_sublist_span (fun col hcol => by
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcol
        rw [← List.getD_eq_getElem _ [] hc]
        exact hL.span_L_sub_cols c (hL.len ▸ hc)),
      inLatticeMod_of_sublist_span (fun col hcol => hL.span_cols_sub_L col hcol)⟩
  rw [← hspan_equiv]
  dsimp only [hnfDecide]
  let Inv : ℕ → Bool × List ℕ → Prop := fun k st =>
    if st.1 then
      (∀ r < k, st.2.getD r 0 = 0) ∧
      (st.2.length = n ∨ k = 0) ∧
      (InLatticeMod n D (L.drop k) (fun r => (st.2.getD r.1 0 : ℤ)) ↔
        InLatticeMod n D L (fun r => (target.getD r.1 0 : ℤ)))
    else ¬ InLatticeMod n D L (fun r => (target.getD r.1 0 : ℤ))
  have hbase : Inv 0 (true, target) := by
    simp [Inv]
  have hstep : ∀ k < n, ∀ st, Inv k st → Inv (k + 1) (reduceStep D L st k) := by
    intro k hk st hst
    dsimp only [reduceStep]
    have hD0 : (D == 0) = false := beq_false_of_ne hD.ne'
    have hkL : decide (k < L.length) = true := decide_eq_true (hL.len.symm ▸ hk)
    cases hflag : st.1
    · simpa [Inv, hflag] using hst
    · simp only [Bool.not_true, hD0, hkL, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hst' : (∀ r < k, st.2.getD r 0 = 0) ∧ (st.2.length = n ∨ k = 0) ∧
          (InLatticeMod n D (L.drop k) (fun r => (st.2.getD r.1 0 : ℤ)) ↔
            InLatticeMod n D L (fun r => (target.getD r.1 0 : ℤ))) := by
        simpa [Inv, hflag] using hst
      set colK := L.getD k []
      set a := colK.getD k 0
      set b := st.2.getD k 0
      have ha_pos : 0 < a := hL.diag_pos k hk
      have ha_dvd : a ∣ D := hL.diag_dvd k hk
      by_cases hdiv : b % a = 0
      · simp only [bne_iff_ne, ne_eq, not_true_eq_false, ↓reduceIte, Inv, hdiv]
        let q := b / a
        let w' := (List.range L.length).map fun r =>
          ((((st.2.getD r 0 : ℕ) : ℤ) - (q : ℤ) * ((colK.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat
        have hw'_len : w'.length = n := by simp [w', hL.len]
        have hw'_get : ∀ r < n, w'.getD r 0 =
            ((((st.2.getD r 0 : ℕ) : ℤ) -
              (q : ℤ) * ((colK.getD r 0 : ℕ) : ℤ)) % (D : ℤ)).toNat := by
          intro r hr
          rw [List.getD_eq_getElem _ _ (by simp [w', hL.len, hr]), List.getElem_map,
            List.getElem_range]
        refine ⟨fun r hr => ?_, Or.inl hw'_len, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
          · rw [hw'_get r (hlt.trans hk), hst'.1 r hlt, hL.lower_zero k hk r hlt]
            simp
          · rw [hw'_get r hk]
            have hbq : (b : ℤ) = (q : ℤ) * (a : ℤ) := by
              exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)).symm
            change ((((b : ℤ) - (q : ℤ) * (a : ℤ)) % (D : ℤ)).toNat) = 0
            rw [hbq]
            simp
        · have hw'_mod : ∀ r : Fin n, (w'.getD r.1 0 : ℤ) ≡
              (st.2.getD r.1 0 : ℤ) - (q : ℤ) * (colK.getD r.1 0 : ℤ) [ZMOD (D : ℤ)] := by
            intro r
            rw [hw'_get r.1 r.isLt]
            have hnn : 0 ≤ ((st.2.getD r.1 0 : ℤ) -
                (q : ℤ) * (colK.getD r.1 0 : ℤ)) % (D : ℤ) :=
              Int.emod_nonneg _ (Int.natCast_ne_zero.2 hD.ne')
            rw [Int.toNat_of_nonneg hnn]
            exact Int.mod_modEq _ _
          have hiff := inLatticeMod_head_elim hD hL hk (Nat.dvd_of_mod_eq_zero hdiv) hw'_mod
          exact hiff.trans hst'.2.2
      · simp only [bne_iff_ne, ne_eq, hdiv, not_false_eq_true, ↓reduceIte, Inv, Bool.false_eq_true]
        intro hmem
        have hmem_k := hst'.2.2.2 hmem
        have hdrop : L.drop k = colK :: L.drop (k + 1) := by
          have hkL : k < L.length := hL.len.symm ▸ hk
          rw [List.drop_eq_getElem_cons hkL, ← List.getD_eq_getElem L [] hkL]
        obtain ⟨coeffs, qv, hqv⟩ := hmem_k
        have hsum_k : ((coeffs.zip (L.drop k)).map
            fun p => p.1 * ((p.2.getD k 0 : ℕ) : ℤ)).sum = coeffs.getD 0 0 * (a : ℤ) := by
          rw [hdrop]
          cases coeffs with
          | nil => simp
          | cons c0 cs =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getD_cons_zero]
            have htail : ((cs.zip (L.drop (k + 1))).map
                fun p => p.1 * ((p.2.getD k 0 : ℕ) : ℤ)).sum = 0 := by
              rw [sum_zip_eq_finset_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [List.getElem_drop]
              have hi : k + 1 + i.1 < n := by
                have hi' := i.isLt
                simp [hL.len] at hi'
                omega
              have hlo : (L[k + 1 + i.1]'(hL.len.symm ▸ hi)).getD k 0 = 0 := by
                rw [← List.getD_eq_getElem _ [] (hL.len.symm ▸ hi)]
                exact hL.lower_zero (k + 1 + i.1) hi k (by omega)
              rw [hlo]
              simp
            rw [htail, add_zero]
        have hk_eq := hqv ⟨k, hk⟩
        dsimp only at hk_eq
        rw [hsum_k] at hk_eq
        have haZ_dvd : (a : ℤ) ∣ (b : ℤ) := by
          have hDa : (a : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.2 ha_dvd
          change (a : ℤ) ∣ (st.2.getD k 0 : ℤ)
          rw [hk_eq]
          exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hDa _)
        exact hdiv (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.1 haZ_dvd))
  have hfold : ∀ k ≤ n, Inv k ((List.range k).foldl (reduceStep D L) (true, target)) := by
    intro k hk
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k hk _ (ih (Nat.le_of_succ_le hk))
  have hfinal := hfold n le_rfl
  cases hres : ((List.range n).foldl (reduceStep D L) (true, target)).1
  · simp only [Inv, hres, Bool.false_eq_true, ↓reduceIte] at hfinal
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h hfinal⟩
  · simp only [Inv, hres, ↓reduceIte] at hfinal
    have hzero : InLatticeMod n D (L.drop n) (fun r =>
        (((List.range n).foldl (reduceStep D L) (true, target)).2.getD r.1 0 : ℤ)) := by
      refine inLatticeMod_of_mod_eq (w := 0) (fun r => ?_) |>.2 inLatticeMod_zero
      rw [hfinal.1 r.1 r.isLt]
      rfl
    exact ⟨fun _ => hfinal.2.2.1 hzero, fun _ => rfl⟩

end CslibFrontier.Computability.PolyTime.LinearAlgebra


