/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Linear System Solver over Prime-Power Residue Rings

This module provides a native multi-tape polynomial-time decider and search-to-decision solver
for dense linear systems over any fixed prime-power residue ring `ZMod (p ^ e)`.

## Main definitions

* `CslibFrontier.Complexity.AbelianLinearSystem.encZMod`:
fixed-width one-hot bit encoding of `ZMod m`.
* `CslibFrontier.Complexity.AbelianLinearSystem.modStep`:
one minimum-divisibility pivot elimination step over
  `ZMod m`.
* `CslibFrontier.Complexity.AbelianLinearSystem.modDecide`:
dense linear-system satisfiability decider over `ZMod m`.
* `CslibFrontier.Complexity.AbelianLinearSystem.modSolve`:
search-to-decision solver returning a satisfying
  assignment over `ZMod m`.

## Main results

* `CslibFrontier.Complexity.AbelianLinearSystem.modDecide_eq_true_iff`:
soundness and completeness of `modDecide`
  for every prime power `p ^ e`.
* `CslibFrontier.Complexity.AbelianLinearSystem.computableInPolyTime_modDecide`:
native multi-tape polynomial-time
  certificate for `modDecide`.
* `CslibFrontier.Complexity.AbelianLinearSystem.modSolve_correct` and
  `CslibFrontier.Complexity.AbelianLinearSystem.computableInPolyTime_modSolve`:
  correctness and polynomial-time
  computability of `modSolve`.
-/

public section

namespace CslibFrontier.Complexity.AbelianLinearSystem

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Fixed-Width Encoding and Divisibility over `ZMod m` -/

/-- One-hot fixed-width bit encoding of `ZMod m` (`m ≥ 1`), so every element has exact bit length
`m`. -/
@[expose] def encZMod (m : ℕ) [NeZero m] : ZMod m ↪ List Bool where
  toFun a := List.replicate a.val false ++ true :: List.replicate (m - 1 - a.val) false
  inj' := by
    intro a b h
    have hidx := congrArg (fun l : List Bool ↦ l.idxOf true) h
    have h1 (k r : ℕ) :
        (List.replicate k false ++ true :: List.replicate r false).idxOf true = k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]
    rw [h1, h1] at hidx
    exact (ZMod.val_injective m) hidx

theorem length_encZMod (m : ℕ) [NeZero m] (a : ZMod m) : (encZMod m a).length = m := by
  have ha : a.val < m := ZMod.val_lt a
  simp only [encZMod, Function.Embedding.coeFn_mk, List.length_append, List.length_replicate,
    List.length_cons]
  omega

/-- A dense linear equation row `∑_j coeffs[j] * x_j = rhs` over `ZMod m`. -/
abbrev ModRow (m : ℕ) := List (ZMod m) × ZMod m

/-- A list of dense linear equations over `ZMod m`. -/
abbrev ModSystem (m : ℕ) := List (ModRow m)

/-- A dense linear-system input `(width, rows)` over `ZMod m`. -/
abbrev ModInput (m : ℕ) := ℕ × ModSystem m

/-- Framing encoding for `ModRow m`. -/
abbrev encModRow (m : ℕ) [NeZero m] : ModRow m ↪ List Bool :=
  encPair (encList (encZMod m)) (encZMod m)

/-- Framing encoding for `ModSystem m`. -/
abbrev encModSystem (m : ℕ) [NeZero m] : ModSystem m ↪ List Bool :=
  encList (encModRow m)

/-- Framing encoding for `ModInput m` with unary width. -/
abbrev encModInput (m : ℕ) [NeZero m] : ModInput m ↪ List Bool :=
  encPair encUnary (encModSystem m)

theorem length_encList_encZMod (m : ℕ) [NeZero m] (l : List (ZMod m)) :
    (encList (encZMod m) l).length = l.length * (2 * m + 1) := by
  rw [length_encList]
  have hmap : l.map (fun a : ZMod m ↦ 2 * (encZMod m a).length + 1) =
      List.replicate l.length (2 * m + 1) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, length_encZMod, ih, List.length_cons, List.replicate_succ]
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem length_encModRow (m : ℕ) [NeZero m] (r : ModRow m) :
    (encModRow m r).length = 2 * (r.1.length * (2 * m + 1)) + 1 + m := by
  rw [length_encPair, length_encList_encZMod, length_encZMod]

/-- Dot product over `ZMod m`; missing entries default to `0`. -/
@[expose] def modDot {m : ℕ} : List (ZMod m) → List (ZMod m) → ZMod m
  | a :: as, x :: xs => a * x + modDot as xs
  | _, _ => 0

/-- Every row in `F` has exactly `n` coefficients. -/
@[expose] def ModWidth {m : ℕ} (n : ℕ) (F : ModSystem m) : Prop :=
  ∀ r ∈ F, r.1.length = n

/-- Assignment `xs` satisfies every equation in `F`. -/
@[expose] def ModHolds {m : ℕ} (F : ModSystem m) (xs : List (ZMod m)) : Prop :=
  ∀ r ∈ F, modDot r.1 xs = r.2

/-- `F` admits a solution of exact length `n`. -/
@[expose] def ModSatisfiable {m : ℕ} (n : ℕ) (F : ModSystem m) : Prop :=
  ∃ xs : List (ZMod m), xs.length = n ∧ ModHolds F xs

/-- Boolean divisibility test `a ∣ b` in `ZMod m`. -/
@[expose] def dividesB (m : ℕ) [NeZero m] (a b : ZMod m) : Bool :=
  decide (∃ q : ZMod m, q * a = b)

/-- Explicit witness quotient `q` with `q * a = b` whenever `a ∣ b` in `ZMod m`. -/
noncomputable def quotB (m : ℕ) [NeZero m] (a b : ZMod m) : ZMod m :=
  ((Finset.univ : Finset (ZMod m)).toList.find? (fun q ↦ decide (q * a = b))).getD 0

theorem dividesB_eq_true_iff (m : ℕ) [NeZero m] (a b : ZMod m) :
    dividesB m a b = true ↔ ∃ q : ZMod m, q * a = b := by
  simp [dividesB]

theorem quotB_mul_of_divides {m : ℕ} [NeZero m] {a b : ZMod m}
    (h : dividesB m a b = true) : quotB m a b * a = b := by
  obtain ⟨q, hq⟩ := (dividesB_eq_true_iff m a b).mp h
  unfold quotB
  cases hfind : (Finset.univ : Finset (ZMod m)).toList.find? (fun x ↦ decide (x * a = b)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind q (Finset.mem_toList.mpr (Finset.mem_univ q))
    simp [hq] at hnone
  | some x =>
    have hx := List.find?_some hfind
    simpa using hx

theorem dividesB_zero_right (m : ℕ) [NeZero m] (a : ZMod m) : dividesB m a 0 = true :=
  (dividesB_eq_true_iff m a 0).mpr ⟨0, zero_mul a⟩

theorem dividesB_zero_left_iff (m : ℕ) [NeZero m] (b : ZMod m) :
    dividesB m 0 b = true ↔ b = 0 := by
  rw [dividesB_eq_true_iff]
  constructor
  · rintro ⟨q, hq⟩; simpa using hq.symm
  · rintro rfl; exact ⟨0, by simp⟩

theorem dividesB_trans {m : ℕ} [NeZero m] {a b c : ZMod m}
    (hab : dividesB m a b = true) (hbc : dividesB m b c = true) :
    dividesB m a c = true := by
  obtain ⟨q₁, rfl⟩ := (dividesB_eq_true_iff m a b).mp hab
  obtain ⟨q₂, rfl⟩ := (dividesB_eq_true_iff m _ c).mp hbc
  exact (dividesB_eq_true_iff m a _).mpr ⟨q₂ * q₁, by ring⟩

/-- In a prime-power residue ring `ZMod (p ^ e)`, divisibility is a total preorder. -/
theorem divides_total_of_prime_pow {p e : ℕ} (hp : p.Prime) [NeZero (p ^ e)]
    (a b : ZMod (p ^ e)) :
    dividesB (p ^ e) a b = true ∨ dividesB (p ^ e) b a = true := by
  by_cases ha : a = 0
  · right; subst ha; exact dividesB_zero_right _ _
  by_cases hb : b = 0
  · left; subst hb; exact dividesB_zero_right _ _
  have ha0 : a.val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero a).mp h)
  have hb0 : b.val ≠ 0 := fun h ↦ hb ((ZMod.val_eq_zero b).mp h)
  let va := a.val.factorization p
  let vb := b.val.factorization p
  let ra := a.val / p ^ va
  let rb := b.val / p ^ vb
  have hra_mul : p ^ va * ra = a.val := Nat.mul_div_cancel' (Nat.ordProj_dvd a.val p)
  have hrb_mul : p ^ vb * rb = b.val := Nat.mul_div_cancel' (Nat.ordProj_dvd b.val p)
  have hpa : ¬ p ∣ ra := by
    intro hdvd
    have hpow : p ^ (va + 1) ∣ a.val := by
      rw [pow_succ, ← hra_mul]
      exact Nat.mul_dvd_mul_left (p ^ va) hdvd
    exact Nat.pow_succ_factorization_not_dvd ha0 hp hpow
  have hpb : ¬ p ∣ rb := by
    intro hdvd
    have hpow : p ^ (vb + 1) ∣ b.val := by
      rw [pow_succ, ← hrb_mul]
      exact Nat.mul_dvd_mul_left (p ^ vb) hdvd
    exact Nat.pow_succ_factorization_not_dvd hb0 hp hpow
  have hcop_a : Nat.Coprime ra (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right e
  have hcop_b : Nat.Coprime rb (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right e
  let ua : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime ra hcop_a
  let ub : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime rb hcop_b
  have hua : (ua : ZMod (p ^ e)) = (ra : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime ra hcop_a
  have hub : (ub : ZMod (p ^ e)) = (rb : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime rb hcop_b
  have ha_eq : a = ((p ^ va : ℕ) : ZMod (p ^ e)) * (ua : ZMod (p ^ e)) := by
    rw [hua, ← Nat.cast_mul, hra_mul, ZMod.natCast_zmod_val]
  have hb_eq : b = ((p ^ vb : ℕ) : ZMod (p ^ e)) * (ub : ZMod (p ^ e)) := by
    rw [hub, ← Nat.cast_mul, hrb_mul, ZMod.natCast_zmod_val]
  rcases le_total va vb with hle | hle
  · left
    rw [dividesB_eq_true_iff]
    refine ⟨((p ^ (vb - va) : ℕ) : ZMod (p ^ e)) * (ub : ZMod (p ^ e)) *
      (ua⁻¹ : (ZMod (p ^ e))ˣ), ?_⟩
    rw [ha_eq, hb_eq]
    calc ((p ^ (vb - va) : ℕ) : ZMod (p ^ e)) * (ub : ZMod (p ^ e)) * ↑ua⁻¹ *
          (((p ^ va : ℕ) : ZMod (p ^ e)) * ↑ua)
        = (((p ^ (vb - va) : ℕ) : ZMod (p ^ e)) * ((p ^ va : ℕ) : ZMod (p ^ e))) *
            (ub : ZMod (p ^ e)) * ((↑ua⁻¹ : ZMod (p ^ e)) * ↑ua) := by ring
      _ = ((p ^ vb : ℕ) : ZMod (p ^ e)) * (ub : ZMod (p ^ e)) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hle, Units.inv_mul, mul_one]
  · right
    rw [dividesB_eq_true_iff]
    refine ⟨((p ^ (va - vb) : ℕ) : ZMod (p ^ e)) * (ua : ZMod (p ^ e)) *
      (ub⁻¹ : (ZMod (p ^ e))ˣ), ?_⟩
    rw [ha_eq, hb_eq]
    calc ((p ^ (va - vb) : ℕ) : ZMod (p ^ e)) * (ua : ZMod (p ^ e)) * ↑ub⁻¹ *
          (((p ^ vb : ℕ) : ZMod (p ^ e)) * ↑ub)
        = (((p ^ (va - vb) : ℕ) : ZMod (p ^ e)) * ((p ^ vb : ℕ) : ZMod (p ^ e))) *
            (ua : ZMod (p ^ e)) * ((↑ub⁻¹ : ZMod (p ^ e)) * ↑ub) := by ring
      _ = ((p ^ va : ℕ) : ZMod (p ^ e)) * (ua : ZMod (p ^ e)) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hle, Units.inv_mul, mul_one]

/-! ### Column Swapping and Minimum-Divisibility Elimination over `ZMod m` -/

/-- Swap entry `0` and entry `j` of a list (identity if `j = 0` or `j ≥ cs.length`). -/
@[expose] def swapZero {α : Type*} (j : ℕ) (cs : List α) : List α :=
  if j == 0 || cs.length ≤ j then cs
  else
    match cs with
    | [] => []
    | c0 :: rest => cs.getD j c0 :: (rest.take (j - 1) ++ c0 :: rest.drop j)

theorem length_swapZero {α : Type*} (j : ℕ) (cs : List α) :
    (swapZero j cs).length = cs.length := by
  unfold swapZero
  split_ifs with h
  · rfl
  · cases cs with
    | nil => rfl
    | cons c0 rest =>
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le,
        List.length_cons] at h
      simp only [List.length_cons, List.length_append, List.length_take, List.length_drop]
      omega

private theorem getElem_idx_eq {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

theorem getElem_swapZero {α : Type*} (j : ℕ) (cs : List α) (hj : j < cs.length) (i : ℕ)
    (hi : i < (swapZero j cs).length) :
    (swapZero j cs)[i] =
      cs[if i = 0 then j else if i = j then 0 else i]'(by
        have hi' : i < cs.length := by rwa [length_swapZero] at hi
        split_ifs <;> omega) := by
  have hi' : i < cs.length := by rwa [length_swapZero] at hi
  by_cases hj0 : j = 0
  · subst hj0
    simp only [swapZero, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    split_ifs with h1 <;> simp_all
  · cases cs with
    | nil => simp at hj
    | cons c0 rest =>
      have hcond : ¬ (j == 0 || (c0 :: rest).length ≤ j) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le]
        exact ⟨hj0, hj⟩
      have hswap : swapZero j (c0 :: rest) =
          (c0 :: rest).getD j c0 :: (rest.take (j - 1) ++ c0 :: rest.drop j) := by
        unfold swapZero; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hget : (c0 :: rest).getD j c0 = (c0 :: rest)[j]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [hswap, hget]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · cases i with
        | zero => exact (hi0 rfl).elim
        | succ i' =>
          simp only [List.getElem_cons_succ, hi0, ↓reduceIte]
          have htake : (rest.take (j - 1)).length = j - 1 := by
            simp only [List.length_take, List.length_cons] at hj ⊢; omega
          rcases lt_trichotomy (i' + 1) j with hlt | heq | hgt
          · have hne : i' + 1 ≠ j := ne_of_lt hlt
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_left (by omega), List.getElem_take]
            rfl
          · simp only [heq, ↓reduceIte]
            rw [List.getElem_append_right (by omega)]
            exact (getElem_idx_eq _ (j := 0) (by omega) _).trans (by simp)
          · have hne : i' + 1 ≠ j := ne_of_gt hgt
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_right (by omega)]
            refine (getElem_idx_eq _ (j := (i' - j) + 1) (by omega) _).trans ?_
            rw [List.getElem_cons_succ, List.getElem_drop]
            exact getElem_idx_eq _ (by omega) _

theorem swapZero_involutive {α : Type*} (j : ℕ) (cs : List α) :
    swapZero j (swapZero j cs) = cs := by
  by_cases hj : j < cs.length
  · refine List.ext_getElem (by rw [length_swapZero, length_swapZero]) fun i h1 h2 ↦ ?_
    have hj1 : j < (swapZero j cs).length := by rwa [length_swapZero]
    rw [getElem_swapZero j (swapZero j cs) hj1 i h1, getElem_swapZero j cs hj]
    congr 1
    by_cases h0 : i = 0
    · subst h0; by_cases hj0 : j = 0 <;> simp [hj0]
    · by_cases hij : i = j
      · subst hij; simp [h0]
      · simp [h0, hij]
  · have hle : cs.length ≤ j := Nat.not_lt.mp hj
    have h1 : swapZero j cs = cs := by
      unfold swapZero
      have hc : (j == 0 || cs.length ≤ j) = true := by simp [hle]
      simp [hc]
    rw [h1, h1]

theorem headD_swapZero {m : ℕ} (j : ℕ) (cs : List (ZMod m)) (hj : j < cs.length) :
    (swapZero j cs).headD 0 = cs.getD j 0 := by
  have hpos : 0 < (swapZero j cs).length := by rw [length_swapZero]; omega
  have hhead : (swapZero j cs).headD 0 = (swapZero j cs)[0]'hpos := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos,
      Option.getD_some]
  rw [hhead, getElem_swapZero j cs hj 0 hpos]
  simp only [↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem mem_swapZero {α : Type*} (j : ℕ) (cs : List α) (x : α) :
    x ∈ swapZero j cs ↔ x ∈ cs := by
  by_cases hj : j < cs.length
  · constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [getElem_swapZero j cs hj i hi]
      exact List.getElem_mem _
    · intro hx
      rw [← swapZero_involutive j cs] at hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hj1 : j < (swapZero j cs).length := by rwa [length_swapZero]
      rw [getElem_swapZero j (swapZero j cs) hj1 i hi]
      exact List.getElem_mem _
  · have hle : cs.length ≤ j := Nat.not_lt.mp hj
    have h1 : swapZero j cs = cs := by
      unfold swapZero
      have hc : (j == 0 || cs.length ≤ j) = true := by simp [hle]
      simp [hc]
    rw [h1]

theorem modDot_eq_sum {m : ℕ} (cs xs : List (ZMod m)) (h : cs.length = xs.length) :
    modDot cs xs = ∑ i : Fin cs.length, cs[i] * xs[i.1]'(by omega) := by
  induction cs generalizing xs with
  | nil => simp [modDot]
  | cons a as ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [modDot, ih xs h]
      symm
      rw [← Equiv.sum_comp (finCongr (List.length_cons (a := a) (as := as))).symm,
        Fin.sum_univ_succ]
      simp

theorem modDot_cons {m : ℕ} (cs : List (ZMod m)) (b : ZMod m) (xs : List (ZMod m)) :
    modDot cs (b :: xs) = cs.headD 0 * b + modDot cs.tail xs := by
  cases cs <;> simp [modDot]

theorem modDot_swapZero {m : ℕ} (j : ℕ) (cs xs : List (ZMod m))
    (hlen : cs.length = xs.length) (hj : j < cs.length) :
    modDot (swapZero j cs) (swapZero j xs) = modDot cs xs := by
  have hlen_sz : (swapZero j cs).length = cs.length := length_swapZero j cs
  have hlen' : (swapZero j cs).length = (swapZero j xs).length := by
    rw [hlen_sz, length_swapZero, hlen]
  rw [modDot_eq_sum _ _ hlen', modDot_eq_sum _ _ hlen]
  have hjx : j < xs.length := by omega
  let e : Fin (swapZero j cs).length ≃ Fin cs.length :=
    (finCongr hlen_sz).trans (Equiv.swap ⟨0, by omega⟩ ⟨j, hj⟩)
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  change (swapZero j cs)[i.1]'i.2 * (swapZero j xs)[i.1]'(by omega) =
    cs[(e i).1]'(e i).2 * xs[(e i).1]'(by omega)
  rw [getElem_swapZero j cs hj i.1 i.2, getElem_swapZero j xs hjx i.1 (by omega)]
  have hi_lt : i.1 < cs.length := by have := i.2; omega
  have he : (e i).1 = if i.1 = 0 then j else if i.1 = j then 0 else i.1 := by
    change ((Equiv.swap (⟨0, by omega⟩ : Fin cs.length) ⟨j, hj⟩) ⟨i.1, hi_lt⟩).1 = _
    by_cases h0 : i.1 = 0
    · have hfin : (⟨i.1, hi_lt⟩ : Fin cs.length) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hfin, Equiv.swap_apply_left]; simp [h0]
    · by_cases hij : i.1 = j
      · have hfin : (⟨i.1, hi_lt⟩ : Fin cs.length) = ⟨j, hj⟩ := Fin.ext hij
        have hj0 : j ≠ 0 := by omega
        rw [hfin, Equiv.swap_apply_right]; simp [hij, hj0]
      · have hne1 : (⟨i.1, hi_lt⟩ : Fin cs.length) ≠ ⟨0, by omega⟩ :=
          fun h ↦ h0 (congrArg Fin.val h)
        have hne2 : (⟨i.1, hi_lt⟩ : Fin cs.length) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [h0, hij]
  congr 1
  · exact getElem_idx_eq cs he.symm _
  · exact getElem_idx_eq xs he.symm _

theorem modDot_sub_mul {m : ℕ} (q : ZMod m) {as bs : List (ZMod m)} (h : as.length = bs.length)
    (xs : List (ZMod m)) :
    modDot ((as.zip bs).map (fun p ↦ p.1 - q * p.2)) xs =
      modDot as xs - q * modDot bs xs := by
  induction as generalizing bs xs with
  | nil =>
    cases bs with
    | nil => simp [modDot]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases xs with
      | nil => simp [modDot]
      | cons x xs =>
        simp only [List.zip_cons_cons, List.map_cons, modDot, ih h]
        ring

theorem modDot_map_mul_right {m : ℕ} (a : ZMod m) (ds xs : List (ZMod m)) :
    modDot (ds.map (fun d ↦ d * a)) xs = a * modDot ds xs := by
  induction ds generalizing xs with
  | nil => simp [modDot]
  | cons d ds ih =>
    cases xs with
    | nil => simp [modDot]
    | cons x xs =>
      simp only [List.map_cons, modDot, ih]
      ring

/-- Minimum-divisibility `(value, column)` entry of a coefficient list. -/
@[expose] def minEntryRow (m : ℕ) [NeZero m] (cs : List (ZMod m)) : ZMod m × ℕ :=
  cs.zipIdx.foldl (fun best pair ↦ if dividesB m pair.1 best.1 then pair else best) (0, 0)

/-- Global minimum-divisibility `(value, column)` entry across all rows of `F`. -/
@[expose] def bestPivot (m : ℕ) [NeZero m] (F : ModSystem m) : ZMod m × ℕ :=
  F.foldl (fun best r ↦
    let c := minEntryRow m r.1
    if dividesB m c.1 best.1 then c else best) (0, 0)

/-- Eliminate variable `0` from `e'` using pivot row `p'`
(assuming `p'.1.headD 0 ∣ e'.1.headD 0`). -/
noncomputable def modClear (m : ℕ) [NeZero m] (p' e' : ModRow m) : ModRow m :=
  let q := quotB m (p'.1.headD 0) (e'.1.headD 0)
  ((e'.1.tail.zip p'.1.tail).map (fun x ↦ x.1 - q * x.2), e'.2 - q * p'.2)

/-- Find a pivot row achieving the global minimum-divisibility entry `bestPivot m F`. -/
private noncomputable def findPivotRow (m : ℕ) [NeZero m] (F : ModSystem m) : ModRow m :=
  let piv := bestPivot m F
  (F.find? (fun r ↦ decide (r.1.getD piv.2 0 = piv.1))).getD ([], 0)

/-- One global minimum-divisibility pivot elimination step over `ZMod m`. -/
noncomputable def modStep (m : ℕ) [NeZero m] (F : ModSystem m) : ModSystem m :=
  let piv := bestPivot m F
  let a := piv.1
  let j := piv.2
  if a == 0 then
    F.map (fun r ↦ (r.1.tail, r.2))
  else
    let p := findPivotRow m F
    let p' : ModRow m := (swapZero j p.1, p.2)
    if dividesB m a p'.2 then
      F.map (fun r ↦ modClear m p' (swapZero j r.1, r.2))
    else
      F.map (fun r ↦ (r.1.tail.map (fun _ ↦ 0), 1))

/-- Dense linear-system satisfiability decider over `ZMod m`. -/
noncomputable def modDecide (m : ℕ) [NeZero m] (q : ModInput m) : Bool :=
  q.2.all (fun r ↦ decide (r.1.length = q.1)) &&
    ((modStep m)^[q.1] q.2).all (fun r ↦ decide (r.2 = 0))

private theorem minEntryRow_spec {p e : ℕ} (hp : p.Prime) [NeZero (p ^ e)]
    (cs : List (ZMod (p ^ e))) :
    (∀ x ∈ cs, dividesB (p ^ e) (minEntryRow (p ^ e) cs).1 x = true) ∧
      ((minEntryRow (p ^ e) cs).1 = 0 ∨
        ((minEntryRow (p ^ e) cs).2 < cs.length ∧
          cs.getD (minEntryRow (p ^ e) cs).2 0 = (minEntryRow (p ^ e) cs).1)) := by
  let m := p ^ e
  let step : (ZMod m × ℕ) → (ZMod m × ℕ) → (ZMod m × ℕ) :=
    fun best pair ↦ if dividesB m pair.1 best.1 then pair else best
  have hfold : ∀ (l : List (ZMod m × ℕ)) (init : ZMod m × ℕ),
      (∀ q ∈ l, q.2 < cs.length ∧ cs.getD q.2 0 = q.1) →
      (init.1 = 0 ∨ (init.2 < cs.length ∧ cs.getD init.2 0 = init.1)) →
      (dividesB m (l.foldl step init).1 init.1 = true) ∧
      (∀ q ∈ l, dividesB m (l.foldl step init).1 q.1 = true) ∧
      ((l.foldl step init).1 = 0 ∨
        ((l.foldl step init).2 < cs.length ∧
          cs.getD (l.foldl step init).2 0 = (l.foldl step init).1)) := by
    intro l
    induction l with
    | nil =>
      intro init _ hinit
      exact ⟨(dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩, by simp, hinit⟩
    | cons hd tl ih =>
      intro init hmem hinit
      have hhd := hmem hd List.mem_cons_self
      have htl : ∀ q ∈ tl, q.2 < cs.length ∧ cs.getD q.2 0 = q.1 :=
        fun q hq ↦ hmem q (List.mem_cons_of_mem hd hq)
      have hnext_valid : (step init hd).1 = 0 ∨
          ((step init hd).2 < cs.length ∧ cs.getD (step init hd).2 0 = (step init hd).1) := by
        dsimp only [step]
        split_ifs
        · exact Or.inr hhd
        · exact hinit
      have hstep_div_init : dividesB m (step init hd).1 init.1 = true := by
        dsimp only [step]
        split_ifs with h
        · exact h
        · exact (dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩
      have hstep_div_hd : dividesB m (step init hd).1 hd.1 = true := by
        dsimp only [step]
        split_ifs with h
        · exact (dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩
        · exact (divides_total_of_prime_pow hp hd.1 init.1).resolve_left h
      obtain ⟨hdiv_next, hdiv_tl, hres⟩ := ih (step init hd) htl hnext_valid
      refine ⟨dividesB_trans hdiv_next hstep_div_init, ?_, hres⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact dividesB_trans hdiv_next hstep_div_hd
      · exact hdiv_tl q hq'
  have hzip : ∀ q ∈ cs.zipIdx, q.2 < cs.length ∧ cs.getD q.2 0 = q.1 := by
    intro ⟨x, idx⟩ hq
    have hmem := List.mem_zipIdx hq
    have hlt : idx < cs.length := by omega
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa using hmem.2.2.symm
  obtain ⟨_, hdiv, hvalid⟩ := hfold cs.zipIdx (0, 0) hzip (Or.inl rfl)
  refine ⟨fun x hx ↦ ?_, hvalid⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hmem : (cs[i], i) ∈ cs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]
  exact hdiv (cs[i], i) hmem

private theorem bestPivot_spec {p e : ℕ} (hp : p.Prime) [NeZero (p ^ e)]
    (F : ModSystem (p ^ e)) :
    (∀ r ∈ F, ∀ x ∈ r.1, dividesB (p ^ e) (bestPivot (p ^ e) F).1 x = true) ∧
      ((bestPivot (p ^ e) F).1 = 0 ∨
        ∃ r ∈ F, (bestPivot (p ^ e) F).2 < r.1.length ∧
          r.1.getD (bestPivot (p ^ e) F).2 0 = (bestPivot (p ^ e) F).1) := by
  let m := p ^ e
  let step : (ZMod m × ℕ) → ModRow m → (ZMod m × ℕ) := fun best r ↦
    let c := minEntryRow m r.1
    if dividesB m c.1 best.1 then c else best
  have hfold : ∀ (L : ModSystem m) (init : ZMod m × ℕ),
      (init.1 = 0 ∨ ∃ r ∈ F, init.2 < r.1.length ∧ r.1.getD init.2 0 = init.1) →
      (∀ r ∈ L, r ∈ F) →
      (dividesB m (L.foldl step init).1 init.1 = true) ∧
      (∀ r ∈ L, ∀ x ∈ r.1, dividesB m (L.foldl step init).1 x = true) ∧
      ((L.foldl step init).1 = 0 ∨
        ∃ r ∈ F, (L.foldl step init).2 < r.1.length ∧
          r.1.getD (L.foldl step init).2 0 = (L.foldl step init).1) := by
    intro L
    induction L with
    | nil =>
      intro init hinit _
      exact ⟨(dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩, by simp, hinit⟩
    | cons r tl ih =>
      intro init hinit hsub
      have hrF : r ∈ F := hsub r List.mem_cons_self
      have htlF : ∀ r' ∈ tl, r' ∈ F := fun r' hr' ↦ hsub r' (List.mem_cons_of_mem r hr')
      obtain ⟨hmin_div, hmin_valid⟩ := minEntryRow_spec hp r.1
      have hnext_valid : (step init r).1 = 0 ∨
          ∃ r' ∈ F, (step init r).2 < r'.1.length ∧
            r'.1.getD (step init r).2 0 = (step init r).1 := by
        dsimp only [step]
        split_ifs
        · rcases hmin_valid with h0 | ⟨hj, hget⟩
          · exact Or.inl h0
          · exact Or.inr ⟨r, hrF, hj, hget⟩
        · exact hinit
      have hstep_div_init : dividesB m (step init r).1 init.1 = true := by
        dsimp only [step]
        split_ifs with h
        · exact h
        · exact (dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩
      have hstep_div_min : dividesB m (step init r).1 (minEntryRow m r.1).1 = true := by
        dsimp only [step]
        split_ifs with h
        · exact (dividesB_eq_true_iff m _ _).mpr ⟨1, one_mul _⟩
        · exact (divides_total_of_prime_pow hp (minEntryRow m r.1).1 init.1).resolve_left h
      obtain ⟨hdiv_next, hdiv_tl, hres⟩ := ih (step init r) hnext_valid htlF
      refine ⟨dividesB_trans hdiv_next hstep_div_init, ?_, hres⟩
      intro r' hr' x hx
      rcases List.mem_cons.mp hr' with rfl | hr''
      · exact dividesB_trans hdiv_next (dividesB_trans hstep_div_min (hmin_div x hx))
      · exact hdiv_tl r' hr'' x hx
  obtain ⟨_, hdiv, hvalid⟩ := hfold F (0, 0) (Or.inl rfl) (fun _ h ↦ h)
  exact ⟨hdiv, hvalid⟩

theorem modWidth_step {p e n : ℕ} (hp : p.Prime) [NeZero (p ^ e)] {F : ModSystem (p ^ e)}
    (hF : ModWidth (n + 1) F) : ModWidth n (modStep (p ^ e) F) := by
  let m := p ^ e
  intro r hr
  unfold modStep at hr
  dsimp only at hr
  split_ifs at hr with ha hdiv
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    simp [hF r₀ hr₀]
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    have ha0 : (bestPivot m F).1 ≠ 0 := by simpa using ha
    obtain ⟨_, hvalid⟩ := bestPivot_spec hp F
    obtain ⟨r₁, hr₁, _, hget₁⟩ := hvalid.resolve_left ha0
    unfold findPivotRow
    dsimp only
    cases hfind : F.find? (fun r ↦ decide (r.1.getD (bestPivot m F).2 0 = (bestPivot m F).1)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind r₁ hr₁
      simp only [decide_eq_true_eq] at hnone
      exact (hnone hget₁).elim
    | some prow =>
      have hpmem : prow ∈ F := List.mem_of_find?_eq_some hfind
      simp only [Option.getD_some, modClear, List.length_map, List.length_zip,
        List.length_tail, length_swapZero, hF r₀ hr₀, hF prow hpmem, min_self,
        Nat.add_sub_cancel]
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    simp [hF r₀ hr₀]

/-- One minimum-divisibility elimination step preserves satisfiability over `ZMod (p ^ e)`. -/
theorem modSatisfiable_step_iff {p e n : ℕ} (hp : p.Prime) [NeZero (p ^ e)]
    {F : ModSystem (p ^ e)} (hF : ModWidth (n + 1) F) :
    ModSatisfiable n (modStep (p ^ e) F) ↔ ModSatisfiable (n + 1) F := by
  let m := p ^ e
  obtain ⟨hpiv_div, hpiv_valid⟩ := bestPivot_spec hp F
  set a := (bestPivot m F).1 with ha_def
  set j := (bestPivot m F).2 with hj_def
  by_cases ha : a = 0
  · have hzero : ∀ r ∈ F, r.1.headD 0 = 0 := by
      intro r hr
      have hpos : 0 < r.1.length := by rw [hF r hr]; omega
      have hmem : r.1.headD 0 ∈ r.1 := by
        cases h : r.1 with
        | nil => simp [h] at hpos
        | cons x xs => simp
      have hd := hpiv_div r hr (r.1.headD 0) hmem
      rw [ha, dividesB_zero_left_iff] at hd
      exact hd
    have hstep : modStep m F = F.map (fun r ↦ (r.1.tail, r.2)) := by
      unfold modStep; simp [← ha_def, ha]
    rw [hstep]
    constructor
    · rintro ⟨zs, hzs, hholds⟩
      refine ⟨0 :: zs, by simp [hzs], fun r hr ↦ ?_⟩
      rw [modDot_cons, hzero r hr, zero_mul, zero_add]
      exact hholds (r.1.tail, r.2) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    · rintro ⟨xs, hxs, hholds⟩
      cases xs with
      | nil => simp at hxs
      | cons b zs =>
        refine ⟨zs, by simpa using hxs, ?_⟩
        intro r' hr'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        have hh := hholds r hr
        rw [modDot_cons, hzero r hr, zero_mul, zero_add] at hh
        exact hh
  · obtain ⟨r₁, hr₁, hj₁, hget₁⟩ := hpiv_valid.resolve_left ha
    have hj_lt : j < n + 1 := by rwa [← hF r₁ hr₁]
    cases hfind : F.find? (fun r ↦ decide (r.1.getD j 0 = a)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind r₁ hr₁
      simp only [decide_eq_true_eq] at hnone
      exact (hnone hget₁).elim
    | some prow =>
      have hpmem : prow ∈ F := List.mem_of_find?_eq_some hfind
      have hpget : prow.1.getD j 0 = a := by simpa using List.find?_some hfind
      let p' : ModRow m := (swapZero j prow.1, prow.2)
      have hp'_head : p'.1.headD 0 = a := by
        dsimp only [p']
        rw [headD_swapZero j prow.1 (by rw [hF prow hpmem]; exact hj_lt), hpget]
      have ha_div_p' : ∀ x ∈ p'.1, dividesB m a x = true := fun x hx ↦
        hpiv_div prow hpmem x ((mem_swapZero j prow.1 x).mp hx)
      have hne_zero_one : (1 : ZMod m) ≠ 0 := by
        intro h10
        have _ : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one h10.symm
        exact ha (Subsingleton.elim a 0)
      have hfp : findPivotRow m F = prow := by
        unfold findPivotRow
        dsimp only
        rw [← ha_def, ← hj_def, hfind, Option.getD_some]
      by_cases hdiv : dividesB m a p'.2 = true
      · have hstep : modStep m F = F.map (fun r ↦ modClear m p' (swapZero j r.1, r.2)) := by
          unfold modStep
          dsimp only
          rw [hfp, ← ha_def, ← hj_def]
          simp only [beq_iff_eq, ha, ↓reduceIte]
          change (if dividesB m a p'.2 = true then _ else _) = _
          simp only [hdiv, ↓reduceIte, p']
          rfl
        rw [hstep]
        constructor
        · rintro ⟨zs, hzs, hholds⟩
          let u : ZMod m := quotB m a p'.2
          have hu : u * a = p'.2 := quotB_mul_of_divides hdiv
          let ds : List (ZMod m) := p'.1.tail.map (quotB m a)
          have hds_mul : ds.map (fun d ↦ d * a) = p'.1.tail := by
            simp only [ds, List.map_map]
            trans p'.1.tail.map id
            · refine List.map_congr_left fun x hx ↦ ?_
              exact quotB_mul_of_divides (ha_div_p' x (List.mem_of_mem_tail hx))
            · exact List.map_id _
          let y0 : ZMod m := u - modDot ds zs
          let ys : List (ZMod m) := y0 :: zs
          have hys_len : ys.length = n + 1 := by simp [ys, hzs]
          have hp'_holds : modDot p'.1 ys = p'.2 := by
            rw [modDot_cons, hp'_head]
            have htail : modDot p'.1.tail zs = a * modDot ds zs := by
              rw [← hds_mul, modDot_map_mul_right]
            rw [htail]
            calc a * y0 + a * modDot ds zs = u * a := by dsimp [y0]; ring
              _ = p'.2 := hu
          refine ⟨swapZero j ys, by rw [length_swapZero, hys_len], fun r hr ↦ ?_⟩
          have hrlen : r.1.length = n + 1 := hF r hr
          have hjr : j < r.1.length := by rw [hrlen]; exact hj_lt
          rw [← modDot_swapZero j r.1 (swapZero j ys) (by rw [hrlen, length_swapZero, hys_len]) hjr,
            swapZero_involutive]
          let r' : ModRow m := (swapZero j r.1, r.2)
          have hr'_len : r'.1.tail.length = p'.1.tail.length := by
            simp [r', p', length_swapZero, hrlen, hF prow hpmem]
          have hr'_head_div : dividesB m a (r'.1.headD 0) = true := by
            have hpos : 0 < r'.1.length := by
              dsimp [r']; rw [length_swapZero, hrlen]; omega
            have hmem : r'.1.headD 0 ∈ r'.1 := by
              cases h : r'.1 with
              | nil => simp [h] at hpos
              | cons x xs => simp
            exact hpiv_div r hr _ ((mem_swapZero j r.1 _).mp hmem)
          let q : ZMod m := quotB m a (r'.1.headD 0)
          have hq : q * a = r'.1.headD 0 := quotB_mul_of_divides hr'_head_div
          have hclr := hholds (modClear m p' r') (List.mem_map.mpr ⟨r, hr, rfl⟩)
          dsimp only [modClear] at hclr
          rw [hp'_head, modDot_sub_mul q hr'_len zs] at hclr
          rw [modDot_cons] at hp'_holds ⊢
          rw [hp'_head] at hp'_holds
          calc r'.1.headD 0 * y0 + modDot r'.1.tail zs
              = q * (a * y0 + modDot p'.1.tail zs) +
                  (modDot r'.1.tail zs - q * modDot p'.1.tail zs) := by
                rw [← hq]; ring
            _ = q * p'.2 + (r'.2 - q * p'.2) := by rw [hp'_holds, hclr]
            _ = r'.2 := by ring
        · rintro ⟨xs, hxs, hholds⟩
          let ys := swapZero j xs
          have hys_len : ys.length = n + 1 := by rw [length_swapZero, hxs]
          cases hys_eq : ys with
          | nil => simp [hys_eq] at hys_len
          | cons y0 zs =>
            have hzs_len : zs.length = n := by simpa [hys_eq] using hys_len
            have hp'_holds : modDot p'.1 (y0 :: zs) = p'.2 := by
              rw [← hys_eq]
              have hjp : j < prow.1.length := by rw [hF prow hpmem]; exact hj_lt
              rw [modDot_swapZero j prow.1 xs (by rw [hF prow hpmem, hxs]) hjp]
              exact hholds prow hpmem
            refine ⟨zs, hzs_len, fun e' he' ↦ ?_⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he'
            let r' : ModRow m := (swapZero j r.1, r.2)
            have hrlen : r.1.length = n + 1 := hF r hr
            have hjr : j < r.1.length := by rw [hrlen]; exact hj_lt
            have hr'_holds : modDot r'.1 (y0 :: zs) = r'.2 := by
              rw [← hys_eq, modDot_swapZero j r.1 xs (by rw [hrlen, hxs]) hjr]
              exact hholds r hr
            have hr'_len : r'.1.tail.length = p'.1.tail.length := by
              simp [r', p', length_swapZero, hrlen, hF prow hpmem]
            have hr'_head_div : dividesB m a (r'.1.headD 0) = true := by
              have hpos : 0 < r'.1.length := by
                dsimp [r']; rw [length_swapZero, hrlen]; omega
              have hmem : r'.1.headD 0 ∈ r'.1 := by
                cases h : r'.1 with
                | nil => simp [h] at hpos
                | cons x xs => simp
              exact hpiv_div r hr _ ((mem_swapZero j r.1 _).mp hmem)
            let q : ZMod m := quotB m a (r'.1.headD 0)
            have hq : q * a = r'.1.headD 0 := quotB_mul_of_divides hr'_head_div
            dsimp only [modClear]
            rw [hp'_head, modDot_sub_mul q hr'_len zs]
            rw [modDot_cons] at hp'_holds hr'_holds
            rw [hp'_head] at hp'_holds
            calc modDot r'.1.tail zs - q * modDot p'.1.tail zs
                = (r'.1.headD 0 * y0 + modDot r'.1.tail zs) -
                    q * (a * y0 + modDot p'.1.tail zs) := by
                  rw [← hq]; ring
              _ = r'.2 - q * p'.2 := by rw [hr'_holds, hp'_holds]
      · have hstep : modStep m F = F.map (fun r ↦ (r.1.tail.map (fun _ ↦ 0), 1)) := by
          unfold modStep
          dsimp only
          rw [hfp, ← ha_def, ← hj_def]
          simp only [beq_iff_eq, ha, ↓reduceIte]
          change (if dividesB m a p'.2 = true then _ else _) = _
          simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hstep]
        constructor
        · rintro ⟨zs, _, hholds⟩
          have hbad := hholds (prow.1.tail.map (fun _ ↦ 0), 1)
            (List.mem_map.mpr ⟨prow, hpmem, rfl⟩)
          have hzero_dot : ∀ (l xs : List (ZMod m)), modDot (l.map (fun _ ↦ 0)) xs = 0 := by
            intro l
            induction l with
            | nil => intro xs; simp [modDot]
            | cons _ tl ih =>
              intro xs; cases xs with
              | nil => simp [modDot]
              | cons _ xs => simp only [List.map_cons, modDot, zero_mul, zero_add, ih]
          rw [hzero_dot] at hbad
          exact (hne_zero_one hbad.symm).elim
        · rintro ⟨xs, hxs, hholds⟩
          let ys := swapZero j xs
          have hys_len : ys.length = n + 1 := by rw [length_swapZero, hxs]
          cases hys_eq : ys with
          | nil => simp [hys_eq] at hys_len
          | cons y0 zs =>
            have hjp : j < prow.1.length := by rw [hF prow hpmem]; exact hj_lt
            have hp'_holds : modDot p'.1 (y0 :: zs) = p'.2 := by
              rw [← hys_eq, modDot_swapZero j prow.1 xs (by rw [hF prow hpmem, hxs]) hjp]
              exact hholds prow hpmem
            let ds : List (ZMod m) := p'.1.tail.map (quotB m a)
            have hds_mul : ds.map (fun d ↦ d * a) = p'.1.tail := by
              simp only [ds, List.map_map]
              trans p'.1.tail.map id
              · refine List.map_congr_left fun x hx ↦ ?_
                exact quotB_mul_of_divides (ha_div_p' x (List.mem_of_mem_tail hx))
              · exact List.map_id _
            rw [modDot_cons, hp'_head, ← hds_mul, modDot_map_mul_right] at hp'_holds
            have hdiv_yes : dividesB m a p'.2 = true :=
              (dividesB_eq_true_iff m a p'.2).mpr ⟨y0 + modDot ds zs, by rw [← hp'_holds]; ring⟩
            exact (hdiv hdiv_yes).elim

theorem modElimination_correct {p e n : ℕ} (hp : p.Prime) [NeZero (p ^ e)]
    {F : ModSystem (p ^ e)} (hF : ModWidth n F) :
    ((modStep (p ^ e))^[n] F).all (fun r ↦ decide (r.2 = 0)) = true ↔
      ModSatisfiable n F := by
  induction n generalizing F with
  | zero =>
    simp only [Function.iterate_zero_apply, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨[], rfl, fun r hr ↦ ?_⟩
      have hnil : r.1 = [] := List.eq_nil_of_length_eq_zero (hF r hr)
      simpa [hnil, modDot] using (h r hr).symm
    · rintro ⟨xs, _, hholds⟩ r hr
      have hnil : r.1 = [] := List.eq_nil_of_length_eq_zero (hF r hr)
      simpa [hnil, modDot] using (hholds r hr).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (modWidth_step hp hF), modSatisfiable_step_iff hp hF]

/-- Soundness and completeness of `modDecide` over every prime-power ring `ZMod (p ^ e)`. -/
theorem modDecide_eq_true_iff {p e : ℕ} (hp : p.Prime) [NeZero (p ^ e)] (q : ModInput (p ^ e)) :
    modDecide (p ^ e) q = true ↔ ModWidth q.1 q.2 ∧ ModSatisfiable q.1 q.2 := by
  simp only [modDecide, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_right fun h ↦ by
    simpa only [List.all_eq_true, decide_eq_true_eq] using modElimination_correct hp h

/-! ### Search-to-Decision Solver over `ZMod m` -/

/-- Substitute `x_0 := v` into every equation and drop column `0`. -/
@[expose] def substHead (m : ℕ) (v : ZMod m) (F : ModSystem m) : ModSystem m :=
  F.map (fun r ↦ (r.1.tail, r.2 - r.1.headD 0 * v))

theorem modWidth_substHead {m n : ℕ} (v : ZMod m) {F : ModSystem m}
    (hF : ModWidth (n + 1) F) : ModWidth n (substHead m v F) := by
  intro r hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  simp [hF r₀ hr₀]

theorem modHolds_substHead_iff {m : ℕ} (v : ZMod m) (F : ModSystem m) (zs : List (ZMod m)) :
    ModHolds (substHead m v F) zs ↔ ModHolds F (v :: zs) := by
  constructor
  · intro h r hr
    have hh := h (r.1.tail, r.2 - r.1.headD 0 * v) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [modDot_cons, hh]
    ring
  · intro h r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have hh := h r hr
    rw [modDot_cons] at hh
    rw [← hh]
    ring

/-- One search-to-decision step fixing the next coordinate of a satisfying assignment. -/
noncomputable def solveStep (m : ℕ) [NeZero m]
    (state : (ℕ × ModSystem m) × List (ZMod m)) : (ℕ × ModSystem m) × List (ZMod m) :=
  let w := state.1.1
  let F := state.1.2
  let revAns := state.2
  let v := ((Finset.univ : Finset (ZMod m)).toList.find?
    (fun x ↦ modDecide m (w - 1, substHead m x F))).getD 0
  ((w - 1, substHead m v F), v :: revAns)

/-- Search-to-decision solver returning a satisfying assignment over `ZMod m`. -/
noncomputable def modSolve (m : ℕ) [NeZero m] (q : ModInput m) : List (ZMod m) :=
  (((solveStep m)^[q.1] ((q.1, q.2), [])).2).reverse

/-- Correctness of `modSolve` on every satisfiable prime-power linear system. -/
theorem modSolve_correct {p e : ℕ} (hp : p.Prime) [NeZero (p ^ e)] (q : ModInput (p ^ e))
    (hw : ModWidth q.1 q.2) (hsat : ModSatisfiable q.1 q.2) :
    (modSolve (p ^ e) q).length = q.1 ∧ ModHolds q.2 (modSolve (p ^ e) q) := by
  let m := p ^ e
  have hiter : ∀ (n : ℕ) (F : ModSystem m) (rev : List (ZMod m)),
      ModWidth n F → ModSatisfiable n F →
      ∃ ans : List (ZMod m),
        ans.length = n ∧ ModHolds F ans ∧
          ((solveStep m)^[n] ((n, F), rev)).2 = ans.reverse ++ rev := by
    intro n
    induction n with
    | zero =>
      intro F rev hF hS
      obtain ⟨xs, hxs, hholds⟩ := hS
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
      subst hnil
      exact ⟨[], rfl, hholds, rfl⟩
    | succ n ih =>
      intro F rev hF hS
      obtain ⟨xs, hxs, hholds⟩ := hS
      cases xs with
      | nil => simp at hxs
      | cons x0 zs =>
        have hzs : zs.length = n := by simpa using hxs
        have hsat_x0 : modDecide m (n, substHead m x0 F) = true := by
          rw [modDecide_eq_true_iff hp]
          exact ⟨modWidth_substHead x0 hF, zs, hzs, (modHolds_substHead_iff x0 F zs).mpr hholds⟩
        let v := ((Finset.univ : Finset (ZMod m)).toList.find?
          (fun x ↦ modDecide m (n, substHead m x F))).getD 0
        have hv_sat : modDecide m (n, substHead m v F) = true := by
          dsimp only [v]
          cases hfind : (Finset.univ : Finset (ZMod m)).toList.find?
              (fun x ↦ modDecide m (n, substHead m x F)) with
          | none =>
            have hnone := List.find?_eq_none.mp hfind x0
              (Finset.mem_toList.mpr (Finset.mem_univ x0))
            simp [hsat_x0] at hnone
          | some x =>
            simpa using List.find?_some hfind
        obtain ⟨hw', hsat'⟩ := (modDecide_eq_true_iff hp _).mp hv_sat
        obtain ⟨ans, hans_len, hans_holds, hrec⟩ := ih (substHead m v F) (v :: rev) hw' hsat'
        refine ⟨v :: ans, by simp [hans_len], (modHolds_substHead_iff v F ans).mp hans_holds, ?_⟩
        rw [Function.iterate_succ_apply]
        have hstep_eq : solveStep m ((n + 1, F), rev) = ((n, substHead m v F), v :: rev) := by
          simp [solveStep, v]
        rw [hstep_eq, hrec]
        simp [List.reverse_cons, List.append_assoc]
  obtain ⟨ans, hans_len, hans_holds, hrec⟩ := hiter q.1 q.2 [] hw hsat
  unfold modSolve
  rw [hrec, List.append_nil, List.reverse_reverse]
  exact ⟨hans_len, hans_holds⟩

/-! ### Native Multi-Tape Polynomial-Time Certificates -/

private theorem length_encModSystem_map_le (m : ℕ) [NeZero m] (f : ModRow m → ModRow m)
    (hf : ∀ r, (f r).1.length ≤ r.1.length) (F : ModSystem m) :
    (encModSystem m (F.map f)).length ≤ (encModSystem m F).length := by
  refine length_encList_map_le (encModRow m) (encModRow m) fun r _ ↦ ?_
  rw [length_encModRow, length_encModRow]
  have hr := hf r
  have hmul : (f r).1.length * (2 * m + 1) ≤ r.1.length * (2 * m + 1) :=
    Nat.mul_le_mul_right _ hr
  omega

private theorem length_modStep_le (m : ℕ) [NeZero m] (F : ModSystem m) :
    (encModSystem m (modStep m F)).length ≤ (encModSystem m F).length := by
  unfold modStep
  dsimp only
  split_ifs
  · exact length_encModSystem_map_le m _ (fun r ↦ by simp) F
  · refine length_encModSystem_map_le m _ (fun r ↦ ?_) F
    simp only [modClear, List.length_map, List.length_zip, List.length_tail, length_swapZero]
    exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _)
  · exact length_encModSystem_map_le m _ (fun r ↦ by simp) F

private theorem computableInPolyTime_dividesB (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : ZMod m × ZMod m ↦ dividesB m p.1 p.2)
      (encPair (encZMod m) (encZMod m)) encBool :=
  .of_finite _

private theorem computableInPolyTime_quotB (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : ZMod m × ZMod m ↦ quotB m p.1 p.2)
      (encPair (encZMod m) (encZMod m)) (encZMod m) :=
  .of_finite _

private theorem computableInPolyTime_minEntryRow (m : ℕ) [NeZero m] :
    ComputableInPolyTime (minEntryRow m) (encList (encZMod m))
      (encPair (encZMod m) encUnary) := by
  let encS := encPair (encZMod m) encUnary
  have hstep : ComputableInPolyTime
      (fun p : (ZMod m × ℕ) × (ZMod m × ℕ) ↦
        if dividesB m p.2.1 p.1.1 then p.2 else p.1)
      (encPair encS encS) encS := by
    have hcond : ComputableInPolyTime
        (fun p : (ZMod m × ℕ) × (ZMod m × ℕ) ↦ dividesB m p.2.1 p.1.1)
        (encPair encS encS) encBool :=
      (computableInPolyTime_dividesB m).comp
        (((ComputableInPolyTime.fst (encZMod m) encUnary).comp (.snd encS encS)).prod
          ((ComputableInPolyTime.fst (encZMod m) encUnary).comp (.fst encS encS)))
    exact ComputableInPolyTime.ite hcond (.snd encS encS) (.fst encS encS)
  have hB : PolyBounded (fun cs : List (ZMod m) ↦ (encList (encZMod m) cs).length)
      (fun cs : List (ZMod m) ↦ 2 * m + 1 + cs.length) := by
    refine ⟨fun n ↦ n + (2 * m + 1), by fun_prop, fun cs ↦ ?_⟩
    dsimp only
    have hlen : cs.length ≤ (encList (encZMod m) cs).length := length_le_length_encList _ _
    omega
  have hstates : ∀ (cs : List (ZMod m)) (i : ℕ), i ≤ cs.zipIdx.length →
      (encS ((cs.zipIdx.take i).foldl
        (fun best pair ↦ if dividesB m pair.1 best.1 then pair else best) (0, 0))).length ≤
        2 * m + 1 + cs.length := by
    intro cs i _
    have hle : ((cs.zipIdx.take i).foldl
        (fun best pair ↦ if dividesB m pair.1 best.1 then pair else best) (0, 0)).2 ≤
        cs.length := by
      have hinv : ∀ (l : List (ZMod m × ℕ)) (init : ZMod m × ℕ),
          init.2 ≤ cs.length → (∀ q ∈ l, q.2 ≤ cs.length) →
          (l.foldl (fun best pair ↦ if dividesB m pair.1 best.1 then pair else best) init).2 ≤
            cs.length := by
        intro l
        induction l with
        | nil => intro init h _; exact h
        | cons hd tl ih =>
          intro init h hmem
          apply ih
          · dsimp only
            split_ifs
            · exact hmem hd List.mem_cons_self
            · exact h
          · intro q hq; exact hmem q (List.mem_cons_of_mem hd hq)
      apply hinv _ _ (Nat.zero_le _)
      intro q hq
      have hq' := List.mem_zipIdx (List.mem_of_mem_take hq)
      omega
    rw [length_encPair, length_encZMod, encUnary_apply, List.length_replicate]
    omega
  exact ComputableInPolyTime.foldl' (by fun_prop) (.const (0, 0)) hstep hB hstates

private theorem computableInPolyTime_bestPivot (m : ℕ) [NeZero m] :
    ComputableInPolyTime (bestPivot m) (encModSystem m) (encPair (encZMod m) encUnary) := by
  let encS := encPair (encZMod m) encUnary
  have hmin := computableInPolyTime_minEntryRow m
  have hstep : ComputableInPolyTime
      (fun p : (ZMod m × ℕ) × ModRow m ↦
        let c := minEntryRow m p.2.1
        if dividesB m c.1 p.1.1 then c else p.1)
      (encPair encS (encModRow m)) encS := by
    have hc : ComputableInPolyTime (fun p : (ZMod m × ℕ) × ModRow m ↦ minEntryRow m p.2.1)
        (encPair encS (encModRow m)) encS :=
      hmin.comp ((ComputableInPolyTime.fst (encList (encZMod m)) (encZMod m)).comp
        (.snd encS (encModRow m)))
    have hcond : ComputableInPolyTime
        (fun p : (ZMod m × ℕ) × ModRow m ↦ dividesB m (minEntryRow m p.2.1).1 p.1.1)
        (encPair encS (encModRow m)) encBool :=
      (computableInPolyTime_dividesB m).comp
        (((ComputableInPolyTime.fst (encZMod m) encUnary).comp hc).prod
          ((ComputableInPolyTime.fst (encZMod m) encUnary).comp (.fst encS (encModRow m))))
    exact ComputableInPolyTime.ite hcond hc (.fst encS (encModRow m))
  have hB : PolyBounded (fun F : ModSystem m ↦ (encModSystem m F).length)
      (fun F : ModSystem m ↦ 2 * m + 1 + (encModSystem m F).length) := by
    refine ⟨fun n ↦ n + (2 * m + 1), by fun_prop, fun F ↦ ?_⟩
    dsimp only
    omega
  have hstates : ∀ (F : ModSystem m) (i : ℕ), i ≤ F.length →
      (encS ((F.take i).foldl (fun best r ↦
        let c := minEntryRow m r.1
        if dividesB m c.1 best.1 then c else best) (0, 0))).length ≤
        2 * m + 1 + (encModSystem m F).length := by
    intro F i _
    have hrow_le (r : ModRow m) (hr : r ∈ F) :
        (minEntryRow m r.1).2 ≤ (encModSystem m F).length := by
      have h1 : (minEntryRow m r.1).2 ≤ r.1.length := by
        have hinv : ∀ (l : List (ZMod m × ℕ)) (init : ZMod m × ℕ),
            init.2 ≤ r.1.length → (∀ q ∈ l, q.2 ≤ r.1.length) →
            (l.foldl (fun best pair ↦ if dividesB m pair.1 best.1 then pair else best) init).2 ≤
              r.1.length := by
          intro l; induction l with
          | nil => intro init h _; exact h
          | cons hd tl ih =>
            intro init h hmem
            apply ih
            · dsimp only
              split_ifs
              · exact hmem hd List.mem_cons_self
              · exact h
            · intro q hq; exact hmem q (List.mem_cons_of_mem hd hq)
        apply hinv _ _ (Nat.zero_le _)
        intro q hq
        have hq' := List.mem_zipIdx hq
        omega
      have h2 : r.1.length ≤ (encModRow m r).length := by
        rw [length_encModRow]
        have hm : r.1.length ≤ r.1.length * (2 * m + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h3 : (encModRow m r).length ≤ (encModSystem m F).length := by
        have hsum := sum_length_le_length_encList (enc := encModRow m) F
        have hmem : (encModRow m r).length ∈ F.map (fun x ↦ (encModRow m x).length) :=
          List.mem_map.mpr ⟨r, hr, rfl⟩
        exact (List.le_sum_of_mem hmem).trans hsum
      omega
    have hle : ((F.take i).foldl (fun best r ↦
        let c := minEntryRow m r.1
        if dividesB m c.1 best.1 then c else best) (0, 0)).2 ≤ (encModSystem m F).length := by
      have hinv : ∀ (L : ModSystem m) (init : ZMod m × ℕ),
          init.2 ≤ (encModSystem m F).length → (∀ r ∈ L, r ∈ F) →
          (L.foldl (fun best r ↦
            let c := minEntryRow m r.1
            if dividesB m c.1 best.1 then c else best) init).2 ≤
            (encModSystem m F).length := by
        intro L; induction L with
        | nil => intro init h _; exact h
        | cons r tl ih =>
          intro init h hsub
          apply ih
          · dsimp only
            split_ifs
            · exact hrow_le r (hsub r List.mem_cons_self)
            · exact h
          · intro r' hr'; exact hsub r' (List.mem_cons_of_mem r hr')
      exact hinv _ _ (Nat.zero_le _) (fun r hr ↦ List.mem_of_mem_take hr)
    rw [length_encPair, length_encZMod, encUnary_apply, List.length_replicate]
    omega
  exact ComputableInPolyTime.foldl' .id' (.const (0, 0)) hstep hB hstates

private theorem computableInPolyTime_swapZero (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : ℕ × List (ZMod m) ↦ swapZero p.1 p.2)
      (encPair encUnary (encList (encZMod m))) (encList (encZMod m)) := by
  let encIn := encPair encUnary (encList (encZMod m))
  have heq : (fun p : ℕ × List (ZMod m) ↦ swapZero p.1 p.2) =
      fun p ↦ if (p.1 == 0 || p.2.length ≤ p.1) || p.2.isEmpty then p.2
        else
          p.2.getD p.1 0 ::
            (p.2.tail.take (p.1 - 1) ++ (p.2.headD 0 :: p.2.tail.drop p.1)) := by
    funext ⟨j, cs⟩
    cases cs with
    | nil => simp [swapZero]
    | cons c0 rest =>
      simp only [swapZero, List.isEmpty_cons, Bool.or_false, List.headD_cons, List.tail_cons]
      split_ifs with h
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at h
        congr 1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h.2, Option.getD_some, Option.getD_some]
  rw [heq]
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List (ZMod m) ↦ (p.1 == 0 || p.2.length ≤ p.1) || p.2.isEmpty)
      encIn encBool := by fun_prop
  have hget : ComputableInPolyTime (fun p : ℕ × List (ZMod m) ↦ p.2.getD p.1 0)
      encIn (encZMod m) :=
    (ComputableInPolyTime.listGetD (0 : ZMod m)).comp
      ((ComputableInPolyTime.snd _ _).prod (.fst _ _))
  have hbody : ComputableInPolyTime
      (fun p : ℕ × List (ZMod m) ↦
        p.2.tail.take (p.1 - 1) ++ (p.2.headD 0 :: p.2.tail.drop p.1))
      encIn (encList (encZMod m)) := by fun_prop
  exact ComputableInPolyTime.ite hcond (.snd _ _)
    ((ComputableInPolyTime.cons (encZMod m)).comp (hget.prod hbody))

private theorem computableInPolyTime_modClear (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : ModRow m × ModRow m ↦ modClear m p.1 p.2)
      (encPair (encModRow m) (encModRow m)) (encModRow m) := by
  let encIn := encPair (encModRow m) (encModRow m)
  have hq : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦ quotB m (p.1.1.headD 0) (p.2.1.headD 0))
      encIn (encZMod m) :=
    (computableInPolyTime_quotB m).comp ((by fun_prop : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦ (p.1.1.headD 0, p.2.1.headD 0))
      encIn (encPair (encZMod m) (encZMod m))))
  have hsub : ComputableInPolyTime
      (fun x : ZMod m × (ZMod m × ZMod m) ↦ x.2.1 - x.1 * x.2.2)
      (encPair (encZMod m) (encPair (encZMod m) (encZMod m))) (encZMod m) :=
    .of_finite _
  have hzip : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦ p.2.1.tail.zip p.1.1.tail)
      encIn (encList (encPair (encZMod m) (encZMod m))) := by
    fun_prop
  have hcoeffs : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦
        let q := quotB m (p.1.1.headD 0) (p.2.1.headD 0)
        (p.2.1.tail.zip p.1.1.tail).map (fun x ↦ x.1 - q * x.2))
      encIn (encList (encZMod m)) :=
    ComputableInPolyTime.mapWithInput hzip
      (hsub.comp ((hq.comp (.fst encIn _)).prod (.snd encIn _)))
  have hrhs : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦
        let q := quotB m (p.1.1.headD 0) (p.2.1.headD 0)
        p.2.2 - q * p.1.2)
      encIn (encZMod m) :=
    hsub.comp (hq.prod ((by fun_prop : ComputableInPolyTime
      (fun p : ModRow m × ModRow m ↦ (p.2.2, p.1.2))
      encIn (encPair (encZMod m) (encZMod m)))))
  exact hcoeffs.prod hrhs

private theorem computableInPolyTime_findPivotRow (m : ℕ) [NeZero m] :
    ComputableInPolyTime (findPivotRow m) (encModSystem m) (encModRow m) := by
  have hpiv := computableInPolyTime_bestPivot m
  have ha : ComputableInPolyTime (fun F : ModSystem m ↦ (bestPivot m F).1)
      (encModSystem m) (encZMod m) :=
    (ComputableInPolyTime.fst (encZMod m) encUnary).comp hpiv
  have hj : ComputableInPolyTime (fun F : ModSystem m ↦ (bestPivot m F).2)
      (encModSystem m) encUnary :=
    (ComputableInPolyTime.snd (encZMod m) encUnary).comp hpiv
  have htest_eq : ComputableInPolyTime
      (fun x : ZMod m × ZMod m ↦ decide (x.1 = x.2))
      (encPair (encZMod m) (encZMod m)) encBool := .of_finite _
  have hfind : ComputableInPolyTime
      (fun F : ModSystem m ↦
        F.find? (fun r ↦ decide (r.1.getD (bestPivot m F).2 0 = (bestPivot m F).1)))
      (encModSystem m) (encOption (encModRow m)) := by
    refine ComputableInPolyTime.findWithInput .id' ?_
    have hget : ComputableInPolyTime
        (fun q : ModSystem m × ModRow m ↦ q.2.1.getD (bestPivot m q.1).2 0)
        (encPair (encModSystem m) (encModRow m)) (encZMod m) :=
      (ComputableInPolyTime.listGetD (0 : ZMod m)).comp
        (((ComputableInPolyTime.fst _ _).comp (.snd _ _)).prod (hj.comp (.fst _ _)))
    exact htest_eq.comp (hget.prod (ha.comp (.fst _ _)))
  exact ComputableInPolyTime.optionGetDWithInput hfind (.const ([], 0))

private theorem computableInPolyTime_modStep_branch1 (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun F : ModSystem m ↦
        F.map (fun r ↦ modClear m
          (swapZero (bestPivot m F).2 (findPivotRow m F).1, (findPivotRow m F).2)
          (swapZero (bestPivot m F).2 r.1, r.2)))
      (encModSystem m) (encModSystem m) := by
  have hj : ComputableInPolyTime (fun F : ModSystem m ↦ (bestPivot m F).2)
      (encModSystem m) encUnary :=
    (ComputableInPolyTime.snd (encZMod m) encUnary).comp (computableInPolyTime_bestPivot m)
  have hp := computableInPolyTime_findPivotRow m
  have hp' : ComputableInPolyTime
      (fun F : ModSystem m ↦
        ((swapZero (bestPivot m F).2 (findPivotRow m F).1, (findPivotRow m F).2) : ModRow m))
      (encModSystem m) (encModRow m) :=
    ((computableInPolyTime_swapZero m).comp
      (hj.prod ((ComputableInPolyTime.fst (encList (encZMod m)) (encZMod m)).comp hp))).prod
      ((ComputableInPolyTime.snd (encList (encZMod m)) (encZMod m)).comp hp)
  have hfst : ComputableInPolyTime (fun q : ModSystem m × ModRow m ↦ q.1)
      (encPair (encModSystem m) (encModRow m)) (encModSystem m) :=
    ComputableInPolyTime.fst (encModSystem m) (encModRow m)
  have hsnd : ComputableInPolyTime (fun q : ModSystem m × ModRow m ↦ q.2)
      (encPair (encModSystem m) (encModRow m)) (encModRow m) :=
    ComputableInPolyTime.snd (encModSystem m) (encModRow m)
  have hr' : ComputableInPolyTime
      (fun q : ModSystem m × ModRow m ↦
        ((swapZero (bestPivot m q.1).2 q.2.1, q.2.2) : ModRow m))
      (encPair (encModSystem m) (encModRow m)) (encModRow m) :=
    ((computableInPolyTime_swapZero m).comp
      ((hj.comp hfst).prod
        ((ComputableInPolyTime.fst (encList (encZMod m)) (encZMod m)).comp hsnd))).prod
      ((ComputableInPolyTime.snd (encList (encZMod m)) (encZMod m)).comp hsnd)
  have hg := (computableInPolyTime_modClear m).comp ((hp'.comp hfst).prod hr')
  exact ComputableInPolyTime.mapWithInput (encA := encModRow m) (encB := encModRow m)
    (ComputableInPolyTime.id' (encIn := encModSystem m)) hg

private theorem computableInPolyTime_modStep (m : ℕ) [NeZero m] :
    ComputableInPolyTime (modStep m) (encModSystem m) (encModSystem m) := by
  have ha : ComputableInPolyTime (fun F : ModSystem m ↦ (bestPivot m F).1)
      (encModSystem m) (encZMod m) :=
    (ComputableInPolyTime.fst (encZMod m) encUnary).comp (computableInPolyTime_bestPivot m)
  have hcond0 : ComputableInPolyTime (fun F : ModSystem m ↦ (bestPivot m F).1 == 0)
      (encModSystem m) encBool :=
    (ComputableInPolyTime.of_finite (fun x : ZMod m ↦ x == 0)).comp ha
  have htailRow : ComputableInPolyTime (fun r : ModRow m ↦ (r.1.tail, r.2))
      (encModRow m) (encModRow m) :=
    ((ComputableInPolyTime.listTail (encZMod m)).comp (.fst _ _)).prod (.snd _ _)
  have hbranch0 : ComputableInPolyTime (fun F : ModSystem m ↦ F.map (fun r ↦ (r.1.tail, r.2)))
      (encModSystem m) (encModSystem m) :=
    ComputableInPolyTime.map htailRow
  have hdiv : ComputableInPolyTime
      (fun F : ModSystem m ↦ dividesB m (bestPivot m F).1 (findPivotRow m F).2)
      (encModSystem m) encBool :=
    (computableInPolyTime_dividesB m).comp
      (ha.prod ((ComputableInPolyTime.snd _ _).comp (computableInPolyTime_findPivotRow m)))
  have hbranch2 : ComputableInPolyTime
      (fun F : ModSystem m ↦
        F.map (fun r ↦ (r.1.tail.map (fun _ ↦ (0 : ZMod m)), (1 : ZMod m))))
      (encModSystem m) (encModSystem m) := by
    have h0 : ComputableInPolyTime (fun l : List (ZMod m) ↦ l.map (fun _ ↦ (0 : ZMod m)))
        (encList (encZMod m)) (encList (encZMod m)) :=
      ComputableInPolyTime.map (encA := encZMod m) (encB := encZMod m) (.const 0)
    have hzero_row : ComputableInPolyTime
        (fun r : ModRow m ↦ (r.1.tail.map (fun _ ↦ (0 : ZMod m)), (1 : ZMod m)))
        (encModRow m) (encModRow m) :=
      (h0.comp ((ComputableInPolyTime.listTail (encZMod m)).comp (.fst _ _))).prod (.const 1)
    exact ComputableInPolyTime.map hzero_row
  have hite := ComputableInPolyTime.ite hcond0 hbranch0
    (ComputableInPolyTime.ite hdiv (computableInPolyTime_modStep_branch1 m) hbranch2)
  have hfun : (fun F : ModSystem m ↦
      if (bestPivot m F).1 == 0 then F.map (fun r ↦ (r.1.tail, r.2))
      else if dividesB m (bestPivot m F).1 (findPivotRow m F).2 then
        F.map (fun r ↦ modClear m
          (swapZero (bestPivot m F).2 (findPivotRow m F).1, (findPivotRow m F).2)
          (swapZero (bestPivot m F).2 r.1, r.2))
      else F.map (fun r ↦ (r.1.tail.map (fun _ ↦ (0 : ZMod m)), (1 : ZMod m)))) = modStep m := by
    funext F
    unfold modStep
    rfl
  rwa [hfun] at hite

/-- `modDecide` runs in polynomial time on a native multi-tape Turing machine. -/
theorem computableInPolyTime_modDecide (m : ℕ) [NeZero m] :
    ComputableInPolyTime (modDecide m) (encModInput m) encBool := by
  have hloop : ComputableInPolyTime
      (fun q : ModInput m ↦ (modStep m)^[q.1] q.2) (encModInput m) (encModSystem m) :=
    .iterate_of_bounded_growth (by fun_prop) (by fun_prop)
      (computableInPolyTime_modStep m) (growth := 0)
      (fun F ↦ by simpa using length_modStep_le m F)
  have hwidth : ComputableInPolyTime
      (fun q : ModInput m ↦ q.2.all (fun r ↦ decide (r.1.length = q.1)))
      (encModInput m) encBool := by
    fun_prop
  have hzero : ComputableInPolyTime
      (fun F : ModSystem m ↦ F.all (fun r ↦ decide (r.2 = 0)))
      (encModSystem m) encBool := by
    have hpred : ComputableInPolyTime (fun r : ModRow m ↦ decide (r.2 = 0))
        (encModRow m) encBool :=
      (ComputableInPolyTime.of_finite (fun x : ZMod m ↦ decide (x = 0))).comp
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.allWithInput .id' (hpred.comp (.snd _ _))
  exact hwidth.bool_and' (hzero.comp hloop)

private theorem computableInPolyTime_substHead (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : ZMod m × ModSystem m ↦ substHead m p.1 p.2)
      (encPair (encZMod m) (encModSystem m)) (encModSystem m) := by
  let encIn := encPair (encZMod m) (encModSystem m)
  have hsub : ComputableInPolyTime
      (fun x : (ZMod m × ZMod m) × ZMod m ↦ x.1.1 - x.1.2 * x.2)
      (encPair (encPair (encZMod m) (encZMod m)) (encZMod m)) (encZMod m) := .of_finite _
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.snd (encZMod m) (encModSystem m)) ?_
  have htail : ComputableInPolyTime (fun q : (ZMod m × ModSystem m) × ModRow m ↦ q.2.1.tail)
      (encPair encIn (encModRow m)) (encList (encZMod m)) :=
    (ComputableInPolyTime.listTail (encZMod m)).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hhead : ComputableInPolyTime (fun q : (ZMod m × ModSystem m) × ModRow m ↦ q.2.1.headD 0)
      (encPair encIn (encModRow m)) (encZMod m) :=
    (ComputableInPolyTime.headD (0 : ZMod m)).comp
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hrhs : ComputableInPolyTime
      (fun q : (ZMod m × ModSystem m) × ModRow m ↦ q.2.2 - q.2.1.headD 0 * q.1.1)
      (encPair encIn (encModRow m)) (encZMod m) :=
    hsub.comp ((((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod hhead).prod
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  exact htail.prod hrhs

private theorem computableInPolyTime_solveStep (m : ℕ) [NeZero m] :
    ComputableInPolyTime (solveStep m)
      (encPair (encModInput m) (encList (encZMod m)))
      (encPair (encModInput m) (encList (encZMod m))) := by
  let encSt := encPair (encModInput m) (encList (encZMod m))
  have hw : ComputableInPolyTime
      (fun st : ModInput m × List (ZMod m) ↦ st.1.1 - 1) encSt encUnary := by
    fun_prop
  have hF : ComputableInPolyTime
      (fun st : ModInput m × List (ZMod m) ↦ st.1.2) encSt (encModSystem m) :=
    (ComputableInPolyTime.snd encUnary (encModSystem m)).comp (.fst _ _)
  have htest : ∀ x : ZMod m,
      ComputableInPolyTime
        (fun st : ModInput m × List (ZMod m) ↦ modDecide m (st.1.1 - 1, substHead m x st.1.2))
        encSt encBool := fun x ↦
    (computableInPolyTime_modDecide m).comp
      (hw.prod ((computableInPolyTime_substHead m).comp ((ComputableInPolyTime.const x).prod hF)))
  have hfind : ∀ l : List (ZMod m),
      ComputableInPolyTime
        (fun st : ModInput m × List (ZMod m) ↦
          (l.find? (fun x ↦ modDecide m (st.1.1 - 1, substHead m x st.1.2))).getD 0)
        encSt (encZMod m) := by
    intro l
    induction l with
    | nil => exact .const 0
    | cons x xs ih =>
      have heq : (fun st : ModInput m × List (ZMod m) ↦
          ((x :: xs).find? (fun y ↦ modDecide m (st.1.1 - 1, substHead m y st.1.2))).getD 0) =
          fun st ↦ if modDecide m (st.1.1 - 1, substHead m x st.1.2) then x
            else (xs.find? (fun y ↦ modDecide m (st.1.1 - 1, substHead m y st.1.2))).getD 0 := by
        funext st
        simp only [List.find?_cons]
        cases h : modDecide m (st.1.1 - 1, substHead m x st.1.2) <;> simp
      rw [heq]
      exact ComputableInPolyTime.ite (htest x) (.const x) ih
  have hv := hfind (Finset.univ : Finset (ZMod m)).toList
  have hF' : ComputableInPolyTime
      (fun st : ModInput m × List (ZMod m) ↦
        let v := ((Finset.univ : Finset (ZMod m)).toList.find?
          (fun x ↦ modDecide m (st.1.1 - 1, substHead m x st.1.2))).getD 0
        substHead m v st.1.2)
      encSt (encModSystem m) :=
    (computableInPolyTime_substHead m).comp (hv.prod hF)
  have hans' : ComputableInPolyTime
      (fun st : ModInput m × List (ZMod m) ↦
        let v := ((Finset.univ : Finset (ZMod m)).toList.find?
          (fun x ↦ modDecide m (st.1.1 - 1, substHead m x st.1.2))).getD 0
        v :: st.2)
      encSt (encList (encZMod m)) :=
    (ComputableInPolyTime.cons (encZMod m)).comp (hv.prod (.snd _ _))
  exact (hw.prod hF').prod hans'

/-- `modSolve` runs in polynomial time on a native multi-tape Turing machine. -/
theorem computableInPolyTime_modSolve (m : ℕ) [NeZero m] :
    ComputableInPolyTime (modSolve m) (encModInput m) (encList (encZMod m)) := by
  let encSt := encPair (encModInput m) (encList (encZMod m))
  have hgrowth : ∀ st : ModInput m × List (ZMod m),
      (encSt (solveStep m st)).length ≤ (encSt st).length + (2 * m + 1) := by
    rintro ⟨⟨w, F⟩, rev⟩
    let v := ((Finset.univ : Finset (ZMod m)).toList.find?
      (fun x ↦ modDecide m (w - 1, substHead m x F))).getD 0
    have hF : (encModSystem m (substHead m v F)).length ≤ (encModSystem m F).length :=
      length_encModSystem_map_le m (fun r ↦ (r.1.tail, r.2 - r.1.headD 0 * v))
        (fun r ↦ by simp) F
    simp only [encSt, solveStep, length_encPair, encUnary_apply, List.length_replicate,
      length_encList_encZMod, List.length_cons]
    have hw : w - 1 ≤ w := Nat.sub_le w 1
    have hrev : (rev.length + 1) * (2 * m + 1) = rev.length * (2 * m + 1) + (2 * m + 1) := by ring
    change 2 * (2 * (w - 1) + 1 + (encModSystem m (substHead m v F)).length) + 1 +
      (rev.length + 1) * (2 * m + 1) ≤
      2 * (2 * w + 1 + (encModSystem m F).length) + 1 + rev.length * (2 * m + 1) + (2 * m + 1)
    omega
  have hloop : ComputableInPolyTime
      (fun q : ModInput m ↦ (solveStep m)^[q.1] ((q.1, q.2), []))
      (encModInput m) encSt :=
    .iterate_of_bounded_growth (by fun_prop) (ComputableInPolyTime.id'.prod (.const []))
      (computableInPolyTime_solveStep m) hgrowth
  exact (ComputableInPolyTime.listReverse (encZMod m)).comp
    ((ComputableInPolyTime.snd (encModInput m) (encList (encZMod m))).comp hloop)

/-- Unary-to-`ZMod m` reduction runs in polynomial time by counting `1`s mod `m`. -/
theorem computableInPolyTime_natCastZMod (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun n : ℕ ↦ (n : ZMod m)) encUnary (encZMod m) := by
  have hstep : ComputableInPolyTime (fun p : ZMod m × Bool ↦ p.1 + 1)
      (encPair (encZMod m) encBool) (encZMod m) := .of_finite _
  have hlist : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
  have hB : PolyBounded (fun n : ℕ ↦ (encUnary n).length) (fun _ : ℕ ↦ m) :=
    ⟨fun _ ↦ m, by fun_prop, fun _ ↦ le_rfl⟩
  have hfold : ComputableInPolyTime
      (fun n : ℕ ↦ (List.replicate n true).foldl (fun acc _ ↦ acc + 1) (0 : ZMod m))
      encUnary (encZMod m) :=
    ComputableInPolyTime.foldl' hlist (.const (0 : ZMod m)) hstep hB
      (fun _ _ _ ↦ by rw [length_encZMod])
  refine hfold.of_enc_eq fun n ↦ ?_
  congr 1
  have hrep : ∀ (k : ℕ) (a : ZMod m),
      (List.replicate k true).foldl (fun acc _ ↦ acc + 1) a = a + (k : ZMod m) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [List.replicate_succ, List.foldl_cons, ih]
      push_cast
      ring
  rw [hrep, zero_add]

end CslibFrontier.Complexity.AbelianLinearSystem
