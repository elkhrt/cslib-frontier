/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.RangeAvoidance
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Order GGM History Trees and Canonical Witnesses for Range Avoidance

This module develops the combinatorial theory of post-order partially-assigned
Goldreich–Goldwasser–Micali (GGM) history trees (`Histree`) for length-doubling bitstring
generators `F : {0, 1}^m → {0, 1}^{2m}` (`m ≥ 1`), all under standard Lean axioms.

Given `F : {0, 1}^m → {0, 1}^{2m}` split into left and right halves `(F₀, F₁)`, every root label
`r ∈ {0, 1}^m` defines a complete binary tree of depth `m` via `ggmWalk`. Assigning the diagonal
target `diagLeaf m F v := flipHead (ggmWalk m F v v)` to each leaf `v ∈ {0, 1}^m` ensures that no
root label generates all leaves. Running bottom-up inversion in post-order with lexicographically
minimal preimages yields a canonical halting internal node `canonNode m F` whose children labels
avoid the image of `F`, together with a succinct `O(m^2)`-bit witness `canonWit m F` that is a
global minimum of the post-order node-rank preorder `histreeSpecLT`.

## Main definitions

* `CslibFrontier.Complexity.IsTotalOrderOnLen`: total-order predicate on fixed-length bitstrings.
* `CslibFrontier.Complexity.splitLeft`, `CslibFrontier.Complexity.splitRight`,
  `CslibFrontier.Complexity.ggmWalk`, `CslibFrontier.Complexity.diagLeaf`: GGM binary tree traversal
  and diagonal leaf target.
* `CslibFrontier.Complexity.postIdx`, `CslibFrontier.Complexity.postOrderLT`,
  `CslibFrontier.Complexity.lexLT`, `CslibFrontier.Complexity.lcpLen`: post-order index, post-order
  comparison, lexicographic order, and longest common prefix length on bitstrings.
* `CslibFrontier.Complexity.HistreeWit`, `CslibFrontier.Complexity.HistreeWit.Valid`,
  `CslibFrontier.Complexity.evalNode`: succinct partially-assigned GGM history-tree witnesses.
* `CslibFrontier.Complexity.canonLabel`, `CslibFrontier.Complexity.canonNode`,
  `CslibFrontier.Complexity.canonWit`: canonical bottom-up post-order history tree with
  lexicographically minimal preimages.
* `CslibFrontier.Complexity.nodeRank`, `CslibFrontier.Complexity.histreeSpecLT`: semantic node-rank
  vector and strict post-order lexicographic preorder on witnesses.

## Main results

* `CslibFrontier.Complexity.postOrderLT_iff_postIdx`: `postOrderLT` coincides with `<` on `postIdx`.
* `CslibFrontier.Complexity.lexLT_iff_msbNat`: on equal-length bitstrings, `lexLT` coincides with
  big-endian natural comparison.
* `CslibFrontier.Complexity.canonWit_valid`, `CslibFrontier.Complexity.canonWit_avoids`: the
  canonical witness is valid and its child pair avoids `F`.
* `CslibFrontier.Complexity.not_histreeSpecLT_canonWit`: `canonWit m F` is a global minimum of
  `histreeSpecLT` over all valid witnesses.

-/

namespace CslibFrontier.Complexity

public section

/-! ### Fixed-length total order predicate -/

/-- A Boolean relation `R` defines a total order on bitstrings of length `len`. -/
@[expose] def IsTotalOrderOnLen (len : ℕ) (R : List Bool → List Bool → Bool) : Prop :=
  (∀ u, u.length = len → R u u = true) ∧
  (∀ u v, u.length = len → v.length = len → R u v = true → R v u = true → u = v) ∧
  (∀ u v w, u.length = len → v.length = len → w.length = len →
    R u v = true → R v w = true → R u w = true) ∧
  (∀ u v, u.length = len → v.length = len → R u v = true ∨ R v u = true)

/-! ### Lexicographic order and big-endian natural interpretation -/

/-- Strict lexicographic order on bitstrings (`false < true`, shorter prefix `<` longer). -/
@[expose] def lexLT : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a = b then lexLT u v else !a

/-- Non-strict lexicographic order on bitstrings. -/
@[expose] def lexLE (u v : List Bool) : Bool := !lexLT v u

/-- Big-endian natural value of a bitstring. -/
@[expose] def msbNat : List Bool → ℕ
  | [] => 0
  | b :: u => b.toNat * 2 ^ u.length + msbNat u

@[simp] theorem lexLT_nil_nil : lexLT [] [] = false := rfl

@[simp] theorem lexLT_nil_cons (b : Bool) (v : List Bool) : lexLT [] (b :: v) = true := rfl

@[simp] theorem lexLT_cons_nil (a : Bool) (u : List Bool) : lexLT (a :: u) [] = false := rfl

@[simp] theorem lexLT_cons_cons_self (a : Bool) (u v : List Bool) :
    lexLT (a :: u) (a :: v) = lexLT u v := by
  simp [lexLT]

@[simp] theorem lexLT_false_true (u v : List Bool) :
    lexLT (false :: u) (true :: v) = true := rfl

@[simp] theorem lexLT_true_false (u v : List Bool) :
    lexLT (true :: u) (false :: v) = false := rfl

@[simp] theorem lexLT_self (u : List Bool) : lexLT u u = false := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [lexLT, ih]

@[simp] theorem lexLE_self (u : List Bool) : lexLE u u = true := by
  simp [lexLE]

theorem lexLT_asymm {u v : List Bool} (h : lexLT u v = true) : lexLT v u = false := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLT] at h
    | cons _ _ => rfl
  | cons a u ih =>
    cases v with
    | nil => simp [lexLT] at h
    | cons b v =>
      simp only [lexLT] at h ⊢
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at h ⊢; exact ih h
      · simp only [hab, ↓reduceIte, show b ≠ a from Ne.symm hab] at h ⊢
        cases a <;> cases b <;> simp_all

theorem lexLT_trans {u v w : List Bool} (h1 : lexLT u v = true) (h2 : lexLT v w = true) :
    lexLT u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [lexLT] at h1
    | cons _ _ =>
      cases w with
      | nil => simp [lexLT] at h2
      | cons _ _ => rfl
  | cons a u ih =>
    cases v with
    | nil => simp [lexLT] at h1
    | cons b v =>
      cases w with
      | nil => simp [lexLT] at h2
      | cons c w =>
        simp only [lexLT] at h1 h2 ⊢
        cases a <;> cases b <;> cases c
        · exact ih h1 h2
        · rfl
        · simp at h2
        · rfl
        · simp at h1
        · simp at h1
        · simp at h2
        · exact ih h1 h2

theorem lexLT_trichotomy (u v : List Bool) :
    lexLT u v = true ∨ u = v ∨ lexLT v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        rcases ih v with h | rfl | h
        · exact Or.inl (by simp [lexLT, h])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [lexLT, h]))
      · cases a <;> cases b <;> simp_all [lexLT]

theorem lexLE_antisymm {u v : List Bool} (h1 : lexLE u v = true) (h2 : lexLE v u = true) :
    u = v := by
  rcases lexLT_trichotomy u v with h | h | h
  · simp [lexLE, h] at h2
  · exact h
  · simp [lexLE, h] at h1

theorem lexLE_trans {u v w : List Bool} (h1 : lexLE u v = true) (h2 : lexLE v w = true) :
    lexLE u w = true := by
  simp only [lexLE, Bool.not_eq_true'] at h1 h2 ⊢
  by_contra h
  have hwu : lexLT w u = true := Bool.eq_true_of_not_eq_false h
  rcases lexLT_trichotomy u v with huv | rfl | hvu
  · exact Bool.noConfusion ((lexLT_trans hwu huv).symm.trans h2)
  · exact Bool.noConfusion (hwu.symm.trans h2)
  · exact Bool.noConfusion (hvu.symm.trans h1)

theorem lexLE_total (u v : List Bool) : lexLE u v = true ∨ lexLE v u = true := by
  rcases lexLT_trichotomy u v with h | rfl | h
  · left; simp [lexLE, lexLT_asymm h]
  · left; simp
  · right; simp [lexLE, lexLT_asymm h]

theorem msbNat_lt_two_pow (u : List Bool) : msbNat u < 2 ^ u.length := by
  induction u with
  | nil => simp [msbNat]
  | cons b u ih =>
    simp only [msbNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

theorem lexLT_iff_msbNat {u v : List Bool} (h : u.length = v.length) :
    lexLT u v = true ↔ msbNat u < msbNat v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLT, msbNat]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hlen : u.length = v.length := by simpa using h
      have hu := msbNat_lt_two_pow u
      have hv := msbNat_lt_two_pow v
      rw [hlen] at hu
      simp only [lexLT, msbNat, hlen]
      cases a <;> cases b <;> simp [ih hlen] <;> omega

@[simp] theorem msbNat_nil : msbNat [] = 0 := rfl

@[simp] theorem msbNat_cons (b : Bool) (u : List Bool) :
    msbNat (b :: u) = b.toNat * 2 ^ u.length + msbNat u := rfl

@[simp] theorem msbNat_replicate_false (k : ℕ) : msbNat (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

theorem lexLE_of_msbNat_le {u v : List Bool} (h : u.length = v.length) (hle : msbNat u ≤ msbNat v) :
    lexLE u v = true := by
  simp only [lexLE, Bool.not_eq_true']
  by_contra hlt
  exact absurd ((lexLT_iff_msbNat h.symm).mp (Bool.eq_true_of_not_eq_false hlt)) (by omega)

/-! ### Longest common prefix and post-order on binary trees -/

/-- Length of the longest common prefix of two bitstrings. -/
@[expose] def lcpLen : List Bool → List Bool → ℕ
  | a :: u, b :: v => if a = b then lcpLen u v + 1 else 0
  | _, _ => 0

@[simp] theorem lcpLen_nil_left (v : List Bool) : lcpLen [] v = 0 := by
  cases v <;> rfl

@[simp] theorem lcpLen_nil_right (u : List Bool) : lcpLen u [] = 0 := by
  cases u <;> rfl

@[simp] theorem lcpLen_cons_cons_self (a : Bool) (u v : List Bool) :
    lcpLen (a :: u) (a :: v) = lcpLen u v + 1 := by
  simp [lcpLen]

@[simp] theorem lcpLen_cons_cons_ne {a b : Bool} (h : a ≠ b) (u v : List Bool) :
    lcpLen (a :: u) (b :: v) = 0 := by
  simp [lcpLen, h]

@[simp] theorem lcpLen_self (u : List Bool) : lcpLen u u = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [lcpLen, ih]

theorem lcpLen_comm (u v : List Bool) : lcpLen u v = lcpLen v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      by_cases hab : a = b
      · subst hab; simp [lcpLen, ih]
      · simp [lcpLen, hab, Ne.symm hab]

theorem lcpLen_le_left (u v : List Bool) : lcpLen u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [lcpLen, List.length_cons]
      split_ifs
      · have := ih v; omega
      · omega

theorem lcpLen_le_right (u v : List Bool) : lcpLen u v ≤ v.length := by
  rw [lcpLen_comm]; exact lcpLen_le_left v u

theorem take_lcpLen_eq (u v : List Bool) : u.take (lcpLen u v) = v.take (lcpLen u v) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [lcpLen]
      split_ifs with hab
      · subst hab; simp [ih]
      · simp

theorem getElem_lcpLen_ne {u v : List Bool}
    (hu : lcpLen u v < u.length) (hv : lcpLen u v < v.length) :
    u[lcpLen u v]'hu ≠ v[lcpLen u v]'hv := by
  induction u generalizing v with
  | nil => simp at hu
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        have hl : lcpLen (a :: u) (a :: v) = lcpLen u v + 1 := by simp [lcpLen]
        have hu' : lcpLen u v < u.length := by simp [hl] at hu; omega
        have hv' : lcpLen u v < v.length := by simp [hl] at hv; omega
        simpa [hl] using ih hu' hv'
      · have hl : lcpLen (a :: u) (b :: v) = 0 := by simp [lcpLen, hab]
        simpa [hl] using hab

theorem le_lcpLen_of_take_eq {u v : List Bool} {k : ℕ}
    (hu : k ≤ u.length) (hv : k ≤ v.length) (hpref : u.take k = v.take k) :
    k ≤ lcpLen u v := by
  induction u generalizing v k with
  | nil =>
    have hk : k = 0 := by simpa using hu
    subst hk; exact Nat.zero_le _
  | cons a u ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.take_succ_cons, List.cons.injEq] at hpref
        rcases hpref with ⟨rfl, htail⟩
        have hrec := ih (by simpa using hu) (by simpa using hv) htail
        simp only [lcpLen, ↓reduceIte]
        omega

theorem lcpLen_append_left_of_lt {u v w : List Bool} (h : lcpLen u v < u.length) :
    lcpLen (u ++ w) v = lcpLen u v := by
  induction u generalizing v with
  | nil => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        simp only [List.cons_append, lcpLen, ↓reduceIte, List.length_cons] at h ⊢
        rw [ih (by omega)]
      · simp [lcpLen, hab]

theorem lcpLen_append_prefix {u w : List Bool} :
    lcpLen (u ++ w) u = u.length := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

theorem lcpLen_take_append_false {u : List Bool} {i : ℕ} (hi : i < u.length)
    (hbit : u[i]'hi = true) :
    lcpLen (u.take i ++ [false]) u = i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hbit
      subst hbit; simp
    | succ i =>
      simp only [List.take_succ_cons, List.cons_append, lcpLen, ↓reduceIte]
      have hi' : i < u.length := by simpa using hi
      have hbit' : u[i]'hi' = true := by simpa using hbit
      rw [ih hi' hbit']

/-- Post-order rank of a tree node `u` inside a complete binary tree of height `d`. -/
@[expose] def postIdxAux : ℕ → List Bool → ℕ
  | d, [] => 2 ^ (d + 1) - 2
  | d, false :: rest => postIdxAux (d - 1) rest
  | d, true :: rest => (2 ^ d - 1) + postIdxAux (d - 1) rest

/-- Post-order index of a node `u` (`u.length ≤ m`) in the perfect binary tree of depth `m`. -/
@[expose] def postIdx (m : ℕ) (u : List Bool) : ℕ := postIdxAux m u

/-- Strict post-order comparison on binary-tree node addresses (left < right < parent). -/
@[expose] def postOrderLT : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: u, b :: v => if a = b then postOrderLT u v else !a

@[simp] theorem postOrderLT_nil_left (v : List Bool) : postOrderLT [] v = false := by
  cases v <;> rfl

@[simp] theorem postOrderLT_cons_nil (a : Bool) (u : List Bool) :
    postOrderLT (a :: u) [] = true := rfl

@[simp] theorem postOrderLT_cons_cons_self (a : Bool) (u v : List Bool) :
    postOrderLT (a :: u) (a :: v) = postOrderLT u v := by
  simp [postOrderLT]

@[simp] theorem postOrderLT_true_false (u v : List Bool) :
    postOrderLT (true :: u) (false :: v) = false := rfl

@[simp] theorem postOrderLT_false_true (u v : List Bool) :
    postOrderLT (false :: u) (true :: v) = true := rfl

@[simp] theorem postOrderLT_self (u : List Bool) : postOrderLT u u = false := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [postOrderLT, ih]

theorem postIdxAux_lt {d : ℕ} {u : List Bool} (h : u.length ≤ d) :
    postIdxAux d u < 2 ^ (d + 1) - 1 := by
  induction u generalizing d with
  | nil =>
    have h2 : 2 ≤ 2 ^ (d + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [postIdxAux]; omega
  | cons b u ih =>
    have hd : 1 ≤ d := by simp at h; omega
    have hsub := ih (d := d - 1) (by simp at h; omega)
    have hpow : 2 ^ (d - 1 + 1) = 2 ^ d := by congr 1; omega
    rw [hpow] at hsub
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
    cases b <;> simp only [postIdxAux] <;> omega

theorem postIdxAux_cons_lt_nil {d : ℕ} (b : Bool) {u : List Bool} (h : (b :: u).length ≤ d) :
    postIdxAux d (b :: u) < postIdxAux d [] := by
  have hd : 1 ≤ d := by simp at h; omega
  have hsub := postIdxAux_lt (d := d - 1) (u := u) (by simp at h; omega)
  have hpow : 2 ^ (d - 1 + 1) = 2 ^ d := by congr 1; omega
  rw [hpow] at hsub
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
  cases b <;> simp only [postIdxAux] <;> omega

theorem postOrderLT_iff_postIdx {m : ℕ} {u v : List Bool}
    (hu : u.length ≤ m) (hv : v.length ≤ m) :
    postOrderLT u v = true ↔ postIdx m u < postIdx m v := by
  change postOrderLT u v = true ↔ postIdxAux m u < postIdxAux m v
  induction u generalizing m v with
  | nil =>
    cases v with
    | nil => simp [postOrderLT]
    | cons b v =>
      have hlt := postIdxAux_cons_lt_nil b hv
      simp only [postOrderLT, Bool.false_eq_true, false_iff, not_lt]
      exact hlt.le
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [postOrderLT, true_iff]
      exact postIdxAux_cons_lt_nil a hu
    | cons b v =>
      have hm : 1 ≤ m := by simp at hu; omega
      have hu' : u.length ≤ m - 1 := by simp at hu; omega
      have hv' : v.length ≤ m - 1 := by simp at hv; omega
      have hpow : 2 ^ (m - 1 + 1) = 2 ^ m := by congr 1; omega
      cases a <;> cases b
      · simp only [postOrderLT, ↓reduceIte, postIdxAux]
        exact ih hu' hv'
      · have h1 := postIdxAux_lt (d := m - 1) hu'
        rw [hpow] at h1
        simp only [postOrderLT, Bool.false_eq_true, ↓reduceIte, Bool.not_false, postIdxAux,
          true_iff]
        omega
      · have h2 := postIdxAux_lt (d := m - 1) hv'
        rw [hpow] at h2
        simp only [postOrderLT, Bool.true_eq_false, ↓reduceIte, Bool.not_true, postIdxAux,
          Bool.false_eq_true, false_iff, not_lt]
        omega
      · simp only [postOrderLT, ↓reduceIte, postIdxAux, Nat.add_lt_add_iff_left]
        exact ih hu' hv'

theorem postOrderLT_asymm {u v : List Bool} (h : postOrderLT u v = true) :
    postOrderLT v u = false := by
  let m := max u.length v.length
  have h1 := (postOrderLT_iff_postIdx (le_max_left _ _) (le_max_right _ _)).mp h
  by_contra hvu
  have h2 := (postOrderLT_iff_postIdx (le_max_right _ _) (le_max_left _ _)).mp
    (Bool.eq_true_of_not_eq_false hvu)
  omega

theorem postOrderLT_trans {u v w : List Bool}
    (h1 : postOrderLT u v = true) (h2 : postOrderLT v w = true) :
    postOrderLT u w = true := by
  let m := max u.length (max v.length w.length)
  have hu : u.length ≤ m := le_max_left _ _
  have hv : v.length ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hw : w.length ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  exact (postOrderLT_iff_postIdx hu hw).mpr
    (((postOrderLT_iff_postIdx hu hv).mp h1).trans ((postOrderLT_iff_postIdx hv hw).mp h2))

theorem postOrderLT_trichotomy (u v : List Bool) :
    postOrderLT u v = true ∨ u = v ∨ postOrderLT v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inr (Or.inr rfl)
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl rfl
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        rcases ih v with h | rfl | h
        · exact Or.inl (by simp [postOrderLT, h])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [postOrderLT, h]))
      · cases a <;> cases b <;> simp_all [postOrderLT]

theorem postIdx_inj {m : ℕ} {u v : List Bool} (hu : u.length ≤ m) (hv : v.length ≤ m)
    (heq : postIdx m u = postIdx m v) : u = v := by
  rcases postOrderLT_trichotomy u v with h | h | h
  · have := (postOrderLT_iff_postIdx hu hv).mp h; omega
  · exact h
  · have := (postOrderLT_iff_postIdx hv hu).mp h; omega

theorem postOrderLT_append_right (u w : List Bool) (hw : w ≠ []) :
    postOrderLT (u ++ w) u = true := by
  induction u with
  | nil =>
    cases w with
    | nil => exact absurd rfl hw
    | cons _ _ => rfl
  | cons a u ih => simp [ih]

theorem postOrderLT_left_right (u p q : List Bool) :
    postOrderLT (u ++ false :: p) (u ++ true :: q) = true := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

theorem postOrderLT_iff_prefix_or_diff (u v : List Bool) :
    postOrderLT u v = true ↔
      (lcpLen u v = v.length ∧ v.length < u.length) ∨
      (∃ hu : lcpLen u v < u.length, ∃ hv : lcpLen u v < v.length,
        u[lcpLen u v]'hu = false ∧ v[lcpLen u v]'hv = true) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [postOrderLT, lcpLen]
    | cons _ _ => simp [postOrderLT, lcpLen]
  | cons a u ih =>
    cases v with
    | nil => simp [postOrderLT, lcpLen]
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        have hl : lcpLen (a :: u) (a :: v) = lcpLen u v + 1 := by simp [lcpLen]
        simp only [postOrderLT, ↓reduceIte, hl, List.length_cons, Nat.add_lt_add_iff_right]
        rw [ih v]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨hu, hv, ha, hb⟩)
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨hu, hv, by simpa using ha, by simpa using hb⟩
        · rintro (⟨h1, h2⟩ | ⟨hu, hv, ha, hb⟩)
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨hu, hv, by simpa using ha, by simpa using hb⟩
      · have hl : lcpLen (a :: u) (b :: v) = 0 := by simp [lcpLen, hab]
        cases a <;> cases b <;> simp_all [postOrderLT]

/-! ### GGM binary tree traversal and diagonal leaf target -/

/-- Left `m`-bit half of a length-doubling generator output. -/
@[expose] def splitLeft (m : ℕ) (F : List Bool → List Bool) (x : List Bool) : List Bool :=
  (F x).take m

/-- Right `m`-bit half of a length-doubling generator output. -/
@[expose] def splitRight (m : ℕ) (F : List Bool → List Bool) (x : List Bool) : List Bool :=
  (F x).drop m

/-- Walk down the GGM binary tree of `F` starting from seed `r` along path `p`. -/
@[expose] def ggmWalk (m : ℕ) (F : List Bool → List Bool) : List Bool → List Bool → List Bool
  | r, [] => r
  | r, b :: p => ggmWalk m F (if b then splitRight m F r else splitLeft m F r) p

/-- Flip the leading bit of a bitstring. -/
@[expose] def flipHead : List Bool → List Bool
  | [] => []
  | b :: t => (!b) :: t

/-- Diagonal leaf target at leaf `v ∈ {0, 1}^m`: negates the leading bit of `ggmWalk m F v v`. -/
@[expose] def diagLeaf (m : ℕ) (F : List Bool → List Bool) (v : List Bool) : List Bool :=
  flipHead (ggmWalk m F v v)

@[simp] theorem ggmWalk_nil (m : ℕ) (F : List Bool → List Bool) (r : List Bool) :
    ggmWalk m F r [] = r := rfl

@[simp] theorem ggmWalk_cons (m : ℕ) (F : List Bool → List Bool) (r : List Bool)
    (b : Bool) (p : List Bool) :
    ggmWalk m F r (b :: p) =
      ggmWalk m F (if b then splitRight m F r else splitLeft m F r) p := rfl

theorem ggmWalk_append (m : ℕ) (F : List Bool → List Bool) (r p q : List Bool) :
    ggmWalk m F r (p ++ q) = ggmWalk m F (ggmWalk m F r p) q := by
  induction p generalizing r with
  | nil => rfl
  | cons b p ih => simp [ih]

theorem length_splitLeft {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {x : List Bool} (hx : x.length = m) :
    (splitLeft m F x).length = m := by
  simp only [splitLeft, List.length_take, hF x hx]; omega

theorem length_splitRight {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {x : List Bool} (hx : x.length = m) :
    (splitRight m F x).length = m := by
  simp only [splitRight, List.length_drop, hF x hx]; omega

theorem splitLeft_append_splitRight (m : ℕ) (F : List Bool → List Bool) (x : List Bool) :
    splitLeft m F x ++ splitRight m F x = F x :=
  List.take_append_drop m (F x)

theorem length_ggmWalk {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {r : List Bool} (hr : r.length = m)
    (p : List Bool) : (ggmWalk m F r p).length = m := by
  induction p generalizing r with
  | nil => exact hr
  | cons b p ih =>
    simp only [ggmWalk_cons]
    refine ih ?_
    cases b
    · exact length_splitLeft hF hr
    · exact length_splitRight hF hr

@[simp] theorem length_flipHead (w : List Bool) : (flipHead w).length = w.length := by
  cases w <;> simp [flipHead]

theorem flipHead_ne_self {w : List Bool} (hw : 0 < w.length) : flipHead w ≠ w := by
  cases w with
  | nil => simp at hw
  | cons b t =>
    intro h
    simp only [flipHead, List.cons.injEq] at h
    cases b <;> simp at h

theorem length_diagLeaf {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {v : List Bool} (hv : v.length = m) :
    (diagLeaf m F v).length = m := by
  rw [diagLeaf, length_flipHead, length_ggmWalk hF hv v]

theorem diagLeaf_ne_ggmWalk {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {v : List Bool} (hv : v.length = m) :
    diagLeaf m F v ≠ ggmWalk m F v v :=
  flipHead_ne_self (by rw [length_ggmWalk hF hv v]; omega)

theorem not_exists_root_ggmWalk {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) :
    ¬ ∃ r : List Bool, r.length = m ∧
      ∀ v : List Bool, v.length = m → ggmWalk m F r v = diagLeaf m F v := by
  rintro ⟨r, hr, hall⟩
  exact diagLeaf_ne_ggmWalk hm hF hr (hall r hr).symm

/-! ### Canonical bottom-up post-order labeling -/

/-- Lexicographically minimal `m`-bit preimage of `y` under `F`, if one exists. -/
noncomputable def minLexPreimage (m : ℕ) (F : List Bool → List Bool) (y : List Bool) :
    Option (List Bool) :=
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun x => F (List.ofFn x) = y
  if hS : S.Nonempty then
    some (List.ofFn (Classical.choose (S.exists_min_image (fun x => msbNat (List.ofFn x)) hS)))
  else none

theorem minLexPreimage_isSome_iff {m : ℕ} {F : List Bool → List Bool} {y : List Bool} :
    (minLexPreimage m F y).isSome ↔ ∃ x : List Bool, x.length = m ∧ F x = y := by
  unfold minLexPreimage
  dsimp only
  by_cases hS : (Finset.univ.filter fun x : Fin m → Bool => F (List.ofFn x) = y).Nonempty
  · simp only [hS, ↓reduceDIte, Option.isSome_some, true_iff]
    rcases hS with ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨List.ofFn x, List.length_ofFn, hx⟩
  · simp only [hS, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff,
      not_exists, not_and]
    intro x hx hFx
    apply hS
    refine ⟨fun i => x[i.val]'(by omega), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hof : List.ofFn (fun i : Fin m => x[i.val]'(by omega)) = x := by
      refine List.ext_getElem (by simp [hx]) fun i _ _ => by simp
    rwa [hof]

theorem minLexPreimage_spec {m : ℕ} {F : List Bool → List Bool} {y x : List Bool}
    (h : minLexPreimage m F y = some x) :
    x.length = m ∧ F x = y ∧
      ∀ z : List Bool, z.length = m → F z = y → lexLE x z = true := by
  unfold minLexPreimage at h
  dsimp only at h
  by_cases hS : (Finset.univ.filter fun a : Fin m → Bool => F (List.ofFn a) = y).Nonempty
  · simp only [hS, ↓reduceDIte, Option.some.injEq] at h
    set S : Finset (Fin m → Bool) := Finset.univ.filter fun a => F (List.ofFn a) = y
    set xFn := Classical.choose (S.exists_min_image (fun a => msbNat (List.ofFn a)) hS)
    have hmin := Classical.choose_spec (S.exists_min_image (fun a => msbNat (List.ofFn a)) hS)
    have hx_eq : List.ofFn xFn = x := h
    have hx_mem : xFn ∈ S := hmin.1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
    refine ⟨by rw [← hx_eq, List.length_ofFn], by rwa [← hx_eq], fun z hz hFz => ?_⟩
    let zFn : Fin m → Bool := fun i => z[i.val]'(by omega)
    have hz_of : List.ofFn zFn = z :=
      List.ext_getElem (by simp [hz]) fun i _ _ => by simp [zFn]
    have hz_mem : zFn ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hz_of, hFz]
    have hle : msbNat x ≤ msbNat z := by
      rw [← hx_eq, ← hz_of]
      exact hmin.2 zFn hz_mem
    simp only [lexLE, Bool.not_eq_true']
    by_contra hlt
    have hlt' := (lexLT_iff_msbNat (by rw [hz, ← hx_eq, List.length_ofFn])).mp
      (Bool.eq_true_of_not_eq_false hlt)
    omega
  · simp only [hS, ↓reduceDIte] at h
    exact nomatch h

/-- Canonical bottom-up labeling at remaining height `h = m - u.length`. -/
noncomputable def canonLabelAux (m : ℕ) (F : List Bool → List Bool) :
    ℕ → List Bool → Option (List Bool)
  | 0, u => some (diagLeaf m F u)
  | h + 1, u =>
    match canonLabelAux m F h (u ++ [false]), canonLabelAux m F h (u ++ [true]) with
    | some a, some b => minLexPreimage m F (a ++ b)
    | _, _ => none

/-- Canonical bottom-up label of node `u` (`u.length ≤ m`) in `Histree(F, diagLeaf)`. -/
noncomputable def canonLabel (m : ℕ) (F : List Bool → List Bool) (u : List Bool) :
    Option (List Bool) :=
  canonLabelAux m F (m - u.length) u

theorem canonLabel_leaf {m : ℕ} {F : List Bool → List Bool} {u : List Bool} (hu : u.length = m) :
    canonLabel m F u = some (diagLeaf m F u) := by
  simp [canonLabel, hu, canonLabelAux]

theorem canonLabel_internal {m : ℕ} {F : List Bool → List Bool} {u : List Bool}
    (hu : u.length < m) :
    canonLabel m F u =
      match canonLabel m F (u ++ [false]), canonLabel m F (u ++ [true]) with
      | some a, some b => minLexPreimage m F (a ++ b)
      | _, _ => none := by
  have h1 : m - u.length = (m - (u.length + 1)) + 1 := by omega
  have hl : m - (u ++ [false]).length = m - (u.length + 1) := by simp
  have hr : m - (u ++ [true]).length = m - (u.length + 1) := by simp
  rw [canonLabel, h1, canonLabelAux, canonLabel, canonLabel, hl, hr]
  rfl

theorem length_of_canonLabel_eq_some {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {u x : List Bool}
    (hu : u.length ≤ m) (hx : canonLabel m F u = some x) : x.length = m := by
  by_cases hlt : u.length < m
  · rw [canonLabel_internal hlt] at hx
    cases h0 : canonLabel m F (u ++ [false]) with
    | none => rw [h0] at hx; dsimp only at hx; exact nomatch hx
    | some a =>
      cases h1 : canonLabel m F (u ++ [true]) with
      | none => rw [h0, h1] at hx; dsimp only at hx; exact nomatch hx
      | some b =>
        rw [h0, h1] at hx
        exact (minLexPreimage_spec hx).1
  · have heq : u.length = m := by omega
    rw [canonLabel_leaf heq] at hx
    simp only [Option.some.injEq] at hx
    rw [← hx]
    exact length_diagLeaf hF heq

theorem canonLabel_ggmWalk {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {u r : List Bool}
    (hu : u.length ≤ m) (hr : canonLabel m F u = some r) :
    ∀ p : List Bool, u.length + p.length ≤ m →
      canonLabel m F (u ++ p) = some (ggmWalk m F r p) := by
  intro p
  induction p generalizing u r with
  | nil =>
    intro _; simpa using hr
  | cons b p ih =>
    intro hlen
    have hlt : u.length < m := by simp at hlen; omega
    have hrlen : r.length = m := length_of_canonLabel_eq_some hF hu hr
    rw [canonLabel_internal hlt] at hr
    cases h0 : canonLabel m F (u ++ [false]) with
    | none => rw [h0] at hr; dsimp only at hr; exact nomatch hr
    | some a =>
      cases h1 : canonLabel m F (u ++ [true]) with
      | none => rw [h0, h1] at hr; dsimp only at hr; exact nomatch hr
      | some c =>
        rw [h0, h1] at hr
        have hspec := minLexPreimage_spec hr
        have hal : a.length = m :=
          length_of_canonLabel_eq_some hF (by simp; omega) h0
        have hL : splitLeft m F r = a := by
          rw [splitLeft, hspec.2.1, List.take_left' hal]
        have hR : splitRight m F r = c := by
          rw [splitRight, hspec.2.1, List.drop_left' hal]
        have hnext : canonLabel m F (u ++ [b]) =
            some (if b then splitRight m F r else splitLeft m F r) := by
          cases b
          · simp [hL, h0]
          · simp [hR, h1]
        have heq_app : u ++ (b :: p) = (u ++ [b]) ++ p := by simp
        rw [heq_app, ggmWalk_cons]
        exact ih (by simp; omega) hnext (by simp at hlen ⊢; omega)

/-- The root of `Histree(F, diagLeaf)` is always unassigned (`canonLabel m F [] = none`). -/
theorem canonLabel_nil_eq_none {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) :
    canonLabel m F [] = none := by
  cases hr : canonLabel m F [] with
  | none => rfl
  | some r =>
    exfalso
    have hrlen : r.length = m := length_of_canonLabel_eq_some hF (by simp) hr
    have hwalk := canonLabel_ggmWalk hF (by simp) hr r (by simp [hrlen])
    rw [List.nil_append, canonLabel_leaf hrlen] at hwalk
    simp only [Option.some.injEq] at hwalk
    exact diagLeaf_ne_ggmWalk hm hF hrlen hwalk

/-- The unique post-order-first unassigned node of `Histree(F, diagLeaf)`. -/
noncomputable def canonNode (m : ℕ) (F : List Bool → List Bool) : List Bool :=
  let allNodes : Finset (Σ k : Fin (m + 1), Fin k.val → Bool) := Finset.univ
  let bad := allNodes.filter fun p => canonLabel m F (List.ofFn p.2) = none
  if hbad : bad.Nonempty then
    List.ofFn (Classical.choose (bad.exists_min_image (fun p => postIdx m (List.ofFn p.2)) hbad)).2
  else []

theorem canonNode_spec {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) :
    (canonNode m F).length < m ∧
    canonLabel m F (canonNode m F) = none ∧
    ∀ w : List Bool, w.length ≤ m → postOrderLT w (canonNode m F) = true →
      (canonLabel m F w).isSome := by
  dsimp only [canonNode]
  set allNodes : Finset (Σ k : Fin (m + 1), Fin k.val → Bool) := Finset.univ
  set bad := allNodes.filter fun p => canonLabel m F (List.ofFn p.2) = none
  have hnil_mem : (⟨⟨0, Nat.zero_lt_succ m⟩, Fin.elim0⟩ :
      Σ k : Fin (m + 1), Fin k.val → Bool) ∈ bad := by
    simp only [bad, allNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using canonLabel_nil_eq_none hm hF
  have hbad_ne : bad.Nonempty := ⟨_, hnil_mem⟩
  split_ifs with hbad
  · set pMin := Classical.choose (bad.exists_min_image (fun p => postIdx m (List.ofFn p.2)) hbad)
    set hmin := Classical.choose_spec
      (bad.exists_min_image (fun p => postIdx m (List.ofFn p.2)) hbad)
    have hp_mem : pMin ∈ bad := hmin.1
    simp only [bad, allNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
    have hlen_le : (List.ofFn pMin.2).length ≤ m := by
      rw [List.length_ofFn]; exact Nat.le_of_lt_succ pMin.1.isLt
    have hlen_lt : (List.ofFn pMin.2).length < m := by
      by_contra hge
      have heq : (List.ofFn pMin.2).length = m := by omega
      rw [canonLabel_leaf heq] at hp_mem
      simp at hp_mem
    refine ⟨hlen_lt, hp_mem, fun w hw hlt => ?_⟩
    by_contra hnone
    have hwnone : canonLabel m F w = none := Option.not_isSome_iff_eq_none.mp hnone
    let pw : Σ k : Fin (m + 1), Fin k.val → Bool :=
      ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i => w[i.val]'i.isLt⟩
    have hwof : List.ofFn pw.2 = w :=
      List.ext_getElem (by simp [pw]) fun i _ _ => by simp [pw]
    have hpw_mem : pw ∈ bad := by
      simp only [bad, allNodes, Finset.mem_filter, Finset.mem_univ, true_and, hwof, hwnone]
    have hle_idx : postIdx m (List.ofFn pMin.2) ≤ postIdx m w := by
      simpa [hwof, pMin] using hmin.2 pw hpw_mem
    have hlt_idx := (postOrderLT_iff_postIdx hw hlen_le).mp hlt
    omega
  · exact absurd hbad_ne hbad

/-! ### Succinct `Histree` witnesses and induced tree evaluation -/

/-- Succinct description of a partially-assigned post-order GGM history tree halting at `node`. -/
@[ext]
structure HistreeWit where
  /-- Halting internal node `u` (`u.length < m`). -/
  node : List Bool
  /-- Root labels for left siblings `u.take i ++ [false]` (length `m`, each of length `m`). -/
  leftLabels : List (List Bool)
  /-- Root label for the left child `u ++ [false]` (length `m`). -/
  leftChild : List Bool
  /-- Root label for the right child `u ++ [true]` (length `m`). -/
  rightChild : List Bool
  deriving DecidableEq

/-- Structural well-formedness of a `HistreeWit` at parameter `m`. -/
@[expose] def HistreeWit.Valid (m : ℕ) (π : HistreeWit) : Prop :=
  π.node.length < m ∧
  π.leftLabels.length = m ∧
  (∀ z ∈ π.leftLabels, z.length = m) ∧
  π.leftChild.length = m ∧
  π.rightChild.length = m

/-- Induced label assigned by a succinct `HistreeWit` to node `w` (`w.length ≤ m`). -/
@[expose] def evalNode (m : ℕ) (F : List Bool → List Bool) (π : HistreeWit)
    (w : List Bool) : Option (List Bool) :=
  if postOrderLT w π.node then
    let d := lcpLen w π.node
    if d = π.node.length then
      match w.drop d with
      | false :: rest => some (ggmWalk m F π.leftChild rest)
      | true :: rest => some (ggmWalk m F π.rightChild rest)
      | [] => none
    else
      some (ggmWalk m F (π.leftLabels.getD d []) (w.drop (d + 1)))
  else none

theorem evalNode_of_not_lt {m : ℕ} {F : List Bool → List Bool} {π : HistreeWit} {w : List Bool}
    (h : postOrderLT w π.node = false) : evalNode m F π w = none := by
  simp [evalNode, h]

theorem evalNode_leftChild (m : ℕ) (F : List Bool → List Bool) (π : HistreeWit) :
    evalNode m F π (π.node ++ [false]) = some π.leftChild := by
  have hlt : postOrderLT (π.node ++ [false]) π.node = true :=
    postOrderLT_append_right π.node [false] (by simp)
  have hlcp : lcpLen (π.node ++ [false]) π.node = π.node.length := lcpLen_append_prefix
  simp [evalNode, hlt, hlcp]

theorem evalNode_rightChild (m : ℕ) (F : List Bool → List Bool) (π : HistreeWit) :
    evalNode m F π (π.node ++ [true]) = some π.rightChild := by
  have hlt : postOrderLT (π.node ++ [true]) π.node = true :=
    postOrderLT_append_right π.node [true] (by simp)
  have hlcp : lcpLen (π.node ++ [true]) π.node = π.node.length := lcpLen_append_prefix
  simp [evalNode, hlt, hlcp]

theorem evalNode_leftSibling {m : ℕ} {F : List Bool → List Bool} {π : HistreeWit}
    {i : ℕ} (hi : i < π.node.length) (hbit : π.node[i]'hi = true) :
    evalNode m F π (π.node.take i ++ [false]) = some (π.leftLabels.getD i []) := by
  have hlcp : lcpLen (π.node.take i ++ [false]) π.node = i :=
    lcpLen_take_append_false hi hbit
  have hlt : postOrderLT (π.node.take i ++ [false]) π.node = true := by
    rw [postOrderLT_iff_prefix_or_diff]
    right
    have hu : i < (π.node.take i ++ [false]).length := by simp; omega
    refine ⟨by rwa [hlcp], by rwa [hlcp], ?_, by simpa [hlcp] using hbit⟩
    have hge : (π.node.take i).length ≤ i := by simp
    have : (π.node.take i ++ [false])[i]'hu = false := by
      rw [List.getElem_append_right hge]
      simp [Nat.min_eq_left hi.le]
    simp [hlcp, this]
  have hdrop : (π.node.take i ++ [false]).drop (i + 1) = [] := by
    rw [List.drop_eq_nil_iff]
    simp
  simp [evalNode, hlt, hlcp, show i ≠ π.node.length by omega, hdrop]

theorem evalNode_isSome_of_lt {m : ℕ} {F : List Bool → List Bool} {π : HistreeWit}
    {w : List Bool} (hlt : postOrderLT w π.node = true) :
    (evalNode m F π w).isSome := by
  simp only [evalNode, hlt, ↓reduceIte]
  split_ifs with hd
  · have hlen_lt : π.node.length < w.length := by
      rcases (postOrderLT_iff_prefix_or_diff w π.node).mp hlt with ⟨_, h⟩ | ⟨_, hv, _, _⟩
      · exact h
      · omega
    cases hdrop : w.drop (lcpLen w π.node) with
    | nil =>
      have : w.length ≤ lcpLen w π.node := List.drop_eq_nil_iff.mp hdrop
      omega
    | cons b rest => cases b <;> simp
  · simp

theorem evalNode_append_bool {m : ℕ} {F : List Bool → List Bool} {π : HistreeWit}
    {w x : List Bool} (hx : evalNode m F π w = some x) (b : Bool) :
    evalNode m F π (w ++ [b]) = some (if b then splitRight m F x else splitLeft m F x) := by
  have hlt : postOrderLT w π.node = true := by
    by_contra h
    rw [evalNode_of_not_lt (Bool.eq_false_iff.mpr h)] at hx
    simp at hx
  have hlt' : postOrderLT (w ++ [b]) π.node = true :=
    postOrderLT_trans (postOrderLT_append_right w [b] (by simp)) hlt
  have hdiv := (postOrderLT_iff_prefix_or_diff w π.node).mp hlt
  simp only [evalNode, hlt, ↓reduceIte] at hx
  simp only [evalNode, hlt', ↓reduceIte]
  rcases hdiv with ⟨hd, hlen⟩ | ⟨hu, hv, _, _⟩
  · have hpref : π.node <+: w := by
      have htake := take_lcpLen_eq w π.node
      rw [hd, List.take_length] at htake
      have htd := List.take_append_drop π.node.length w
      rw [htake] at htd
      exact ⟨w.drop π.node.length, htd⟩
    rcases hpref with ⟨suf, hsuf⟩
    have hlcp' : lcpLen (w ++ [b]) π.node = π.node.length := by
      rw [← hsuf, List.append_assoc]; exact lcpLen_append_prefix
    have hdrop1 : w.drop π.node.length = suf := by
      rw [← hsuf, List.drop_left]
    have hdrop2 : (w ++ [b]).drop π.node.length = suf ++ [b] := by
      rw [← hsuf, List.append_assoc, List.drop_left]
    simp only [hd, ↓reduceIte] at hx
    rw [hdrop1] at hx
    simp only [hlcp', ↓reduceIte]
    rw [hdrop2]
    cases suf with
    | nil => simp [← hsuf] at hlen
    | cons c rest =>
      cases c <;> simp only [Option.some.injEq] at hx
      · change some (ggmWalk m F π.leftChild (rest ++ [b])) = _
        rw [ggmWalk_append, hx, ggmWalk_cons, ggmWalk_nil]
      · change some (ggmWalk m F π.rightChild (rest ++ [b])) = _
        rw [ggmWalk_append, hx, ggmWalk_cons, ggmWalk_nil]
  · have hlcp' : lcpLen (w ++ [b]) π.node = lcpLen w π.node :=
      lcpLen_append_left_of_lt hu
    have hne : lcpLen w π.node ≠ π.node.length := ne_of_lt hv
    simp only [hne, ↓reduceIte, Option.some.injEq] at hx
    simp only [hlcp', hne, ↓reduceIte]
    have hdrop : (w ++ [b]).drop (lcpLen w π.node + 1) = w.drop (lcpLen w π.node + 1) ++ [b] := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdrop, ggmWalk_append, hx, ggmWalk_cons, ggmWalk_nil]

theorem evalNode_ggmWalk {m : ℕ} {F : List Bool → List Bool} {π : HistreeWit}
    {w x : List Bool} (hx : evalNode m F π w = some x) (p : List Bool) :
    evalNode m F π (w ++ p) = some (ggmWalk m F x p) := by
  induction p generalizing w x with
  | nil => simpa using hx
  | cons b p ih =>
    have hstep := evalNode_append_bool hx b
    have heq : w ++ (b :: p) = (w ++ [b]) ++ p := by simp
    rw [heq, ggmWalk_cons]
    exact ih hstep

theorem length_of_evalNode_eq_some {m : ℕ} {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {π : HistreeWit} (hπ : π.Valid m)
    {w x : List Bool} (hx : evalNode m F π w = some x) : x.length = m := by
  have hlt : postOrderLT w π.node = true := by
    by_contra h
    rw [evalNode_of_not_lt (Bool.eq_false_iff.mpr h)] at hx; simp at hx
  simp only [evalNode, hlt, ↓reduceIte] at hx
  split_ifs at hx with hd
  · cases hdrop : w.drop (lcpLen w π.node) with
    | nil => simp [hdrop] at hx
    | cons b rest =>
      cases b <;> simp only [hdrop, Option.some.injEq] at hx
      · rw [← hx]; exact length_ggmWalk hF hπ.2.2.2.1 rest
      · rw [← hx]; exact length_ggmWalk hF hπ.2.2.2.2 rest
  · simp only [Option.some.injEq] at hx
    have hd_lt : lcpLen w π.node < π.node.length :=
      lt_of_le_of_ne (lcpLen_le_right w π.node) hd
    have hdm : lcpLen w π.node < π.leftLabels.length := by
      rw [hπ.2.1]; exact hd_lt.trans hπ.1
    have hlen : (π.leftLabels.getD (lcpLen w π.node) []).length = m := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdm, Option.getD_some]
      exact hπ.2.2.1 _ (List.getElem_mem hdm)
    rw [← hx]
    exact length_ggmWalk hF hlen _

/-! ### Canonical `HistreeWit` and avoidance of `F` -/

/-- Canonical succinct `HistreeWit` for `Histree(F, diagLeaf)`. -/
noncomputable def canonWit (m : ℕ) (F : List Bool → List Bool) : HistreeWit :=
  let u := canonNode m F
  { node := u
    leftLabels := (List.range m).map fun i =>
      (canonLabel m F (u.take i ++ [false])).getD (List.replicate m false)
    leftChild := (canonLabel m F (u ++ [false])).getD (List.replicate m false)
    rightChild := (canonLabel m F (u ++ [true])).getD (List.replicate m false) }

theorem canonWit_valid {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) :
    (canonWit m F).Valid m := by
  have hspec := canonNode_spec hm hF
  set u := canonNode m F
  have hl_some : (canonLabel m F (u ++ [false])).isSome :=
    hspec.2.2 (u ++ [false]) (by simp; omega) (postOrderLT_append_right u [false] (by simp))
  have hr_some : (canonLabel m F (u ++ [true])).isSome :=
    hspec.2.2 (u ++ [true]) (by simp; omega) (postOrderLT_append_right u [true] (by simp))
  refine ⟨hspec.1, by simp [canonWit], ?_, ?_, ?_⟩
  · intro z hz
    simp only [canonWit, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨i, hi, rfl⟩
    cases h : canonLabel m F (u.take i ++ [false]) with
    | none => simp
    | some a =>
      simp only [Option.getD_some]
      exact length_of_canonLabel_eq_some hF (by simp; omega) h
  · rcases Option.isSome_iff_exists.mp hl_some with ⟨a, ha⟩
    simp only [canonWit, u, ha, Option.getD_some]
    exact length_of_canonLabel_eq_some hF (by simp; omega) ha
  · rcases Option.isSome_iff_exists.mp hr_some with ⟨a, ha⟩
    simp only [canonWit, u, ha, Option.getD_some]
    exact length_of_canonLabel_eq_some hF (by simp; omega) ha

theorem canonWit_evalNode_eq_canonLabel {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {w : List Bool} (hw : w.length ≤ m) :
    evalNode m F (canonWit m F) w =
      if postOrderLT w (canonNode m F) then canonLabel m F w else none := by
  have hspec := canonNode_spec hm hF
  set u := canonNode m F
  by_cases hlt : postOrderLT w u = true
  · simp only [hlt, ↓reduceIte]
    have hdiv := (postOrderLT_iff_prefix_or_diff w u).mp hlt
    rcases hdiv with ⟨hd, hlen⟩ | ⟨hu, hv, hw0, hu1⟩
    · have htake := take_lcpLen_eq w u
      rw [hd, List.take_length] at htake
      have hdrop_ne : w.drop u.length ≠ [] := by
        intro hnil; have := List.drop_eq_nil_iff.mp hnil; omega
      cases hdrop : w.drop u.length with
      | nil => exact absurd hdrop hdrop_ne
      | cons b rest =>
        have hw_eq : w = (u ++ [b]) ++ rest := by
          have := List.take_append_drop u.length w
          rw [htake, hdrop] at this
          simpa [List.append_assoc] using this.symm
        have hb_some : (canonLabel m F (u ++ [b])).isSome :=
          hspec.2.2 (u ++ [b]) (by simp; omega) (postOrderLT_append_right u [b] (by simp))
        rcases Option.isSome_iff_exists.mp hb_some with ⟨r, hr⟩
        have hev_root : evalNode m F (canonWit m F) (u ++ [b]) = some r := by
          cases b
          · have h1 := evalNode_leftChild m F (canonWit m F)
            change evalNode m F (canonWit m F) (u ++ [false]) = some (canonWit m F).leftChild at h1
            rw [h1]; simp [canonWit, u, hr]
          · have h1 := evalNode_rightChild m F (canonWit m F)
            change evalNode m F (canonWit m F) (u ++ [true]) = some (canonWit m F).rightChild at h1
            rw [h1]; simp [canonWit, u, hr]
        have hlen_sum : (u ++ [b]).length + rest.length ≤ m := by
          have := congrArg List.length hw_eq
          simp only [List.length_append, List.length_singleton] at this ⊢
          omega
        rw [hw_eq, evalNode_ggmWalk hev_root rest,
          canonLabel_ggmWalk hF (by simp; omega) hr rest hlen_sum]
    · set d := lcpLen w u
      have htake := take_lcpLen_eq w u
      have hw_eq : w = (u.take d ++ [false]) ++ w.drop (d + 1) := by
        have h1 : w.take (d + 1) = w.take d ++ [w[d]'hu] := List.take_succ_eq_append_getElem hu
        have h2 := List.take_append_drop (d + 1) w
        rw [h1, htake, hw0] at h2
        exact h2.symm
      have hr_lt : postOrderLT (u.take d ++ [false]) u = true := by
        rw [postOrderLT_iff_prefix_or_diff]
        right
        have hlcp := lcpLen_take_append_false hv hu1
        have hlen1 : d < (u.take d ++ [false]).length := by simp; omega
        refine ⟨by rwa [hlcp], by rwa [hlcp], ?_, by simpa [hlcp] using hu1⟩
        have hge : (u.take d).length ≤ d := by simp
        have : (u.take d ++ [false])[d]'hlen1 = false := by
          rw [List.getElem_append_right hge]
          simp [Nat.min_eq_left hv.le]
        simp [hlcp, this]
      have hr_some : (canonLabel m F (u.take d ++ [false])).isSome :=
        hspec.2.2 _ (by simp; omega) hr_lt
      rcases Option.isSome_iff_exists.mp hr_some with ⟨r, hr⟩
      have hdm : d < m := hv.trans hspec.1
      have hev_root : evalNode m F (canonWit m F) (u.take d ++ [false]) = some r := by
        have h1 := evalNode_leftSibling (π := canonWit m F) (m := m) (F := F) (i := d) hv hu1
        change evalNode m F (canonWit m F) (u.take d ++ [false]) =
          some ((canonWit m F).leftLabels.getD d []) at h1
        rw [h1]
        have hlen_ll : d < (canonWit m F).leftLabels.length := by simp [canonWit, hdm]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_ll, Option.getD_some]
        simp [canonWit, u, hr]
      rw [hw_eq, evalNode_ggmWalk hev_root (w.drop (d + 1)),
        canonLabel_ggmWalk hF (by simp; omega) hr (w.drop (d + 1)) (by
          have : (u.take d ++ [false]).length + (w.drop (d + 1)).length = w.length := by
            simp; omega
          omega)]
  · have hfalse : postOrderLT w u = false := Bool.eq_false_iff.mpr hlt
    have hfalse' : postOrderLT w (canonWit m F).node = false := hfalse
    rw [evalNode_of_not_lt hfalse']
    simp only [u, hfalse, Bool.false_eq_true, ↓reduceIte]

/-- The child pair `(canonWit.leftChild ++ canonWit.rightChild)` avoids `F`. -/
theorem canonWit_avoids {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) :
    AvoidsMap m (2 * m) F ((canonWit m F).leftChild ++ (canonWit m F).rightChild) := by
  have hspec := canonNode_spec hm hF
  have hval := canonWit_valid hm hF
  set u := canonNode m F
  have hl_some := hspec.2.2 (u ++ [false]) (by simp; omega)
    (postOrderLT_append_right u [false] (by simp))
  have hr_some := hspec.2.2 (u ++ [true]) (by simp; omega)
    (postOrderLT_append_right u [true] (by simp))
  rcases Option.isSome_iff_exists.mp hl_some with ⟨a, ha⟩
  rcases Option.isSome_iff_exists.mp hr_some with ⟨b, hb⟩
  have hlc : (canonWit m F).leftChild = a := by simp [canonWit, u, ha]
  have hrc : (canonWit m F).rightChild = b := by simp [canonWit, u, hb]
  refine ⟨by rw [List.length_append, hval.2.2.2.1, hval.2.2.2.2]; omega, fun x hx hFx => ?_⟩
  rw [hlc, hrc] at hFx
  have hnone := hspec.2.1
  rw [canonLabel_internal hspec.1, ha, hb] at hnone
  dsimp only at hnone
  have his := minLexPreimage_isSome_iff.mpr ⟨x, hx, hFx⟩
  rw [hnone] at his
  simp at his

/-! ### Exponential post-order node-rank vector and semantic total preorder -/

/-- Node-rank entry `(status, label)` at node `w`:
`0` = assigned internal node or matching leaf, `1` = unassigned, `2` = mismatched leaf. -/
@[expose] def nodeRank (m : ℕ) (F : List Bool → List Bool) (π : HistreeWit) (w : List Bool) :
    ℕ × List Bool :=
  match evalNode m F π w with
  | none => (1, [])
  | some x =>
    if w.length = m then
      if x = diagLeaf m F w then (0, []) else (2, x)
    else (0, x)

/-- Strict comparison on node-rank entries. -/
@[expose] def nodeRankLT (a b : ℕ × List Bool) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && lexLT a.2 b.2)

@[simp] theorem nodeRankLT_self (a : ℕ × List Bool) : nodeRankLT a a = false := by
  simp [nodeRankLT]

/-- Equal `evalNode` values at a node `w` produce equal `nodeRank` entries. -/
theorem nodeRank_eq_of_evalNode_eq {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    {w : List Bool} (h : evalNode m F π₁ w = evalNode m F π₂ w) :
    nodeRank m F π₁ w = nodeRank m F π₂ w := by
  simp only [nodeRank, h]

/-- At an internal node where both witnesses assign labels, `lexLT` implies `nodeRankLT`. -/
theorem nodeRankLT_of_internal_some_some {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    {v x₁ x₂ : List Bool} (hv : v.length ≠ m) (h1 : evalNode m F π₁ v = some x₁)
    (h2 : evalNode m F π₂ v = some x₂) (hlex : lexLT x₁ x₂ = true) :
    nodeRankLT (nodeRank m F π₁ v) (nodeRank m F π₂ v) = true := by
  simp [nodeRank, h1, h2, hv, nodeRankLT, hlex]

/-- At an internal node where `π₁` is assigned and `π₂` is unassigned, `π₁` ranks strictly
smaller than `π₂`. -/
theorem nodeRankLT_of_internal_some_none {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    {v x₁ : List Bool} (hv : v.length ≠ m) (h1 : evalNode m F π₁ v = some x₁)
    (h2 : evalNode m F π₂ v = none) :
    nodeRankLT (nodeRank m F π₁ v) (nodeRank m F π₂ v) = true := by
  simp [nodeRank, h1, h2, hv, nodeRankLT]

/-- At a leaf where `π₁` matches `diagLeaf` and `π₂` mismatches, `π₁` ranks strictly smaller. -/
theorem nodeRankLT_of_leaf_match_mismatch {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    {v x₁ x₂ : List Bool} (hv : v.length = m) (h1 : evalNode m F π₁ v = some x₁)
    (h2 : evalNode m F π₂ v = some x₂) (hm1 : x₁ = diagLeaf m F v) (hm2 : x₂ ≠ diagLeaf m F v) :
    nodeRankLT (nodeRank m F π₁ v) (nodeRank m F π₂ v) = true := by
  simp [nodeRank, h1, h2, hv, hm1, hm2, nodeRankLT]

/-- At a leaf where both witnesses mismatch `diagLeaf`, `lexLT` orders their `nodeRank`s. -/
theorem nodeRankLT_of_leaf_mismatch_mismatch {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ : HistreeWit} {v x₁ x₂ : List Bool} (hv : v.length = m)
    (h1 : evalNode m F π₁ v = some x₁) (h2 : evalNode m F π₂ v = some x₂)
    (hm1 : x₁ ≠ diagLeaf m F v) (hm2 : x₂ ≠ diagLeaf m F v) (hlex : lexLT x₁ x₂ = true) :
    nodeRankLT (nodeRank m F π₁ v) (nodeRank m F π₂ v) = true := by
  simp [nodeRank, h1, h2, hv, hm1, hm2, nodeRankLT, hlex]

theorem nodeRankLT_asymm {a b : ℕ × List Bool} (h : nodeRankLT a b = true) :
    nodeRankLT b a = false := by
  simp only [nodeRankLT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Bool.and_eq_false_iff] at h ⊢
  rcases h with hlt | ⟨heq, hlex⟩
  · exact ⟨le_of_lt hlt, Or.inl (ne_of_gt hlt)⟩
  · exact ⟨by omega, Or.inr (lexLT_asymm hlex)⟩

theorem nodeRankLT_trans {a b c : ℕ × List Bool}
    (h1 : nodeRankLT a b = true) (h2 : nodeRankLT b c = true) :
    nodeRankLT a c = true := by
  simp only [nodeRankLT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨e1.trans e2, lexLT_trans l1 l2⟩

theorem nodeRankLT_trichotomy (a b : ℕ × List Bool) :
    nodeRankLT a b = true ∨ a = b ∨ nodeRankLT b a = true := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (by simp [nodeRankLT, h])
  · rcases lexLT_trichotomy a.2 b.2 with l | l | l
    · exact Or.inl (by simp [nodeRankLT, h, l])
    · exact Or.inr (Or.inl (Prod.ext h l))
    · exact Or.inr (Or.inr (by simp [nodeRankLT, h.symm, l]))
  · exact Or.inr (Or.inr (by simp [nodeRankLT, h]))

/-- Semantic strict order on `HistreeWit`: lexicographic comparison of `nodeRank` in post-order. -/
@[expose] def histreeSpecLT (m : ℕ) (F : List Bool → List Bool) (π₁ π₂ : HistreeWit) : Prop :=
  ∃ w : List Bool, w.length ≤ m ∧
    (∀ v : List Bool, v.length ≤ m → postOrderLT v w = true →
      nodeRank m F π₁ v = nodeRank m F π₂ v) ∧
    nodeRankLT (nodeRank m F π₁ w) (nodeRank m F π₂ w) = true

theorem histreeSpecLT_asymm {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    (h1 : histreeSpecLT m F π₁ π₂) : ¬ histreeSpecLT m F π₂ π₁ := by
  rintro ⟨w2, hw2, hpre2, hlt2⟩
  rcases h1 with ⟨w1, hw1, hpre1, hlt1⟩
  rcases postOrderLT_trichotomy w1 w2 with h | rfl | h
  · have := hpre2 w1 hw1 h
    rw [this] at hlt1
    simp at hlt1
  · exact Bool.noConfusion ((nodeRankLT_asymm hlt1).symm.trans hlt2)
  · have := hpre1 w2 hw2 h
    rw [this] at hlt2
    simp at hlt2

theorem histreeSpecLT_trans {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ π₃ : HistreeWit}
    (h1 : histreeSpecLT m F π₁ π₂) (h2 : histreeSpecLT m F π₂ π₃) :
    histreeSpecLT m F π₁ π₃ := by
  rcases h1 with ⟨w1, hw1, hpre1, hlt1⟩
  rcases h2 with ⟨w2, hw2, hpre2, hlt2⟩
  rcases postOrderLT_trichotomy w1 w2 with h | rfl | h
  · refine ⟨w1, hw1, fun v hv hvw => ?_, ?_⟩
    · rw [hpre1 v hv hvw, hpre2 v hv (postOrderLT_trans hvw h)]
    · rwa [← hpre2 w1 hw1 h]
  · refine ⟨w1, hw1, fun v hv hvw => (hpre1 v hv hvw).trans (hpre2 v hv hvw),
      nodeRankLT_trans hlt1 hlt2⟩
  · refine ⟨w2, hw2, fun v hv hvw => ?_, ?_⟩
    · rw [hpre1 v hv (postOrderLT_trans hvw h), hpre2 v hv hvw]
    · rwa [hpre1 w2 hw2 h]

theorem histreeSpecLT_trichotomy (m : ℕ) (F : List Bool → List Bool) (π₁ π₂ : HistreeWit) :
    histreeSpecLT m F π₁ π₂ ∨
    (∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w) ∨
    histreeSpecLT m F π₂ π₁ := by
  classical
  by_cases hall : ∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w
  · exact Or.inr (Or.inl hall)
  · push Not at hall
    rcases hall with ⟨w0, hw0, hne0⟩
    let allNodes : Finset (Σ k : Fin (m + 1), Fin k.val → Bool) := Finset.univ
    let diff := allNodes.filter fun p =>
      nodeRank m F π₁ (List.ofFn p.2) ≠ nodeRank m F π₂ (List.ofFn p.2)
    have hdiff : diff.Nonempty := by
      let p0 : Σ k : Fin (m + 1), Fin k.val → Bool :=
        ⟨⟨w0.length, Nat.lt_succ_of_le hw0⟩, fun i => w0[i.val]'i.isLt⟩
      have h0of : List.ofFn p0.2 = w0 :=
        List.ext_getElem (by simp [p0]) fun i _ _ => by simp [p0]
      refine ⟨p0, ?_⟩
      simp only [diff, allNodes, Finset.mem_filter, Finset.mem_univ, true_and, h0of]
      exact hne0
    obtain ⟨pMin, hpMin, hmin⟩ := diff.exists_min_image (fun p => postIdx m (List.ofFn p.2)) hdiff
    simp only [diff, allNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hpMin
    set w := List.ofFn pMin.2
    have hw : w.length ≤ m := by
      simp only [w, List.length_ofFn]; exact Nat.le_of_lt_succ pMin.1.isLt
    have hpre : ∀ v : List Bool, v.length ≤ m → postOrderLT v w = true →
        nodeRank m F π₁ v = nodeRank m F π₂ v := by
      intro v hv hlt
      by_contra hne
      let pv : Σ k : Fin (m + 1), Fin k.val → Bool :=
        ⟨⟨v.length, Nat.lt_succ_of_le hv⟩, fun i => v[i.val]'i.isLt⟩
      have hvof : List.ofFn pv.2 = v :=
        List.ext_getElem (by simp [pv]) fun i _ _ => by simp [pv]
      have hpv : pv ∈ diff := by
        simp only [diff, allNodes, Finset.mem_filter, Finset.mem_univ, true_and, hvof]; exact hne
      have hle := hmin pv hpv
      rw [hvof] at hle
      have hlt_idx := (postOrderLT_iff_postIdx hv hw).mp hlt
      omega
    rcases nodeRankLT_trichotomy (nodeRank m F π₁ w) (nodeRank m F π₂ w) with h | h | h
    · exact Or.inl ⟨w, hw, hpre, h⟩
    · exact absurd h hpMin
    · exact Or.inr (Or.inr ⟨w, hw, fun v hv hlt => (hpre v hv hlt).symm, h⟩)

/-- Equal `nodeRank` at `w` implies equal `evalNode` at `w`. -/
theorem evalNode_eq_of_nodeRank_eq {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    {w : List Bool} (h : nodeRank m F π₁ w = nodeRank m F π₂ w) :
    evalNode m F π₁ w = evalNode m F π₂ w := by
  unfold nodeRank at h
  cases h1 : evalNode m F π₁ w with
  | none =>
    cases h2 : evalNode m F π₂ w with
    | none => rfl
    | some x2 =>
      rw [h1, h2] at h
      by_cases hw : w.length = m <;> by_cases he2 : x2 = diagLeaf m F w <;> simp [hw, he2] at h
  | some x1 =>
    cases h2 : evalNode m F π₂ w with
    | none =>
      rw [h1, h2] at h
      by_cases hw : w.length = m <;> by_cases he1 : x1 = diagLeaf m F w <;> simp [hw, he1] at h
    | some x2 =>
      rw [h1, h2] at h
      congr 1
      by_cases hw : w.length = m
      · by_cases he1 : x1 = diagLeaf m F w <;> by_cases he2 : x2 = diagLeaf m F w
        · exact he1.trans he2.symm
        · simp [hw, he1, he2] at h
        · simp [hw, he1, he2] at h
        · simpa [hw, he1, he2] using h
      · simpa [hw] using h

/-- Two valid witnesses with identical `nodeRank` everywhere share the same halting node and
children labels. -/
theorem children_eq_of_nodeRank_eq {m : ℕ} {F : List Bool → List Bool} {π₁ π₂ : HistreeWit}
    (h1 : π₁.Valid m) (h2 : π₂.Valid m)
    (hall : ∀ w : List Bool, w.length ≤ m → nodeRank m F π₁ w = nodeRank m F π₂ w) :
    π₁.node = π₂.node ∧ π₁.leftChild = π₂.leftChild ∧ π₁.rightChild = π₂.rightChild := by
  have hev : ∀ w, w.length ≤ m → evalNode m F π₁ w = evalNode m F π₂ w :=
    fun w hw => evalNode_eq_of_nodeRank_eq (hall w hw)
  have hnode : π₁.node = π₂.node := by
    rcases postOrderLT_trichotomy π₁.node π₂.node with hlt | heq | hlt
    · have hnone : evalNode m F π₁ π₁.node = none := evalNode_of_not_lt (postOrderLT_self _)
      have hsome := evalNode_isSome_of_lt (m := m) (F := F) hlt
      rw [← hev π₁.node h1.1.le, hnone] at hsome
      simp at hsome
    · exact heq
    · have hnone : evalNode m F π₂ π₂.node = none := evalNode_of_not_lt (postOrderLT_self _)
      have hsome := evalNode_isSome_of_lt (m := m) (F := F) hlt
      rw [hev π₂.node h2.1.le, hnone] at hsome
      simp at hsome
  have hlc : π₁.leftChild = π₂.leftChild := by
    have h := hev (π₁.node ++ [false]) (by simp; have := h1.1; omega)
    rw [evalNode_leftChild, hnode, evalNode_leftChild] at h
    exact Option.some.inj h
  have hrc : π₁.rightChild = π₂.rightChild := by
    have h := hev (π₁.node ++ [true]) (by simp; have := h1.1; omega)
    rw [evalNode_rightChild, hnode, evalNode_rightChild] at h
    exact Option.some.inj h
  exact ⟨hnode, hlc, hrc⟩

/-- **Global minimality of `canonWit m F`**: no valid witness strictly precedes `canonWit m F` in
`histreeSpecLT`. -/
theorem not_histreeSpecLT_canonWit {m : ℕ} (hm : 1 ≤ m) {F : List Bool → List Bool}
    (hF : ∀ x, x.length = m → (F x).length = 2 * m) {π : HistreeWit} (hπ : π.Valid m) :
    ¬ histreeSpecLT m F π (canonWit m F) := by
  rintro ⟨w, hw, hpre, hlt⟩
  have hspec := canonNode_spec hm hF
  set u := canonNode m F
  have hev_c := canonWit_evalNode_eq_canonLabel hm hF hw
  rcases postOrderLT_trichotomy w u with hwu | rfl | huw
  · have hwsome := hspec.2.2 w hw hwu
    rcases Option.isSome_iff_exists.mp hwsome with ⟨xc, hxc⟩
    have hev_cw : evalNode m F (canonWit m F) w = some xc := by
      simp only [hev_c, u, hwu, ↓reduceIte, hxc]
    cases hpw : evalNode m F π w with
    | none =>
      by_cases hleaf : w.length = m
      · have hxc_eq : xc = diagLeaf m F w := by
          rw [canonLabel_leaf hleaf] at hxc; exact (Option.some.inj hxc).symm
        simp [nodeRank, hpw, hev_cw, hleaf, hxc_eq, nodeRankLT] at hlt
      · simp [nodeRank, hpw, hev_cw, hleaf, nodeRankLT] at hlt
    | some xp =>
      by_cases hleaf : w.length = m
      · have hxc_eq : xc = diagLeaf m F w := by
          rw [canonLabel_leaf hleaf] at hxc; exact (Option.some.inj hxc).symm
        by_cases hxpeq : xp = diagLeaf m F w
        · simp [nodeRank, hpw, hev_cw, hleaf, hxc_eq, hxpeq, nodeRankLT] at hlt
        · simp [nodeRank, hpw, hev_cw, hleaf, hxc_eq, hxpeq, nodeRankLT] at hlt
      · have hw_lt : w.length < m := lt_of_le_of_ne hw hleaf
        have hlt_lex : lexLT xp xc = true := by
          simpa [nodeRank, hpw, hev_cw, hleaf, nodeRankLT] using hlt
        have hch0 := evalNode_eq_of_nodeRank_eq
          (hpre (w ++ [false]) (by simp; omega) (postOrderLT_append_right w [false] (by simp)))
        have hch1 := evalNode_eq_of_nodeRank_eq
          (hpre (w ++ [true]) (by simp; omega) (postOrderLT_append_right w [true] (by simp)))
        rw [evalNode_append_bool hpw false, evalNode_append_bool hev_cw false] at hch0
        rw [evalNode_append_bool hpw true, evalNode_append_bool hev_cw true] at hch1
        have hL : splitLeft m F xp = splitLeft m F xc := Option.some.inj hch0
        have hR : splitRight m F xp = splitRight m F xc := Option.some.inj hch1
        have hF_eq : F xp = F xc := by
          rw [← splitLeft_append_splitRight m F xp, ← splitLeft_append_splitRight m F xc, hL, hR]
        have hxplen : xp.length = m := length_of_evalNode_eq_some hF hπ hpw
        rw [canonLabel_internal hw_lt] at hxc
        cases h0 : canonLabel m F (w ++ [false]) with
        | none => rw [h0] at hxc; dsimp only at hxc; exact nomatch hxc
        | some a =>
          cases h1 : canonLabel m F (w ++ [true]) with
          | none => rw [h0, h1] at hxc; dsimp only at hxc; exact nomatch hxc
          | some b =>
            rw [h0, h1] at hxc
            have hmin := minLexPreimage_spec hxc
            have hle := hmin.2.2 xp hxplen (hF_eq.trans hmin.2.1)
            simp [lexLE, hlt_lex] at hle
  · have hev_cu : evalNode m F (canonWit m F) u = none := by
      rw [hev_c, postOrderLT_self]; rfl
    cases hpu : evalNode m F π u with
    | none => simp [nodeRank, hpu, hev_cu, nodeRankLT] at hlt
    | some xp =>
      have hch0 := evalNode_eq_of_nodeRank_eq
        (hpre (u ++ [false]) (by simp; omega) (postOrderLT_append_right u [false] (by simp)))
      have hch1 := evalNode_eq_of_nodeRank_eq
        (hpre (u ++ [true]) (by simp; omega) (postOrderLT_append_right u [true] (by simp)))
      have hcl : evalNode m F (canonWit m F) (u ++ [false]) = some (canonWit m F).leftChild :=
        evalNode_leftChild m F (canonWit m F)
      have hcr : evalNode m F (canonWit m F) (u ++ [true]) = some (canonWit m F).rightChild :=
        evalNode_rightChild m F (canonWit m F)
      rw [evalNode_append_bool hpu false, hcl] at hch0
      rw [evalNode_append_bool hpu true, hcr] at hch1
      have hL : splitLeft m F xp = (canonWit m F).leftChild := Option.some.inj hch0
      have hR : splitRight m F xp = (canonWit m F).rightChild := Option.some.inj hch1
      have hFxp : F xp = (canonWit m F).leftChild ++ (canonWit m F).rightChild := by
        rw [← splitLeft_append_splitRight m F xp, hL, hR]
      exact (canonWit_avoids hm hF).2 xp (length_of_evalNode_eq_some hF hπ hpu) hFxp
  · have hu_eq := evalNode_eq_of_nodeRank_eq (hpre u hspec.1.le huw)
    have hev_cu : evalNode m F (canonWit m F) u = none := by
      rw [canonWit_evalNode_eq_canonLabel hm hF hspec.1.le, postOrderLT_self]; rfl
    rw [hev_cu] at hu_eq
    have hnot_u : postOrderLT u π.node = false := by
      by_contra h
      have hs := evalNode_isSome_of_lt (m := m) (F := F) (Bool.eq_true_of_not_eq_false h)
      rw [hu_eq] at hs; simp at hs
    have hnot_w : postOrderLT w π.node = false := by
      by_contra h
      have hlt_w := Bool.eq_true_of_not_eq_false h
      have hlt_u := postOrderLT_trans huw hlt_w
      rw [hlt_u] at hnot_u; simp at hnot_u
    have hcw : evalNode m F (canonWit m F) w = none := by
      rw [hev_c, postOrderLT_asymm huw]; rfl
    simp [nodeRank, evalNode_of_not_lt hnot_w, hcw, nodeRankLT] at hlt

end

end CslibFrontier.Complexity
