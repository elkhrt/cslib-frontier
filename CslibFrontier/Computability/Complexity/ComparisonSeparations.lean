/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module

public import CslibFrontier.Computability.Communication.GeometricTiling
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Comparison
public import CslibFrontier.Computability.DecisionTree.Sensitivity
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Order.PiLex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separations between comparison and coordinate complexity models on Boolean hypercubes

This module equips the Boolean hypercube `{0, 1}^n` with the MSB-first lexicographical linear
order (`LexBitString n := Lex (Fin n → Bool)`), constructs the canonical order isomorphism
`lexBitStringOrderIso n : LexBitString n ≃o Fin (2 ^ n)`, and establishes maximal separations
between comparison-based and classical complexity measures:

1. **Incomparability of comparison and coordinate decision trees**:
   - The all-ones threshold function `thresholdFun (allOnes n)` has comparison decision tree
     complexity `1`, whereas its sensitivity at `1^n` and its standard coordinate decision tree
     complexity are both `n` (`threshold_allOnes_separation`).
   - Conversely, the last-coordinate projection `lastCoord n hn` has standard coordinate decision
     tree complexity `1`, whereas it has `2 ^ n` monochromatic intervals and comparison decision
     tree complexity `n` (`lastCoord_separation`).
2. **Counting maximally hard Boolean functions**:
   - Exactly `2 ^ (2 ^ n - 1)` — half of all Boolean functions on `LexBitString n` — attain the
     maximum comparison decision tree complexity `n` (`card_lexBitString_complexity_eq_max`).
3. **Exponential separation in two-party communication complexity**:
   - For `parityXor n x y := xor (parity n x) (parity n y)` (`n ≥ 1`), classical deterministic
     communication complexity is `2` and the rational communication matrix has rank `2`, whereas
     the geometric tiling number satisfies `χ^geom(parityXor n) = parityBlocks n ^ 2 > 2^(2n - 2)`
     and comparison communication complexity satisfies `2n - 1 ≤ C^comp(parityXor n) ≤ 2n`
     (`parityXor_communication_separation`).

## Main definitions

* `LexBitString`: `{0, 1}^n` equipped with the lexicographical linear order.
* `lexBitStringOrderIso`: constructive order isomorphism `LexBitString n ≃o Fin (2 ^ n)`.
* `thresholdFun`, `lastCoord`, `parityLex`, `parityXor`, `parityBlocks`: explicit separating
  functions and the parity block-count sequence.

## Main results

* `threshold_allOnes_separation`: `D^comp = 1` vs `s = D = n` for the all-ones threshold.
* `lastCoord_separation`: `D = 1` vs `μ = 2 ^ n` and `D^comp = n` for the last coordinate.
* `card_lexBitString_complexity_eq_max`: exact count of maximally hard functions on `{0, 1}^n`.
* `numBlocks_parityLex`, `three_mul_parityBlocks`: exact block count of `n`-bit parity.
* `ecomplexityFun_parityXor`, `rank_communicationMatrix_parityXor`, `geomTilingNumber_parityXor`,
  `comparison_complexity_parityXor_bounds`, `parityXor_communication_separation`: separation
  between classical and comparison communication complexity via two-party parity.
-/

@[expose] public section

namespace CslibFrontier.Computability.Complexity.ComparisonSeparations

open Cslib.Communication
open CslibFrontier.Computability.DecisionTree.Comparison
open CslibFrontier.Computability.Communication.GeometricTiling

/-! ### Lexicographically ordered bitstrings and canonical binary rank -/

/-- The Boolean hypercube `{0, 1}^n` equipped with the lexicographical linear order. -/
abbrev LexBitString (n : ℕ) : Type := Lex (Fin n → Bool)

/-- The all-zeros bitstring `0^n`. -/
def allZeros (n : ℕ) : LexBitString n := toLex (fun _ => false)

/-- The all-ones bitstring `1^n`. -/
def allOnes (n : ℕ) : LexBitString n := toLex (fun _ => true)

/-- MSB-first binary rank of a bitstring in `Fin (2 ^ n)`. -/
def bitStringToFin : ∀ {n : ℕ}, LexBitString n → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, x =>
    let tail : LexBitString n := toLex (fun i => ofLex x i.succ)
    let r := bitStringToFin tail
    ⟨(if ofLex x 0 then 1 else 0) * 2 ^ n + r.1, by
      have hr : r.1 < 2 ^ n := r.2
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      cases ofLex x 0 <;> simp <;> omega⟩

/-- Inverse of `bitStringToFin`, converting `Fin (2 ^ n)` to `LexBitString n`. -/
def finToBitString : ∀ {n : ℕ}, Fin (2 ^ n) → LexBitString n
  | 0, _ => allZeros 0
  | n + 1, k =>
    let b : Bool := decide (2 ^ n ≤ k.1)
    let rem : Fin (2 ^ n) := ⟨k.1 % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
    let tail := finToBitString rem
    toLex (Fin.cons b (ofLex tail))

theorem bitStringToFin_finToBitString :
    ∀ {n : ℕ} (k : Fin (2 ^ n)), bitStringToFin (finToBitString k) = k := by
  intro n
  induction n with
  | zero =>
    intro k
    ext
    simp [bitStringToFin]
  | succ n ih =>
    intro k
    ext
    simp only [finToBitString, bitStringToFin, ofLex_toLex, Fin.cons_zero, Fin.cons_succ,
      toLex_ofLex, ih]
    have hk : k.1 < 2 ^ (n + 1) := k.2
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    by_cases h : 2 ^ n ≤ k.1
    · simp only [h, decide_true, ↓reduceIte, one_mul]
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

theorem finToBitString_bitStringToFin :
    ∀ {n : ℕ} (x : LexBitString n), finToBitString (bitStringToFin x) = x := by
  intro n x
  induction n with
  | zero =>
    simp only [finToBitString, allZeros]
    rw [← toLex_ofLex x]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [bitStringToFin, finToBitString]
    have hrem : (⟨((if ofLex x 0 then 1 else 0) * 2 ^ n +
        (bitStringToFin (toLex fun i => ofLex x i.succ)).1) % 2 ^ n,
        Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n)) =
        bitStringToFin (toLex fun i => ofLex x i.succ) := by
      ext
      cases ofLex x 0 <;> simp [Nat.mod_eq_of_lt]
    rw [hrem, ih, ← toLex_ofLex x]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      cases hx0 : ofLex x 0 <;> simp [hx0]
    · intro j
      simp only [Fin.cons_succ]
      rfl

theorem bitStringToFin_strictMono :
    ∀ {n : ℕ}, StrictMono (bitStringToFin (n := n)) := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    rcases hxy with ⟨i, _, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    intro x y hxy
    rw [Fin.lt_def]
    simp only [bitStringToFin]
    rcases hxy with ⟨i, hi, hlt⟩
    cases hx0 : ofLex x 0 <;> cases hy0 : ofLex y 0
    · have htail : (toLex fun j : Fin n => ofLex x j.succ) <
          (toLex fun j : Fin n => ofLex y j.succ) := by
        obtain ⟨k, hk⟩ : ∃ k : Fin n, i = k.succ := by
          cases i using Fin.cases with
          | zero =>
            have hx0' : x 0 = false := hx0
            have hy0' : y 0 = false := hy0
            rw [hx0', hy0'] at hlt
            exact absurd hlt (lt_irrefl _)
          | succ k => exact ⟨k, rfl⟩
        subst hk
        refine ⟨k, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩
      have hlt_tail := Fin.lt_def.mp (ih htail)
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      exact hlt_tail
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]
      have hr := (bitStringToFin (toLex fun j : Fin n => ofLex x j.succ)).2
      omega
    · exfalso
      by_cases hi0 : i = 0
      · subst hi0
        have hx0' : x 0 = true := hx0
        have hy0' : y 0 = false := hy0
        rw [hx0', hy0'] at hlt
        exact (by decide : ¬ (true < false)) hlt
      · have h0 := hi 0 (Fin.pos_iff_ne_zero.mpr hi0)
        have hx0' : x 0 = true := hx0
        have hy0' : y 0 = false := hy0
        rw [hx0', hy0'] at h0
        simp at h0
    · have htail : (toLex fun j : Fin n => ofLex x j.succ) <
          (toLex fun j : Fin n => ofLex y j.succ) := by
        obtain ⟨k, hk⟩ : ∃ k : Fin n, i = k.succ := by
          cases i using Fin.cases with
          | zero =>
            have hx0' : x 0 = true := hx0
            have hy0' : y 0 = true := hy0
            rw [hx0', hy0'] at hlt
            exact absurd hlt (lt_irrefl _)
          | succ k => exact ⟨k, rfl⟩
        subst hk
        refine ⟨k, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩
      have hlt_tail := Fin.lt_def.mp (ih htail)
      simp only [↓reduceIte, one_mul]
      omega

/-- Constructive order isomorphism between `LexBitString n` and `Fin (2 ^ n)`. -/
def lexBitStringOrderIso (n : ℕ) : LexBitString n ≃o Fin (2 ^ n) where
  toFun := bitStringToFin
  invFun := finToBitString
  left_inv := finToBitString_bitStringToFin
  right_inv := bitStringToFin_finToBitString
  map_rel_iff' := fun {_ _} => bitStringToFin_strictMono.le_iff_le

/-- The cardinality of `LexBitString n` is `2 ^ n`. -/
@[simp] theorem card_lexBitString (n : ℕ) : Fintype.card (LexBitString n) = 2 ^ n := by
  rw [Fintype.card_congr (lexBitStringOrderIso n).toEquiv, Fintype.card_fin]

/-! ### Decision-tree separations -/

/-- The lexicographical threshold function `x ↦ decide (a ≤ x)`. -/
noncomputable def thresholdFun {n : ℕ} (a : LexBitString n) (x : LexBitString n) : Bool :=
  decide (a ≤ x)

/-- For `n ≥ 1`, the all-ones threshold has comparison decision tree complexity `1`. -/
theorem complexity_thresholdFun_allOnes {n : ℕ} (hn : 0 < n) :
    ComparisonTree.complexity (thresholdFun (allOnes n)) = 1 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨ComparisonTree.node (allOnes n) (.leaf false) (.leaf true), ?_,
      by simp⟩
    intro x
    simp only [ComparisonTree.eval_node, ComparisonTree.eval_leaf, thresholdFun]
    by_cases h : allOnes n ≤ x <;> simp [h]
  · refine le_csInf ⟨1, ComparisonTree.node (allOnes n) (.leaf false) (.leaf true), ?_,
      by simp⟩ ?_
    · intro x
      simp only [ComparisonTree.eval_node, ComparisonTree.eval_leaf, thresholdFun]
      by_cases h : allOnes n ≤ x <;> simp [h]
    · rintro d ⟨t, ht, hd⟩
      by_contra hlt
      have hd0 : d = 0 := by omega
      subst hd0
      cases t with
      | leaf v =>
        have h1 : thresholdFun (allOnes n) (allOnes n) = v := (ht (allOnes n)).symm
        have h0 : thresholdFun (allOnes n) (allZeros n) = v := (ht (allZeros n)).symm
        have htrue : thresholdFun (allOnes n) (allOnes n) = true := by simp [thresholdFun]
        have hlt_lex : allZeros n < allOnes n :=
          ⟨⟨0, hn⟩, fun j hj => absurd hj (Nat.not_lt_zero _), by simp [allZeros, allOnes]⟩
        have hfalse : thresholdFun (allOnes n) (allZeros n) = false := by
          simp [thresholdFun, not_le_of_gt hlt_lex]
        rw [htrue] at h1
        rw [hfalse] at h0
        exact Bool.false_ne_true (h0.trans h1.symm)
      | node _ _ _ =>
        simp at hd

private lemma allOnes_update_ne (n : ℕ) (i : Fin n) :
    thresholdFun (allOnes n) (toLex (Function.update (fun _ : Fin n => true) i false)) ≠
      thresholdFun (allOnes n) (toLex (fun _ : Fin n => true)) := by
  simp only [thresholdFun, allOnes, le_refl, decide_true, ne_eq]
  intro hle
  have hle' : (toLex (fun _ : Fin n => true)) ≤
      toLex (Function.update (fun _ : Fin n => true) i false) := of_decide_eq_true hle
  have hmax : toLex (Function.update (fun _ : Fin n => true) i false) ≤
      toLex (fun _ : Fin n => true) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, _, hj⟩ := hlt
    by_cases hij : j = i
    · subst hij
      change (true : Bool) < Function.update (fun _ : Fin n => true) j false j at hj
      rw [Function.update_self] at hj
      exact absurd hj (by decide)
    · change (true : Bool) < Function.update (fun _ : Fin n => true) i false j at hj
      rw [Function.update_of_ne hij] at hj
      exact absurd hj (lt_irrefl true)
  have heq := le_antisymm hle' hmax
  have hi := congr_fun (congr_arg ofLex heq) i
  simp at hi

/-- The all-ones threshold has full sensitivity `n` at `1^n`. -/
theorem sensitivityAt_thresholdFun_allOnes (n : ℕ) :
    Cslib.BitString.sensitivityAt (fun x => thresholdFun (allOnes n) (toLex x))
      (fun _ => true) = n := by
  refine le_antisymm (Cslib.BitString.sensitivityAt_le_card _ _) ?_
  simpa using Cslib.BitString.card_le_sensitivityAt (S := Finset.univ)
    (f := fun x => thresholdFun (allOnes n) (toLex x)) (x := fun _ => true)
    (fun i _ => by simpa [Cslib.BitString.IsSensitiveCoord] using allOnes_update_ne n i)

/-- The all-ones threshold has maximum sensitivity `n`. -/
theorem sensitivity_thresholdFun_allOnes (n : ℕ) :
    Cslib.BitString.sensitivity (fun x => thresholdFun (allOnes n) (toLex x)) = n := by
  refine le_antisymm (Cslib.BitString.sensitivity_le_card _) ?_
  calc n = Cslib.BitString.sensitivityAt (fun x => thresholdFun (allOnes n) (toLex x))
        (fun _ => true) := (sensitivityAt_thresholdFun_allOnes n).symm
    _ ≤ Cslib.BitString.sensitivity (fun x => thresholdFun (allOnes n) (toLex x)) :=
      Cslib.BitString.sensitivityAt_le_sensitivity _ _

/-- The all-ones threshold has standard coordinate decision tree complexity `n`. -/
theorem decisionTree_complexity_thresholdFun_allOnes (n : ℕ) :
    Cslib.DecisionTree.complexity (fun x => thresholdFun (allOnes n) (toLex x)) = n :=
  Cslib.DecisionTree.complexity_eq_card_of_sensitivityAt_eq_card
    (sensitivityAt_thresholdFun_allOnes n)

/-- **Comparison vs. coordinate decision tree separation (direction 1)**:
for `n ≥ 1`, the all-ones threshold has comparison complexity `1`, while its sensitivity at `1^n`,
global sensitivity, and coordinate decision tree complexity all equal `n`. -/
theorem threshold_allOnes_separation {n : ℕ} (hn : 0 < n) :
    ComparisonTree.complexity (thresholdFun (allOnes n)) = 1 ∧
      Cslib.BitString.sensitivityAt (fun x => thresholdFun (allOnes n) (toLex x))
        (fun _ => true) = n ∧
      Cslib.BitString.sensitivity (fun x => thresholdFun (allOnes n) (toLex x)) = n ∧
      Cslib.DecisionTree.complexity (fun x => thresholdFun (allOnes n) (toLex x)) = n :=
  ⟨complexity_thresholdFun_allOnes hn, sensitivityAt_thresholdFun_allOnes n,
    sensitivity_thresholdFun_allOnes n, decisionTree_complexity_thresholdFun_allOnes n⟩

/-- The last-coordinate projection on `LexBitString n` (for `n ≥ 1`). -/
def lastCoord (n : ℕ) (hn : 0 < n) (x : LexBitString n) : Bool :=
  ofLex x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- For `n ≥ 1`, `lastCoord` has coordinate decision tree complexity `1`. -/
theorem decisionTree_complexity_lastCoord (n : ℕ) (hn : 0 < n) :
    Cslib.DecisionTree.complexity (fun x => lastCoord n hn (toLex x)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Cslib.DecisionTree.complexity_le_depth
      (t := Cslib.DecisionTree.node ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        (.leaf false) (.leaf true)) ?_
    intro x
    simp only [Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_leaf, lastCoord, ofLex_toLex]
    cases x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ <;> rfl
  · rw [Cslib.DecisionTree.le_complexity_iff]
    intro t ht
    cases t with
    | leaf v =>
      have h0 := ht (fun _ => false)
      have h1 := ht (fun _ => true)
      simp only [Cslib.DecisionTree.eval_leaf, lastCoord, ofLex_toLex] at h0 h1
      rw [h0] at h1
      exact Bool.noConfusion h1
    | node _ _ _ =>
      simp

/-- For `n ≥ 1`, `lastCoord` alternates at every step of the lexicographical order, giving
`2 ^ n` monochromatic blocks. -/
theorem numBlocks_lastCoord (n : ℕ) (hn : 0 < n) :
    numBlocks (lastCoord n hn) = 2 ^ n := by
  have hlast : ∀ (m : ℕ) (hm : 0 < m) (k : Fin (2 ^ m)),
      lastCoord m hm (finToBitString k) = decide (k.1 % 2 = 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro k
      rcases m with _ | m
      · rcases k with ⟨_ | _ | _, hk⟩ <;> simp_all [lastCoord, finToBitString]
        omega
      · have hm' : 0 < m + 1 := Nat.succ_pos m
        have hsucc : (⟨m + 1 + 1 - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin (m + 2)) =
            Fin.succ ⟨m + 1 - 1, Nat.sub_lt hm' zero_lt_one⟩ := by
          ext; simp
        rw [lastCoord, finToBitString]
        simp only [ofLex_toLex]
        rw [hsucc, Fin.cons_succ]
        change lastCoord (m + 1) hm' (finToBitString ⟨k.1 % 2 ^ (m + 1), _⟩) = _
        rw [ih hm']
        rw [Nat.mod_mod_of_dvd k.1 (dvd_pow_self 2 hm'.ne')]
  rw [numBlocks_eq_of_orderIso (lexBitStringOrderIso n) (lastCoord n hn)]
  have hmem : ∀ i : Fin (2 ^ n - 1),
      lastCoord n hn ((lexBitStringOrderIso n).symm
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩) ≠
      lastCoord n hn ((lexBitStringOrderIso n).symm
        ⟨i.1 + 1, by have := i.2; omega⟩) := by
    intro i
    change lastCoord n hn (finToBitString ⟨i.1, _⟩) ≠ lastCoord n hn (finToBitString ⟨i.1 + 1, _⟩)
    rw [hlast n hn, hlast n hn]
    simp only [ne_eq, decide_eq_decide]
    omega
  have hpos : 0 < 2 ^ n := by positivity
  trans (1 + (Finset.univ : Finset (Fin (2 ^ n - 1))).card)
  · congr 1
    apply congrArg Finset.card
    ext i
    simp [hmem i]
  · simp
    omega

/-- For `n ≥ 1`, `lastCoord` has maximal comparison decision tree complexity `n`. -/
theorem comparison_complexity_lastCoord (n : ℕ) (hn : 0 < n) :
    ComparisonTree.complexity (lastCoord n hn) = n := by
  rw [complexity_eq_clog_numBlocks, numBlocks_lastCoord n hn, Nat.clog_pow _ _ (by decide)]

/-- **Comparison vs. coordinate decision tree separation (direction 2)**:
for `n ≥ 1`, `lastCoord` has coordinate decision tree complexity `1`, while it has `2 ^ n`
monochromatic blocks and comparison decision tree complexity `n`. -/
theorem lastCoord_separation (n : ℕ) (hn : 0 < n) :
    Cslib.DecisionTree.complexity (fun x => lastCoord n hn (toLex x)) = 1 ∧
      numBlocks (lastCoord n hn) = 2 ^ n ∧
      ComparisonTree.complexity (lastCoord n hn) = n :=
  ⟨decisionTree_complexity_lastCoord n hn, numBlocks_lastCoord n hn,
    comparison_complexity_lastCoord n hn⟩

/-- **Counting maximally hard Boolean functions on `{0, 1}^n`**:
for every `n ≥ 1`, exactly `2 ^ (2 ^ n - 1)` Boolean functions on `LexBitString n` attain the
maximum comparison decision tree complexity `n`. -/
theorem card_lexBitString_complexity_eq_max {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun f : LexBitString n → Bool =>
      ComparisonTree.complexity f = n)).card = 2 ^ (2 ^ n - 1) := by
  have h := card_complexity_eq_max (α := LexBitString n) hn (card_lexBitString n)
  convert h using 2
  ext f
  simp

/-! ### Parity block count and two-party communication separation -/

/-- Parity of an `n`-bit lexicographically ordered string, delegating to `Cslib.parity`. -/
def parityLex (n : ℕ) (x : LexBitString n) : Bool :=
  Cslib.parity n (ofLex x)

/-- Two-party parity on `LexBitString n × LexBitString n`: `parity(x) ⊕ parity(y)`. -/
def parityXor (n : ℕ) (x y : LexBitString n) : Bool :=
  xor (parityLex n x) (parityLex n y)

/-- Recurrence for the number of maximal monochromatic blocks of `parityLex n`. -/
def parityBlocks : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 0 then 2 * parityBlocks n - 1 else 2 * parityBlocks n

private lemma parityLex_eq_decide {m : ℕ} (x : LexBitString m) :
    parityLex m x =
      decide ((Finset.univ.filter (fun i : Fin m => ofLex x i = true)).card % 2 = 1) :=
  rfl

private lemma parityLex_finToBitString_lt {m : ℕ} (k : ℕ) (hk : k < 2 ^ m)
    (hk' : k < 2 ^ (m + 1)) :
    parityLex (m + 1) (finToBitString (n := m + 1) ⟨k, hk'⟩) =
      parityLex m (finToBitString (n := m) ⟨k, hk⟩) := by
  have hnot : ¬ (2 ^ m ≤ k) := by omega
  change Cslib.parity (m + 1) (Fin.cons (decide (2 ^ m ≤ k))
      (ofLex (finToBitString (n := m) ⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩))) =
    Cslib.parity m (ofLex (finToBitString (n := m) ⟨k, hk⟩))
  simp only [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    decide_eq_false hnot, Bool.add_eq_xor, Bool.false_xor]
  rw [show (⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩ : Fin (2 ^ m)) = ⟨k, hk⟩ from
    Fin.ext (Nat.mod_eq_of_lt hk)]

private lemma parityLex_finToBitString_ge {m : ℕ} (k : ℕ) (hk1 : 2 ^ m ≤ k)
    (hk2 : k < 2 ^ (m + 1)) :
    parityLex (m + 1) (finToBitString (n := m + 1) ⟨k, hk2⟩) =
      !(parityLex m (finToBitString (n := m) ⟨k - 2 ^ m, by
        have _hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega⟩)) := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hlt : k - 2 ^ m < 2 ^ m := by omega
  have hmod : k % 2 ^ m = k - 2 ^ m := by
    have h1 : k = 2 ^ m + (k - 2 ^ m) := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  change Cslib.parity (m + 1) (Fin.cons (decide (2 ^ m ≤ k))
      (ofLex (finToBitString (n := m) ⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩))) =
    !(Cslib.parity m (ofLex (finToBitString (n := m) ⟨k - 2 ^ m, hlt⟩)))
  simp only [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    decide_eq_true hk1, Bool.add_eq_xor, Bool.true_xor]
  rw [show (⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩ : Fin (2 ^ m)) = ⟨k - 2 ^ m, hlt⟩ from
    Fin.ext hmod]

private lemma parityLex_finToBitString_zero (m : ℕ) :
    parityLex m (finToBitString (n := m) ⟨0, by positivity⟩) = false := by
  induction m with
  | zero =>
    rw [parityLex_eq_decide]
    have hcard : (Finset.univ.filter (fun i : Fin 0 =>
        ofLex (finToBitString (n := 0) ⟨0, by positivity⟩) i = true)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [hcard]
    rfl
  | succ m ih =>
    rw [parityLex_finToBitString_lt 0 (by positivity) (by positivity)]
    exact ih

private lemma finToBitString_pred_allOnes (m : ℕ) :
    ∀ i : Fin m,
      ofLex (finToBitString (n := m) ⟨2 ^ m - 1,
        Nat.sub_lt (by positivity) Nat.one_pos⟩) i = true := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hpos : 0 < 2 ^ m := by positivity
    have h1 : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by omega
    have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt hpos Nat.one_pos
    have hmod : (2 ^ (m + 1) - 1) % 2 ^ m = 2 ^ m - 1 := by
      have h2 : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    simp only [finToBitString, ofLex_toLex, decide_eq_true h1]
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.cons_succ]
    rw [show (⟨(2 ^ (m + 1) - 1) % 2 ^ m, Nat.mod_lt _ hpos⟩ : Fin (2 ^ m)) = ⟨2 ^ m - 1, hlt⟩ from
      Fin.ext hmod]
    exact ih j

private lemma parityLex_finToBitString_pred (m : ℕ) :
    parityLex m (finToBitString (n := m) ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩) =
      decide (m % 2 = 1) := by
  rw [parityLex_eq_decide]
  have hcard : (Finset.univ.filter (fun i : Fin m =>
      ofLex (finToBitString (n := m) ⟨2 ^ m - 1,
        Nat.sub_lt (by positivity) Nat.one_pos⟩) i = true)).card = m := by
    rw [Finset.filter_true_of_mem (fun i _ => finToBitString_pred_allOnes m i),
      Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- The exact number of maximal monochromatic blocks of `n`-bit parity in lexicographical order
equals `parityBlocks n`. -/
theorem numBlocks_parityLex (n : ℕ) : numBlocks (parityLex n) = parityBlocks n := by
  induction n with
  | zero =>
    rw [numBlocks_eq_of_orderIso (lexBitStringOrderIso 0) (parityLex 0)]
    simp [parityBlocks]
  | succ n ih =>
    have hpos : 0 < 2 ^ n := by positivity
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    let S : Finset (Fin (2 ^ (n + 1) - 1)) :=
      Finset.univ.filter (fun i : Fin (2 ^ (n + 1) - 1) =>
        parityLex (n + 1) (finToBitString (n := n + 1) ⟨i.1, by omega⟩) ≠
          parityLex (n + 1) (finToBitString (n := n + 1) ⟨i.1 + 1, by omega⟩))
    let T : Finset (Fin (2 ^ n - 1)) :=
      Finset.univ.filter (fun i : Fin (2 ^ n - 1) =>
        parityLex n (finToBitString (n := n) ⟨i.1, by omega⟩) ≠
          parityLex n (finToBitString (n := n) ⟨i.1 + 1, by omega⟩))
    have hS_eq : numBlocks (parityLex (n + 1)) = 1 + S.card := by
      rw [numBlocks_eq_of_orderIso (lexBitStringOrderIso (n + 1)) (parityLex (n + 1))]
      congr 1
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      rfl
    have hT_eq : numBlocks (parityLex n) = 1 + T.card := by
      rw [numBlocks_eq_of_orderIso (lexBitStringOrderIso n) (parityLex n)]
      congr 1
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
      rfl
    let S1 := S.filter (fun i : Fin (2 ^ (n + 1) - 1) => i.1 < 2 ^ n - 1)
    let S2 := S.filter (fun i : Fin (2 ^ (n + 1) - 1) => i.1 = 2 ^ n - 1)
    let S3 := S.filter (fun i : Fin (2 ^ (n + 1) - 1) => 2 ^ n ≤ i.1)
    have hS_union : S = S1 ∪ S2 ∪ S3 := by
      ext i
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i.1 (2 ^ n - 1) with h | h | h
        · exact Or.inl (Or.inl ⟨hi, h⟩)
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, by omega⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S1, S2, Finset.mem_filter] at hi1 hi2
      omega
    have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]
      intro i hi12 hi3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hi12 hi3
      rcases hi12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hcard_split : S.card = S1.card + S2.card + S3.card := by
      rw [hS_union, Finset.card_union_of_disjoint hdisj123,
        Finset.card_union_of_disjoint hdisj12]
    have hS1 : S1.card = T.card := by
      symm
      refine Finset.card_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, i.2⟩
        rw [parityLex_finToBitString_lt i.1 (by omega) (by omega),
          parityLex_finToBitString_lt (i.1 + 1) (by omega) (by omega)]
        exact hi
      · intro i _ j _ hij
        exact Fin.ext (Fin.mk.inj hij)
      · intro j hj
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.1, hj.2⟩, ?_, Fin.ext rfl⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hj.1
        rwa [parityLex_finToBitString_lt j.1 (by omega) (by omega),
          parityLex_finToBitString_lt (j.1 + 1) (by omega) (by omega)] at h1
    have hS3 : S3.card = T.card := by
      symm
      refine Finset.card_bij (fun i _ => ⟨2 ^ n + i.1, by have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [S3, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by omega⟩
        rw [parityLex_finToBitString_ge (2 ^ n + i.1) (by omega) (by omega),
          parityLex_finToBitString_ge (2 ^ n + i.1 + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel_left]
        have hsub : 2 ^ n + i.1 + 1 - 2 ^ n = i.1 + 1 := by omega
        simp only [hsub, ne_eq, Bool.not_inj_iff]
        exact hi
      · intro i _ j _ hij
        exact Fin.ext (by have := Fin.mk.inj hij; omega)
      · intro j hj
        simp only [S3, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj2 : j.1 - 2 ^ n < 2 ^ n - 1 := by omega
        refine ⟨⟨j.1 - 2 ^ n, hj2⟩, ?_, Fin.ext (by simp; omega)⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hge0 : 2 ^ n ≤ j.1 := hj.2
        have h1 := hj.1
        rw [parityLex_finToBitString_ge j.1 hge0 (by omega),
          parityLex_finToBitString_ge (j.1 + 1) (by omega) (by omega)] at h1
        have hsub : j.1 + 1 - 2 ^ n = j.1 - 2 ^ n + 1 := by omega
        simp only [hsub, ne_eq, Bool.not_inj_iff] at h1
        exact h1
    have hS2 : S2.card = if (n + 1) % 2 = 0 then 0 else 1 := by
      let m0 : Fin (2 ^ (n + 1) - 1) := ⟨2 ^ n - 1, by omega⟩
      have hm0 : ∀ i : Fin (2 ^ (n + 1) - 1), i.1 = 2 ^ n - 1 ↔ i = m0 := fun i =>
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hmid : m0 ∈ S ↔ (n + 1) % 2 ≠ 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, m0]
        have hsucc : 2 ^ n - 1 + 1 = 2 ^ n := by omega
        rw [parityLex_finToBitString_lt (2 ^ n - 1) (by omega) (by omega),
          parityLex_finToBitString_pred n]
        have hge := parityLex_finToBitString_ge (2 ^ n) (le_refl _) (by omega)
        simp only [Nat.sub_self] at hge
        have h_rhs : parityLex (n + 1)
            (finToBitString (n := n + 1) ⟨2 ^ n - 1 + 1, by omega⟩) = true := by
          have hfin : (⟨2 ^ n - 1 + 1, by omega⟩ : Fin (2 ^ (n + 1))) = ⟨2 ^ n, by omega⟩ :=
            Fin.ext hsucc
          rw [hfin, hge, parityLex_finToBitString_zero n]
          rfl
        rw [h_rhs]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]
      by_cases hmod : (n + 1) % 2 = 0
      · simp only [hmod, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [S2, Finset.mem_filter] at hi
        rw [hm0] at hi
        rw [hi.2] at hi
        exact (hmid.mp hi.1) hmod
      · simp only [hmod, ↓reduceIte]
        have hS2_eq : S2 = {m0} := by
          ext i
          simp only [S2, Finset.mem_filter, Finset.mem_singleton, hm0]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmid.mpr hmod, h⟩⟩
        rw [hS2_eq, Finset.card_singleton]
    rw [hS_eq, hcard_split, hS1, hS3, hS2]
    rw [hT_eq] at ih
    simp only [parityBlocks, ← ih]
    split_ifs <;> omega

/-- Closed-form identity `3 · parityBlocks n = 2 ^ (n + 1) + (if n % 2 = 0 then 1 else 2)`. -/
theorem three_mul_parityBlocks (n : ℕ) :
    3 * parityBlocks n = 2 ^ (n + 1) + if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp [parityBlocks]
  | succ n ih =>
    by_cases h : (n + 1) % 2 = 0
    · have hn : n % 2 ≠ 0 := by omega
      simp only [parityBlocks, h, hn, ↓reduceIte] at ih ⊢
      rw [pow_succ']
      omega
    · have hn : n % 2 = 0 := by omega
      simp only [parityBlocks, h, hn, ↓reduceIte] at ih ⊢
      rw [pow_succ']
      omega

/-- For `n ≥ 1`, `parityBlocks n > 2 ^ (n - 1)`. -/
theorem two_pow_pred_lt_parityBlocks {n : ℕ} (hn : 0 < n) :
    2 ^ (n - 1) < parityBlocks n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    have h := three_mul_parityBlocks (k + 1)
    have hpow : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    rw [hpow] at h
    simp only [Nat.add_sub_cancel]
    split_ifs at h <;> omega

/-- For `n ≥ 1`, the rational communication matrix of `parityXor n` has rank `2`. -/
theorem rank_communicationMatrix_parityXor {n : ℕ} (hn : 0 < n) :
    (communicationMatrix ℚ (parityXor n)).rank = 2 := by
  let z0 : LexBitString n := allZeros n
  let z1 : LexBitString n := toLex (fun i : Fin n => decide (i = ⟨0, hn⟩))
  have hz0 : parityLex n z0 = false := by
    rw [parityLex_eq_decide]
    simp [z0, allZeros]
  have hz1 : parityLex n z1 = true := by
    rw [parityLex_eq_decide]
    have hfilt : Finset.univ.filter (fun i : Fin n => ofLex z1 i = true) = {⟨0, hn⟩} := by
      ext i
      simp [z1]
    rw [hfilt, Finset.card_singleton]
    rfl
  let u0 : LexBitString n → ℚ := fun x => if parityLex n x then 0 else 1
  let u1 : LexBitString n → ℚ := fun x => if parityLex n x then 1 else 0
  let M := communicationMatrix ℚ (parityXor n)
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℚ (Set.range ![u0, u1]) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hdecomp : M.mulVecLin v = (M.mulVec v z0) • u0 + (M.mulVec v z1) • u1 := by
        ext x
        simp only [Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        cases hx : parityLex n x
        · simp only [u0, u1, hx, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
          simp only [Matrix.mulVec, dotProduct, M, communicationMatrix, Matrix.of_apply,
            parityXor, hx, hz0]
        · simp only [u0, u1, hx, ↓reduceIte, mul_zero, mul_one, zero_add]
          simp only [Matrix.mulVec, dotProduct, M, communicationMatrix, Matrix.of_apply,
            parityXor, hx, hz1]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨Pi.single z1 1, ?_⟩
        ext x
        simp [M, Matrix.mulVec, dotProduct, Pi.single_apply, communicationMatrix,
          parityXor, hz1, u0]
      · refine ⟨Pi.single z0 1, ?_⟩
        ext x
        simp [M, Matrix.mulVec, dotProduct, Pi.single_apply, communicationMatrix,
          parityXor, hz0, u1]
        cases parityLex n x <;> simp
  have hli : LinearIndependent ℚ ![u0, u1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_fun hc z0
    have h1 := congr_fun hc z1
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Pi.add_apply, Pi.zero_apply] at h0 h1
    fin_cases i
    · simpa [u0, u1, hz0] using h0
    · simpa [u0, u1, hz1] using h1
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- For `n ≥ 1`, classical deterministic communication complexity of `parityXor n` is `2`. -/
theorem ecomplexityFun_parityXor {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun (parityXor n) = 2 := by
  apply le_antisymm
  · refine Protocol.ecomplexityFun_le_depth
      (p := Protocol.alice (parityLex n)
        (Protocol.bob (parityLex n) (.output false) (.output true))
        (Protocol.bob (parityLex n) (.output true) (.output false))) ?_
    funext x y
    simp only [Protocol.run_alice, Protocol.run_bob, Protocol.run_output, parityXor]
    cases parityLex n x <;> cases parityLex n y <;> rfl
  · rw [Protocol.le_ecomplexityFun_iff]
    intro p hp
    have hzero : parityXor n (allZeros n) (allZeros n) = false := by
      have h0 : parityLex n (allZeros n) = false := by
        rw [parityLex_eq_decide]
        simp [allZeros]
      simp [parityXor, h0]
    have hlt := Protocol.rank_communicationMatrix_lt_two_pow (R := ℚ) hp
      ⟨allZeros n, allZeros n, hzero⟩
    rw [rank_communicationMatrix_parityXor hn] at hlt
    have hd : 2 ≤ p.depth := by
      by_contra h
      have hle : p.depth ≤ 1 := by omega
      have hpow : 2 ^ p.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle
      omega
    exact Nat.cast_le.mpr hd

/-- The geometric tiling number of `parityXor n` equals `parityBlocks n ^ 2`, which exceeds
`2 ^ (2 * n - 2)` for `n ≥ 1`. -/
theorem geomTilingNumber_parityXor (n : ℕ) :
    geomTilingNumber (parityXor n) = parityBlocks n ^ 2 ∧
      (0 < n → 2 ^ (2 * n - 2) < geomTilingNumber (parityXor n)) := by
  have hchi : geomTilingNumber (parityXor n) = parityBlocks n ^ 2 := by
    change geomTilingNumber (fun x y => xor (parityLex n x) (parityLex n y)) = parityBlocks n ^ 2
    rw [geomTilingNumber_xor_eq, numBlocks_parityLex, sq]
  refine ⟨hchi, fun hn => ?_⟩
  rw [hchi]
  have hlt : 2 ^ (n - 1) < parityBlocks n := two_pow_pred_lt_parityBlocks hn
  have h1 : 2 * n - 2 = (n - 1) * 2 := by omega
  rw [h1, pow_mul]
  exact Nat.pow_lt_pow_left hlt (by decide)

/-- For `n ≥ 1`, comparison communication complexity of `parityXor n` satisfies
`2 * n - 1 ≤ C^comp(parityXor n) ≤ 2 * n`. -/
theorem comparison_complexity_parityXor_bounds {n : ℕ} (hn : 0 < n) :
    2 * n - 1 ≤ ComparisonProtocol.complexity (parityXor n) ∧
      ComparisonProtocol.complexity (parityXor n) ≤ 2 * n := by
  constructor
  · have h1 : 2 ^ (2 * n - 2) < geomTilingNumber (parityXor n) :=
      (geomTilingNumber_parityXor n).2 hn
    have h2 : 2 * n - 2 < Nat.clog 2 (geomTilingNumber (parityXor n)) := by
      by_contra h
      push Not at h
      rw [Nat.clog_le_iff_le_pow (by decide)] at h
      omega
    have h3 := clog_geomTilingNumber_le_complexity (parityXor n)
    omega
  · have h := complexity_le_clog_card_add (parityXor n)
    rw [card_lexBitString, Nat.clog_pow _ _ (by decide)] at h
    omega

/-- **Communication complexity separation**: for every `n ≥ 1`, `parityXor n` has classical
deterministic communication complexity `2` and rational matrix rank `2`, whereas its geometric
tiling number exceeds `2 ^ (2 * n - 2)` and its comparison communication complexity is at least
`2 * n - 1` (and at most `2 * n`). -/
theorem parityXor_communication_separation {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun (parityXor n) = 2 ∧
      (communicationMatrix ℚ (parityXor n)).rank = 2 ∧
      2 ^ (2 * n - 2) < geomTilingNumber (parityXor n) ∧
      2 * n - 1 ≤ ComparisonProtocol.complexity (parityXor n) ∧
      ComparisonProtocol.complexity (parityXor n) ≤ 2 * n :=
  ⟨ecomplexityFun_parityXor hn, rank_communicationMatrix_parityXor hn,
    (geomTilingNumber_parityXor n).2 hn,
    (comparison_complexity_parityXor_bounds hn).1,
    (comparison_complexity_parityXor_bounds hn).2⟩

end CslibFrontier.Computability.Complexity.ComparisonSeparations
