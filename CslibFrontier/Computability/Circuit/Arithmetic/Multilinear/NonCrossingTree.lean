/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Non-crossing matchings and logarithmic-height balanced split trees

This module formalizes non-crossing perfect matchings on `{0, ..., 2m - 1}`, canonical 0-hole and
1-hole intervals (`Region`), binary region splits (`ValidSplit`), and logarithmic-height balanced
split trees (`SplitTree`).

## Main definitions

* `Cslib.Circuits.Arithmetic.Region`: canonical 0-hole intervals `[i, j)` and 1-hole intervals
  `[i, a) ∪ [b, j)` inside `Fin (2 * m)`.
* `Cslib.Circuits.Arithmetic.ValidSplit`: valid binary decompositions of a region into two disjoint
  subregions of size at least `2`.
* `Cslib.Circuits.Arithmetic.IsNonCrossingMatching`: fixed-point-free non-crossing involutions on a
  finite subset of `Fin (2 * m)`.
* `Cslib.Circuits.Arithmetic.splitLevels`, `Cslib.Circuits.Arithmetic.depthLevels`: logarithmic
  depth bounds for `(1/3, 2/3)` balanced splitting.
* `Cslib.Circuits.Arithmetic.SplitTree`: rooted binary split trees of a prescribed height realizing
  a non-crossing matching on a region.

## Main results

* `Cslib.Circuits.Arithmetic.exists_dyck_nonCrossingMatching`: every balanced bipartition `(Y, Z)`
  of `Fin (2 * m)` admits a non-crossing perfect matching pairing `Y` with `Z`.
* `Cslib.Circuits.Arithmetic.splitLevels_le_two_mul_log`: `splitLevels L ≤ 2 * Nat.log 2 L`.
* `Cslib.Circuits.Arithmetic.exists_splitTree_fullRegion`: every non-crossing perfect matching on
  `Fin (2 * m)` (`m ≥ 1`) admits a balanced split tree of height `depthLevels m = O(log m)`.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open Finset

/-! ### Canonical 0-hole and 1-hole regions -/

section Regions

/-- A canonical nonempty 0-hole or 1-hole region inside `Fin (2 * m)`.
- A *0-hole* region satisfies `i < j ∧ a = j ∧ b = j` and represents the interval `[i, j)`.
- A *1-hole* region satisfies `i < a ∧ a < b ∧ b < j` and represents `[i, a) ∪ [b, j)`. -/
structure Region (m : ℕ) where
  /-- Left outer endpoint. -/
  i : ℕ
  /-- Left inner endpoint (equal to `j` for 0-hole regions). -/
  a : ℕ
  /-- Right inner endpoint (equal to `j` for 0-hole regions). -/
  b : ℕ
  /-- Right outer endpoint. -/
  j : ℕ
  /-- Upper bound `j ≤ 2 * m`. -/
  hj : j ≤ 2 * m
  /-- Canonical 0-hole or 1-hole invariant. -/
  hcanon : (i < j ∧ a = j ∧ b = j) ∨ (i < a ∧ a < b ∧ b < j)
  deriving DecidableEq

namespace Region

variable {m : ℕ}

/-- The cardinality of a region: `(a - i) + (j - b)`. -/
def size (R : Region m) : ℕ :=
  (R.a - R.i) + (R.j - R.b)

/-- The finite subset of `Fin (2 * m)` represented by a region. -/
def regionSet (R : Region m) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun x => (R.i ≤ x.1 ∧ x.1 < R.a) ∨ (R.b ≤ x.1 ∧ x.1 < R.j)

theorem hi_le_a (R : Region m) : R.i ≤ R.a := by
  rcases R.hcanon with ⟨h1, ha, _⟩ | ⟨h1, _, _⟩ <;> omega

theorem ha_le_b (R : Region m) : R.a ≤ R.b := by
  rcases R.hcanon with ⟨_, ha, hb⟩ | ⟨_, h2, _⟩ <;> omega

theorem hb_le_j (R : Region m) : R.b ≤ R.j := by
  rcases R.hcanon with ⟨_, _, hb⟩ | ⟨_, _, h3⟩ <;> omega

theorem hi_lt_j (R : Region m) : R.i < R.j := by
  rcases R.hcanon with ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩ <;> omega

theorem size_pos (R : Region m) : 0 < R.size := by
  unfold size
  rcases R.hcanon with ⟨h1, ha, hb⟩ | ⟨h1, _, h3⟩ <;> omega

theorem size_eq_of_zeroHole {R : Region m} (h : R.a = R.j) : R.size = R.j - R.i := by
  unfold size
  have hbj := R.hb_le_j
  have hab := R.ha_le_b
  omega

theorem mem_regionSet_iff (R : Region m) (x : Fin (2 * m)) :
    x ∈ R.regionSet ↔ (R.i ≤ x.1 ∧ x.1 < R.a) ∨ (R.b ≤ x.1 ∧ x.1 < R.j) := by
  simp [regionSet]

theorem mem_regionSet_of_zeroHole {R : Region m} (h : R.a = R.j) (x : Fin (2 * m)) :
    x ∈ R.regionSet ↔ R.i ≤ x.1 ∧ x.1 < R.j := by
  have hab := R.ha_le_b
  have hbj := R.hb_le_j
  rw [mem_regionSet_iff, h]
  omega

/-- Auxiliary bijection identifying `Finset.Ico p q` with its image in `Fin (2 * m)`. -/
private theorem card_filter_Ico (p q : ℕ) (hq : q ≤ 2 * m) :
    (Finset.univ.filter fun x : Fin (2 * m) => p ≤ x.1 ∧ x.1 < q).card = q - p := by
  have himg : (Finset.univ.filter fun x : Fin (2 * m) => p ≤ x.1 ∧ x.1 < q).image Fin.val =
      Finset.Ico p q := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- The cardinality of `R.regionSet` equals `R.size`. -/
@[simp] theorem card_regionSet (R : Region m) : R.regionSet.card = R.size := by
  have ha : R.a ≤ 2 * m := R.ha_le_b.trans (R.hb_le_j.trans R.hj)
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin (2 * m) => R.i ≤ x.1 ∧ x.1 < R.a)
      (Finset.univ.filter fun x : Fin (2 * m) => R.b ≤ x.1 ∧ x.1 < R.j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    have hab := R.ha_le_b
    omega
  have hunion : R.regionSet =
      (Finset.univ.filter fun x : Fin (2 * m) => R.i ≤ x.1 ∧ x.1 < R.a) ∪
      (Finset.univ.filter fun x : Fin (2 * m) => R.b ≤ x.1 ∧ x.1 < R.j) := by
    ext x
    simp [regionSet]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_filter_Ico _ _ ha,
    card_filter_Ico _ _ R.hj, size]

theorem regionSet_nonempty (R : Region m) : R.regionSet.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := R.card_regionSet
  rw [h, Finset.card_empty] at this
  have := R.size_pos
  omega

/-- Every region has `R.i < 2 * m`. -/
theorem hi_lt_two_mul (R : Region m) : R.i < 2 * m := by
  have := R.hi_lt_j
  have := R.hj
  omega

/-- Every region has `R.j - 1 < 2 * m`. -/
theorem hj_sub_one_lt_two_mul (R : Region m) : R.j - 1 < 2 * m := by
  have := R.hi_lt_j
  have := R.hj
  omega

/-- The leftmost element of a region. -/
def minElem (R : Region m) : Fin (2 * m) :=
  ⟨R.i, R.hi_lt_two_mul⟩

/-- The rightmost element of a region. -/
def maxElem (R : Region m) : Fin (2 * m) :=
  ⟨R.j - 1, R.hj_sub_one_lt_two_mul⟩

theorem minElem_mem (R : Region m) : R.minElem ∈ R.regionSet := by
  rw [mem_regionSet_iff]
  rcases R.hcanon with ⟨h1, ha, _⟩ | ⟨h1, _, _⟩
  · exact Or.inl ⟨le_rfl, by simp [minElem]; omega⟩
  · exact Or.inl ⟨le_rfl, h1⟩

theorem maxElem_mem (R : Region m) : R.maxElem ∈ R.regionSet := by
  rw [mem_regionSet_iff]
  rcases R.hcanon with ⟨h1, ha, _⟩ | ⟨_, _, h3⟩
  · exact Or.inl ⟨by simp [maxElem]; omega, by simp [maxElem]; omega⟩
  · exact Or.inr ⟨by simp [maxElem]; omega, by simp [maxElem]; omega⟩

/-- For a region of size `2`, `minElem < maxElem` and `regionSet = {minElem, maxElem}`. -/
theorem size_two_spec {R : Region m} (hsz : R.size = 2) :
    R.minElem.1 < R.maxElem.1 ∧ R.regionSet = {R.minElem, R.maxElem} := by
  have hlt : R.minElem.1 < R.maxElem.1 := by
    simp only [minElem, maxElem]
    unfold size at hsz
    rcases R.hcanon with ⟨h1, ha, hb⟩ | ⟨h1, h2, h3⟩ <;> omega
  refine ⟨hlt, ?_⟩
  ext x
  simp only [mem_regionSet_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    minElem, maxElem]
  unfold size at hsz
  rcases R.hcanon with ⟨h1, ha, hb⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Canonical constructor normalizing any nonempty union `[p, q) ∪ [r, s)` (`p ≤ q ≤ r ≤ s ≤ 2m`)
into a `Region m`. -/
def mkRegion (m : ℕ) (p q r s : ℕ) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 2 * m) (hpos : 0 < (q - p) + (s - r)) : Region m :=
  if h1 : p = q then
    ⟨r, s, s, s, hs, Or.inl ⟨by omega, rfl, rfl⟩⟩
  else if h2 : r = s then
    ⟨p, q, q, q, by omega, Or.inl ⟨by omega, rfl, rfl⟩⟩
  else if h3 : q = r then
    ⟨p, s, s, s, hs, Or.inl ⟨by omega, rfl, rfl⟩⟩
  else
    ⟨p, q, r, s, hs, Or.inr ⟨by omega, by omega, by omega⟩⟩

@[simp] theorem mem_regionSet_mkRegion {p q r s : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 2 * m) (hpos : 0 < (q - p) + (s - r)) (x : Fin (2 * m)) :
    x ∈ (mkRegion m p q r s hpq hqr hrs hs hpos).regionSet ↔
      (p ≤ x.1 ∧ x.1 < q) ∨ (r ≤ x.1 ∧ x.1 < s) := by
  unfold mkRegion
  split_ifs with h1 h2 h3
  · simp only [mem_regionSet_iff]; omega
  · simp only [mem_regionSet_iff]; omega
  · simp only [mem_regionSet_iff]; omega
  · simp only [mem_regionSet_iff]

theorem size_mkRegion {p q r s : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 2 * m) (hpos : 0 < (q - p) + (s - r)) :
    (mkRegion m p q r s hpq hqr hrs hs hpos).size = (q - p) + (s - r) := by
  unfold mkRegion size
  split_ifs <;> dsimp only <;> omega

theorem mkRegion_eq_of_strict {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs : s ≤ 2 * m) :
    mkRegion m p q r s (le_of_lt hpq) (le_of_lt hqr) (le_of_lt hrs) hs (by omega) =
      ⟨p, q, r, s, hs, Or.inr ⟨hpq, hqr, hrs⟩⟩ := by
  unfold mkRegion
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

theorem mkRegion_a_eq_j_of_eq {p q r s : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 2 * m) (hpos : 0 < (q - p) + (s - r)) (h : p = q ∨ r = s ∨ q = r) :
    (mkRegion m p q r s hpq hqr hrs hs hpos).a = (mkRegion m p q r s hpq hqr hrs hs hpos).j := by
  unfold mkRegion
  split_ifs <;> first | rfl | omega

/-- The full interval `[0, 2 * m)` for `m ≥ 1`. -/
def fullRegion (m : ℕ) (hm : 1 ≤ m) : Region m :=
  ⟨0, 2 * m, 2 * m, 2 * m, le_rfl, Or.inl ⟨by omega, rfl, rfl⟩⟩

@[simp] theorem regionSet_fullRegion (m : ℕ) (hm : 1 ≤ m) :
    (fullRegion m hm).regionSet = Finset.univ := by
  ext x
  simp [fullRegion, mem_regionSet_iff, x.2]

@[simp] theorem size_fullRegion (m : ℕ) (hm : 1 ≤ m) :
    (fullRegion m hm).size = 2 * m := by
  simp [fullRegion, size]

/-- Map a region injectively into 4-tuples in `Fin (2 * m + 1)`. -/
def toTuple (R : Region m) :
    Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨R.i, by have := R.hi_lt_two_mul; omega⟩,
   ⟨R.a, by have := R.ha_le_b; have := R.hb_le_j; have := R.hj; omega⟩,
   ⟨R.b, by have := R.hb_le_j; have := R.hj; omega⟩,
   ⟨R.j, by have := R.hj; omega⟩)

theorem toTuple_injective : Function.Injective (toTuple (m := m)) := by
  rintro ⟨i₁, a₁, b₁, j₁, _, _⟩ ⟨i₂, a₂, b₂, j₂, _, _⟩ h
  simp only [toTuple, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical `Fintype` instance on `Region m` via its canonical 4-tuple of endpoints. -/
noncomputable instance instFintype (m : ℕ) : Fintype (Region m) :=
  Fintype.ofInjective (toTuple (m := m)) toTuple_injective

/-- There are at most `(2 * m + 1) ^ 4` regions on `Fin (2 * m)`. -/
theorem card_le (m : ℕ) : Fintype.card (Region m) ≤ (2 * m + 1) ^ 4 := by
  have h := Fintype.card_le_of_injective (toTuple (m := m)) toTuple_injective
  simpa [Fintype.card_prod, pow_succ, mul_assoc] using h

/-! ### Valid binary splits of regions -/

/-- Predicate specifying when a pair `(c, d)` defines a valid binary split of a region `R` into two
disjoint subregions each of size at least `2`.
- For a 0-hole region `[i, j)`: cuts out the inner 0-hole `[c, d)` and leaves `[i, c) ∪ [d, j)`.
- For a 1-hole region `[i, a) ∪ [b, j)`: separates outer `[i, c) ∪ [d, j)` from inner
  `[c, a) ∪ [b, d)`. -/
def IsValidSplit (R : Region m) (c d : Fin (2 * m + 1)) : Prop :=
  if R.a = R.j then
    R.i ≤ c.1 ∧ c.1 < d.1 ∧ d.1 ≤ R.j ∧ 2 ≤ d.1 - c.1 ∧ 2 ≤ (R.j - R.i) - (d.1 - c.1)
  else
    R.i ≤ c.1 ∧ c.1 ≤ R.a ∧ R.b ≤ d.1 ∧ d.1 ≤ R.j ∧
      2 ≤ (c.1 - R.i) + (R.j - d.1) ∧ 2 ≤ (R.a - c.1) + (d.1 - R.b)

instance instDecidableIsValidSplit (R : Region m) (c d : Fin (2 * m + 1)) :
    Decidable (R.IsValidSplit c d) := by
  unfold IsValidSplit
  infer_instance

end Region

/-- A valid binary split of a region `R : Region m`. -/
abbrev ValidSplit (m : ℕ) (R : Region m) :=
  {p : Fin (2 * m + 1) × Fin (2 * m + 1) // R.IsValidSplit p.1 p.2}

namespace ValidSplit

variable {m : ℕ} {R : Region m}

/-- The first child region of a valid split. -/
def left (sp : ValidSplit m R) : Region m :=
  if h : R.a = R.j then
    have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    Region.mkRegion m sp.1.1.1 sp.1.2.1 sp.1.2.1 sp.1.2.1
      (by omega) le_rfl le_rfl (by have := R.hj; omega) (by omega)
  else
    have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    Region.mkRegion m R.i sp.1.1.1 sp.1.2.1 R.j
      hsp.1 (by have := R.ha_le_b; omega) hsp.2.2.2.1 R.hj (by omega)

/-- The second child region of a valid split. -/
def right (sp : ValidSplit m R) : Region m :=
  if h : R.a = R.j then
    have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    Region.mkRegion m R.i sp.1.1.1 sp.1.2.1 R.j
      hsp.1 (by omega) hsp.2.2.1 R.hj (by omega)
  else
    have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    Region.mkRegion m sp.1.1.1 R.a R.b sp.1.2.1
      hsp.2.1 R.ha_le_b hsp.2.2.1 (by have := R.hj; omega) (by omega)

theorem disjoint (sp : ValidSplit m R) : Disjoint sp.left.regionSet sp.right.regionSet := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  unfold left at hx1
  unfold right at hx2
  split_ifs at hx1 hx2 with h
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.mem_regionSet_mkRegion] at hx1 hx2
    omega
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.mem_regionSet_mkRegion] at hx1 hx2
    have hab := R.ha_le_b
    omega

theorem union_eq (sp : ValidSplit m R) : sp.left.regionSet ∪ sp.right.regionSet = R.regionSet := by
  ext x
  simp only [Finset.mem_union]
  unfold left right
  split_ifs with h
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.mem_regionSet_mkRegion, Region.mem_regionSet_mkRegion,
      Region.mem_regionSet_of_zeroHole h]
    omega
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.mem_regionSet_mkRegion, Region.mem_regionSet_mkRegion, Region.mem_regionSet_iff]
    have hab := R.ha_le_b
    omega

theorem left_subset (sp : ValidSplit m R) : sp.left.regionSet ⊆ R.regionSet := by
  rw [← sp.union_eq]
  exact Finset.subset_union_left

theorem right_subset (sp : ValidSplit m R) : sp.right.regionSet ⊆ R.regionSet := by
  rw [← sp.union_eq]
  exact Finset.subset_union_right

theorem size_add (sp : ValidSplit m R) : sp.left.size + sp.right.size = R.size := by
  rw [← Region.card_regionSet, ← Region.card_regionSet, ← Region.card_regionSet,
    ← Finset.card_union_of_disjoint sp.disjoint, sp.union_eq]

theorem two_le_left_size (sp : ValidSplit m R) : 2 ≤ sp.left.size := by
  unfold left
  split_ifs with h
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.size_mkRegion]
    omega
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.size_mkRegion]
    omega

theorem two_le_right_size (sp : ValidSplit m R) : 2 ≤ sp.right.size := by
  unfold right
  split_ifs with h
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 < sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ sp.1.2.1 - sp.1.1.1 ∧ 2 ≤ (R.j - R.i) - (sp.1.2.1 - sp.1.1.1) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.size_mkRegion]
    omega
  · have hsp : R.i ≤ sp.1.1.1 ∧ sp.1.1.1 ≤ R.a ∧ R.b ≤ sp.1.2.1 ∧ sp.1.2.1 ≤ R.j ∧
        2 ≤ (sp.1.1.1 - R.i) + (R.j - sp.1.2.1) ∧ 2 ≤ (R.a - sp.1.1.1) + (sp.1.2.1 - R.b) := by
      simpa [Region.IsValidSplit, h] using sp.2
    rw [Region.size_mkRegion]
    omega

/-- A region has at most `(2 * m + 1) ^ 2` valid splits. -/
theorem card_le (m : ℕ) (R : Region m) :
    Fintype.card (ValidSplit m R) ≤ (2 * m + 1) ^ 2 := by
  have h := Fintype.card_subtype_le (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) =>
    R.IsValidSplit p.1 p.2)
  simpa [Fintype.card_prod, sq] using h

end ValidSplit

end Regions

/-! ### Non-crossing matchings and the Dyck matching lemma -/

section NonCrossing

/-- A function `π : Fin (2 * m) → Fin (2 * m)` is a *non-crossing matching* on `S` when it is a
fixed-point-free involution preserving `S` such that no two arcs cross. -/
structure IsNonCrossingMatching {m : ℕ} (S : Finset (Fin (2 * m)))
    (π : Fin (2 * m) → Fin (2 * m)) : Prop where
  /-- `π` maps `S` into `S`. -/
  closed : ∀ x ∈ S, π x ∈ S
  /-- `π` is an involution on `S`. -/
  invol : ∀ x ∈ S, π (π x) = x
  /-- `π` has no fixed points in `S`. -/
  noFix : ∀ x ∈ S, π x ≠ x
  /-- No two arcs cross: if `x < y < π x` in `S`, then `x < π y < π x`. -/
  nonCrossing : ∀ x ∈ S, ∀ y ∈ S,
    x.1 < y.1 → y.1 < (π x).1 → x.1 < (π y).1 ∧ (π y).1 < (π x).1

/-- Restricting a non-crossing matching to any `π`-invariant subset yields a non-crossing
matching. -/
theorem IsNonCrossingMatching.restrict {m : ℕ} {S T : Finset (Fin (2 * m))}
    {π : Fin (2 * m) → Fin (2 * m)} (hM : IsNonCrossingMatching S π)
    (hTS : T ⊆ S) (hclosed : ∀ x ∈ T, π x ∈ T) : IsNonCrossingMatching T π where
  closed := hclosed
  invol := fun x hx => hM.invol x (hTS hx)
  noFix := fun x hx => hM.noFix x (hTS hx)
  nonCrossing := fun x hx y hy => hM.nonCrossing x (hTS hx) y (hTS hy)

/-- Any set admitting a non-crossing matching has even cardinality (twice the number of left
endpoints of arcs). -/
theorem IsNonCrossingMatching.card_eq_two_mul_leftArcs {m : ℕ} {S : Finset (Fin (2 * m))}
    {π : Fin (2 * m) → Fin (2 * m)} (hM : IsNonCrossingMatching S π) :
    S.card = 2 * (S.filter fun x => x.1 < (π x).1).card := by
  let L := S.filter fun x => x.1 < (π x).1
  let R := S.filter fun x => (π x).1 < x.1
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [L, R, Finset.mem_filter] at hx1 hx2
    omega
  have hunion : S = L ∪ R := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hne : x.1 ≠ (π x).1 := fun h => hM.noFix x hx (Fin.ext h).symm
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hcard : L.card = R.card := by
    refine Finset.card_bij (fun x _ => π x) ?_ ?_ ?_
    · intro x hx
      simp only [L, R, Finset.mem_filter] at hx ⊢
      exact ⟨hM.closed x hx.1, by rw [hM.invol x hx.1]; exact hx.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [L, Finset.mem_filter] at hx₁ hx₂
      have := congrArg π heq
      rwa [hM.invol x₁ hx₁.1, hM.invol x₂ hx₂.1] at this
    · intro y hy
      simp only [L, R, Finset.mem_filter] at hy ⊢
      exact ⟨π y, ⟨hM.closed y hy.1, by rw [hM.invol y hy.1]; exact hy.2⟩, hM.invol y hy.1⟩
  change S.card = 2 * L.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard]
  omega

/-- Every nonempty set admitting a non-crossing matching has cardinality at least `2`. -/
theorem IsNonCrossingMatching.two_le_card {m : ℕ} {S : Finset (Fin (2 * m))}
    {π : Fin (2 * m) → Fin (2 * m)} (hM : IsNonCrossingMatching S π) (hne : S.Nonempty) :
    2 ≤ S.card := by
  have heven := hM.card_eq_two_mul_leftArcs
  have hpos := hne.card_pos
  omega

/-- Every set admitting a non-crossing matching has even cardinality. -/
theorem IsNonCrossingMatching.even_card {m : ℕ} {S : Finset (Fin (2 * m))}
    {π : Fin (2 * m) → Fin (2 * m)} (hM : IsNonCrossingMatching S π) : Even S.card := by
  have heven := hM.card_eq_two_mul_leftArcs
  exact ⟨(S.filter fun x => x.1 < (π x).1).card, by omega⟩

/-- Helper sign function for the Dyck matching induction. -/
private def boolSign (P : ℕ → Bool) (k : ℕ) : ℤ :=
  if P k then 1 else -1

private theorem boolSign_eq_neg_iff (P : ℕ → Bool) (a b : ℕ) :
    boolSign P a = -boolSign P b ↔ P a = !P b := by
  unfold boolSign
  cases P a <;> cases P b <;> decide

/-- Discrete intermediate value lemma: if a `±1`-step prefix sum never hits `0` on `(i, j)`, then
its sign stays constant on `[i + 1, j - 1]`. -/
private theorem prefix_pos_of_ne_zero (P : ℕ → Bool) {i j : ℕ} (_hij : i + 2 ≤ j)
    (hno : ∀ k, i < k → k < j → ∑ t ∈ Finset.Ico i k, boolSign P t ≠ 0)
    (hfirst : 0 < ∑ t ∈ Finset.Ico i (i + 1), boolSign P t) :
    ∀ k, i < k → k < j → 0 < ∑ t ∈ Finset.Ico i k, boolSign P t := by
  intro k hk1 hk2
  have hk1' : i + 1 ≤ k := hk1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1'
  clear hk1'
  induction d with
  | zero => exact hfirst
  | succ d ih =>
    have hprev : 0 < ∑ t ∈ Finset.Ico i (i + 1 + d), boolSign P t := ih (by omega) (by omega)
    have hstep : ∑ t ∈ Finset.Ico i (i + 1 + (d + 1)), boolSign P t =
        (∑ t ∈ Finset.Ico i (i + 1 + d), boolSign P t) + boolSign P (i + 1 + d) := by
      have hsub : Finset.Ico i (i + 1 + (d + 1)) =
          insert (i + 1 + d) (Finset.Ico i (i + 1 + d)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
    have hne : ∑ t ∈ Finset.Ico i (i + 1 + (d + 1)), boolSign P t ≠ 0 :=
      hno (i + 1 + (d + 1)) (by omega) hk2
    have hsign : boolSign P (i + 1 + d) = 1 ∨ boolSign P (i + 1 + d) = -1 := by
      unfold boolSign; cases P (i + 1 + d) <;> simp
    omega

private theorem prefix_neg_of_ne_zero (P : ℕ → Bool) {i j : ℕ} (_hij : i + 2 ≤ j)
    (hno : ∀ k, i < k → k < j → ∑ t ∈ Finset.Ico i k, boolSign P t ≠ 0)
    (hfirst : ∑ t ∈ Finset.Ico i (i + 1), boolSign P t < 0) :
    ∀ k, i < k → k < j → ∑ t ∈ Finset.Ico i k, boolSign P t < 0 := by
  intro k hk1 hk2
  have hk1' : i + 1 ≤ k := hk1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1'
  clear hk1'
  induction d with
  | zero => exact hfirst
  | succ d ih =>
    have hprev : ∑ t ∈ Finset.Ico i (i + 1 + d), boolSign P t < 0 := ih (by omega) (by omega)
    have hstep : ∑ t ∈ Finset.Ico i (i + 1 + (d + 1)), boolSign P t =
        (∑ t ∈ Finset.Ico i (i + 1 + d), boolSign P t) + boolSign P (i + 1 + d) := by
      have hsub : Finset.Ico i (i + 1 + (d + 1)) =
          insert (i + 1 + d) (Finset.Ico i (i + 1 + d)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
    have hne : ∑ t ∈ Finset.Ico i (i + 1 + (d + 1)), boolSign P t ≠ 0 :=
      hno (i + 1 + (d + 1)) (by omega) hk2
    have hsign : boolSign P (i + 1 + d) = 1 ∨ boolSign P (i + 1 + d) = -1 := by
      unfold boolSign; cases P (i + 1 + d) <;> simp
    omega

/-- Dyck non-crossing matching on any balanced `ℕ`-interval `[i, j)`. -/
private theorem exists_dyck_matching_Ico (P : ℕ → Bool) :
    ∀ L i j : ℕ, j - i = L → i ≤ j →
      (∑ k ∈ Finset.Ico i j, boolSign P k = 0) →
      ∃ π : ℕ → ℕ,
        (∀ k, i ≤ k → k < j → i ≤ π k ∧ π k < j) ∧
        (∀ k, i ≤ k → k < j → π (π k) = k) ∧
        (∀ k, i ≤ k → k < j → P (π k) = !P k) ∧
        (∀ x y, i ≤ x → x < y → y < π x → π x < j → x < π y ∧ π y < π x) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro i j hL hij hsum
    by_cases h0 : L = 0
    · refine ⟨id, ?_, ?_, ?_, ?_⟩ <;> intro k <;> omega
    · -- Since the `±1` sum is `0`, `j - i ≥ 2`.
      have hge2 : i + 2 ≤ j := by
        by_contra hlt
        have hj1 : j = i + 1 := by omega
        subst hj1
        have hIco : Finset.Ico i (i + 1) = {i} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.sum_singleton] at hsum
        unfold boolSign at hsum
        by_cases hPi : P i <;> simp [hPi] at hsum
      by_cases hsplit : ∃ k, i < k ∧ k < j ∧ ∑ t ∈ Finset.Ico i k, boolSign P t = 0
      · rcases hsplit with ⟨k, hik, hkj, hsum1⟩
        have hsum2 : ∑ t ∈ Finset.Ico k j, boolSign P t = 0 := by
          have hunion : Finset.Ico i j = Finset.Ico i k ∪ Finset.Ico k j := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico i k) (Finset.Ico k j) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_Ico] at hx1 hx2; omega
          rw [hunion, Finset.sum_union hdisj, hsum1, zero_add] at hsum
          exact hsum
        obtain ⟨π₁, h1c, h1i, h1p, h1nc⟩ := ih (k - i) (by omega) i k rfl (by omega) hsum1
        obtain ⟨π₂, h2c, h2i, h2p, h2nc⟩ := ih (j - k) (by omega) k j rfl (by omega) hsum2
        let π : ℕ → ℕ := fun x => if x < k then π₁ x else π₂ x
        refine ⟨π, ?_, ?_, ?_, ?_⟩
        · intro x hx1 hx2
          dsimp only [π]
          split_ifs with hxk
          · have := h1c x hx1 hxk; omega
          · have := h2c x (by omega) hx2; omega
        · intro x hx1 hx2
          dsimp only [π]
          by_cases hxk : x < k
          · simp only [hxk, ↓reduceIte]
            have h1 := h1c x hx1 hxk
            simp only [h1.2, ↓reduceIte]
            exact h1i x hx1 hxk
          · simp only [hxk, ↓reduceIte]
            have h2 := h2c x (by omega) hx2
            have hnot : ¬ π₂ x < k := by omega
            simp only [hnot, ↓reduceIte]
            exact h2i x (by omega) hx2
        · intro x hx1 hx2
          dsimp only [π]
          split_ifs with hxk
          · exact h1p x hx1 hxk
          · exact h2p x (by omega) hx2
        · intro x y hx1 hxy hypx hpxj
          dsimp only [π] at hypx hpxj ⊢
          by_cases hxk : x < k
          · simp only [hxk, ↓reduceIte] at hypx hpxj ⊢
            have h1 := h1c x hx1 hxk
            have hyk : y < k := by omega
            simp only [hyk, ↓reduceIte]
            exact h1nc x y hx1 hxy hypx h1.2
          · simp only [hxk, ↓reduceIte] at hypx hpxj ⊢
            have hyk : ¬ y < k := by omega
            simp only [hyk, ↓reduceIte]
            exact h2nc x y (by omega) hxy hypx hpxj
      · push Not at hsplit
        have hIco_first : Finset.Ico i (i + 1) = {i} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        have hIco_last : Finset.Ico i j = insert (j - 1) (Finset.Ico i (j - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsum_last : (∑ t ∈ Finset.Ico i (j - 1), boolSign P t) + boolSign P (j - 1) = 0 := by
          rw [hIco_last, Finset.sum_insert (by simp), add_comm] at hsum
          exact hsum
        have hend : boolSign P (j - 1) = -boolSign P i ∧
            ∑ t ∈ Finset.Ico i (j - 1), boolSign P t = boolSign P i := by
          cases hPi : P i
          · have hfirst : ∑ t ∈ Finset.Ico i (i + 1), boolSign P t < 0 := by
              rw [hIco_first, Finset.sum_singleton]; simp [boolSign, hPi]
            have hneg := prefix_neg_of_ne_zero P hge2 hsplit hfirst (j - 1) (by omega) (by omega)
            have hsign : boolSign P (j - 1) = 1 ∨ boolSign P (j - 1) = -1 := by
              unfold boolSign; cases P (j - 1) <;> simp
            have hbi : boolSign P i = -1 := by simp [boolSign, hPi]
            omega
          · have hfirst : 0 < ∑ t ∈ Finset.Ico i (i + 1), boolSign P t := by
              rw [hIco_first, Finset.sum_singleton]; simp [boolSign, hPi]
            have hpos := prefix_pos_of_ne_zero P hge2 hsplit hfirst (j - 1) (by omega) (by omega)
            have hsign : boolSign P (j - 1) = 1 ∨ boolSign P (j - 1) = -1 := by
              unfold boolSign; cases P (j - 1) <;> simp
            have hbi : boolSign P i = 1 := by simp [boolSign, hPi]
            omega
        have hPflip : P (j - 1) = !P i := (boolSign_eq_neg_iff P (j - 1) i).mp hend.1
        have hPflip' : P i = !P (j - 1) := by rw [hPflip, Bool.not_not]
        have hinner_sum : ∑ t ∈ Finset.Ico (i + 1) (j - 1), boolSign P t = 0 := by
          have hunion : Finset.Ico i (j - 1) = insert i (Finset.Ico (i + 1) (j - 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have h1 := hend.2
          rw [hunion, Finset.sum_insert (by simp)] at h1
          omega
        obtain ⟨π₀, h0c, h0i, h0p, h0nc⟩ :=
          ih ((j - 1) - (i + 1)) (by omega) (i + 1) (j - 1) rfl (by omega) hinner_sum
        let π : ℕ → ℕ := fun x => if x = i then j - 1 else if x = j - 1 then i else π₀ x
        refine ⟨π, ?_, ?_, ?_, ?_⟩
        · intro x hx1 hx2
          dsimp only [π]
          split_ifs with h1 h2
          · omega
          · omega
          · have := h0c x (by omega) (by omega); omega
        · intro x hx1 hx2
          dsimp only [π]
          by_cases h1 : x = i
          · rw [h1]; simp [show j - 1 ≠ i by omega]
          · by_cases h2 : x = j - 1
            · rw [h2]; simp [show j - 1 ≠ i by omega]
            · have h0 := h0c x (by omega) (by omega)
              simp only [h1, h2, ↓reduceIte]
              have hne1 : π₀ x ≠ i := by omega
              have hne2 : π₀ x ≠ j - 1 := by omega
              simp [hne1, hne2, h0i x (by omega) (by omega)]
        · intro x hx1 hx2
          dsimp only [π]
          split_ifs with h1 h2
          · rw [h1]; exact hPflip
          · rw [h2]; exact hPflip'
          · exact h0p x (by omega) (by omega)
        · intro x y hx1 hxy hypx hpxj
          dsimp only [π] at hypx hpxj ⊢
          by_cases hx : x = i
          · rw [hx] at hxy hypx hpxj ⊢
            simp only [↓reduceIte] at hypx hpxj ⊢
            have hy1 : y ≠ i := by omega
            have hy2 : y ≠ j - 1 := by omega
            simp only [hy1, hy2, ↓reduceIte]
            have h0 := h0c y (by omega) (by omega)
            omega
          · have hx2 : x ≠ j - 1 := by omega
            simp only [hx, hx2, ↓reduceIte] at hypx hpxj ⊢
            have h0x := h0c x (by omega) (by omega)
            have hy1 : y ≠ i := by omega
            have hy2 : y ≠ j - 1 := by omega
            simp only [hy1, hy2, ↓reduceIte]
            exact h0nc x y (by omega) hxy hypx h0x.2

/-- **Dyck Non-Crossing Matching Lemma**: for every balanced bipartition `(Y, univ \ Y)` of
`Fin (2 * m)` (`Y.card = m`), there exists a non-crossing perfect matching `π` on `Fin (2 * m)`
pairing `Y` with `univ \ Y`. -/
theorem exists_dyck_nonCrossingMatching {m : ℕ} {Y : Finset (Fin (2 * m))} (hY : Y.card = m) :
    ∃ π : Fin (2 * m) → Fin (2 * m),
      IsNonCrossingMatching Finset.univ π ∧ ∀ x : Fin (2 * m), (x ∈ Y ↔ π x ∉ Y) := by
  let P : ℕ → Bool := fun k => if hk : k < 2 * m then decide (⟨k, hk⟩ ∈ Y) else false
  have hsum : ∑ k ∈ Finset.Ico 0 (2 * m), boolSign P k = 0 := by
    have hsplit : ∑ k ∈ Finset.Ico 0 (2 * m), boolSign P k =
        ∑ x : Fin (2 * m), (if x ∈ Y then (1 : ℤ) else -1) := by
      refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro x _; exact ⟨x.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, x.2⟩, rfl⟩
      · intro k hk
        have hlt : k < 2 * m := (Finset.mem_Ico.mp hk).2
        simp [boolSign, P, hlt]
    rw [hsplit]
    have hite : ∀ x : Fin (2 * m), (if x ∈ Y then (1 : ℤ) else -1) =
        (if x ∈ Y then (2 : ℤ) else 0) - 1 := fun x => by split_ifs <;> omega
    simp only [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_mem, Finset.univ_inter, Int.nsmul_eq_mul]
    omega
  obtain ⟨π₀, h0c, h0i, h0p, h0nc⟩ :=
    exists_dyck_matching_Ico P (2 * m) 0 (2 * m) (Nat.sub_zero _) (Nat.zero_le _) hsum
  let π : Fin (2 * m) → Fin (2 * m) := fun x => ⟨π₀ x.1, (h0c x.1 (Nat.zero_le _) x.2).2⟩
  have hflip : ∀ x : Fin (2 * m), (x ∈ Y ↔ π x ∉ Y) := by
    intro x
    have hp := h0p x.1 (Nat.zero_le _) x.2
    have hlt := (h0c x.1 (Nat.zero_le _) x.2).2
    simp only [P, x.2, hlt, ↓reduceDIte] at hp
    change x ∈ Y ↔ (⟨π₀ x.1, hlt⟩ : Fin (2 * m)) ∉ Y
    by_cases hx : x ∈ Y <;> by_cases hpx : (⟨π₀ x.1, hlt⟩ : Fin (2 * m)) ∈ Y <;>
      simp_all
  refine ⟨π, ?_, hflip⟩
  exact
    { closed := fun _ _ => Finset.mem_univ _
      invol := fun x _ => Fin.ext (h0i x.1 (Nat.zero_le _) x.2)
      noFix := fun x _ h => by
        have hf := hflip x
        rw [h] at hf
        exact iff_not_self hf
      nonCrossing := fun x _ y _ hxy hypx =>
        h0nc x.1 y.1 (Nat.zero_le _) hxy hypx (h0c x.1 (Nat.zero_le _) x.2).2 }

end NonCrossing

/-! ### Logarithmic split-level function and balanced split trees -/

section SplitTree

/-- Number of `(2/3)` shrinkage rounds to reduce a region of size `L` below `4`. -/
def splitLevels (L : ℕ) : ℕ :=
  if _ : L < 4 then 0 else splitLevels (2 * L / 3) + 1
termination_by L
decreasing_by omega

theorem splitLevels_of_lt_four {L : ℕ} (h : L < 4) : splitLevels L = 0 := by
  rw [splitLevels, dite_eq_left h]

theorem splitLevels_of_four_le {L : ℕ} (h : 4 ≤ L) :
    splitLevels L = splitLevels (2 * L / 3) + 1 := by
  rw [splitLevels, dite_eq_right (by omega)]

theorem splitLevels_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : splitLevels L₁ ≤ splitLevels L₂ := by
  induction L₂ using Nat.strong_induction_on generalizing L₁ with
  | _ L₂ ih =>
    by_cases h1 : L₁ < 4
    · rw [splitLevels_of_lt_four h1]; exact Nat.zero_le _
    · have h2 : 4 ≤ L₂ := by omega
      rw [splitLevels_of_four_le (by omega), splitLevels_of_four_le h2]
      exact Nat.add_le_add_right (ih (2 * L₂ / 3) (by omega) (by omega)) 1

/-- Two rounds of `(2/3)` shrinkage drop below `L / 2`, so `splitLevels L ≤ 2 * Nat.log 2 L`. -/
theorem splitLevels_le_two_mul_log (L : ℕ) : splitLevels L ≤ 2 * Nat.log 2 L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h4 : L < 4
    · rw [splitLevels_of_lt_four h4]; exact Nat.zero_le _
    · rw [splitLevels_of_four_le (by omega)]
      by_cases h4' : 2 * L / 3 < 4
      · rw [splitLevels_of_lt_four h4']
        have hlog : 2 ≤ Nat.log 2 L :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ L)
        omega
      · rw [splitLevels_of_four_le (by omega)]
        have hhalf : 2 * (2 * L / 3) / 3 ≤ L / 2 := by omega
        have hstep : splitLevels (2 * (2 * L / 3) / 3) ≤ splitLevels (L / 2) :=
          splitLevels_mono hhalf
        have hih : splitLevels (L / 2) ≤ 2 * Nat.log 2 (L / 2) := ih (L / 2) (by omega)
        have hlog : Nat.log 2 (L / 2) + 1 ≤ Nat.log 2 L := by
          rw [Nat.log_div_base 2 L]
          have hpos : 1 ≤ Nat.log 2 L :=
            Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ L)
          omega
        omega

/-- Linear fallback bound `splitLevels L ≤ L`. -/
theorem splitLevels_le (L : ℕ) : splitLevels L ≤ L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h4 : L < 4
    · rw [splitLevels_of_lt_four h4]; exact Nat.zero_le _
    · rw [splitLevels_of_four_le (by omega)]
      have := ih (2 * L / 3) (by omega)
      omega

/-- Number of layered splitting rounds for `2 * m` main variables: `5 * splitLevels (2 * m)`. -/
def depthLevels (m : ℕ) : ℕ :=
  5 * splitLevels (2 * m)

theorem depthLevels_le_log (m : ℕ) : depthLevels m ≤ 10 * Nat.log 2 (m + 2) + 10 := by
  unfold depthLevels
  have h1 := splitLevels_le_two_mul_log (2 * m)
  have h2 : Nat.log 2 (2 * m) ≤ Nat.log 2 (m + 2) + 1 := by
    by_cases hm : m = 0
    · subst hm; simp
    · have hle : 2 * m ≤ 2 * (m + 2) := by omega
      have hmono := Nat.log_mono_right (b := 2) hle
      have hmul : Nat.log 2 (2 * (m + 2)) = Nat.log 2 (m + 2) + 1 := by
        rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
      omega
  omega

theorem depthLevels_le_linear (m : ℕ) : depthLevels m ≤ 10 * m := by
  unfold depthLevels
  have := splitLevels_le (2 * m)
  omega

/-- A binary split tree of exact height `d` realizing the non-crossing matching `π` on `R`. -/
inductive SplitTree (m : ℕ) (π : Fin (2 * m) → Fin (2 * m)) : ℕ → Region m → Type where
  /-- Leaf at height `0`: a size-`2` region whose two endpoints are paired by `π`. -/
  | base (R : Region m) (hsz : R.size = 2) (hpair : π R.minElem = R.maxElem) :
      SplitTree m π 0 R
  /-- Pass-through node raising the height by `1` without splitting. -/
  | pass {d : ℕ} {R : Region m} (t : SplitTree m π d R) : SplitTree m π (d + 1) R
  /-- Binary split node combining subtrees of height `d` on the two children of a valid split. -/
  | split {d : ℕ} {R : Region m} (sp : ValidSplit m R)
      (t₁ : SplitTree m π d sp.left) (t₂ : SplitTree m π d sp.right) : SplitTree m π (d + 1) R

/-- Raise a split tree of height `d` to any height `d' ≥ d` by inserting pass-through steps. -/
def SplitTree.raise {m : ℕ} {π : Fin (2 * m) → Fin (2 * m)} {d d' : ℕ} {R : Region m}
    (h : d ≤ d') (t : SplitTree m π d R) : SplitTree m π d' R :=
  match d', h with
  | d', h =>
    if heq : d = d' then
      heq ▸ t
    else
      match d', h, heq with
      | 0, h, heq => absurd (Nat.le_zero.mp h) heq
      | d' + 1, h, heq => SplitTree.pass (t.raise (by omega))

/-- Combine two subtrees of heights `≤ d` across a valid split into a tree of height `d + 1`. -/
def SplitTree.combine {m : ℕ} {π : Fin (2 * m) → Fin (2 * m)} {d d₁ d₂ : ℕ} {R : Region m}
    (sp : ValidSplit m R) (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d)
    (t₁ : SplitTree m π d₁ sp.left) (t₂ : SplitTree m π d₂ sp.right) :
    SplitTree m π (d + 1) R :=
  SplitTree.split sp (t₁.raise h₁) (t₂.raise h₂)

/-! ### Balanced cut lemmas for 0-hole and 1-hole regions -/

section BalancedCuts

variable {m : ℕ} {π : Fin (2 * m) → Fin (2 * m)}

/-- Closure of an interval `[u, v)` under a non-crossing matching `π`. -/
private def IsClosedIco (π : Fin (2 * m) → Fin (2 * m)) (u v : ℕ) : Prop :=
  ∀ x : Fin (2 * m), u ≤ x.1 → x.1 < v → u ≤ (π x).1 ∧ (π x).1 < v

private theorem isClosedIco_iff_regionSet {R : Region m} (h0 : R.a = R.j) :
    IsClosedIco π R.i R.j ↔ ∀ x ∈ R.regionSet, π x ∈ R.regionSet := by
  constructor
  · intro h x hx
    rw [Region.mem_regionSet_of_zeroHole h0] at hx ⊢
    exact h x hx.1 hx.2
  · intro h x hx1 hx2
    have hx : x ∈ R.regionSet := (Region.mem_regionSet_of_zeroHole h0 x).mpr ⟨hx1, hx2⟩
    exact (Region.mem_regionSet_of_zeroHole h0 (π x)).mp (h x hx)

private theorem isClosedIco_arc_closed (hM : IsNonCrossingMatching Finset.univ π)
    (ux : Fin (2 * m)) (hlt : ux.1 < (π ux).1) :
    IsClosedIco π ux.1 ((π ux).1 + 1) := by
  intro y hy1 hy2
  by_cases hyu : y.1 = ux.1
  · have hyeq : y = ux := Fin.ext hyu
    rw [hyeq]
    omega
  · by_cases hypu : y.1 = (π ux).1
    · have hyeq : y = π ux := Fin.ext hypu
      rw [hyeq, hM.invol ux (Finset.mem_univ _)]
      omega
    · have hnc := hM.nonCrossing ux (Finset.mem_univ _) y (Finset.mem_univ _)
        (by omega) (by omega)
      omega

private theorem isClosedIco_arc_interior (hM : IsNonCrossingMatching Finset.univ π)
    (ux : Fin (2 * m)) (_hlt : ux.1 < (π ux).1) :
    IsClosedIco π (ux.1 + 1) (π ux).1 := by
  intro y hy1 hy2
  have hnc := hM.nonCrossing ux (Finset.mem_univ _) y (Finset.mem_univ _)
    (by omega) (by omega)
  omega

private theorem isClosedIco_suffix {u t v : ℕ} (hM : IsNonCrossingMatching Finset.univ π)
    (huv : IsClosedIco π u v) (hut : IsClosedIco π u t) (hle1 : u ≤ t) :
    IsClosedIco π t v := by
  intro y hy1 hy2
  have h1 := huv y (by omega) hy2
  refine ⟨?_, h1.2⟩
  by_contra hlt
  have h2 := hut (π y) h1.1 (by omega)
  rw [hM.invol y (Finset.mem_univ _)] at h2
  omega

private theorem isClosedIco_union {u t w : ℕ}
    (h1 : IsClosedIco π u t) (h2 : IsClosedIco π t w) (hle1 : u ≤ t) (hle2 : t ≤ w) :
    IsClosedIco π u w := by
  intro y hy1 hy2
  by_cases hyt : y.1 < t
  · have := h1 y hy1 hyt; omega
  · have := h2 y (by omega) hy2; omega

private theorem even_len_of_isClosedIco {u v : ℕ} (hM : IsNonCrossingMatching Finset.univ π)
    (huv : IsClosedIco π u v) (_hle : u ≤ v) (hv : v ≤ 2 * m) : Even (v - u) := by
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun x => u ≤ x.1 ∧ x.1 < v
  have hMS : IsNonCrossingMatching S π := hM.restrict (Finset.subset_univ _) fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact huv x hx.1 hx.2
  have hcard : S.card = v - u := by
    have himg : S.image Fin.val = Finset.Ico u v := by
      ext k
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  rw [← hcard]
  exact hMS.even_card

/-- **Balanced Cut Lemma for 0-hole regions**: every `π`-closed 0-hole interval `[i, j)`
of size `L ≥ 4` contains a `π`-closed sub-interval `[c, d)` with `L ≤ 3 * (d - c) ≤ 2 * L`. -/
private theorem exists_balanced_subinterval {i j : ℕ}
    (hM : IsNonCrossingMatching Finset.univ π) (hclosed : IsClosedIco π i j)
    (hj : j ≤ 2 * m) (hL4 : 4 ≤ j - i) :
    ∃ c d : ℕ, i ≤ c ∧ c < d ∧ d ≤ j ∧ IsClosedIco π c d ∧
      j - i ≤ 3 * (d - c) ∧ 3 * (d - c) ≤ 2 * (j - i) := by
  classical
  set L := j - i
  have hLeven : Even L := even_len_of_isClosedIco hM hclosed (by omega) hj
  -- Consider all `π`-closed sub-intervals `[u, v) ⊆ [i, j)` with `3 * (v - u) > 2 * L`.
  let Big : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
    Finset.univ.filter fun p =>
      i ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ j ∧
      IsClosedIco π p.1.1 p.2.1 ∧ 2 * L < 3 * (p.2.1 - p.1.1)
  have hBig_ne : Big.Nonempty := by
    refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_⟩
    simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, by omega, le_rfl, hclosed, by omega⟩
  obtain ⟨⟨uF, vF⟩, hmem, hmin⟩ := Big.exists_min_image (fun p => p.2.1 - p.1.1) hBig_ne
  simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨hiu, huv, hvj, huv_cl, huv_big⟩
  set u := uF.1
  set v := vF.1
  have hmin' : ∀ c d : ℕ, i ≤ c → c ≤ d → d ≤ j → IsClosedIco π c d →
      d - c < v - u → 3 * (d - c) ≤ 2 * L := by
    intro c d h1 h2 h3 hcl hlt
    by_contra hgt
    push Not at hgt
    have hc : (⟨c, by omega⟩, ⟨d, by omega⟩) ∈ Big := by
      simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2, h3, hcl, hgt⟩
    have := hmin _ hc
    simp only at this
    omega
  have huv_even : Even (v - u) := even_len_of_isClosedIco hM huv_cl huv (by omega)
  have huv_ge4 : 4 ≤ v - u := by rcases huv_even with ⟨k, hk⟩; omega
  let ux : Fin (2 * m) := ⟨u, by omega⟩
  have hpu_bounds := huv_cl ux le_rfl (by dsimp only [ux]; omega)
  have hpu_ne : (π ux).1 ≠ u := fun h => hM.noFix ux (Finset.mem_univ _) (Fin.ext h)
  have hpu_gt : u < (π ux).1 := by omega
  by_cases hwrap : (π ux).1 = v - 1
  · -- Subcase A1: `[u, v)` is wrapped by a single outer arc `(u, v - 1)`.
    have hint : IsClosedIco π (u + 1) (v - 1) := by
      have := isClosedIco_arc_interior hM ux hpu_gt
      simpa [ux, hwrap] using this
    refine ⟨u + 1, v - 1, by omega, by omega, by omega, hint, ?_, ?_⟩
    · rcases hLeven with ⟨k, hk⟩
      rcases huv_even with ⟨r, hr⟩
      omega
    · exact hmin' (u + 1) (v - 1) (by omega) (by omega) (by omega) hint (by omega)
  · -- Subcase A2: `π u < v - 1`. Take the largest prefix split `t` with `3 * (t - u) ≤ 2 * L`.
    let Pref : Finset (Fin (2 * m + 1)) :=
      Finset.univ.filter fun t =>
        u ≤ t.1 ∧ t.1 ≤ v ∧ IsClosedIco π u t.1 ∧ 3 * (t.1 - u) ≤ 2 * L
    have hPref_ne : Pref.Nonempty := by
      refine ⟨⟨u, by omega⟩, ?_⟩
      simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, huv, fun x hx1 hx2 => by omega, by omega⟩
    obtain ⟨tF, ht_mem, ht_max⟩ := Pref.exists_max_image (fun t => t.1) hPref_ne
    simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at ht_mem
    rcases ht_mem with ⟨hut, htv, hut_cl, hut_le⟩
    set t := tF.1
    have hfirst_cl : IsClosedIco π u ((π ux).1 + 1) := isClosedIco_arc_closed hM ux hpu_gt
    have hfirst_le : 3 * ((π ux).1 + 1 - u) ≤ 2 * L :=
      hmin' u ((π ux).1 + 1) hiu (by omega) (by omega) hfirst_cl (by omega)
    have hu_lt_t : u < t := by
      have hmem1 : (⟨(π ux).1 + 1, by omega⟩ : Fin (2 * m + 1)) ∈ Pref := by
        simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, hfirst_cl, hfirst_le⟩
      have := ht_max _ hmem1
      simp only at this
      omega
    have ht_lt_v : t < v := by omega
    have htv_cl : IsClosedIco π t v := isClosedIco_suffix hM huv_cl hut_cl hut
    let tx : Fin (2 * m) := ⟨t, by omega⟩
    have hpt_bounds := htv_cl tx le_rfl ht_lt_v
    have hpt_ne : (π tx).1 ≠ t := fun h => hM.noFix tx (Finset.mem_univ _) (Fin.ext h)
    have hpt_gt : t < (π tx).1 := by omega
    set t' := (π tx).1 + 1
    have hblock_cl : IsClosedIco π t t' := isClosedIco_arc_closed hM tx hpt_gt
    have hblock_le : 3 * (t' - t) ≤ 2 * L :=
      hmin' t t' (by omega) (by omega) (by omega) hblock_cl (by omega)
    have hut'_cl : IsClosedIco π u t' :=
      isClosedIco_union hut_cl hblock_cl hut (by omega)
    have hut'_big : 2 * L < 3 * (t' - u) := by
      by_contra hle
      push Not at hle
      have hmem' : (⟨t', by omega⟩ : Fin (2 * m + 1)) ∈ Pref := by
        simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, hut'_cl, hle⟩
      have := ht_max _ hmem'
      simp only at this
      omega
    by_cases hchoose : L ≤ 3 * (t - u)
    · exact ⟨u, t, hiu, hu_lt_t, by omega, hut_cl, hchoose, hut_le⟩
    · exact ⟨t, t', by omega, by omega, by omega, hblock_cl, by omega, hblock_le⟩

/-- Height bound `H₀(L) = 5 * splitLevels L` for 0-hole regions, and `H₁(L) = 5 * splitLevels L + 4`
for 1-hole regions. -/
private def targetHeight (R : Region m) : ℕ :=
  if R.a = R.j then 5 * splitLevels R.size else 5 * splitLevels R.size + 4

private theorem targetHeight_le_oneHole (R : Region m) :
    targetHeight R ≤ 5 * splitLevels R.size + 4 := by
  unfold targetHeight; split_ifs <;> omega

private theorem targetHeight_eq_zeroHole {R : Region m} (h : R.a = R.j) :
    targetHeight R = 5 * splitLevels R.size := by
  unfold targetHeight; simp [h]

/-- Helper for 1-hole balanced splitting: given a `π`-closed 1-hole region `R = [p, a) ∪ [b, q)`
with `R.size ≤ L`, `4 ≤ L`, where every straddling arc `x ∈ [p, a)` (`π x ∈ [b, q)`) has enclosed
size `≤ 2 * L / 3`, and an inductive hypothesis for all `π`-closed regions of size `< L`, construct
a split tree for `R` of height `≤ 5 * splitLevels L + 2`. -/
private theorem exists_splitTree_small_straddle {L : ℕ} (hL4 : 4 ≤ L)
    (hM : IsNonCrossingMatching Finset.univ π)
    (ih : ∀ R' : Region m, R'.size < L → (∀ x ∈ R'.regionSet, π x ∈ R'.regionSet) →
      Nonempty (SplitTree m π (targetHeight R') R'))
    (R : Region m) (h1 : R.a ≠ R.j) (hRle : R.size ≤ L)
    (hRcl : ∀ x ∈ R.regionSet, π x ∈ R.regionSet)
    (hsmall : ∀ x : Fin (2 * m), R.i ≤ x.1 → x.1 < R.a → R.b ≤ (π x).1 → (π x).1 < R.j →
      3 * ((R.a - x.1) + ((π x).1 + 1 - R.b)) ≤ 2 * L) :
    Nonempty (SplitTree m π (5 * splitLevels L + 2) R) := by
  classical
  have h1canon : R.i < R.a ∧ R.a < R.b ∧ R.b < R.j := by
    rcases R.hcanon with ⟨_, ha, _⟩ | h
    · exact absurd ha h1
    · exact h
  have hMR : IsNonCrossingMatching R.regionSet π := hM.restrict (Finset.subset_univ _) hRcl
  have hsplitL : splitLevels L = splitLevels (2 * L / 3) + 1 := splitLevels_of_four_le hL4
  -- Define the set of straddling left endpoints in `[R.i, R.a)`.
  let Strad : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun x => R.i ≤ x.1 ∧ x.1 < R.a ∧ R.b ≤ (π x).1 ∧ (π x).1 < R.j
  by_cases hStrad : Strad.Nonempty
  · -- Take the minimum straddling left endpoint `x₀`, so `W(x₀) = [x₀, a) ∪ [b, π x₀ + 1)`.
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Strad.exists_min_image (fun x => x.1) hStrad
    simp only [Strad, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀_mem
    rcases hx₀_mem with ⟨hx₀1, hx₀2, hpx₀1, hpx₀2⟩
    have hW_size_le : 3 * ((R.a - x₀.1) + ((π x₀).1 + 1 - R.b)) ≤ 2 * L :=
      hsmall x₀ hx₀1 hx₀2 hpx₀1 hpx₀2
    have hW_size_pos : 2 ≤ (R.a - x₀.1) + ((π x₀).1 + 1 - R.b) := by omega
    have hW_lt_L : (R.a - x₀.1) + ((π x₀).1 + 1 - R.b) < L := by omega
    -- Helper: `W(x₀) = [x₀, a) ∪ [b, π x₀ + 1)` is `π`-closed.
    have hW_closed : ∀ y : Fin (2 * m),
        ((x₀.1 ≤ y.1 ∧ y.1 < R.a) ∨ (R.b ≤ y.1 ∧ y.1 < (π x₀).1 + 1)) →
        (x₀.1 ≤ (π y).1 ∧ (π y).1 < R.a) ∨ (R.b ≤ (π y).1 ∧ (π y).1 < (π x₀).1 + 1) := by
      intro y hy
      have hyR : y ∈ R.regionSet := by
        rw [Region.mem_regionSet_iff]; omega
      have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
      by_cases hyx : y = x₀
      · subst hyx; exact Or.inr ⟨hpx₀1, by omega⟩
      · by_cases hypx : y = π x₀
        · subst hypx; rw [hM.invol x₀ (Finset.mem_univ _)]; exact Or.inl ⟨le_rfl, hx₀2⟩
        · have hnc := hM.nonCrossing x₀ (Finset.mem_univ _) y (Finset.mem_univ _)
            (by omega) (by omega)
          omega
    -- Left strip `[R.i, x₀)` is `π`-closed (no element in `[R.i, x₀)` straddles!).
    have hLeft_closed : IsClosedIco π R.i x₀.1 := by
      intro y hy1 hy2
      have hyR : y ∈ R.regionSet := by
        rw [Region.mem_regionSet_iff]; exact Or.inl ⟨hy1, by omega⟩
      have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
      have hnot_strad : ¬ (R.b ≤ (π y).1 ∧ (π y).1 < R.j) := by
        intro hst
        have hmem : y ∈ Strad := by
          simp only [Strad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hy1, by omega, hst.1, hst.2⟩
        have := hx₀_min y hmem
        omega
      have hnot_W : ¬ ((x₀.1 ≤ (π y).1 ∧ (π y).1 < R.a) ∨
          (R.b ≤ (π y).1 ∧ (π y).1 < (π x₀).1 + 1)) := by
        intro hW
        have hback := hW_closed (π y) hW
        rw [hM.invol y (Finset.mem_univ _)] at hback
        omega
      omega
    -- Right strip `[π x₀ + 1, R.j)` is also `π`-closed!
    have hRight_closed : IsClosedIco π ((π x₀).1 + 1) R.j := by
      intro y hy1 hy2
      have hyR : y ∈ R.regionSet := by
        rw [Region.mem_regionSet_iff]; exact Or.inr ⟨by omega, hy2⟩
      have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
      have hnot_Left : ¬ (R.i ≤ (π y).1 ∧ (π y).1 < x₀.1) := by
        intro hL'
        have hback := hLeft_closed (π y) hL'.1 hL'.2
        rw [hM.invol y (Finset.mem_univ _)] at hback
        omega
      have hnot_W : ¬ ((x₀.1 ≤ (π y).1 ∧ (π y).1 < R.a) ∨
          (R.b ≤ (π y).1 ∧ (π y).1 < (π x₀).1 + 1)) := by
        intro hW
        have hback := hW_closed (π y) hW
        rw [hM.invol y (Finset.mem_univ _)] at hback
        omega
      omega
    have hLeft_even : Even (x₀.1 - R.i) :=
      even_len_of_isClosedIco hM hLeft_closed hx₀1 (by have := R.hj; omega)
    have hRight_even : Even (R.j - ((π x₀).1 + 1)) :=
      even_len_of_isClosedIco hM hRight_closed (by omega) R.hj
    -- Build the tree for `W := [x₀, a) ∪ [b, π x₀ + 1)` via `ih`.
    let W : Region m := Region.mkRegion m x₀.1 R.a R.b ((π x₀).1 + 1)
      (by omega) (by omega) (by omega) (by have := R.hj; omega) (by omega)
    have hW_sz : W.size = (R.a - x₀.1) + ((π x₀).1 + 1 - R.b) := Region.size_mkRegion _ _ _ _ _
    have hW_cl' : ∀ y ∈ W.regionSet, π y ∈ W.regionSet := by
      intro y hy
      rw [Region.mem_regionSet_mkRegion] at hy ⊢
      exact hW_closed y hy
    obtain ⟨tW⟩ := ih W (by omega) hW_cl'
    have htW_h : targetHeight W ≤ 5 * splitLevels L := by
      have hle : W.size ≤ 2 * L / 3 := by omega
      have h1' := targetHeight_le_oneHole W
      have h2' := splitLevels_mono hle
      omega
    by_cases hLeft0 : R.i = x₀.1
    · by_cases hRight0 : (π x₀).1 + 1 = R.j
      · -- `R = W` directly!
        have hRW : W = R := by
          apply Region.toTuple_injective
          have hcanonW : W = ⟨x₀.1, R.a, R.b, (π x₀).1 + 1, by have := R.hj; omega,
              Or.inr ⟨by omega, by omega, by omega⟩⟩ :=
            Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega) (by have := R.hj; omega)
          rw [hcanonW]
          simp [Region.toTuple, hLeft0, hRight0]
        have htR : targetHeight R ≤ 5 * splitLevels L + 2 := by rw [← hRW]; omega
        exact ⟨(hRW ▸ tW).raise htR⟩
      · -- Peel `[π x₀ + 1, R.j)` from `W` at `(R.i, π x₀ + 1)`.
        have hRight_ge2 : 2 ≤ R.j - ((π x₀).1 + 1) := by rcases hRight_even with ⟨k, hk⟩; omega
        let sp : ValidSplit m R :=
          ⟨(⟨R.i, by have := R.hi_lt_two_mul; omega⟩,
            ⟨(π x₀).1 + 1, by have := R.hj; omega⟩), by
            simp only [Region.IsValidSplit, h1, ↓reduceIte]; omega⟩
        have hsp_l : sp.left.a = sp.left.j ∧ sp.left.size = R.j - ((π x₀).1 + 1) := by
          unfold ValidSplit.left
          simp only [sp, h1, ↓reduceDIte]
          exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inl rfl),
            by rw [Region.size_mkRegion]; omega⟩
        have hsp_l_cl : ∀ y ∈ sp.left.regionSet, π y ∈ sp.left.regionSet := by
          intro y hy
          unfold ValidSplit.left at hy ⊢
          simp only [sp, h1, ↓reduceDIte] at hy ⊢
          rw [Region.mem_regionSet_mkRegion] at hy ⊢
          rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · omega
          · exact Or.inr (hRight_closed y h1' h2')
        have hsp_r_eq : sp.right = W := by
          apply Region.toTuple_injective
          unfold ValidSplit.right W
          simp only [sp, h1, ↓reduceDIte]
          rw [Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
            (by have := R.hj; omega),
            Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
              (by have := R.hj; omega)]
          simp [Region.toTuple, hLeft0]
        obtain ⟨tL⟩ := ih sp.left (by unfold Region.size at hRle; omega) hsp_l_cl
        have htL_h : targetHeight sp.left ≤ 5 * splitLevels L := by
          rw [targetHeight_eq_zeroHole hsp_l.1]
          have := splitLevels_mono (show sp.left.size ≤ L by unfold Region.size at hRle; omega)
          omega
        have tR : SplitTree m π (targetHeight W) sp.right := hsp_r_eq.symm ▸ tW
        exact ⟨(SplitTree.combine sp htL_h htW_h tL tR).raise (by omega)⟩
    · have hLeft_ge2 : 2 ≤ x₀.1 - R.i := by rcases hLeft_even with ⟨k, hk⟩; omega
      by_cases hRight0 : (π x₀).1 + 1 = R.j
      · -- Peel `[R.i, x₀)` from `W` at `(x₀, R.j)`.
        let sp : ValidSplit m R :=
          ⟨(⟨x₀.1, by have := R.hj; omega⟩, ⟨R.j, by have := R.hj; omega⟩), by
            simp only [Region.IsValidSplit, h1, ↓reduceIte]; omega⟩
        have hsp_l : sp.left.a = sp.left.j ∧ sp.left.size = x₀.1 - R.i := by
          unfold ValidSplit.left
          simp only [sp, h1, ↓reduceDIte]
          exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inr (Or.inl rfl)),
            by rw [Region.size_mkRegion]; omega⟩
        have hsp_l_cl : ∀ y ∈ sp.left.regionSet, π y ∈ sp.left.regionSet := by
          intro y hy
          unfold ValidSplit.left at hy ⊢
          simp only [sp, h1, ↓reduceDIte] at hy ⊢
          rw [Region.mem_regionSet_mkRegion] at hy ⊢
          rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl (hLeft_closed y h1' h2')
          · omega
        have hsp_r_eq : sp.right = W := by
          apply Region.toTuple_injective
          unfold ValidSplit.right W
          simp only [sp, h1, ↓reduceDIte]
          rw [Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
            (by have := R.hj; omega),
            Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
              (by have := R.hj; omega)]
          simp [Region.toTuple, hRight0]
        obtain ⟨tL⟩ := ih sp.left (by unfold Region.size at hRle; omega) hsp_l_cl
        have htL_h : targetHeight sp.left ≤ 5 * splitLevels L := by
          rw [targetHeight_eq_zeroHole hsp_l.1]
          have := splitLevels_mono (show sp.left.size ≤ L by unfold Region.size at hRle; omega)
          omega
        have tR : SplitTree m π (targetHeight W) sp.right := hsp_r_eq.symm ▸ tW
        exact ⟨(SplitTree.combine sp htL_h htW_h tL tR).raise (by omega)⟩
      · -- Peel `[R.i, x₀)` first (split 1), then `[π x₀ + 1, R.j)` from `W` (split 2).
        have hRight_ge2 : 2 ≤ R.j - ((π x₀).1 + 1) := by rcases hRight_even with ⟨k, hk⟩; omega
        let sp1 : ValidSplit m R :=
          ⟨(⟨x₀.1, by have := R.hj; omega⟩, ⟨R.j, by have := R.hj; omega⟩), by
            simp only [Region.IsValidSplit, h1, ↓reduceIte]; omega⟩
        have hsp1_l : sp1.left.a = sp1.left.j ∧ sp1.left.size = x₀.1 - R.i := by
          unfold ValidSplit.left
          simp only [sp1, h1, ↓reduceDIte]
          exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inr (Or.inl rfl)),
            by rw [Region.size_mkRegion]; omega⟩
        have hsp1_l_cl : ∀ y ∈ sp1.left.regionSet, π y ∈ sp1.left.regionSet := by
          intro y hy
          unfold ValidSplit.left at hy ⊢
          simp only [sp1, h1, ↓reduceDIte] at hy ⊢
          rw [Region.mem_regionSet_mkRegion] at hy ⊢
          rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl (hLeft_closed y h1' h2')
          · omega
        obtain ⟨tL1⟩ := ih sp1.left (by unfold Region.size at hRle; omega) hsp1_l_cl
        have htL1_h : targetHeight sp1.left ≤ 5 * splitLevels L + 1 := by
          rw [targetHeight_eq_zeroHole hsp1_l.1]
          have := splitLevels_mono (show sp1.left.size ≤ L by unfold Region.size at hRle; omega)
          omega
        -- Second split on `Rmid := sp1.right = [x₀, R.a) ∪ [R.b, R.j)`.
        set Rmid := sp1.right
        have hRmid_eq : Rmid = ⟨x₀.1, R.a, R.b, R.j, R.hj,
            Or.inr ⟨by omega, by omega, by omega⟩⟩ := by
          unfold Rmid ValidSplit.right
          simp only [sp1, h1, ↓reduceDIte]
          exact Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega) R.hj
        have hRmid_ne : Rmid.a ≠ Rmid.j := by rw [hRmid_eq]; omega
        let sp2 : ValidSplit m Rmid :=
          ⟨(⟨x₀.1, by have := R.hj; omega⟩, ⟨(π x₀).1 + 1, by have := R.hj; omega⟩), by
            simp only [Region.IsValidSplit, hRmid_ne, ↓reduceIte]
            rw [hRmid_eq]; dsimp only; omega⟩
        have hsp2_l : sp2.left.a = sp2.left.j ∧ sp2.left.size = R.j - ((π x₀).1 + 1) := by
          unfold ValidSplit.left
          simp only [sp2, hRmid_ne, ↓reduceDIte]
          have hRi : Rmid.i = x₀.1 := by rw [hRmid_eq]
          have hRj : Rmid.j = R.j := by rw [hRmid_eq]
          exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inl hRi),
            by rw [Region.size_mkRegion, hRi, hRj]; omega⟩
        have hsp2_l_cl : ∀ y ∈ sp2.left.regionSet, π y ∈ sp2.left.regionSet := by
          intro y hy
          unfold ValidSplit.left at hy ⊢
          simp only [sp2, hRmid_ne, ↓reduceDIte] at hy ⊢
          rw [Region.mem_regionSet_mkRegion] at hy ⊢
          have hRi : Rmid.i = x₀.1 := by rw [hRmid_eq]
          have hRj : Rmid.j = R.j := by rw [hRmid_eq]
          rw [hRi, hRj] at hy ⊢
          rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · omega
          · exact Or.inr (hRight_closed y h1' h2')
        have hsp2_r_eq : sp2.right = W := by
          apply Region.toTuple_injective
          unfold ValidSplit.right W
          simp only [sp2, hRmid_ne, ↓reduceDIte]
          have hRa : Rmid.a = R.a := by rw [hRmid_eq]
          have hRb : Rmid.b = R.b := by rw [hRmid_eq]
          rw [Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
            (by have := R.hj; omega),
            Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
              (by have := R.hj; omega)]
          simp [Region.toTuple, hRa, hRb]
        obtain ⟨tL2⟩ := ih sp2.left (by unfold Region.size at hRle; omega) hsp2_l_cl
        have htL2_h : targetHeight sp2.left ≤ 5 * splitLevels L := by
          rw [targetHeight_eq_zeroHole hsp2_l.1]
          have := splitLevels_mono (show sp2.left.size ≤ L by unfold Region.size at hRle; omega)
          omega
        have tW' : SplitTree m π (targetHeight W) sp2.right := hsp2_r_eq.symm ▸ tW
        let tMid : SplitTree m π (5 * splitLevels L + 1) Rmid :=
          SplitTree.combine sp2 htL2_h htW_h tL2 tW'
        exact ⟨SplitTree.combine sp1 htL1_h le_rfl tL1 tMid⟩
  · -- No straddling arcs: `[R.i, R.a)` and `[R.b, R.j)` are both `π`-closed 0-hole intervals!
    have hLcl : IsClosedIco π R.i R.a := by
      intro y hy1 hy2
      have hyR : y ∈ R.regionSet := (Region.mem_regionSet_iff R y).mpr (Or.inl ⟨hy1, hy2⟩)
      have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
      rcases hpyR with h | h
      · exact h
      · exfalso
        exact hStrad ⟨y, by
          simp only [Strad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hy1, hy2, h.1, h.2⟩⟩
    have hRcl' : IsClosedIco π R.b R.j := by
      intro y hy1 hy2
      have hyR : y ∈ R.regionSet := (Region.mem_regionSet_iff R y).mpr (Or.inr ⟨hy1, hy2⟩)
      have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
      rcases hpyR with h | h
      · exfalso
        have hback := hLcl (π y) h.1 h.2
        rw [hM.invol y (Finset.mem_univ _)] at hback
        omega
      · exact h
    have hLeven : Even (R.a - R.i) :=
      even_len_of_isClosedIco hM hLcl (by omega) (by have := R.hj; omega)
    have hReven : Even (R.j - R.b) :=
      even_len_of_isClosedIco hM hRcl' (by omega) R.hj
    have hL2 : 2 ≤ R.a - R.i := by rcases hLeven with ⟨k, hk⟩; omega
    have hR2 : 2 ≤ R.j - R.b := by rcases hReven with ⟨k, hk⟩; omega
    let sp : ValidSplit m R :=
      ⟨(⟨R.a, by have := R.hj; omega⟩, ⟨R.j, by have := R.hj; omega⟩), by
        simp only [Region.IsValidSplit, h1, ↓reduceIte]; omega⟩
    have hsp_l : sp.left.a = sp.left.j ∧ sp.left.size = R.a - R.i := by
      unfold ValidSplit.left
      simp only [sp, h1, ↓reduceDIte]
      exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inr (Or.inl rfl)),
        by rw [Region.size_mkRegion]; omega⟩
    have hsp_r : sp.right.a = sp.right.j ∧ sp.right.size = R.j - R.b := by
      unfold ValidSplit.right
      simp only [sp, h1, ↓reduceDIte]
      exact ⟨Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inl rfl),
        by rw [Region.size_mkRegion]; omega⟩
    have hsp_l_cl : ∀ y ∈ sp.left.regionSet, π y ∈ sp.left.regionSet := by
      intro y hy
      unfold ValidSplit.left at hy ⊢
      simp only [sp, h1, ↓reduceDIte] at hy ⊢
      rw [Region.mem_regionSet_mkRegion] at hy ⊢
      rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl (hLcl y h1' h2')
      · omega
    have hsp_r_cl : ∀ y ∈ sp.right.regionSet, π y ∈ sp.right.regionSet := by
      intro y hy
      unfold ValidSplit.right at hy ⊢
      simp only [sp, h1, ↓reduceDIte] at hy ⊢
      rw [Region.mem_regionSet_mkRegion] at hy ⊢
      rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · omega
      · exact Or.inr (hRcl' y h1' h2')
    obtain ⟨tL⟩ := ih sp.left (by unfold Region.size at hRle; omega) hsp_l_cl
    obtain ⟨tR⟩ := ih sp.right (by unfold Region.size at hRle; omega) hsp_r_cl
    have htL_h : targetHeight sp.left ≤ 5 * splitLevels L := by
      rw [targetHeight_eq_zeroHole hsp_l.1]
      have := splitLevels_mono (show sp.left.size ≤ L by unfold Region.size at hRle; omega)
      omega
    have htR_h : targetHeight sp.right ≤ 5 * splitLevels L := by
      rw [targetHeight_eq_zeroHole hsp_r.1]
      have := splitLevels_mono (show sp.right.size ≤ L by unfold Region.size at hRle; omega)
      omega
    exact ⟨(SplitTree.combine sp htL_h htR_h tL tR).raise (by omega)⟩

/-- **Master Balanced Split Tree Theorem**: every `π`-closed region `R` admits a split tree of
height `targetHeight R` (`5 * splitLevels R.size` for 0-hole, `5 * splitLevels R.size + 4` for
1-hole). -/
private theorem exists_splitTree_region (hM : IsNonCrossingMatching Finset.univ π) :
    ∀ L : ℕ, ∀ R : Region m, R.size = L → (∀ x ∈ R.regionSet, π x ∈ R.regionSet) →
      Nonempty (SplitTree m π (targetHeight R) R) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro R hL hRcl
    have hMR : IsNonCrossingMatching R.regionSet π := hM.restrict (Finset.subset_univ _) hRcl
    have hLeven : Even L := by
      rw [← hL, ← Region.card_regionSet]; exact hMR.even_card
    have hL2 : 2 ≤ L := by
      rw [← hL, ← Region.card_regionSet]; exact hMR.two_le_card R.regionSet_nonempty
    by_cases hL4 : L < 4
    · -- Base case: `L = 2`.
      have hsz2 : R.size = 2 := by rcases hLeven with ⟨k, hk⟩; omega
      have hspec := Region.size_two_spec hsz2
      have hpair : π R.minElem = R.maxElem := by
        have hmem : π R.minElem ∈ R.regionSet := hRcl R.minElem R.minElem_mem
        rw [hspec.2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with heq | heq
        · exact absurd heq (hM.noFix R.minElem (Finset.mem_univ _))
        · exact heq
      exact ⟨(SplitTree.base R hsz2 hpair).raise (Nat.zero_le _)⟩
    · have hLge4 : 4 ≤ L := by omega
      have hsplitL : splitLevels L = splitLevels (2 * L / 3) + 1 := splitLevels_of_four_le hLge4
      by_cases h0 : R.a = R.j
      · -- **0-hole case**.
        have hsz : R.j - R.i = L := by rw [← Region.size_eq_of_zeroHole h0, hL]
        have hcl : IsClosedIco π R.i R.j := (isClosedIco_iff_regionSet h0).mpr hRcl
        obtain ⟨c, d, h1, h2, h3, hcd_cl, hlb, hub⟩ :=
          exists_balanced_subinterval hM hcl R.hj (by omega)
        have hcd_even : Even (d - c) :=
          even_len_of_isClosedIco hM hcd_cl (by omega) (by have := R.hj; omega)
        have hcd_ge2 : 2 ≤ d - c := by rcases hcd_even with ⟨k, hk⟩; omega
        have hcomp_ge2 : 2 ≤ (R.j - R.i) - (d - c) := by
          rcases hLeven with ⟨k, hk⟩; rcases hcd_even with ⟨r, hr⟩; omega
        let sp : ValidSplit m R :=
          ⟨(⟨c, by have := R.hj; omega⟩, ⟨d, by have := R.hj; omega⟩), by
            simp only [Region.IsValidSplit, h0, ↓reduceIte]; omega⟩
        have hsp_l_eq : sp.left.size = d - c := by
          unfold ValidSplit.left
          simp only [sp, h0, ↓reduceDIte, Region.size_mkRegion]
          omega
        have hsp_r_eq : sp.right.size = L - (d - c) := by
          have := sp.size_add; omega
        have hsp_l_cl : ∀ y ∈ sp.left.regionSet, π y ∈ sp.left.regionSet := by
          intro y hy
          unfold ValidSplit.left at hy ⊢
          simp only [sp, h0, ↓reduceDIte] at hy ⊢
          rw [Region.mem_regionSet_mkRegion] at hy ⊢
          rcases hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact Or.inl (hcd_cl y a1 a2)
          · omega
        have hsp_r_cl : ∀ y ∈ sp.right.regionSet, π y ∈ sp.right.regionSet := by
          intro y hy
          have hyR : y ∈ R.regionSet := sp.right_subset hy
          have hpyR : π y ∈ R.regionSet := hRcl y hyR
          rw [← sp.union_eq, Finset.mem_union] at hpyR
          rcases hpyR with hpyL | hpyR'
          · exfalso
            have hback := hsp_l_cl (π y) hpyL
            rw [hM.invol y (Finset.mem_univ _)] at hback
            exact Finset.disjoint_left.mp sp.disjoint hback hy
          · exact hpyR'
        obtain ⟨tL⟩ := ih sp.left.size (by omega) sp.left rfl hsp_l_cl
        obtain ⟨tR⟩ := ih sp.right.size (by omega) sp.right rfl hsp_r_cl
        have hLle : sp.left.size ≤ 2 * L / 3 := by omega
        have hRle : sp.right.size ≤ 2 * L / 3 := by omega
        have htL_h : targetHeight sp.left ≤ 5 * splitLevels L - 1 := by
          have := targetHeight_le_oneHole sp.left
          have := splitLevels_mono hLle
          omega
        have htR_h : targetHeight sp.right ≤ 5 * splitLevels L - 1 := by
          have := targetHeight_le_oneHole sp.right
          have := splitLevels_mono hRle
          omega
        have hgoal : targetHeight R = (5 * splitLevels L - 1) + 1 := by
          rw [targetHeight_eq_zeroHole h0, hL]; omega
        rw [hgoal]
        exact ⟨SplitTree.combine sp htL_h htR_h tL tR⟩
      · -- **1-hole case**.
        classical
        have h1canon : R.i < R.a ∧ R.a < R.b ∧ R.b < R.j := by
          rcases R.hcanon with ⟨_, ha, _⟩ | h
          · exact absurd ha h0
          · exact h
        have ih' : ∀ R' : Region m, R'.size < L → (∀ x ∈ R'.regionSet, π x ∈ R'.regionSet) →
            Nonempty (SplitTree m π (targetHeight R') R') :=
          fun R' hlt hcl => ih R'.size hlt R' rfl hcl
        have htarget : targetHeight R = 5 * splitLevels L + 4 := by
          unfold targetHeight; simp [h0, hL]
        rw [htarget]
        let BigStrad : Finset (Fin (2 * m)) :=
          Finset.univ.filter fun x =>
            R.i ≤ x.1 ∧ x.1 < R.a ∧ R.b ≤ (π x).1 ∧ (π x).1 < R.j ∧
            2 * L < 3 * ((R.a - x.1) + ((π x).1 + 1 - R.b))
        by_cases hBig : BigStrad.Nonempty
        · -- Take the largest `x* ∈ BigStrad` (smallest large straddling arc).
          obtain ⟨xs, hxs_mem, hxs_max⟩ := BigStrad.exists_max_image (fun x => x.1) hBig
          simp only [BigStrad, Finset.mem_filter, Finset.mem_univ, true_and] at hxs_mem
          rcases hxs_mem with ⟨hxs1, hxs2, hpxs1, hpxs2, hWbig⟩
          -- `W(xs) = [xs, a) ∪ [b, π xs + 1)` and `W°(xs) = [xs + 1, a) ∪ [b, π xs)`.
          have hW_closed : ∀ y : Fin (2 * m),
              ((xs.1 ≤ y.1 ∧ y.1 < R.a) ∨ (R.b ≤ y.1 ∧ y.1 < (π xs).1 + 1)) →
              (xs.1 ≤ (π y).1 ∧ (π y).1 < R.a) ∨ (R.b ≤ (π y).1 ∧ (π y).1 < (π xs).1 + 1) := by
            intro y hy
            have hyR : y ∈ R.regionSet := (Region.mem_regionSet_iff R y).mpr (by omega)
            have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
            by_cases hyx : y = xs
            · subst hyx; exact Or.inr ⟨hpxs1, by omega⟩
            · by_cases hypx : y = π xs
              · subst hypx; rw [hM.invol xs (Finset.mem_univ _)]; exact Or.inl ⟨le_rfl, hxs2⟩
              · have hnc := hM.nonCrossing xs (Finset.mem_univ _) y (Finset.mem_univ _)
                  (by omega) (by omega)
                omega
          let W : Region m := ⟨xs.1, R.a, R.b, (π xs).1 + 1, by have := R.hj; omega,
            Or.inr ⟨by omega, by omega, by omega⟩⟩
          have hW_even : Even ((R.a - xs.1) + ((π xs).1 + 1 - R.b)) := by
            have hMW : IsNonCrossingMatching W.regionSet π :=
              hM.restrict (Finset.subset_univ _) fun y hy => by
                rw [Region.mem_regionSet_iff] at hy ⊢; exact hW_closed y hy
            simpa [Region.card_regionSet, Region.size, W] using hMW.even_card
          have hW_size_ge4 : 4 ≤ (R.a - xs.1) + ((π xs).1 + 1 - R.b) := by
            rcases hW_even with ⟨k, hk⟩; omega
          have hWint_closed : ∀ y : Fin (2 * m),
              ((xs.1 + 1 ≤ y.1 ∧ y.1 < R.a) ∨ (R.b ≤ y.1 ∧ y.1 < (π xs).1)) →
              (xs.1 + 1 ≤ (π y).1 ∧ (π y).1 < R.a) ∨ (R.b ≤ (π y).1 ∧ (π y).1 < (π xs).1) := by
            intro y hy
            have hyR : y ∈ R.regionSet := (Region.mem_regionSet_iff R y).mpr (by omega)
            have hpyR := (Region.mem_regionSet_iff R (π y)).mp (hRcl y hyR)
            have hnc := hM.nonCrossing xs (Finset.mem_univ _) y (Finset.mem_univ _)
              (by omega) (by omega)
            omega
          let Wint : Region m := Region.mkRegion m (xs.1 + 1) R.a R.b (π xs).1
            (by omega) (by omega) (by omega) (by have := R.hj; omega) (by omega)
          have hWint_sz : Wint.size = (R.a - (xs.1 + 1)) + ((π xs).1 - R.b) :=
            Region.size_mkRegion _ _ _ _ _
          have hWint_lt_L : Wint.size < L := by unfold Region.size at hL; omega
          have hWint_cl : ∀ y ∈ Wint.regionSet, π y ∈ Wint.regionSet := by
            intro y hy
            rw [Region.mem_regionSet_mkRegion] at hy ⊢
            exact hWint_closed y hy
          -- Obtain a tree of height `≤ 5 * splitLevels L + 2` for `Wint`.
          have htWint_ex : Nonempty (SplitTree m π (5 * splitLevels L + 2) Wint) := by
            by_cases hWint0 : Wint.a = Wint.j
            · obtain ⟨t0⟩ := ih' Wint hWint_lt_L hWint_cl
              have h0h : targetHeight Wint ≤ 5 * splitLevels L + 2 := by
                rw [targetHeight_eq_zeroHole hWint0]
                have := splitLevels_mono (le_of_lt hWint_lt_L)
                omega
              exact ⟨t0.raise h0h⟩
            · -- `Wint` is 1-hole: `xs + 1 < R.a` and `R.b < (π xs).1`.
              have hne1 : xs.1 + 1 ≠ R.a := fun heq =>
                hWint0 (Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inl heq))
              have hne2 : R.b ≠ (π xs).1 := fun heq =>
                hWint0 (Region.mkRegion_a_eq_j_of_eq _ _ _ _ _ (Or.inr (Or.inl heq)))
              have hWint_canon : Wint = ⟨xs.1 + 1, R.a, R.b, (π xs).1,
                  by have := R.hj; omega, Or.inr ⟨by omega, by omega, by omega⟩⟩ :=
                Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
                  (by have := R.hj; omega)
              refine exists_splitTree_small_straddle hLge4 hM ih' Wint hWint0 (le_of_lt hWint_lt_L)
                hWint_cl ?_
              intro y hy1 hy2 hpy1 hpy2
              rw [hWint_canon] at hy1 hy2 hpy1 hpy2 ⊢
              dsimp only at hy1 hy2 hpy1 hpy2 ⊢
              by_contra hgt
              push Not at hgt
              have hymem : y ∈ BigStrad := by
                simp only [BigStrad, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, hy2, hpy1, by omega, hgt⟩
              have := hxs_max y hymem
              omega
          obtain ⟨tWint⟩ := htWint_ex
          -- Build a tree of height `5 * splitLevels L + 3` for `W := [xs, a) ∪ [b, π xs + 1)`.
          have hW_ne : W.a ≠ W.j := by simp [W]; omega
          let spArc : ValidSplit m W :=
            ⟨(⟨xs.1 + 1, by have := R.hj; omega⟩, ⟨(π xs).1, by have := R.hj; omega⟩), by
              simp only [Region.IsValidSplit, hW_ne, ↓reduceIte, W]; omega⟩
          have hArc_sz : spArc.left.size = 2 := by
            unfold ValidSplit.left
            simp only [spArc, hW_ne, ↓reduceDIte, Region.size_mkRegion, W]
            omega
          have hArc_pair : π spArc.left.minElem = spArc.left.maxElem := by
            have hArc_eq : spArc.left = ⟨xs.1, xs.1 + 1, (π xs).1, (π xs).1 + 1,
                by have := R.hj; omega, Or.inr ⟨by omega, by omega, by omega⟩⟩ := by
              unfold ValidSplit.left
              simp only [spArc, hW_ne, ↓reduceDIte, W]
              exact Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
                (by have := R.hj; omega)
            rw [hArc_eq]
            apply Fin.ext
            simp [Region.minElem, Region.maxElem]
          have hspArc_r_eq : spArc.right = Wint := by
            apply Region.toTuple_injective
            unfold ValidSplit.right Wint
            simp only [spArc, hW_ne, ↓reduceDIte, W]
          let tArc : SplitTree m π 0 spArc.left := SplitTree.base spArc.left hArc_sz hArc_pair
          let tW : SplitTree m π (5 * splitLevels L + 3) W :=
            SplitTree.combine spArc (Nat.zero_le _) le_rfl tArc (hspArc_r_eq.symm ▸ tWint)
          -- Finally, peel `Out = R \ W` if nonempty!
          by_cases hOut0 : (xs.1 - R.i) + (R.j - ((π xs).1 + 1)) = 0
          · have hRW : W = R := by
              apply Region.toTuple_injective
              simp only [W, Region.toTuple, Prod.mk.injEq, Fin.mk.injEq]
              exact ⟨by omega, trivial, trivial, by omega⟩
            exact ⟨(hRW ▸ tW).raise (by omega)⟩
          · -- `Out` is nonempty, `π`-closed, even (so `≥ 2`), and of size `≤ 2 * L / 3`.
            let OutSet : Finset (Fin (2 * m)) := R.regionSet \ W.regionSet
            have hW_sub_R : W.regionSet ⊆ R.regionSet := by
              intro y hy
              rw [Region.mem_regionSet_iff] at hy ⊢
              simp only [W] at hy
              omega
            have hOut_cl : ∀ y ∈ OutSet, π y ∈ OutSet := by
              intro y hy
              rw [Finset.mem_sdiff] at hy ⊢
              refine ⟨hRcl y hy.1, fun hpyW => ?_⟩
              have hback : π (π y) ∈ W.regionSet := by
                rw [Region.mem_regionSet_iff] at hpyW ⊢
                exact hW_closed (π y) hpyW
              rw [hM.invol y (Finset.mem_univ _)] at hback
              exact hy.2 hback
            have hOut_card : OutSet.card = (xs.1 - R.i) + (R.j - ((π xs).1 + 1)) := by
              rw [Finset.card_sdiff_of_subset hW_sub_R, Region.card_regionSet,
                Region.card_regionSet]
              unfold Region.size at hL ⊢
              dsimp only [W]
              omega
            have hOut_ge2 : 2 ≤ (xs.1 - R.i) + (R.j - ((π xs).1 + 1)) := by
              rw [← hOut_card]
              exact (hM.restrict (Finset.subset_univ _) hOut_cl).two_le_card
                (Finset.card_pos.mp (by omega))
            let spOut : ValidSplit m R :=
              ⟨(⟨xs.1, by have := R.hj; omega⟩, ⟨(π xs).1 + 1, by have := R.hj; omega⟩), by
                simp only [Region.IsValidSplit, h0, ↓reduceIte]; omega⟩
            have hspOut_r_eq : spOut.right = W := by
              unfold ValidSplit.right W
              simp only [spOut, h0, ↓reduceDIte]
              exact Region.mkRegion_eq_of_strict (by omega) (by omega) (by omega)
                (by have := R.hj; omega)
            have hspOut_l_sz : spOut.left.size = (xs.1 - R.i) + (R.j - ((π xs).1 + 1)) := by
              unfold ValidSplit.left
              simp only [spOut, h0, ↓reduceDIte, Region.size_mkRegion]
            have hspOut_l_le : spOut.left.size ≤ 2 * L / 3 := by
              unfold Region.size at hL; omega
            have hspOut_l_cl : ∀ y ∈ spOut.left.regionSet, π y ∈ spOut.left.regionSet := by
              intro y hy
              have hset : spOut.left.regionSet = OutSet := by
                ext z
                rw [Finset.mem_sdiff, ← spOut.union_eq, Finset.mem_union, hspOut_r_eq]
                constructor
                · intro hz
                  exact ⟨Or.inl hz, fun hzW =>
                    Finset.disjoint_left.mp spOut.disjoint hz (hspOut_r_eq.symm ▸ hzW)⟩
                · rintro ⟨hz | hz, hnot⟩
                  · exact hz
                  · exact absurd hz hnot
              rw [hset] at hy ⊢
              exact hOut_cl y hy
            obtain ⟨tOut⟩ := ih' spOut.left (by omega) hspOut_l_cl
            have htOut_h : targetHeight spOut.left ≤ 5 * splitLevels L + 3 := by
              have h1' := targetHeight_le_oneHole spOut.left
              have h2' := splitLevels_mono hspOut_l_le
              omega
            exact ⟨SplitTree.combine spOut htOut_h le_rfl tOut (hspOut_r_eq.symm ▸ tW)⟩
        · -- `BigStrad` is empty: every straddling arc has enclosed size `≤ 2 * L / 3`.
          obtain ⟨t⟩ := exists_splitTree_small_straddle hLge4 hM ih' R h0 (le_of_eq hL) hRcl
            fun x hx1 hx2 hpx1 hpx2 => by
              by_contra hgt
              push Not at hgt
              exact hBig ⟨x, by
                simp only [BigStrad, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hx1, hx2, hpx1, hpx2, hgt⟩⟩
          exact ⟨t.raise (by omega)⟩

/-- **Logarithmic-Height Balanced Split Tree Theorem**: for every `m ≥ 1` and every non-crossing
perfect matching `π` on `Fin (2 * m)`, there exists a split tree for `fullRegion m` of exact height
`depthLevels m = 5 * splitLevels (2 * m) ≤ 10 * Nat.log 2 (m + 2) + 10`. -/
theorem exists_splitTree_fullRegion {m : ℕ} (hm : 1 ≤ m) {π : Fin (2 * m) → Fin (2 * m)}
    (hM : IsNonCrossingMatching Finset.univ π) :
    Nonempty (SplitTree m π (depthLevels m) (Region.fullRegion m hm)) := by
  have hcl : ∀ x ∈ (Region.fullRegion m hm).regionSet, π x ∈ (Region.fullRegion m hm).regionSet :=
    fun x _ => by simp
  have htarget : targetHeight (Region.fullRegion m hm) = depthLevels m := by
    rw [targetHeight_eq_zeroHole rfl, Region.size_fullRegion, depthLevels]
  rw [← htarget]
  exact exists_splitTree_region hM (2 * m) (Region.fullRegion m hm)
    (Region.size_fullRegion m hm) hcl

end BalancedCuts

end SplitTree

end Cslib.Circuits.Arithmetic
