/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Geometry.Orthogonal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Bichromatic Disjoint Axis-Aligned Box Cover in $\mathbb{Z}^2$

Given two disjoint finite sets $R, B \subseteq \mathbb{Z}^2$ of red and blue integer lattice points
and a cardinality budget $k \in \mathbb{N}$, `BichromaticBoxCover` asks whether $R \cup B$ can be
covered by at most $k$ pairwise-disjoint closed axis-aligned integer boxes, each monochromatic with
respect to $R$ and $B$.

Any valid closed integer box cover can be shrunk to tight bounding boxes of the covered input
points without introducing intersections or losing coverage, restricting candidate boxes to the
$O(|R \cup B|^4)$ quadruples of input coordinates and placing `BichromaticBoxCover` in `NP` under
binary coordinate and budget encodings.

## Main definitions

* `ClosedIntBox`: closed axis-aligned integer lattice box $[x_1, x_2] \times [y_1, y_2]$.
* `BichromaticBoxCoverInstance`, `encBichromaticBoxCoverInstance`: binary-encoded problem instances
  consisting of red points, blue points, and a box-count bound.
* `HasBichromaticBoxCover`, `BichromaticBoxCover`: existence of a monochromatic pairwise-disjoint
  box cover within budget and the corresponding decision problem on disjoint point sets.

## Main results

* `BichromaticBoxCover_mem_NP`: `BichromaticBoxCover ∈ NP encBichromaticBoxCoverInstance`.
-/

public section

namespace Cslib.Complexity

open Cslib.Orthogonal Turing.MultiTapeTM ComputableInPolyTime

/-- Closed axis-aligned integer lattice box $[x_1, x_2] \times [y_1, y_2] \subseteq \mathbb{Z}^2$
with $x_1 \le x_2$ and $y_1 \le y_2$. -/
@[ext]
structure ClosedIntBox where
  /-- Left integer $x$-coordinate. -/
  xMin : ℤ
  /-- Right integer $x$-coordinate. -/
  xMax : ℤ
  /-- Bottom integer $y$-coordinate. -/
  yMin : ℤ
  /-- Top integer $y$-coordinate. -/
  yMax : ℤ
  /-- Nonempty horizontal interval $x_1 \le x_2$. -/
  xMin_le_xMax : xMin ≤ xMax
  /-- Nonempty vertical interval $y_1 \le y_2$. -/
  yMin_le_yMax : yMin ≤ yMax
  deriving DecidableEq, Repr

/-- Membership of an integer lattice point in `ClosedIntBox`. -/
@[expose] def ClosedIntBox.Contains (B : ClosedIntBox) (p : Point) : Prop :=
  B.xMin ≤ p.1 ∧ p.1 ≤ B.xMax ∧ B.yMin ≤ p.2 ∧ p.2 ≤ B.yMax

instance instDecidableClosedIntBoxContains (B : ClosedIntBox) (p : Point) :
    Decidable (B.Contains p) :=
  inferInstanceAs (Decidable (B.xMin ≤ p.1 ∧ p.1 ≤ B.xMax ∧ B.yMin ≤ p.2 ∧ p.2 ≤ B.yMax))

/-- Strict coordinate separation of two closed integer boxes along $x$ or $y$. -/
@[expose] def ClosedIntBox.DisjointBoxes (B₁ B₂ : ClosedIntBox) : Prop :=
  B₁.xMax < B₂.xMin ∨ B₂.xMax < B₁.xMin ∨ B₁.yMax < B₂.yMin ∨ B₂.yMax < B₁.yMin

instance instDecidableClosedIntBoxDisjointBoxes (B₁ B₂ : ClosedIntBox) :
    Decidable (ClosedIntBox.DisjointBoxes B₁ B₂) :=
  inferInstanceAs
    (Decidable (B₁.xMax < B₂.xMin ∨ B₂.xMax < B₁.xMin ∨ B₁.yMax < B₂.yMin ∨ B₂.yMax < B₁.yMin))

/-- Degenerate singleton box $[p_1, p_1] \times [p_2, p_2]$ around a lattice point $p$. -/
def ClosedIntBox.singleton (p : Point) : ClosedIntBox where
  xMin := p.1
  xMax := p.1
  yMin := p.2
  yMax := p.2
  xMin_le_xMax := le_rfl
  yMin_le_yMax := le_rfl

theorem ClosedIntBox.contains_singleton_iff (p q : Point) :
    (ClosedIntBox.singleton p).Contains q ↔ q = p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  simp only [ClosedIntBox.Contains, ClosedIntBox.singleton, Prod.mk.injEq]
  omega

theorem ClosedIntBox.disjointBoxes_singleton {p q : Point} (hpq : p ≠ q) :
    ClosedIntBox.DisjointBoxes (ClosedIntBox.singleton p) (ClosedIntBox.singleton q) := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  have hne : px ≠ qx ∨ py ≠ qy := by
    by_contra! h
    exact hpq (Prod.ext h.1 h.2)
  simp [ClosedIntBox.DisjointBoxes, ClosedIntBox.singleton]
  omega

/-- Instance of `BichromaticBoxCover` with binary-encoded integer lattice point lists and box-count
budget. -/
@[ext]
structure BichromaticBoxCoverInstance where
  /-- Listed red lattice points in $\mathbb{Z}^2$. -/
  redPoints : List Point
  /-- Listed blue lattice points in $\mathbb{Z}^2$. -/
  bluePoints : List Point
  /-- Upper bound $k$ on total monochromatic boxes. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `BichromaticBoxCoverInstance` (`encRoute` point lists and binary `bound`). -/
enc_structure encBichromaticBoxCoverInstance : BichromaticBoxCoverInstance where
  redPoints : encRoute, bluePoints : encRoute, bound : encNat

attribute [fun_prop] encBichromaticBoxCoverInstance_redPoints_polyTime
  encBichromaticBoxCoverInstance_bluePoints_polyTime
  encBichromaticBoxCoverInstance_bound_polyTime
  encBichromaticBoxCoverInstance_mk_polyTime

/-- Existence of pairwise-disjoint monochromatic red and blue closed integer boxes covering all
listed points within `x.bound` total boxes. -/
@[expose] def HasBichromaticBoxCover (x : BichromaticBoxCoverInstance) : Prop :=
  ∃ (redBoxes blueBoxes : Finset ClosedIntBox),
    (redBoxes : Set ClosedIntBox).Pairwise ClosedIntBox.DisjointBoxes ∧
    (blueBoxes : Set ClosedIntBox).Pairwise ClosedIntBox.DisjointBoxes ∧
    (∀ B₁ ∈ redBoxes, ∀ B₂ ∈ blueBoxes, ClosedIntBox.DisjointBoxes B₁ B₂) ∧
    (∀ B ∈ redBoxes, ∀ b ∈ x.bluePoints, ¬ B.Contains b) ∧
    (∀ B ∈ blueBoxes, ∀ r ∈ x.redPoints, ¬ B.Contains r) ∧
    (∀ r ∈ x.redPoints, ∃ B ∈ redBoxes, B.Contains r) ∧
    (∀ b ∈ x.bluePoints, ∃ B ∈ blueBoxes, B.Contains b) ∧
    redBoxes.card + blueBoxes.card ≤ x.bound

/-- Decision language `BichromaticBoxCover` on disjoint red and blue lattice point sets. -/
@[expose] def BichromaticBoxCover : Set BichromaticBoxCoverInstance :=
  {x | Disjoint x.redPoints.toFinset x.bluePoints.toFinset ∧ HasBichromaticBoxCover x}

private abbrev RawBox : Type := Point × Point

private abbrev RawColoredBox : Type := Bool × RawBox

private abbrev encRawBox : RawBox ↪ List Bool :=
  encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)

private abbrev encRawColoredBox : RawColoredBox ↪ List Bool :=
  encPair encBool encRawBox

private def rawBoxValid (b : RawBox) : Prop :=
  b.1.1 ≤ b.2.1 ∧ b.1.2 ≤ b.2.2

private instance instDecidableRawBoxValid (b : RawBox) : Decidable (rawBoxValid b) :=
  inferInstanceAs (Decidable (b.1.1 ≤ b.2.1 ∧ b.1.2 ≤ b.2.2))

private def rawBoxContains (b : RawBox) (p : Point) : Prop :=
  b.1.1 ≤ p.1 ∧ p.1 ≤ b.2.1 ∧ b.1.2 ≤ p.2 ∧ p.2 ≤ b.2.2

private instance instDecidableRawBoxContains (b : RawBox) (p : Point) :
    Decidable (rawBoxContains b p) :=
  inferInstanceAs (Decidable (b.1.1 ≤ p.1 ∧ p.1 ≤ b.2.1 ∧ b.1.2 ≤ p.2 ∧ p.2 ≤ b.2.2))

private def rawBoxDisjoint (b₁ b₂ : RawBox) : Prop :=
  b₁.2.1 < b₂.1.1 ∨ b₂.2.1 < b₁.1.1 ∨ b₁.2.2 < b₂.1.2 ∨ b₂.2.2 < b₁.1.2

private instance instDecidableRawBoxDisjoint (b₁ b₂ : RawBox) :
    Decidable (rawBoxDisjoint b₁ b₂) :=
  inferInstanceAs
    (Decidable (b₁.2.1 < b₂.1.1 ∨ b₂.2.1 < b₁.1.1 ∨ b₁.2.2 < b₂.1.2 ∨ b₂.2.2 < b₁.1.2))

private def toClosedIntBoxD (b : RawBox) : ClosedIntBox :=
  if h : rawBoxValid b then
    ⟨b.1.1, b.2.1, b.1.2, b.2.2, h.1, h.2⟩
  else
    ClosedIntBox.singleton (0, 0)

private def ofClosedIntBox (B : ClosedIntBox) : RawBox :=
  ((B.xMin, B.yMin), (B.xMax, B.yMax))

private theorem rawBoxValid_ofClosedIntBox (B : ClosedIntBox) :
    rawBoxValid (ofClosedIntBox B) :=
  ⟨B.xMin_le_xMax, B.yMin_le_yMax⟩

private theorem toClosedIntBoxD_contains_iff {b : RawBox} (hb : rawBoxValid b) (p : Point) :
    (toClosedIntBoxD b).Contains p ↔ rawBoxContains b p := by
  have heq : toClosedIntBoxD b = ⟨b.1.1, b.2.1, b.1.2, b.2.2, hb.1, hb.2⟩ :=
    dite_eq_left_of_eq_true (eq_true hb)
  rw [heq]
  rfl

private theorem toClosedIntBoxD_disjointBoxes_iff {b₁ b₂ : RawBox}
    (hb₁ : rawBoxValid b₁) (hb₂ : rawBoxValid b₂) :
    ClosedIntBox.DisjointBoxes (toClosedIntBoxD b₁) (toClosedIntBoxD b₂) ↔
      rawBoxDisjoint b₁ b₂ := by
  have heq₁ : toClosedIntBoxD b₁ = ⟨b₁.1.1, b₁.2.1, b₁.1.2, b₁.2.2, hb₁.1, hb₁.2⟩ :=
    dite_eq_left_of_eq_true (eq_true hb₁)
  have heq₂ : toClosedIntBoxD b₂ = ⟨b₂.1.1, b₂.2.1, b₂.1.2, b₂.2.2, hb₂.1, hb₂.2⟩ :=
    dite_eq_left_of_eq_true (eq_true hb₂)
  rw [heq₁, heq₂]
  rfl

private theorem rawBoxContains_ofClosedIntBox_iff (B : ClosedIntBox) (p : Point) :
    rawBoxContains (ofClosedIntBox B) p ↔ B.Contains p :=
  Iff.rfl

private theorem rawBoxDisjoint_ofClosedIntBox_iff (B₁ B₂ : ClosedIntBox) :
    rawBoxDisjoint (ofClosedIntBox B₁) (ofClosedIntBox B₂) ↔ ClosedIntBox.DisjointBoxes B₁ B₂ :=
  Iff.rfl

private def rawBoxesOfPoints (pts : List Point) : List RawBox :=
  pts.flatMap fun px1 ↦
    pts.flatMap fun py1 ↦
      pts.flatMap fun px2 ↦
        pts.map fun py2 ↦ ((px1.1, py1.2), (px2.1, py2.2))

private def candidateBoxes (x : BichromaticBoxCoverInstance) : List RawColoredBox :=
  let r := rawBoxesOfPoints (x.redPoints ++ x.bluePoints)
  (r.map fun b ↦ (true, b)) ++ (r.map fun b ↦ (false, b))

private theorem mem_rawBoxesOfPoints_iff {pts : List Point} {b : RawBox} :
    b ∈ rawBoxesOfPoints pts ↔
      ∃ px1 ∈ pts, ∃ py1 ∈ pts, ∃ px2 ∈ pts, ∃ py2 ∈ pts,
        b = ((px1.1, py1.2), (px2.1, py2.2)) := by
  simp only [rawBoxesOfPoints, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨px1, h1, py1, h2, px2, h3, py2, h4, rfl⟩
    exact ⟨px1, h1, py1, h2, px2, h3, py2, h4, rfl⟩
  · rintro ⟨px1, h1, py1, h2, px2, h3, py2, h4, rfl⟩
    exact ⟨px1, h1, py1, h2, px2, h3, py2, h4, rfl⟩

private def redPts (x : BichromaticBoxCoverInstance) : List (ℤ × ℤ) := x.redPoints

private def bluePts (x : BichromaticBoxCoverInstance) : List (ℤ × ℤ) := x.bluePoints

private theorem computableInPolyTime_redPts {α : Type} {enc : α ↪ List Bool}
    {f : α → BichromaticBoxCoverInstance}
    (hf : ComputableInPolyTime f enc encBichromaticBoxCoverInstance) :
    ComputableInPolyTime (fun a ↦ redPts (f a)) enc (encList (encPair encIntBin encIntBin)) := by
  have h := encBichromaticBoxCoverInstance_redPoints_polyTime hf
  unfold encRoute encPoint at h
  exact h

private theorem computableInPolyTime_bluePts {α : Type} {enc : α ↪ List Bool}
    {f : α → BichromaticBoxCoverInstance}
    (hf : ComputableInPolyTime f enc encBichromaticBoxCoverInstance) :
    ComputableInPolyTime (fun a ↦ bluePts (f a)) enc (encList (encPair encIntBin encIntBin)) := by
  have h := encBichromaticBoxCoverInstance_bluePoints_polyTime hf
  unfold encRoute encPoint at h
  exact h

attribute [local fun_prop] computableInPolyTime_redPts computableInPolyTime_bluePts

private def checkColoredBoxes (p : BichromaticBoxCoverInstance × List RawColoredBox) : Bool :=
  ((redPts p.1).all fun r ↦ decide (r ∉ bluePts p.1)) &&
  (p.2.all fun c ↦ decide (c.2.1.1 ≤ c.2.2.1 ∧ c.2.1.2 ≤ c.2.2.2)) &&
  decide (p.2.length ≤ p.1.bound) &&
  (p.2.all fun c₁ ↦ p.2.all fun c₂ ↦
    decide (c₁ = c₂ ∨
      c₁.2.2.1 < c₂.2.1.1 ∨ c₂.2.2.1 < c₁.2.1.1 ∨
      c₁.2.2.2 < c₂.2.1.2 ∨ c₂.2.2.2 < c₁.2.1.2)) &&
  (p.2.all fun c ↦
    if c.1 then
      (bluePts p.1).all fun b ↦ decide ¬ (c.2.1.1 ≤ b.1 ∧ b.1 ≤ c.2.2.1 ∧
        c.2.1.2 ≤ b.2 ∧ b.2 ≤ c.2.2.2)
    else
      (redPts p.1).all fun r ↦ decide ¬ (c.2.1.1 ≤ r.1 ∧ r.1 ≤ c.2.2.1 ∧
        c.2.1.2 ≤ r.2 ∧ r.2 ≤ c.2.2.2)) &&
  ((redPts p.1).all fun r ↦ p.2.any fun c ↦
    c.1 && decide (c.2.1.1 ≤ r.1 ∧ r.1 ≤ c.2.2.1 ∧ c.2.1.2 ≤ r.2 ∧ r.2 ≤ c.2.2.2)) &&
  ((bluePts p.1).all fun b ↦ p.2.any fun c ↦
    (!c.1) && decide (c.2.1.1 ≤ b.1 ∧ b.1 ≤ c.2.2.1 ∧ c.2.1.2 ≤ b.2 ∧ b.2 ≤ c.2.2.2))

private def IsValidColoredSubset (x : BichromaticBoxCoverInstance)
    (S : Finset RawColoredBox) : Prop :=
  Disjoint x.redPoints.toFinset x.bluePoints.toFinset ∧
  (∀ c ∈ S, rawBoxValid c.2) ∧
  S.card ≤ x.bound ∧
  (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → rawBoxDisjoint c₁.2 c₂.2) ∧
  (∀ c ∈ S, c.1 = true → ∀ b ∈ x.bluePoints, ¬ rawBoxContains c.2 b) ∧
  (∀ c ∈ S, c.1 = false → ∀ r ∈ x.redPoints, ¬ rawBoxContains c.2 r) ∧
  (∀ r ∈ x.redPoints, ∃ c ∈ S, c.1 = true ∧ rawBoxContains c.2 r) ∧
  (∀ b ∈ x.bluePoints, ∃ c ∈ S, c.1 = false ∧ rawBoxContains c.2 b)

private theorem computableInPolyTime_candidateBoxes :
    ComputableInPolyTime candidateBoxes
      encBichromaticBoxCoverInstance (encList encRawColoredBox) := by
  have hpts : ComputableInPolyTime
      (fun x : BichromaticBoxCoverInstance ↦ x.redPoints ++ x.bluePoints)
      encBichromaticBoxCoverInstance (encList (encPair encIntBin encIntBin)) :=
    listAppend' (computableInPolyTime_redPts ComputableInPolyTime.id')
      (computableInPolyTime_bluePts ComputableInPolyTime.id')
  have hraw : ComputableInPolyTime
      (fun x : BichromaticBoxCoverInstance ↦ rawBoxesOfPoints (x.redPoints ++ x.bluePoints))
      encBichromaticBoxCoverInstance (encList encRawBox) := by
    have h0 : ComputableInPolyTime rawBoxesOfPoints
        (encList (encPair encIntBin encIntBin)) (encList encRawBox) := by
      unfold rawBoxesOfPoints
      fun_prop
    exact h0.comp hpts
  unfold candidateBoxes
  dsimp only
  fun_prop

private theorem computableInPolyTime_len_le_bound :
    ComputableInPolyTime
      (fun p : BichromaticBoxCoverInstance × List RawColoredBox ↦ decide (p.2.length ≤ p.1.bound))
      (encWithEntries encBichromaticBoxCoverInstance encRawColoredBox) encBool := by
  have hlen : ComputableInPolyTime
      (fun p : BichromaticBoxCoverInstance × List RawColoredBox ↦ p.2.length)
      (encWithEntries encBichromaticBoxCoverInstance encRawColoredBox) encNat :=
    unary_to_binary.comp (by unfold encWithEntries; fun_prop)
  have hbd : ComputableInPolyTime
      (fun p : BichromaticBoxCoverInstance × List RawColoredBox ↦ p.1.bound)
      (encWithEntries encBichromaticBoxCoverInstance encRawColoredBox) encNat := by
    unfold encWithEntries
    fun_prop
  exact binary_le' hlen hbd

attribute [local fun_prop] computableInPolyTime_len_le_bound

private theorem computableInPolyTime_checkColoredBoxes :
    ComputableInPolyTime checkColoredBoxes
      (encWithEntries encBichromaticBoxCoverInstance encRawColoredBox) encBool := by
  unfold checkColoredBoxes encWithEntries
  fun_prop

private theorem checkColoredBoxes_iff (x : BichromaticBoxCoverInstance)
    (l : List RawColoredBox) (hnodup : l.Nodup) :
    checkColoredBoxes (x, l) = true ↔ IsValidColoredSubset x l.toFinset := by
  simp only [checkColoredBoxes, redPts, bluePts, IsValidColoredSubset, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_toFinset, Finset.disjoint_left,
    List.card_toFinset, hnodup.dedup]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨⟨hdisj, hval⟩, hlen⟩, hpw⟩, hpure⟩, hcovr⟩, hcovb⟩
    refine ⟨fun p hp hpb ↦ of_decide_eq_true (hdisj p hp) hpb, hval, hlen, ?_, ?_, ?_, ?_, ?_⟩
    · intro c₁ hc₁ c₂ hc₂ hne
      exact (hpw c₁ hc₁ c₂ hc₂).resolve_left hne
    · intro c hc hct b hb
      have hp := hpure c hc
      rw [hct] at hp
      simp only [↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hp
      exact hp b hb
    · intro c hc hcf r hr
      have hp := hpure c hc
      rw [hcf] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hp
      exact hp r hr
    · exact hcovr
    · intro b hb
      obtain ⟨c, hc, hcb, hcont⟩ := hcovb b hb
      have hcf : c.1 = false := by cases h : c.1 <;> simp_all
      exact ⟨c, hc, hcf, hcont⟩
  · rintro ⟨hdisj, hval, hlen, hpw, hpurer, hpureb, hcovr, hcovb⟩
    refine ⟨⟨⟨⟨⟨⟨fun p hp ↦ decide_eq_true fun hpb ↦ hdisj hp hpb, hval⟩, hlen⟩, ?_⟩, ?_⟩,
      hcovr⟩, ?_⟩
    · intro c₁ hc₁ c₂ hc₂
      by_cases h : c₁ = c₂
      · exact Or.inl h
      · exact Or.inr (hpw c₁ hc₁ c₂ hc₂ h)
    · intro c hc
      cases hct : c.1
      · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
        exact hpureb c hc hct
      · simp only [↓reduceIte, List.all_eq_true, decide_eq_true_eq]
        exact hpurer c hc hct
    · intro b hb
      obtain ⟨c, hc, hcf, hcont⟩ := hcovb b hb
      exact ⟨c, hc, by simp [hcf], hcont⟩

private def shrinkBoxToPoints (pts : Finset Point) (B : ClosedIntBox)
    (hne : (pts.filter B.Contains).Nonempty) : ClosedIntBox where
  xMin := (pts.filter B.Contains).inf' hne Prod.fst
  xMax := (pts.filter B.Contains).sup' hne Prod.fst
  yMin := (pts.filter B.Contains).inf' hne Prod.snd
  yMax := (pts.filter B.Contains).sup' hne Prod.snd
  xMin_le_xMax := Finset.le_sup'_of_le _ hne.choose_spec (Finset.inf'_le _ hne.choose_spec)
  yMin_le_yMax := Finset.le_sup'_of_le _ hne.choose_spec (Finset.inf'_le _ hne.choose_spec)

private theorem shrinkBoxToPoints_subset {pts : Finset Point} {B : ClosedIntBox}
    (hne : (pts.filter B.Contains).Nonempty) {p : Point}
    (hp : (shrinkBoxToPoints pts B hne).Contains p) :
    B.Contains p := by
  have hx1 : B.xMin ≤ (pts.filter B.Contains).inf' hne Prod.fst :=
    Finset.le_inf' hne Prod.fst fun q hq ↦ (Finset.mem_filter.mp hq).2.1
  have hx2 : (pts.filter B.Contains).sup' hne Prod.fst ≤ B.xMax :=
    Finset.sup'_le hne Prod.fst fun q hq ↦ (Finset.mem_filter.mp hq).2.2.1
  have hy1 : B.yMin ≤ (pts.filter B.Contains).inf' hne Prod.snd :=
    Finset.le_inf' hne Prod.snd fun q hq ↦ (Finset.mem_filter.mp hq).2.2.2.1
  have hy2 : (pts.filter B.Contains).sup' hne Prod.snd ≤ B.yMax :=
    Finset.sup'_le hne Prod.snd fun q hq ↦ (Finset.mem_filter.mp hq).2.2.2.2
  exact ⟨hx1.trans hp.1, hp.2.1.trans hx2, hy1.trans hp.2.2.1, hp.2.2.2.trans hy2⟩

private theorem mem_shrinkBoxToPoints {pts : Finset Point} {B : ClosedIntBox}
    (hne : (pts.filter B.Contains).Nonempty) {q : Point} (hqQ : q ∈ pts) (hqB : B.Contains q) :
    (shrinkBoxToPoints pts B hne).Contains q := by
  have hmem : q ∈ pts.filter B.Contains := Finset.mem_filter.mpr ⟨hqQ, hqB⟩
  exact ⟨Finset.inf'_le _ hmem, Finset.le_sup'_of_le _ hmem le_rfl,
    Finset.inf'_le _ hmem, Finset.le_sup'_of_le _ hmem le_rfl⟩

private theorem ofClosedIntBox_shrink_mem_rawBoxesOfPoints {pts : List Point} {Q : Finset Point}
    (hQ : ∀ q ∈ Q, q ∈ pts) {B : ClosedIntBox} (hne : (Q.filter B.Contains).Nonempty) :
    ofClosedIntBox (shrinkBoxToPoints Q B hne) ∈ rawBoxesOfPoints pts := by
  obtain ⟨qx1, hqx1, hx1eq⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
  obtain ⟨qx2, hqx2, hx2eq⟩ := Finset.exists_mem_eq_sup' hne Prod.fst
  obtain ⟨qy1, hqy1, hy1eq⟩ := Finset.exists_mem_eq_inf' hne Prod.snd
  obtain ⟨qy2, hqy2, hy2eq⟩ := Finset.exists_mem_eq_sup' hne Prod.snd
  rw [mem_rawBoxesOfPoints_iff]
  refine ⟨qx1, hQ qx1 (Finset.mem_filter.mp hqx1).1,
    qy1, hQ qy1 (Finset.mem_filter.mp hqy1).1,
    qx2, hQ qx2 (Finset.mem_filter.mp hqx2).1,
    qy2, hQ qy2 (Finset.mem_filter.mp hqy2).1, ?_⟩
  simp only [ofClosedIntBox, shrinkBoxToPoints, hx1eq, hx2eq, hy1eq, hy2eq]

private theorem disjointBoxes_mono {A₁ A₂ B₁ B₂ : ClosedIntBox}
    (h₁ : ∀ p, A₁.Contains p → B₁.Contains p)
    (h₂ : ∀ p, A₂.Contains p → B₂.Contains p)
    (hdisj : ClosedIntBox.DisjointBoxes B₁ B₂) :
    ClosedIntBox.DisjointBoxes A₁ A₂ := by
  by_contra hnot
  simp only [ClosedIntBox.DisjointBoxes, not_or, not_lt] at hnot
  obtain ⟨hx12, hx21, hy12, hy21⟩ := hnot
  let p : Point := (max A₁.xMin A₂.xMin, max A₁.yMin A₂.yMin)
  have hp₁ : B₁.Contains p := h₁ p
    ⟨le_max_left _ _, max_le A₁.xMin_le_xMax hx12, le_max_left _ _, max_le A₁.yMin_le_yMax hy12⟩
  have hp₂ : B₂.Contains p := h₂ p
    ⟨le_max_right _ _, max_le hx21 A₂.xMin_le_xMax, le_max_right _ _, max_le hy21 A₂.yMin_le_yMax⟩
  rcases hdisj with h | h | h | h <;>
    simp only [ClosedIntBox.Contains] at hp₁ hp₂ <;> omega

private theorem exists_validColoredSubset_iff (x : BichromaticBoxCoverInstance) :
    (∃ S : Finset RawColoredBox,
      (∀ v ∈ S, v ∈ candidateBoxes x) ∧ IsValidColoredSubset x S) ↔ x ∈ BichromaticBoxCover := by
  classical
  rw [BichromaticBoxCover, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, _, hdisj, hval, hcard, hpw, hpurer, hpureb, hcovr, hcovb⟩
    refine ⟨hdisj, ?_⟩
    let S_red := S.filter fun c ↦ c.1 = true
    let S_blue := S.filter fun c ↦ c.1 = false
    let redBoxes := S_red.image fun c ↦ toClosedIntBoxD c.2
    let blueBoxes := S_blue.image fun c ↦ toClosedIntBoxD c.2
    refine ⟨redBoxes, blueBoxes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B₁ h₁ B₂ h₂ hne
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc₁S := (Finset.mem_filter.mp hc₁).1
      have hc₂S := (Finset.mem_filter.mp hc₂).1
      have hne_c : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
      exact (toClosedIntBoxD_disjointBoxes_iff (hval c₁ hc₁S) (hval c₂ hc₂S)).mpr
        (hpw c₁ hc₁S c₂ hc₂S hne_c)
    · intro B₁ h₁ B₂ h₂ hne
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc₁S := (Finset.mem_filter.mp hc₁).1
      have hc₂S := (Finset.mem_filter.mp hc₂).1
      have hne_c : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
      exact (toClosedIntBoxD_disjointBoxes_iff (hval c₁ hc₁S) (hval c₂ hc₂S)).mpr
        (hpw c₁ hc₁S c₂ hc₂S hne_c)
    · intro B₁ h₁ B₂ h₂
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨hc₁S, ht₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂S, hf₂⟩ := Finset.mem_filter.mp hc₂
      have hne_c : c₁ ≠ c₂ := fun h ↦ by
        have := ht₁.symm.trans ((congrArg Prod.fst h).trans hf₂)
        cases this
      exact (toClosedIntBoxD_disjointBoxes_iff (hval c₁ hc₁S) (hval c₂ hc₂S)).mpr
        (hpw c₁ hc₁S c₂ hc₂S hne_c)
    · intro B hB b hb hcont
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hcS, hct⟩ := Finset.mem_filter.mp hc
      exact hpurer c hcS hct b hb ((toClosedIntBoxD_contains_iff (hval c hcS) b).mp hcont)
    · intro B hB r hr hcont
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hcS, hcf⟩ := Finset.mem_filter.mp hc
      exact hpureb c hcS hcf r hr ((toClosedIntBoxD_contains_iff (hval c hcS) r).mp hcont)
    · intro r hr
      obtain ⟨c, hcS, hct, hcont⟩ := hcovr r hr
      exact ⟨toClosedIntBoxD c.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcS, hct⟩),
        (toClosedIntBoxD_contains_iff (hval c hcS) r).mpr hcont⟩
    · intro b hb
      obtain ⟨c, hcS, hcf, hcont⟩ := hcovb b hb
      exact ⟨toClosedIntBoxD c.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcS, hcf⟩),
        (toClosedIntBoxD_contains_iff (hval c hcS) b).mpr hcont⟩
    · have hdisj_rb : Disjoint S_red S_blue := by
        rw [Finset.disjoint_left]
        intro c h₁ h₂
        have ht := (Finset.mem_filter.mp h₁).2
        have hf := (Finset.mem_filter.mp h₂).2
        rw [ht] at hf
        cases hf
      calc
        redBoxes.card + blueBoxes.card
            ≤ S_red.card + S_blue.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (S_red ∪ S_blue).card := (Finset.card_union_of_disjoint hdisj_rb).symm
        _ ≤ S.card := Finset.card_le_card
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        _ ≤ x.bound := hcard
  · rintro ⟨hdisj, redBoxes, blueBoxes, hpr, hpb, hprb, havr, havb, hcovr, hcovb, hcard⟩
    let Rpts := x.redPoints.toFinset
    let Bpts := x.bluePoints.toFinset
    let redActive := redBoxes.filter fun B ↦ (Rpts.filter B.Contains).Nonempty
    let blueActive := blueBoxes.filter fun B ↦ (Bpts.filter B.Contains).Nonempty
    let shrinkR (B : ClosedIntBox) : ClosedIntBox :=
      if h : (Rpts.filter B.Contains).Nonempty then shrinkBoxToPoints Rpts B h
      else ClosedIntBox.singleton (0, 0)
    let shrinkB (B : ClosedIntBox) : ClosedIntBox :=
      if h : (Bpts.filter B.Contains).Nonempty then shrinkBoxToPoints Bpts B h
      else ClosedIntBox.singleton (0, 0)
    have hshrinkR : ∀ {B : ClosedIntBox} (h : (Rpts.filter B.Contains).Nonempty),
        shrinkR B = shrinkBoxToPoints Rpts B h := fun h ↦ dite_eq_left_of_eq_true (eq_true h)
    have hshrinkB : ∀ {B : ClosedIntBox} (h : (Bpts.filter B.Contains).Nonempty),
        shrinkB B = shrinkBoxToPoints Bpts B h := fun h ↦ dite_eq_left_of_eq_true (eq_true h)
    let S_red : Finset RawColoredBox := redActive.image fun B ↦ (true, ofClosedIntBox (shrinkR B))
    let S_blue : Finset RawColoredBox :=
      blueActive.image fun B ↦ (false, ofClosedIntBox (shrinkB B))
    refine ⟨S_red ∪ S_blue, ?_, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [candidateBoxes, List.mem_append, List.mem_map]
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨_, hne⟩ := Finset.mem_filter.mp hB
        left
        refine ⟨ofClosedIntBox (shrinkR B), ?_, rfl⟩
        rw [hshrinkR hne]
        exact ofClosedIntBox_shrink_mem_rawBoxesOfPoints
          (fun q hq ↦ List.mem_append_left _ (List.mem_toFinset.mp hq)) hne
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨_, hne⟩ := Finset.mem_filter.mp hB
        right
        refine ⟨ofClosedIntBox (shrinkB B), ?_, rfl⟩
        rw [hshrinkB hne]
        exact ofClosedIntBox_shrink_mem_rawBoxesOfPoints
          (fun q hq ↦ List.mem_append_right _ (List.mem_toFinset.mp hq)) hne
    · intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
        exact rawBoxValid_ofClosedIntBox _
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
        exact rawBoxValid_ofClosedIntBox _
    · calc
        (S_red ∪ S_blue).card ≤ S_red.card + S_blue.card := Finset.card_union_le _ _
        _ ≤ redActive.card + blueActive.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ redBoxes.card + blueBoxes.card :=
          Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
        _ ≤ x.bound := hcard
    · intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_union.mp hc₁ with hc₁ | hc₁ <;>
        rcases Finset.mem_union.mp hc₂ with hc₂ | hc₂
      · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hc₂
        obtain ⟨hB₁M, hne₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨hB₂M, hne₂⟩ := Finset.mem_filter.mp hB₂
        have hBne : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
        rw [rawBoxDisjoint_ofClosedIntBox_iff, hshrinkR hne₁, hshrinkR hne₂]
        exact disjointBoxes_mono (fun _ ↦ shrinkBoxToPoints_subset hne₁)
          (fun _ ↦ shrinkBoxToPoints_subset hne₂) (hpr hB₁M hB₂M hBne)
      · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hc₂
        obtain ⟨hB₁M, hne₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨hB₂M, hne₂⟩ := Finset.mem_filter.mp hB₂
        rw [rawBoxDisjoint_ofClosedIntBox_iff, hshrinkR hne₁, hshrinkB hne₂]
        exact disjointBoxes_mono (fun _ ↦ shrinkBoxToPoints_subset hne₁)
          (fun _ ↦ shrinkBoxToPoints_subset hne₂) (hprb B₁ hB₁M B₂ hB₂M)
      · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hc₂
        obtain ⟨hB₁M, hne₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨hB₂M, hne₂⟩ := Finset.mem_filter.mp hB₂
        rw [rawBoxDisjoint_ofClosedIntBox_iff, hshrinkB hne₁, hshrinkR hne₂]
        have hd := disjointBoxes_mono (fun _ ↦ shrinkBoxToPoints_subset hne₂)
          (fun _ ↦ shrinkBoxToPoints_subset hne₁) (hprb B₂ hB₂M B₁ hB₁M)
        simp only [ClosedIntBox.DisjointBoxes] at hd ⊢
        tauto
      · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hc₂
        obtain ⟨hB₁M, hne₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨hB₂M, hne₂⟩ := Finset.mem_filter.mp hB₂
        have hBne : B₁ ≠ B₂ := fun h ↦ hne (by rw [h])
        rw [rawBoxDisjoint_ofClosedIntBox_iff, hshrinkB hne₁, hshrinkB hne₂]
        exact disjointBoxes_mono (fun _ ↦ shrinkBoxToPoints_subset hne₁)
          (fun _ ↦ shrinkBoxToPoints_subset hne₂) (hpb hB₁M hB₂M hBne)
    · intro c hc hct b hb hcont
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hBM, hne⟩ := Finset.mem_filter.mp hB
        rw [rawBoxContains_ofClosedIntBox_iff, hshrinkR hne] at hcont
        exact havr B hBM b hb (shrinkBoxToPoints_subset hne hcont)
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
        cases hct
    · intro c hc hcf r hr hcont
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hc
        cases hcf
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hBM, hne⟩ := Finset.mem_filter.mp hB
        rw [rawBoxContains_ofClosedIntBox_iff, hshrinkB hne] at hcont
        exact havb B hBM r hr (shrinkBoxToPoints_subset hne hcont)
    · intro r hr
      obtain ⟨B, hBM, hBr⟩ := hcovr r hr
      have hrR : r ∈ Rpts := List.mem_toFinset.mpr hr
      have hne : (Rpts.filter B.Contains).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hrR, hBr⟩⟩
      refine ⟨(true, ofClosedIntBox (shrinkR B)),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBM, hne⟩)),
        rfl, ?_⟩
      rw [rawBoxContains_ofClosedIntBox_iff, hshrinkR hne]
      exact mem_shrinkBoxToPoints hne hrR hBr
    · intro b hb
      obtain ⟨B, hBM, hBb⟩ := hcovb b hb
      have hbB : b ∈ Bpts := List.mem_toFinset.mpr hb
      have hne : (Bpts.filter B.Contains).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbB, hBb⟩⟩
      refine ⟨(false, ofClosedIntBox (shrinkB B)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBM, hne⟩)),
        rfl, ?_⟩
      rw [rawBoxContains_ofClosedIntBox_iff, hshrinkB hne]
      exact mem_shrinkBoxToPoints hne hbB hBb

/-- `BichromaticBoxCover` belongs to `NP` under binary coordinate and budget encodings. -/
theorem BichromaticBoxCover_mem_NP :
    BichromaticBoxCover ∈ NP encBichromaticBoxCoverInstance := by
  have hmem := mem_NP_of_subsetWitness computableInPolyTime_candidateBoxes
    computableInPolyTime_checkColoredBoxes fun x l hnodup _ ↦ checkColoredBoxes_iff x l hnodup
  have hset : {x : BichromaticBoxCoverInstance | ∃ S : Finset RawColoredBox,
      (∀ v ∈ S, v ∈ candidateBoxes x) ∧ IsValidColoredSubset x S} = BichromaticBoxCover :=
    Set.ext exists_validColoredSubset_iff
  rwa [hset] at hmem

end Cslib.Complexity
