module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Sort
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Linarith

/-!
# Symmetric Boolean Delta-Matroids and Finite-Arity Degree Constraints

Characterizes symmetric Boolean relations (sets of binary tuples determined by Hamming weight)
that satisfy the delta-matroid symmetric exchange axiom.

A finite-arity degree constraint pairs an arity `n` with a nonempty finite set of feasible
Hamming weights `D ⊆ {0, …, n}`. Its associated symmetric Boolean relation consists of all bit
strings in `Fin n → Bool` whose Hamming weight belongs to `D`.

## Main definitions

* `CslibFrontier.DegreeConstraint`: nonempty subset of `{0, …, n}` equipped with explicit arity `n`.
* `CslibFrontier.DegreeConstraint.HasGapAt`, `CslibFrontier.DegreeConstraint.HasGap`,
  `CslibFrontier.DegreeConstraint.HasMaxGapLeOne`: gaps between consecutive feasible weights.
* `CslibFrontier.DegreeConstraint.IsInterval`, `CslibFrontier.DegreeConstraint.IsParityInterval`:
  contiguous and constant-parity weight intervals.
* `CslibFrontier.DegreeConstraint.toBitStringRel`: symmetric Boolean relation of a degree
  constraint.
* `CslibFrontier.DegreeConstraint.canonicalBitString`: canonical prefix bit string of a given
  Hamming weight.

## Main results

* `CslibFrontier.DegreeConstraint.hasMaxGapLeOne_iff_no_double_hole`: equivalence between max gap
  at most `1` and absence of two consecutive forbidden weights between feasible weights.
* `CslibFrontier.DegreeConstraint.same_gap_iff_isInterval_or_isParityInterval`: a constraint with
  max gap at most `1` has uniform gap length (`0` or `1`) if and only if it is an interval or a
  parity interval.
* `CslibFrontier.DegreeConstraint.isDeltaMatroid_toBitStringRel_iff`: a symmetric Boolean relation
  is a delta-matroid if and only if every gap between consecutive feasible weights has length at
  most `1`.
* `CslibFrontier.degree_symmDiff_mod_two`: degree parity in the symmetric difference of two simple
  graphs.
-/

public section

open Finset
open scoped symmDiff

namespace CslibFrontier

/-- A finite-arity degree constraint `D` of arity `n`, consisting of a nonempty subset `degrees` of
`{0, 1, …, n}`. -/
@[ext]
structure DegreeConstraint where
  /-- Arity (maximum weight) of the constraint. -/
  arity : ℕ
  /-- Nonempty finite set of feasible weights in `{0, …, arity}`. -/
  degrees : Finset ℕ
  /-- Every feasible weight is bounded by `arity`. -/
  degrees_subset : ∀ d ∈ degrees, d ≤ arity
  /-- At least one feasible weight exists. -/
  nonempty : degrees.Nonempty
  deriving DecidableEq

namespace DegreeConstraint

instance instInhabited : Inhabited DegreeConstraint :=
  ⟨{ arity := 0, degrees := {0}, degrees_subset := by simp, nonempty := singleton_nonempty 0 }⟩

/-- A constraint `D` has a gap of length `k` starting at `p` if `p ∈ D`, `p + k + 1 ∈ D`, and none
of `p + 1, …, p + k` belong to `D`. -/
@[expose]
def HasGapAt (D : DegreeConstraint) (k p : ℕ) : Prop :=
  p ∈ D.degrees ∧ (p + k + 1) ∈ D.degrees ∧ ∀ j, 1 ≤ j → j ≤ k → (p + j) ∉ D.degrees

/-- A constraint `D` has a gap of length `k` if it has a gap of length `k` at some `p`. -/
@[expose]
def HasGap (D : DegreeConstraint) (k : ℕ) : Prop :=
  ∃ p, D.HasGapAt k p

/-- Every gap of `D` has length at most `1`. -/
@[expose]
def HasMaxGapLeOne (D : DegreeConstraint) : Prop :=
  ∀ k, D.HasGap k → k ≤ 1

/-- An interval weight constraint `{g, g + 1, …, f}` with `0 ≤ g ≤ f ≤ arity`. -/
@[expose]
def IsInterval (D : DegreeConstraint) : Prop :=
  ∃ g f : ℕ, g ≤ f ∧ f ≤ D.arity ∧ D.degrees = Icc g f

/-- A parity-interval weight constraint `{g, g + 2, …, f}` with `0 ≤ g ≤ f ≤ arity` and
`g % 2 = f % 2`. -/
@[expose]
def IsParityInterval (D : DegreeConstraint) : Prop :=
  ∃ g f : ℕ, g ≤ f ∧ f ≤ D.arity ∧ g % 2 = f % 2 ∧
    D.degrees = (Icc g f).filter (fun d ↦ d % 2 = g % 2)

/-- A degree constraint `D` has max gap at most `1` if and only if no two consecutive integers
strictly between two feasible weights are both omitted. -/
theorem hasMaxGapLeOne_iff_no_double_hole (D : DegreeConstraint) :
    D.HasMaxGapLeOne ↔
      ∀ a ∈ D.degrees, ∀ b ∈ D.degrees, ∀ m, a < m → m + 1 < b →
        m ∈ D.degrees ∨ (m + 1) ∈ D.degrees := by
  constructor
  · intro hgap a ha b hb m ham hmb
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hm1, hm2⟩
    let Low := D.degrees.filter (fun x ↦ x < m)
    have hLow : Low.Nonempty := ⟨a, mem_filter.mpr ⟨ha, ham⟩⟩
    let p := Low.max' hLow
    obtain ⟨hpD, hpm⟩ := mem_filter.mp (max'_mem Low hLow)
    let High := D.degrees.filter (fun x ↦ m + 1 < x)
    have hHigh : High.Nonempty := ⟨b, mem_filter.mpr ⟨hb, hmb⟩⟩
    let q := High.min' hHigh
    obtain ⟨hqD, hmq⟩ := mem_filter.mp (min'_mem High hHigh)
    have hgap_pq : D.HasGapAt (q - p - 1) p := by
      refine ⟨hpD, ?_, ?_⟩
      · have : p + (q - p - 1) + 1 = q := by omega
        rwa [this]
      · intro j hj1 hjk hmem
        by_cases hlt : p + j < m
        · have := le_max' Low (p + j) (mem_filter.mpr ⟨hmem, hlt⟩)
          omega
        · by_cases heq1 : p + j = m
          · exact hm1 (heq1 ▸ hmem)
          · by_cases heq2 : p + j = m + 1
            · exact hm2 (heq2 ▸ hmem)
            · have := min'_le High (p + j) (mem_filter.mpr ⟨hmem, by omega⟩)
              omega
    have hle := hgap (q - p - 1) ⟨p, hgap_pq⟩
    omega
  · intro hno k ⟨p, hp, hpk, hmiss⟩
    by_contra hgt
    have hk2 : 2 ≤ k := by omega
    have h := hno p hp (p + k + 1) hpk (p + 1) (by omega) (by omega)
    rcases h with h1 | h2
    · exact hmiss 1 (by omega) (by omega) h1
    · exact hmiss 2 (by omega) hk2 h2

/-- Interval constraints have only gaps of length `0`. -/
theorem IsInterval.forall_hasGap_eq_zero {D : DegreeConstraint} (hD : D.IsInterval) :
    ∀ k, D.HasGap k → k = 0 := by
  rcases hD with ⟨g, f, _, _, hdeg⟩
  rintro k ⟨p, hp, hpk, hmiss⟩
  rw [hdeg, mem_Icc] at hp hpk
  by_contra hk0
  have hp1 : p + 1 ∈ D.degrees := by
    rw [hdeg, mem_Icc]
    omega
  exact hmiss 1 le_rfl (by omega) hp1

/-- Parity-interval constraints have only gaps of length `1`. -/
theorem IsParityInterval.forall_hasGap_eq_one {D : DegreeConstraint} (hD : D.IsParityInterval) :
    ∀ k, D.HasGap k → k = 1 := by
  rcases hD with ⟨g, f, _, _, _, hdeg⟩
  rintro k ⟨p, hp, hpk, hmiss⟩
  rw [hdeg, mem_filter, mem_Icc] at hp hpk
  by_cases hk0 : k = 0
  · subst hk0
    omega
  · by_contra hk1
    have hp2 : p + 2 ∈ D.degrees := by
      rw [hdeg, mem_filter, mem_Icc]
      omega
    exact hmiss 2 (by omega) (by omega) hp2

/-- If every gap of `D` has length `0`, then `D` is an interval. -/
theorem isInterval_of_forall_hasGap_eq_zero {D : DegreeConstraint}
    (h0 : ∀ k, D.HasGap k → k = 0) : D.IsInterval := by
  let g := D.degrees.min' D.nonempty
  let f := D.degrees.max' D.nonempty
  have hgD : g ∈ D.degrees := min'_mem D.degrees D.nonempty
  have hfD : f ∈ D.degrees := max'_mem D.degrees D.nonempty
  refine ⟨g, f, min'_le _ _ hfD, D.degrees_subset f hfD, ?_⟩
  ext d
  rw [mem_Icc]
  refine ⟨fun hd ↦ ⟨min'_le _ _ hd, le_max' _ _ hd⟩, fun ⟨hgd, hdf⟩ ↦ ?_⟩
  by_contra hdnot
  have hlt1 : g < d := by
    rcases eq_or_lt_of_le hgd with rfl | hlt
    · exact False.elim (hdnot hgD)
    · exact hlt
  have hlt2 : d < f := by
    rcases eq_or_lt_of_le hdf with rfl | hlt
    · exact False.elim (hdnot hfD)
    · exact hlt
  let Low := D.degrees.filter (fun x ↦ x < d)
  have hLow : Low.Nonempty := ⟨g, mem_filter.mpr ⟨hgD, hlt1⟩⟩
  let p := Low.max' hLow
  obtain ⟨hpD, hpd⟩ := mem_filter.mp (max'_mem Low hLow)
  let High := D.degrees.filter (fun x ↦ d < x)
  have hHigh : High.Nonempty := ⟨f, mem_filter.mpr ⟨hfD, hlt2⟩⟩
  let q := High.min' hHigh
  obtain ⟨hqD, hdq⟩ := mem_filter.mp (min'_mem High hHigh)
  have hgap : D.HasGapAt (q - p - 1) p := by
    refine ⟨hpD, ?_, ?_⟩
    · have : p + (q - p - 1) + 1 = q := by omega
      rwa [this]
    · intro j hj1 hjk hmem
      by_cases hlt : p + j < d
      · have := le_max' Low (p + j) (mem_filter.mpr ⟨hmem, hlt⟩)
        omega
      · by_cases heq : p + j = d
        · exact hdnot (heq ▸ hmem)
        · have := min'_le High (p + j) (mem_filter.mpr ⟨hmem, by omega⟩)
          omega
  have hk0 := h0 (q - p - 1) ⟨p, hgap⟩
  omega

/-- If `D` has max gap at most `1` and every gap has length `1`, then `D` is a parity interval. -/
theorem isParityInterval_of_hasMaxGapLeOne_of_forall_hasGap_eq_one {D : DegreeConstraint}
    (hmax : D.HasMaxGapLeOne) (h1 : ∀ k, D.HasGap k → k = 1) : D.IsParityInterval := by
  let g := D.degrees.min' D.nonempty
  let f := D.degrees.max' D.nonempty
  have hgD : g ∈ D.degrees := min'_mem D.degrees D.nonempty
  have hfD : f ∈ D.degrees := max'_mem D.degrees D.nonempty
  have hno_consec : ∀ x ∈ D.degrees, (x + 1) ∉ D.degrees := by
    intro x hx hx1
    have hg0 : D.HasGapAt 0 x := ⟨hx, by simpa using hx1, fun j hj1 hjk ↦ by omega⟩
    have := h1 0 ⟨x, hg0⟩
    omega
  have hstep : ∀ m, g ≤ m → m + 2 ≤ f → (m ∈ D.degrees ↔ (m + 2) ∈ D.degrees) := by
    intro m hgm hmf
    have hno2 := (hasMaxGapLeOne_iff_no_double_hole D).mp hmax
    constructor
    · intro hmD
      rcases eq_or_lt_of_le hmf with heq | hlt
      · exact heq ▸ hfD
      · have hm1 : (m + 1) ∉ D.degrees := hno_consec m hmD
        rcases hno2 m hmD f hfD (m + 1) (by omega) (by omega) with h | h
        · exact False.elim (hm1 h)
        · exact h
    · intro hm2D
      rcases eq_or_lt_of_le hgm with rfl | hlt
      · exact hgD
      · have hm1 : (m + 1) ∉ D.degrees := fun hm1 ↦ hno_consec (m + 1) hm1 hm2D
        rcases hno2 g hgD (m + 2) hm2D m hlt (by omega) with h | h
        · exact h
        · exact False.elim (hm1 h)
  have hmem_iff : ∀ d, g ≤ d → d ≤ f → (d ∈ D.degrees ↔ d % 2 = g % 2) := by
    intro d hgd hdf
    obtain ⟨q, r, hr, hd_eq⟩ : ∃ q r, r < 2 ∧ d = g + 2 * q + r :=
      ⟨(d - g) / 2, (d - g) % 2, Nat.mod_lt _ (by omega), by omega⟩
    have hchain : ∀ t, g + 2 * t ≤ f → (g + 2 * t ∈ D.degrees ↔ g ∈ D.degrees) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht' : g + 2 * t ≤ f := by omega
        have hst := hstep (g + 2 * t) (by omega) (by omega)
        have heq : g + 2 * t + 2 = g + 2 * (t + 1) := by omega
        rw [← heq, ← hst, ih ht']
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simp only [Nat.add_zero] at hd_eq
      subst hd_eq
      rw [hchain q hdf]
      exact ⟨fun _ ↦ by omega, fun _ ↦ hgD⟩
    · subst hd_eq
      have hgle : g + 2 * q ≤ f := by omega
      have hgp : g + 2 * q ∈ D.degrees := (hchain q hgle).mpr hgD
      have hnot : g + 2 * q + 1 ∉ D.degrees := hno_consec (g + 2 * q) hgp
      exact ⟨fun h ↦ False.elim (hnot h), fun hmod ↦ by omega⟩
  have hgf_par : g % 2 = f % 2 := ((hmem_iff f (min'_le _ _ hfD) le_rfl).mp hfD).symm
  refine ⟨g, f, min'_le _ _ hfD, D.degrees_subset f hfD, hgf_par, ?_⟩
  ext d
  rw [mem_filter, mem_Icc]
  constructor
  · intro hd
    have hgd := min'_le _ _ hd
    have hdf := le_max' _ _ hd
    exact ⟨⟨hgd, hdf⟩, (hmem_iff d hgd hdf).mp hd⟩
  · rintro ⟨⟨hgd, hdf⟩, hpar⟩
    exact (hmem_iff d hgd hdf).mpr hpar

/-- For a constraint `D` with max gap at most `1`, all gaps have uniform length (`0` or `1`) if and
only if `D` is an interval or a parity interval. -/
theorem same_gap_iff_isInterval_or_isParityInterval {D : DegreeConstraint}
    (hmax : D.HasMaxGapLeOne) :
    ((∀ k, D.HasGap k → k = 0) ∨ (∀ k, D.HasGap k → k = 1)) ↔
      (D.IsInterval ∨ D.IsParityInterval) := by
  constructor
  · rintro (h0 | h1)
    · exact Or.inl (isInterval_of_forall_hasGap_eq_zero h0)
    · exact Or.inr (isParityInterval_of_hasMaxGapLeOne_of_forall_hasGap_eq_one hmax h1)
  · rintro (hint | hpar)
    · exact Or.inl hint.forall_hasGap_eq_zero
    · exact Or.inr hpar.forall_hasGap_eq_one

/-- Symmetric Boolean relation on `Fin D.arity → Bool` consisting of all bit strings whose Hamming
weight lies in `D.degrees`. -/
@[expose]
def toBitStringRel (D : DegreeConstraint) : Set (Fin D.arity → Bool) :=
  {x | Cslib.BitString.weight x ∈ D.degrees}

@[simp]
theorem mem_toBitStringRel_iff {D : DegreeConstraint} {x : Fin D.arity → Bool} :
    x ∈ D.toBitStringRel ↔ Cslib.BitString.weight x ∈ D.degrees := Iff.rfl

/-- Canonical prefix bit string in `Fin n → Bool` of Hamming weight `d ≤ n`. -/
@[expose]
def canonicalBitString (n d : ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.1 < d)

/-- The canonical prefix bit string `canonicalBitString n d` (`d ≤ n`) has Hamming weight `d`. -/
theorem weight_canonicalBitString {n d : ℕ} (hd : d ≤ n) :
    Cslib.BitString.weight (canonicalBitString n d) = d := by
  classical
  unfold Cslib.BitString.weight canonicalBitString
  have hbij : ({i : Fin n | decide (i.1 < d) = true} : Finset (Fin n)).card =
      (Finset.range d).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, decide_eq_true_eq, true_and] at hi
      exact mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk hd⟩, by simp [hk], rfl⟩
  simpa using hbij

private theorem weight_flipOn_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Cslib.BitString.weight (Cslib.BitString.flipOn {i} x) =
      if x i = true then Cslib.BitString.weight x - 1 else Cslib.BitString.weight x + 1 := by
  have hupd : Cslib.BitString.flipOn {i} x = Function.update x i (!x i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [Cslib.BitString.flipOn]
    · simp [Cslib.BitString.flipOn, hj]
  rw [hupd]
  cases hxi : x i
  · simp [Cslib.BitString.weight_update_true hxi]
  · have := Cslib.BitString.weight_update_false hxi
    simp only [Bool.not_true, ↓reduceIte]
    omega

private theorem weight_flipOn_pair_of_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    Cslib.BitString.weight (Cslib.BitString.flipOn {i, j} x) =
      if x i = true then
        (if x j = true then Cslib.BitString.weight x - 2 else Cslib.BitString.weight x)
      else
        (if x j = true then Cslib.BitString.weight x else Cslib.BitString.weight x + 2) := by
  have hsplit : Cslib.BitString.flipOn {i, j} x =
      Cslib.BitString.flipOn {j} (Cslib.BitString.flipOn {i} x) := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Cslib.BitString.flipOn, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Cslib.BitString.flipOn, hki]
      · simp [Cslib.BitString.flipOn, hki, hkj]
  have hxj : Cslib.BitString.flipOn {i} x j = x j := by
    simp [Cslib.BitString.flipOn, hij.symm]
  have hge_one_i : x i = true → 1 ≤ Cslib.BitString.weight x := by
    intro hxi
    unfold Cslib.BitString.weight
    exact Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
  have hge_two : x i = true → x j = true → 2 ≤ Cslib.BitString.weight x := by
    intro hxi hxj'
    unfold Cslib.BitString.weight
    exact Finset.one_lt_card.mpr ⟨i, by simp [hxi], j, by simp [hxj'], hij⟩
  rw [hsplit, weight_flipOn_singleton, hxj, weight_flipOn_singleton]
  cases hxi : x i
  · cases hxj' : x j
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · cases hxj' : x j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := hge_one_i hxi
      omega
    · simp only [↓reduceIte]
      have := hge_two hxi hxj'
      omega

/-- A symmetric Boolean relation `D.toBitStringRel` is a delta-matroid if and only if every gap of
`D` has length at most `1`. -/
theorem isDeltaMatroid_toBitStringRel_iff (D : DegreeConstraint) :
    Cslib.BitString.IsDeltaMatroid D.toBitStringRel ↔ D.HasMaxGapLeOne := by
  constructor
  · intro hDM
    rw [hasMaxGapLeOne_iff_no_double_hole]
    intro a ha b hb m ham hmb
    have hbn : b ≤ D.arity := D.degrees_subset b hb
    let yb := canonicalBitString D.arity b
    have hyb : yb ∈ D.toBitStringRel := by
      rw [mem_toBitStringRel_iff, weight_canonicalBitString hbn]
      exact hb
    let Low := D.degrees.filter (fun d ↦ d ≤ m)
    have hLow : Low.Nonempty := ⟨a, mem_filter.mpr ⟨ha, by omega⟩⟩
    let p := Low.max' hLow
    obtain ⟨hpD, hpm⟩ := mem_filter.mp (max'_mem Low hLow)
    by_cases hpeq : p = m
    · exact Or.inl (hpeq ▸ hpD)
    · have hplt : p < m := lt_of_le_of_ne hpm hpeq
      let xp := canonicalBitString D.arity p
      have hxp : xp ∈ D.toBitStringRel := by
        rw [mem_toBitStringRel_iff, weight_canonicalBitString (by omega)]
        exact hpD
      let idx : Fin D.arity := ⟨p, by omega⟩
      have hdiff : xp idx ≠ yb idx := by
        simp only [xp, yb, canonicalBitString, idx]
        have h2 : p < b := by omega
        simp [h2]
      obtain ⟨j, hjdiff, hflip⟩ := hDM.exchange hxp hyb hdiff
      rw [mem_toBitStringRel_iff] at hflip
      have hxp_idx : xp idx = false := by simp [xp, canonicalBitString, idx]
      by_cases hji : j = idx
      · subst hji
        have hpair : ({idx, idx} : Finset (Fin D.arity)) = {idx} := by simp
        rw [hpair, weight_flipOn_singleton, hxp_idx,
          weight_canonicalBitString (by omega)] at hflip
        simp only [Bool.false_eq_true, ↓reduceIte] at hflip
        have hle := le_max' Low (p + 1) (mem_filter.mpr ⟨hflip, by omega⟩)
        omega
      · have hxp_j : xp j = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          have hjp : j.1 < p := by simpa [xp, canonicalBitString] using htrue
          have hybj : yb j = true := by
            simp only [yb, canonicalBitString, decide_eq_true_eq]
            omega
          exact hjdiff (htrue.trans hybj.symm)
        rw [weight_flipOn_pair_of_ne xp (Ne.symm hji), hxp_idx, hxp_j,
          weight_canonicalBitString (by omega)] at hflip
        simp only [Bool.false_eq_true, ↓reduceIte] at hflip
        by_cases hpm1 : p + 2 = m + 1
        · exact Or.inr (hpm1 ▸ hflip)
        · have hle := le_max' Low (p + 2) (mem_filter.mpr ⟨hflip, by omega⟩)
          omega
  · intro hgap
    have hno2 := (hasMaxGapLeOne_iff_no_double_hole D).mp hgap
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd⟩ := D.nonempty
      exact ⟨canonicalBitString D.arity d,
        by rw [mem_toBitStringRel_iff, weight_canonicalBitString (D.degrees_subset d hd)]; exact hd⟩
    · intro x y hx hy i hxyi
      rw [mem_toBitStringRel_iff] at hx hy
      set wx := Cslib.BitString.weight x
      set wy := Cslib.BitString.weight y
      cases hxi : x i
      · have hyi : y i = true := by
          cases hy_val : y i
          · exact False.elim (hxyi (hxi.trans hy_val.symm))
          · rfl
        by_cases hle : wy ≤ wx
        · have hex : ∃ j, x j = true ∧ y j = false := by
            by_contra hall
            push Not at hall
            have hlt : wx < wy := by
              unfold wx wy Cslib.BitString.weight
              refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
              · simp only [mem_filter, mem_univ, true_and] at hk ⊢
                exact Bool.eq_true_of_not_eq_false (hall k hk)
              · have hi_mem : i ∈ ({k | y k = true} : Finset (Fin D.arity)) := by simp [hyi]
                have := hsub hi_mem
                simp [hxi] at this
            omega
          obtain ⟨j, hxj, hyj⟩ := hex
          have hij : i ≠ j := fun h ↦ by subst h; simp [hxi] at hxj
          refine ⟨j, by simp [hxj, hyj], ?_⟩
          rw [mem_toBitStringRel_iff, weight_flipOn_pair_of_ne x hij, hxi, hxj]
          simpa using hx
        · push Not at hle
          by_cases hwx1 : wx + 1 ∈ D.degrees
          · refine ⟨i, hxyi, ?_⟩
            have hpair : ({i, i} : Finset (Fin D.arity)) = {i} := by simp
            rw [mem_toBitStringRel_iff, hpair, weight_flipOn_singleton, hxi]
            simpa using hwx1
          · have hne1 : wx + 1 ≠ wy := fun h ↦ hwx1 (h ▸ hy)
            have hlt2 : wx + 1 < wy := by omega
            have hwx2 : wx + 2 ∈ D.degrees := by
              by_cases heq2 : wy = wx + 2
              · exact heq2 ▸ hy
              · rcases hno2 wx hx wy hy (wx + 1) (by omega) (by omega) with h1 | h2
                · exact False.elim (hwx1 h1)
                · exact h2
            have hex : ∃ j, j ≠ i ∧ x j = false ∧ y j = true := by
              by_contra hall
              push Not at hall
              have hle_wy : wy ≤ wx + 1 := by
                have hsub : ({k : Fin D.arity | y k = true} : Finset (Fin D.arity)) ⊆
                    insert i ({k : Fin D.arity | x k = true} : Finset (Fin D.arity)) := by
                  intro k hk
                  simp only [mem_filter, mem_univ, true_and, mem_insert] at hk ⊢
                  by_cases hki : k = i
                  · exact Or.inl hki
                  · right
                    cases hxk : x k
                    · have hny := hall k hki hxk
                      simp [hk] at hny
                    · rfl
                calc wy = ({k : Fin D.arity | y k = true} : Finset (Fin D.arity)).card := rfl
                  _ ≤ (insert i ({k : Fin D.arity | x k = true} : Finset (Fin D.arity))).card :=
                      Finset.card_le_card hsub
                  _ ≤ wx + 1 := Finset.card_insert_le _ _
              omega
            obtain ⟨j, hji, hxj, hyj⟩ := hex
            refine ⟨j, by simp [hxj, hyj], ?_⟩
            rw [mem_toBitStringRel_iff, weight_flipOn_pair_of_ne x (Ne.symm hji), hxi, hxj]
            simpa using hwx2
      · have hyi : y i = false := by
          cases hy_val : y i
          · rfl
          · exact False.elim (hxyi (hxi.trans hy_val.symm))
        have hwx_pos : 1 ≤ wx := Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
        by_cases hge : wx ≤ wy
        · have hex : ∃ j, x j = false ∧ y j = true := by
            by_contra hall
            push Not at hall
            have hlt : wy < wx := by
              unfold wx wy Cslib.BitString.weight
              refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
              · simp only [mem_filter, mem_univ, true_and] at hk ⊢
                cases hxk : x k
                · have := hall k hxk; simp [hk] at this
                · rfl
              · have hi_mem : i ∈ ({k | x k = true} : Finset (Fin D.arity)) := by simp [hxi]
                have := hsub hi_mem
                simp [hyi] at this
            omega
          obtain ⟨j, hxj, hyj⟩ := hex
          have hij : i ≠ j := fun h ↦ by subst h; simp [hxi] at hxj
          refine ⟨j, by simp [hxj, hyj], ?_⟩
          rw [mem_toBitStringRel_iff, weight_flipOn_pair_of_ne x hij, hxi, hxj]
          simpa using hx
        · push Not at hge
          by_cases hwx1 : wx - 1 ∈ D.degrees
          · refine ⟨i, hxyi, ?_⟩
            have hpair : ({i, i} : Finset (Fin D.arity)) = {i} := by simp
            rw [mem_toBitStringRel_iff, hpair, weight_flipOn_singleton, hxi]
            simpa using hwx1
          · have hne1 : wy ≠ wx - 1 := fun h ↦ hwx1 (h ▸ hy)
            have hlt2 : wy < wx - 1 := by omega
            have hwx2 : wx - 2 ∈ D.degrees := by
              by_cases heq2 : wy = wx - 2
              · exact heq2 ▸ hy
              · rcases hno2 wy hy wx hx (wx - 2) (by omega) (by omega) with h1 | h2
                · exact h1
                · have heq : wx - 2 + 1 = wx - 1 := by omega
                  exact False.elim (hwx1 (heq ▸ h2))
            have hex : ∃ j, j ≠ i ∧ x j = true ∧ y j = false := by
              by_contra hall
              push Not at hall
              have hle_wx : wx ≤ wy + 1 := by
                have hsub : ({k : Fin D.arity | x k = true} : Finset (Fin D.arity)) ⊆
                    insert i ({k : Fin D.arity | y k = true} : Finset (Fin D.arity)) := by
                  intro k hk
                  simp only [mem_filter, mem_univ, true_and, mem_insert] at hk ⊢
                  by_cases hki : k = i
                  · exact Or.inl hki
                  · right
                    exact Bool.eq_true_of_not_eq_false (hall k hki hk)
                calc wx = ({k : Fin D.arity | x k = true} : Finset (Fin D.arity)).card := rfl
                  _ ≤ (insert i ({k : Fin D.arity | y k = true} : Finset (Fin D.arity))).card :=
                      Finset.card_le_card hsub
                  _ ≤ wy + 1 := Finset.card_insert_le _ _
              omega
            obtain ⟨j, hji, hxj, hyj⟩ := hex
            refine ⟨j, by simp [hxj, hyj], ?_⟩
            rw [mem_toBitStringRel_iff, weight_flipOn_pair_of_ne x (Ne.symm hji), hxi, hxj]
            simpa using hwx2

end DegreeConstraint

/-- Independence of `SimpleGraph.degree` from the choice of `Fintype` instance on `neighborSet`. -/
theorem degree_congr_inst {V : Type*} {G : SimpleGraph V} (v : V)
    {i₁ i₂ : Fintype (G.neighborSet v)} :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  congr 1
  exact Subsingleton.elim i₁ i₂

/-- Parity of vertex degrees in the symmetric difference `F₁ ∆ F₂` of two simple graphs. -/
theorem degree_symmDiff_mod_two {V : Type*} [Fintype V] (F₁ F₂ : SimpleGraph V)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel (F₁ ∆ F₂).Adj] (v : V) :
    (F₁ ∆ F₂).degree v % 2 = (F₁.degree v + F₂.degree v) % 2 := by
  classical
  have hset : (F₁ ∆ F₂).neighborFinset v =
      symmDiff (F₁.neighborFinset v) (F₂.neighborFinset v) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_symmDiff]
    simp [symmDiff_def, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
  simp only [SimpleGraph.degree, hset]
  have h1 := Finset.card_sdiff_add_card_inter (F₁.neighborFinset v) (F₂.neighborFinset v)
  have h2 := Finset.card_sdiff_add_card_inter (F₂.neighborFinset v) (F₁.neighborFinset v)
  have hinter : (F₁.neighborFinset v ∩ F₂.neighborFinset v).card =
      (F₂.neighborFinset v ∩ F₁.neighborFinset v).card := by
    rw [Finset.inter_comm]
  have hdisj : Disjoint (F₁.neighborFinset v \ F₂.neighborFinset v)
      (F₂.neighborFinset v \ F₁.neighborFinset v) := disjoint_sdiff_sdiff
  have hsymm : symmDiff (F₁.neighborFinset v) (F₂.neighborFinset v) =
      (F₁.neighborFinset v \ F₂.neighborFinset v) ∪
      (F₂.neighborFinset v \ F₁.neighborFinset v) := Finset.symmDiff_def _ _
  have hcard : (symmDiff (F₁.neighborFinset v) (F₂.neighborFinset v)).card =
      (F₁.neighborFinset v \ F₂.neighborFinset v).card +
      (F₂.neighborFinset v \ F₁.neighborFinset v).card := by
    rw [hsymm, Finset.card_union_of_disjoint hdisj]
  have hsum : (symmDiff (F₁.neighborFinset v) (F₂.neighborFinset v)).card +
      2 * (F₁.neighborFinset v ∩ F₂.neighborFinset v).card =
      (F₁.neighborFinset v).card + (F₂.neighborFinset v).card := by
    omega
  rw [← hsum]
  omega

end CslibFrontier
