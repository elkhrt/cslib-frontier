module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Extractor Graphs and Extractor Mixing Lemmas

This module defines finite bi-regular bipartite multigraphs, finite probability distributions and
total variation distance, one-step random-walk pushforward distributions, and `(γ, ε)`-extractor
graphs, and proves the restricted and unrestricted extractor mixing lemmas.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph`: finite bipartite
  multigraph on `Fin leftSize` and `Fin rightSize`.
* `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph.IsBiRegular`: bi-regularity
  of a bipartite multigraph.
* `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph.IsProbDist`,
  `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph.tvDist`,
  `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph.walkDist`: finite
  distributions, total variation distance, and one-step random-walk pushforward.
* `CslibFrontier.Foundations.Combinatorics.Bipartite.BipartiteMultigraph.IsExtractorGraph`:
  `(γ, ε)`-extractor graph property via min-entropy flat-distribution bounds.

## Main results

* `CslibFrontier.Foundations.Combinatorics.Bipartite.abs_sum_sub_le_tvDist`: event-probability
  discrepancy is bounded by total variation distance.
* `CslibFrontier.Foundations.Combinatorics.Bipartite.extractor_mixing_large`: mixing bound `≤ ε`
  whenever the left subset has density at least `γ`.
* `CslibFrontier.Foundations.Combinatorics.Bipartite.extractor_mixing`: unrestricted mixing bound
  `≤ γ + ε` for arbitrary subsets `X' ⊆ X` and `Y' ⊆ Y`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Bipartite

open scoped BigOperators Finset

/-- A finite bipartite multigraph `G = (X ⊎ Y, E)`. -/
@[ext]
structure BipartiteMultigraph where
  /-- Number of left vertices `|X|`. -/
  leftSize : ℕ
  /-- Number of right vertices `|Y|`. -/
  rightSize : ℕ
  /-- List of bipartite edges `(x, y) ∈ Fin leftSize × Fin rightSize`. -/
  edges : List (Fin leftSize × Fin rightSize)

namespace BipartiteMultigraph

/-- Left degree of a left vertex `x`. -/
@[expose]
def leftDeg (G : BipartiteMultigraph) (x : Fin G.leftSize) : ℕ :=
  G.edges.countP (fun e => decide (e.1 = x))

/-- Right degree of a right vertex `y`. -/
@[expose]
def rightDeg (G : BipartiteMultigraph) (y : Fin G.rightSize) : ℕ :=
  G.edges.countP (fun e => decide (e.2 = y))

/-- Number of edges between subsets `X' ⊆ X` and `Y' ⊆ Y`. -/
@[expose]
def interEdgeCount (G : BipartiteMultigraph)
    (X' : Finset (Fin G.leftSize)) (Y' : Finset (Fin G.rightSize)) : ℕ :=
  G.edges.countP (fun e => decide (e.1 ∈ X' ∧ e.2 ∈ Y'))

/-- `G` is `(dL, dR)`-bi-regular when every left vertex has degree `dL` and every right vertex
has degree `dR`, with `0 < dL`, `0 < dR`, `0 < leftSize`, `0 < rightSize`. -/
@[expose]
def IsBiRegular (G : BipartiteMultigraph) (dL dR : ℕ) : Prop :=
  0 < G.leftSize ∧ 0 < G.rightSize ∧ 0 < dL ∧ 0 < dR ∧
    (∀ x : Fin G.leftSize, G.leftDeg x = dL) ∧
    (∀ y : Fin G.rightSize, G.rightDeg y = dR)

/-- Total edge count of a `(dL, dR)`-bi-regular bipartite multigraph equals `leftSize * dL`. -/
theorem length_edges_eq_leftSize_mul {G : BipartiteMultigraph} {dL dR : ℕ}
    (hreg : G.IsBiRegular dL dR) : G.edges.length = G.leftSize * dL := by
  have hsum : ∑ x : Fin G.leftSize, G.leftDeg x = G.edges.length := by
    unfold leftDeg
    induction G.edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
      have h1 : (∑ x : Fin G.leftSize, if decide (e.1 = x) = true then 1 else 0) = 1 := by
        simp
      linarith
  rw [← hsum]
  calc ∑ x : Fin G.leftSize, G.leftDeg x
      = ∑ _x : Fin G.leftSize, dL := Finset.sum_congr rfl fun x _ => hreg.2.2.2.2.1 x
    _ = G.leftSize * dL := by simp

/-- Total edge count of a `(dL, dR)`-bi-regular bipartite multigraph equals `rightSize * dR`. -/
theorem length_edges_eq_rightSize_mul {G : BipartiteMultigraph} {dL dR : ℕ}
    (hreg : G.IsBiRegular dL dR) : G.edges.length = G.rightSize * dR := by
  have hsum : ∑ y : Fin G.rightSize, G.rightDeg y = G.edges.length := by
    unfold rightDeg
    induction G.edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
      have h1 : (∑ y : Fin G.rightSize, if decide (e.2 = y) = true then 1 else 0) = 1 := by
        simp
      linarith
  rw [← hsum]
  calc ∑ y : Fin G.rightSize, G.rightDeg y
      = ∑ _y : Fin G.rightSize, dR := Finset.sum_congr rfl fun y _ => hreg.2.2.2.2.2 y
    _ = G.rightSize * dR := by simp

/-- Probability distributions on a finite type `ι`: nonnegative weights summing to `1`. -/
@[expose]
def IsProbDist {ι : Type*} [Fintype ι] (P : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Total variation distance `d_TV(P, Q) = (1/2) ∑ x |P x - Q x|`. -/
@[expose]
noncomputable def tvDist {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |P x - Q x|

/-- Uniform distribution on `Fin n`. -/
@[expose]
noncomputable def uniformDist (n : ℕ) : Fin n → ℝ := fun _ => (1 : ℝ) / n

/-- Pushforward distribution `G ∘ P_X` on `Fin G.rightSize`: sample `x ~ P_X` and pick a
uniformly random incident edge `(x, y)`. -/
@[expose]
noncomputable def walkDist (G : BipartiteMultigraph) (P : Fin G.leftSize → ℝ)
    (y : Fin G.rightSize) : ℝ :=
  ∑ x : Fin G.leftSize,
    P x * ((G.edges.countP (fun e => decide (e = (x, y))) : ℝ) / (G.leftDeg x : ℝ))

/-- A `(γ, ε)`-extractor graph: a bi-regular bipartite multigraph such that every distribution
`P_X` on `X` with min-entropy at least `log₂(γ |X|)` (equivalently `∀ x, P_X x ≤ 1 / (γ |X|)`)
satisfies `d_TV(G ∘ P_X, U_Y) ≤ ε`. -/
@[expose]
def IsExtractorGraph (G : BipartiteMultigraph) (γ ε : ℝ) : Prop :=
  (∃ dL dR, G.IsBiRegular dL dR) ∧
    ∀ P : Fin G.leftSize → ℝ, IsProbDist P →
      (∀ x, P x ≤ 1 / (γ * G.leftSize)) →
      tvDist (G.walkDist P) (uniformDist G.rightSize) ≤ ε

end BipartiteMultigraph

/-- For any two probability distributions `P, Q` on a finite type `ι` and any event `S ⊆ ι`,
`|∑ y ∈ S, (P y - Q y)| ≤ tvDist P Q`. -/
theorem abs_sum_sub_le_tvDist {ι : Type*} [Fintype ι]
    {P Q : ι → ℝ} (hP : BipartiteMultigraph.IsProbDist P)
    (hQ : BipartiteMultigraph.IsProbDist Q) (S : Finset ι) :
    |∑ y ∈ S, (P y - Q y)| ≤ BipartiteMultigraph.tvDist P Q := by
  classical
  have htot : (∑ y ∈ S, (P y - Q y)) + (∑ y ∈ Sᶜ, (P y - Q y)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
  have hcomp : |∑ y ∈ Sᶜ, (P y - Q y)| = |∑ y ∈ S, (P y - Q y)| := by
    have : ∑ y ∈ Sᶜ, (P y - Q y) = -(∑ y ∈ S, (P y - Q y)) := by linarith
    rw [this, abs_neg]
  have h1 : |∑ y ∈ S, (P y - Q y)| ≤ ∑ y ∈ S, |P y - Q y| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ y ∈ Sᶜ, (P y - Q y)| ≤ ∑ y ∈ Sᶜ, |P y - Q y| := Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ y ∈ S, |P y - Q y|) + (∑ y ∈ Sᶜ, |P y - Q y|) = ∑ y : ι, |P y - Q y| :=
    Finset.sum_add_sum_compl _ _
  unfold BipartiteMultigraph.tvDist
  linarith

private theorem walkDist_isProbDist {G : BipartiteMultigraph} {dL dR : ℕ}
    (hreg : G.IsBiRegular dL dR) {P : Fin G.leftSize → ℝ} (hP : BipartiteMultigraph.IsProbDist P) :
    BipartiteMultigraph.IsProbDist (G.walkDist P) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (by positivity), ?_⟩
  unfold BipartiteMultigraph.walkDist
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin G.leftSize,
      ∑ y : Fin G.rightSize,
        P x * ((G.edges.countP fun e => decide (e = (x, y)) : ℝ) / (G.leftDeg x : ℝ)) = P x := by
    intro x
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hcount : ∑ y : Fin G.rightSize, G.edges.countP (fun e => decide (e = (x, y))) =
        G.leftDeg x := by
      unfold BipartiteMultigraph.leftDeg
      induction G.edges with
      | nil => simp
      | cons e es ih =>
        simp only [List.countP_cons, Finset.sum_add_distrib, ih]
        congr 1
        by_cases hx : e.1 = x
        · subst hx
          have h1 :
              (∑ y : Fin G.rightSize, if decide (e = (e.1, y)) = true then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single e.2]
            · simp
            · intro y _ hy
              have : e ≠ (e.1, y) := fun h => hy (congrArg Prod.snd h).symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1]; simp
        · have h0 :
              (∑ y : Fin G.rightSize, if decide (e = (x, y)) = true then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            have : e ≠ (x, y) := fun h => hx (congrArg Prod.fst h)
            simp [this]
          rw [h0]; simp [hx]
    have hdeg_pos : (0 : ℝ) < G.leftDeg x := by
      rw [hreg.2.2.2.2.1 x]; exact Nat.cast_pos.2 hreg.2.2.1
    have hcast : (∑ y : Fin G.rightSize,
        (G.edges.countP fun e => decide (e = (x, y)) : ℝ)) = G.leftDeg x := by
      exact_mod_cast hcount
    rw [hcast, div_self hdeg_pos.ne', mul_one]
  simp_rw [hinner]
  exact hP.2

private theorem uniformDist_isProbDist {n : ℕ} (hn : 0 < n) :
    BipartiteMultigraph.IsProbDist (BipartiteMultigraph.uniformDist n) := by
  refine ⟨fun _ => by unfold BipartiteMultigraph.uniformDist; positivity, ?_⟩
  unfold BipartiteMultigraph.uniformDist
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hpos.ne']

private theorem sum_countP_eq_interEdgeCount (G : BipartiteMultigraph)
    (X' : Finset (Fin G.leftSize)) (Y' : Finset (Fin G.rightSize)) :
    ∑ x ∈ X', ∑ y ∈ Y', G.edges.countP (fun e => decide (e = (x, y))) =
      G.interEdgeCount X' Y' := by
  unfold BipartiteMultigraph.interEdgeCount
  induction G.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases h : e.1 ∈ X' ∧ e.2 ∈ Y'
    · rw [Finset.sum_eq_single e.1]
      · rw [Finset.sum_eq_single e.2]
        · simp [h]
        · intro y _ hy
          have : e ≠ (e.1, y) := fun heq => hy (congrArg Prod.snd heq).symm
          simp [this]
        · intro hnot; exact absurd h.2 hnot
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        have : e ≠ (x, y) := fun heq => hx (congrArg Prod.fst heq).symm
        simp [this]
      · intro hnot; exact absurd h.1 hnot
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have : e ≠ (x, y) := fun heq => h (heq ▸ ⟨hx, hy⟩)
      simp [this]

/-- Restricted extractor mixing lemma: for any `(γ, ε)`-extractor graph `G = (X ⊎ Y, E)` with
`γ > 0` and any `X' ⊆ X`, `Y' ⊆ Y` with `|X'| ≥ γ |X|`,
`| |E[X', Y']| / |E| - |X'| |Y'| / (|X| |Y|) | ≤ ε`. -/
theorem extractor_mixing_large {G : BipartiteMultigraph} {γ ε : ℝ} (hγ : 0 < γ)
    (hext : G.IsExtractorGraph γ ε) (X' : Finset (Fin G.leftSize))
    (Y' : Finset (Fin G.rightSize)) (hX' : γ * (G.leftSize : ℝ) ≤ #X') :
    |(G.interEdgeCount X' Y' : ℝ) / G.edges.length -
        (#X' : ℝ) * #Y' / ((G.leftSize : ℝ) * G.rightSize)| ≤ ε := by
  obtain ⟨⟨dL, dR, hreg⟩, htv⟩ := hext
  have hXpos : (0 : ℝ) < G.leftSize := Nat.cast_pos.2 hreg.1
  have hYpos : (0 : ℝ) < G.rightSize := Nat.cast_pos.2 hreg.2.1
  have hdLpos : (0 : ℝ) < dL := Nat.cast_pos.2 hreg.2.2.1
  have hX'pos : (0 : ℝ) < #X' := lt_of_lt_of_le (mul_pos hγ hXpos) hX'
  have hEeq : (G.edges.length : ℝ) = (G.leftSize : ℝ) * dL := by
    exact_mod_cast G.length_edges_eq_leftSize_mul hreg
  let PX : Fin G.leftSize → ℝ := fun x => if x ∈ X' then 1 / (#X' : ℝ) else 0
  have hPX_prob : BipartiteMultigraph.IsProbDist PX := by
    refine ⟨fun x => by dsimp [PX]; split_ifs <;> positivity, ?_⟩
    dsimp [PX]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hX'pos.ne']
  have hPX_ent : ∀ x : Fin G.leftSize, PX x ≤ 1 / (γ * G.leftSize) := by
    intro x
    dsimp [PX]
    split_ifs
    · exact one_div_le_one_div_of_le (mul_pos hγ hXpos) hX'
    · positivity
  have htv_le := htv PX hPX_prob hPX_ent
  have hsum_walk : ∑ y ∈ Y', G.walkDist PX y =
      (G.interEdgeCount X' Y' : ℝ) / ((#X' : ℝ) * dL) := by
    unfold BipartiteMultigraph.walkDist
    rw [Finset.sum_comm]
    have h1 : ∑ x : Fin G.leftSize, ∑ y ∈ Y',
        PX x * ((G.edges.countP fun e => decide (e = (x, y)) : ℝ) / (G.leftDeg x : ℝ)) =
        ∑ x ∈ X', ∑ y ∈ Y',
          (1 / (#X' : ℝ)) * ((G.edges.countP fun e => decide (e = (x, y)) : ℝ) / dL) := by
      rw [← Finset.sum_subset (Finset.subset_univ X')]
      · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
        simp only [PX, hx, ↓reduceIte, hreg.2.2.2.2.1 x]
      · intro x _ hx
        simp [PX, hx]
    rw [h1]
    have h2 : ∑ x ∈ X', ∑ y ∈ Y',
        (1 / (#X' : ℝ)) * ((G.edges.countP fun e => decide (e = (x, y)) : ℝ) / dL) =
        (∑ x ∈ X', ∑ y ∈ Y', (G.edges.countP fun e => decide (e = (x, y)) : ℝ)) /
          ((#X' : ℝ) * dL) := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h2]
    have hcast : ∑ x ∈ X', ∑ y ∈ Y',
        (G.edges.countP fun e => decide (e = (x, y)) : ℝ) = G.interEdgeCount X' Y' := by
      exact_mod_cast sum_countP_eq_interEdgeCount G X' Y'
    rw [hcast]
  have hsum_unif : ∑ y ∈ Y', BipartiteMultigraph.uniformDist G.rightSize y =
      (#Y' : ℝ) / G.rightSize := by
    unfold BipartiteMultigraph.uniformDist
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have habs_tv : |(G.interEdgeCount X' Y' : ℝ) / ((#X' : ℝ) * dL) -
      (#Y' : ℝ) / G.rightSize| ≤ ε := by
    have h := abs_sum_sub_le_tvDist (walkDist_isProbDist hreg hPX_prob)
      (uniformDist_isProbDist hreg.2.1) Y'
    rw [Finset.sum_sub_distrib, hsum_walk, hsum_unif] at h
    exact h.trans htv_le
  have hscale : (G.interEdgeCount X' Y' : ℝ) / G.edges.length -
      (#X' : ℝ) * #Y' / ((G.leftSize : ℝ) * G.rightSize) =
      ((#X' : ℝ) / G.leftSize) *
        ((G.interEdgeCount X' Y' : ℝ) / ((#X' : ℝ) * dL) - (#Y' : ℝ) / G.rightSize) := by
    rw [hEeq]
    field_simp [hXpos.ne', hYpos.ne', hdLpos.ne', hX'pos.ne']
  rw [hscale, abs_mul, abs_of_nonneg (by positivity)]
  have hfrac_le : (#X' : ℝ) / G.leftSize ≤ 1 := by
    rw [div_le_one hXpos]
    exact_mod_cast (by simpa using Finset.card_le_univ X' : #X' ≤ G.leftSize)
  calc ((#X' : ℝ) / G.leftSize) *
        |(G.interEdgeCount X' Y' : ℝ) / ((#X' : ℝ) * dL) - (#Y' : ℝ) / G.rightSize|
      ≤ 1 * ε := mul_le_mul hfrac_le habs_tv (abs_nonneg _) zero_le_one
    _ = ε := one_mul ε

/-- Unrestricted extractor mixing lemma: for any `(γ, ε)`-extractor graph `G = (X ⊎ Y, E)`
(`γ > 0`, `ε ≥ 0`) and all subsets `X' ⊆ X`, `Y' ⊆ Y`,
`| |E[X', Y']| / |E| - |X'| |Y'| / (|X| |Y|) | ≤ γ + ε`. -/
theorem extractor_mixing {G : BipartiteMultigraph} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hext : G.IsExtractorGraph γ ε) (X' : Finset (Fin G.leftSize))
    (Y' : Finset (Fin G.rightSize)) :
    |(G.interEdgeCount X' Y' : ℝ) / G.edges.length -
        (#X' : ℝ) * #Y' / ((G.leftSize : ℝ) * G.rightSize)| ≤ γ + ε := by
  by_cases hX' : γ * (G.leftSize : ℝ) ≤ #X'
  · exact (extractor_mixing_large hγ hext X' Y' hX').trans (by linarith)
  · have hlt : (#X' : ℝ) < γ * G.leftSize := lt_of_not_ge hX'
    obtain ⟨⟨dL, dR, hreg⟩, _⟩ := hext
    have hXpos : (0 : ℝ) < G.leftSize := Nat.cast_pos.2 hreg.1
    have hYpos : (0 : ℝ) < G.rightSize := Nat.cast_pos.2 hreg.2.1
    have hdLpos : (0 : ℝ) < dL := Nat.cast_pos.2 hreg.2.2.1
    have hEeq : (G.edges.length : ℝ) = (G.leftSize : ℝ) * dL := by
      exact_mod_cast G.length_edges_eq_leftSize_mul hreg
    have hfracX : (#X' : ℝ) / G.leftSize ≤ γ := by
      rw [div_le_iff₀ hXpos]; exact le_of_lt hlt
    have hterm1 : (G.interEdgeCount X' Y' : ℝ) / G.edges.length ≤ γ := by
      have hle_deg : G.interEdgeCount X' Y' ≤ #X' * dL := by
        rw [← sum_countP_eq_interEdgeCount]
        calc ∑ x ∈ X', ∑ y ∈ Y', G.edges.countP (fun e => decide (e = (x, y)))
            ≤ ∑ x ∈ X', ∑ y : Fin G.rightSize, G.edges.countP (fun e => decide (e = (x, y))) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ x ∈ X', G.leftDeg x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              unfold BipartiteMultigraph.leftDeg
              induction G.edges with
              | nil => simp
              | cons e es ih =>
                simp only [List.countP_cons, Finset.sum_add_distrib, ih]
                congr 1
                by_cases hx : e.1 = x
                · subst hx
                  have h1 : (∑ y : Fin G.rightSize,
                      if decide (e = (e.1, y)) = true then 1 else 0) = 1 := by
                    rw [Finset.sum_eq_single e.2]
                    · simp
                    · intro y _ hy
                      have : e ≠ (e.1, y) := fun h => hy (congrArg Prod.snd h).symm
                      simp [this]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [h1]; simp
                · have h0 : (∑ y : Fin G.rightSize,
                      if decide (e = (x, y)) = true then 1 else 0) = 0 := by
                    refine Finset.sum_eq_zero fun y _ => ?_
                    have : e ≠ (x, y) := fun h => hx (congrArg Prod.fst h)
                    simp [this]
                  rw [h0]; simp [hx]
          _ = #X' * dL := by
              rw [Finset.sum_congr rfl fun x _ => hreg.2.2.2.2.1 x, Finset.sum_const, smul_eq_mul]
      have hleR : (G.interEdgeCount X' Y' : ℝ) ≤ (#X' : ℝ) * dL := by exact_mod_cast hle_deg
      rw [hEeq, div_le_iff₀ (mul_pos hXpos hdLpos)]
      nlinarith
    have hterm2 : (#X' : ℝ) * #Y' / ((G.leftSize : ℝ) * G.rightSize) ≤ γ := by
      have hYle : (#Y' : ℝ) ≤ G.rightSize := by
        exact_mod_cast (by simpa using Finset.card_le_univ Y' : #Y' ≤ G.rightSize)
      rw [div_le_iff₀ (mul_pos hXpos hYpos)]
      nlinarith
    have hnn1 : 0 ≤ (G.interEdgeCount X' Y' : ℝ) / G.edges.length := by positivity
    have hnn2 : 0 ≤ (#X' : ℝ) * #Y' / ((G.leftSize : ℝ) * G.rightSize) := by positivity
    rw [abs_le]
    constructor <;> linarith

end CslibFrontier.Foundations.Combinatorics.Bipartite
