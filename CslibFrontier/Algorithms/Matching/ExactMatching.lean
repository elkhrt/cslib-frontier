module

public import CslibFrontier.Algorithms.Matching.MVV
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith

/-!
# Exact-Weight Bipartite Matching, Birkhoff Support Faces, and Braces

Combinatorial and polyhedral foundations for exact-weight perfect matching in balanced bipartite
graphs `G : V × V → Bool` over a finite type `V` with edge weights `w : V × V → ℕ`, extending the
perfect-matching and weight vocabulary of `CslibFrontier.Algorithms.Matching.MVV`:

1. **Alternating-cycle reachability** (`exactWeight_iff_exists_disjoint_altCycles`): relative to a
   fixed reference perfect matching `σ₀`, a target weight `t` is attained by a perfect matching of
   `G` if and only if `t` equals `matchingWeight w σ₀` plus the sum of weight displacements over a
   collection of pairwise disjoint alternating cycles of `σ₀` in `G`.
2. **Birkhoff support-face geometry and parallelogram completion** (`isExtreme_supportFace`,
   `supportFace_eq_convexHull`, `extremePoints_supportFace`,
   `exactWeightMatchings_permMatrix_eq_extremePoints_inter`,
   `exactWeightMatchings_permMatrix_subset_extremePoints`, `parallelogram_completion`): the doubly
   stochastic matrices supported on `G` form an extreme face of the Birkhoff polytope equal to the
   convex hull of the permutation matrices of `perfectMatchings G`, its extreme points are precisely
   those permutation matrices, the exact-`t` fiber coincides with the intersection of those extreme
   points with the weight hyperplane, and affine parallelograms of perfect matchings preserve
   membership in every exact-weight fiber.
3. **Braces and 2-extendability** (`IsBrace`, `IsTwoExtendable`, `IsBipartiteConnected`,
   `isBipartiteConnected_of_isBrace`, `isBrace_iff_connected_and_twoExtendable`): for `|V| ≥ 3`,
   the Hall-excess brace condition (`1 ≤ |S| ≤ |V| - 2 → |N(S)| ≥ |S| + 2` together with existence
   of a perfect matching) is equivalent to bipartite connectivity and 2-extendability.

## Main definitions

* `CslibFrontier.Algorithms.Matching.exactWeightMatchings`: perfect matchings of `G` with total
  weight `t`.
* `CslibFrontier.Algorithms.Matching.IsAltCycle`, `cycleWeightDiff`: alternating cycles and their
  weight displacements relative to a reference matching.
* `CslibFrontier.Algorithms.Matching.supportFace`, `weightMatrix`, `frobeniusInner`,
  `weightHyperplane`: the Birkhoff support face and weight hyperplane of a weighted bipartite graph.
* `CslibFrontier.Algorithms.Matching.neighborhood`, `IsBipartiteConnected`, `IsTwoExtendable`,
  `IsBrace`: neighborhood, connectivity, 2-extendability, and brace predicates.

## Main results

* `CslibFrontier.Algorithms.Matching.exactWeight_iff_exists_disjoint_altCycles`
* `CslibFrontier.Algorithms.Matching.isExtreme_supportFace`
* `CslibFrontier.Algorithms.Matching.supportFace_eq_convexHull`
* `CslibFrontier.Algorithms.Matching.extremePoints_supportFace`
* `CslibFrontier.Algorithms.Matching.exactWeightMatchings_permMatrix_eq_extremePoints_inter`
* `CslibFrontier.Algorithms.Matching.exactWeightMatchings_permMatrix_subset_extremePoints`
* `CslibFrontier.Algorithms.Matching.parallelogram_completion`
* `CslibFrontier.Algorithms.Matching.isBipartiteConnected_of_isBrace`
* `CslibFrontier.Algorithms.Matching.isBrace_iff_connected_and_twoExtendable`
-/

public section

namespace CslibFrontier.Algorithms.Matching

open scoped BigOperators
open Finset Matrix Equiv Cslib.Algorithms.Matching

section ExactWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of perfect matchings of a bipartite graph `G : V × V → Bool` whose total weight under
`w : V × V → ℕ` equals `t`. -/
def exactWeightMatchings (G : V × V → Bool) (w : V × V → ℕ) (t : ℕ) : Finset (Perm V) :=
  (perfectMatchings G).filter fun σ ↦ matchingWeight w σ = t

/-- Membership characterization for `exactWeightMatchings`. -/
theorem mem_exactWeightMatchings {G : V × V → Bool} {w : V × V → ℕ} {t : ℕ} {σ : Perm V} :
    σ ∈ exactWeightMatchings G w t ↔ σ ∈ perfectMatchings G ∧ matchingWeight w σ = t := by
  simp [exactWeightMatchings]

/-- A nontrivial cycle permutation `c` on `V` represents an alternating cycle of a perfect
matching `σ₀` in `G` if every non-`σ₀` edge `(i, σ₀ (c i))` for `i ∈ c.support` belongs to `G`. -/
def IsAltCycle (G : V × V → Bool) (σ₀ c : Perm V) : Prop :=
  c.IsCycle ∧ ∀ i ∈ c.support, G (i, σ₀ (c i)) = true

/-- Signed weight displacement of an alternating cycle `c` relative to a perfect matching `σ₀`. -/
def cycleWeightDiff (w : V × V → ℕ) (σ₀ c : Perm V) : ℤ :=
  ∑ i ∈ c.support, ((w (i, σ₀ (c i)) : ℤ) - (w (i, σ₀ i) : ℤ))

private lemma noncommProd_apply_of_not_mem (C : Finset (Perm V))
    (hcomm : (C : Set (Perm V)).Pairwise fun a b ↦ Commute a b)
    {i : V} (hi : ∀ c ∈ C, i ∉ c.support) :
    C.noncommProd id hcomm i = i := by
  classical
  induction C using Finset.induction_on with
  | empty => simp only [Finset.noncommProd_empty, Perm.one_apply]
  | @insert a s has ih =>
    have hcomm_s : (s : Set (Perm V)).Pairwise fun x y ↦ Commute x y :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    rw [Finset.noncommProd_insert_of_notMem s a id hcomm has]
    simp only [id_eq, Perm.mul_apply]
    have hsi : (s.noncommProd (fun x ↦ x) (hcomm.mono fun _ ↦ Finset.mem_insert_of_mem)) i = i :=
      ih hcomm_s (fun c hc ↦ hi c (Finset.mem_insert_of_mem hc))
    rw [hsi]
    have ha : i ∉ a.support := hi a (Finset.mem_insert_self _ _)
    simpa [Perm.mem_support] using ha

private lemma noncommProd_apply_of_mem (C : Finset (Perm V))
    (hdisj : (C : Set (Perm V)).Pairwise Perm.Disjoint)
    (hcomm : (C : Set (Perm V)).Pairwise fun a b ↦ Commute a b)
    {c : Perm V} (hc : c ∈ C) {i : V} (hi : i ∈ c.support) :
    C.noncommProd id hcomm i = c i := by
  classical
  induction C using Finset.induction_on with
  | empty => exact absurd hc (Finset.notMem_empty _)
  | @insert a s has ih =>
    have hsub : (s : Set (Perm V)) ⊆ (insert a s : Finset _) :=
      Finset.coe_subset.mpr (Finset.subset_insert _ _)
    have hdisj_s : (s : Set (Perm V)).Pairwise Perm.Disjoint := hdisj.mono hsub
    have hcomm_s : (s : Set (Perm V)).Pairwise fun x y ↦ Commute x y := hcomm.mono hsub
    rw [Finset.noncommProd_insert_of_notMem s a id hcomm has]
    simp only [id_eq, Perm.mul_apply]
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · have hs_fix :
          (s.noncommProd (fun x ↦ x) (hcomm.mono fun _ ↦ Finset.mem_insert_of_mem)) i = i := by
        refine noncommProd_apply_of_not_mem s hcomm_s fun b hb hbi ↦ ?_
        have hcb : Perm.Disjoint c b :=
          hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb)
            (fun h ↦ has (h ▸ hb))
        exact (hcb i).elim (Perm.mem_support.mp hi) (Perm.mem_support.mp hbi)
      rw [hs_fix]
    · have hsi :
          (s.noncommProd (fun x ↦ x) (hcomm.mono fun _ ↦ Finset.mem_insert_of_mem)) i = c i :=
        ih hdisj_s hcomm_s hcs
      rw [hsi]
      have hac : Perm.Disjoint a c :=
        hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hcs)
          (fun h ↦ has (h ▸ hcs))
      have hci : c (c i) ≠ c i := fun h ↦ Perm.mem_support.mp hi (c.injective h)
      exact (hac (c i)).resolve_right hci

private lemma matchingWeight_mul_noncommProd (w : V × V → ℕ)
    (σ₀ : Perm V) (C : Finset (Perm V))
    (hdisj : (C : Set (Perm V)).Pairwise Perm.Disjoint) :
    (matchingWeight w (σ₀ * C.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)) : ℤ) =
      (matchingWeight w σ₀ : ℤ) + ∑ c ∈ C, cycleWeightDiff w σ₀ c := by
  classical
  let hcomm : (C : Set (Perm V)).Pairwise fun a b ↦ Commute a b :=
    hdisj.mono' fun _ _ h ↦ h.commute
  set τ := C.noncommProd id hcomm
  have hsup_disj : (C : Set (Perm V)).PairwiseDisjoint Perm.support := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁.support c₂.support
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h := hdisj hc₁ hc₂ hne i
    exact h.elim (Perm.mem_support.mp hi₁) (Perm.mem_support.mp hi₂)
  have hdiff :
      (matchingWeight w (σ₀ * τ) : ℤ) - (matchingWeight w σ₀ : ℤ) =
        ∑ i : V, ((w (i, σ₀ (τ i)) : ℤ) - (w (i, σ₀ i) : ℤ)) := by
    rw [matchingWeight_def, matchingWeight_def]
    push_cast
    rw [← Finset.sum_sub_distrib]
    rfl
  have hsum_biUnion :
      ∑ i : V, ((w (i, σ₀ (τ i)) : ℤ) - (w (i, σ₀ i) : ℤ)) =
        ∑ i ∈ C.biUnion Perm.support, ((w (i, σ₀ (τ i)) : ℤ) - (w (i, σ₀ i) : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hall : ∀ c ∈ C, i ∉ c.support := by
      intro c hc hci
      exact hi (Finset.mem_biUnion.mpr ⟨c, hc, hci⟩)
    rw [noncommProd_apply_of_not_mem C hcomm hall, sub_self]
  have hsum_cycles :
      ∑ i ∈ C.biUnion Perm.support, ((w (i, σ₀ (τ i)) : ℤ) - (w (i, σ₀ i) : ℤ)) =
        ∑ c ∈ C, cycleWeightDiff w σ₀ c := by
    rw [Finset.sum_biUnion hsup_disj]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    unfold cycleWeightDiff
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [noncommProd_apply_of_mem C hdisj hcomm hc hi]
  linarith

/-- **Alternating-cycle reachability**: given a reference perfect matching `σ₀` of `G`, an integer
`t` equals the weight of some perfect matching of `G` if and only if `t` equals
`matchingWeight w σ₀` plus the sum of `cycleWeightDiff w σ₀ c` over a collection `C` of pairwise
disjoint alternating cycles of `σ₀` in `G`. -/
theorem exactWeight_iff_exists_disjoint_altCycles (G : V × V → Bool) (w : V × V → ℕ)
    {σ₀ : Perm V} (hσ₀ : σ₀ ∈ perfectMatchings G) (t : ℤ) :
    (∃ σ ∈ perfectMatchings G, (matchingWeight w σ : ℤ) = t) ↔
      ∃ C : Finset (Perm V),
        (∀ c ∈ C, IsAltCycle G σ₀ c) ∧
        (C : Set (Perm V)).Pairwise Perm.Disjoint ∧
        t = (matchingWeight w σ₀ : ℤ) + ∑ c ∈ C, cycleWeightDiff w σ₀ c := by
  classical
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    let τ : Perm V := σ₀⁻¹ * σ
    have hmul : σ₀ * τ = σ := by simp [τ]
    let C : Finset (Perm V) := τ.cycleFactorsFinset
    have hspec := (Perm.cycleFactorsFinset_eq_finset (σ := τ) (s := C)).mp rfl
    obtain ⟨hcyc, hdisj, hprod⟩ := hspec
    refine ⟨C, ?_, hdisj, ?_⟩
    · intro c hc
      refine ⟨hcyc c hc, fun i hi ↦ ?_⟩
      have hτi : τ i = c i := by
        rw [← hprod]
        exact noncommProd_apply_of_mem C hdisj _ hc hi
      have hσi : σ₀ (c i) = σ i := by
        rw [← hτi]
        exact congrArg (fun f : Perm V ↦ f i) hmul
      rw [hσi]
      exact mem_perfectMatchings.mp hσ i
    · have hrc := matchingWeight_mul_noncommProd w σ₀ C hdisj
      rw [hprod, hmul] at hrc
      exact hrc
  · rintro ⟨C, halt, hdisj, rfl⟩
    let τ : Perm V := C.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
    refine ⟨σ₀ * τ, ?_, matchingWeight_mul_noncommProd w σ₀ C hdisj⟩
    rw [mem_perfectMatchings]
    intro i
    simp only [Perm.mul_apply]
    by_cases hex : ∃ c ∈ C, i ∈ c.support
    · obtain ⟨c, hc, hi⟩ := hex
      rw [noncommProd_apply_of_mem C hdisj _ hc hi]
      exact (halt c hc).2 i hi
    · push Not at hex
      rw [noncommProd_apply_of_not_mem C _ hex]
      exact mem_perfectMatchings.mp hσ₀ i

/-! ### Birkhoff support-face geometry and parallelogram completion -/

/-- The support face of a bipartite graph `G` inside the Birkhoff polytope of doubly stochastic
matrices. -/
def supportFace (G : V × V → Bool) : Set (Matrix V V ℝ) :=
  {X | X ∈ doublyStochastic ℝ V ∧ ∀ i j : V, G (i, j) = false → X i j = 0}

/-- The real weight matrix supported on the edges of `G`. -/
def weightMatrix (G : V × V → Bool) (w : V × V → ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G (i, j) then (w (i, j) : ℝ) else 0

/-- Frobenius inner product `∑ i, ∑ j, A i j * B i j` on `V × V` real matrices. -/
def frobeniusInner (A B : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, A i j * B i j

/-- The affine weight hyperplane `{X : ⟨W, X⟩ = t}` associated with `(G, w, t)`. -/
def weightHyperplane (G : V × V → Bool) (w : V × V → ℕ) (t : ℕ) : Set (Matrix V V ℝ) :=
  {X | frobeniusInner (weightMatrix G w) X = (t : ℝ)}

/-- On the permutation matrix of any perfect matching `σ` of `G`, the Frobenius inner product with
`weightMatrix G w` equals `matchingWeight w σ`. -/
theorem frobeniusInner_permMatrix (G : V × V → Bool) (w : V × V → ℕ)
    {σ : Perm V} (hσ : σ ∈ perfectMatchings G) :
    frobeniusInner (weightMatrix G w) (σ.permMatrix ℝ) = (matchingWeight w σ : ℝ) := by
  unfold frobeniusInner weightMatrix
  rw [matchingWeight_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : G (i, σ i) = true := mem_perfectMatchings.mp hσ i
  rw [Finset.sum_eq_single (σ i)]
  · simp [Perm.permMatrix, hmem]
  · intro j _ hj
    have hne : σ i ≠ j := Ne.symm hj
    simp [Perm.permMatrix, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The support face of `G` is convex. -/
theorem convex_supportFace (G : V × V → Bool) : Convex ℝ (supportFace G) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨convex_doublyStochastic hX.1 hY.1 ha hb hab, fun i j hij ↦ ?_⟩
  simp [hX.2 i j hij, hY.2 i j hij]

/-- The support face `supportFace G` is an extreme face of the Birkhoff polytope. -/
theorem isExtreme_supportFace (G : V × V → Bool) :
    IsExtreme ℝ (doublyStochastic ℝ V : Set (Matrix V V ℝ)) (supportFace G) := by
  refine ⟨fun X hX ↦ hX.1, fun Y hY Z hZ X hX hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, hXt⟩ := hseg
  have hpos1 : (0 : ℝ) < 1 - t := sub_pos.mpr ht1
  refine ⟨hY, fun i j hij ↦ ?_⟩
  have hsum : (1 - t) * Y i j + t * Z i j = 0 := by
    have := congrFun (congrFun hXt i) j
    simpa [hX.2 i j hij] using this
  have hY0 : 0 ≤ Y i j := nonneg_of_mem_doublyStochastic hY
  have hZ0 : 0 ≤ Z i j := nonneg_of_mem_doublyStochastic hZ
  nlinarith

private lemma permMatrix_mem_extremePoints_doublyStochastic (σ : Perm V) :
    σ.permMatrix ℝ ∈ (doublyStochastic ℝ V : Set (Matrix V V ℝ)).extremePoints ℝ := by
  refine ⟨permMatrix_mem_doublyStochastic, fun Y hY Z hZ hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, hXt⟩ := hseg
  have hpos1 : (0 : ℝ) < 1 - t := sub_pos.mpr ht1
  apply Matrix.ext
  intro i j
  have hzero : ∀ j' : V, j' ≠ σ i → Y i j' = 0 := by
    intro j' hj'
    have hsum : (1 - t) * Y i j' + t * Z i j' = 0 := by
      have := congrFun (congrFun hXt i) j'
      have hne : σ i ≠ j' := Ne.symm hj'
      simpa [Perm.permMatrix, hne] using this
    have hY0 : 0 ≤ Y i j' := nonneg_of_mem_doublyStochastic hY
    have hZ0 : 0 ≤ Z i j' := nonneg_of_mem_doublyStochastic hZ
    nlinarith
  by_cases hj : j = σ i
  · subst hj
    have hrow : ∑ j' : V, Y i j' = 1 := by
      have := congrFun (mem_doublyStochastic.mp hY).2.1 i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [Finset.sum_eq_single (σ i) (fun j' _ hj' ↦ hzero j' hj')
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hrow
    simp [Perm.permMatrix, hrow]
  · have hne : σ i ≠ j := Ne.symm hj
    simp [Perm.permMatrix, hne, hzero j hj]

/-- The support face `supportFace G` equals the convex hull of the permutation matrices of all
perfect matchings of `G`. -/
theorem supportFace_eq_convexHull (G : V × V → Bool) :
    supportFace G =
      convexHull ℝ ((fun σ : Perm V ↦ σ.permMatrix ℝ) '' (perfectMatchings G : Set _)) := by
  classical
  apply Set.Subset.antisymm
  · intro X hX
    have hmem : X ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Perm V} := by
      rw [← doublyStochastic_eq_convexHull_permMatrix]
      exact hX.1
    rw [_root_.convexHull_eq] at hmem
    obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hmem
    let t' : Finset ι := t.filter fun k ↦ w k ≠ 0
    have hw1' : ∑ k ∈ t', w k = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' ↦ by
        simp only [t', Finset.mem_filter, not_and, Decidable.not_not] at hk'
        exact hk' hk
    have hcm : t'.centerMass w z = t.centerMass w z := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1', Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' ↦ by
        simp only [t', Finset.mem_filter, not_and, Decidable.not_not] at hk'
        simp [hk' hk]
    rw [← hcm, _root_.convexHull_eq]
    refine ⟨ι, t', w, z, fun k hk ↦ hw0 k (Finset.mem_of_mem_filter k hk), hw1', ?_, rfl⟩
    intro k hk
    have hkt : k ∈ t := Finset.mem_of_mem_filter k hk
    have hwk_ne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hwk_pos : 0 < w k := lt_of_le_of_ne (hw0 k hkt) (Ne.symm hwk_ne)
    obtain ⟨σ, hσeq⟩ := hz k hkt
    refine ⟨σ, ?_, hσeq⟩
    rw [Finset.mem_coe, mem_perfectMatchings]
    intro i
    by_contra hnot
    have hfalse : G (i, σ i) = false := Bool.eq_false_iff.mpr hnot
    have hXzero : (t'.centerMass w z) i (σ i) = 0 := by
      rw [hcm]
      exact hX.2 i (σ i) hfalse
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1'] at hXzero
    have hsum_entry :
        (∑ m ∈ t', w m • z m) i (σ i) = ∑ m ∈ t', w m * z m i (σ i) := by
      simp [Matrix.sum_apply]
    rw [hsum_entry] at hXzero
    have hterm_nonneg : ∀ m ∈ t', 0 ≤ w m * z m i (σ i) := by
      intro m hm
      have hmt : m ∈ t := Finset.mem_of_mem_filter m hm
      obtain ⟨τ, hτ⟩ := hz m hmt
      have hzm : 0 ≤ z m i (σ i) := by
        rw [← hτ]
        exact nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic
      exact mul_nonneg (hw0 m hmt) hzm
    have hge : w k * z k i (σ i) ≤ ∑ m ∈ t', w m * z m i (σ i) :=
      Finset.single_le_sum hterm_nonneg hk
    have hzk1 : z k i (σ i) = 1 := by
      rw [← hσeq]
      simp [Perm.permMatrix]
    rw [hzk1, mul_one, hXzero] at hge
    linarith
  · refine convexHull_min ?_ (convex_supportFace G)
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨permMatrix_mem_doublyStochastic, fun i j hij ↦ ?_⟩
    have hne : σ i ≠ j := fun h ↦ by
      have htrue := mem_perfectMatchings.mp hσ i
      rw [h, hij] at htrue
      exact Bool.false_ne_true htrue
    simp [Perm.permMatrix, hne]

/-- The extreme points of `supportFace G` are precisely the permutation matrices of the perfect
matchings of `G`. -/
theorem extremePoints_supportFace (G : V × V → Bool) :
    (supportFace G).extremePoints ℝ =
      (fun σ : Perm V ↦ σ.permMatrix ℝ) '' (perfectMatchings G : Set _) := by
  apply Set.Subset.antisymm
  · rw [supportFace_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨σ, hσ, rfl⟩
    have hmem : σ.permMatrix ℝ ∈ supportFace G := by
      refine ⟨permMatrix_mem_doublyStochastic, fun i j hij ↦ ?_⟩
      have hne : σ i ≠ j := fun h ↦ by
        have htrue := mem_perfectMatchings.mp hσ i
        rw [h, hij] at htrue
        exact Bool.false_ne_true htrue
      simp [Perm.permMatrix, hne]
    rw [(isExtreme_supportFace G).extremePoints_eq]
    exact ⟨hmem, permMatrix_mem_extremePoints_doublyStochastic σ⟩

/-- The permutation matrices of exact-`t` perfect matchings form the intersection of the extreme
points of `supportFace G` with the weight hyperplane `weightHyperplane G w t`. -/
theorem exactWeightMatchings_permMatrix_eq_extremePoints_inter (G : V × V → Bool)
    (w : V × V → ℕ) (t : ℕ) :
    (fun σ : Perm V ↦ σ.permMatrix ℝ) '' (exactWeightMatchings G w t : Set _) =
      (supportFace G).extremePoints ℝ ∩ weightHyperplane G w t := by
  rw [extremePoints_supportFace]
  ext X
  simp only [Set.mem_image, Finset.mem_coe, mem_exactWeightMatchings, Set.mem_inter_iff,
    weightHyperplane, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, ⟨hσ, hrc⟩, rfl⟩
    exact ⟨⟨σ, hσ, rfl⟩, by rw [frobeniusInner_permMatrix G w hσ, hrc]⟩
  · rintro ⟨⟨σ, hσ, rfl⟩, hhyp⟩
    rw [frobeniusInner_permMatrix G w hσ] at hhyp
    exact ⟨σ, ⟨hσ, Nat.cast_injective hhyp⟩, rfl⟩

/-- Every exact-`t` perfect matching yields an extreme point of the affine slice
`supportFace G ∩ weightHyperplane G w t`. -/
theorem exactWeightMatchings_permMatrix_subset_extremePoints (G : V × V → Bool)
    (w : V × V → ℕ) (t : ℕ) :
    (fun σ : Perm V ↦ σ.permMatrix ℝ) '' (exactWeightMatchings G w t : Set _) ⊆
      (supportFace G ∩ weightHyperplane G w t).extremePoints ℝ := by
  rw [exactWeightMatchings_permMatrix_eq_extremePoints_inter]
  rintro X ⟨hXext, hXhyp⟩
  refine ⟨⟨hXext.1, hXhyp⟩, fun Y hY Z hZ hseg ↦ hXext.2 hY.1 hZ.1 hseg⟩

/-- **Parallelogram completion**: if `σ₁, σ₂, σ₃` are exact-`t` perfect matchings of `G` and `σ₄` is
a perfect matching of `G` whose permutation matrix satisfies `P_{σ₄} = P_{σ₁} + P_{σ₃} - P_{σ₂}`,
then `σ₄` also has exact weight `t`. -/
theorem parallelogram_completion (G : V × V → Bool) (w : V × V → ℕ) (t : ℕ)
    {σ₁ σ₂ σ₃ σ₄ : Perm V}
    (h1 : σ₁ ∈ exactWeightMatchings G w t) (h2 : σ₂ ∈ exactWeightMatchings G w t)
    (h3 : σ₃ ∈ exactWeightMatchings G w t) (h4 : σ₄ ∈ perfectMatchings G)
    (haff : σ₄.permMatrix ℝ = σ₁.permMatrix ℝ + σ₃.permMatrix ℝ - σ₂.permMatrix ℝ) :
    σ₄ ∈ exactWeightMatchings G w t := by
  rw [mem_exactWeightMatchings]
  refine ⟨h4, ?_⟩
  have hlin :
      frobeniusInner (weightMatrix G w) (σ₄.permMatrix ℝ) =
        frobeniusInner (weightMatrix G w) (σ₁.permMatrix ℝ) +
          frobeniusInner (weightMatrix G w) (σ₃.permMatrix ℝ) -
          frobeniusInner (weightMatrix G w) (σ₂.permMatrix ℝ) := by
    rw [haff]
    unfold frobeniusInner
    simp only [Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [frobeniusInner_permMatrix G w h4,
    frobeniusInner_permMatrix G w (mem_exactWeightMatchings.mp h1).1,
    frobeniusInner_permMatrix G w (mem_exactWeightMatchings.mp h2).1,
    frobeniusInner_permMatrix G w (mem_exactWeightMatchings.mp h3).1,
    (mem_exactWeightMatchings.mp h1).2,
    (mem_exactWeightMatchings.mp h2).2,
    (mem_exactWeightMatchings.mp h3).2] at hlin
  have heq : (matchingWeight w σ₄ : ℝ) = (t : ℝ) := by linarith
  exact Nat.cast_injective heq

/-! ### Braces, connectivity, and 2-extendability -/

/-- Right-side neighborhood `N_G(S)` of a left-vertex subset `S ⊆ V`. -/
def neighborhood (G : V × V → Bool) (S : Finset V) : Finset V :=
  Finset.univ.filter fun j ↦ ∃ i ∈ S, G (i, j) = true

omit [DecidableEq V] in
/-- Membership characterization for `neighborhood`. -/
theorem mem_neighborhood {G : V × V → Bool} {S : Finset V} {j : V} :
    j ∈ neighborhood G S ↔ ∃ i ∈ S, G (i, j) = true := by
  simp [neighborhood]

/-- A balanced bipartite graph `G` is connected if no nontrivial bipartition cut separates it into
two edge-disjoint nonempty parts. -/
def IsBipartiteConnected (G : V × V → Bool) : Prop :=
  ∀ A₁ B₁ : Finset V,
    (A₁.Nonempty ∨ B₁.Nonempty) →
    (A₁ᶜ.Nonempty ∨ B₁ᶜ.Nonempty) →
    (∃ a ∈ A₁, ∃ b ∈ B₁ᶜ, G (a, b) = true) ∨ (∃ a ∈ A₁ᶜ, ∃ b ∈ B₁, G (a, b) = true)

/-- A balanced bipartite graph `G` is 2-extendable if it has a perfect matching, every single edge
extends to a perfect matching, and every pair of vertex-disjoint edges extends to a perfect
matching. -/
def IsTwoExtendable (G : V × V → Bool) : Prop :=
  (perfectMatchings G).Nonempty ∧
  (∀ i₁ j₁ : V, G (i₁, j₁) = true → ∃ σ ∈ perfectMatchings G, σ i₁ = j₁) ∧
  (∀ i₁ i₂ j₁ j₂ : V, i₁ ≠ i₂ → j₁ ≠ j₂ → G (i₁, j₁) = true → G (i₂, j₂) = true →
    ∃ σ ∈ perfectMatchings G, σ i₁ = j₁ ∧ σ i₂ = j₂)

/-- A balanced bipartite graph `G` is a **brace** if it admits a perfect matching and satisfies the
strict Hall excess condition `|N_G(S)| ≥ |S| + 2` for every nonempty subset `S ⊆ V` with
`|S| ≤ |V| - 2`. -/
def IsBrace (G : V × V → Bool) : Prop :=
  (perfectMatchings G).Nonempty ∧
  ∀ S : Finset V, S.Nonempty → S.card + 2 ≤ Fintype.card V →
    S.card + 2 ≤ (neighborhood G S).card

/-- Every brace on `|V| ≥ 3` vertices per side is bipartite-connected. -/
theorem isBipartiteConnected_of_isBrace (hn : 3 ≤ Fintype.card V)
    {G : V × V → Bool} (hG : IsBrace G) : IsBipartiteConnected G := by
  intro A₁ B₁ hne1 hne2
  by_contra hno
  push Not at hno
  obtain ⟨h12, h21⟩ := hno
  obtain ⟨σ, hσ⟩ := hG.1
  have hσ_mem := mem_perfectMatchings.mp hσ
  have himg1 : A₁.image σ ⊆ B₁ := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    by_contra hbB
    exact h12 a ha (σ a) (Finset.mem_compl.mpr hbB) (hσ_mem a)
  have himg2 : A₁ᶜ.image σ ⊆ B₁ᶜ := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_compl]
    intro hbB
    exact h21 a ha (σ a) hbB (hσ_mem a)
  have hle1 : A₁.card ≤ B₁.card := by
    simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card himg1
  have hle2 : A₁ᶜ.card ≤ B₁ᶜ.card := by
    simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card himg2
  have hAle : A₁.card ≤ Fintype.card V := Finset.card_le_univ A₁
  have hBle : B₁.card ≤ Fintype.card V := Finset.card_le_univ B₁
  have hca : A₁.card + A₁ᶜ.card = Fintype.card V := by
    rw [Finset.card_compl]; omega
  have hcb : B₁.card + B₁ᶜ.card = Fintype.card V := by
    rw [Finset.card_compl]; omega
  have heq : A₁.card = B₁.card := by omega
  have hA1ne : A₁.Nonempty := by
    rcases hne1 with h | h
    · exact h
    · exact Finset.card_pos.mp (by have := Finset.card_pos.mpr h; omega)
  have hA1cne : A₁ᶜ.Nonempty := by
    rcases hne2 with h | h
    · exact h
    · exact Finset.card_pos.mp (by have := Finset.card_pos.mpr h; omega)
  by_cases hsmall : A₁.card + 2 ≤ Fintype.card V
  · have hnbr : neighborhood G A₁ ⊆ B₁ := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := mem_neighborhood.mp hb
      by_contra hbB
      exact h12 a ha b (Finset.mem_compl.mpr hbB) hab
    have hge := hG.2 A₁ hA1ne hsmall
    have hle := Finset.card_le_card hnbr
    omega
  · have hA1c_small : A₁ᶜ.card + 2 ≤ Fintype.card V := by
      have := Finset.card_pos.mpr hA1cne
      omega
    have hnbr2 : neighborhood G A₁ᶜ ⊆ B₁ᶜ := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := mem_neighborhood.mp hb
      rw [Finset.mem_compl]
      intro hbB
      exact h21 a ha b hbB hab
    have hge := hG.2 A₁ᶜ hA1cne hA1c_small
    have hle := Finset.card_le_card hnbr2
    omega

/-- **Characterization of braces**: for `|V| ≥ 3`, a balanced bipartite graph `G` is a brace if
and only if it is bipartite-connected and 2-extendable. -/
theorem isBrace_iff_connected_and_twoExtendable (hn : 3 ≤ Fintype.card V) (G : V × V → Bool) :
    IsBrace G ↔ IsBipartiteConnected G ∧ IsTwoExtendable G := by
  classical
  constructor
  · intro hG
    refine ⟨isBipartiteConnected_of_isBrace hn hG, hG.1, ?_, ?_⟩
    · intro i₁ j₁ hij₁
      let A' := {i : V // i ≠ i₁}
      let B' := {j : V // j ≠ j₁}
      let t : A' → Finset B' := fun i ↦
        Finset.univ.filter fun j : B' ↦ G (i.1, j.1) = true
      have hhall : ∀ S : Finset A', S.card ≤ (S.biUnion t).card := by
        intro S
        by_cases hSne : S.Nonempty
        · let S₀ : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
          have hS₀_card : S₀.card = S.card := Finset.card_map _
          have hS₀_ne : S₀.Nonempty := hSne.map
          have himg :
              (S.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩ =
                (neighborhood G S₀).erase j₁ := by
            ext j
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_biUnion,
              t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_neighborhood,
              S₀]
            constructor
            · rintro ⟨⟨j', hj'⟩, ⟨⟨i', hi'⟩, hiS, hij⟩, rfl⟩
              exact ⟨hj', i', ⟨⟨i', hi'⟩, hiS, rfl⟩, hij⟩
            · rintro ⟨hj', i', ⟨⟨i'', hi''⟩, hiS, rfl⟩, hij⟩
              exact ⟨⟨j, hj'⟩, ⟨⟨i'', hi''⟩, hiS, hij⟩, rfl⟩
          have hcard_bi : (S.biUnion t).card = ((neighborhood G S₀).erase j₁).card := by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg]
          rw [hcard_bi]
          by_cases hle : S₀.card + 2 ≤ Fintype.card V
          · have hge := hG.2 S₀ hS₀_ne hle
            have her : (neighborhood G S₀).card - 1 ≤ ((neighborhood G S₀).erase j₁).card :=
              Finset.pred_card_le_card_erase
            omega
          · have hi1_not : i₁ ∉ S₀ := by
              simp only [S₀, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _ hx
              exact x.2 hx
            have hS₀_le : S₀.card ≤ Fintype.card V - 1 := by
              have hsub : S₀ ⊆ Finset.univ.erase i₁ := fun x hx ↦
                Finset.mem_erase.mpr ⟨fun h ↦ hi1_not (h ▸ hx), Finset.mem_univ _⟩
              simpa using Finset.card_le_card hsub
            obtain ⟨x, hx⟩ := hS₀_ne
            let S₁ := S₀.erase x
            have hS₁_card : S₁.card = S₀.card - 1 := Finset.card_erase_of_mem hx
            have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
            have hge := hG.2 S₁ hS₁_ne (by omega)
            have hmono : (neighborhood G S₁).card ≤ (neighborhood G S₀).card :=
              Finset.card_le_card fun b hb ↦ by
                obtain ⟨a, ha, hab⟩ := mem_neighborhood.mp hb
                exact mem_neighborhood.mpr ⟨a, Finset.mem_of_mem_erase ha, hab⟩
            have her : (neighborhood G S₀).card - 1 ≤ ((neighborhood G S₀).erase j₁).card :=
              Finset.pred_card_le_card_erase
            omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
      obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
      have hcard_eq : Fintype.card A' = Fintype.card B' := by
        simp [A', B', Fintype.card_subtype_compl]
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
      let e := Equiv.ofBijective f hbij
      let σ : Perm V :=
        { toFun := fun i ↦ if h : i = i₁ then j₁ else (e ⟨i, h⟩).1
          invFun := fun j ↦ if h : j = j₁ then i₁ else (e.symm ⟨j, h⟩).1
          left_inv := fun i ↦ by
            by_cases h : i = i₁
            · simp [h]
            · simp only [h, ↓reduceDIte, (e ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun j ↦ by
            by_cases h : j = j₁
            · simp [h]
            · simp only [h, ↓reduceDIte, (e.symm ⟨j, h⟩).2, Subtype.coe_eta,
                Equiv.apply_symm_apply] }
      refine ⟨σ, ?_, by simp [σ]⟩
      rw [mem_perfectMatchings]
      intro i
      by_cases h : i = i₁
      · subst h; simpa [σ] using hij₁
      · simp only [σ, Equiv.coe_fn_mk, h, ↓reduceDIte]
        have := hf ⟨i, h⟩
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    · intro i₁ i₂ j₁ j₂ hi12 hj12 hij₁ hij₂
      let A' := {i : V // i ≠ i₁ ∧ i ≠ i₂}
      let B' := {j : V // j ≠ j₁ ∧ j ≠ j₂}
      let t : A' → Finset B' := fun i ↦
        Finset.univ.filter fun j : B' ↦ G (i.1, j.1) = true
      have hhall : ∀ S : Finset A', S.card ≤ (S.biUnion t).card := by
        intro S
        by_cases hSne : S.Nonempty
        · let S₀ : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
          have hS₀_card : S₀.card = S.card := Finset.card_map _
          have hS₀_ne : S₀.Nonempty := hSne.map
          have hS₀_sub : S₀ ⊆ (Finset.univ.erase i₁).erase i₂ := by
            intro x hx
            obtain ⟨⟨x', hx1, hx2⟩, _, rfl⟩ := Finset.mem_map.mp hx
            exact Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩
          have hS₀_le : S₀.card + 2 ≤ Fintype.card V := by
            have hcard_er : ((Finset.univ.erase i₁).erase i₂).card = Fintype.card V - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              omega
            have := Finset.card_le_card hS₀_sub
            omega
          have himg :
              (S.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩ =
                ((neighborhood G S₀).erase j₁).erase j₂ := by
            ext j
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_biUnion,
              t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_neighborhood,
              S₀]
            constructor
            · rintro ⟨⟨j', hj'1, hj'2⟩, ⟨⟨i', hi'1, hi'2⟩, hiS, hij⟩, rfl⟩
              exact ⟨hj'2, hj'1, i', ⟨⟨i', hi'1, hi'2⟩, hiS, rfl⟩, hij⟩
            · rintro ⟨hj2, hj1, i', ⟨⟨i'', hi''1, hi''2⟩, hiS, rfl⟩, hij⟩
              exact ⟨⟨j, hj1, hj2⟩, ⟨⟨i'', hi''1, hi''2⟩, hiS, hij⟩, rfl⟩
          have hcard_bi : (S.biUnion t).card = (((neighborhood G S₀).erase j₁).erase j₂).card := by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg]
          have hge := hG.2 S₀ hS₀_ne hS₀_le
          have her1 : (neighborhood G S₀).card - 1 ≤ ((neighborhood G S₀).erase j₁).card :=
            Finset.pred_card_le_card_erase
          have her2 :
              ((neighborhood G S₀).erase j₁).card - 1 ≤
                (((neighborhood G S₀).erase j₁).erase j₂).card :=
            Finset.pred_card_le_card_erase
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
      obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
      have hcardA : Fintype.card A' = Fintype.card V - 2 := by
        have heq : Finset.univ.filter (fun i : V ↦ i ≠ i₁ ∧ i ≠ i₂) =
            (Finset.univ.erase i₁).erase i₂ := by
          ext i; simp [and_comm]
        rw [Fintype.card_subtype, heq,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      have hcardB : Fintype.card B' = Fintype.card V - 2 := by
        have heq : Finset.univ.filter (fun j : V ↦ j ≠ j₁ ∧ j ≠ j₂) =
            (Finset.univ.erase j₁).erase j₂ := by
          ext j; simp [and_comm]
        rw [Fintype.card_subtype, heq,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardA.trans hcardB.symm⟩
      let e := Equiv.ofBijective f hbij
      let σ : Perm V :=
        { toFun := fun i ↦
            if h1 : i = i₁ then j₁ else if h2 : i = i₂ then j₂ else (e ⟨i, h1, h2⟩).1
          invFun := fun j ↦
            if h1 : j = j₁ then i₁ else if h2 : j = j₂ then i₂ else (e.symm ⟨j, h1, h2⟩).1
          left_inv := fun i ↦ by
            by_cases h1 : i = i₁
            · simp [h1]
            · by_cases h2 : i = i₂
              · subst h2; simp [hi12.symm, hj12.symm]
              · have he := (e ⟨i, h1, h2⟩).2
                simp only [h1, h2, he.1, he.2, ↓reduceDIte, Subtype.coe_eta,
                  Equiv.symm_apply_apply]
          right_inv := fun j ↦ by
            by_cases h1 : j = j₁
            · simp [h1]
            · by_cases h2 : j = j₂
              · subst h2; simp [hi12.symm, hj12.symm]
              · have he := (e.symm ⟨j, h1, h2⟩).2
                simp only [h1, h2, he.1, he.2, ↓reduceDIte, Subtype.coe_eta,
                  Equiv.apply_symm_apply] }
      refine ⟨σ, ?_, by simp [σ], by simp [σ, hi12.symm]⟩
      rw [mem_perfectMatchings]
      intro i
      by_cases h1 : i = i₁
      · subst h1; simpa [σ] using hij₁
      · by_cases h2 : i = i₂
        · subst h2; simpa [σ, hi12.symm] using hij₂
        · simp only [σ, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
          have := hf ⟨i, h1, h2⟩
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
  · rintro ⟨hconn, hpm, hext1, hext2⟩
    refine ⟨hpm, fun S hSne hScard ↦ ?_⟩
    obtain ⟨σ₀, hσ₀⟩ := hpm
    have hσ₀_mem := mem_perfectMatchings.mp hσ₀
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hS_img_sub : S.image σ₀ ⊆ neighborhood G S := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact mem_neighborhood.mpr ⟨a, ha, hσ₀_mem a⟩
    have hle_nbr : S.card ≤ (neighborhood G S).card := by
      simpa [Finset.card_image_of_injective _ σ₀.injective] using Finset.card_le_card hS_img_sub
    by_contra hlt
    push Not at hlt
    have hno_S_out : ∀ a ∈ S, ∀ b ∈ (neighborhood G S)ᶜ, G (a, b) ≠ true := by
      intro a ha b hb hab
      exact (Finset.mem_compl.mp hb) (mem_neighborhood.mpr ⟨a, ha, hab⟩)
    by_cases heq0 : (neighborhood G S).card = S.card
    · have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
      have hcross := hconn S (neighborhood G S) (Or.inl hSne) (Or.inl hSc_ne)
      rcases hcross with ⟨a, ha, b, hb, hab⟩ | ⟨i₁, hi₁, j₁, hj₁, hij₁⟩
      · exact hno_S_out a ha b hb hab
      · obtain ⟨σ, hσ, hσ1⟩ := hext1 i₁ j₁ hij₁
        have hsub : S.image σ ⊆ (neighborhood G S).erase j₁ := by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          refine Finset.mem_erase.mpr
            ⟨?_, mem_neighborhood.mpr ⟨a, ha, mem_perfectMatchings.mp hσ a⟩⟩
          intro hba
          have hai : a = i₁ := σ.injective (hba.trans hσ1.symm)
          exact (Finset.mem_compl.mp hi₁) (hai ▸ ha)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_erase_of_mem hj₁] at hcard
        omega
    · have heq1 : (neighborhood G S).card = S.card + 1 := by omega
      have hno2 : ∀ i₁ ∈ Sᶜ, ∀ i₂ ∈ Sᶜ, ∀ j₁ ∈ neighborhood G S, ∀ j₂ ∈ neighborhood G S,
          i₁ ≠ i₂ → j₁ ≠ j₂ → G (i₁, j₁) = true → G (i₂, j₂) = true → False := by
        intro i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ hi12 hj12 he1 he2
        obtain ⟨σ, hσ, hσ1, hσ2⟩ := hext2 i₁ i₂ j₁ j₂ hi12 hj12 he1 he2
        have hsub : S.image σ ⊆ ((neighborhood G S).erase j₁).erase j₂ := by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
            mem_neighborhood.mpr ⟨a, ha, mem_perfectMatchings.mp hσ a⟩⟩⟩
          · intro hba
            exact (Finset.mem_compl.mp hi₂) ((σ.injective (hba.trans hσ2.symm)) ▸ ha)
          · intro hba
            exact (Finset.mem_compl.mp hi₁) ((σ.injective (hba.trans hσ1.symm)) ▸ ha)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.injective,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, hj₂⟩),
          Finset.card_erase_of_mem hj₁] at hcard
        omega
      have hdiff_ne : (neighborhood G S \ S.image σ₀).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_img_sub,
          Finset.card_image_of_injective _ σ₀.injective]
        omega
      obtain ⟨j₁, hj₁_sdiff⟩ := hdiff_ne
      have hj₁ : j₁ ∈ neighborhood G S := (Finset.mem_sdiff.mp hj₁_sdiff).1
      have hj₁_not : j₁ ∉ S.image σ₀ := (Finset.mem_sdiff.mp hj₁_sdiff).2
      let i₁ : V := σ₀.symm j₁
      have hi₁ : i₁ ∈ Sᶜ := by
        rw [Finset.mem_compl]
        intro hiS
        exact hj₁_not (Finset.mem_image.mpr ⟨i₁, hiS, Equiv.apply_symm_apply σ₀ j₁⟩)
      have hij₁ : G (i₁, j₁) = true := by
        simpa [i₁] using hσ₀_mem (σ₀.symm j₁)
      by_cases hex2 : ∃ i₂ ∈ Sᶜ, i₂ ≠ i₁ ∧ G (i₂, j₁) = true
      · obtain ⟨i₂, hi₂, hi21, hij₂⟩ := hex2
        have hno_Sc_er : ∀ i ∈ Sᶜ, ∀ j ∈ (neighborhood G S).erase j₁, G (i, j) ≠ true := by
          intro i hi j hj hij
          have hj_ne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          have hj_in : j ∈ neighborhood G S := (Finset.mem_erase.mp hj).2
          by_cases hii1 : i = i₁
          · subst hii1
            exact hno2 i₁ hi i₂ hi₂ j hj_in j₁ hj₁ hi21.symm hj_ne hij hij₂
          · exact hno2 i₁ hi₁ i hi j₁ hj₁ j hj_in (Ne.symm hii1) hj_ne.symm hij₁ hij
        obtain ⟨a₀, ha₀, ha₀j₁⟩ := mem_neighborhood.mp hj₁
        obtain ⟨σ, hσ, hσa₀⟩ := hext1 a₀ j₁ ha₀j₁
        have hsub : ((neighborhood G S).erase j₁).image σ.symm ⊆ S.erase a₀ := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          have haj : G (σ.symm j, j) = true := by
            simpa using mem_perfectMatchings.mp hσ (σ.symm j)
          have haS : σ.symm j ∈ S := by
            by_contra hnot
            exact hno_Sc_er (σ.symm j) (Finset.mem_compl.mpr hnot) j hj haj
          refine Finset.mem_erase.mpr ⟨?_, haS⟩
          intro hEq
          have hjj1 : j = j₁ := by
            have := congrArg σ hEq
            simpa [hσa₀] using this
          exact (Finset.mem_erase.mp hj).1 hjj1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.symm.injective,
          Finset.card_erase_of_mem hj₁, Finset.card_erase_of_mem ha₀] at hcard
        omega
      · push Not at hex2
        let S' : Finset V := Sᶜ.erase i₁
        have hno_S'_N : ∀ i ∈ S', ∀ j ∈ neighborhood G S, G (i, j) ≠ true := by
          intro i hi j hj hij
          have hi_ne : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi_c : i ∈ Sᶜ := (Finset.mem_erase.mp hi).2
          by_cases hjj1 : j = j₁
          · subst hjj1
            exact hex2 i hi_c hi_ne hij
          · exact hno2 i₁ hi₁ i hi_c j₁ hj₁ j hj (Ne.symm hi_ne) (Ne.symm hjj1) hij₁ hij
        have hS'_card : S'.card = Fintype.card V - S.card - 1 := by
          rw [Finset.card_erase_of_mem hi₁, Finset.card_compl]
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hcomp_eq : (insert i₁ S)ᶜ = S' := by
          ext i
          simp [S', and_comm]
        have hcross := hconn (insert i₁ S) (neighborhood G S)
          (Or.inl ⟨i₁, Finset.mem_insert_self _ _⟩)
          (Or.inl (hcomp_eq ▸ hS'_ne))
        rcases hcross with ⟨a, ha, b₂, hb₂, hab₂⟩ | ⟨a, ha, b, hb, hab⟩
        · have hai₁ : a = i₁ := by
            rcases Finset.mem_insert.mp ha with rfl | haS
            · rfl
            · exact absurd hab₂ (hno_S_out a haS b₂ hb₂)
          subst hai₁
          obtain ⟨σ, hσ, hσi₁⟩ := hext1 i₁ b₂ hab₂
          have hsub : S'.image σ ⊆ (neighborhood G S)ᶜ.erase b₂ := by
            intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            have hab : G (a, σ a) = true := mem_perfectMatchings.mp hσ a
            have hbc : σ a ∈ (neighborhood G S)ᶜ := by
              rw [Finset.mem_compl]
              intro hin
              exact hno_S'_N a ha (σ a) hin hab
            refine Finset.mem_erase.mpr ⟨?_, hbc⟩
            intro heq
            exact (Finset.mem_erase.mp ha).1 (σ.injective (heq.trans hσi₁.symm))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ σ.injective, Finset.card_erase_of_mem hb₂,
            Finset.card_compl] at hcard
          omega
        · rw [hcomp_eq] at ha
          exact hno_S'_N a ha b hb hab

end ExactWeight

end CslibFrontier.Algorithms.Matching
