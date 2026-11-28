module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.QueryComplexity.AverageCase
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Combinatorics and Truncation Tools for Randomized Lifting

This module provides density-partition existence (`FullPartition`, `exists_fullPartition`),
finite-list simplex constructors, batched coordinate-query decision trees (`queryFinset`),
expected-cost truncation (`treeTruncateDefault`, `randomizedComplexity_le_of_expectedCost`),
public-coin protocol amplification (`publicCoin_amplify_le`), and finite-support PMF truncation
(`exists_finset_simplex_of_pmf`).

## Main definitions

* `FullPartition`: exhaustive density partition of a finite subset into dense fixed-coordinate
  pieces with an entropy potential bound.
* `queryFinset`: decision tree querying all coordinates in a finite set before branching.
* `treeTruncateDefault`: depth truncation of a decision tree with a default output.

## Main results

* `exists_fullPartition`: every nonempty finite set admits a `FullPartition`.
* `randomizedComplexity_le_of_expectedCost`: Markov truncation bound converting expected query
  cost into worst-case randomized query complexity.
* `publicCoin_amplify_le`: majority/plurality amplification for public-coin communication
  protocols with arbitrary output types.
-/

public section
namespace CslibFrontier.Computability.Communication.Lifting

open CslibFrontier.Computability.QueryComplexity

open Cslib Cslib.Communication Cslib.Communication.Lifting Convexity Finset Probability
open scoped BigOperators NNReal

/-! ### Elementary entropy and logarithm inequalities -/

section Entropy

/-- `1 / Real.log 2 ≤ 2`, since `Real.exp (-1 / 2) ≥ 1 / 2`. -/
theorem one_div_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hlog2]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_le_log (Real.exp_pos _) h2
  linarith

/-- Binary entropy bound: for nonnegative `a, b` with `a + b > 0`,
`(a / (a + b)) log₂((a + b) / a) + (b / (a + b)) log₂((a + b) / b) ≤ 1`. -/
theorem binary_entropy_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    a / (a + b) * Real.logb 2 ((a + b) / a) +
      b / (a + b) * Real.logb 2 ((a + b) / b) ≤ 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rcases ha.eq_or_lt with rfl | ha'
  · have hbpos : b ≠ 0 := by linarith
    simp [div_self hbpos]
  rcases hb.eq_or_lt with rfl | hb'
  · have hapos : a ≠ 0 := ha'.ne'
    simp [div_self hapos]
  set p := a / (a + b)
  set q := b / (a + b)
  have hp : 0 < p := div_pos ha' hab
  have hq : 0 < q := div_pos hb' hab
  have hpq : p + q = 1 := by
    dsimp [p, q]; field_simp
  have h1 : Real.log ((a + b) / (2 * a)) ≤ (a + b) / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((a + b) / (2 * b)) ≤ (a + b) / (2 * b) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hl1 : Real.log ((a + b) / (2 * a)) = Real.log ((a + b) / a) - Real.log 2 := by
    rw [show (a + b) / (2 * a) = ((a + b) / a) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)]
  have hl2 : Real.log ((a + b) / (2 * b)) = Real.log ((a + b) / b) - Real.log 2 := by
    rw [show (a + b) / (2 * b) = ((a + b) / b) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)]
  have hm1 : p * (Real.log ((a + b) / a) - Real.log 2) ≤ 1 / 2 - p := by
    have hmul := mul_le_mul_of_nonneg_left (hl1 ▸ h1) hp.le
    have heq : p * ((a + b) / (2 * a) - 1) = 1 / 2 - p := by
      dsimp [p]; field_simp
    linarith
  have hm2 : q * (Real.log ((a + b) / b) - Real.log 2) ≤ 1 / 2 - q := by
    have hmul := mul_le_mul_of_nonneg_left (hl2 ▸ h2) hq.le
    have heq : q * ((a + b) / (2 * b) - 1) = 1 / 2 - q := by
      dsimp [q]; field_simp
    linarith
  have hlog : p * Real.log ((a + b) / a) + q * Real.log ((a + b) / b) ≤ Real.log 2 := by
    nlinarith
  simp only [Real.logb]
  have hcomb : p * (Real.log ((a + b) / a) / Real.log 2) +
      q * (Real.log ((a + b) / b) / Real.log 2) =
      (p * Real.log ((a + b) / a) + q * Real.log ((a + b) / b)) / Real.log 2 := by ring
  rw [hcomb, div_le_one hlog2]
  exact hlog

/-- Single-step telescoping inequality for the partition entropy potential
`Φ(w) = w * log(N / w) + w`. -/
private theorem entropy_step_le {N w p : ℝ} (hN : 0 < N) (hp : 0 < p) (hpw : p ≤ w) :
    p * Real.log (N / w) ≤
      (w * Real.log (N / w) + w) - ((w - p) * Real.log (N / (w - p)) + (w - p)) := by
  have hw : 0 < w := lt_of_lt_of_le hp hpw
  rcases hpw.eq_or_lt with rfl | hlt
  · simp; linarith
  · have hwp : 0 < w - p := sub_pos.mpr hlt
    have hlog := Real.log_le_sub_one_of_pos (div_pos hw hwp)
    have hmul : (w - p) * Real.log (w / (w - p)) ≤ p := by
      have := mul_le_mul_of_nonneg_left hlog hwp.le
      have heq : (w - p) * (w / (w - p) - 1) = p := by field_simp; ring
      linarith
    have hdiv : Real.log (N / (w - p)) - Real.log (N / w) = Real.log (w / (w - p)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have halg : (w * Real.log (N / w) + w) -
        ((w - p) * Real.log (N / (w - p)) + (w - p)) - p * Real.log (N / w) =
        p - (w - p) * (Real.log (N / (w - p)) - Real.log (N / w)) := by ring
    linarith [hdiv ▸ hmul]

end Entropy

/-! ### Full density-restoring partitions -/

section FullPartitionSec

variable {n m : ℕ}

/-- A complete density-restoring partition of `X` into nonempty pairwise-disjoint `τ`-dense pieces
covering all of `X`, together with the telescoping entropy bound on piece sizes and query counts.
-/
structure FullPartition (τ : ℝ) (F : Finset (Fin n)) (X : Finset (Fin n → Fin m))
    (L : List (Piece n m)) : Prop where
  subset : ∀ q ∈ L, q.P ⊆ X
  nonempty : ∀ q ∈ L, q.P.Nonempty
  pairwise : L.Pairwise fun q q' => Disjoint q.P q'.P
  I_subset : ∀ q ∈ L, q.I ⊆ F
  fixed : ∀ q ∈ L, ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i
  dense : ∀ q ∈ L, IsDense τ (F \ q.I) q.P
  cover : ∀ x ∈ X, ∃ q ∈ L, x ∈ q.P
  entropy_bound : (L.map fun q => (#q.P : ℝ) *
    (Real.logb 2 ((#X : ℝ) / #q.P) - (#q.I : ℝ) * Real.logb 2 τ)).sum ≤
    (#X : ℝ) / Real.log 2

/-- Summing any function over pairwise-disjoint subsets equals summing over their union. -/
private theorem sum_list_pieces_eq {α : Type*} {X : Finset α}
    (g : α → ℝ) : ∀ {L : List (Finset α)},
      (∀ s ∈ L, s ⊆ X) →
      L.Pairwise Disjoint →
      (∀ x ∈ X, ∃ s ∈ L, x ∈ s) →
      (L.map fun s => ∑ x ∈ s, g x).sum = ∑ x ∈ X, g x
  | [], _, _, hcov => by
    have hX : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨_, hmem, _⟩ := hcov x hx
      cases hmem
    simp [hX]
  | s :: L, hsub, hpw, hcov => by
    classical
    obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
    have hsX : s ⊆ X := hsub s List.mem_cons_self
    have hsub' : ∀ t ∈ L, t ⊆ X \ s := fun t ht =>
      subset_sdiff.mpr ⟨hsub t (List.mem_cons_of_mem _ ht), (hdisj t ht).symm⟩
    have hcov' : ∀ x ∈ X \ s, ∃ t ∈ L, x ∈ t := fun x hx => by
      obtain ⟨hxX, hxs⟩ := mem_sdiff.mp hx
      obtain ⟨t, ht, hxt⟩ := hcov x hxX
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd hxt hxs
      · exact ⟨t, ht', hxt⟩
    have ih := sum_list_pieces_eq (X := X \ s) g hsub' hpw' hcov'
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Finset.sum_union disjoint_sdiff, union_sdiff_of_subset hsX]

/-- Any sum over `X` splits as the sum over the pieces of a `FullPartition`. -/
theorem FullPartition.sum_eq {τ : ℝ} {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {L : List (Piece n m)} (hL : FullPartition τ F X L) (g : (Fin n → Fin m) → ℝ) :
    (L.map fun q => ∑ x ∈ q.P, g x).sum = ∑ x ∈ X, g x := by
  have h := sum_list_pieces_eq (X := X) g (L := L.map Piece.P)
    (fun s hs => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hL.subset q hq)
    (List.pairwise_map.mpr hL.pairwise)
    (fun x hx => by obtain ⟨q, hq, hxq⟩ := hL.cover x hx; exact ⟨q.P, List.mem_map_of_mem hq, hxq⟩)
  simpa [List.map_map, Function.comp_def] using h

/-- The piece cardinalities of a `FullPartition` sum exactly to `#X`. -/
theorem FullPartition.sum_card {τ : ℝ} {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)}
    {L : List (Piece n m)} (hL : FullPartition τ F X L) :
    (L.map fun q => (#q.P : ℝ)).sum = #X := by
  simpa using hL.sum_eq (fun _ => (1 : ℝ))

/-- Every `X` admits a complete density-restoring `FullPartition` for any `τ > 0`. -/
theorem exists_fullPartition {τ : ℝ} (hτ : 0 < τ) (F : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : ∃ L, FullPartition τ F X L := by
  classical
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
  suffices h : ∀ k, ∀ W ⊆ X, #W = k → ∃ L : List (Piece n m),
      (∀ q ∈ L, q.P ⊆ W) ∧ (∀ q ∈ L, q.P.Nonempty) ∧
      L.Pairwise (fun q q' => Disjoint q.P q'.P) ∧
      (∀ q ∈ L, q.I ⊆ F) ∧ (∀ q ∈ L, ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
      (∀ q ∈ L, IsDense τ (F \ q.I) q.P) ∧
      (∀ x ∈ W, ∃ q ∈ L, x ∈ q.P) ∧
      (L.map fun q => (#q.P : ℝ) *
        (Real.log ((#X : ℝ) / #q.P) - (#q.I : ℝ) * Real.log τ)).sum ≤
        (#W : ℝ) * Real.log ((#X : ℝ) / #W) + #W by
    obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h _ X subset_rfl rfl
    refine ⟨L, h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [div_self hXpos.ne', Real.log_one, mul_zero, zero_add] at h8
    have hdiv : ∀ L' : List (Piece n m),
        (L'.map fun q => (#q.P : ℝ) *
          (Real.logb 2 ((#X : ℝ) / #q.P) - (#q.I : ℝ) * Real.logb 2 τ)).sum =
        (L'.map fun q => (#q.P : ℝ) *
          (Real.log ((#X : ℝ) / #q.P) - (#q.I : ℝ) * Real.log τ)).sum / Real.log 2 := by
      intro L'
      induction L' with
      | nil => simp
      | cons q L' ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        simp only [Real.logb]
        ring
    rw [hdiv L]
    exact div_le_div_of_nonneg_right h8 hlog2.le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWX hWk
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨I, α, hIF, hW, hmax, hstrict⟩ := exists_max_violates_or_empty (W := W) x₀ F τ
  set P := agreeOn W I α
  have hPW : P ⊆ W := filter_subset _ _
  have hPne : P.Nonempty := agreeOn_nonempty_of_card_le ⟨x₀, hx₀⟩ hW
  have hPpos : (0 : ℝ) < #P := by exact_mod_cast hPne.card_pos
  have hWpos : (0 : ℝ) < #W := by exact_mod_cast Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
  have hPWcard : #P ≤ #W := card_le_card hPW
  have hlt : #(W \ P) < k := by
    rw [← hWk]
    exact card_lt_card (sdiff_ssubset hPW hPne)
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    ih _ hlt (W \ P) (sdiff_subset.trans hWX) rfl
  refine ⟨⟨I, α, P⟩ :: L,
    List.forall_mem_cons.mpr ⟨hPW, fun q hq => (h1 q hq).trans sdiff_subset⟩,
    List.forall_mem_cons.mpr ⟨hPne, h2⟩,
    List.Pairwise.cons (fun q hq => disjoint_of_subset_right (h1 q hq) disjoint_sdiff) h3,
    List.forall_mem_cons.mpr ⟨hIF, h4⟩,
    List.forall_mem_cons.mpr ⟨fun x hx i hi => (mem_filter.mp hx).2 i hi, h5⟩,
    List.forall_mem_cons.mpr ⟨isDense_agreeOn hτ hW hmax hIF hstrict, h6⟩, ?_, ?_⟩
  · intro x hxW
    by_cases hxP : x ∈ P
    · exact ⟨⟨I, α, P⟩, List.mem_cons_self, hxP⟩
    · obtain ⟨q, hq, hxq⟩ := h7 x (mem_sdiff.mpr ⟨hxW, hxP⟩)
      exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
  · simp only [List.map_cons, List.sum_cons]
    have hsdiff : (#(W \ P) : ℝ) = (#W : ℝ) - #P := by
      rw [card_sdiff_of_subset hPW, Nat.cast_sub hPWcard]
    rw [hsdiff] at h8
    have hlogI : Real.log ((#X : ℝ) / #P) - (#I : ℝ) * Real.log τ ≤
        Real.log ((#X : ℝ) / #W) := by
      have hdiv : (#W : ℝ) / #P ≤ τ ^ #I := (div_le_iff₀ hPpos).mpr (by linarith [hW])
      have hlog := Real.log_le_log (div_pos hWpos hPpos) hdiv
      rw [Real.log_pow] at hlog
      have hsub : Real.log ((#X : ℝ) / #P) - Real.log ((#X : ℝ) / #W) =
          Real.log ((#W : ℝ) / #P) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      linarith
    have hstep1 : (#P : ℝ) * (Real.log ((#X : ℝ) / #P) - (#I : ℝ) * Real.log τ) ≤
        (#P : ℝ) * Real.log ((#X : ℝ) / #W) :=
      mul_le_mul_of_nonneg_left hlogI hPpos.le
    have hstep2 := entropy_step_le hXpos hPpos ((Nat.cast_le (α := ℝ)).mpr hPWcard)
    linarith

end FullPartitionSec

/-! ### List-weighted `StdSimplex` mixtures -/

section SimplexList

variable {α : Type*}

/-- Build a finitely supported weight function from a list of `(item, weight)` pairs. -/
private noncomputable def finsuppOfList (w : α → ℝ) : List α → (α →₀ ℝ)
  | [] => 0
  | a :: L => Finsupp.single a (w a) + finsuppOfList w L

private theorem finsuppOfList_nonneg {w : α → ℝ} :
    ∀ {L : List α}, (∀ a ∈ L, 0 ≤ w a) → ∀ x, 0 ≤ finsuppOfList w L x
  | [], _, x => by simp [finsuppOfList]
  | a :: L, hw, x => by
    classical
    simp only [finsuppOfList, Finsupp.add_apply, Finsupp.single_apply]
    have h1 : 0 ≤ if a = x then w a else 0 := by
      split_ifs
      · exact hw a List.mem_cons_self
      · exact le_rfl
    exact add_nonneg h1 (finsuppOfList_nonneg (fun b hb => hw b (List.mem_cons_of_mem _ hb)) x)

private theorem finsuppOfList_sum {w : α → ℝ} {g : α → ℝ → ℝ}
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a r₁ r₂, g a (r₁ + r₂) = g a r₁ + g a r₂) :
    ∀ L : List α, (finsuppOfList w L).sum g = (L.map fun a => g a (w a)).sum
  | [] => by simp [finsuppOfList]
  | a :: L => by
    rw [finsuppOfList, Finsupp.sum_add_index' hg0 hgadd, Finsupp.sum_single_index (hg0 a),
      finsuppOfList_sum hg0 hgadd L, List.map_cons, List.sum_cons]

/-- A finitely supported probability distribution formed by assigning weight `w a` to each
element `a` of a list `L` with nonnegative weights summing to `1`. -/
noncomputable def simplexOfList (L : List α) (w : α → ℝ) (hw : ∀ a ∈ L, 0 ≤ w a)
    (hsum : (L.map w).sum = 1) : StdSimplex ℝ α where
  weights := finsuppOfList w L
  nonneg := finsuppOfList_nonneg hw
  total := by
    simpa [Finsupp.sum] using
      (finsuppOfList_sum (w := w) (g := fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl) L).trans
        hsum

/-- Expectation of `g` under `simplexOfList`. -/
theorem sum_simplexOfList (L : List α) (w : α → ℝ) (hw : ∀ a ∈ L, 0 ≤ w a)
    (hsum : (L.map w).sum = 1) (g : α → ℝ) :
    ((simplexOfList L w hw hsum).weights.sum fun a r => r * g a) =
      (L.map fun a => w a * g a).sum :=
  finsuppOfList_sum (g := fun a r => r * g a) (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _) L

/-- Support of `simplexOfList` is contained in `L`. -/
theorem mem_of_mem_support_simplexOfList {L : List α} {w : α → ℝ} {hw : ∀ a ∈ L, 0 ≤ w a}
    {hsum : (L.map w).sum = 1} {x : α} (hx : x ∈ (simplexOfList L w hw hsum).weights.support) :
    x ∈ L := by
  have hne : finsuppOfList w L x ≠ 0 := Finsupp.mem_support_iff.mp hx
  clear hw hsum hx
  induction L with
  | nil => simp [finsuppOfList] at hne
  | cons a L ih =>
    classical
    simp only [finsuppOfList, Finsupp.add_apply, Finsupp.single_apply] at hne
    by_cases hax : a = x
    · exact hax ▸ List.mem_cons_self
    · simp only [hax, ↓reduceIte, zero_add] at hne
      exact List.mem_cons_of_mem _ (ih hne)

end SimplexList

/-! ### Multi-coordinate decision-tree querying and depth truncation -/

section TreeHelpers

variable {ι O : Type*}

/-- Override a base Boolean assignment `β` with values of `z` on the coordinates in `l`. -/
def overrideList [DecidableEq ι] (β : ι → Bool) (l : List ι) (z : ι → Bool) : ι → Bool :=
  fun i => if i ∈ l then z i else β i

/-- Query all coordinates in a list `l` (updating a running assignment `β`) and pass the resulting
assignment to a continuation `k`. -/
def queryList [DecidableEq ι] (β : ι → Bool) :
    List ι → ((ι → Bool) → DecisionTree ι O) → DecisionTree ι O
  | [], k => k β
  | i :: l, k =>
    .node i (queryList (Function.update β i false) l k)
      (queryList (Function.update β i true) l k)

private theorem overrideList_update_cons [DecidableEq ι] (β : ι → Bool) (i : ι) (l : List ι)
    (z : ι → Bool) :
    overrideList (Function.update β i (z i)) l z = overrideList β (i :: l) z := by
  funext j
  simp only [overrideList, List.mem_cons]
  by_cases hjl : j ∈ l
  · simp [hjl]
  · by_cases hji : j = i
    · subst hji; simp [hjl]
    · simp [hjl, hji]

/-- Evaluation of `queryList`. -/
@[simp] theorem eval_queryList [DecidableEq ι] (β : ι → Bool) (l : List ι)
    (k : (ι → Bool) → DecisionTree ι O) (z : ι → Bool) :
    (queryList β l k).eval z = (k (overrideList β l z)).eval z := by
  induction l generalizing β with
  | nil =>
    have h : overrideList β [] z = β := by funext j; simp [overrideList]
    simp [queryList, h]
  | cons i l ih =>
    cases hzi : z i
    · simp only [queryList, DecisionTree.eval_node, hzi, Bool.cond_false, ih]
      congr 2
      rw [← hzi]
      exact overrideList_update_cons β i l z
    · simp only [queryList, DecisionTree.eval_node, hzi, Bool.cond_true, ih]
      congr 2
      rw [← hzi]
      exact overrideList_update_cons β i l z

/-- Executed query cost of `queryList`. -/
@[simp] theorem cost_queryList [DecidableEq ι] (β : ι → Bool) (l : List ι)
    (k : (ι → Bool) → DecisionTree ι O) (z : ι → Bool) :
    (queryList β l k).cost z = l.length + (k (overrideList β l z)).cost z := by
  induction l generalizing β with
  | nil =>
    have h : overrideList β [] z = β := by funext j; simp [overrideList]
    simp [queryList, h]
  | cons i l ih =>
    cases hzi : z i
    · simp only [queryList, DecisionTree.cost_node, hzi, Bool.cond_false, ih, List.length_cons]
      have hupd : overrideList (Function.update β i false) l z = overrideList β (i :: l) z := by
        rw [← hzi]; exact overrideList_update_cons β i l z
      rw [hupd]
      omega
    · simp only [queryList, DecisionTree.cost_node, hzi, Bool.cond_true, ih, List.length_cons]
      have hupd : overrideList (Function.update β i true) l z = overrideList β (i :: l) z := by
        rw [← hzi]; exact overrideList_update_cons β i l z
      rw [hupd]
      omega

/-- Query every coordinate of a `Finset` `I` and pass the queried bit vector (extended by `false`
outside `I`) to a continuation `k`. -/
noncomputable def queryFinset [DecidableEq ι] (I : Finset ι)
    (k : (ι → Bool) → DecisionTree ι O) : DecisionTree ι O :=
  queryList (fun _ => false) I.toList k

/-- Evaluation of `queryFinset`. -/
@[simp] theorem eval_queryFinset [DecidableEq ι] (I : Finset ι)
    (k : (ι → Bool) → DecisionTree ι O) (z : ι → Bool) :
    (queryFinset I k).eval z = (k fun i => if i ∈ I then z i else false).eval z := by
  rw [queryFinset, eval_queryList]
  congr 2
  funext i
  simp [overrideList]

/-- Executed query cost of `queryFinset`. -/
@[simp] theorem cost_queryFinset [DecidableEq ι] (I : Finset ι)
    (k : (ι → Bool) → DecisionTree ι O) (z : ι → Bool) :
    (queryFinset I k).cost z = #I + (k fun i => if i ∈ I then z i else false).cost z := by
  rw [queryFinset, cost_queryList, Finset.length_toList]
  congr 2
  congr 1
  funext i
  simp [overrideList]

/-- Truncate a decision tree at depth `d`, replacing deeper subtrees with `.leaf default`. -/
def treeTruncateDefault [Inhabited O] : ℕ → DecisionTree ι O → DecisionTree ι O
  | _, .leaf o => .leaf o
  | 0, .node _ _ _ => .leaf default
  | d + 1, .node i t₀ t₁ => .node i (treeTruncateDefault d t₀) (treeTruncateDefault d t₁)

/-- `treeTruncateDefault d t` has depth at most `d`. -/
theorem depth_treeTruncateDefault_le [Inhabited O] :
    ∀ (d : ℕ) (t : DecisionTree ι O), (treeTruncateDefault d t).depth ≤ d
  | _, .leaf _ => by simp [treeTruncateDefault]
  | 0, .node _ _ _ => by simp [treeTruncateDefault]
  | d + 1, .node _ t₀ t₁ => by
    simp only [treeTruncateDefault, DecisionTree.depth_node]
    have h0 := depth_treeTruncateDefault_le d t₀
    have h1 := depth_treeTruncateDefault_le d t₁
    omega

/-- `treeTruncateDefault d t` agrees with `t` on every input `x` with `t.cost x ≤ d`. -/
theorem eval_treeTruncateDefault_of_cost_le [Inhabited O] :
    ∀ {d : ℕ} {t : DecisionTree ι O} {x : ι → Bool},
      t.cost x ≤ d → (treeTruncateDefault d t).eval x = t.eval x
  | _, .leaf _, _, _ => by simp [treeTruncateDefault]
  | 0, .node _ _ _, x, hc => by
    simp only [DecisionTree.cost_node] at hc
    omega
  | d + 1, .node i t₀ t₁, x, hc => by
    cases hxi : x i
    · simp only [DecisionTree.cost_node, hxi, Bool.cond_false] at hc
      simp only [treeTruncateDefault, DecisionTree.eval_node, hxi, Bool.cond_false]
      exact eval_treeTruncateDefault_of_cost_le (by omega)
    · simp only [DecisionTree.cost_node, hxi, Bool.cond_true] at hc
      simp only [treeTruncateDefault, DecisionTree.eval_node, hxi, Bool.cond_true]
      exact eval_treeTruncateDefault_of_cost_le (by omega)

/-- Truncating a randomized decision tree at depth `d` yields a tree of depth at most `d`. -/
theorem depth_map_treeTruncateDefault_le [Inhabited O] (μ : RandomizedDecisionTree ι O) (d : ℕ) :
    RandomizedDecisionTree.depth (μ.map (treeTruncateDefault d)) ≤ d := by
  refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
  obtain ⟨t₀, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  exact depth_treeTruncateDefault_le d t₀

/-- Markov's inequality for depth truncation: truncating `μ` at depth `d` adds at most
`μ.expectedCost x / (d + 1)` to its error probability on `x`. -/
theorem errorProb_map_treeTruncateDefault_le [Inhabited O] (μ : RandomizedDecisionTree ι O)
    (d : ℕ) (f : (ι → Bool) → O) (x : ι → Bool) :
    RandomizedDecisionTree.errorProb (μ.map (treeTruncateDefault d)) f x ≤
      μ.errorProb f x + μ.expectedCost x / ((d : ℝ) + 1) := by
  classical
  rw [RandomizedDecisionTree.errorProb_eq_sum, sum_simplexMap,
    RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.expectedCost_eq_sum]
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hpt : ∀ t : DecisionTree ι O,
      (if (treeTruncateDefault d t).eval x = f x then (0 : ℝ) else 1) ≤
        (if t.eval x = f x then (0 : ℝ) else 1) + (t.cost x : ℝ) / ((d : ℝ) + 1) := by
    intro t
    by_cases hc : t.cost x ≤ d
    · rw [eval_treeTruncateDefault_of_cost_le hc]
      have : (0 : ℝ) ≤ (t.cost x : ℝ) / ((d : ℝ) + 1) := by positivity
      linarith
    · have hge : (d : ℝ) + 1 ≤ t.cost x := by exact_mod_cast (by omega : d + 1 ≤ t.cost x)
      have h1 : (1 : ℝ) ≤ (t.cost x : ℝ) / ((d : ℝ) + 1) := (one_le_div hd).mpr hge
      split_ifs <;> linarith
  calc (μ.weights.sum fun t w =>
          w * if (treeTruncateDefault d t).eval x = f x then (0 : ℝ) else 1)
      ≤ μ.weights.sum fun t w =>
          w * ((if t.eval x = f x then (0 : ℝ) else 1) + (t.cost x : ℝ) / ((d : ℝ) + 1)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (μ.weights_nonneg t)
    _ = (μ.weights.sum fun t w => w * if t.eval x = f x then (0 : ℝ) else 1) +
          (μ.weights.sum fun t w => w * (t.cost x : ℝ)) / ((d : ℝ) + 1) := by
        simp only [Finsupp.sum, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]

/-- A randomized tree with expected cost `≤ E` and error `≤ η` on every input implies a
worst-case complexity bound via depth truncation. -/
theorem randomizedComplexity_le_of_expectedCost [Finite ι] [Inhabited O]
    {μ : RandomizedDecisionTree ι O} {f : (ι → Bool) → O} {η E : ℝ} {d : ℕ} {ε : ℝ≥0}
    (hcomp : μ.Computes η f) (hcost : ∀ x, μ.expectedCost x ≤ E)
    (herr : η + E / ((d : ℝ) + 1) ≤ ε) :
    QueryComplexity.randomizedComplexity ε f ≤ d := by
  refine (QueryComplexity.randomizedComplexity_le_depth
      (μ := (μ.map (treeTruncateDefault d) : RandomizedDecisionTree ι O)) ?_).trans
    (depth_map_treeTruncateDefault_le μ d)
  intro x
  have h1 := errorProb_map_treeTruncateDefault_le μ d f x
  have h2 := hcomp x
  have h3 := div_le_div_of_nonneg_right (hcost x) (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
  linarith

end TreeHelpers

/-! ### General plurality amplification for public-coin communication protocols -/

section PublicCoinAmplify

variable {X Y O : Type*}

/-- Strict-plurality amplification for public-coin communication protocols over any nonempty
output type: if `ecomplexityFun ε f ≤ c` with `ε ≤ 1 / 2`, then
`ecomplexityFun ((4 * ε * (1 - ε)) ^ r) f ≤ 2 * r * c`. -/
theorem publicCoin_amplify_le [Inhabited O] {f : X → Y → O} {ε : ℝ} {c : ℕ}
    (hε : ε ≤ 1 / 2) (hf : PublicCoin.ecomplexityFun ε f ≤ c) (r : ℕ) :
    PublicCoin.ecomplexityFun ((4 * ε * (1 - ε)) ^ r) f ≤ (2 * r * c : ℕ) := by
  classical
  obtain ⟨μ, hsol, hdep⟩ := PublicCoin.ecomplexity_le_iff.mp hf
  let μ' : PublicCoin X Y O :=
    (Probability.PMF.iid μ (2 * r)).map fun ps => Protocol.runAll ps plurality
  refine PublicCoin.ecomplexity_le_iff.mpr ⟨μ', ?_, ?_⟩
  · intro x _ y _
    set e : Protocol X Y O → Bool := fun p => decide (p.run x y ≠ f x y)
    have he : ((μ.map e) true).toReal ≤ ε := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      have hpre : e ⁻¹' {true} = {p : Protocol X Y O | p.run x y ≠ f x y} := by
        ext p; simp [e]
      rw [hpre]
      simpa [PublicCoin.errorProb, PMF.errorProb, ne_eq, eq_comm] using hsol x trivial y trivial
    have hiid := Probability.PMF.iid_card_ge_le he hε r
    refine le_trans ?_ hiid
    simp only [PublicCoin.errorProb, PMF.errorProb, μ', PMF.toOuterMeasure_map_apply,
      Probability.PMF.iid_map]
    refine Probability.PMF.toOuterMeasure_toReal_mono _ fun ps hps => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_runAll] at hps ⊢
    have hcard := le_card_ne_of_plurality_ne (fun i => (ps i).run x y) (f x y) (Ne.symm hps)
    have hsub : 2 * r - 2 * r / 2 = r := by omega
    rw [hsub] at hcard
    simpa [e] using hcard
  · refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
    obtain ⟨ps, hps, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    have hps' : ∀ i : Fin (2 * r), (ps i).depth ≤ c := fun i => by
      have hi : ps i ∈ μ.support := by
        rw [PMF.mem_support_iff, Probability.PMF.iid_apply] at hps
        intro hzero
        exact hps (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
      exact_mod_cast (PublicCoin.depth_le_depth hi).trans hdep
    exact_mod_cast Protocol.depth_runAll_le hps'

/-- Constant-factor amplification for `PublicCoin.ecomplexityFun`: error `1 / 3` amplifies to
error `1 / 15` at a factor-`50` communication blowup. -/
theorem publicCoin_amplify_one_third_to_one_fifteenth [Inhabited O] {f : X → Y → O} {c : ℕ}
    (hf : PublicCoin.ecomplexityFun (1 / 3) f ≤ c) :
    PublicCoin.ecomplexityFun (1 / 15) f ≤ (50 * c : ℕ) := by
  have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) ^ 25 ≤ 1 / 15 := by norm_num
  have hamp := publicCoin_amplify_le (by norm_num) hf 25
  have hcast : ((2 * 25 * c : ℕ) : ℕ∞) = ((50 * c : ℕ) : ℕ∞) := by
    congr 1
  exact (PublicCoin.ecomplexity_anti hpow).trans (hamp.trans_eq hcast)

/-- Finite-support truncation of any `PMF`: for any `0 < δ < 1`, there is a finitely supported
`StdSimplex` supported inside `μ.support` whose weights are at most `1 / (1 - δ)` times the
`PMF` weights. -/
theorem exists_finset_simplex_of_pmf {α : Type*} (μ : PMF α) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ ν : StdSimplex ℝ α,
      (∀ a ∈ ν.weights.support, a ∈ μ.support) ∧
      (∀ a, ν.weights a ≤ (μ a).toReal / (1 - δ)) := by
  classical
  have h1δ : 0 < 1 - δ := by linarith
  have hltE : ENNReal.ofReal (1 - δ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  have hhas : HasSum (fun a => μ a) 1 := μ.hasSum_coe_one
  obtain ⟨S₀, hS₀⟩ := ((tendsto_order.mp hhas).1 _ hltE).exists
  let S : Finset α := S₀.filter fun a => μ a ≠ 0
  have hS_sum : ∑ a ∈ S, μ a = ∑ a ∈ S₀, μ a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : μ a = 0 <;> simp [h]
  let M : ℝ := ∑ a ∈ S, (μ a).toReal
  have hM_eq : ENNReal.ofReal M = ∑ a ∈ S, μ a := by
    dsimp [M]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_toReal (μ.apply_ne_top a)
  have hM_gt : 1 - δ < M := by
    have hlt' : ENNReal.ofReal (1 - δ) < ENNReal.ofReal M := by rw [hM_eq, hS_sum]; exact hS₀
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1δ.le).mp hlt'
  have hM_pos : 0 < M := lt_trans h1δ hM_gt
  let w : α → ℝ := fun a => if a ∈ S then (μ a).toReal / M else 0
  let ν : StdSimplex ℝ α :=
    { weights := Finsupp.onFinset S w fun a ha => by
        by_contra hnot
        exact ha (by simp [w, hnot])
      nonneg := fun a => by
        simp only [Finsupp.onFinset_apply, w]
        split_ifs
        · exact div_nonneg ENNReal.toReal_nonneg hM_pos.le
        · exact le_rfl
      total := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ => rfl)]
        have hsum : ∑ a ∈ S, w a = 1 := by
          rw [Finset.sum_congr rfl (g := fun a => (μ a).toReal / M) fun a ha => by simp [w, ha],
            ← Finset.sum_div, div_self hM_pos.ne']
        simpa [Finsupp.onFinset_apply] using hsum }
  refine ⟨ν, fun a ha => ?_, fun a => ?_⟩
  · have haS : a ∈ S := by
      by_contra hna
      exact Finsupp.mem_support_iff.mp ha (by simp [ν, w, hna])
    exact (PMF.mem_support_iff _ _).mpr (Finset.mem_filter.mp haS).2
  · simp only [ν, Finsupp.onFinset_apply, w]
    split_ifs
    · exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg h1δ hM_gt.le
    · exact div_nonneg ENNReal.toReal_nonneg h1δ.le

end PublicCoinAmplify

end CslibFrontier.Computability.Communication.Lifting
