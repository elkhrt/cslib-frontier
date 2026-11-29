module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Graph Partitions and Low-Degree Downward Cut Sequences

This module proves two finite-graph cut theorems for simple graphs on `Fin n` with `m` edges and
maximum degree at most `Δ`:

1. **Balanced random partition**: by a second-moment (Chebyshev) calculation over uniformly random
   Rademacher bipartitions, at least a quarter of all bipartitions simultaneously have cut size at
   most `m / 2 + √m` and total degree on each side at most `m + 2 √(m Δ)`.
2. **Low-degree downward cut rearrangement**: starting from any balanced bipartition and greedily
   expanding toward `Finset.univ` and shrinking toward `∅` by one vertex at a time produces a
   downward vertex-set sequence `V = S₀ ⊃ S₁ ⊃ ⋯ ⊃ Sₙ = ∅` whose every cut has size at most
   `m / 2 + √(m Δ) + Δ`.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.cutSize`: number of edges crossing a cut
  `(S, Sᶜ)`.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.IsBalancedPartition`: cut and side-degree
  balance bounds for a bipartition.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.IsDownwardSeq`: single-vertex downward
  sequence from `Finset.univ` to `∅`.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.lowDegGreedyOrder`: greedy two-sided vertex
  removal ordering initialized from a bipartition.

## Main results

* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.balanced_partition_random_prob`: at least
  `1/4` of all bipartitions are balanced.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.exists_balancedPartition`: existence of a
  balanced bipartition.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.lowDegGreedyOrder_spec`: cut upper bound
  along the greedy downward sequence induced by a balanced bipartition.
* `CslibFrontier.Foundations.Combinatorics.SimpleGraph.exists_downwardSeq_lowDeg`: every graph of
  maximum degree at most `Δ` admits a downward sequence with all cuts at most `m / 2 + √(m Δ) + Δ`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open scoped BigOperators Finset

/-! ### Graph Cuts and Greedy Improvement Identities -/

/-- Number of edges of a simple graph `G` crossing the cut `(S, Sᶜ)`. -/
@[expose]
def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ∑ u ∈ S, #(Sᶜ.filter (G.Adj u))

/-- `cutSize` is symmetric under taking complements. -/
theorem cutSize_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  simp only [compl_compl]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬G.Adj v u := fun hv => h hv.symm
    simp [h, h']

/-- The empty cut has size `0`. -/
theorem cutSize_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutSize G ∅ = 0 := by simp [cutSize]

/-- The universal cut has size `0`. -/
theorem cutSize_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutSize G Finset.univ = 0 := by simp [cutSize]

/-- Exact delta identity when inserting a vertex `v ∉ S` into `S`:
`cutSize G (insert v S) + 2 * #(S.filter (G.Adj v)) = cutSize G S + G.degree v`. -/
theorem cutSize_insert_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) :
    cutSize G (insert v S) + 2 * #(S.filter (G.Adj v)) = cutSize G S + G.degree v := by
  have hcompl : (insert v S)ᶜ = Sᶜ.erase v := by
    ext x; simp [Finset.mem_erase]
  have hdeg : G.degree v = #(S.filter (G.Adj v)) + #((Sᶜ.erase v).filter (G.Adj v)) := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hdisj : Disjoint (S.filter (G.Adj v)) ((Sᶜ.erase v).filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.1 hx1).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_filter.1 hx2).1).2
      exact (Finset.mem_compl.1 h2) h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_compl]
    constructor
    · intro hadj
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS, hadj⟩
      · exact Or.inr ⟨⟨fun hxv => (G.ne_of_adj hadj) hxv.symm, hxS⟩, hadj⟩
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
  have hcut : cutSize G (insert v S) =
      #((Sᶜ.erase v).filter (G.Adj v)) + ∑ u ∈ S, #((Sᶜ.erase v).filter (G.Adj u)) := by
    unfold cutSize
    rw [hcompl, Finset.sum_insert hv]
  have hsum : ∑ u ∈ S, #(Sᶜ.filter (G.Adj u)) =
      (∑ u ∈ S, #((Sᶜ.erase v).filter (G.Adj u))) + #(S.filter (G.Adj v)) := by
    have hvSc : v ∈ Sᶜ := Finset.mem_compl.2 hv
    have hpt : ∀ u ∈ S, #(Sᶜ.filter (G.Adj u)) =
        #((Sᶜ.erase v).filter (G.Adj u)) + if G.Adj u v then 1 else 0 := by
      intro u _
      have herase : Sᶜ.filter (G.Adj u) =
          if G.Adj u v then insert v ((Sᶜ.erase v).filter (G.Adj u))
          else (Sᶜ.erase v).filter (G.Adj u) := by
        split_ifs with huv
        · ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hxv : x = v
          · subst hxv; simp [hvSc, huv]
          · simp [hxv]
        · ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨hx, hux⟩
            exact ⟨⟨fun hxv => huv (hxv ▸ hux), hx⟩, hux⟩
          · intro ⟨⟨_, hx⟩, hux⟩; exact ⟨hx, hux⟩
      rw [herase]
      split_ifs with huv
      · rw [Finset.card_insert_of_notMem]
        simp
      · simp
    calc ∑ u ∈ S, #(Sᶜ.filter (G.Adj u))
        = ∑ u ∈ S, (#((Sᶜ.erase v).filter (G.Adj u)) + if G.Adj u v then 1 else 0) :=
          Finset.sum_congr rfl hpt
      _ = (∑ u ∈ S, #((Sᶜ.erase v).filter (G.Adj u))) +
            ∑ u ∈ S, (if G.Adj u v then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ u ∈ S, #((Sᶜ.erase v).filter (G.Adj u))) + #(S.filter (G.Adj v)) := by
          congr 1
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : G.Adj u v
          · simp [h, h.symm]
          · have h' : ¬G.Adj v u := fun hv => h hv.symm
            simp [h, h']
  change cutSize G S = _ at hsum
  omega

/-- Exact delta identity when erasing a vertex `v ∈ S` from `S`. -/
theorem cutSize_erase_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    cutSize G (S.erase v) + 2 * #(Sᶜ.filter (G.Adj v)) = cutSize G S + G.degree v := by
  have h1 := cutSize_insert_add G (S := Sᶜ) (v := v) (by simp [hv])
  have h2 : insert v Sᶜ = (S.erase v)ᶜ := by
    ext x; simp [or_iff_not_imp_left]
  rw [h2, cutSize_compl, cutSize_compl] at h1
  exact h1

/-- Inserting a vertex changes `cutSize` by at most its degree. -/
theorem cutSize_insert_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) :
    cutSize G (insert v S) ≤ cutSize G S + G.degree v ∧
      cutSize G S ≤ cutSize G (insert v S) + G.degree v := by
  have h := cutSize_insert_add G hv
  have hle : #(S.filter (G.Adj v)) ≤ G.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hx ⊢
    exact hx.2
  omega

/-- Erasing a vertex changes `cutSize` by at most its degree. -/
theorem cutSize_erase_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    cutSize G (S.erase v) ≤ cutSize G S + G.degree v ∧
      cutSize G S ≤ cutSize G (S.erase v) + G.degree v := by
  have h := cutSize_erase_add G hv
  have hle : #(Sᶜ.filter (G.Adj v)) ≤ G.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hx ⊢
    exact hx.2
  omega

/-- Greedy improvement lemma for insertion: if `∑ v ∈ Sᶜ, deg(v) < 2 * cutSize G S`, then some
vertex `v ∈ Sᶜ` strictly decreases the cut when inserted into `S`. -/
theorem exists_insert_cutSize_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)}
    (hdeg : ∑ v ∈ Sᶜ, G.degree v < 2 * cutSize G S) :
    ∃ v ∈ Sᶜ, cutSize G (insert v S) < cutSize G S := by
  have hsum : ∑ v ∈ Sᶜ, cutSize G (insert v S) + 2 * cutSize G S =
      #Sᶜ * cutSize G S + ∑ v ∈ Sᶜ, G.degree v := by
    have h1 : ∑ v ∈ Sᶜ, (cutSize G (insert v S) + 2 * #(S.filter (G.Adj v))) =
        ∑ v ∈ Sᶜ, (cutSize G S + G.degree v) :=
      Finset.sum_congr rfl fun v hv => cutSize_insert_add G (Finset.mem_compl.1 hv)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at h1
    have hcut : ∑ v ∈ Sᶜ, #(S.filter (G.Adj v)) = cutSize G S := by
      rw [← cutSize_compl]
      unfold cutSize
      simp
    rw [hcut] at h1
    exact h1
  have hlt : ∑ v ∈ Sᶜ, cutSize G (insert v S) < ∑ _v ∈ Sᶜ, cutSize G S := by
    rw [Finset.sum_const, smul_eq_mul]
    omega
  by_contra hall
  push Not at hall
  exact hlt.not_ge (Finset.sum_le_sum fun v hv => hall v hv)

/-- Greedy improvement lemma for erasure: if `∑ v ∈ S, deg(v) < 2 * cutSize G S`, then some
vertex `v ∈ S` strictly decreases the cut when erased from `S`. -/
theorem exists_erase_cutSize_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)}
    (hdeg : ∑ v ∈ S, G.degree v < 2 * cutSize G S) :
    ∃ v ∈ S, cutSize G (S.erase v) < cutSize G S := by
  have hdeg' : ∑ v ∈ (Sᶜ)ᶜ, G.degree v < 2 * cutSize G Sᶜ := by
    simpa [cutSize_compl] using hdeg
  obtain ⟨v, hv, hlt⟩ := exists_insert_cutSize_lt G hdeg'
  have hvS : v ∈ S := by simpa using hv
  have heq : insert v Sᶜ = (S.erase v)ᶜ := by
    ext x; simp [or_iff_not_imp_left]
  rw [heq, cutSize_compl, cutSize_compl] at hlt
  exact ⟨v, hvS, hlt⟩

/-! ### Balanced Random Partitions via Rademacher Second Moments -/

/-- A bipartition `(V₁, V₁ᶜ)` is balanced with respect to degree bound `Δ` when its cut size is at
most `m / 2 + √m` and the total degree on each side is at most `m + 2 √(m Δ)`, where `m` is the
number of edges of `G`. -/
def IsBalancedPartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (V₁ : Finset (Fin n)) : Prop :=
  let m : ℝ := G.edgeFinset.card
  (cutSize G V₁ : ℝ) ≤ m / 2 + Real.sqrt m ∧
    (∑ v ∈ V₁, G.degree v : ℝ) ≤ m + 2 * Real.sqrt (m * Δ) ∧
    (∑ v ∈ V₁ᶜ, G.degree v : ℝ) ≤ m + 2 * Real.sqrt (m * Δ)

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private theorem radSign_sq (b : Bool) : radSign b * radSign b = 1 := by
  cases b <;> simp [radSign]

private theorem radSign_not (b : Bool) : radSign (!b) = -radSign b := by
  cases b <;> simp [radSign]

private def edgeRadSign {n : ℕ} (r : Fin n → Bool) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => radSign (r u) * radSign (r v), fun _ _ => mul_comm _ _⟩

private theorem sum_radSign_pair_eq_zero {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    ∑ r : Fin n → Bool, radSign (r u) * radSign (r v) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r => Function.update r u (!r u)
      invFun := fun r => Function.update r u (!r u)
      left_inv := fun r => by
        funext x; by_cases hx : x = u <;> simp [hx]
      right_inv := fun r => by
        funext x; by_cases hx : x = u <;> simp [hx] }
  have hneg : ∀ r : Fin n → Bool,
      radSign (flip r u) * radSign (flip r v) = -(radSign (r u) * radSign (r v)) := by
    intro r
    simp [flip, Function.update_of_ne huv.symm, radSign_not]
  have hsum : ∑ r : Fin n → Bool, radSign (r u) * radSign (r v) =
      ∑ r : Fin n → Bool, radSign (flip r u) * radSign (flip r v) :=
    (Equiv.sum_comp flip (fun r => radSign (r u) * radSign (r v))).symm
  simp only [hneg, Finset.sum_neg_distrib] at hsum
  linarith

private theorem sum_edgeRadSign_mul_eq_zero {n : ℕ} {e₁ e₂ : Sym2 (Fin n)}
    (h1 : ¬e₁.IsDiag) (h2 : ¬e₂.IsDiag) (hne : e₁ ≠ e₂) :
    ∑ r : Fin n → Bool, edgeRadSign r e₁ * edgeRadSign r e₂ = 0 := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [Sym2.mk_isDiag_iff] at h1 h2
      have huniq : ∃ w : Fin n,
          ((w = u₁ ∨ w = v₁) ∧ w ≠ u₂ ∧ w ≠ v₂) ∨
          ((w = u₂ ∨ w = v₂) ∧ w ≠ u₁ ∧ w ≠ v₁) := by
        by_cases hu1 : u₁ ≠ u₂ ∧ u₁ ≠ v₂
        · exact ⟨u₁, Or.inl ⟨Or.inl rfl, hu1.1, hu1.2⟩⟩
        · by_cases hv1 : v₁ ≠ u₂ ∧ v₁ ≠ v₂
          · exact ⟨v₁, Or.inl ⟨Or.inr rfl, hv1.1, hv1.2⟩⟩
          · push Not at hu1 hv1
            exfalso
            by_cases h11 : u₁ = u₂
            · have hv12 : v₁ = v₂ := by
                by_contra h
                have : v₁ = u₂ := by
                  by_cases h' : v₁ = u₂
                  · exact h'
                  · exact absurd (hv1 h') h
                exact h1 (h11.trans this.symm)
              exact hne (by subst h11 hv12; rfl)
            · have hu12 : u₁ = v₂ := hu1 h11
              have hv12 : v₁ = u₂ := by
                by_contra h
                have : v₁ = v₂ := hv1 h
                exact h1 (hu12.trans this.symm)
              exact hne (by subst hu12 hv12; exact Sym2.eq_swap)
      obtain ⟨w, hw⟩ := huniq
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun r => Function.update r w (!r w)
          invFun := fun r => Function.update r w (!r w)
          left_inv := fun r => by funext x; by_cases hx : x = w <;> simp [hx]
          right_inv := fun r => by funext x; by_cases hx : x = w <;> simp [hx] }
      have hneg : ∀ r : Fin n → Bool,
          edgeRadSign (flip r) s(u₁, v₁) * edgeRadSign (flip r) s(u₂, v₂) =
            -(edgeRadSign r s(u₁, v₁) * edgeRadSign r s(u₂, v₂)) := by
        intro r
        simp only [edgeRadSign, Sym2.lift_mk]
        rcases hw with ⟨hw1 | hw1, hw2, hw3⟩ | ⟨hw1 | hw1, hw2, hw3⟩
        · subst hw1
          simp [flip, Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm hw2),
            Function.update_of_ne (Ne.symm hw3), radSign_not]
        · subst hw1
          simp [flip, Function.update_of_ne h1, Function.update_of_ne (Ne.symm hw2),
            Function.update_of_ne (Ne.symm hw3), radSign_not]
        · subst hw1
          simp [flip, Function.update_of_ne (Ne.symm h2), Function.update_of_ne (Ne.symm hw2),
            Function.update_of_ne (Ne.symm hw3), radSign_not]
        · subst hw1
          simp [flip, Function.update_of_ne h2, Function.update_of_ne (Ne.symm hw2),
            Function.update_of_ne (Ne.symm hw3), radSign_not]
      have hsum : ∑ r : Fin n → Bool, edgeRadSign r s(u₁, v₁) * edgeRadSign r s(u₂, v₂) =
          ∑ r : Fin n → Bool,
            edgeRadSign (flip r) s(u₁, v₁) * edgeRadSign (flip r) s(u₂, v₂) :=
        (Equiv.sum_comp flip _).symm
      simp only [hneg, Finset.sum_neg_distrib] at hsum
      linarith

private theorem two_mul_cutSize_sub_eq_sum_rad {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n → Bool) :
    2 * (cutSize G (Finset.univ.filter fun v => r v = true) : ℝ) - G.edgeFinset.card =
      -∑ e ∈ G.edgeFinset, edgeRadSign r e := by
  let S : Finset (Fin n) := Finset.univ.filter fun v => r v = true
  have hcut : (cutSize G S : ℝ) =
      ∑ e ∈ G.edgeFinset, (1 - edgeRadSign r e) / 2 := by
    have h2 : 2 * (cutSize G S : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (1 - radSign (r u) * radSign (r v)) / 2 else 0 := by
      have hleft : (cutSize G S : ℝ) =
          ∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v ∧ r u = true ∧ r v = false then (1 : ℝ) else 0 := by
        unfold cutSize
        push_cast
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : r u = true
        · simp only [hu, ↓reduceIte, Finset.card_filter, Nat.cast_sum]
          rw [show Sᶜ = Finset.univ.filter (fun v => r v = false) by ext x; simp [S],
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : r v = false <;> by_cases hadj : G.Adj u v <;> simp [hv, hadj]
        · simp [hu]
      have hright : (cutSize G S : ℝ) =
          ∑ u : Fin n, ∑ v : Fin n,
            if G.Adj u v ∧ r u = false ∧ r v = true then (1 : ℝ) else 0 := by
        rw [← cutSize_compl]
        unfold cutSize
        push_cast
        rw [compl_compl, show Sᶜ = Finset.univ.filter (fun v => r v = false) by ext x; simp [S],
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : r u = false
        · simp only [hu, ↓reduceIte, Finset.card_filter, Nat.cast_sum, S, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : r v = true <;> by_cases hadj : G.Adj u v <;> simp [hv, hadj]
        · simp [hu]
      have hadd := congrArg₂ (· + ·) hleft hright
      simp only [← two_mul, ← Finset.sum_add_distrib] at hadd
      rw [hadd]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj u v
      · cases hu : r u <;> cases hv : r v <;> simp [hadj, radSign]
      · simp [hadj]
    have hdbl : 2 * ∑ e ∈ G.edgeFinset, (1 - edgeRadSign r e) / 2 =
        ∑ u : Fin n, ∑ v : Fin n,
          if G.Adj u v then (1 - radSign (r u) * radSign (r v)) / 2 else 0 := by
      have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2),
            (1 - radSign (r p.1) * radSign (r p.2)) / 2 =
          2 * ∑ e ∈ G.edgeFinset, (1 - edgeRadSign r e) / 2 := by
        have hsum_fib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2))
          (t := G.edgeFinset) (g := fun p : Fin n × Fin n => s(p.1, p.2))
          (f := fun p : Fin n × Fin n => (1 - radSign (r p.1) * radSign (r p.2)) / 2)
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.mem_edgeFinset] at hp ⊢
            exact hp)
        rw [← hsum_fib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
          have hne : u ≠ v := G.ne_of_adj huv
          have hfib : (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).filter
              (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, h | h⟩
              · exact Or.inl h
              · exact Or.inr h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [hfib, Finset.sum_pair (by intro h; exact hne (congrArg Prod.fst h))]
          simp only [edgeRadSign, Sym2.lift_mk]
          ring
      rw [← hbij, ← Finset.sum_product']
      rw [Finset.sum_filter]
      rfl
    linarith
  rw [hcut, Finset.mul_sum]
  have hterm : ∑ e ∈ G.edgeFinset, 2 * ((1 - edgeRadSign r e) / 2) =
      ∑ e ∈ G.edgeFinset, (1 - edgeRadSign r e) := by
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem sum_deg_sub_eq_sum_rad {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → Bool) :
    2 * (∑ v ∈ Finset.univ.filter (fun v => r v = true), G.degree v : ℝ) -
        2 * (G.edgeFinset.card : ℝ) =
      ∑ v : Fin n, (G.degree v : ℝ) * radSign (r v) := by
  have hhand : (∑ v : Fin n, G.degree v : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← hhand, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hrv : r v
  · simp only [radSign, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [radSign, ↓reduceIte]; ring

/-- Over uniformly random bipartitions `r : Fin n → Bool`, strictly more than `5/8` (hence at least
`1/4`) satisfy both the cut and side-degree balance bounds of `IsBalancedPartition`. -/
theorem balanced_partition_random_prob {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    2 ^ n ≤ 4 * #(@Finset.filter _ (fun r : Fin n → Bool =>
      IsBalancedPartition G Δ (Finset.univ.filter fun v => r v = true))
      (Classical.decPred _) Finset.univ) := by
  classical
  let m : ℕ := G.edgeFinset.card
  let S : (Fin n → Bool) → Finset (Fin n) := fun r => Finset.univ.filter fun v => r v = true
  have hcardU : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp
  by_cases hm0 : m = 0
  · have hdeg0 : ∀ v : Fin n, G.degree v = 0 := by
      intro v
      have hsum : ∑ u : Fin n, G.degree u = 0 := by
        rw [G.sum_degrees_eq_twice_card_edges]; simp [m, hm0]
      exact (Finset.sum_eq_zero_iff.1 hsum) v (Finset.mem_univ v)
    have hcut0 : ∀ r : Fin n → Bool, cutSize G (S r) = 0 := by
      intro r
      have hle : cutSize G (S r) ≤ ∑ u ∈ S r, G.degree u := by
        unfold cutSize
        refine Finset.sum_le_sum fun u _ => ?_
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
        refine Finset.card_le_card fun v hv => ?_
        simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv ⊢
        exact hv.2
      have : ∑ u ∈ S r, G.degree u = 0 := Finset.sum_eq_zero fun u _ => hdeg0 u
      omega
    have hall : ∀ r : Fin n → Bool, IsBalancedPartition G Δ (S r) := by
      intro r
      refine ⟨?_, ?_, ?_⟩
      · simp [hcut0 r, m, hm0]
      · simp [hdeg0, m, hm0]
      · simp [hdeg0, m, hm0]
    have hfilt : (Finset.univ.filter fun r : Fin n → Bool => IsBalancedPartition G Δ (S r)) =
        Finset.univ := by
      ext r; simp [hall r]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
  have hΔpos : (0 : ℝ) < Δ := by
    by_contra hle
    have hΔ0 : Δ = 0 := by
      have : (Δ : ℝ) ≤ 0 := le_of_not_gt hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hsum : ∑ v : Fin n, G.degree v = 0 :=
      Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (hΔ0 ▸ hΔ v)
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    exact hm0 (by omega)
  have hmom1 : ∑ r : Fin n → Bool, (2 * (cutSize G (S r) : ℝ) - m) ^ 2 = (2 : ℝ) ^ n * m := by
    have hrew : ∀ r : Fin n → Bool,
        (2 * (cutSize G (S r) : ℝ) - m) ^ 2 =
          ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset, edgeRadSign r e₁ * edgeRadSign r e₂ := by
      intro r
      rw [two_mul_cutSize_sub_eq_sum_rad G r, neg_sq, sq, Finset.sum_mul_sum]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc ∑ e₁ ∈ G.edgeFinset, ∑ r : Fin n → Bool, ∑ e₂ ∈ G.edgeFinset,
            edgeRadSign r e₁ * edgeRadSign r e₂
        = ∑ e₁ ∈ G.edgeFinset, ∑ e₂ ∈ G.edgeFinset, ∑ r : Fin n → Bool,
            edgeRadSign r e₁ * edgeRadSign r e₂ := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
      _ = ∑ e₁ ∈ G.edgeFinset, (2 : ℝ) ^ n := by
          refine Finset.sum_congr rfl fun e₁ he₁ => ?_
          rw [Finset.sum_eq_single e₁]
          · have hsq : ∀ r : Fin n → Bool, edgeRadSign r e₁ * edgeRadSign r e₁ = 1 := by
              intro r
              induction e₁ using Sym2.ind with
              | _ u v =>
                simp only [edgeRadSign, Sym2.lift_mk]
                calc radSign (r u) * radSign (r v) * (radSign (r u) * radSign (r v))
                    = (radSign (r u) * radSign (r u)) * (radSign (r v) * radSign (r v)) := by ring
                  _ = 1 := by rw [radSign_sq, radSign_sq, mul_one]
            simp [hsq]
          · intro e₂ he₂ hne
            exact sum_edgeRadSign_mul_eq_zero (G.not_isDiag_of_mem_edgeFinset he₁)
              (G.not_isDiag_of_mem_edgeFinset he₂) hne.symm
          · intro h; exact absurd he₁ h
      _ = (2 : ℝ) ^ n * m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmom2 : ∑ r : Fin n → Bool,
      ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 ≤ (2 : ℝ) ^ n * (m * Δ / 2) := by
    have h4 : ∑ r : Fin n → Bool,
        (2 * (∑ v ∈ S r, G.degree v : ℝ) - 2 * m) ^ 2 =
        (2 : ℝ) ^ n * ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := by
      have hrew : ∀ r : Fin n → Bool,
          (2 * (∑ v ∈ S r, G.degree v : ℝ) - 2 * m) ^ 2 =
            ∑ u : Fin n, ∑ v : Fin n,
              (G.degree u : ℝ) * G.degree v * (radSign (r u) * radSign (r v)) := by
        intro r
        rw [sum_deg_sub_eq_sum_rad G r, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hrew]
      rw [Finset.sum_comm]
      calc ∑ u : Fin n, ∑ r : Fin n → Bool, ∑ v : Fin n,
              (G.degree u : ℝ) * G.degree v * (radSign (r u) * radSign (r v))
          = ∑ u : Fin n, ∑ v : Fin n, (G.degree u : ℝ) * G.degree v *
              ∑ r : Fin n → Bool, radSign (r u) * radSign (r v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ u : Fin n, (G.degree u : ℝ) ^ 2 * (2 : ℝ) ^ n := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · simp only [radSign_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                hcardU, sq]
            · intro v _ huv
              rw [sum_radSign_pair_eq_zero huv.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ u) h
        _ = (2 : ℝ) ^ n * ∑ u : Fin n, (G.degree u : ℝ) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
    have hdeg_sq : ∑ u : Fin n, (G.degree u : ℝ) ^ 2 ≤ 2 * m * Δ := by
      calc ∑ u : Fin n, (G.degree u : ℝ) ^ 2
          ≤ ∑ u : Fin n, (G.degree u : ℝ) * Δ := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hΔ u)) (Nat.cast_nonneg _)
        _ = (∑ u : Fin n, (G.degree u : ℝ)) * Δ := (Finset.sum_mul _ _ _).symm
        _ = 2 * m * Δ := by
            have hhand : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * m := by
              exact_mod_cast G.sum_degrees_eq_twice_card_edges
            rw [hhand]
    have hscale : ∑ r : Fin n → Bool, (2 * (∑ v ∈ S r, G.degree v : ℝ) - 2 * m) ^ 2 =
        4 * ∑ r : Fin n → Bool, ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    nlinarith
  let Bad₁ := Finset.univ.filter fun r : Fin n → Bool =>
    (m : ℝ) / 2 + Real.sqrt m < (cutSize G (S r) : ℝ)
  let Bad₂ := Finset.univ.filter fun r : Fin n → Bool =>
    2 * Real.sqrt (m * Δ) < |(∑ v ∈ S r, G.degree v : ℝ) - m|
  have hBad1 : (4 : ℝ) * #Bad₁ < (2 : ℝ) ^ n := by
    by_cases hne : Bad₁.Nonempty
    · have hgt : (#Bad₁ : ℝ) * (4 * m) < ∑ r ∈ Bad₁, (2 * (cutSize G (S r) : ℝ) - m) ^ 2 := by
        have hpt : ∀ r ∈ Bad₁, 4 * (m : ℝ) < (2 * (cutSize G (S r) : ℝ) - m) ^ 2 := by
          intro r hr
          have h := (Finset.mem_filter.1 hr).2
          have hpos : 0 < 2 * Real.sqrt m := by positivity
          have hsub : 2 * Real.sqrt m < 2 * (cutSize G (S r) : ℝ) - m := by linarith
          have hsq : (2 * Real.sqrt m) ^ 2 < (2 * (cutSize G (S r) : ℝ) - m) ^ 2 :=
            sq_lt_sq' (by linarith) hsub
          have h4m : (2 * Real.sqrt m) ^ 2 = 4 * m := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hmpos)]; ring
          linarith
        calc (#Bad₁ : ℝ) * (4 * m)
            = ∑ _r ∈ Bad₁, (4 * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ r ∈ Bad₁, (2 * (cutSize G (S r) : ℝ) - m) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne hpt
      have hle : ∑ r ∈ Bad₁, (2 * (cutSize G (S r) : ℝ) - m) ^ 2 ≤ (2 : ℝ) ^ n * m := by
        rw [← hmom1]
        exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  have hBad2 : (8 : ℝ) * #Bad₂ < (2 : ℝ) ^ n := by
    by_cases hne : Bad₂.Nonempty
    · have hgt : (#Bad₂ : ℝ) * (4 * m * Δ) <
          ∑ r ∈ Bad₂, ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 := by
        have hpt : ∀ r ∈ Bad₂,
            4 * (m : ℝ) * Δ < ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 := by
          intro r hr
          have h := (Finset.mem_filter.1 hr).2
          have hsq : (2 * Real.sqrt (m * Δ)) ^ 2 <
              |(∑ v ∈ S r, G.degree v : ℝ) - m| ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg ((m : ℝ) * Δ)]) h
          rw [sq_abs] at hsq
          have h4md : (2 * Real.sqrt (m * Δ)) ^ 2 = 4 * m * Δ := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith
        calc (#Bad₂ : ℝ) * (4 * m * Δ)
            = ∑ _r ∈ Bad₂, (4 * (m : ℝ) * Δ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ r ∈ Bad₂, ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne hpt
      have hle : ∑ r ∈ Bad₂, ((∑ v ∈ S r, G.degree v : ℝ) - m) ^ 2 ≤
          (2 : ℝ) ^ n * (m * Δ / 2) :=
        (Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _).trans hmom2
      have hmdpos : (0 : ℝ) < m * Δ := mul_pos hmpos hΔpos
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  let Good := Finset.univ.filter fun r : Fin n → Bool => IsBalancedPartition G Δ (S r)
  have hcover : Finset.univ ⊆ Good ∪ (Bad₁ ∪ Bad₂) := by
    intro r _
    by_cases h1 : r ∈ Bad₁
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · by_cases h2 : r ∈ Bad₂
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        have hc1 : (cutSize G (S r) : ℝ) ≤ m / 2 + Real.sqrt m := by
          simpa [Bad₁] using h1
        have hc2 : |(∑ v ∈ S r, G.degree v : ℝ) - m| ≤ 2 * Real.sqrt (m * Δ) := by
          simpa [Bad₂] using h2
        rw [abs_le] at hc2
        have hcomp : (∑ v ∈ (S r)ᶜ, G.degree v : ℝ) + (∑ v ∈ S r, G.degree v : ℝ) = 2 * m := by
          have h := Finset.sum_add_sum_compl (S r) (fun v => G.degree v)
          rw [add_comm] at h
          exact_mod_cast h.trans G.sum_degrees_eq_twice_card_edges
        exact ⟨hc1, by linarith, by linarith⟩
  have hcard : (2 : ℝ) ^ n ≤ #Good + #Bad₁ + #Bad₂ := by
    have h1 : Fintype.card (Fin n → Bool) ≤ #(Good ∪ (Bad₁ ∪ Bad₂)) :=
      Finset.card_le_card hcover
    have h2 : #(Good ∪ (Bad₁ ∪ Bad₂)) ≤ #Good + (#Bad₁ + #Bad₂) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h3 : (2 ^ n : ℕ) ≤ #Good + #Bad₁ + #Bad₂ := by
      have : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      omega
    exact_mod_cast h3
  have hreal : (2 : ℝ) ^ n ≤ 4 * (#Good : ℝ) := by linarith
  exact_mod_cast hreal

/-- Every simple graph with `m` edges and maximum degree at most `Δ` admits a balanced partition
`V = V₁ ⊎ V₁ᶜ`. -/
theorem exists_balancedPartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ V₁ : Finset (Fin n), IsBalancedPartition G Δ V₁ := by
  classical
  have hprob := balanced_partition_random_prob G Δ hΔ
  have hpos : 0 < #(Finset.univ.filter fun r : Fin n → Bool =>
      IsBalancedPartition G Δ (Finset.univ.filter fun v => r v = true)) := by
    have h2 : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
  exact ⟨Finset.univ.filter fun v => r v = true, (Finset.mem_filter.1 hr).2⟩

/-! ### Greedy Low-Degree Downward Cut Ordering -/

/-- A downward vertex-set sequence `V = S₀ ⊃ S₁ ⊃ ⋯ ⊃ Sₙ = ∅` on `Fin n`. -/
@[expose]
def IsDownwardSeq {n : ℕ} (seq : List (Finset (Fin n))) : Prop :=
  seq.length = n + 1 ∧ seq.head? = some Finset.univ ∧ seq.getLast? = some ∅ ∧
    ∀ i (hi : i + 1 < seq.length), ∃ v ∈ seq[i], seq[i + 1] = seq[i].erase v

/-- Every full vertex removal order `ord : List (Fin n)` (`ord.Nodup ∧ ord.length = n`) induces a
downward sequence `S_t = (ord.drop t).toFinset`. -/
@[expose] def orderToDownwardSeq {n : ℕ} (ord : List (Fin n)) : List (Finset (Fin n)) :=
  (List.range (n + 1)).map fun t => (ord.drop t).toFinset

/-- `orderToDownwardSeq` turns any duplicate-free full vertex list into an `IsDownwardSeq`. -/
theorem isDownwardSeq_orderToDownwardSeq {n : ℕ} {ord : List (Fin n)}
    (hnodup : ord.Nodup) (hlen : ord.length = n) :
    IsDownwardSeq (orderToDownwardSeq ord) := by
  have hmem_all : ∀ v : Fin n, v ∈ ord := by
    intro v
    have hsub : ord.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_fin]
    exact List.mem_toFinset.1 (hsub ▸ Finset.mem_univ v)
  refine ⟨by simp [orderToDownwardSeq], ?_, ?_, ?_⟩
  · simp only [orderToDownwardSeq, List.range_succ_eq_map, List.map_cons, List.head?_cons,
      List.drop_zero, Option.some.injEq]
    ext v; simp [hmem_all v]
  · rw [orderToDownwardSeq, List.getLast?_map]
    have hlast : (List.range (n + 1)).getLast? = some n := by
      rw [List.range_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp
    simp [hlast, List.drop_of_length_le (le_of_eq hlen)]
  · intro i hi
    simp only [orderToDownwardSeq, List.length_map, List.length_range] at hi
    have hi' : i < n := by omega
    have hdrop : ord.drop i = ord[i]'(hlen.symm ▸ hi') :: ord.drop (i + 1) :=
      List.drop_eq_getElem_cons (hlen.symm ▸ hi')
    have hnd : (ord.drop i).Nodup := hnodup.drop
    rw [hdrop, List.nodup_cons] at hnd
    refine ⟨ord[i]'(hlen.symm ▸ hi'), ?_, ?_⟩
    · simp only [orderToDownwardSeq, List.getElem_map, List.getElem_range, hdrop,
        List.mem_toFinset, List.mem_cons, true_or]
    · simp only [orderToDownwardSeq, List.getElem_map, List.getElem_range]
      ext x
      simp only [List.mem_toFinset, Finset.mem_erase, hdrop, List.mem_cons]
      constructor
      · intro hx
        exact ⟨fun h => hnd.1 (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hne, rfl | hx⟩
        · exact absurd rfl hne
        · exact hx

/-- Pick an element of a nonempty candidate list minimizing `f : Fin n → ℕ`. -/
def argminList {n : ℕ} (f : Fin n → ℕ) : List (Fin n) → Option (Fin n)
  | [] => none
  | a :: t => some <| t.foldl (fun best x => if f x < f best then x else best) a

private theorem argminList_spec {n : ℕ} (f : Fin n → ℕ) {l : List (Fin n)} (hne : l ≠ []) :
    ∃ v, argminList f l = some v ∧ v ∈ l ∧ ∀ x ∈ l, f v ≤ f x := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    suffices ∀ (acc : Fin n) (xs : List (Fin n)),
        let res := xs.foldl (fun best x => if f x < f best then x else best) acc
        (res = acc ∨ res ∈ xs) ∧ f res ≤ f acc ∧ ∀ x ∈ xs, f res ≤ f x by
      have h := this a t
      refine ⟨_, rfl, ?_, ?_⟩
      · rcases h.1 with h1 | h2
        · rw [h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a h2
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hxt
        · exact h.2.1
        · exact h.2.2 x hxt
    intro acc xs
    induction xs generalizing acc with
    | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => nomatch h⟩
    | cons b bs ih =>
      simp only [List.foldl_cons]
      let acc' := if f b < f acc then b else acc
      have hacc' : (acc' = acc ∨ acc' = b) ∧ f acc' ≤ f acc ∧ f acc' ≤ f b := by
        dsimp [acc']; split_ifs with h <;> omega
      have h := ih acc'
      refine ⟨?_, h.2.1.trans hacc'.2.1, ?_⟩
      · rcases h.1 with h1 | h2
        · rw [h1]
          rcases hacc'.1 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (h' ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem b h2)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hxs
        · exact h.2.1.trans hacc'.2.2
        · exact h.2.2 x hxs

/-- Build the greedy left prefix of length `k` moving vertices from `Sᶜ` into `S` (returned in
removal order, from `Finset.univ` down to `S`). -/
def greedyLeftPrefix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Finset (Fin n) → List (Fin n)
  | 0, _ => []
  | k + 1, S =>
    let cands := (List.finRange n).filter (fun v => v ∉ S)
    match argminList (fun v => cutSize G (insert v S)) cands with
    | none => []
    | some v => greedyLeftPrefix G k (insert v S) ++ [v]

/-- Build the greedy right suffix of length `k` moving vertices out of `S` down to `∅`. -/
def greedyRightSuffix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Finset (Fin n) → List (Fin n)
  | 0, _ => []
  | k + 1, S =>
    let cands := (List.finRange n).filter (fun v => v ∈ S)
    match argminList (fun v => cutSize G (S.erase v)) cands with
    | none => []
    | some v => v :: greedyRightSuffix G k (S.erase v)

/-- Complete greedy vertex-removal ordering constructed from a bipartition `V₁`, expanding greedily
from `V₁ᶜ` in both directions. -/
def lowDegGreedyOrder {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V₁ : Finset (Fin n)) : List (Fin n) :=
  greedyLeftPrefix G #V₁ V₁ᶜ ++ greedyRightSuffix G #V₁ᶜ V₁ᶜ

private theorem greedyLeftPrefix_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset (Fin n)) (hk : #Sᶜ = k) :
    let l := greedyLeftPrefix G k S
    ∃ hlen : l.length = k, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ S) ∧
      ∀ t (ht : t < k),
        let St := S ∪ (l.drop t).toFinset
        let St1 := S ∪ (l.drop (t + 1)).toFinset
        St = insert (l[t]'(hlen.symm ▸ ht)) St1 ∧ l[t]'(hlen.symm ▸ ht) ∉ St1 ∧
        ∀ x ∈ St1ᶜ, cutSize G St ≤ cutSize G (insert x St1) := by
  induction k generalizing S with
  | zero =>
    have hS : S = Finset.univ := by
      have : Sᶜ = ∅ := Finset.card_eq_zero.1 hk
      simpa using congrArg compl this
    refine ⟨rfl, List.nodup_nil, fun v => by simp [greedyLeftPrefix, hS], fun t ht => by omega⟩
  | succ k ih =>
    let cands := (List.finRange n).filter (fun v => v ∉ S)
    have hcands_mem : ∀ x, x ∈ cands ↔ x ∉ S := by
      intro x; simp [cands]
    have hcands_ne : cands ≠ [] := by
      have hne : Sᶜ.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨w, hw⟩ := hne
      exact List.ne_nil_of_mem ((hcands_mem w).2 (Finset.mem_compl.1 hw))
    obtain ⟨v, harg, hv_mem, hv_min⟩ := argminList_spec (fun v => cutSize G (insert v S)) hcands_ne
    have hv_notS : v ∉ S := (hcands_mem v).1 hv_mem
    have hcard_ins : #(insert v S)ᶜ = k := by
      have : (insert v S)ᶜ = Sᶜ.erase v := by ext x; simp [Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem (Finset.mem_compl.2 hv_notS), hk]
      omega
    obtain ⟨hlen, hnd, hmem, hstep⟩ := ih (insert v S) hcard_ins
    have hdef : greedyLeftPrefix G (k + 1) S = greedyLeftPrefix G k (insert v S) ++ [v] := by
      dsimp only [greedyLeftPrefix]
      rw [show (List.finRange n).filter (fun v => decide (v ∉ S)) = cands from rfl, harg]
    rw [hdef]
    set pre := greedyLeftPrefix G k (insert v S)
    have hv_not_pre : v ∉ pre := by
      intro h; exact ((hmem v).1 h) (Finset.mem_insert_self v S)
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hv_not_pre (h ▸ ha)⟩
    · intro x
      simp only [List.mem_append, List.mem_singleton, hmem x, Finset.mem_insert, not_or]
      constructor
      · rintro (⟨_, h2⟩ | rfl)
        · exact h2
        · exact hv_notS
      · intro hx; by_cases hxv : x = v
        · exact Or.inr hxv
        · exact Or.inl ⟨hxv, hx⟩
    · intro t ht
      by_cases htk : t < k
      · have hdrop1 : (pre ++ [v]).drop t = pre.drop t ++ [v] :=
          List.drop_append_of_le_length (by omega)
        have hdrop2 : (pre ++ [v]).drop (t + 1) = pre.drop (t + 1) ++ [v] :=
          List.drop_append_of_le_length (by omega)
        have hget : (pre ++ [v])[t]'(by simp [hlen]; omega) = pre[t]'(by omega) :=
          List.getElem_append_left (by omega)
        have hS1 : S ∪ ((pre ++ [v]).drop t).toFinset = insert v S ∪ (pre.drop t).toFinset := by
          rw [hdrop1, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
          ext x; simp
        have hS2 : S ∪ ((pre ++ [v]).drop (t + 1)).toFinset =
            insert v S ∪ (pre.drop (t + 1)).toFinset := by
          rw [hdrop2, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
          ext x; simp
        simpa only [hS1, hS2, hget] using hstep t htk
      · have hteq : t = k := by omega
        subst t
        have hdrop1 : (pre ++ [v]).drop k = [v] := by simp [hlen]
        have hdrop2 : (pre ++ [v]).drop (k + 1) = [] := by
          rw [List.drop_of_length_le]; simp [hlen]
        have hget : (pre ++ [v])[k]'(by simp [hlen]) = v := by simp [hlen]
        simp only [hdrop1, hdrop2, hget, List.toFinset_cons, List.toFinset_nil,
          Finset.union_empty, Finset.union_insert]
        refine ⟨trivial, hv_notS, fun x hx => hv_min x ((hcands_mem x).2 (Finset.mem_compl.1 hx))⟩

private theorem greedyRightSuffix_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (S : Finset (Fin n)) (hk : #S = k) :
    let l := greedyRightSuffix G k S
    ∃ hlen : l.length = k, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ S) ∧
      ∀ t (ht : t < k),
        let St := (l.drop t).toFinset
        let St1 := (l.drop (t + 1)).toFinset
        St1 = St.erase (l[t]'(hlen.symm ▸ ht)) ∧ l[t]'(hlen.symm ▸ ht) ∈ St ∧
        ∀ x ∈ St, cutSize G St1 ≤ cutSize G (St.erase x) := by
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hk
    refine ⟨rfl, List.nodup_nil, fun v => by simp [greedyRightSuffix, hS], fun t ht => by omega⟩
  | succ k ih =>
    let cands := (List.finRange n).filter (fun v => v ∈ S)
    have hcands_mem : ∀ x, x ∈ cands ↔ x ∈ S := by intro x; simp [cands]
    have hcands_ne : cands ≠ [] := by
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < #S)
      exact List.ne_nil_of_mem ((hcands_mem w).2 hw)
    obtain ⟨v, harg, hv_mem, hv_min⟩ := argminList_spec (fun v => cutSize G (S.erase v)) hcands_ne
    have hvS : v ∈ S := (hcands_mem v).1 hv_mem
    have hcard_er : #(S.erase v) = k := by
      rw [Finset.card_erase_of_mem hvS, hk]; omega
    obtain ⟨hlen, hnd, hmem, hstep⟩ := ih (S.erase v) hcard_er
    have hdef : greedyRightSuffix G (k + 1) S = v :: greedyRightSuffix G k (S.erase v) := by
      dsimp only [greedyRightSuffix]
      rw [show (List.finRange n).filter (fun v => decide (v ∈ S)) = cands from rfl, harg]
    rw [hdef]
    set suf := greedyRightSuffix G k (S.erase v)
    have hv_not_suf : v ∉ suf := by
      intro h; exact (Finset.mem_erase.1 ((hmem v).1 h)).1 rfl
    refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hv_not_suf, hnd⟩, ?_, ?_⟩
    · intro x
      simp only [List.mem_cons, hmem x, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact hvS
        · exact hx
      · intro hx; by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hxv, hx⟩
    · intro t ht
      cases t with
      | zero =>
        have hS0 : (v :: suf).toFinset = S := by
          ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hmem x,
            Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hx⟩)
            · exact hvS
            · exact hx
          · intro hx; by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxv, hx⟩
        have hS1 : suf.toFinset = S.erase v := by
          ext x; simp [hmem x]
        simp only [List.drop_zero, List.drop_succ_cons, List.getElem_cons_zero, hS0, hS1]
        exact ⟨trivial, hvS, fun x hx => hv_min x ((hcands_mem x).2 hx)⟩
      | succ t =>
        simpa only [List.drop_succ_cons, List.getElem_cons_succ] using hstep t (by omega)

/-- Every `lowDegGreedyOrder G V₁` is a valid permutation of `Fin n`, and when `V₁` is a balanced
partition of a graph of max degree `≤ Δ`, every cut along the induced downward sequence has size
at most `m/2 + √(mΔ) + Δ`. -/
theorem lowDegGreedyOrder_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) {V₁ : Finset (Fin n)} (hbal : IsBalancedPartition G Δ V₁) :
    (lowDegGreedyOrder G V₁).length = n ∧ (lowDegGreedyOrder G V₁).Nodup ∧
      ∀ S ∈ orderToDownwardSeq (lowDegGreedyOrder G V₁),
        (cutSize G S : ℝ) ≤ (G.edgeFinset.card : ℝ) / 2 +
          Real.sqrt ((G.edgeFinset.card : ℝ) * Δ) + Δ := by
  set pre := greedyLeftPrefix G #V₁ V₁ᶜ
  set suf := greedyRightSuffix G #V₁ᶜ V₁ᶜ
  obtain ⟨h1len, h1nd, h1mem, h1step⟩ := greedyLeftPrefix_spec G #V₁ V₁ᶜ (by simp)
  obtain ⟨h2len, h2nd, h2mem, h2step⟩ := greedyRightSuffix_spec G #V₁ᶜ V₁ᶜ rfl
  change pre.length = #V₁ at h1len
  change pre.Nodup at h1nd
  change ∀ v, v ∈ pre ↔ v ∉ V₁ᶜ at h1mem
  change ∀ t (ht : t < #V₁),
    let St := V₁ᶜ ∪ (pre.drop t).toFinset
    let St1 := V₁ᶜ ∪ (pre.drop (t + 1)).toFinset
    St = insert (pre[t]'(h1len.symm ▸ ht)) St1 ∧ pre[t]'(h1len.symm ▸ ht) ∉ St1 ∧
    ∀ x ∈ St1ᶜ, cutSize G St ≤ cutSize G (insert x St1) at h1step
  change suf.length = #V₁ᶜ at h2len
  change suf.Nodup at h2nd
  change ∀ v, v ∈ suf ↔ v ∈ V₁ᶜ at h2mem
  change ∀ t (ht : t < #V₁ᶜ),
    let St := (suf.drop t).toFinset
    let St1 := (suf.drop (t + 1)).toFinset
    St1 = St.erase (suf[t]'(h2len.symm ▸ ht)) ∧ suf[t]'(h2len.symm ▸ ht) ∈ St ∧
    ∀ x ∈ St, cutSize G St1 ≤ cutSize G (St.erase x) at h2step
  set ord := lowDegGreedyOrder G V₁
  have hord_def : ord = pre ++ suf := rfl
  have hlen : ord.length = n := by
    rw [hord_def, List.length_append, h1len, h2len, Finset.card_add_card_compl, Fintype.card_fin]
  have hnd : ord.Nodup := by
    rw [hord_def, List.nodup_append]
    exact ⟨h1nd, h2nd, fun a ha b hb hab => by
      subst hab
      exact (h1mem a).1 ha ((h2mem a).1 hb)⟩
  refine ⟨hlen, hnd, ?_⟩
  let m : ℝ := G.edgeFinset.card
  let B : ℝ := m / 2 + Real.sqrt (m * Δ) + Δ
  let S : Fin (n + 1) → Finset (Fin n) := fun t => (ord.drop t.val).toFinset
  suffices hforall : ∀ t : Fin (n + 1), (cutSize G (S t) : ℝ) ≤ B by
    intro X hX
    simp only [orderToDownwardSeq, List.mem_map, List.mem_range] at hX
    obtain ⟨t, ht, rfl⟩ := hX
    exact hforall ⟨t, ht⟩
  have hV1_le : #V₁ ≤ n := by simpa using Finset.card_le_univ V₁
  have hmid_lt : #V₁ < n + 1 := by omega
  have hS_mid : S ⟨#V₁, hmid_lt⟩ = V₁ᶜ := by
    simp only [S, hord_def]
    rw [List.drop_append, h1len, List.drop_of_length_le (le_of_eq h1len), Nat.sub_self,
      List.drop_zero, List.nil_append]
    ext x; simp [h2mem x]
  have hS_left : ∀ (t : ℕ) (ht : t ≤ #V₁), S ⟨t, by omega⟩ = V₁ᶜ ∪ (pre.drop t).toFinset := by
    intro t ht
    simp only [S, hord_def]
    rw [List.drop_append_of_le_length (by omega), List.toFinset_append]
    have hsuf : suf.toFinset = V₁ᶜ := by ext x; simp [h2mem x]
    rw [hsuf, Finset.union_comm]
  have hS_right : ∀ t : ℕ, #V₁ ≤ t → (ht : t < n + 1) →
    S ⟨t, ht⟩ = (suf.drop (t - #V₁)).toFinset := by
    intro t ht ht'
    simp only [S, hord_def]
    rw [List.drop_append, h1len, List.drop_of_length_le (h1len.symm ▸ ht), List.nil_append]
  have hmid_le : (cutSize G (S ⟨#V₁, hmid_lt⟩) : ℝ) ≤ B := by
    rw [hS_mid, cutSize_compl]
    have hsqrt : Real.sqrt m ≤ Real.sqrt (m * Δ) + Δ := by
      by_cases hΔ0 : Δ = 0
      · have hsum : ∑ v : Fin n, G.degree v = 0 :=
          Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (hΔ0 ▸ hΔ v)
        rw [G.sum_degrees_eq_twice_card_edges] at hsum
        have hm0 : m = 0 := by dsimp [m]; exact_mod_cast (by omega : G.edgeFinset.card = 0)
        simp [hm0, hΔ0]
      · have h1le : (1 : ℝ) ≤ Δ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hΔ0
        have hm0 : 0 ≤ m := Nat.cast_nonneg _
        have : Real.sqrt m ≤ Real.sqrt (m * Δ) := Real.sqrt_le_sqrt (by nlinarith)
        linarith [Nat.cast_nonneg (α := ℝ) Δ]
    have h1 := hbal.1
    dsimp [m, B] at h1 hsqrt ⊢
    linarith
  by_contra hbad
  push Not at hbad
  obtain ⟨t₀, ht₀⟩ := hbad
  obtain ⟨tstar, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (fun t => cutSize G (S t)) Finset.univ_nonempty
  have htstar_gt : B < (cutSize G (S tstar) : ℝ) :=
    ht₀.trans_le (Nat.cast_le.2 (hmax t₀ (Finset.mem_univ _)))
  have htstar_ne : tstar.val ≠ #V₁ := by
    intro heq
    have : tstar = ⟨#V₁, hmid_lt⟩ := Fin.ext heq
    rw [this] at htstar_gt
    linarith
  rcases lt_or_gt_of_ne htstar_ne with hlt | hgt
  · obtain ⟨hins, hvnot, hmin⟩ := h1step tstar.val hlt
    have hSt : S tstar = V₁ᶜ ∪ (pre.drop tstar.val).toFinset :=
      hS_left tstar.val (le_of_lt hlt)
    have hSt1 : S ⟨tstar.val + 1, by omega⟩ = V₁ᶜ ∪ (pre.drop (tstar.val + 1)).toFinset :=
      hS_left (tstar.val + 1) (Nat.succ_le_of_lt hlt)
    rw [← hSt] at hins hmin
    rw [← hSt1] at hins hvnot hmin
    have hstep_le := (cutSize_insert_le G hvnot).1
    rw [← hins] at hstep_le
    have hdeg_v : G.degree (pre[tstar.val]'(by omega)) ≤ Δ := hΔ _
    have hcut1_gt :
        m / 2 + Real.sqrt (m * Δ) < (cutSize G (S ⟨tstar.val + 1, by omega⟩) : ℝ) := by
      have : (cutSize G (S tstar) : ℝ) ≤ (cutSize G (S ⟨tstar.val + 1, by omega⟩) : ℝ) + Δ := by
        exact_mod_cast hstep_le.trans (Nat.add_le_add_left hdeg_v _)
      dsimp [m, B] at htstar_gt ⊢; linarith
    have hsubV1 : (S ⟨tstar.val + 1, by omega⟩)ᶜ ⊆ V₁ := by
      intro x hx
      rw [Finset.mem_compl, hSt1] at hx
      by_contra hxV1
      exact hx (Finset.mem_union_left _ (Finset.mem_compl.2 hxV1))
    have hdeg_sum_le : (∑ v ∈ (S ⟨tstar.val + 1, by omega⟩)ᶜ, G.degree v : ℝ) ≤
        m + 2 * Real.sqrt (m * Δ) := by
      have hsub_nat : ∑ v ∈ (S ⟨tstar.val + 1, by omega⟩)ᶜ, G.degree v ≤
          ∑ v ∈ V₁, G.degree v :=
        Finset.sum_le_sum_of_subset hsubV1
      have hsubR : (∑ v ∈ (S ⟨tstar.val + 1, by omega⟩)ᶜ, (G.degree v : ℝ)) ≤
          ∑ v ∈ V₁, (G.degree v : ℝ) := by exact_mod_cast hsub_nat
      exact hsubR.trans hbal.2.1
    have hdeg_lt : ∑ v ∈ (S ⟨tstar.val + 1, by omega⟩)ᶜ, G.degree v <
        2 * cutSize G (S ⟨tstar.val + 1, by omega⟩) := by
      have : (∑ v ∈ (S ⟨tstar.val + 1, by omega⟩)ᶜ, G.degree v : ℝ) <
          2 * (cutSize G (S ⟨tstar.val + 1, by omega⟩) : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨v', hv', hlt'⟩ := exists_insert_cutSize_lt G hdeg_lt
    have hle_min := hmin v' hv'
    have hlt_max : cutSize G (S tstar) < cutSize G (S ⟨tstar.val + 1, by omega⟩) :=
      lt_of_le_of_lt hle_min hlt'
    exact hlt_max.not_ge (hmax ⟨tstar.val + 1, by omega⟩ (Finset.mem_univ _))
  · have hj_lt : tstar.val - 1 - #V₁ < #V₁ᶜ := by
      have : #V₁ + #V₁ᶜ = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    obtain ⟨her, hvin, hmin⟩ := h2step (tstar.val - 1 - #V₁) hj_lt
    have hprev_eq : tstar.val - 1 - #V₁ + 1 = tstar.val - #V₁ := by omega
    have hSt_prev : S ⟨tstar.val - 1, by omega⟩ = (suf.drop (tstar.val - 1 - #V₁)).toFinset :=
      hS_right (tstar.val - 1) (by omega) (by omega)
    have hSt : S tstar = (suf.drop (tstar.val - #V₁)).toFinset :=
      hS_right tstar.val (le_of_lt hgt) tstar.isLt
    rw [hprev_eq] at her hmin
    rw [← hSt, ← hSt_prev] at her hmin
    rw [← hSt_prev] at hvin
    have hstep_le := (cutSize_erase_le G hvin).1
    rw [← her] at hstep_le
    have hdeg_v : G.degree (suf[tstar.val - 1 - #V₁]'(by omega)) ≤ Δ := hΔ _
    have hcut_prev_gt : m / 2 + Real.sqrt (m * Δ) <
        (cutSize G (S ⟨tstar.val - 1, by omega⟩) : ℝ) := by
      have : (cutSize G (S tstar) : ℝ) ≤ (cutSize G (S ⟨tstar.val - 1, by omega⟩) : ℝ) + Δ := by
        exact_mod_cast hstep_le.trans (Nat.add_le_add_left hdeg_v _)
      dsimp [m, B] at htstar_gt ⊢; linarith
    have hsubV2 : S ⟨tstar.val - 1, by omega⟩ ⊆ V₁ᶜ := by
      intro x hx
      rw [hSt_prev, List.mem_toFinset] at hx
      exact (h2mem x).1 (List.mem_of_mem_drop hx)
    have hdeg_sum_le : (∑ v ∈ S ⟨tstar.val - 1, by omega⟩, G.degree v : ℝ) ≤
        m + 2 * Real.sqrt (m * Δ) := by
      have hsub_nat : ∑ v ∈ S ⟨tstar.val - 1, by omega⟩, G.degree v ≤
          ∑ v ∈ V₁ᶜ, G.degree v :=
        Finset.sum_le_sum_of_subset hsubV2
      have hsubR : (∑ v ∈ S ⟨tstar.val - 1, by omega⟩, (G.degree v : ℝ)) ≤
          ∑ v ∈ V₁ᶜ, (G.degree v : ℝ) := by exact_mod_cast hsub_nat
      exact hsubR.trans hbal.2.2
    have hdeg_lt : ∑ v ∈ S ⟨tstar.val - 1, by omega⟩, G.degree v <
        2 * cutSize G (S ⟨tstar.val - 1, by omega⟩) := by
      have : (∑ v ∈ S ⟨tstar.val - 1, by omega⟩, G.degree v : ℝ) <
          2 * (cutSize G (S ⟨tstar.val - 1, by omega⟩) : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨v', hv', hlt'⟩ := exists_erase_cutSize_lt G hdeg_lt
    have hle_min := hmin v' hv'
    have hlt_max : cutSize G (S tstar) < cutSize G (S ⟨tstar.val - 1, by omega⟩) :=
      lt_of_le_of_lt hle_min hlt'
    exact hlt_max.not_ge (hmax ⟨tstar.val - 1, by omega⟩ (Finset.mem_univ _))

/-- Every simple graph with `m` edges and maximum degree at most `Δ` admits a downward sequence
`V = S₀ ⊃ ⋯ ⊃ Sₙ = ∅` whose maximum cut size is at most `m/2 + √(mΔ) + Δ`. -/
theorem exists_downwardSeq_lowDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ seq, IsDownwardSeq seq ∧
      ∀ S ∈ seq, (cutSize G S : ℝ) ≤
        (G.edgeFinset.card : ℝ) / 2 + Real.sqrt ((G.edgeFinset.card : ℝ) * Δ) + Δ := by
  obtain ⟨V₁, hbal⟩ := exists_balancedPartition G Δ hΔ
  obtain ⟨hlen, hnd, hcut⟩ := lowDegGreedyOrder_spec G Δ hΔ hbal
  exact ⟨orderToDownwardSeq (lowDegGreedyOrder G V₁),
    isDownwardSeq_orderToDownwardSeq hnd hlen, hcut⟩

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
