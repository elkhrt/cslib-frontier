module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common Neighbors in Dense Bipartite Graphs

Double-counting and Cauchy–Schwarz lower bound on shared neighborhoods in finite bipartite
relations. If a bipartite relation between finite vertex sets `U` and `V` has edge density at
least `ε` with `2 / |U| ≤ ε ≤ 1`, then some pair of distinct vertices in `U` shares at least
`(ε² / 2) · |V|` common neighbors in `V`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.exists_pair_many_common_neighbors`:
  existence of distinct vertices on the left side with at least `(ε² / 2) · |V|` common neighbors.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset

/-- In a finite bipartite relation `E` on `U × V` with `2 / |U| ≤ ε ≤ 1` and at least
`ε · |U| · |V|` edges, there exist distinct `u, u' ∈ U` having at least `(ε² / 2) · |V|` common
neighbors in `V`. -/
theorem exists_pair_many_common_neighbors {U V : Type*} [Fintype U] [Fintype V]
    (E : U → V → Prop) [DecidableRel E] {ε : ℝ}
    (hUpos : 0 < Fintype.card U)
    (hε_lo : 2 / (Fintype.card U : ℝ) ≤ ε)
    (hε_hi : ε ≤ 1)
    (hE : ε * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.filter fun p : U × V => E p.1 p.2) : ℝ)) :
    ∃ u u' : U, u ≠ u' ∧
      (ε ^ 2 / 2) * (Fintype.card V : ℝ) ≤
        (#(Finset.univ.filter fun v : V => E u v ∧ E u' v) : ℝ) := by
  classical
  have hU_rpos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast hUpos
  have hU_ge2_r : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by
    have h1 : (2 : ℝ) ≤ ε * (Fintype.card U : ℝ) := (div_le_iff₀ hU_rpos).mp hε_lo
    nlinarith
  have hU_ge2 : 2 ≤ Fintype.card U := by exact_mod_cast hU_ge2_r
  by_cases hV0 : Fintype.card V = 0
  · obtain ⟨u, u', hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
    refine ⟨u, u', hne, ?_⟩
    simp [hV0]
  · have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
    have hV_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
    let edges : Finset (U × V) := Finset.univ.filter fun p : U × V => E p.1 p.2
    let dV (v : V) : ℕ := #(Finset.univ.filter fun u : U => E u v)
    let dU (u : U) : ℕ := #(Finset.univ.filter fun v : V => E u v)
    let common (u u' : U) : ℕ := #(Finset.univ.filter fun v : V => E u v ∧ E u' v)
    let ε' : ℝ := (#edges : ℝ) / ((Fintype.card U : ℝ) * (Fintype.card V : ℝ))
    have hUV_rpos : (0 : ℝ) < (Fintype.card U : ℝ) * (Fintype.card V : ℝ) :=
      mul_pos hU_rpos hV_rpos
    have hε_le : ε ≤ ε' := by
      rw [le_div_iff₀ hUV_rpos]
      simpa [mul_assoc] using hE
    have hε'_lo : 2 / (Fintype.card U : ℝ) ≤ ε' := hε_lo.trans hε_le
    have hε_nonneg : 0 ≤ ε := le_trans (by positivity) hε_lo
    have hε'_nonneg : 0 ≤ ε' := hε_nonneg.trans hε_le
    have hsum_dV : ∑ v : V, dV v = #edges := by
      have h1 : #edges = ∑ v : V, #(edges.filter fun p => p.2 = v) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, v⟩; simp
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h1]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
      · intro u hu
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu, trivial⟩
      · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨u, v'⟩
        rcases hp with ⟨hEuv, rfl⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEuv⟩, rfl⟩
    have hsum_dU : ∑ u : U, dU u = #edges := by
      have h1 : #edges = ∑ u : U, #(edges.filter fun p => p.1 = u) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨u, v⟩; simp
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
      · intro v hv
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv, trivial⟩
      · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
      · intro p hp
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨u', v⟩
        rcases hp with ⟨hEuv, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEuv⟩, rfl⟩
    have hsum_common : ∑ u : U, ∑ u' : U, common u u' = ∑ v : V, (dV v) ^ 2 := by
      have hlhs : ∑ u : U, ∑ u' : U, common u u' =
          ∑ u : U, ∑ u' : U, ∑ v : V, if E u v ∧ E u' v then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        dsimp only [common]; rw [Finset.card_filter]
      rw [hlhs]
      calc ∑ u : U, ∑ u' : U, ∑ v : V, (if E u v ∧ E u' v then 1 else 0)
          = ∑ u : U, ∑ v : V, ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v : V, ∑ u : U, ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) := Finset.sum_comm
        _ = ∑ v : V, (dV v) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinner : ∀ u : U,
                ∑ u' : U, (if E u v ∧ E u' v then 1 else 0) =
                  (if E u v then 1 else 0) * dV v := fun u => by
              by_cases huv : E u v
              · simp only [huv, true_and, ↓reduceIte, one_mul]
                dsimp only [dV]; rw [Finset.card_filter]
              · simp [huv]
            simp_rw [hinner, ← Finset.sum_mul]
            rw [sq]
            congr 1
            dsimp only [dV]; rw [Finset.card_filter]
    have hcs : ((#edges : ℝ) ^ 2) ≤ (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
        (f := fun v : V => (dV v : ℝ))
      have hsum_r : ∑ v : V, (dV v : ℝ) = (#edges : ℝ) := by exact_mod_cast hsum_dV
      simpa [hsum_r, Finset.card_univ] using h
    have hedges_eq : (#edges : ℝ) = ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) := by
      dsimp only [ε']
      field_simp [hU_rpos.ne', hV_rpos.ne']
    have hsq_lb :
        ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
          ∑ v : V, (dV v : ℝ) ^ 2 := by
      have hmul : (Fintype.card V : ℝ) *
            (ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ)) ≤
          (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := by
        calc (Fintype.card V : ℝ) *
              (ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ))
            = (ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ)) ^ 2 := by ring
          _ = (#edges : ℝ) ^ 2 := by rw [hedges_eq]
          _ ≤ (Fintype.card V : ℝ) * ∑ v : V, (dV v : ℝ) ^ 2 := hcs
      exact le_of_mul_le_mul_left hmul hV_rpos
    let offDiag : Finset (U × U) := Finset.univ.filter fun p : U × U => p.1 ≠ p.2
    have hsplit : ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) + (#edges : ℝ) =
        ∑ v : V, (dV v : ℝ) ^ 2 := by
      have hnat : ∑ p ∈ offDiag, common p.1 p.2 + #edges = ∑ v : V, (dV v) ^ 2 := by
        rw [← hsum_common, ← hsum_dU]
        have hdiag : ∑ u : U, dU u = ∑ u : U, common u u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [dU, common]
        rw [hdiag]
        have hpair : ∑ u : U, ∑ u' : U, common u u' =
            ∑ p : U × U, common p.1 p.2 :=
          (Fintype.sum_prod_type fun p : U × U => common p.1 p.2).symm
        rw [hpair, ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (U × U)))
          (p := fun p : U × U => p.1 ≠ p.2)]
        congr 1
        refine Finset.sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
        · intro u _; rfl
      exact_mod_cast hnat
    have hoff_card : #offDiag = Fintype.card U * Fintype.card U - Fintype.card U := by
      have hcompl : #(Finset.univ.filter fun p : U × U => p.1 = p.2) = Fintype.card U := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (h1.symm.trans (h.trans h2))
        · intro u _; exact ⟨(u, u), by simp, rfl⟩
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (U × U)))
        (p := fun p : U × U => p.1 ≠ p.2)
      simp only [Finset.card_univ, Fintype.card_prod, not_not, hcompl] at htot
      dsimp only [offDiag]
      omega
    have hoff_ne : offDiag.Nonempty := by
      rw [← Finset.card_pos, hoff_card]
      have hmul : Fintype.card U < Fintype.card U * Fintype.card U := by nlinarith
      omega
    have hoff_le_sq : (#offDiag : ℝ) ≤ (Fintype.card U : ℝ) ^ 2 := by
      have hnat : #offDiag ≤ Fintype.card U * Fintype.card U := by rw [hoff_card]; omega
      have hreal : (#offDiag : ℝ) ≤ (Fintype.card U : ℝ) * (Fintype.card U : ℝ) := by
        exact_mod_cast hnat
      simpa [sq] using hreal
    have hhalf : (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
        ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := by
      have h1 : (2 : ℝ) ≤ ε' * (Fintype.card U : ℝ) := (div_le_iff₀ hU_rpos).mp hε'_lo
      have h2 : ε' * (Fintype.card U : ℝ) * (Fintype.card V : ℝ) ≤
          (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        have h3 : (2 : ℝ) * ε' * (Fintype.card U : ℝ) ≤ ε' ^ 2 * (Fintype.card U : ℝ) ^ 2 := by
          nlinarith
        nlinarith
      linarith
    have havg : (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) ≤
        ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := by
      have hnn : 0 ≤ (ε' ^ 2 / 2) * (Fintype.card V : ℝ) :=
        mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      calc (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ))
          ≤ (Fintype.card U : ℝ) ^ 2 * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_right hoff_le_sq hnn
        _ = (ε' ^ 2 / 2) * (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) := by ring
        _ ≤ ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) := hhalf
    by_contra hnone
    push Not at hnone
    have hlt : ∑ p ∈ offDiag, (common p.1 p.2 : ℝ) <
        ∑ _p ∈ offDiag, (ε ^ 2 / 2) * (Fintype.card V : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hoff_ne fun p hp => ?_
      exact hnone p.1 p.2 (Finset.mem_filter.mp hp).2
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hε_sq : (ε ^ 2 / 2) * (Fintype.card V : ℝ) ≤ (ε' ^ 2 / 2) * (Fintype.card V : ℝ) := by
      have hsq : ε ^ 2 ≤ ε' ^ 2 := by nlinarith
      nlinarith
    have hle : (#offDiag : ℝ) * ((ε ^ 2 / 2) * (Fintype.card V : ℝ)) ≤
        (#offDiag : ℝ) * ((ε' ^ 2 / 2) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left hε_sq (Nat.cast_nonneg _)
    linarith

end CslibFrontier.Foundations.Combinatorics
