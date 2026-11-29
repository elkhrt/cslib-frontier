/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-Set Expanders, Bipartite Double Covers, and Iterative Ball Growth

This module defines outward edge expansion and regular `(ε, γ)` small-set expanders, proves that
taking the bipartite double cover preserves cut fractions and maps `(ε, γ)` small-set expanders
to `(ε / 2, γ / 2)` small-set expanders, and establishes an iterative growth contradiction
principle (`sse_chain_absurd`) for monotone vertex-ball sequences expanding by `(1 + γ / 2)` at
each step.

## Main definitions

- `CslibFrontier.Foundations.Combinatorics.Expander.edgeCutCount`: number of crossing edges
  leaving a vertex subset `S`.
- `CslibFrontier.Foundations.Combinatorics.Expander.vol`: vertex subset volume
  `∑ u ∈ S, G.degree u`.
- `CslibFrontier.Foundations.Combinatorics.Expander.setExpansion`: outward edge expansion
  `Φ_G(S) = edgeCutCount G S / vol G S`.
- `CslibFrontier.Foundations.Combinatorics.Expander.IsSmallSetExpander`: `(ε, γ)` small-set
  expansion for regular simple graphs.
- `CslibFrontier.Foundations.Combinatorics.Expander.doubleCover`: the bipartite double cover
  `G' = (V × Bool, E')`.
- `CslibFrontier.Foundations.Combinatorics.Expander.cutFrac`: fractional cut size of a
  bipartition `S : Finset V`.

## Main results

- `doubleCover_isRegularOfDegree`, `doubleCover_cutFrac`, `doubleCover_isSmallSetExpander`:
  regularity, cut-fraction preservation, and small-set expansion transfer under bipartite double
  covers.
- `sse_chain_absurd`: iterative ball-growth contradiction for small-set expanders.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Expander

open Finset

section Expansion

variable {V : Type*} [Fintype V]

/-- Number of ordered edges of `G` leaving `S`:
`|{(u, v) ∈ V × V | u ∈ S ∧ v ∉ S ∧ G.Adj u v}|`. -/
@[expose] noncomputable def edgeCutCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  open scoped Classical in #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}

theorem edgeCutCount_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCutCount G S = open scoped Classical in #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} :=
  rfl

@[simp]
theorem edgeCutCount_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCutCount G Finset.univ = 0 := by
  classical
  rw [edgeCutCount_eq_card_filter]
  simp

/-- Volume `vol G S = ∑ u ∈ S, G.degree u` of a vertex subset `S`. -/
@[expose] def vol (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, G.degree u

theorem vol_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    vol G S = ∑ u ∈ S, G.degree u := rfl

theorem edgeCutCount_le_vol (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCutCount G S ≤ vol G S := by
  classical
  rw [edgeCutCount_eq_card_filter, vol_def]
  have hsub : (Finset.univ.filter fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2) ⊆
      S.biUnion fun u => (G.neighborFinset u).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1, hp.1,
      Finset.mem_map.mpr ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr hp.2.2, Prod.ext rfl rfl⟩⟩
  calc #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}
      ≤ (S.biUnion fun u => (G.neighborFinset u).map _).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ((G.neighborFinset u).map _).card := Finset.card_biUnion_le
    _ = ∑ u ∈ S, G.degree u :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.card_map, G.card_neighborFinset_eq_degree]

/-- Outward edge expansion `edgeCutCount G S / vol G S`: the fraction of oriented edges incident
to `S` that leave `S`. -/
@[expose] noncomputable def setExpansion (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  (edgeCutCount G S : ℝ) / (vol G S : ℝ)

theorem setExpansion_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ setExpansion G S := by
  unfold setExpansion
  positivity

theorem setExpansion_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    setExpansion G S ≤ 1 := by
  unfold setExpansion
  by_cases hv : (vol G S : ℝ) = 0
  · simp [hv]
  · have hvpos : 0 < (vol G S : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hv)
    exact (div_le_one hvpos).mpr (by exact_mod_cast edgeCutCount_le_vol G S)

theorem setExpansion_eq_of_regular (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    setExpansion G S = (edgeCutCount G S : ℝ) / ((d : ℝ) * S.card) := by
  rw [setExpansion, vol_def, Finset.sum_congr rfl (fun u _ => hreg.degree_eq u),
    Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]

/-- A `d`-regular graph `G` is an `(ε, γ)` small-set expander if every nonempty subset `S` of
size at most `ε |V|` satisfies `setExpansion G S ≥ γ`. -/
@[expose] def IsSmallSetExpander (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (ε γ : ℝ) : Prop :=
  G.IsRegularOfDegree d ∧
    ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * Fintype.card V → γ ≤ setExpansion G S

theorem IsSmallSetExpander.regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {ε γ : ℝ}
    (h : IsSmallSetExpander G d ε γ) : G.IsRegularOfDegree d :=
  h.1

theorem IsSmallSetExpander.edgeCutCount_ge {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {ε γ : ℝ} (h : IsSmallSetExpander G d ε γ) (hd : 0 < d) {S : Finset V} (hSne : S.Nonempty)
    (hS : (S.card : ℝ) ≤ ε * Fintype.card V) :
    γ * (d : ℝ) * S.card ≤ (edgeCutCount G S : ℝ) := by
  have hΦ := h.2 S hSne hS
  rw [setExpansion_eq_of_regular G h.1 S] at hΦ
  have hden : 0 < (d : ℝ) * S.card :=
    mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hSne.card_pos)
  rw [le_div_iff₀ hden] at hΦ
  linarith

/-- Any nonempty regular `(ε, γ)` small-set expander with `0 < γ` automatically satisfies
`ε < 1`. -/
theorem IsSmallSetExpander.eps_lt_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {ε γ : ℝ} (h : IsSmallSetExpander G d ε γ) (hγ : 0 < γ) :
    ε < 1 := by
  by_contra hge
  push Not at hge
  have hcard : ((Finset.univ : Finset V).card : ℝ) ≤ ε * Fintype.card V := by
    rw [Finset.card_univ]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hge
  have hΦ := h.2 Finset.univ Finset.univ_nonempty hcard
  rw [setExpansion, edgeCutCount_univ, Nat.cast_zero, zero_div] at hΦ
  linarith

/-- Fractional cut size `edgeCutCount G S / G.edgeFinset.card` of a vertex subset `S`. -/
@[expose] noncomputable def cutFrac (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (edgeCutCount G S : ℝ) / (G.edgeFinset.card : ℝ)

theorem cutFrac_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ cutFrac G S := by
  unfold cutFrac
  positivity

theorem cutFrac_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutFrac G S ≤ 1 := by
  classical
  unfold cutFrac
  by_cases hE : G.edgeFinset.card = 0
  · simp [hE]
  · have hEpos : 0 < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    rw [div_le_one hEpos]
    let cutPairs : Finset (V × V) :=
      Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2
    have hsub : cutPairs.image (fun p => s(p.1, p.2)) ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_filter] at hp
      exact G.mem_edgeFinset.mpr hp.2.2.2
    have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (cutPairs : Set (V × V)) := by
      intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      simp only [Finset.mem_coe, cutPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (h₁.2.1 h₂.1)
    rw [edgeCutCount_eq_card_filter]
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)

theorem two_mul_card_edgeFinset_of_regular (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun v _ => hreg.degree_eq v), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm] at h
  omega

end Expansion

section DoubleCover

/-- Bipartite double cover of a simple graph `G` on vertex set `V × Bool`, where `(u, b₁)` and
`(v, b₂)` are adjacent iff `G.Adj u v ∧ b₁ ≠ b₂`. -/
@[expose] def doubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance instDecidableRelDoubleCoverAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (doubleCover G).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1 ∧ p.2 ≠ q.2))

theorem doubleCover_adj_iff {V : Type*} (G : SimpleGraph V) (p q : V × Bool) :
    (doubleCover G).Adj p q ↔ G.Adj p.1 q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

variable {V : Type*} [Fintype V]

theorem doubleCover_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (b : Bool) :
    (doubleCover G).degree (v, b) = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_neighborFinset, doubleCover_adj_iff] at hp
    exact (G.mem_neighborFinset v p.1).mpr hp.1
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [SimpleGraph.mem_neighborFinset, doubleCover_adj_iff] at hp₁ hp₂
    ext
    · exact heq
    · have h1 := hp₁.2; have h2 := hp₂.2
      by_cases hb : b = true <;> by_cases hA : p₁.2 = true <;>
        by_cases hB : p₂.2 = true <;> simp_all
  · intro u hu
    rw [G.mem_neighborFinset] at hu
    refine ⟨(u, !b), (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hu, ?_⟩, rfl⟩
    cases b <;> simp

/-- `doubleCover G` is `d`-regular whenever `G` is `d`-regular. -/
theorem doubleCover_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (doubleCover G).IsRegularOfDegree d :=
  fun ⟨v, b⟩ => (doubleCover_degree G v b).trans (hreg.degree_eq v)

/-- Lifting a cut `S` of `G` to `S ×ˢ Finset.univ` in `doubleCover G` preserves the fractional cut
size. -/
theorem doubleCover_cutFrac (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutFrac (doubleCover G) (S ×ˢ (Finset.univ : Finset Bool)) = cutFrac G S := by
  have hcut : edgeCutCount (doubleCover G) (S ×ˢ Finset.univ) = 2 * edgeCutCount G S := by
    open scoped Classical in
    rw [edgeCutCount_eq_card_filter, edgeCutCount_eq_card_filter]
    trans (Finset.univ.filter fun p : (V × V) × Bool =>
        p.1.1 ∈ S ∧ p.1.2 ∉ S ∧ G.Adj p.1.1 p.1.2).card
    · refine Finset.card_bij (fun p _ => ((p.1.1, p.2.1), p.1.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and,
          not_and, doubleCover_adj_iff] at hp ⊢
        exact ⟨hp.1.1, fun hv => hp.2.1 hv trivial, hp.2.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, doubleCover_adj_iff] at hp₁ hp₂
        have h1 : p₁.1.1 = p₂.1.1 := congrArg (·.1.1) heq
        have h2 : p₁.2.1 = p₂.2.1 := congrArg (·.1.2) heq
        have hb : p₁.1.2 = p₂.1.2 := congrArg (·.2) heq
        have hb2 : p₁.2.2 = p₂.2.2 := by
          have h1' := hp₁.2.2.2
          have h2' := hp₂.2.2.2
          by_cases hA : p₂.1.2 = true <;> by_cases hB : p₁.2.2 = true <;>
            by_cases hC : p₂.2.2 = true <;> simp_all
        exact Prod.ext (Prod.ext h1 hb) (Prod.ext h2 hb2)
      · intro ⟨⟨u, v⟩, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨((u, b), (v, !b)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and,
          not_and, doubleCover_adj_iff]
        exact ⟨⟨hp.1, trivial⟩, fun hv _ => hp.2.1 hv, hp.2.2, by cases b <;> simp⟩
    · have hprod :
          (Finset.univ.filter fun p : (V × V) × Bool =>
              p.1.1 ∈ S ∧ p.1.2 ∉ S ∧ G.Adj p.1.1 p.1.2) =
            (Finset.univ.filter fun p : V × V => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2) ×ˢ
              (Finset.univ : Finset Bool) := by
        ext ⟨⟨u, v⟩, b⟩
        simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hedge : (doubleCover G).edgeFinset.card = 2 * G.edgeFinset.card := by
    have h1 : 2 * (doubleCover G).edgeFinset.card = ∑ p : V × Bool, (doubleCover G).degree p :=
      (doubleCover G).sum_degrees_eq_twice_card_edges.symm
    have h2 : ∑ p : V × Bool, (doubleCover G).degree p = 2 * ∑ v : V, G.degree v := by
      rw [Fintype.sum_prod_type]
      simp_rw [doubleCover_degree, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        smul_eq_mul, ← Finset.mul_sum]
    have h3 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    omega
  unfold cutFrac
  rw [hcut, hedge, Nat.cast_mul, Nat.cast_mul]
  by_cases hE : (G.edgeFinset.card : ℝ) = 0
  · simp [hE]
  · field_simp [hE]

/-- If `G` is a `d`-regular `(ε, γ)` small-set expander (`0 < d`), then `doubleCover G` is a
`d`-regular `(ε / 2, γ / 2)` small-set expander. -/
theorem doubleCover_isSmallSetExpander (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 0 < d) {ε γ : ℝ} (hG : IsSmallSetExpander G d ε γ) :
    IsSmallSetExpander (doubleCover G) d (ε / 2) (γ / 2) := by
  classical
  refine ⟨doubleCover_isRegularOfDegree G hG.1, fun S' hS'ne hS'card => ?_⟩
  let S : Finset V := Finset.univ.filter fun v => (v, true) ∈ S' ∨ (v, false) ∈ S'
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨v, b⟩, hvb⟩ := hS'ne
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    cases b <;> simp [hvb]
  have hS_card_le : S.card ≤ S'.card := by
    have hsub : S ⊆ S'.image Prod.fst := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with h | h
      · exact Finset.mem_image.mpr ⟨(v, true), h, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, false), h, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS'_card_le : S'.card ≤ 2 * S.card := by
    have hsub : S' ⊆ S ×ˢ (Finset.univ : Finset Bool) := by
      intro ⟨v, b⟩ hvb
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩,
        Finset.mem_univ _⟩
      cases b <;> simp [hvb]
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at this
    exact this
  have hS_eps : (S.card : ℝ) ≤ ε * Fintype.card V := by
    have h1 : (S'.card : ℝ) ≤ (ε / 2) * Fintype.card (V × Bool) := hS'card
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (S.card : ℝ) ≤ S'.card := by exact_mod_cast hS_card_le
    linarith
  have hcut_le : edgeCutCount G S ≤ edgeCutCount (doubleCover G) S' := by
    rw [edgeCutCount_eq_card_filter, edgeCutCount_eq_card_filter]
    let f : V × V → (V × Bool) × (V × Bool) := fun ⟨u, v⟩ =>
      if (u, true) ∈ S' then ((u, true), (v, false)) else ((u, false), (v, true))
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      obtain ⟨huS, hvS, hadj⟩ := huv
      have hv_not : ∀ b : Bool, (v, b) ∉ S' := fun b hvb => hvS <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by cases b <;> simp [hvb]⟩
      dsimp only [f]
      split_ifs with h
      · exact ⟨h, hv_not false, hadj, by simp⟩
      · have hfalse : (u, false) ∈ S' := ((Finset.mem_filter.mp huS).2).resolve_left h
        exact ⟨hfalse, hv_not true, hadj, by simp⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      dsimp only [f] at heq
      split_ifs at heq <;>
        exact Prod.ext (congrArg (·.1.1) heq) (congrArg (·.2.1) heq)
  have hGcut : γ * (d : ℝ) * S.card ≤ (edgeCutCount G S : ℝ) :=
    hG.edgeCutCount_ge hd hS_ne hS_eps
  rw [setExpansion_eq_of_regular (doubleCover G) (doubleCover_isRegularOfDegree G hG.1) S']
  have hden : 0 < (d : ℝ) * S'.card :=
    mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hS'ne.card_pos)
  rw [le_div_iff₀ hden]
  have hS'_real : (S'.card : ℝ) ≤ 2 * S.card := by exact_mod_cast hS'_card_le
  have hcut_real : (edgeCutCount G S : ℝ) ≤ (edgeCutCount (doubleCover G) S' : ℝ) := by
    exact_mod_cast hcut_le
  rcases le_or_gt γ 0 with hγ | hγ
  · have hnonneg : 0 ≤ (edgeCutCount (doubleCover G) S' : ℝ) := Nat.cast_nonneg _
    have : γ / 2 * ((d : ℝ) * S'.card) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hγ (by norm_num)) hden.le
    linarith
  · calc γ / 2 * ((d : ℝ) * S'.card)
        ≤ γ / 2 * ((d : ℝ) * (2 * S.card)) := by gcongr
      _ = γ * (d : ℝ) * S.card := by ring
      _ ≤ (edgeCutCount G S : ℝ) := hGcut
      _ ≤ (edgeCutCount (doubleCover G) S' : ℝ) := hcut_real

end DoubleCover

section GrowthChain

private lemma inv_one_add_rpow_summable {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun r : ℕ => (1 + γ / 2) ^ (-(r : ℝ) / 2)) := by
  have hbase : (1 : ℝ) < 1 + γ / 2 := by linarith
  have hratio : ((1 + γ / 2) ^ (-(1 / 2 : ℝ))) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hbase (by norm_num))
  have hrew : (fun r : ℕ => (1 + γ / 2) ^ (-(r : ℝ) / 2)) =
      fun r : ℕ => ((1 + γ / 2) ^ (-(1 / 2 : ℝ))) ^ r := by
    ext r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hrew]
  exact summable_geometric_of_lt_one (by positivity) hratio

private lemma tsum_inv_sqrt_one_add_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (∑' r : ℕ, (1 + γ / 2) ^ (-(r : ℝ) / 2)) ≤ 6 / γ := by
  have hbase : (1 : ℝ) < 1 + γ / 2 := by linarith
  let q : ℝ := (1 + γ / 2) ^ (-(1 / 2 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hbase (by norm_num))
  have hrew : (fun r : ℕ => (1 + γ / 2) ^ (-(r : ℝ) / 2)) = fun r : ℕ => q ^ r := by
    ext r
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hrew, tsum_geometric_of_lt_one hq_pos.le hq_lt]
  have hq_le : q ≤ 1 - γ / 6 := by
    have hq_sq : q ^ 2 = (1 + γ / 2)⁻¹ := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
    have hsq_le : q ^ 2 ≤ (1 - γ / 6) ^ 2 := by
      rw [hq_sq, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
      have : (1 + γ / 2) * (1 - γ / 6) ^ 2 = 1 + γ / 6 - γ ^ 2 * (5 / 36) + γ ^ 3 / 72 := by
        ring
      rw [this]
      have h1 : γ ^ 2 * (5 / 36) ≤ γ / 6 := by nlinarith
      have h2 : 0 ≤ γ ^ 3 / 72 := by positivity
      linarith
    have hnonneg : 0 ≤ 1 - γ / 6 := by linarith
    exact (sq_le_sq₀ hq_pos.le hnonneg).mp hsq_le
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hγ]
  linarith

/-- Iterative ball-growth contradiction principle: if a monotone sequence of nonempty vertex sets
`B : ℕ → Finset V` with step radii `ℓ (k + 1) = ℓ k + √(|B 0| / |B k|) * ℓ₁` satisfies
`7 * ℓ₁ / γ ≤ Lmax` and grows by `(1 + γ / 2)` whenever `ℓ (k + 1) ≤ Lmax`, then we reach a
contradiction because `(1 + γ / 2) ^ k * |B 0|` eventually exceeds `|V|`. -/
theorem sse_chain_absurd {V : Type*} [Finite V] {γ Lmax ℓ₁ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hℓ₁ : 0 < ℓ₁) (hL : 7 * ℓ₁ / γ ≤ Lmax)
    (B : ℕ → Finset V) (ℓ : ℕ → ℝ)
    (hB₀ : (B 0).Nonempty)
    (hℓ₀ : ℓ 0 = ℓ₁)
    (hℓ_step : ∀ k, ℓ (k + 1) = ℓ k + Real.sqrt ((B 0).card / ((B k).card : ℝ)) * ℓ₁)
    (hB_mono : ∀ k, B k ⊆ B (k + 1))
    (hB_growth : ∀ k, ℓ (k + 1) ≤ Lmax →
      (1 + γ / 2) * ((B k).card : ℝ) ≤ ((B (k + 1)).card : ℝ)) :
    False := by
  let := Fintype.ofFinite V
  have hB_pos : ∀ k, 0 < ((B k).card : ℝ) := fun k => by
    have h0 : 0 < (B 0).card := hB₀.card_pos
    have hsub : B 0 ⊆ B k := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (hB_mono k)
    exact Nat.cast_pos.mpr (h0.trans_le (Finset.card_le_card hsub))
  have htsum : (∑' r : ℕ, (1 + γ / 2) ^ (-(r : ℝ) / 2)) ≤ 6 / γ :=
    tsum_inv_sqrt_one_add_le hγ hγ1
  have hsum_le : ∀ k, ℓ₁ * (1 + ∑ r ∈ Finset.range k, (1 + γ / 2) ^ (-(r : ℝ) / 2)) ≤ Lmax := by
    intro k
    have hfin : ∑ r ∈ Finset.range k, (1 + γ / 2) ^ (-(r : ℝ) / 2) ≤
        ∑' r : ℕ, (1 + γ / 2) ^ (-(r : ℝ) / 2) :=
      (inv_one_add_rpow_summable hγ).sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
    have h1 : 1 + ∑ r ∈ Finset.range k, (1 + γ / 2) ^ (-(r : ℝ) / 2) ≤ 7 / γ := by
      have h7 : 1 + 6 / γ ≤ 7 / γ := by
        calc 1 + 6 / γ = (γ + 6) / γ := by field_simp [hγ.ne']
          _ ≤ 7 / γ := div_le_div_of_nonneg_right (by linarith) hγ.le
      linarith [hfin, htsum, h7]
    calc ℓ₁ * (1 + ∑ r ∈ Finset.range k, (1 + γ / 2) ^ (-(r : ℝ) / 2))
        ≤ ℓ₁ * (7 / γ) := mul_le_mul_of_nonneg_left h1 hℓ₁.le
      _ = 7 * ℓ₁ / γ := by ring
      _ ≤ Lmax := hL
  have hmain : ∀ k,
      (1 + γ / 2) ^ k * ((B 0).card : ℝ) ≤ ((B k).card : ℝ) ∧
      ℓ k ≤ ℓ₁ * (1 + ∑ r ∈ Finset.range k, (1 + γ / 2) ^ (-(r : ℝ) / 2)) := by
    intro k
    induction k with
    | zero =>
      simp [hℓ₀]
    | succ k ih =>
      obtain ⟨ih_card, ih_ℓ⟩ := ih
      have hstep_le :
          Real.sqrt (((B 0).card : ℝ) / ((B k).card : ℝ)) ≤
            (1 + γ / 2) ^ (-((k : ℝ)) / 2) := by
        have hdiv : ((B 0).card : ℝ) / ((B k).card : ℝ) ≤ (1 + γ / 2) ^ (-(k : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_le_iff₀ (hB_pos k)]
          calc ((B 0).card : ℝ)
              = ((1 + γ / 2) ^ k)⁻¹ * ((1 + γ / 2) ^ k * ((B 0).card : ℝ)) := by
                have : (1 + γ / 2) ^ k ≠ 0 := by positivity
                field_simp [this]
            _ ≤ ((1 + γ / 2) ^ k)⁻¹ * ((B k).card : ℝ) :=
                mul_le_mul_of_nonneg_left ih_card (by positivity)
        calc Real.sqrt (((B 0).card : ℝ) / ((B k).card : ℝ))
            ≤ Real.sqrt ((1 + γ / 2) ^ (-(k : ℝ))) := Real.sqrt_le_sqrt hdiv
          _ = ((1 + γ / 2) ^ (-(k : ℝ))) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          _ = (1 + γ / 2) ^ (-(k : ℝ) / 2) := by
              rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      have hℓ_succ :
          ℓ (k + 1) ≤ ℓ₁ * (1 + ∑ r ∈ Finset.range (k + 1), (1 + γ / 2) ^ (-(r : ℝ) / 2)) := by
        rw [hℓ_step k, Finset.sum_range_succ, mul_add]
        have hmul : Real.sqrt (((B 0).card : ℝ) / ((B k).card : ℝ)) * ℓ₁ ≤
            ℓ₁ * (1 + γ / 2) ^ (-(k : ℝ) / 2) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hstep_le hℓ₁.le
        linarith
      have hL_succ : ℓ (k + 1) ≤ Lmax := hℓ_succ.trans (hsum_le (k + 1))
      have hcard_succ : (1 + γ / 2) ^ (k + 1) * ((B 0).card : ℝ) ≤ ((B (k + 1)).card : ℝ) := by
        calc (1 + γ / 2) ^ (k + 1) * ((B 0).card : ℝ)
            = (1 + γ / 2) * ((1 + γ / 2) ^ k * ((B 0).card : ℝ)) := by rw [pow_succ']; ring
          _ ≤ (1 + γ / 2) * ((B k).card : ℝ) :=
              mul_le_mul_of_nonneg_left ih_card (by linarith)
          _ ≤ ((B (k + 1)).card : ℝ) := hB_growth k hL_succ
      exact ⟨hcard_succ, hℓ_succ⟩
  have hgt : ∃ k : ℕ, (Fintype.card V : ℝ) < (1 + γ / 2) ^ k * ((B 0).card : ℝ) := by
    have hbase : 1 < 1 + γ / 2 := by linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Fintype.card V : ℝ) / ((B 0).card : ℝ)) hbase
    refine ⟨k, ?_⟩
    have h0pos : (0 : ℝ) < (B 0).card := Nat.cast_pos.mpr hB₀.card_pos
    rwa [div_lt_iff₀ h0pos] at hk
  obtain ⟨k, hk⟩ := hgt
  have hle_univ : ((B k).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ (B k)
  linarith [(hmain k).1]

end GrowthChain

end CslibFrontier.Foundations.Combinatorics.Expander
