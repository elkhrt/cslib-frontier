/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Erdős–Rényi random graphs, planted cliques, and edge sensitivity

This module formalizes the Erdős–Rényi random graph distribution `G(n, p)` on edge-bit encodings
of simple graphs on `n` vertices (`Cslib.BitString.Graph`), together with the critical `k`-clique
threshold `p = n ^ (-2 / (k - 1))`, planted-clique graph distributions, the critical subgraph
potential, and edge-boundary / average sensitivity bounds for the `k`-clique function.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.plantClique`: union of an encoded graph with the complete
  graph on a vertex subset `A`.
* `Cslib.Circuits.Boolean.RossmanKClique.criticalProb`: the critical `k`-clique edge probability
  `n ^ (-2 / (k - 1))`.
* `Cslib.Circuits.Boolean.RossmanKClique.erExpect`, `erProb`: expectation and acceptance
  probability under `G(n, p)`.
* `Cslib.Circuits.Boolean.RossmanKClique.plantedExpect`, `plantedProb`: expectation and acceptance
  probability after planting a uniformly random `k`-clique.
* `Cslib.Circuits.Boolean.RossmanKClique.subgraphPotential`: the threshold exponent
  `v - (2 / (k - 1)) * e`.
* `Cslib.Circuits.Boolean.RossmanKClique.edgeSensitivity`, `avgEdgeSensitivity`: pointwise and
  expected edge-boundary sensitivity on `G(n, p)`.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.criticalProb_pow_choose_two`: at `p = n ^ (-2 / (k - 1))`,
  `p ^ k.choose 2 = n ^ (-k)`.
* `Cslib.Circuits.Boolean.RossmanKClique.erProb_clique_critical_le`: at the critical threshold,
  `Pr[clique n k = true] ≤ 1 / k!`.
* `Cslib.Circuits.Boolean.RossmanKClique.plantedProb_sub_erProb_clique_ge`: planting a random
  `k`-clique raises the acceptance probability of `clique n k` by at least `1 - 1 / k!`.
* `Cslib.Circuits.Boolean.RossmanKClique.subgraphPotential_twoCliqueUnion_ge`: every union of two
  cliques of size at most `s = max 2 (k / 2)` covering at least `s + 1` vertices has potential at
  least `(k + 1) / 4`.
* `Cslib.Circuits.Boolean.RossmanKClique.hasDerivAt_erProb_clique`: Margulis–Russo edge-boundary
  derivative identity for `k`-clique.
* `Cslib.Circuits.Boolean.RossmanKClique.avgEdgeSensitivity_clique_ge`: explicit lower bound on
  the average edge sensitivity of `k`-clique at the critical threshold.
* `Cslib.Circuits.Boolean.RossmanKClique.erProb_exists_subclique_creates_kClique_le`: upper bound
  on the probability that planting a proper subclique of size at most `s < k` creates a new
  `k`-clique.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique Finset
open scoped BigOperators

section PlantClique

variable {n k : ℕ}

/-- Plant the complete graph on vertex subset `A` into the encoded graph `x`. -/
noncomputable def plantClique (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    BitString (edgeCount n) :=
  fun i => x i || ofFinset A i

/-- Planting a clique on `A` sets an edge bit to `true` iff it was already `true` or both
endpoints lie in `A`. -/
@[simp] theorem plantClique_edgeEquiv (x : BitString (edgeCount n)) (A : Finset (Fin n))
    (e : Edge n) :
    plantClique x A (edgeEquiv n e) = (x (edgeEquiv n e) || decide (e.1.toFinset ⊆ A)) := by
  simp [plantClique]

/-- Planting the empty clique does not change the graph. -/
@[simp] theorem plantClique_empty (x : BitString (edgeCount n)) :
    plantClique x ∅ = x := by
  funext i
  have hne : ¬(((edgeEquiv n).symm i).1.toFinset ⊆ (∅ : Finset (Fin n))) := by
    intro hsub
    obtain ⟨u, v, huv, heq⟩ : ∃ u v : Fin n, u ≠ v ∧ ((edgeEquiv n).symm i).1 = s(u, v) := by
      rcases ((edgeEquiv n).symm i) with ⟨z, hz⟩
      induction z using Sym2.ind with
      | h u v => exact ⟨u, v, by simpa using hz, rfl⟩
    have hu : u ∈ ((edgeEquiv n).symm i).1.toFinset := by simp [heq]
    exact absurd (hsub hu) (notMem_empty u)
  simp [plantClique, ofFinset, hne]

/-- Planting a clique on at most one vertex does not change the graph. -/
theorem plantClique_of_card_le_one (x : BitString (edgeCount n)) {A : Finset (Fin n)}
    (hA : A.card ≤ 1) : plantClique x A = x := by
  funext i
  have hne : ¬(((edgeEquiv n).symm i).1.toFinset ⊆ A) := by
    intro hsub
    rcases he : (edgeEquiv n).symm i with ⟨z, hz⟩
    induction z using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := by simpa using hz
      have hcard : ({u, v} : Finset (Fin n)).card = 2 := card_pair huv
      have hsub' : ({u, v} : Finset (Fin n)) ⊆ A := by
        simpa [he, Sym2.toFinset_mk_eq] using hsub
      have := card_le_card hsub'
      omega
  simp [plantClique, ofFinset, hne]

/-- Planting a larger vertex set increases every edge bit. -/
theorem plantClique_mono (x : BitString (edgeCount n)) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    ∀ i, plantClique x A i ≤ plantClique x B i := by
  intro i
  simp only [plantClique, ofFinset]
  by_cases hx : x i = true
  · simp [hx]
  · simp only [Bool.eq_false_iff.2 hx, Bool.false_or]
    by_cases hA : ((edgeEquiv n).symm i).1.toFinset ⊆ A
    · simp [hA, hA.trans hAB]
    · simp [hA]

/-- The original graph is a subgraph of `plantClique x A`. -/
theorem le_plantClique (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    ∀ i, x i ≤ plantClique x A i := by
  intro i
  simp only [plantClique]
  cases x i <;> simp

/-- `plantClique x A` contains all edges inside `A`. -/
theorem contains_plantClique (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    Contains (plantClique x A) A := by
  intro e he
  simp [plantClique, he]

/-- Planting a clique on a `k`-element vertex set guarantees a `k`-clique. -/
theorem clique_plantClique_of_card (x : BitString (edgeCount n)) {A : Finset (Fin n)}
    (hA : A.card = k) : clique n k (plantClique x A) = true :=
  decide_eq_true ⟨A, hA, contains_plantClique x A⟩

/-- The set of edge coordinates with both endpoints inside `A`. -/
noncomputable def cliqueEdges (n : ℕ) (A : Finset (Fin n)) : Finset (Fin (edgeCount n)) :=
  univ.filter fun i => ((edgeEquiv n).symm i).1.toFinset ⊆ A

/-- Membership in `cliqueEdges n A`. -/
@[simp] theorem mem_cliqueEdges {A : Finset (Fin n)} {i : Fin (edgeCount n)} :
    i ∈ cliqueEdges n A ↔ ((edgeEquiv n).symm i).1.toFinset ⊆ A := by
  simp [cliqueEdges]

/-- `Contains x A` holds iff every coordinate in `cliqueEdges n A` is set to `true`. -/
theorem contains_iff_forall_mem_cliqueEdges {x : BitString (edgeCount n)} {A : Finset (Fin n)} :
    Contains x A ↔ ∀ i ∈ cliqueEdges n A, x i = true := by
  constructor
  · intro h i hi
    have hsub := mem_cliqueEdges.1 hi
    simpa using h ((edgeEquiv n).symm i) hsub
  · intro h e he
    exact h (edgeEquiv n e) (mem_cliqueEdges.2 (by simpa using he))

/-- The number of edge coordinates inside a vertex subset `A` is `A.card.choose 2`. -/
theorem card_cliqueEdges (A : Finset (Fin n)) : (cliqueEdges n A).card = A.card.choose 2 := by
  classical
  have hbij : (cliqueEdges n A).card = (A.powersetCard 2).card := by
    refine card_bij (fun i _ => ((edgeEquiv n).symm i).1.toFinset) ?_ ?_ ?_
    · intro i hi
      have hsub := mem_cliqueEdges.1 hi
      rcases he : (edgeEquiv n).symm i with ⟨z, hz⟩
      rw [he] at hsub
      induction z using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := by simpa using hz
        rw [mem_powersetCard]
        refine ⟨hsub, ?_⟩
        simp [Sym2.toFinset_mk_eq, card_pair huv]
    · intro i₁ _ i₂ _ h
      apply (edgeEquiv n).symm.injective
      apply Subtype.ext
      rcases he₁ : (edgeEquiv n).symm i₁ with ⟨z₁, hz₁⟩
      rcases he₂ : (edgeEquiv n).symm i₂ with ⟨z₂, hz₂⟩
      rw [he₁, he₂] at h
      induction z₁ using Sym2.ind with
      | h u₁ v₁ =>
        induction z₂ using Sym2.ind with
        | h u₂ v₂ =>
          simp only [Sym2.toFinset_mk_eq] at h
          have h12 : u₁ = u₂ ∧ v₁ = v₂ ∨ u₁ = v₂ ∧ v₁ = u₂ := by
            have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := h ▸ mem_insert_self u₁ {v₁}
            have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
              h ▸ mem_insert_of_mem (mem_singleton_self v₁)
            have huv₁ : u₁ ≠ v₁ := by simpa using hz₁
            simp only [mem_insert, mem_singleton] at hu₁ hv₁
            rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
            · exact absurd rfl huv₁
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl huv₁
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hs.2
      refine ⟨edgeEquiv n (edge huv), ?_, ?_⟩
      · rw [mem_cliqueEdges, Equiv.symm_apply_apply, toFinset_edge]
        exact hs.1
      · simp
  rw [hbij, card_powersetCard]

/-- The edge coordinates inside `B ∩ C` are the intersection of `cliqueEdges n B` and
`cliqueEdges n C`. -/
theorem cliqueEdges_inter (B C : Finset (Fin n)) :
    cliqueEdges n (B ∩ C) = cliqueEdges n B ∩ cliqueEdges n C := by
  ext i
  simp [cliqueEdges, subset_inter_iff]

/-- The number of edge coordinates in the union of two cliques `K_B ∪ K_C`. -/
theorem card_cliqueEdges_union (B C : Finset (Fin n)) :
    (cliqueEdges n B ∪ cliqueEdges n C).card =
      B.card.choose 2 + C.card.choose 2 - (B ∩ C).card.choose 2 := by
  have h := card_union_add_card_inter (cliqueEdges n B) (cliqueEdges n C)
  rw [← cliqueEdges_inter, card_cliqueEdges, card_cliqueEdges, card_cliqueEdges] at h
  omega

/-- Two graphs agreeing on `cliqueEdges n A` are unchanged under `plantClique _ A` on those
coordinates; outside `cliqueEdges n A`, `plantClique x A` equals `x`. -/
theorem plantClique_eq_of_notMem {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    {i : Fin (edgeCount n)} (hi : i ∉ cliqueEdges n A) :
    plantClique x A i = x i := by
  rw [mem_cliqueEdges] at hi
  simp [plantClique, ofFinset, hi]

/-- On coordinates in `cliqueEdges n A`, `plantClique x A` is `true`. -/
theorem plantClique_eq_true_of_mem {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    {i : Fin (edgeCount n)} (hi : i ∈ cliqueEdges n A) :
    plantClique x A i = true := by
  rw [mem_cliqueEdges] at hi
  simp [plantClique, ofFinset, hi]

end PlantClique

section CriticalThreshold

/-- The critical `k`-clique edge probability `p = n ^ (-2 / (k - 1))` for `G(n, p)`. -/
noncomputable def criticalProb (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))

/-- The critical probability is positive for `n ≥ 1`. -/
theorem criticalProb_pos {n k : ℕ} (hn : 1 ≤ n) : 0 < criticalProb n k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- The critical probability is at most `1` for `n ≥ 1` and `k ≥ 2`. -/
theorem criticalProb_le_one {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) : criticalProb n k ≤ 1 := by
  unfold criticalProb
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hexp : -(2 : ℝ) / ((k : ℝ) - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hk1.le
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) hexp

/-- For `k ≥ 2` and `2 ^ k ≤ n`, we have `2 * criticalProb n k ≤ 1`. -/
theorem two_mul_criticalProb_le_one {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ^ k ≤ n) :
    2 * criticalProb n k ≤ 1 := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 (by norm_num)) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2le : (2 : ℝ) ^ ((k : ℝ) - 1) ≤ (n : ℝ) ^ (2 : ℝ) := by
    have hpow : (2 : ℕ) ^ (k - 1) ≤ n ^ 2 := by
      have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
      have h2 : n ≤ n ^ 2 := by nlinarith
      exact h1.trans (hn.trans h2)
    have hcast : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpow
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_natCast (n : ℝ) 2] at hcast
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    simpa [hsub] using hcast
  have h2le' : (2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) := by
    have h1 := Real.rpow_le_rpow (by positivity) h2le (inv_nonneg.2 hk1.le)
    rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hk1.ne', Real.rpow_one,
      ← Real.rpow_mul hn0.le] at h1
    rwa [div_eq_mul_inv]
  unfold criticalProb
  have hinv : (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) = ((n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)))⁻¹ := by
    rw [neg_div, Real.rpow_neg hn0.le]
  rw [hinv, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ h2le' (by positivity)

/-- Raising `criticalProb n k` to any natural power `e` yields `n ^ (-2 * e / (k - 1))`. -/
theorem criticalProb_pow (n k e : ℕ) :
    criticalProb n k ^ e = (n : ℝ) ^ (-((2 : ℝ) / ((k : ℝ) - 1) * (e : ℝ))) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold criticalProb
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
  congr 1
  ring

/-- At the critical threshold `p = n ^ (-2 / (k - 1))`, the probability of a fixed `k`-clique is
exactly `n ^ (-k)`. -/
theorem criticalProb_pow_choose_two {n k : ℕ} (hk : 2 ≤ k) :
    criticalProb n k ^ k.choose 2 = (n : ℝ) ^ (-(k : ℝ)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [criticalProb_pow, Nat.choose_two_right]
  have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one,
      Nat.cast_ofNat]
  rw [hcast]
  congr 1
  field_simp [hk1]

/-- The critical subgraph potential `Φ_k(v, e) = v - (2 / (k - 1)) * e`. -/
noncomputable def subgraphPotential (k v e : ℕ) : ℝ :=
  (v : ℝ) - (2 : ℝ) / ((k : ℝ) - 1) * (e : ℝ)

/-- Exact formula for `subgraphPotential` on a clique of `r` vertices. -/
theorem subgraphPotential_clique {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    subgraphPotential k r (r.choose 2) = (r : ℝ) * ((k : ℝ) - r) / ((k : ℝ) - 1) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold subgraphPotential
  rw [Nat.choose_two_right]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hdvd : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
    have hcast : ((r * (r - 1) / 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hr0),
        Nat.cast_one, Nat.cast_ofNat]
    rw [hcast]
    field_simp [hk1]
    ring

/-- Every proper nonempty subclique of `K_k` has potential at least `1`. -/
theorem one_le_subgraphPotential_clique {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    1 ≤ subgraphPotential k r (r.choose 2) := by
  rw [subgraphPotential_clique hk]
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hk1, one_mul]
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrk' : (r : ℝ) ≤ (k : ℝ) - 1 := by
    have : r + 1 ≤ k := by omega
    have : (r : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  nlinarith

/-- Relating `n ^ (-v) * criticalProb n k ^ (-e)` to `n ^ (-subgraphPotential k v e)`. -/
theorem rpow_neg_subgraphPotential {n k : ℕ} (hn : 1 ≤ n) (v e : ℕ) :
    (n : ℝ) ^ (-(v : ℝ)) / criticalProb n k ^ e =
      (n : ℝ) ^ (-subgraphPotential k v e) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [criticalProb_pow, ← Real.rpow_sub hn0]
  congr 1
  unfold subgraphPotential
  ring

/-- **Two-clique union potential bound**: for `k ≥ 3` and `s = max 2 (k / 2)`, every union of two
cliques of sizes `a, b ≤ s` intersecting in `c` vertices and covering `v = a + b - c ≥ s + 1`
vertices satisfies `Φ_k(v, e) ≥ (k + 1) / 4`. -/
theorem subgraphPotential_twoCliqueUnion_ge {k a b c : ℕ} (hk : 3 ≤ k)
    (hca : c ≤ a) (hcb : c ≤ b) (ha : a ≤ max 2 (k / 2)) (hb : b ≤ max 2 (k / 2))
    (hv : max 2 (k / 2) + 1 ≤ a + b - c) :
    ((k : ℝ) + 1) / 4 ≤
      subgraphPotential k (a + b - c) (a.choose 2 + b.choose 2 - c.choose 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hchoose_cast : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [Nat.choose_two_right]
      have hdvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hm0),
        Nat.cast_one, Nat.cast_ofNat]
  have hcle : c.choose 2 ≤ a.choose 2 + b.choose 2 :=
    (Nat.choose_le_choose 2 hca).trans (Nat.le_add_right _ _)
  have hcv : c ≤ a + b := hca.trans (Nat.le_add_right a b)
  unfold subgraphPotential
  rw [Nat.cast_sub hcv, Nat.cast_add, Nat.cast_sub hcle, Nat.cast_add,
    hchoose_cast a, hchoose_cast b, hchoose_cast c]
  have hkey : (((k : ℝ) + 1) / 4) * ((k : ℝ) - 1) ≤
      ((a : ℝ) + b - c) * ((k : ℝ) - 1) -
        ((a : ℝ) * (a - 1) + b * (b - 1) - c * (c - 1)) := by
    by_cases hk3 : k = 3
    · subst hk3
      have hmax : max 2 (3 / 2) = 2 := by decide
      rw [hmax] at ha hb hv
      rcases (by omega : (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨
          (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    · have hk4 : 4 ≤ k := by omega
      have hmax : max 2 (k / 2) = k / 2 := max_eq_right (by omega)
      rw [hmax] at ha hb hv
      set s := k / 2
      have h2s : 2 * s ≤ k := Nat.mul_div_le k 2
      have h2s1 : k ≤ 2 * s + 1 := by omega
      have ha' : (a : ℝ) ≤ s := by exact_mod_cast ha
      have hb' : (b : ℝ) ≤ s := by exact_mod_cast hb
      have hc' : (c : ℝ) ≤ a := by exact_mod_cast hca
      have hv' : (s : ℝ) + 1 ≤ (a : ℝ) + b - c := by
        have : s + 1 + c ≤ a + b := by omega
        have : (s : ℝ) + 1 + c ≤ (a : ℝ) + b := by exact_mod_cast this
        linarith
      have h2s' : 2 * (s : ℝ) ≤ k := by exact_mod_cast h2s
      have h2s1' : (k : ℝ) ≤ 2 * s + 1 := by exact_mod_cast h2s1
      set c₀ : ℝ := (a : ℝ) + b - (s + 1)
      have hcc₀ : (c : ℝ) ≤ c₀ := by linarith
      have hc₀s : c₀ ≤ (s : ℝ) - 1 := by linarith
      have hdiff : ((a : ℝ) + b - c) * k - a ^ 2 - b ^ 2 + c ^ 2 -
          (((s : ℝ) + 1) * k - a ^ 2 - b ^ 2 + c₀ ^ 2) =
          (c₀ - c) * (k - (c + c₀)) := by
        simp only [c₀]; ring
      have hstep1 : ((s : ℝ) + 1) * k - a ^ 2 - b ^ 2 + c₀ ^ 2 ≤
          ((a : ℝ) + b - c) * k - a ^ 2 - b ^ 2 + c ^ 2 := by
        have hpos : 0 ≤ (c₀ - c) * (k - (c + c₀)) := by nlinarith
        linarith
      have hstep2 : ((s : ℝ) + 1) * (k - (s + 1)) + 2 ≤
          ((s : ℝ) + 1) * k - a ^ 2 - b ^ 2 + c₀ ^ 2 := by
        have hid : ((s : ℝ) + 1) * k - a ^ 2 - b ^ 2 + c₀ ^ 2 -
            (((s : ℝ) + 1) * (k - (s + 1)) + 2) =
            2 * ((s + 1 - a) * (s + 1 - b) - 1) := by
          simp only [c₀]; ring
        have hprod : 1 ≤ (s + 1 - (a : ℝ)) * (s + 1 - b) := by nlinarith
        linarith
      have hstep3 : (((k : ℝ) + 1) / 4) * ((k : ℝ) - 1) ≤
          ((s : ℝ) + 1) * (k - (s + 1)) + 2 := by
        nlinarith
      have hlhs : ((a : ℝ) + b - c) * ((k : ℝ) - 1) -
          ((a : ℝ) * (a - 1) + b * (b - 1) - c * (c - 1)) =
          ((a : ℝ) + b - c) * k - a ^ 2 - b ^ 2 + c ^ 2 := by ring
      linarith
  have hrew : ((a : ℝ) + b - c) - 2 / ((k : ℝ) - 1) *
      ((a : ℝ) * (a - 1) / 2 + b * (b - 1) / 2 - c * (c - 1) / 2) =
      (((a : ℝ) + b - c) * ((k : ℝ) - 1) -
        ((a : ℝ) * (a - 1) + b * (b - 1) - c * (c - 1))) / ((k : ℝ) - 1) := by
    field_simp [hk1.ne']
  rw [hrew, le_div_iff₀ hk1]
  exact hkey

end CriticalThreshold

section ErdosRenyiMeasure

variable {n k : ℕ}

/-- Expectation of a real-valued graph statistic under the Erdős–Rényi random graph `G(n, p)`. -/
def erExpect (n : ℕ) (p : ℝ) (h : BitString (edgeCount n) → ℝ) : ℝ :=
  bernoulliAverage p h

/-- Acceptance probability of a graph Boolean function `f` under `G(n, p)`. -/
def erProb (n : ℕ) (p : ℝ) (f : BooleanFunction (edgeCount n)) : ℝ :=
  erExpect n p fun x => bitVal ℝ (f x)

/-- Expectation of `h` after planting a uniformly random `k`-clique into `G(n, p)`. -/
noncomputable def plantedExpect (n k : ℕ) (p : ℝ) (h : BitString (edgeCount n) → ℝ) : ℝ :=
  ((n.choose k : ℝ)⁻¹) *
    ∑ A ∈ (univ : Finset (Fin n)).powersetCard k, erExpect n p fun x => h (plantClique x A)

/-- Acceptance probability of `f` after planting a uniformly random `k`-clique into `G(n, p)`. -/
noncomputable def plantedProb (n k : ℕ) (p : ℝ) (f : BooleanFunction (edgeCount n)) : ℝ :=
  plantedExpect n k p fun x => bitVal ℝ (f x)

/-- Exact probability under `G(n, p)` that every coordinate in an edge subset `E` is `true`. -/
theorem erExpect_indicator_subset (p : ℝ) (E : Finset (Fin (edgeCount n))) :
    erExpect n p (fun x => if ∀ i ∈ E, x i = true then (1 : ℝ) else 0) = p ^ E.card := by
  have hprod : (fun x : BitString (edgeCount n) => if ∀ i ∈ E, x i = true then (1 : ℝ) else 0) =
      fun x => ∏ i : Fin (edgeCount n), if i ∈ E then bitVal ℝ (x i) else 1 := by
    funext x
    rw [prod_ite, prod_const_one, mul_one]
    by_cases h : ∀ i ∈ E, x i = true
    · rw [ite_eq_left h]
      refine (prod_eq_one fun i hi => ?_).symm
      rw [h i (mem_filter.1 hi).2]
      simp
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hiE, hxi⟩ := h
      exact (prod_eq_zero (mem_filter.2 ⟨mem_univ i, hiE⟩) (by
        rw [Bool.eq_false_iff.2 hxi]; simp)).symm
  rw [erExpect, hprod]
  have hbp := bernoulliAverage_prod p (fun (i : Fin (edgeCount n)) (b : Bool) =>
    if i ∈ E then bitVal ℝ b else 1)
  rw [hbp]
  have hterm : ∀ i : Fin (edgeCount n),
      (1 - p) * (if i ∈ E then bitVal ℝ false else 1) +
        p * (if i ∈ E then bitVal ℝ true else 1) = if i ∈ E then p else 1 := by
    intro i
    by_cases hi : i ∈ E <;> simp [hi]
  simp_rw [hterm]
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- Exact probability under `G(n, p)` that a fixed vertex subset `S` forms a clique. -/
theorem erProb_contains (p : ℝ) (S : Finset (Fin n)) :
    erExpect n p (fun x => if Contains x S then (1 : ℝ) else 0) = p ^ S.card.choose 2 := by
  have hcongr : (fun x : BitString (edgeCount n) => if Contains x S then (1 : ℝ) else 0) =
      fun x => if ∀ i ∈ cliqueEdges n S, x i = true then (1 : ℝ) else 0 := by
    funext x
    simp [contains_iff_forall_mem_cliqueEdges]
  rw [hcongr, erExpect_indicator_subset, card_cliqueEdges]

/-- Union bound on the `k`-clique probability under `G(n, p)`. -/
theorem erProb_clique_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProb n p (clique n k) ≤ (n.choose k : ℝ) * p ^ k.choose 2 := by
  have hpt : ∀ x : BitString (edgeCount n),
      bitVal ℝ (clique n k x) ≤
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, if Contains x S then (1 : ℝ) else 0 := by
    intro x
    by_cases h : clique n k x = true
    · obtain ⟨S, hScard, hScont⟩ := of_decide_eq_true h
      rw [h]
      simp only [bitVal_true]
      have hSmem : S ∈ (univ : Finset (Fin n)).powersetCard k :=
        mem_powersetCard.2 ⟨subset_univ S, hScard⟩
      calc (1 : ℝ) = (if Contains x S then (1 : ℝ) else 0) := by simp [hScont]
        _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, if Contains x T then (1 : ℝ) else 0 :=
            single_le_sum (f := fun T => if Contains x T then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hSmem
    · rw [Bool.eq_false_iff.2 h]
      simp only [bitVal_false]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc erProb n p (clique n k)
      ≤ erExpect n p (fun x => ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          if Contains x S then (1 : ℝ) else 0) :=
        bernoulliAverage_mono hp0 hp1 hpt
    _ = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          erExpect n p (fun x => if Contains x S then (1 : ℝ) else 0) :=
        bernoulliAverage_sum _ p _
    _ = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, p ^ S.card.choose 2 :=
        sum_congr rfl fun S _ => erProb_contains p S
    _ = ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k, p ^ k.choose 2 :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2]
    _ = (n.choose k : ℝ) * p ^ k.choose 2 := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- At the critical threshold `p = n ^ (-2 / (k - 1))`, the probability that `G(n, p)` contains a
`k`-clique is at most `1 / k!`. -/
theorem erProb_clique_critical_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    erProb n (criticalProb n k) (clique n k) ≤ 1 / (k.factorial : ℝ) := by
  have hp0 : 0 ≤ criticalProb n k := (criticalProb_pos hn).le
  have hp1 : criticalProb n k ≤ 1 := criticalProb_le_one hn hk
  have h1 := erProb_clique_le (n := n) (k := k) hp0 hp1
  rw [criticalProb_pow_choose_two hk] at h1
  have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [le_div_iff₀ hfac]
    exact_mod_cast hnat
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  calc erProb n (criticalProb n k) (clique n k)
      ≤ (n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ)) := h1
    _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg hn0.le _)
    _ = ((n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ))) / (k.factorial : ℝ) := by ring
    _ = 1 / (k.factorial : ℝ) := by rw [hpow]

/-- Planting a random `k`-clique makes `clique n k` accept with probability `1`. -/
theorem plantedProb_clique {n k : ℕ} (hkn : k ≤ n) (p : ℝ) :
    plantedProb n k p (clique n k) = 1 := by
  unfold plantedProb plantedExpect erExpect
  have hsum : ∑ A ∈ (univ : Finset (Fin n)).powersetCard k,
      bernoulliAverage p (fun x => bitVal ℝ (clique n k (plantClique x A))) =
      (n.choose k : ℝ) := by
    have hterm : ∀ A ∈ (univ : Finset (Fin n)).powersetCard k,
        bernoulliAverage p (fun x => bitVal ℝ (clique n k (plantClique x A))) = 1 := by
      intro A hA
      have hcard := (mem_powersetCard.1 hA).2
      simp_rw [clique_plantClique_of_card _ hcard, bitVal_true]
      exact bernoulliAverage_const p 1
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum]
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  exact inv_mul_cancel₀ hpos.ne'

/-- Planting a random `k`-clique increases the acceptance probability of `clique n k` at the
critical threshold by at least `1 - 1 / k!`. -/
theorem plantedProb_sub_erProb_clique_ge {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    1 - 1 / (k.factorial : ℝ) ≤
      plantedProb n k (criticalProb n k) (clique n k) -
        erProb n (criticalProb n k) (clique n k) := by
  have hn : 1 ≤ n := by omega
  rw [plantedProb_clique hkn]
  linarith [erProb_clique_critical_le hn hk]

/-- Upper bound on the probability under `G(n, p)` that planting a fixed proper clique `K_B`
(with `|B| ≤ s < k`) creates a `k`-clique that was not already present in `G`. -/
theorem erProb_plantClique_creates_kClique_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {B : Finset (Fin n)} (hBk : B.card < k) :
    erExpect n (criticalProb n k)
      (fun x => if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0)
      ≤ ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
  classical
  set p := criticalProb n k
  have hp0 : 0 ≤ p := (criticalProb_pos hn).le
  have hp1 : p ≤ 1 := criticalProb_le_one hn hk
  set badSets : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun S => 2 ≤ (S ∩ B).card
  have hpt : ∀ x : BitString (edgeCount n),
      (if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0) ≤
        ∑ S ∈ badSets,
          if ∀ i ∈ cliqueEdges n S \ cliqueEdges n B, x i = true then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h
    · obtain ⟨hno, hyes⟩ := h
      obtain ⟨S, hScard, hScont⟩ := of_decide_eq_true hyes
      have hSnot : ¬ Contains x S := by
        intro hxc
        have : clique n k x = true := decide_eq_true ⟨S, hScard, hxc⟩
        rw [this] at hno
        exact Bool.noConfusion hno
      have h2 : 2 ≤ (S ∩ B).card := by
        by_contra hlt
        push Not at hlt
        apply hSnot
        rw [contains_iff_forall_mem_cliqueEdges]
        intro i hi
        have hpi := (contains_iff_forall_mem_cliqueEdges.1 hScont) i hi
        by_cases hiB : i ∈ cliqueEdges n B
        · have hiinter : i ∈ cliqueEdges n (S ∩ B) := by
            rw [cliqueEdges_inter]
            exact mem_inter.2 ⟨hi, hiB⟩
          have hcard0 : (cliqueEdges n (S ∩ B)).card = 0 := by
            rw [card_cliqueEdges]
            exact Nat.choose_eq_zero_of_lt (by omega)
          exact absurd (card_pos.2 ⟨i, hiinter⟩) (by omega)
        · rwa [plantClique_eq_of_notMem hiB] at hpi
      have hSmem : S ∈ badSets :=
        mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ S, hScard⟩, h2⟩
      have hSall : ∀ i ∈ cliqueEdges n S \ cliqueEdges n B, x i = true := by
        intro i hi
        obtain ⟨hiS, hiB⟩ := mem_sdiff.1 hi
        have hpi := (contains_iff_forall_mem_cliqueEdges.1 hScont) i hiS
        rwa [plantClique_eq_of_notMem hiB] at hpi
      calc (1 : ℝ)
          = (if ∀ i ∈ cliqueEdges n S \ cliqueEdges n B, x i = true then (1 : ℝ) else 0) :=
              (ite_eq_left hSall).symm
        _ ≤ ∑ T ∈ badSets,
              if ∀ i ∈ cliqueEdges n T \ cliqueEdges n B, x i = true then (1 : ℝ) else 0 :=
            single_le_sum (f := fun T =>
              if ∀ i ∈ cliqueEdges n T \ cliqueEdges n B, x i = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hSmem
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hstep1 : erExpect n p
      (fun x => if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0)
      ≤ ∑ S ∈ badSets, p ^ (k.choose 2 - (S ∩ B).card.choose 2) := by
    calc erExpect n p
          (fun x => if clique n k x = false ∧ clique n k (plantClique x B) = true then 1 else 0)
        ≤ erExpect n p (fun x => ∑ S ∈ badSets,
            if ∀ i ∈ cliqueEdges n S \ cliqueEdges n B, x i = true then (1 : ℝ) else 0) :=
          bernoulliAverage_mono hp0 hp1 hpt
      _ = ∑ S ∈ badSets, erExpect n p (fun x =>
            if ∀ i ∈ cliqueEdges n S \ cliqueEdges n B, x i = true then (1 : ℝ) else 0) :=
          bernoulliAverage_sum _ p _
      _ = ∑ S ∈ badSets, p ^ (cliqueEdges n S \ cliqueEdges n B).card :=
          sum_congr rfl fun S _ => erExpect_indicator_subset p _
      _ = ∑ S ∈ badSets, p ^ (k.choose 2 - (S ∩ B).card.choose 2) := by
          refine sum_congr rfl fun S hS => ?_
          have hScard := (mem_powersetCard.1 (mem_filter.1 hS).1).2
          have hcard : (cliqueEdges n S \ cliqueEdges n B).card =
              k.choose 2 - (S ∩ B).card.choose 2 := by
            have hs := card_sdiff_add_card_inter (cliqueEdges n S) (cliqueEdges n B)
            rw [← cliqueEdges_inter, card_cliqueEdges, card_cliqueEdges, hScard] at hs
            omega
          rw [hcard]
  -- Group `badSets` by intersection size `t = (S ∩ B).card ∈ {2, ..., k - 1}`
  have hstep2 : ∑ S ∈ badSets, p ^ (k.choose 2 - (S ∩ B).card.choose 2) ≤
      ∑ t ∈ Icc 2 (k - 1),
        ((badSets.filter fun S => (S ∩ B).card = t).card : ℝ) *
          p ^ (k.choose 2 - t.choose 2) := by
    have hpart : badSets = (Icc 2 (k - 1)).biUnion fun t =>
        badSets.filter fun S => (S ∩ B).card = t := by
      ext S
      simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hS
        have h2 := (mem_filter.1 hS).2
        have hle : (S ∩ B).card ≤ B.card := card_le_card inter_subset_right
        exact ⟨(S ∩ B).card, ⟨h2, by omega⟩, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩
        exact hS
    conv_lhs => rw [hpart]
    rw [sum_biUnion fun t₁ _ t₂ _ hne =>
      disjoint_filter.2 fun S _ h1 h2 => hne (h1.symm.trans h2)]
    refine le_of_eq (sum_congr rfl fun t _ => ?_)
    have hconst : ∀ S ∈ badSets.filter (fun S => (S ∩ B).card = t),
        p ^ (k.choose 2 - (S ∩ B).card.choose 2) = p ^ (k.choose 2 - t.choose 2) := by
      intro S hS
      rw [(mem_filter.1 hS).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  -- Bound the number of `S ∈ badSets` with `(S ∩ B).card = t` by `B.card.choose t * n ^ (k - t)`
  have hcount : ∀ t ∈ Icc 2 (k - 1),
      (badSets.filter fun S => (S ∩ B).card = t).card ≤ B.card.choose t * n ^ (k - t) := by
    intro t ht
    have hsub : badSets.filter (fun S => (S ∩ B).card = t) ⊆
        (B.powersetCard t).biUnion fun I =>
          ((univ : Finset (Fin n)).powersetCard (k - t)).image fun J => I ∪ J := by
      intro S hS
      obtain ⟨hSbad, hSt⟩ := mem_filter.1 hS
      have hScard := (mem_powersetCard.1 (mem_filter.1 hSbad).1).2
      refine mem_biUnion.2 ⟨S ∩ B, mem_powersetCard.2 ⟨inter_subset_right, hSt⟩, ?_⟩
      refine mem_image.2 ⟨S \ B, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · have := card_sdiff_add_card_inter S B
        omega
      · exact by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hch_le : n.choose (k - t) ≤ n ^ (k - t) := by
      have h1 : (k - t).factorial * n.choose (k - t) ≤ n ^ (k - t) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n (k - t)
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h1
    calc (badSets.filter fun S => (S ∩ B).card = t).card
        ≤ ∑ I ∈ B.powersetCard t,
            (((univ : Finset (Fin n)).powersetCard (k - t)).image fun J => I ∪ J).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _I ∈ B.powersetCard t, n.choose (k - t) :=
          sum_le_sum fun I _ => (card_image_le).trans (by simp)
      _ = B.card.choose t * n.choose (k - t) := by simp
      _ ≤ B.card.choose t * n ^ (k - t) := Nat.mul_le_mul_left _ hch_le
  -- Evaluate each term for `t ∈ [2, k - 1]`
  have hterm : ∀ t ∈ Icc 2 (k - 1),
      ((badSets.filter fun S => (S ∩ B).card = t).card : ℝ) *
        p ^ (k.choose 2 - t.choose 2) ≤ (B.card.choose t : ℝ) / (n : ℝ) := by
    intro t ht
    have ht2 : 2 ≤ t := (mem_Icc.1 ht).1
    have htk : t ≤ k - 1 := (mem_Icc.1 ht).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcardR : ((badSets.filter fun S => (S ∩ B).card = t).card : ℝ) ≤
        (B.card.choose t : ℝ) * (n : ℝ) ^ (k - t) := by
      exact_mod_cast hcount t ht
    have hpow_eq : (n : ℝ) ^ (k - t) * p ^ (k.choose 2 - t.choose 2) =
        (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) := by
      have htk_le : t ≤ k := by omega
      have hct : t.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 htk_le
      have hp_split : p ^ (k.choose 2 - t.choose 2) * p ^ t.choose 2 = p ^ k.choose 2 := by
        rw [← pow_add, Nat.sub_add_cancel hct]
      have hp_pos : 0 < p ^ t.choose 2 := pow_pos (criticalProb_pos hn) _
      have hp_div : p ^ (k.choose 2 - t.choose 2) = p ^ k.choose 2 / p ^ t.choose 2 := by
        rw [eq_div_iff hp_pos.ne']
        exact hp_split
      rw [hp_div, criticalProb_pow_choose_two hk, ← mul_div_assoc]
      have hnt : (n : ℝ) ^ (k - t) * (n : ℝ) ^ (-(k : ℝ)) = (n : ℝ) ^ (-(t : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
        congr 1
        rw [Nat.cast_sub htk_le]
        ring
      rw [hnt, rpow_neg_subgraphPotential hn t (t.choose 2)]
    have hpot : 1 ≤ subgraphPotential k t (t.choose 2) :=
      one_le_subgraphPotential_clique hk (by omega) htk
    have hrpow_le : (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    calc ((badSets.filter fun S => (S ∩ B).card = t).card : ℝ) *
            p ^ (k.choose 2 - t.choose 2)
        ≤ ((B.card.choose t : ℝ) * (n : ℝ) ^ (k - t)) * p ^ (k.choose 2 - t.choose 2) :=
          mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp0 _)
      _ = (B.card.choose t : ℝ) * ((n : ℝ) ^ (k - t) * p ^ (k.choose 2 - t.choose 2)) := by ring
      _ = (B.card.choose t : ℝ) * (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) := by
          rw [hpow_eq]
      _ ≤ (B.card.choose t : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)
      _ = (B.card.choose t : ℝ) / (n : ℝ) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hsum_choose : ∑ t ∈ Icc 2 (k - 1), (B.card.choose t : ℝ) ≤ (2 ^ k : ℝ) := by
    have hnat' : ∑ t ∈ Icc 2 (k - 1), B.card.choose t ≤ 2 ^ k := by
      have hsplit : ∑ t ∈ Icc 2 (k - 1), B.card.choose t ≤
          ∑ t ∈ range (B.card + 1), B.card.choose t := by
        rw [← sum_filter_add_sum_filter_not (Icc 2 (k - 1)) (fun t => t ≤ B.card)]
        have hzero : ∑ t ∈ (Icc 2 (k - 1)).filter (fun t => ¬ t ≤ B.card), B.card.choose t = 0 :=
          sum_eq_zero fun t ht => Nat.choose_eq_zero_of_lt (by
            have := (mem_filter.1 ht).2; omega)
        rw [hzero, add_zero]
        refine sum_le_sum_of_subset (fun t ht => ?_)
        rw [mem_range]
        have := (mem_filter.1 ht).2
        omega
      exact hsplit.trans ((Nat.sum_range_choose B.card).le.trans
        (Nat.pow_le_pow_right (by norm_num) hBk.le))
    exact_mod_cast hnat'
  have hfinal : ∑ t ∈ Icc 2 (k - 1), (B.card.choose t : ℝ) / (n : ℝ) ≤
      ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hkk : (1 : ℝ) ≤ (k ^ k : ℕ) := by
      exact_mod_cast Nat.one_le_pow k k (by omega)
    have hcast : ((2 ^ k * k ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * ((k ^ k : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    nlinarith [hsum_choose]
  exact hstep1.trans (hstep2.trans ((sum_le_sum hterm).trans hfinal))

/-- Upper bound on the probability under `G(n, p)` that planting ANY subset `B ⊆ A` of size at
most `s < k` creates a new `k`-clique. -/
theorem erProb_exists_subclique_creates_kClique_le {n k s : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hsk : s < k) (A : Finset (Fin n)) (hA : A.card = k) :
    erExpect n (criticalProb n k)
      (fun x => if clique n k x = false ∧
          ∃ B ⊆ A, B.card ≤ s ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0)
      ≤ ((4 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
  classical
  set p := criticalProb n k
  have hp0 : 0 ≤ p := (criticalProb_pos hn).le
  have hp1 : p ≤ 1 := criticalProb_le_one hn hk
  set subA := A.powerset.filter fun B => B.card ≤ s
  have hpt : ∀ x : BitString (edgeCount n),
      (if clique n k x = false ∧
          ∃ B ⊆ A, B.card ≤ s ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0) ≤
        ∑ B ∈ subA,
          if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h
    · obtain ⟨hno, B, hBA, hBs, hyes⟩ := h
      have hBmem : B ∈ subA := mem_filter.2 ⟨mem_powerset.2 hBA, hBs⟩
      calc (1 : ℝ)
          = (if clique n k x = false ∧ clique n k (plantClique x B) = true then 1 else 0) :=
              (ite_eq_left ⟨hno, hyes⟩).symm
        _ ≤ ∑ B' ∈ subA,
              if clique n k x = false ∧ clique n k (plantClique x B') = true then 1 else 0 :=
            single_le_sum (f := fun B' =>
              if clique n k x = false ∧ clique n k (plantClique x B') = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hBmem
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc erExpect n p (fun x => if clique n k x = false ∧
          ∃ B ⊆ A, B.card ≤ s ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0)
      ≤ erExpect n p (fun x => ∑ B ∈ subA,
          if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0) :=
        bernoulliAverage_mono hp0 hp1 hpt
    _ = ∑ B ∈ subA, erExpect n p (fun x =>
          if clique n k x = false ∧ clique n k (plantClique x B) = true then (1 : ℝ) else 0) :=
        bernoulliAverage_sum _ p _
    _ ≤ ∑ _B ∈ subA, ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) :=
        sum_le_sum fun B hB =>
          erProb_plantClique_creates_kClique_le hn hk ((mem_filter.1 hB).2.trans_lt hsk)
    _ = (subA.card : ℝ) * (((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ k : ℝ) * (((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := by
        have hsubA : subA.card ≤ 2 ^ k := by
          calc subA.card ≤ A.powerset.card := card_le_card (filter_subset _ _)
            _ = 2 ^ A.card := card_powerset A
            _ = 2 ^ k := by rw [hA]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsubA) (by positivity)
    _ = ((4 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
        rw [mul_div_assoc']
        congr 1
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        push_cast
        rw [h4]
        ring

end ErdosRenyiMeasure

section EdgeSensitivity

variable {n k : ℕ}

/-- Pointwise edge sensitivity of a graph Boolean function `f` at input `x`: the number of edges
whose presence/absence flips the output of `f`. -/
def edgeSensitivity (f : BooleanFunction (edgeCount n)) (x : BitString (edgeCount n)) : ℕ :=
  #{i : Fin (edgeCount n) | f (Function.update x i true) ≠ f (Function.update x i false)}

/-- Average edge sensitivity of `f` under `G(n, p)`. -/
def avgEdgeSensitivity (n : ℕ) (p : ℝ) (f : BooleanFunction (edgeCount n)) : ℝ :=
  erExpect n p fun x => (edgeSensitivity f x : ℝ)

/-- `avgEdgeSensitivity` equals the sum over all possible edges of the pivotal probability. -/
theorem avgEdgeSensitivity_eq_sum (p : ℝ) (f : BooleanFunction (edgeCount n)) :
    avgEdgeSensitivity n p f =
      ∑ i : Fin (edgeCount n), erExpect n p fun x =>
        if f (Function.update x i true) ≠ f (Function.update x i false) then (1 : ℝ) else 0 := by
  unfold avgEdgeSensitivity erExpect
  rw [← bernoulliAverage_sum]
  congr 1
  funext x
  rw [edgeSensitivity, card_eq_sum_ones, sum_filter]
  push_cast
  rfl

/-- **Margulis–Russo edge-boundary identity for `k`-clique**: the derivative in `p` of
`Pr_{G(n, p)}[clique n k = true]` equals the average edge sensitivity of `clique n k`. -/
theorem hasDerivAt_erProb_clique (n k : ℕ) (p : ℝ) :
    HasDerivAt (fun q => erProb n q (clique n k))
      (avgEdgeSensitivity n p (clique n k)) p := by
  rw [avgEdgeSensitivity_eq_sum]
  have hmono : Monotone (clique n k) := fun _ _ h => clique_le_clique h
  exact hasDerivAt_bernoulliAverage_bitVal_of_monotone hmono p

/-- For `2 ≤ k ≤ n`, `Pr_{G(n, p)}[clique n k = true]` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_erProb_clique {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    StrictMonoOn (fun q => erProb n q (clique n k)) (Set.Icc 0 1) := by
  have hmono : Monotone (clique n k) := fun _ _ h => clique_le_clique h
  have hnc : ∃ x y, clique n k x ≠ clique n k y := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    have h0 : clique n k (fun _ => false) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨S, hScard, hScont⟩ := of_decide_eq_true h
      have h2 : 2 ≤ S.card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by omega : 1 < S.card)
      have := hScont (edge huv) (by simp [Finset.insert_subset_iff, hu, hv])
      exact Bool.noConfusion this
    have h1 : clique n k (fun _ => true) = true := by
      obtain ⟨S, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hkn)
      exact decide_eq_true ⟨S, hS.2, fun _ _ => rfl⟩
    rw [h0, h1]
    decide
  exact strictMonoOn_bernoulliAverage_bitVal_of_monotone hmono hnc

/-- Lower bound on the average edge sensitivity of `k`-clique at the critical threshold
`p = n ^ (-2 / (k - 1))`: `𝔼[sens(clique n k)] ≥ k.choose 2 * (n.choose k * n ^ (-k)) *
(1 - 1 / k! - (2^k * k^k) / n) * n ^ (2 / (k - 1))`. -/
theorem avgEdgeSensitivity_clique_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (k.choose 2 : ℝ) * ((n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ))) *
        (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) *
        (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) ≤
      avgEdgeSensitivity n (criticalProb n k) (clique n k) := by
  classical
  set p := criticalProb n k
  have hp0 : 0 < p := criticalProb_pos hn
  have hp1 : p ≤ 1 := criticalProb_le_one hn hk
  -- For each edge `i` and each `k`-set `S` with `i ∈ cliqueEdges n S`, define the unique-witness
  -- event `E(i, S)`: all edges of `S` other than `i` are present in `x`, and no other `k`-set
  -- `T ≠ S` has all edges outside `{i}` present in `x`.
  let uniqWitness (i : Fin (edgeCount n)) (S : Finset (Fin n)) (x : BitString (edgeCount n)) :
      Prop :=
    (∀ j ∈ (cliqueEdges n S).erase i, x j = true) ∧
      ∀ T ∈ (univ : Finset (Fin n)).powersetCard k, T ≠ S →
        ¬ ∀ j ∈ (cliqueEdges n T).erase i, x j = true
  -- For fixed `i`, the events `uniqWitness i S x` are pairwise disjoint across `S` and imply
  -- that `i` is pivotal for `clique n k` at `x`.
  have hpiv : ∀ (i : Fin (edgeCount n)) (x : BitString (edgeCount n)),
      (∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter fun S => i ∈ cliqueEdges n S,
          if uniqWitness i S x then (1 : ℝ) else 0) ≤
        if clique n k (Function.update x i true) ≠ clique n k (Function.update x i false)
          then (1 : ℝ) else 0 := by
    intro i x
    set fam := ((univ : Finset (Fin n)).powersetCard k).filter fun S => i ∈ cliqueEdges n S
    by_cases hex : ∃ S ∈ fam, uniqWitness i S x
    · obtain ⟨S₀, hS₀fam, hS₀w⟩ := hex
      have hS₀card := (mem_powersetCard.1 (mem_filter.1 hS₀fam).1).2
      have hS₀i := (mem_filter.1 hS₀fam).2
      have huniq : ∀ S ∈ fam, uniqWitness i S x → S = S₀ := by
        intro S hS hSw
        by_contra hne
        exact hS₀w.2 S (mem_filter.1 hS).1 hne hSw.1
      have hsum_eq : (∑ S ∈ fam, if uniqWitness i S x then (1 : ℝ) else 0) = 1 := by
        rw [sum_eq_single S₀]
        · simp [hS₀w]
        · intro S hS hne
          simp [show ¬ uniqWitness i S x from fun h => hne (huniq S hS h)]
        · intro hnot
          exact absurd hS₀fam hnot
      have ht : clique n k (Function.update x i true) = true := by
        refine decide_eq_true ⟨S₀, hS₀card, contains_iff_forall_mem_cliqueEdges.2 fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hS₀w.1 j (mem_erase.2 ⟨hji, hj⟩)
      have hf : clique n k (Function.update x i false) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨T, hTcard, hTcont⟩ := of_decide_eq_true htrue
        have hTmem : T ∈ (univ : Finset (Fin n)).powersetCard k :=
          mem_powersetCard.2 ⟨subset_univ T, hTcard⟩
        by_cases hTS : T = S₀
        · subst hTS
          have := (contains_iff_forall_mem_cliqueEdges.1 hTcont) i hS₀i
          simp at this
        · apply hS₀w.2 T hTmem hTS
          intro j hj
          have hne : j ≠ i := (mem_erase.1 hj).1
          have hval := (contains_iff_forall_mem_cliqueEdges.1 hTcont) j (mem_erase.1 hj).2
          rwa [Function.update_of_ne hne] at hval
      rw [hsum_eq, ht, hf]
      simp
    · push Not at hex
      have hzero : (∑ S ∈ fam, if uniqWitness i S x then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun S hS => by simp [hex S hS]
      rw [hzero]
      split_ifs <;> norm_num
  -- Lower bound the probability of `uniqWitness i S x` for any fixed `(i, S)` with
  -- `i ∈ cliqueEdges n S`.
  have hsingle : ∀ (i : Fin (edgeCount n)) (S : Finset (Fin n)),
      S.card = k → i ∈ cliqueEdges n S →
      p ^ (k.choose 2 - 1) *
          (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) ≤
        erExpect n p fun x => if uniqWitness i S x then (1 : ℝ) else 0 := by
    intro i S hScard hiS
    set E := (cliqueEdges n S).erase i
    have hEcard : E.card = k.choose 2 - 1 := by
      rw [card_erase_of_mem hiS, card_cliqueEdges, hScard]
    set otherK := ((univ : Finset (Fin n)).powersetCard k).erase S
    -- Pointwise bound: `1_{E ⊆ x} - ∑_{T ≠ S} 1_{E ∪ (E(T) \ {i}) ⊆ x} ≤ 1_{uniqWitness i S x}`
    have hpt : ∀ x : BitString (edgeCount n),
        (if ∀ j ∈ E, x j = true then (1 : ℝ) else 0) -
          ∑ T ∈ otherK,
            (if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0) ≤
          if uniqWitness i S x then (1 : ℝ) else 0 := by
      intro x
      by_cases hE : ∀ j ∈ E, x j = true
      · by_cases hother : ∀ T ∈ otherK, ¬ ∀ j ∈ (cliqueEdges n T).erase i, x j = true
        · have huw : uniqWitness i S x :=
            ⟨hE, fun T hT hne => hother T (mem_erase.2 ⟨hne, hT⟩)⟩
          rw [ite_eq_left hE, ite_eq_left huw]
          have hsum0 : 0 ≤ ∑ T ∈ otherK,
              if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0 :=
            sum_nonneg fun _ _ => by split_ifs <;> norm_num
          linarith
        · push Not at hother
          obtain ⟨T₀, hT₀mem, hT₀⟩ := hother
          have hge1 : (1 : ℝ) ≤ ∑ T ∈ otherK,
              if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0 := by
            have hall : ∀ j ∈ E ∪ (cliqueEdges n T₀).erase i, x j = true := by
              intro j hj
              rcases mem_union.1 hj with hjE | hjT
              · exact hE j hjE
              · exact hT₀ j hjT
            calc (1 : ℝ) = if ∀ j ∈ E ∪ (cliqueEdges n T₀).erase i, x j = true then 1 else 0 :=
                  (ite_eq_left hall).symm
              _ ≤ _ := single_le_sum (f := fun T =>
                  if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hT₀mem
          rw [ite_eq_left hE]
          have hnonneg : (0 : ℝ) ≤ if uniqWitness i S x then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
      · rw [ite_eq_right hE]
        have hsum0 : 0 ≤ ∑ T ∈ otherK,
            if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0 :=
          sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hnonneg : (0 : ℝ) ≤ if uniqWitness i S x then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    have hEprob : erExpect n p (fun x => if ∀ j ∈ E, x j = true then (1 : ℝ) else 0) =
        p ^ (k.choose 2 - 1) := by
      rw [erExpect_indicator_subset, hEcard]
    have hTprob : ∀ T ∈ otherK,
        erExpect n p (fun x =>
          if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0) ≤
        p ^ (k.choose 2 - 1) * p ^ (k.choose 2 - (T ∩ S).card.choose 2) := by
      intro T hT
      rw [erExpect_indicator_subset]
      have hTcard := (mem_powersetCard.1 (mem_erase.1 hT).2).2
      have hcard_ge : E.card + (k.choose 2 - (T ∩ S).card.choose 2) ≤
          (E ∪ (cliqueEdges n T).erase i).card := by
        have hsub1 : cliqueEdges n T \ cliqueEdges n S ⊆ (cliqueEdges n T).erase i \ E := by
          intro j hj
          obtain ⟨hjT, hjS⟩ := mem_sdiff.1 hj
          have hji : j ≠ i := fun h => hjS (h ▸ hiS)
          refine mem_sdiff.2 ⟨mem_erase.2 ⟨hji, hjT⟩, fun hjE => hjS (mem_erase.1 hjE).2⟩
        have hunion : (E ∪ (cliqueEdges n T).erase i).card =
            E.card + ((cliqueEdges n T).erase i \ E).card := by
          rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
        have hsdiff : (cliqueEdges n T \ cliqueEdges n S).card =
            k.choose 2 - (T ∩ S).card.choose 2 := by
          have hs := card_sdiff_add_card_inter (cliqueEdges n T) (cliqueEdges n S)
          rw [← cliqueEdges_inter, card_cliqueEdges, card_cliqueEdges, hTcard] at hs
          omega
        rw [hunion]
        exact Nat.add_le_add_left (hsdiff ▸ card_le_card hsub1) _
      rw [← pow_add, ← hEcard]
      exact pow_le_pow_of_le_one hp0.le hp1 hcard_ge
    -- Split `otherK` into `|T ∩ S| ≤ 1` (bounded by `1 / k!`) and `2 ≤ |T ∩ S| ≤ k - 1`
    -- (bounded by `(2^k * k^k) / n`).
    have hother_sum : ∑ T ∈ otherK, p ^ (k.choose 2 - (T ∩ S).card.choose 2) ≤
        1 / (k.factorial : ℝ) + ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
      set low := otherK.filter fun T => (T ∩ S).card ≤ 1
      set high := otherK.filter fun T => ¬ (T ∩ S).card ≤ 1
      rw [← sum_filter_add_sum_filter_not otherK (fun T => (T ∩ S).card ≤ 1)]
      have hlow : ∑ T ∈ low, p ^ (k.choose 2 - (T ∩ S).card.choose 2) ≤
          1 / (k.factorial : ℝ) := by
        have hconst : ∀ T ∈ low,
            p ^ (k.choose 2 - (T ∩ S).card.choose 2) = p ^ k.choose 2 := by
          intro T hT
          have h1 : (T ∩ S).card ≤ 1 := (mem_filter.1 hT).2
          have hz : (T ∩ S).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hz, Nat.sub_zero]
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, criticalProb_pow_choose_two hk]
        have hlow_card : low.card ≤ n.choose k := by
          calc low.card ≤ ((univ : Finset (Fin n)).powersetCard k).card :=
                card_le_card ((filter_subset _ _).trans (erase_subset _ _))
            _ = n.choose k := by simp
        have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
          have hnat : n.choose k * k.factorial ≤ n ^ k := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n k
          have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
          rw [le_div_iff₀ hfac]
          exact_mod_cast hnat
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have hpow : (n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
        calc (low.card : ℝ) * (n : ℝ) ^ (-(k : ℝ))
            ≤ (n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hlow_card) (Real.rpow_nonneg hn0.le _)
          _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg hn0.le _)
          _ = ((n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ))) / (k.factorial : ℝ) := by ring
          _ = 1 / (k.factorial : ℝ) := by rw [hpow]
      have hhigh : ∑ T ∈ high, p ^ (k.choose 2 - (T ∩ S).card.choose 2) ≤
          ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ) := by
        have hpart : high = (Icc 2 (k - 1)).biUnion fun t =>
            high.filter fun T => (T ∩ S).card = t := by
          ext T
          simp only [mem_biUnion, mem_Icc, mem_filter]
          constructor
          · intro hT
            have hT' := mem_filter.1 hT
            have hne : T ≠ S := (mem_erase.1 hT'.1).1
            have hTcard := (mem_powersetCard.1 (mem_erase.1 hT'.1).2).2
            have hlt : (T ∩ S).card < k := by
              by_contra hge
              push Not at hge
              have hle : (T ∩ S).card ≤ T.card := card_le_card inter_subset_left
              have heq1 : T ∩ S = T := eq_of_subset_of_card_le inter_subset_left (by omega)
              have heq2 : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact hne (heq1.symm.trans heq2)
            exact ⟨(T ∩ S).card, ⟨by omega, by omega⟩, hT, rfl⟩
          · rintro ⟨_, _, hT, _⟩
            exact hT
        rw [hpart, sum_biUnion (fun t₁ _ t₂ _ hne =>
          disjoint_filter.2 fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        have hterm : ∀ t ∈ Icc 2 (k - 1),
            (∑ T ∈ high.filter fun T => (T ∩ S).card = t,
              p ^ (k.choose 2 - (T ∩ S).card.choose 2)) ≤ (k.choose t : ℝ) / (n : ℝ) := by
          intro t ht
          have ht2 : 2 ≤ t := (mem_Icc.1 ht).1
          have htk : t ≤ k - 1 := (mem_Icc.1 ht).2
          have hconst : ∀ T ∈ high.filter (fun T => (T ∩ S).card = t),
              p ^ (k.choose 2 - (T ∩ S).card.choose 2) = p ^ (k.choose 2 - t.choose 2) := by
            intro T hT; rw [(mem_filter.1 hT).2]
          rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
          have hsub : high.filter (fun T => (T ∩ S).card = t) ⊆
              (S.powersetCard t).biUnion fun I =>
                ((univ : Finset (Fin n)).powersetCard (k - t)).image fun J => I ∪ J := by
            intro T hT
            obtain ⟨hThigh, hTt⟩ := mem_filter.1 hT
            have hTcard := (mem_powersetCard.1 (mem_erase.1 (mem_filter.1 hThigh).1).2).2
            refine mem_biUnion.2 ⟨T ∩ S, mem_powersetCard.2 ⟨inter_subset_right, hTt⟩, ?_⟩
            refine mem_image.2 ⟨T \ S, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
            · have := card_sdiff_add_card_inter T S
              omega
            · ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hch_le : n.choose (k - t) ≤ n ^ (k - t) := by
            have h1 : (k - t).factorial * n.choose (k - t) ≤ n ^ (k - t) := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n (k - t)
            exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h1
          have hcnt : (high.filter fun T => (T ∩ S).card = t).card ≤ k.choose t * n ^ (k - t) := by
            calc (high.filter fun T => (T ∩ S).card = t).card
                ≤ ∑ I ∈ S.powersetCard t,
                    (((univ : Finset (Fin n)).powersetCard (k - t)).image fun J => I ∪ J).card :=
                  (card_le_card hsub).trans card_biUnion_le
              _ ≤ ∑ _I ∈ S.powersetCard t, n.choose (k - t) :=
                  sum_le_sum fun _ _ => (card_image_le).trans (by simp)
              _ = k.choose t * n.choose (k - t) := by simp [hScard]
              _ ≤ k.choose t * n ^ (k - t) := Nat.mul_le_mul_left _ hch_le
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hpow_eq : (n : ℝ) ^ (k - t) * p ^ (k.choose 2 - t.choose 2) =
              (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) := by
            have htk_le : t ≤ k := by omega
            have hct : t.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 htk_le
            have hp_div : p ^ (k.choose 2 - t.choose 2) = p ^ k.choose 2 / p ^ t.choose 2 := by
              rw [eq_div_iff (pow_pos hp0 _).ne', ← pow_add, Nat.sub_add_cancel hct]
            rw [hp_div, criticalProb_pow_choose_two hk, ← mul_div_assoc]
            have hnt : (n : ℝ) ^ (k - t) * (n : ℝ) ^ (-(k : ℝ)) = (n : ℝ) ^ (-(t : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
              congr 1; rw [Nat.cast_sub htk_le]; ring
            rw [hnt, rpow_neg_subgraphPotential hn t (t.choose 2)]
          have hpot := one_le_subgraphPotential_clique hk (by omega) htk
          have hrpow_le : (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
          calc ((high.filter fun T => (T ∩ S).card = t).card : ℝ) *
                  p ^ (k.choose 2 - t.choose 2)
              ≤ ((k.choose t : ℝ) * (n : ℝ) ^ (k - t)) * p ^ (k.choose 2 - t.choose 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (pow_nonneg hp0.le _)
            _ = (k.choose t : ℝ) * ((n : ℝ) ^ (k - t) * p ^ (k.choose 2 - t.choose 2)) := by ring
            _ = (k.choose t : ℝ) * (n : ℝ) ^ (-subgraphPotential k t (t.choose 2)) := by
                rw [hpow_eq]
            _ ≤ (k.choose t : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)
            _ = (k.choose t : ℝ) / (n : ℝ) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]
        refine (sum_le_sum hterm).trans ?_
        rw [← sum_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        have hsum_c : ∑ t ∈ Icc 2 (k - 1), k.choose t ≤ 2 ^ k := by
          have hsub : Icc 2 (k - 1) ⊆ range (k + 1) := fun t ht =>
            mem_range.2 (by have := (mem_Icc.1 ht).2; omega)
          exact (sum_le_sum_of_subset hsub).trans (Nat.sum_range_choose k).le
        have hsumR : ∑ t ∈ Icc 2 (k - 1), (k.choose t : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast hsum_c
        have hkk : (1 : ℝ) ≤ (k ^ k : ℕ) := by exact_mod_cast Nat.one_le_pow k k (by omega)
        have hcast : ((2 ^ k * k ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * ((k ^ k : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        nlinarith
      exact add_le_add hlow hhigh
    calc p ^ (k.choose 2 - 1) *
            (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ))
        = p ^ (k.choose 2 - 1) -
            p ^ (k.choose 2 - 1) *
              (1 / (k.factorial : ℝ) + ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := by
          ring
      _ ≤ p ^ (k.choose 2 - 1) -
            p ^ (k.choose 2 - 1) * ∑ T ∈ otherK, p ^ (k.choose 2 - (T ∩ S).card.choose 2) := by
          gcongr
      _ = p ^ (k.choose 2 - 1) -
            ∑ T ∈ otherK, p ^ (k.choose 2 - 1) * p ^ (k.choose 2 - (T ∩ S).card.choose 2) := by
          rw [mul_sum]
      _ ≤ erExpect n p (fun x => if ∀ j ∈ E, x j = true then (1 : ℝ) else 0) -
            ∑ T ∈ otherK, erExpect n p (fun x =>
              if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0) := by
          rw [hEprob]
          exact sub_le_sub_left (sum_le_sum hTprob) _
      _ = erExpect n p (fun x =>
            (if ∀ j ∈ E, x j = true then (1 : ℝ) else 0) -
              ∑ T ∈ otherK,
                if ∀ j ∈ E ∪ (cliqueEdges n T).erase i, x j = true then (1 : ℝ) else 0) := by
          simp only [erExpect]
          rw [← bernoulliAverage_sum, ← bernoulliAverage_sub]
      _ ≤ erExpect n p (fun x => if uniqWitness i S x then (1 : ℝ) else 0) :=
          bernoulliAverage_mono hp0.le hp1 hpt
  -- Sum over all edges `i` and swap sums with `S ∈ univ.powersetCard k`.
  have hdouble :
      ∑ i : Fin (edgeCount n),
        ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ cliqueEdges n S),
          p ^ (k.choose 2 - 1) *
            (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) =
      (k.choose 2 : ℝ) * ((n.choose k : ℝ) * p ^ (k.choose 2 - 1)) *
        (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    have hinner : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (∑ i : Fin (edgeCount n),
          if i ∈ cliqueEdges n S then
            p ^ (k.choose 2 - 1) *
              (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ))
          else 0) =
        (k.choose 2 : ℝ) * (p ^ (k.choose 2 - 1) *
          (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ))) := by
      intro S hS
      rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, card_cliqueEdges,
        (mem_powersetCard.1 hS).2, nsmul_eq_mul]
    rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hp_rew : p ^ (k.choose 2 - 1) =
      (n : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) := by
    have hk2 : 1 ≤ k.choose 2 :=
      (by decide : 1 ≤ Nat.choose 2 2).trans (Nat.choose_le_choose 2 hk)
    have hmul : p ^ (k.choose 2 - 1) * p = p ^ k.choose 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk2]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpinv : p⁻¹ = (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) := by
      unfold p criticalProb
      rw [neg_div, Real.rpow_neg hn0.le, inv_inv]
    calc p ^ (k.choose 2 - 1) = (p ^ (k.choose 2 - 1) * p) * p⁻¹ := by field_simp [hp0.ne']
      _ = p ^ k.choose 2 * p⁻¹ := by rw [hmul]
      _ = (n : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1)) := by
          rw [criticalProb_pow_choose_two hk, hpinv]
  rw [avgEdgeSensitivity_eq_sum]
  calc (k.choose 2 : ℝ) * ((n.choose k : ℝ) * (n : ℝ) ^ (-(k : ℝ))) *
          (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) *
          (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) - 1))
      = (k.choose 2 : ℝ) * ((n.choose k : ℝ) * p ^ (k.choose 2 - 1)) *
          (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := by
        rw [hp_rew]; ring
    _ = ∑ i : Fin (edgeCount n),
          ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ cliqueEdges n S),
            p ^ (k.choose 2 - 1) *
              (1 - 1 / (k.factorial : ℝ) - ((2 ^ k * k ^ k : ℕ) : ℝ) / (n : ℝ)) := hdouble.symm
    _ ≤ ∑ i : Fin (edgeCount n),
          ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ cliqueEdges n S),
            erExpect n p fun x => if uniqWitness i S x then (1 : ℝ) else 0 :=
        sum_le_sum fun i _ => sum_le_sum fun S hS =>
          hsingle i S (mem_powersetCard.1 (mem_filter.1 hS).1).2 (mem_filter.1 hS).2
    _ = ∑ i : Fin (edgeCount n), erExpect n p (fun x =>
          ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ cliqueEdges n S),
            if uniqWitness i S x then (1 : ℝ) else 0) :=
        sum_congr rfl fun i _ => (bernoulliAverage_sum _ p _).symm
    _ ≤ ∑ i : Fin (edgeCount n), erExpect n p (fun x =>
          if clique n k (Function.update x i true) ≠ clique n k (Function.update x i false)
            then (1 : ℝ) else 0) :=
        sum_le_sum fun i _ => bernoulliAverage_mono hp0.le hp1 (hpiv i)

end EdgeSensitivity

end Cslib.Circuits.Boolean.RossmanKClique
