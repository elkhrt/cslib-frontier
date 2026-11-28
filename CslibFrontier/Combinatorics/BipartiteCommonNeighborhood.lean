module

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite common-neighborhood averaging and Hamming-far intersection bounds

This module proves finite bipartite double-counting and Cauchy–Schwarz averaging bounds on common
neighborhoods, together with an explicit Chernoff tail bound for Hamming balls of radius `n / 10`
and its application to finding Hamming-far vertices with a large common neighborhood.

## Main definitions

* `CslibFrontier.Combinatorics.rightNeighbors`, `CslibFrontier.Combinatorics.rightDegree`:
  right-neighborhood and right-degree in a finite bipartite edge set.
* `CslibFrontier.Combinatorics.hammingDist`: Hamming distance between `n`-bit strings.

## Main results

* `CslibFrontier.Combinatorics.bipartite_common_neighborhood_expect`: in a bipartite graph
  `(L, R, E)` with `|L| ≥ 2` and `|E| ≥ 2 √|L| · |R|`, the average of `|N(ℓ) ∩ N(ℓ')|` over
  ordered distinct pairs `ℓ ≠ ℓ'` is at least `|R| / |L|`.
* `CslibFrontier.Combinatorics.large_intersection_expect`,
  `CslibFrontier.Combinatorics.exists_large_intersection`: common-slice lower bound for dense
  subsets of `X × Z`.
* `CslibFrontier.Combinatorics.hamming_ball_tail_le`: elementary rational Chernoff bound
  `2 ^ (-n) * ∑_{10 i ≤ n} C(n, i) ≤ 2 ^ (-n / 2)`.
* `CslibFrontier.Combinatorics.exists_hamming_far_common_neighborhood`: in a bipartite graph with
  left side `BitString n` and `|E| ≥ 2 ^ n · |R| · 2 ^ (-δ n)` (`δ < 1 / 10`), there exist
  distinct strings at Hamming distance at least `n / 10` sharing at least `|R| · 2 ^ (-2 δ n - 2)`
  common neighbors.
-/

public section

namespace CslibFrontier.Combinatorics

open Finset
open Cslib (BitString)

/-- The right-neighborhood of `ℓ ∈ L` in a bipartite edge set `E ⊆ L × R`. -/
def rightNeighbors {L R : Type*} [DecidableEq L] [DecidableEq R] (E : Finset (L × R)) (ℓ : L) :
    Finset R :=
  (E.filter fun e => e.1 = ℓ).image Prod.snd

/-- The degree of `r ∈ R` in a bipartite edge set `E ⊆ L × R`. -/
def rightDegree {L R : Type*} [DecidableEq R] (E : Finset (L × R)) (r : R) : ℕ :=
  #(E.filter fun e => e.2 = r)

theorem mem_rightNeighbors_iff {L R : Type*} [DecidableEq L] [DecidableEq R]
    {E : Finset (L × R)} {ℓ : L} {r : R} :
    r ∈ rightNeighbors E ℓ ↔ (ℓ, r) ∈ E := by
  simp only [rightNeighbors, mem_image, mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha⟩, hb⟩ => by subst ha hb; exact hab,
    fun h => ⟨ℓ, r, ⟨h, rfl⟩, rfl⟩⟩

/-- Sum of right-degrees equals the number of edges. -/
theorem sum_rightDegree_eq_card {L R : Type*} [DecidableEq R]
    {Lset : Finset L} {Rset : Finset R} {E : Finset (L × R)} (hE : E ⊆ Lset ×ˢ Rset) :
    ∑ r ∈ Rset, rightDegree E r = #E := by
  classical
  simp only [rightDegree]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨ℓ, r⟩
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨r', _, he, hr⟩ => he,
      fun he => ⟨r, (mem_product.mp (hE he)).2, he, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

/-- Double-counting identity for ordered distinct pairs of left vertices:
`∑_{ℓ ≠ ℓ' ∈ Lset} |N(ℓ) ∩ N(ℓ')| = ∑_{r ∈ Rset} deg(r) * (deg(r) - 1)`. -/
theorem sum_common_neighbors_eq_sum_deg_mul_pred {L R : Type*} [DecidableEq L] [DecidableEq R]
    {Lset : Finset L} {Rset : Finset R} {E : Finset (L × R)} (hE : E ⊆ Lset ×ˢ Rset) :
    ∑ p ∈ Lset.offDiag, #(rightNeighbors E p.1 ∩ rightNeighbors E p.2) =
      ∑ r ∈ Rset, rightDegree E r * (rightDegree E r - 1) := by
  have hcard : ∀ p ∈ Lset.offDiag,
      #(rightNeighbors E p.1 ∩ rightNeighbors E p.2) =
        ∑ r ∈ Rset, if (p.1, r) ∈ E ∧ (p.2, r) ∈ E then 1 else 0 := by
    intro p _
    rw [← Finset.card_filter]
    congr 1
    ext r
    simp only [mem_inter, mem_rightNeighbors_iff, mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(mem_product.mp (hE h1)).2, h1, h2⟩, fun ⟨_, h⟩ => h⟩
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  let N_r : Finset L := (E.filter fun e => e.2 = r).image Prod.fst
  have hNcard : #N_r = rightDegree E r := by
    rw [rightDegree]
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hfst => ?_
    exact Prod.ext hfst ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm)
  have hmemN : ∀ ℓ, ℓ ∈ N_r ↔ (ℓ, r) ∈ E := fun ℓ => by
    simp only [N_r, mem_image, mem_filter, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨hab, hb⟩, ha⟩ => by subst ha hb; exact hab,
      fun h => ⟨ℓ, r, ⟨h, rfl⟩, rfl⟩⟩
  have hsub : N_r ⊆ Lset := fun ℓ hℓ => (mem_product.mp (hE ((hmemN ℓ).mp hℓ))).1
  have hfilt : Lset.offDiag.filter (fun p => (p.1, r) ∈ E ∧ (p.2, r) ∈ E) = N_r.offDiag := by
    ext ⟨ℓ₁, ℓ₂⟩
    simp only [mem_filter, mem_offDiag, hmemN]
    exact ⟨fun ⟨⟨_, _, hne⟩, h1, h2⟩ => ⟨h1, h2, hne⟩,
      fun ⟨h1, h2, hne⟩ => ⟨⟨hsub ((hmemN ℓ₁).mpr h1), hsub ((hmemN ℓ₂).mpr h2), hne⟩, h1, h2⟩⟩
  rw [← Finset.card_filter, hfilt, Finset.offDiag_card, hNcard]
  rcases Nat.eq_zero_or_pos (rightDegree E r) with h0 | hpos
  · simp [h0]
  · rw [Nat.mul_sub_left_distrib, mul_one]

/-- Cauchy–Schwarz lower bound on `∑_{r ∈ Rset} deg(r) (deg(r) - 1)` in `ℝ`:
`|R| * ∑_{r ∈ Rset} deg(r) (deg(r) - 1) ≥ |E| * (|E| - |R|)`. -/
theorem mul_sum_deg_mul_pred_ge {L R : Type*} [DecidableEq R]
    {Lset : Finset L} {Rset : Finset R} {E : Finset (L × R)} (hE : E ⊆ Lset ×ˢ Rset) :
    (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) ≤
      (#Rset : ℝ) * ∑ r ∈ Rset, ((rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1)) := by
  have hsum : (∑ r ∈ Rset, (rightDegree E r : ℝ)) = (#E : ℝ) := by
    exact_mod_cast sum_rightDegree_eq_card hE
  have hcs : (#E : ℝ) ^ 2 ≤ (#Rset : ℝ) * ∑ r ∈ Rset, (rightDegree E r : ℝ) ^ 2 := by
    rw [← hsum]
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Rset (fun _ => (1 : ℝ)) (fun r => (rightDegree E r : ℝ)))
  have hsplit : ∑ r ∈ Rset, ((rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1)) =
      (∑ r ∈ Rset, (rightDegree E r : ℝ) ^ 2) - (#E : ℝ) := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit]
  nlinarith

/-- Cast version of `sum_common_neighbors_eq_sum_deg_mul_pred` in `ℝ`. -/
theorem sum_common_neighbors_real_eq {L R : Type*} [DecidableEq L] [DecidableEq R]
    {Lset : Finset L} {Rset : Finset R} {E : Finset (L × R)} (hE : E ⊆ Lset ×ˢ Rset) :
    (∑ p ∈ Lset.offDiag, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ)) =
      ∑ r ∈ Rset, (rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1) := by
  have hnat := sum_common_neighbors_eq_sum_deg_mul_pred hE
  have hcast : (∑ p ∈ Lset.offDiag, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ)) =
      ∑ r ∈ Rset, ((rightDegree E r * (rightDegree E r - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases Nat.eq_zero_or_pos (rightDegree E r) with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]

/-- **Bipartite common-neighborhood averaging**: In any bipartite graph `(Lset, Rset, E)` with
`|Lset| ≥ 2` and `|E| ≥ 2 √|Lset| · |Rset|`, the uniform average of `|N(ℓ) ∩ N(ℓ')|` over
distinct pairs `ℓ ≠ ℓ'` in `Lset` is at least `|Rset| / |Lset|`. -/
theorem bipartite_common_neighborhood_expect {L R : Type*} [DecidableEq L] [DecidableEq R]
    {Lset : Finset L} {Rset : Finset R} {E : Finset (L × R)} (hE : E ⊆ Lset ×ˢ Rset)
    (hL : 2 ≤ #Lset) (hsize : 2 * Real.sqrt (#Lset : ℝ) * (#Rset : ℝ) ≤ (#E : ℝ)) :
    (#Rset : ℝ) / (#Lset : ℝ) ≤
      (∑ p ∈ Lset.offDiag, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ)) /
        ((#Lset : ℝ) * ((#Lset : ℝ) - 1)) := by
  have hLpos : (0 : ℝ) < (#Lset : ℝ) := by exact_mod_cast (by omega : 0 < #Lset)
  have hLm1 : (0 : ℝ) < (#Lset : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (#Lset : ℝ) := by exact_mod_cast hL
    linarith
  rcases Nat.eq_zero_or_pos #Rset with hR0 | hRpos
  · rw [hR0, Nat.cast_zero, zero_div]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (mul_nonneg hLpos.le hLm1.le)
  · have hRpos' : (0 : ℝ) < (#Rset : ℝ) := by exact_mod_cast hRpos
    rw [sum_common_neighbors_real_eq hE]
    have hcs := mul_sum_deg_mul_pred_ge hE
    have hsqrt_sq : Real.sqrt (#Lset : ℝ) ^ 2 = (#Lset : ℝ) := Real.sq_sqrt hLpos.le
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (#Lset : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ #Lset))
    have hE_ge_R : (#Rset : ℝ) ≤ (#E : ℝ) := by nlinarith
    have hpoly : (#Lset : ℝ) - 1 ≤ (2 * Real.sqrt (#Lset : ℝ) - 1) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (#Lset : ℝ) - 1) ^ 2 := sq_nonneg _
      nlinarith
    have hquad : (2 * Real.sqrt (#Lset : ℝ) - 1) ^ 2 * (#Rset : ℝ) ^ 2 ≤
        (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) := by
      have h1 : (2 * Real.sqrt (#Lset : ℝ) - 1) * (#Rset : ℝ) ≤ (#E : ℝ) - (#Rset : ℝ) := by
        linarith
      have h2 : (2 * Real.sqrt (#Lset : ℝ) - 1) * (#Rset : ℝ) ≤ (#E : ℝ) := by linarith
      have hnn : 0 ≤ (2 * Real.sqrt (#Lset : ℝ) - 1) * (#Rset : ℝ) := by nlinarith
      nlinarith
    have hsum_ge : (#Rset : ℝ) * ((#Lset : ℝ) - 1) ≤
        ∑ r ∈ Rset, (rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1) := by
      have hmul : (#Rset : ℝ) * ((#Rset : ℝ) * ((#Lset : ℝ) - 1)) ≤
          (#Rset : ℝ) * ∑ r ∈ Rset, (rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1) := by
        calc (#Rset : ℝ) * ((#Rset : ℝ) * ((#Lset : ℝ) - 1))
            = ((#Lset : ℝ) - 1) * (#Rset : ℝ) ^ 2 := by ring
          _ ≤ (2 * Real.sqrt (#Lset : ℝ) - 1) ^ 2 * (#Rset : ℝ) ^ 2 := by nlinarith
          _ ≤ (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) := hquad
          _ ≤ _ := hcs
      exact le_of_mul_le_mul_left hmul hRpos'
    rw [div_le_div_iff₀ hLpos (mul_pos hLpos hLm1)]
    nlinarith

/-- **Large slice intersection averaging**: For `A ⊆ X × Z` with `|Z| ≥ 2` and
`|A| ≥ 2 |X| √|Z|`, the expected intersection size `𝔼_{z ≠ z' ∈ Z} |A_z ∩ A_{z'}|` is at least
`|X| / |Z|`. -/
theorem large_intersection_expect {X Z : Type*} [Fintype X] [DecidableEq X] [DecidableEq Z]
    {Zset : Finset Z} {A : Finset (X × Z)} (hA : A ⊆ Finset.univ ×ˢ Zset) (hZ : 2 ≤ #Zset)
    (hsize : 2 * (Fintype.card X : ℝ) * Real.sqrt (#Zset : ℝ) ≤ (#A : ℝ)) :
    (Fintype.card X : ℝ) / (#Zset : ℝ) ≤
      (∑ p ∈ Zset.offDiag,
        (#(Finset.univ.filter fun x : X => (x, p.1) ∈ A ∧ (x, p.2) ∈ A) : ℝ)) /
        ((#Zset : ℝ) * ((#Zset : ℝ) - 1)) := by
  let E : Finset (Z × X) := A.image Prod.swap
  have hEsub : E ⊆ Zset ×ˢ (Finset.univ : Finset X) := by
    intro e he
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hA hxz)).2, Finset.mem_univ x⟩
  have hEcard : #E = #A := Finset.card_image_of_injective A Prod.swap_injective
  have hEsize : 2 * Real.sqrt (#Zset : ℝ) * (#(Finset.univ : Finset X) : ℝ) ≤ (#E : ℝ) := by
    rw [hEcard, Finset.card_univ]
    linarith
  have hmain := bipartite_common_neighborhood_expect hEsub hZ hEsize
  rw [Finset.card_univ] at hmain
  refine hmain.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  ext x
  simp only [mem_inter, mem_rightNeighbors_iff, mem_filter, mem_univ, true_and, E, mem_image,
    Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b, hab, rfl, rfl⟩, ⟨c, d, hcd, rfl, rfl⟩⟩
    exact ⟨hab, hcd⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, p.1, h1, rfl, rfl⟩, ⟨x, p.2, h2, rfl, rfl⟩⟩

/-- Existence of a pair with large common slice: under the same hypotheses, there exist
distinct `z₀, z₁ ∈ Zset` whose common slice in `A` has size at least `|X| / |Zset|`. -/
theorem exists_large_intersection {X Z : Type*} [Fintype X] [DecidableEq X] [DecidableEq Z]
    {Zset : Finset Z} {A : Finset (X × Z)} (hA : A ⊆ Finset.univ ×ˢ Zset) (hZ : 2 ≤ #Zset)
    (hsize : 2 * (Fintype.card X : ℝ) * Real.sqrt (#Zset : ℝ) ≤ (#A : ℝ)) :
    ∃ z₀ ∈ Zset, ∃ z₁ ∈ Zset, z₀ ≠ z₁ ∧
      (Fintype.card X : ℝ) / (#Zset : ℝ) ≤
        (#(Finset.univ.filter fun x : X => (x, z₀) ∈ A ∧ (x, z₁) ∈ A) : ℝ) := by
  have hexp := large_intersection_expect hA hZ hsize
  have hcard_off : #(Zset.offDiag) = #Zset * (#Zset - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcard_off_pos : 0 < #(Zset.offDiag) := by
    rw [hcard_off]
    exact Nat.mul_pos (by omega) (by omega)
  have hcard_off_real : (#(Zset.offDiag) : ℝ) = (#Zset : ℝ) * ((#Zset : ℝ) - 1) := by
    rw [hcard_off, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #Zset), Nat.cast_one]
  by_contra hnone
  push Not at hnone
  have hlt : ∑ p ∈ Zset.offDiag,
      (#(Finset.univ.filter fun x : X => (x, p.1) ∈ A ∧ (x, p.2) ∈ A) : ℝ) <
      ∑ _p ∈ Zset.offDiag, ((Fintype.card X : ℝ) / (#Zset : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcard_off_pos) fun p hp => ?_
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
    exact hnone p.1 h1 p.2 h2 hne
  rw [Finset.sum_const, nsmul_eq_mul, hcard_off_real] at hlt
  have hden_pos : (0 : ℝ) < (#Zset : ℝ) * ((#Zset : ℝ) - 1) := by
    rw [← hcard_off_real]
    exact_mod_cast hcard_off_pos
  have hdiv : (∑ p ∈ Zset.offDiag,
      (#(Finset.univ.filter fun x : X => (x, p.1) ∈ A ∧ (x, p.2) ∈ A) : ℝ)) /
      ((#Zset : ℝ) * ((#Zset : ℝ) - 1)) < (Fintype.card X : ℝ) / (#Zset : ℝ) := by
    rwa [div_lt_iff₀ hden_pos, mul_comm]
  linarith

/-! ## Hamming-distance common-neighborhood lemma -/

/-- Hamming distance between two `n`-bit strings. -/
def hammingDist {n : ℕ} (x y : BitString n) : ℕ :=
  #(Finset.univ.filter fun i : Fin n => x i ≠ y i)

/-- Explicit cardinality characterization of `hammingDist`. -/
theorem hammingDist_eq_card_filter {n : ℕ} (x y : BitString n) :
    hammingDist x y = #(Finset.univ.filter fun i : Fin n => x i ≠ y i) := by rfl

/-- Exact count of `n`-bit strings at Hamming distance `i` from a fixed string `x`: `n.choose i`. -/
theorem card_hammingDist_eq {n : ℕ} (x : BitString n) (i : ℕ) :
    #(Finset.univ.filter fun y : BitString n => hammingDist x y = i) = n.choose i := by
  let φ : BitString n ≃ Finset (Fin n) :=
    { toFun := fun y => Finset.univ.filter fun j => x j ≠ y j
      invFun := fun S j => if j ∈ S then !x j else x j
      left_inv := fun y => funext fun j => by
        simp only [mem_filter, mem_univ, true_and]
        cases hx : x j <;> cases hy : y j <;> simp
      right_inv := fun S => by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with h
        · simp [h]
        · simp [h] }
  have hbij : #(Finset.univ.filter fun y : BitString n => hammingDist x y = i) =
      #(Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    refine Finset.card_nbij' (fun y => φ y) (fun S => φ.symm S)
      (fun y hy => ?_) (fun S hS => ?_) (fun y _ => φ.symm_apply_apply y)
      (fun S _ => φ.apply_symm_apply S)
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change #(φ (φ.symm S)) = i
      rw [φ.apply_symm_apply]
      exact (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Elementary Chernoff tail bound for the Hamming ball of radius `n / 10`:
`2 ^ (-n) * ∑_{10 i ≤ n} C(n, i) ≤ 2 ^ (-n / 2)` for every `n : ℕ`. -/
theorem hamming_ball_tail_le (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ)) *
      (∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  -- Use `t = 1/9`: `(∑_{10 i ≤ n} C(n,i)) ^ 10 ≤ (10 ^ 10 / 9 ^ 9) ^ n ≤ 2 ^ (5 n)`.
  have hsum_nonneg : 0 ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
      (n.choose i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hbound10 : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
      (n.choose i : ℝ)) ^ 10 ≤ ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) ^ n := by
    have hstep : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
        (n.choose i : ℝ) ≤ (9 : ℝ) ^ ((n : ℝ) / 10) *
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
            (n.choose i : ℝ) * (9 : ℝ) ^ (-(i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi10 : 10 * i ≤ n := (Finset.mem_filter.mp hi).2
      have hge : (i : ℝ) ≤ (n : ℝ) / 10 := by
        have : (10 : ℝ) * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi10
        linarith
      have h1 : (1 : ℝ) ≤ (9 : ℝ) ^ ((n : ℝ) / 10) * (9 : ℝ) ^ (-(i : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose i)]
    have hbinom : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
        (n.choose i : ℝ) * (9 : ℝ) ^ (-(i : ℝ)) ≤ ((10 : ℝ) / 9) ^ n := by
      calc ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
            (n.choose i : ℝ) * (9 : ℝ) ^ (-(i : ℝ))
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (9 : ℝ) ^ (-(i : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
              positivity
        _ = ∑ i ∈ Finset.range (n + 1), ((1 / 9 : ℝ) ^ i * (1 : ℝ) ^ (n - i) * n.choose i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [one_pow, mul_one, mul_comm, Real.rpow_neg (by norm_num), Real.rpow_natCast,
              one_div, inv_pow]
        _ = (1 / 9 + 1 : ℝ) ^ n := (add_pow (1 / 9 : ℝ) 1 n).symm
        _ = ((10 : ℝ) / 9) ^ n := by norm_num
    have hle : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ) ≤
        (9 : ℝ) ^ ((n : ℝ) / 10) * ((10 : ℝ) / 9) ^ n :=
      hstep.trans (mul_le_mul_of_nonneg_left hbinom (by positivity))
    calc (∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ)) ^ 10
        ≤ ((9 : ℝ) ^ ((n : ℝ) / 10) * ((10 : ℝ) / 9) ^ n) ^ 10 :=
          pow_le_pow_left₀ hsum_nonneg hle 10
      _ = ((9 : ℝ) ^ ((n : ℝ) / 10)) ^ 10 * (((10 : ℝ) / 9) ^ n) ^ 10 := mul_pow _ _ 10
      _ = (9 : ℝ) ^ n * ((10 : ℝ) / 9) ^ (10 * n) := by
          congr 1
          · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
            have h10 : ((n : ℝ) / 10) * (10 : ℕ) = (n : ℝ) := by push_cast; ring
            rw [h10, Real.rpow_natCast]
          · rw [← pow_mul, mul_comm]
      _ = ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) ^ n := by
          rw [div_pow, div_pow, pow_mul, pow_mul]
          have h9 : (9 : ℝ) ^ 10 = (9 : ℝ) * (9 : ℝ) ^ 9 := by norm_num
          have h9n : ((9 : ℝ) ^ 9) ^ n ≠ 0 := by positivity
          rw [h9, mul_pow]
          field_simp
  have hratio : (10 : ℝ) ^ 10 / (9 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 5 := by norm_num
  have hpow5 : (∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
      (n.choose i : ℝ)) ^ 10 ≤ ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 10 := by
    calc (∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ)) ^ 10
        ≤ ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) ^ n := hbound10
      _ ≤ ((2 : ℝ) ^ 5) ^ n := pow_le_pow_left₀ (by positivity) hratio n
      _ = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 10 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)), ← Real.rpow_mul (by norm_num),
            ← pow_mul, ← Real.rpow_natCast (2 : ℝ)]
          congr 1
          push_cast
          ring
  have hsum_le : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 10 ≠ 0)
    linarith
  calc (2 : ℝ) ^ (-(n : ℝ)) *
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ)
      ≤ (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

/-- Count of distinct pairs `(ℓ, ℓ')` in `BitString n` with `d_H(ℓ, ℓ') < 0.1 n` is at most
`2 ^ n * (2 ^ n - 1) * 2 ^ (-n / 2)` for `n ≥ 10`. -/
private theorem card_close_offDiag_le (n : ℕ) (hn : 1 ≤ n) :
    (#((Finset.univ : Finset (BitString n)).offDiag.filter
        fun p => (hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10) : ℝ) ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have h2n_ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega : n ≠ 0) 2
    exact_mod_cast this
  -- For each fixed `ℓ`, count `ℓ' ≠ ℓ` with `hammingDist ℓ ℓ' < n / 10`.
  have hfiber : ∀ ℓ : BitString n,
      (#((Finset.univ : Finset (BitString n)).filter
          fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) : ℝ) ≤
        ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    intro ℓ
    set S : ℕ := #(Finset.univ.filter fun ℓ' : BitString n =>
      (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10)
    have hS_pos : 1 ≤ S := by
      refine Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hd0 : hammingDist ℓ ℓ = 0 := by simp [hammingDist]
      rw [hd0, Nat.cast_zero]
      exact div_pos (by exact_mod_cast hn) (by norm_num)
    have hS_le : S ≤ 2 ^ n := by
      calc S ≤ #(Finset.univ : Finset (BitString n)) := Finset.card_filter_le _ _
        _ = 2 ^ n := by simp
    have hcard_ne : #((Finset.univ : Finset (BitString n)).filter
        fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) = S - 1 := by
      have herase : ((Finset.univ : Finset (BitString n)).filter
          fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) =
          (Finset.univ.filter fun ℓ' : BitString n =>
            (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10).erase ℓ := by
        ext ℓ'
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_comm]
      rw [herase, Finset.card_erase_of_mem]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hd0 : hammingDist ℓ ℓ = 0 := by simp [hammingDist]
      rw [hd0, Nat.cast_zero]
      exact div_pos (by exact_mod_cast hn) (by norm_num)
    have hS_sum : (S : ℝ) ≤
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), (n.choose i : ℝ) := by
      have hsub : (Finset.univ.filter fun ℓ' : BitString n =>
          (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) ⊆
          ((Finset.range (n + 1)).filter (fun i => 10 * i ≤ n)).biUnion
            (fun i => Finset.univ.filter fun ℓ' : BitString n => hammingDist ℓ ℓ' = i) := by
        intro ℓ' hℓ'
        have hlt : (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10 := (Finset.mem_filter.mp hℓ').2
        have hd_le : hammingDist ℓ ℓ' ≤ n := by
          calc hammingDist ℓ ℓ' ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_filter_le _ _
            _ = n := by simp
        have h10 : 10 * hammingDist ℓ ℓ' ≤ n := by
          have : (10 * hammingDist ℓ ℓ' : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this.le
        exact Finset.mem_biUnion.mpr ⟨hammingDist ℓ ℓ',
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le), h10⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hcard_le :
          S ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), n.choose i := by
        calc S ≤ #(((Finset.range (n + 1)).filter (fun i => 10 * i ≤ n)).biUnion
              fun i => Finset.univ.filter fun ℓ' : BitString n => hammingDist ℓ ℓ' = i) :=
              Finset.card_le_card hsub
          _ ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n),
              #(Finset.univ.filter fun ℓ' : BitString n => hammingDist ℓ ℓ' = i) :=
              Finset.card_biUnion_le
          _ = ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 10 * i ≤ n), n.choose i :=
              Finset.sum_congr rfl fun i _ => card_hammingDist_eq ℓ i
      exact_mod_cast hcard_le
    have hfrac : ((S : ℝ) - 1) / ((2 : ℝ) ^ n - 1) ≤ (S : ℝ) / (2 : ℝ) ^ n := by
      have h2m1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_le_div_iff₀ h2m1 h2pos]
      have hS_le' : (S : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hS_le
      nlinarith
    have hS_tail : (S : ℝ) / (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
      have hdiv_eq : (S : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) * (S : ℝ) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div]
      rw [hdiv_eq]
      exact (mul_le_mul_of_nonneg_left hS_sum (by positivity)).trans (hamming_ball_tail_le n)
    rw [hcard_ne, Nat.cast_sub hS_pos, Nat.cast_one]
    have h2m1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
    exact ((div_le_iff₀ h2m1).mp (hfrac.trans hS_tail)).trans_eq (mul_comm _ _)
  have hsum_eq : (#((Finset.univ : Finset (BitString n)).offDiag.filter
      fun p => (hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10) : ℝ) =
      ∑ ℓ : BitString n, (#((Finset.univ : Finset (BitString n)).filter
        fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) : ℝ) := by
    have hnat : #((Finset.univ : Finset (BitString n)).offDiag.filter
        fun p => (hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10) =
        ∑ ℓ : BitString n, #((Finset.univ : Finset (BitString n)).filter
          fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_nbij' Prod.snd (fun ℓ' => (ℓ, ℓ'))
        (fun p hp => ?_) (fun ℓ' hℓ' => ?_) (fun p hp => ?_) (fun _ _ => rfl)
      · obtain ⟨hp1, hfst⟩ := Finset.mem_filter.mp hp
        obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp1
        obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hoff
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst ▸ hne, hfst ▸ hlt⟩
      · obtain ⟨_, hne, hlt⟩ := Finset.mem_filter.mp hℓ'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩, hlt⟩, rfl⟩
      · exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
    exact_mod_cast hnat
  rw [hsum_eq]
  calc ∑ ℓ : BitString n, (#((Finset.univ : Finset (BitString n)).filter
        fun ℓ' => ℓ ≠ ℓ' ∧ (hammingDist ℓ ℓ' : ℝ) < (n : ℝ) / 10) : ℝ)
      ≤ ∑ _ℓ : BitString n, (((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2)) :=
        Finset.sum_le_sum fun ℓ _ => hfiber ℓ
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_assoc]

/-- **Hamming-far common neighborhood**: Let `G = ({0,1}^n, Rset, E)` be a bipartite graph with
`|E| ≥ 2^n · |Rset| · 2^{-δ n}` for some `δ < 1/10`. Then for any `n ≥ 1`, there exist distinct
`ℓ, ℓ' ∈ {0,1}^n` with Hamming distance `d_H(ℓ, ℓ') ≥ n / 10` and
`|N(ℓ) ∩ N(ℓ')| ≥ |Rset| · 2^{-2 δ n - 2}`. -/
theorem exists_hamming_far_common_neighborhood {R : Type*} [DecidableEq R]
    {n : ℕ} (hn : 1 ≤ n) {Rset : Finset R} {E : Finset (BitString n × R)}
    (hE : E ⊆ Finset.univ ×ˢ Rset) {δ : ℝ} (hδ : δ < 1 / 10)
    (hsize : (2 : ℝ) ^ n * (#Rset : ℝ) * (2 : ℝ) ^ (-(δ * (n : ℝ))) ≤ (#E : ℝ)) :
    ∃ ℓ ℓ' : BitString n, ℓ ≠ ℓ' ∧ (n : ℝ) / 10 ≤ (hammingDist ℓ ℓ' : ℝ) ∧
      (#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) ≤
        (#(rightNeighbors E ℓ ∩ rightNeighbors E ℓ') : ℝ) := by
  rcases Nat.eq_zero_or_pos #Rset with hR0 | hRpos
  · refine ⟨fun _ => false, fun _ => true, ?_, ?_, ?_⟩
    · intro h
      exact Bool.false_ne_true (congrFun h ⟨0, hn⟩)
    · have hd : hammingDist (fun _ : Fin n => false) (fun _ : Fin n => true) = n := by
        simp [hammingDist]
      rw [hd]
      have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · simp [hR0]
  have hRpos' : (0 : ℝ) < (#Rset : ℝ) := by exact_mod_cast hRpos
  have hLcard : #(Finset.univ : Finset (BitString n)) = 2 ^ n := by
    rw [Finset.card_univ, BitString.card]
  have h2n_ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega : n ≠ 0) 2
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) := by nlinarith
  -- Step 1: lower bound the total sum of common neighborhoods over `offDiag`.
  have htotal : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) *
      ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1)) ≤
      ∑ p ∈ (Finset.univ : Finset (BitString n)).offDiag,
        (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) := by
    rw [sum_common_neighbors_real_eq hE]
    have hcs := mul_sum_deg_mul_pred_ge hE
    have hE_ge_R : (#Rset : ℝ) ≤ (#E : ℝ) := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith)
      have hprod : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) =
          (2 : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      nlinarith
    -- Compare `(E * (E - R)) / R` against `2^n (2^n - 1) * R * 2^(-2δn - 1)`.
    have hkey : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) ^ 2 *
        (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) ≤ (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) := by
      have hE_lb : (#Rset : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) ≤ (#E : ℝ) := by
        linarith
      have hfactor : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) ≤
          ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) *
            ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) - 1) := by
        rcases eq_or_lt_of_le hn with rfl | hn2
        · -- `n = 1`: `2 * 1 * 2^(-2δ - 1) ≤ (2 * 2^(-δ)) * (2 * 2^(-δ) - 1)` since `2^δ ≤ 3/2`.
          have h2δ : (2 : ℝ) ^ δ ≤ 3 / 2 := by
            have hle : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
              nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
            exact hle.trans hsqrt
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * δ)) := by positivity
          have hr1 : (2 : ℝ) ^ (-(2 * δ * (1 : ℕ)) - 1) = (2 : ℝ) ^ (-(2 * δ)) / 2 := by
            rw [Nat.cast_one, mul_one, sub_eq_add_neg, Real.rpow_add (by norm_num),
              Real.rpow_neg_one, div_eq_mul_inv]
          have hr2 : (2 : ℝ) ^ (-(δ * (1 : ℕ))) * (2 : ℝ) ^ (-(δ * (1 : ℕ))) =
              (2 : ℝ) ^ (-(2 * δ)) := by
            rw [Nat.cast_one, mul_one, ← Real.rpow_add (by norm_num)]
            congr 1; ring
          have hr3 : (2 : ℝ) ^ (-(δ * (1 : ℕ))) = (2 : ℝ) ^ (-(2 * δ)) * (2 : ℝ) ^ δ := by
            rw [Nat.cast_one, mul_one, ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [pow_one, hr1]
          have hmul_eq : 2 * (2 : ℝ) ^ (-(δ * (1 : ℕ))) * (2 * (2 : ℝ) ^ (-(δ * (1 : ℕ))) - 1) =
              4 * (2 : ℝ) ^ (-(2 * δ)) - 2 * (2 : ℝ) ^ (-(2 * δ)) * (2 : ℝ) ^ δ := by
            linear_combination 4 * hr2 - 2 * hr3
          rw [hmul_eq]
          nlinarith
        · -- `n ≥ 2`: `(1 - δ) n ≥ 1`, so `2^(-(1-δ)n) ≤ 1/2`.
          have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h1mδ : (1 : ℝ) ≤ (1 - δ) * (n : ℝ) := by nlinarith
          have hhalf : (2 : ℝ) ^ (-((1 - δ) * (n : ℝ))) ≤ 1 / 2 := by
            calc (2 : ℝ) ^ (-((1 - δ) * (n : ℝ)))
                ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
          have hexp1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) *
              ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) - 1) =
              ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) *
                (1 - (2 : ℝ) ^ (-((1 - δ) * (n : ℝ)))) := by
            have ha : (2 : ℝ) ^ (-(δ * (n : ℝ))) * (2 : ℝ) ^ (-(δ * (n : ℝ))) =
                (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            have hb : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) *
                (2 : ℝ) ^ (-((1 - δ) * (n : ℝ))) = 1 := by
              rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num)]
              have hz : (n : ℝ) + -(δ * (n : ℝ)) + -((1 - δ) * (n : ℝ)) = 0 := by ring
              rw [hz, Real.rpow_zero]
            have hterm2 : ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) *
                (2 : ℝ) ^ (-((1 - δ) * (n : ℝ))) =
                (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) := by
              rw [← ha]
              calc ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ (-(δ * (n : ℝ))) * (2 : ℝ) ^ (-(δ * (n : ℝ)))) *
                    (2 : ℝ) ^ (-((1 - δ) * (n : ℝ)))
                  = ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) *
                      ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) *
                        (2 : ℝ) ^ (-((1 - δ) * (n : ℝ)))) := by ring
                _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) * 1 := by rw [hb]
                _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) := mul_one _
            linear_combination ((2 : ℝ) ^ n) ^ 2 * ha + hterm2
          have hexp2 : (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) =
              (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) * (1 / 2) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, one_div]
          rw [hexp1, hexp2]
          have hsq_le : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) ≤ ((2 : ℝ) ^ n) ^ 2 := by nlinarith
          have hnn1 : 0 ≤ (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) := by positivity
          have hhalf' : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-((1 - δ) * (n : ℝ))) := by linarith
          calc (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ (-(2 * δ * (n : ℝ))) * (1 / 2))
              = ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) * (1 / 2) := by
                ring
            _ ≤ ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) *
                  (1 - (2 : ℝ) ^ (-((1 - δ) * (n : ℝ)))) := by
                have h1 : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) ≤
                    ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right hsq_le hnn1
                exact mul_le_mul h1 hhalf' (by norm_num) (by positivity)
      calc (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1)
          = ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1)) *
              (#Rset : ℝ) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) *
              ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) - 1)) * (#Rset : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
        _ = ((#Rset : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))))) *
              ((#Rset : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) - (#Rset : ℝ)) := by ring
        _ ≤ (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) := by
            have hnn_sub : 0 ≤ (#Rset : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ)))) -
                (#Rset : ℝ) := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(δ * (n : ℝ))) := by
                rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
                exact Real.one_le_rpow (by norm_num) (by
                  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                  nlinarith)
              nlinarith
            nlinarith
    have hmul : (#Rset : ℝ) *
        ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1))) ≤
        (#Rset : ℝ) * ∑ r ∈ Rset, (rightDegree E r : ℝ) * ((rightDegree E r : ℝ) - 1) := by
      calc (#Rset : ℝ) *
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1)))
          = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) ^ 2 *
              (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) := by ring
        _ ≤ (#E : ℝ) * ((#E : ℝ) - (#Rset : ℝ)) := hkey
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_left hmul hRpos'
  -- Step 2: split `offDiag` into close (`< n / 10`) and far (`≥ n / 10`) pairs.
  set U := (Finset.univ : Finset (BitString n)).offDiag
  set Uclose := U.filter fun p => (hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10
  set Ufar := U.filter fun p => ¬((hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10)
  have hsplit : ∑ p ∈ U, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) =
      (∑ p ∈ Uclose, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ)) +
        ∑ p ∈ Ufar, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) := by
    simpa [Uclose, Ufar] using (Finset.sum_filter_add_sum_filter_not U
      (fun p => (hammingDist p.1 p.2 : ℝ) < (n : ℝ) / 10)
      (fun p => (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ))).symm
  -- Step 3: upper bound the close-pair contribution.
  have hclose : ∑ p ∈ Uclose, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) := by
    by_cases hn10 : n < 10
    · -- For `n < 10`, every distinct pair has `hammingDist ≥ 1 > n / 10`, so `Uclose = ∅`!
      have hempty : Uclose = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hoff
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        have hd1 : 1 ≤ hammingDist p.1 p.2 :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        have hd1' : (1 : ℝ) ≤ (hammingDist p.1 p.2 : ℝ) := by exact_mod_cast hd1
        have hn10' : (n : ℝ) < 10 := by exact_mod_cast hn10
        linarith
      rw [hempty, Finset.sum_empty]
      positivity
    · -- For `n ≥ 10`, `(1/2 - 2δ) n ≥ 3 ≥ 2`, so `2^(-n/2) ≤ 2^(-2δn - 2)`.
      have hterm : ∀ p ∈ Uclose,
          (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) ≤ (#Rset : ℝ) := by
        intro p _
        have hsub : rightNeighbors E p.1 ∩ rightNeighbors E p.2 ⊆ Rset := fun r hr =>
          (Finset.mem_product.mp (hE (mem_rightNeighbors_iff.mp (Finset.mem_inter.mp hr).1))).2
        exact_mod_cast Finset.card_le_card hsub
      have hn10' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10 ≤ n by omega)
      have hexp : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      calc ∑ p ∈ Uclose, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ)
          ≤ ∑ _p ∈ Uclose, (#Rset : ℝ) := Finset.sum_le_sum hterm
        _ = (#Uclose : ℝ) * (#Rset : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * (#Rset : ℝ) :=
            mul_le_mul_of_nonneg_right (card_close_offDiag_le n hn) hRpos'.le
        _ ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) *
              (#Rset : ℝ) := by
            have h1 : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(n : ℝ) / 2) ≤
                (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) :=
              mul_le_mul_of_nonneg_left hexp hden_pos.le
            exact mul_le_mul_of_nonneg_right h1 hRpos'.le
        _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) *
              (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) := by ring
  -- Step 4: deduce the far-pair sum lower bound and apply averaging over `Ufar ⊆ U`.
  have hhalf_sub : (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) - (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) =
      (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) := by
    have h : (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1) =
        2 * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    linarith
  have hfar : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) *
      ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) ≤
      ∑ p ∈ Ufar, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) := by
    have hdiff : (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) *
        ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 1)) -
        (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) *
          (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2) =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) *
          ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) := by
      linear_combination (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * (#Rset : ℝ) * hhalf_sub
    linarith
  have hUcard : (#U : ℝ) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) := by
    have hnat : #U = 2 ^ n * (2 ^ n - 1) := by
      rw [Finset.offDiag_card, hLcard, Nat.mul_sub_left_distrib, mul_one]
    rw [hnat, Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  have hUfar_le : (#Ufar : ℝ) ≤ (#U : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hfar_pos : 0 < ∑ p ∈ Ufar, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) := by
    have : 0 < (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) *
        ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) := by positivity
    linarith
  have hUfar_nonempty : Ufar.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hfar_pos
  by_contra hnone
  push Not at hnone
  have hlt : ∑ p ∈ Ufar, (#(rightNeighbors E p.1 ∩ rightNeighbors E p.2) : ℝ) <
      ∑ _p ∈ Ufar, ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) := by
    refine Finset.sum_lt_sum_of_nonempty hUfar_nonempty fun p hp => ?_
    obtain ⟨hoff, hge⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hoff
    exact hnone p.1 p.2 hne (not_lt.mp hge)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hle_rhs : (#Ufar : ℝ) * ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((#Rset : ℝ) * (2 : ℝ) ^ (-(2 * δ * (n : ℝ)) - 2)) := by
    rw [← hUcard]
    exact mul_le_mul_of_nonneg_right hUfar_le (by positivity)
  linarith


end CslibFrontier.Combinatorics
