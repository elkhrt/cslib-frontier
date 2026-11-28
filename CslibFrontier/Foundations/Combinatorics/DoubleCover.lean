module

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Covering and Double-Covering Bounds for Dense Set Systems

Greedy single-cover and two-stage double-cover existence theorems for dense finite families of
subsets of a finite ground universe.

Given a finite universe `U` of cardinality at most `n`, a density parameter `0 < ν < 1`, and a
family `S : Fin t → Finset α` of subsets of `U` each having cardinality at least `ν * n`:

* `CslibFrontier.Combinatorics.exists_basic_cover` produces a hitting family `H : Finset (Fin t)`
  of cardinality at most `2 / ν` whose union meets every `S i` in at least `ν * n / 2` elements,
  so every `S i` intersects some `S j` (`j ∈ H`) in at least `ν ^ 2 * n / 4` elements.
* `CslibFrontier.Combinatorics.exists_double_cover` produces a primary family `H : Finset (Fin t)`
  of cardinality at most `2 / ν` together with disjoint secondary families
  `H_sub : Fin t → Finset (Fin t)` of cardinality at most `8 / ν` each (`i ∈ H`) such that every
  remaining index `k ∉ H ∪ H.biUnion H_sub` admits `i ∈ H` and `j ∈ H_sub i` with triple
  intersection cardinality at least `ν ^ 3 * n / 64`. The proof uses a finite product blow-up
  `U × Fin N` to avoid any integrality assumption on `ν * n`.
-/

public section

namespace CslibFrontier.Combinatorics

section BasicCover

private lemma greedy_cover_aux {α : Type*} [DecidableEq α] {t n : ℕ} {ν : ℝ}
    (hν0 : 0 < ν) (hn : 0 < n) (S : Fin t → Finset α)
    (hS : ∀ i, ν * (n : ℝ) ≤ ((S i).card : ℝ)) :
    ∀ k : ℕ, ∃ H : Finset (Fin t),
      H.card ≤ k ∧
      (H.card : ℝ) * (ν * (n : ℝ) / 2) ≤ ((H.biUnion S).card : ℝ) ∧
      (k ≤ H.card ∨ ∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨∅, le_rfl, ?_, Or.inl le_rfl⟩
    simp
  | succ k ih =>
    rcases ih with ⟨H, hHk, hHunion, hstop⟩
    by_cases hall : ∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ)
    · exact ⟨H, Nat.le_succ_of_le hHk, hHunion, Or.inr hall⟩
    · push Not at hall
      rcases hall with ⟨i, hi⟩
      have hi_notMem : i ∉ H := by
        intro hiH
        have hsub : S i ⊆ H.biUnion S := Finset.subset_biUnion_of_mem S hiH
        have heq : S i ∩ H.biUnion S = S i := Finset.inter_eq_left.mpr hsub
        rw [heq] at hi
        have hpos : 0 < ν * (n : ℝ) := by positivity
        linarith [hS i]
      let H' : Finset (Fin t) := insert i H
      have hcard' : H'.card = H.card + 1 := Finset.card_insert_of_notMem hi_notMem
      have hbi : H'.biUnion S = H.biUnion S ∪ (S i \ H.biUnion S) := by
        ext x
        simp only [H', Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨j, rfl | hj, hx⟩
          · by_cases hxH : ∃ j' ∈ H, x ∈ S j'
            · exact Or.inl hxH
            · exact Or.inr ⟨hx, hxH⟩
          · exact Or.inl ⟨j, hj, hx⟩
        · rintro (⟨j, hj, hx⟩ | ⟨hx, -⟩)
          · exact ⟨j, Or.inr hj, hx⟩
          · exact ⟨i, Or.inl rfl, hx⟩
      have hdisj : Disjoint (H.biUnion S) (S i \ H.biUnion S) :=
        Finset.disjoint_sdiff
      have hsdiff_card : (S i \ H.biUnion S).card + (S i ∩ H.biUnion S).card = (S i).card := by
        rw [Finset.card_sdiff_add_card_inter]
      have hsdiff_real : ν * (n : ℝ) / 2 ≤ ((S i \ H.biUnion S).card : ℝ) := by
        have hsum : ((S i \ H.biUnion S).card : ℝ) + ((S i ∩ H.biUnion S).card : ℝ) =
            ((S i).card : ℝ) := by exact_mod_cast hsdiff_card
        linarith [hS i]
      have hunion' : (H'.card : ℝ) * (ν * (n : ℝ) / 2) ≤ ((H'.biUnion S).card : ℝ) := by
        have hcard_bi : (H'.biUnion S).card =
            (H.biUnion S).card + (S i \ H.biUnion S).card := by
          rw [hbi, Finset.card_union_of_disjoint hdisj]
        have hcard_bi_r : ((H'.biUnion S).card : ℝ) =
            ((H.biUnion S).card : ℝ) + ((S i \ H.biUnion S).card : ℝ) := by
          exact_mod_cast hcard_bi
        have hH'_r : (H'.card : ℝ) = (H.card : ℝ) + 1 := by exact_mod_cast hcard'
        rw [hH'_r, hcard_bi_r]
        linarith
      rcases hstop with hkH | hall'
      · refine ⟨H', ?_, hunion', Or.inl ?_⟩
        · omega
        · omega
      · exact (False.elim (not_le_of_gt hi (hall' i)))

/-- Greedy covering bound for dense set families: given a finite universe `U` of cardinality at
most `n`, a parameter `0 < ν < 1`, and subsets `S : Fin t → Finset α` of `U` each of size at
least `ν * n`, there exists `H : Finset (Fin t)` of size at most `2 / ν` whose union intersects
every `S i` in at least `ν * n / 2` elements, and such that every `S i` meets some `S j`
(`j ∈ H`) in at least `ν ^ 2 * n / 4` elements. -/
theorem exists_basic_cover {α : Type*} [DecidableEq α] {t n : ℕ} {ν : ℝ}
    (U : Finset α) (hU : U.card ≤ n) (hν0 : 0 < ν) (hν1 : ν < 1)
    (S : Fin t → Finset α) (hSU : ∀ i, S i ⊆ U)
    (hS : ∀ i, ν * (n : ℝ) ≤ ((S i).card : ℝ)) :
    ∃ H : Finset (Fin t),
      (H.card : ℝ) ≤ 2 / ν ∧
      (∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ)) ∧
      (∀ i : Fin t, ∃ j ∈ H, ν ^ 2 * (n : ℝ) / 4 ≤ ((S i ∩ S j).card : ℝ)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨∅, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let i₀ : Fin t := ⟨0, ht⟩
    refine ⟨{i₀}, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      rw [le_div_iff₀ hν0]
      linarith
    · intro i
      simp
    · intro i
      refine ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩
      simp
  · rcases greedy_cover_aux hν0 hn S hS (t + 1) with ⟨H, -, hHunion, hstop⟩
    have hHle_t : H.card ≤ t := by
      simpa using Finset.card_le_univ H
    have hall : ∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ) := by
      rcases hstop with hge | hall
      · omega
      · exact hall
    have hbi_sub : H.biUnion S ⊆ U := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, -, hxj⟩
      exact hSU j hxj
    have hbi_le_n : ((H.biUnion S).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hbi_sub) hU
    have hHcard_le : (H.card : ℝ) ≤ 2 / ν := by
      have hmul : (H.card : ℝ) * (ν * (n : ℝ) / 2) ≤ (n : ℝ) := le_trans hHunion hbi_le_n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hν0]
      nlinarith
    refine ⟨H, hHcard_le, hall, fun i ↦ ?_⟩
    have hi_pos : (0 : ℝ) < ((S i ∩ H.biUnion S).card : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have : 0 < ν * (n : ℝ) / 2 := by positivity
      linarith [hall i]
    have hH_ne : H.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hi_pos
    have hcov_sub : S i ∩ H.biUnion S ⊆ H.biUnion (fun j ↦ S i ∩ S j) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxi, hxu⟩
      rcases Finset.mem_biUnion.mp hxu with ⟨j, hjH, hxj⟩
      exact Finset.mem_biUnion.mpr ⟨j, hjH, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
    have hsum_nat : (S i ∩ H.biUnion S).card ≤ ∑ j ∈ H, (S i ∩ S j).card :=
      le_trans (Finset.card_le_card hcov_sub) Finset.card_biUnion_le
    have hsum_real : ν * (n : ℝ) / 2 ≤ ∑ j ∈ H, ((S i ∩ S j).card : ℝ) := by
      calc
        ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ) := hall i
        _ ≤ ((∑ j ∈ H, (S i ∩ S j).card : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
        _ = ∑ j ∈ H, ((S i ∩ S j).card : ℝ) := by push_cast; rfl
    have havg : ∃ j ∈ H, (ν * (n : ℝ) / 2) / (H.card : ℝ) ≤ ((S i ∩ S j).card : ℝ) := by
      by_contra! hlt
      have hHpos_r : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_ne.card_pos
      have hsum_lt : ∑ j ∈ H, ((S i ∩ S j).card : ℝ) <
          ∑ _j ∈ H, (ν * (n : ℝ) / 2) / (H.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hH_ne (fun j hj ↦ hlt j hj)
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hHpos_r.ne'] at hsum_lt
      linarith
    rcases havg with ⟨j, hjH, hj_bound⟩
    refine ⟨j, hjH, ?_⟩
    have hHpos_r : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_ne.card_pos
    have hdiv_le : ν ^ 2 * (n : ℝ) / 4 ≤ (ν * (n : ℝ) / 2) / (H.card : ℝ) := by
      rw [le_div_iff₀ hHpos_r]
      have h1 : (H.card : ℝ) * ν ≤ 2 := (le_div_iff₀ hν0).mp hHcard_le
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact le_trans hdiv_le hj_bound

end BasicCover

section DoubleCover

private lemma card_subset_prod_fin_le {α : Type*} {N : ℕ}
    (A : Finset (α × Fin N)) (B : Finset α)
    (hsub : A ⊆ B ×ˢ (Finset.univ : Finset (Fin N))) :
    A.card ≤ B.card * N := by
  calc
    A.card ≤ (B ×ˢ (Finset.univ : Finset (Fin N))).card := Finset.card_le_card hsub
    _ = B.card * N := by simp [Finset.card_product]

/-- Two-stage double-covering bound for dense finite set systems: given a finite universe `U` of
size at most `n`, a parameter `0 < ν < 1`, and subsets `S : Fin t → Finset α` of `U` each of size
at least `ν * n`, there exist a primary index set `H : Finset (Fin t)` and secondary index sets
`H_sub : Fin t → Finset (Fin t)` such that:
1. `(H.card : ℝ) ≤ 2 / ν`, every `S i` meets `H.biUnion S` in at least `ν * n / 2` elements, and
   every `S i` meets some `S j` (`j ∈ H`) in at least `ν ^ 2 * n / 4` elements;
2. for every `i ∈ H`, `((H_sub i).card : ℝ) ≤ 8 / ν`;
3. `H` is disjoint from `H.biUnion H_sub`;
4. for every `k : Fin t` outside `H ∪ H.biUnion H_sub`, there exist `i ∈ H` and `j ∈ H_sub i`
   such that `ν ^ 3 * n / 64 ≤ (S i ∩ S j ∩ S k).card`. -/
theorem exists_double_cover {α : Type*} [DecidableEq α] {t n : ℕ} {ν : ℝ}
    (U : Finset α) (hU : U.card ≤ n) (hν0 : 0 < ν) (hν1 : ν < 1)
    (S : Fin t → Finset α) (hSU : ∀ i, S i ⊆ U)
    (hS : ∀ i, ν * (n : ℝ) ≤ ((S i).card : ℝ)) :
    ∃ (H : Finset (Fin t)) (H_sub : Fin t → Finset (Fin t)),
      (H.card : ℝ) ≤ 2 / ν ∧
      (∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ)) ∧
      (∀ i : Fin t, ∃ j ∈ H, ν ^ 2 * (n : ℝ) / 4 ≤ ((S i ∩ S j).card : ℝ)) ∧
      (∀ i ∈ H, ((H_sub i).card : ℝ) ≤ 8 / ν) ∧
      Disjoint H (H.biUnion H_sub) ∧
      (∀ k : Fin t, k ∉ H ∪ H.biUnion H_sub →
        ∃ i ∈ H, ∃ j ∈ H_sub i, ν ^ 3 * (n : ℝ) / 64 ≤ ((S i ∩ S j ∩ S k).card : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨∅, fun _ ↦ ∅, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, by simp,
      fun k _ ↦ Fin.elim0 k⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases ht1 : t = 1
    · refine ⟨Finset.univ, fun _ : Fin t ↦ (∅ : Finset (Fin t)), ?_, ?_, ?_, ?_,
        by rw [Finset.disjoint_left]; simp, ?_⟩
      · simp only [Finset.card_univ, Fintype.card_fin, ht1, Nat.cast_one]
        rw [le_div_iff₀ hν0]
        linarith
      · intro i
        simp
      · intro i
        refine ⟨i, Finset.mem_univ i, ?_⟩
        simp
      · intro i _
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · intro k hk
        exact (hk (Finset.mem_union_left _ (Finset.mem_univ k))).elim
    · have ht2 : 2 ≤ t := by omega
      let i₀ : Fin t := ⟨0, ht⟩
      let j₀ : Fin t := ⟨1, ht2⟩
      have hij0 : i₀ ≠ j₀ := by simp [i₀, j₀]
      refine ⟨{i₀}, fun i ↦ if i = i₀ then {j₀} else ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton, Nat.cast_one]
        rw [le_div_iff₀ hν0]
        linarith
      · intro i
        simp
      · intro i
        exact ⟨i₀, Finset.mem_singleton_self i₀, by simp⟩
      · intro i _
        dsimp only
        split_ifs
        · simp only [Finset.card_singleton, Nat.cast_one]
          rw [le_div_iff₀ hν0]
          linarith
        · simp only [Finset.card_empty, Nat.cast_zero]
          positivity
      · rw [Finset.disjoint_left]
        intro x hx hy
        rw [Finset.mem_singleton.mp hx] at hy
        simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, ↓reduceIte] at hy
        exact hij0 hy
      · intro k _
        refine ⟨i₀, Finset.mem_singleton_self i₀, j₀, ?_, ?_⟩
        · simp
        · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let K₁ : ℕ := Nat.floor (8 / ν)
  have hδ₁_pos : 0 < (K₁ : ℝ) + 1 - 8 / ν := by
    have hlt : 8 / ν < (K₁ : ℝ) + 1 := Nat.lt_floor_add_one (8 / ν)
    linarith
  let δ₁ : ℝ := (K₁ : ℝ) + 1 - 8 / ν
  let y : ℝ := ν ^ 3 * (n : ℝ) / 64
  have hy_pos : 0 < y := by positivity
  let K₂ : ℕ := Nat.ceil y
  have hK₂_pos : 0 < K₂ := Nat.ceil_pos.mpr hy_pos
  have hδ₂_pos : 0 < y - ((K₂ - 1 : ℕ) : ℝ) := by
    have hlt : ((K₂ - 1 : ℕ) : ℝ) < y := by
      by_contra! hle
      have hceil : K₂ ≤ K₂ - 1 := Nat.ceil_le.mpr hle
      omega
    linarith
  let δ₂ : ℝ := y - ((K₂ - 1 : ℕ) : ℝ)
  let N₀ : ℕ := Nat.ceil (max (8 / (ν ^ 2 * (n : ℝ) * δ₁)) (ν ^ 2 / (64 * δ₂)))
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_cast : (N : ℝ) = (N₀ : ℝ) + 1 := by push_cast [N]; ring
  have hN_gt1 : 8 / (ν ^ 2 * (n : ℝ) * δ₁) < (N : ℝ) := by
    have hle : 8 / (ν ^ 2 * (n : ℝ) * δ₁) ≤ (N₀ : ℝ) :=
      le_trans (le_max_left _ _) (Nat.le_ceil _)
    linarith
  have hN_gt2 : ν ^ 2 / (64 * δ₂) < (N : ℝ) := by
    have hle : ν ^ 2 / (64 * δ₂) ≤ (N₀ : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    linarith
  let U' : Finset (α × Fin N) := U ×ˢ Finset.univ
  have hU'_card : U'.card ≤ n * N := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right N hU
  let M : ℕ := Nat.ceil (ν * (n : ℝ) * (N : ℝ))
  have hM_ge0 : ν * (n : ℝ) * (N : ℝ) ≤ (M : ℝ) := Nat.le_ceil (ν * (n : ℝ) * (N : ℝ))
  have hM_ge : ν * ((n * N : ℕ) : ℝ) ≤ (M : ℝ) := by
    push_cast
    linarith
  have hM_lt : (M : ℝ) < ν * (n : ℝ) * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ ν * (n : ℝ) * (N : ℝ))
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hex_T : ∀ i : Fin t, ∃ Ti : Finset (α × Fin N),
      Ti ⊆ S i ×ˢ Finset.univ ∧ Ti.card = M := by
    intro i
    apply Finset.exists_subset_card_eq
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.ceil_le.mpr (by
      have hmul := mul_le_mul_of_nonneg_right (hS i) hN_r_pos.le
      push_cast
      linarith)
  let T : Fin t → Finset (α × Fin N) := fun i ↦ Classical.choose (hex_T i)
  have hT_sub : ∀ i, T i ⊆ S i ×ˢ Finset.univ := fun i ↦ (Classical.choose_spec (hex_T i)).1
  have hT_card : ∀ i, (T i).card = M := fun i ↦ (Classical.choose_spec (hex_T i)).2
  have hTU' : ∀ i, T i ⊆ U' := fun i x hx ↦ by
    rcases Finset.mem_product.mp (hT_sub i hx) with ⟨hxS, hxF⟩
    exact Finset.mem_product.mpr ⟨hSU i hxS, hxF⟩
  have hT_dense : ∀ i, ν * ((n * N : ℕ) : ℝ) ≤ ((T i).card : ℝ) := by
    intro i
    rw [hT_card i]
    exact hM_ge
  rcases exists_basic_cover U' hU'_card hν0 hν1 T hTU' hT_dense with
    ⟨H, hH_card, hH_cov_T, hH_pair_T⟩
  have hH_cov_S : ∀ i : Fin t, ν * (n : ℝ) / 2 ≤ ((S i ∩ H.biUnion S).card : ℝ) := by
    intro i
    have hsub_bi : T i ∩ H.biUnion T ⊆ (S i ∩ H.biUnion S) ×ˢ Finset.univ := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpTi, hpU⟩
      rcases Finset.mem_biUnion.mp hpU with ⟨j, hjH, hpTj⟩
      have hpSi := (Finset.mem_product.mp (hT_sub i hpTi)).1
      have hpSj := (Finset.mem_product.mp (hT_sub j hpTj)).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hpSi, Finset.mem_biUnion.mpr ⟨j, hjH, hpSj⟩⟩, Finset.mem_univ _⟩
    have hle_nat := card_subset_prod_fin_le _ _ hsub_bi
    have hle_r : ((T i ∩ H.biUnion T).card : ℝ) ≤ ((S i ∩ H.biUnion S).card : ℝ) * (N : ℝ) := by
      exact_mod_cast hle_nat
    have hcov := hH_cov_T i
    push_cast at hcov
    nlinarith
  have hH_pair_S : ∀ i : Fin t, ∃ j ∈ H, ν ^ 2 * (n : ℝ) / 4 ≤ ((S i ∩ S j).card : ℝ) := by
    intro i
    rcases hH_pair_T i with ⟨j, hjH, hjT⟩
    refine ⟨j, hjH, ?_⟩
    have hsub_ij : T i ∩ T j ⊆ (S i ∩ S j) ×ˢ Finset.univ := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpTi, hpTj⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_product.mp (hT_sub i hpTi)).1,
          (Finset.mem_product.mp (hT_sub j hpTj)).1⟩, Finset.mem_univ _⟩
    have hle_r : ((T i ∩ T j).card : ℝ) ≤ ((S i ∩ S j).card : ℝ) * (N : ℝ) := by
      exact_mod_cast card_subset_prod_fin_le _ _ hsub_ij
    push_cast at hjT
    nlinarith
  let g : Fin t → Fin t := fun k ↦ Classical.choose (hH_pair_T k)
  have hg_mem : ∀ k, g k ∈ H := fun k ↦ (Classical.choose_spec (hH_pair_T k)).1
  have hg_inter : ∀ k, ν ^ 2 * ((n * N : ℕ) : ℝ) / 4 ≤ ((T k ∩ T (g k)).card : ℝ) :=
    fun k ↦ (Classical.choose_spec (hH_pair_T k)).2
  let G : Fin t → Finset (Fin t) := fun i ↦ (Finset.univ \ H).filter (fun k ↦ g k = i)
  let ν' : ℝ := (ν ^ 2 * (n : ℝ) * (N : ℝ) / 4) / (M : ℝ)
  have hν'0 : 0 < ν' := by positivity
  have hν'1 : ν' < 1 := by
    rw [div_lt_one hM_r_pos]
    have h2 : ν ^ 2 * (n : ℝ) * (N : ℝ) / 4 = ν * (ν * (n : ℝ) * (N : ℝ)) / 4 := by ring
    nlinarith [hM_ge0, h2]
  have hex_Hsub : ∀ i : Fin t, ∃ Hi : Finset (Fin t),
      Hi ⊆ G i ∧ (Hi.card : ℝ) ≤ 8 / ν ∧
      ∀ k ∈ G i, ∃ j ∈ Hi, ν' ^ 2 * (M : ℝ) / 4 ≤ ((T k ∩ T j ∩ T i).card : ℝ) := by
    intro i
    let e : Fin (G i).card ≃ {k // k ∈ G i} := (G i).equivFin.symm
    let T_sub : Fin (G i).card → Finset (α × Fin N) := fun r ↦ T (e r).1 ∩ T i
    have hTsub_U : ∀ r, T_sub r ⊆ T i := fun r ↦ Finset.inter_subset_right
    have hTsub_dense : ∀ r, ν' * (M : ℝ) ≤ ((T_sub r).card : ℝ) := by
      intro r
      have hgk : g (e r).1 = i := (Finset.mem_filter.mp (e r).2).2
      have hge := hg_inter (e r).1
      rw [hgk] at hge
      have hcancel : ν' * (M : ℝ) = ν ^ 2 * (n : ℝ) * (N : ℝ) / 4 :=
        div_mul_cancel₀ _ hM_r_pos.ne'
      rw [hcancel]
      push_cast at hge
      linarith
    rcases exists_basic_cover (T i) (hT_card i).le hν'0 hν'1 T_sub hTsub_U hTsub_dense with
      ⟨H_idx, hHidx_card, -, hHidx_pair⟩
    let Hi : Finset (Fin t) := H_idx.image (fun r ↦ (e r).1)
    have hHi_sub : Hi ⊆ G i := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨r, -, rfl⟩
      exact (e r).2
    have hHi_card : (Hi.card : ℝ) ≤ 8 / ν := by
      have hle_idx : (Hi.card : ℝ) ≤ (H_idx.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have h2div : 2 / ν' = 8 * (M : ℝ) / (ν ^ 2 * (n : ℝ) * (N : ℝ)) := by
        dsimp only [ν']
        field_simp
        ring
      have hlt_floor : (Hi.card : ℝ) < (K₁ : ℝ) + 1 := by
        have hdenom_pos : 0 < ν ^ 2 * (n : ℝ) * (N : ℝ) := by positivity
        have hstep1 : 8 * (M : ℝ) / (ν ^ 2 * (n : ℝ) * (N : ℝ)) <
            8 * (ν * (n : ℝ) * (N : ℝ) + 1) / (ν ^ 2 * (n : ℝ) * (N : ℝ)) :=
          div_lt_div_of_pos_right (by linarith) hdenom_pos
        have hstep2 : 8 * (ν * (n : ℝ) * (N : ℝ) + 1) / (ν ^ 2 * (n : ℝ) * (N : ℝ)) =
            8 / ν + 8 / (ν ^ 2 * (n : ℝ) * (N : ℝ)) := by
          field_simp
        have hstep3 : 8 / (ν ^ 2 * (n : ℝ) * (N : ℝ)) < δ₁ := by
          rw [div_lt_iff₀ hdenom_pos]
          have h1 := (div_lt_iff₀ (by positivity : 0 < ν ^ 2 * (n : ℝ) * δ₁)).mp hN_gt1
          have hcomm : ν ^ 2 * (n : ℝ) * δ₁ * (N : ℝ) =
              δ₁ * (ν ^ 2 * (n : ℝ) * (N : ℝ)) := by ring
          linarith
        have hdef_δ₁ : δ₁ = (K₁ : ℝ) + 1 - 8 / ν := rfl
        linarith [hle_idx, hHidx_card]
      have hnat_lt : Hi.card < K₁ + 1 := by exact_mod_cast hlt_floor
      have hnat_le : Hi.card ≤ K₁ := Nat.lt_succ_iff.mp hnat_lt
      exact le_trans (by exact_mod_cast hnat_le) (Nat.floor_le (by positivity))
    refine ⟨Hi, hHi_sub, hHi_card, fun k hkG ↦ ?_⟩
    let r : Fin (G i).card := e.symm ⟨k, hkG⟩
    rcases hHidx_pair r with ⟨s, hs, hpair_rs⟩
    refine ⟨(e s).1, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    have hr_eq : (e r).1 = k := by simp [r]
    have hsub_inter : T_sub r ∩ T_sub s ⊆ T k ∩ T (e s).1 ∩ T i := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpr, hps⟩
      rcases Finset.mem_inter.mp hpr with ⟨hpTk, hpTi⟩
      rcases Finset.mem_inter.mp hps with ⟨hpTs, -⟩
      rw [hr_eq] at hpTk
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hpTk, hpTs⟩, hpTi⟩
    exact le_trans hpair_rs (by exact_mod_cast Finset.card_le_card hsub_inter)
  let H_sub : Fin t → Finset (Fin t) :=
    fun i ↦ if i ∈ H then Classical.choose (hex_Hsub i) else ∅
  refine ⟨H, H_sub, hH_card, hH_cov_S, hH_pair_S, ?_, ?_, ?_⟩
  · intro i hiH
    simp only [H_sub, hiH, ↓reduceIte]
    exact (Classical.choose_spec (hex_Hsub i)).2.1
  · rw [Finset.disjoint_left]
    intro k hkH hkBi
    rcases Finset.mem_biUnion.mp hkBi with ⟨i, hiH, hki⟩
    simp only [H_sub, hiH, ↓reduceIte] at hki
    have hkG : k ∈ G i := (Classical.choose_spec (hex_Hsub i)).1 hki
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkG).1).2 hkH
  · intro k hk_not
    have hk_notH : k ∉ H := fun hkH ↦ hk_not (Finset.mem_union_left _ hkH)
    let i := g k
    have hiH : i ∈ H := hg_mem k
    have hkG : k ∈ G i :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_notH⟩, rfl⟩
    rcases (Classical.choose_spec (hex_Hsub i)).2.2 k hkG with ⟨j, hjHi, htriple_T⟩
    have hjHsub : j ∈ H_sub i := by simpa [H_sub, hiH] using hjHi
    refine ⟨i, hiH, j, hjHsub, ?_⟩
    have hsub_ijk : T k ∩ T j ∩ T i ⊆ (S i ∩ S j ∩ S k) ×ˢ Finset.univ := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpkj, hpTi⟩
      rcases Finset.mem_inter.mp hpkj with ⟨hpTk, hpTj⟩
      have hpSi := (Finset.mem_product.mp (hT_sub i hpTi)).1
      have hpSj := (Finset.mem_product.mp (hT_sub j hpTj)).1
      have hpSk := (Finset.mem_product.mp (hT_sub k hpTk)).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hpSi, hpSj⟩, hpSk⟩, Finset.mem_univ _⟩
    have hle_N : ((T k ∩ T j ∩ T i).card : ℝ) ≤ ((S i ∩ S j ∩ S k).card : ℝ) * (N : ℝ) := by
      exact_mod_cast card_subset_prod_fin_le _ _ hsub_ijk
    have hval_T : ν' ^ 2 * (M : ℝ) / 4 =
        ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) ^ 2 / (64 * (M : ℝ)) := by
      dsimp only [ν']
      field_simp
      ring
    rw [hval_T] at htriple_T
    have hdiv_N : ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) / (64 * (M : ℝ)) ≤
        ((S i ∩ S j ∩ S k).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity)).mp (le_trans htriple_T hle_N)
      have hc1 : ((S i ∩ S j ∩ S k).card : ℝ) * (N : ℝ) * (64 * (M : ℝ)) =
          ((S i ∩ S j ∩ S k).card : ℝ) * (64 * (M : ℝ)) * (N : ℝ) := by ring
      have hc2 : ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) ^ 2 =
          (ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ)) * (N : ℝ) := by ring
      nlinarith
    have hstrict_M : ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ) + 1)) <
        ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) / (64 * (M : ℝ)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    have hgap : y - ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ) + 1)) <
        δ₂ := by
      have hident : y - ν ^ 4 * (n : ℝ) ^ 2 * (N : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ) + 1)) =
          ν ^ 3 * (n : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ) + 1)) := by
        dsimp only [y]
        field_simp
        ring
      rw [hident]
      have hle1 : ν ^ 3 * (n : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ) + 1)) ≤
          ν ^ 3 * (n : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hsimp : ν ^ 3 * (n : ℝ) / (64 * (ν * (n : ℝ) * (N : ℝ))) =
          ν ^ 2 / (64 * (N : ℝ)) := by
        field_simp
      rw [hsimp] at hle1
      have hlt2 : ν ^ 2 / (64 * (N : ℝ)) < δ₂ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ (by positivity : 0 < 64 * δ₂)).mp hN_gt2
        have hc : 64 * δ₂ * (N : ℝ) = δ₂ * (64 * (N : ℝ)) := by ring
        linarith
      linarith
    have hgt_K₂ : ((K₂ - 1 : ℕ) : ℝ) < ((S i ∩ S j ∩ S k).card : ℝ) := by
      have hdef_δ₂ : δ₂ = y - ((K₂ - 1 : ℕ) : ℝ) := rfl
      linarith
    have hnat_gt : K₂ - 1 < (S i ∩ S j ∩ S k).card := by exact_mod_cast hgt_K₂
    have hnat_ge : K₂ ≤ (S i ∩ S j ∩ S k).card := by omega
    exact le_trans (Nat.le_ceil y) (by exact_mod_cast hnat_ge)

end DoubleCover

end CslibFrontier.Combinatorics
