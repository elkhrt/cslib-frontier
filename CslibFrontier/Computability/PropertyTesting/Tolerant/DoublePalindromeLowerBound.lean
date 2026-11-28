module

public import CslibFrontier.Computability.PropertyTesting.Tolerant.DoublePalindrome

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Query Lower Bound for Double Palindromes Below Proximity `1/4`

Proves that for every proximity parameter `ε < 1/4`, any adaptive two-sided `ε`-tester for the
binary double-palindrome property `{u u^R v v^R}` on even-length inputs `Fin (2 * m) → Bool`
satisfies `2 * m ≤ 16 * μ.depth ^ 2` (i.e., `Ω(√n)` queries) for all sufficiently large `m`.

The proof uses Yao's minimax principle comparing uniformly random strings (which are `ε`-far from
all double palindromes with high probability by a Chernoff–union bound over the `m + 1` splits)
against random double palindromes sampled from a uniform split, showing that any deterministic
decision tree of depth `q` distinguishes the two distributions by at most `q² / (m + 1)`.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.doublePalindrome_query_lower_bound`: `Ω(√n)` adaptive
  two-sided query lower bound for `DoublePalindrome` at every proximity `ε < 1/4`.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Finset
open scoped BigOperators

/-! ### Adaptive `Ω(√n)` Query Lower Bound for All `ε < 1/4` -/

/-- Projection from `Fin (2 * m)` to the `m` free bit coordinates `Fin k ⊕ Fin (m - k)`
determining a double palindrome with split `k : Fin (m + 1)`. -/
private def projSplit (m : ℕ) (k : Fin (m + 1)) (idx : Fin (2 * m)) :
    Fin k.val ⊕ Fin (m - k.val) :=
  if h1 : idx.val < k.val then .inl ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * k.val then .inl ⟨2 * k.val - 1 - idx.val, by omega⟩
  else if h3 : idx.val < k.val + m then .inr ⟨idx.val - 2 * k.val, by omega⟩
  else .inr ⟨2 * m - 1 - idx.val, by omega⟩

private theorem doublePalindrome_comp_projSplit (m : ℕ) (k : Fin (m + 1))
    (z : Fin k.val ⊕ Fin (m - k.val) → Bool) :
    DoublePalindrome (z ∘ projSplit m k) := by
  rw [doublePalindrome_iff_exists_split]
  refine ⟨k, (isDoublePalindromeSplit_iff k _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [Function.comp_apply, projSplit]
    have h1 : i.val < k.val := i.isLt
    have h2 : ¬ (2 * k.val - 1 - i.val < k.val) := by omega
    have h3 : 2 * k.val - 1 - i.val < 2 * k.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    congr 2; ext; dsimp; omega
  · simp only [Function.comp_apply, projSplit]
    have h1 : ¬ (2 * k.val + j.val < k.val) := by omega
    have h2 : ¬ (2 * k.val + j.val < 2 * k.val) := by omega
    have h3 : 2 * k.val + j.val < k.val + m := by omega
    have h4 : ¬ (2 * m - 1 - j.val < k.val) := by omega
    have h5 : ¬ (2 * m - 1 - j.val < 2 * k.val) := by omega
    have h6 : ¬ (2 * m - 1 - j.val < k.val + m) := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
    congr 2; ext; dsimp; omega

/-- Every two distinct coordinates colliding under `projSplit m k` fix `k` to at most two values. -/
private theorem card_splits_colliding_le_two {m : ℕ} {i j : Fin (2 * m)} (hij : i ≠ j) :
    #{k : Fin (m + 1) | projSplit m k i = projSplit m k j} ≤ 2 := by
  let s1 : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦
    2 * k.val = i.val + j.val + 1
  let s2 : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦
    2 * k.val + 2 * m = i.val + j.val + 1
  have hsub : ({k : Fin (m + 1) | projSplit m k i = projSplit m k j} : Finset _) ⊆ s1 ∪ s2 := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have heq := hk.2
    unfold projSplit at heq
    have hval_ne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
    have hor : 2 * k.val = i.val + j.val + 1 ∨ 2 * k.val + 2 * m = i.val + j.val + 1 := by
      split_ifs at heq <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq <;> omega
    rcases hor with h1 | h2
    · left; exact ⟨Finset.mem_univ k, h1⟩
    · right; exact ⟨Finset.mem_univ k, h2⟩
  have hcard1 : s1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ h1 k₂ h2
    rw [Finset.mem_filter] at h1 h2
    ext; omega
  have hcard2 : s2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ h1 k₂ h2
    rw [Finset.mem_filter] at h1 h2
    ext; omega
  calc #{k : Fin (m + 1) | projSplit m k i = projSplit m k j}
      ≤ (s1 ∪ s2).card := Finset.card_le_card hsub
    _ ≤ s1.card + s2.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

private theorem card_splits_not_injOn_le {m : ℕ} (Q : Finset (Fin (2 * m))) :
    #{k : Fin (m + 1) | ¬ Set.InjOn (projSplit m k) (Q : Set (Fin (2 * m)))} ≤ Q.card ^ 2 := by
  let pairs := (Q ×ˢ Q).filter fun p ↦ p.1 < p.2
  have hsub : ({k : Fin (m + 1) | ¬ Set.InjOn (projSplit m k) (Q : Set (Fin (2 * m)))} : Finset _) ⊆
      pairs.biUnion fun p ↦ {k : Fin (m + 1) | projSplit m k p.1 = projSplit m k p.2} := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hnot : ¬ ∀ i ∈ (Q : Set (Fin (2 * m))), ∀ j ∈ (Q : Set (Fin (2 * m))),
        projSplit m k i = projSplit m k j → i = j := hk.2
    push Not at hnot
    obtain ⟨i, hi, j, hj, heq, hij⟩ := hnot
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm⟩⟩
  have hpairs_card : 2 * pairs.card ≤ Q.card ^ 2 := by
    have hdisj : Disjoint pairs ((Q ×ˢ Q).filter fun p ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact (lt_asymm h1.2) h2.2
    have hsym : pairs.card = ((Q ×ˢ Q).filter fun p ↦ p.2 < p.1).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂; cases h; rfl
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩,
          rfl⟩
    have hunion : (pairs ∪ (Q ×ˢ Q).filter fun p ↦ p.2 < p.1) ⊆ Q ×ˢ Q :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← hsym, Finset.card_product, ← sq] at hle
    omega
  calc #{k : Fin (m + 1) | ¬ Set.InjOn (projSplit m k) (Q : Set (Fin (2 * m)))}
      ≤ #(pairs.biUnion fun p ↦ {k : Fin (m + 1) | projSplit m k p.1 = projSplit m k p.2}) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, #{k : Fin (m + 1) | projSplit m k p.1 = projSplit m k p.2} :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, 2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact card_splits_colliding_le_two hlt.ne
    _ = 2 * pairs.card := by simp [Finset.sum_const, mul_comm]
    _ ≤ Q.card ^ 2 := hpairs_card

/-- Exact decision-tree coupling lemma: on any partial assignment `P` whose domain `S` is
collision-free under `projSplit m k`, the conditional acceptance probability without future
collisions is identical under `Uniform(Fin (2*m) → Bool)` and `Uniform(z ↦ z ∘ projSplit m k)`. -/
private theorem decisionTree_coupling_projSplit {m : ℕ} (k : Fin (m + 1))
    (t : DecisionTree (Fin (2 * m)) Bool) :
    ∀ (P : Fin (2 * m) → Option Bool),
      let S : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ (P i).isSome
      Set.InjOn (projSplit m k) (S : Set (Fin (2 * m))) →
      let F_x : Finset (Fin (2 * m) → Bool) :=
        Finset.univ.filter fun x ↦ ∀ i, ∀ b, P i = some b → x i = b
      let F_z : Finset ((Fin k.val ⊕ Fin (m - k.val)) → Bool) :=
        Finset.univ.filter fun z ↦ ∀ i, ∀ b, P i = some b → z (projSplit m k i) = b
      (𝔼 x ∈ F_x, if t.eval x = true ∧
          Set.InjOn (projSplit m k) ((S ∪ t.queries x : Finset _) : Set _) then (1 : ℝ) else 0) =
      (𝔼 z ∈ F_z, if t.eval (z ∘ projSplit m k) = true ∧
          Set.InjOn (projSplit m k) ((S ∪ t.queries (z ∘ projSplit m k) : Finset _) : Set _)
        then (1 : ℝ) else 0) := by
  classical
  induction t with
  | leaf b =>
    intro P S hSinj F_x F_z
    have hFx_ne : F_x.Nonempty := by
      refine ⟨fun i ↦ (P i).getD false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i c hc ↦ ?_⟩⟩
      simp [hc]
    have hFz_ne : F_z.Nonempty := by
      refine ⟨fun u ↦ if h : ∃ i ∈ S, projSplit m k i = u then (P h.choose).getD false else false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i c hc ↦ ?_⟩⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hc]⟩
      have hex : ∃ j ∈ S, projSplit m k j = projSplit m k i := ⟨i, hiS, rfl⟩
      dsimp only
      simp only [hex, ↓reduceDIte]
      have hchoose := hSinj hex.choose_spec.1 hiS hex.choose_spec.2
      rw [hchoose, hc]
      rfl
    simp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf, Finset.union_empty, hSinj,
      and_true, Finset.expect_const hFx_ne, Finset.expect_const hFz_ne]
  | node q t₀ t₁ ih₀ ih₁ =>
    intro P S hSinj F_x F_z
    by_cases hqS : q ∈ S
    · -- Coordinate `q` was already fixed by `P`.
      have hqsome : (P q).isSome := (Finset.mem_filter.mp hqS).2
      obtain ⟨b, hqb⟩ := Option.isSome_iff_exists.mp hqsome
      cases b with
      | false =>
        have hstep_x : ∀ x ∈ F_x,
            (if (DecisionTree.node q t₀ t₁).eval x = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ (DecisionTree.node q t₀ t₁).queries x : Finset _) : Set _)
              then (1 : ℝ) else 0) =
            (if t₀.eval x = true ∧
              Set.InjOn (projSplit m k) ((S ∪ t₀.queries x : Finset _) : Set _)
              then (1 : ℝ) else 0) := by
          intro x hx
          have hxq : x q = false := (Finset.mem_filter.mp hx).2 q false hqb
          have hunion : S ∪ insert q (t₀.queries x) = S ∪ t₀.queries x := by
            rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hqS)]
          simp [DecisionTree.eval_node, DecisionTree.queries_node, hxq, hunion]
        have hstep_z : ∀ z ∈ F_z,
            (if (DecisionTree.node q t₀ t₁).eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ (DecisionTree.node q t₀ t₁).queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0) =
            (if t₀.eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ t₀.queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0) := by
          intro z hz
          have hzq : z (projSplit m k q) = false := (Finset.mem_filter.mp hz).2 q false hqb
          have hunion : S ∪ insert q (t₀.queries (z ∘ projSplit m k)) =
              S ∪ t₀.queries (z ∘ projSplit m k) := by
            rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hqS)]
          simp only [DecisionTree.eval_node, DecisionTree.queries_node, Function.comp_apply, hzq,
            Bool.cond_false, hunion]
        rw [Finset.expect_congr rfl hstep_x, Finset.expect_congr rfl hstep_z]
        exact ih₀ P hSinj
      | true =>
        have hstep_x : ∀ x ∈ F_x,
            (if (DecisionTree.node q t₀ t₁).eval x = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ (DecisionTree.node q t₀ t₁).queries x : Finset _) : Set _)
              then (1 : ℝ) else 0) =
            (if t₁.eval x = true ∧
              Set.InjOn (projSplit m k) ((S ∪ t₁.queries x : Finset _) : Set _)
              then (1 : ℝ) else 0) := by
          intro x hx
          have hxq : x q = true := (Finset.mem_filter.mp hx).2 q true hqb
          have hunion : S ∪ insert q (t₁.queries x) = S ∪ t₁.queries x := by
            rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hqS)]
          simp [DecisionTree.eval_node, DecisionTree.queries_node, hxq, hunion]
        have hstep_z : ∀ z ∈ F_z,
            (if (DecisionTree.node q t₀ t₁).eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ (DecisionTree.node q t₀ t₁).queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0) =
            (if t₁.eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                ((S ∪ t₁.queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0) := by
          intro z hz
          have hzq : z (projSplit m k q) = true := (Finset.mem_filter.mp hz).2 q true hqb
          have hunion : S ∪ insert q (t₁.queries (z ∘ projSplit m k)) =
              S ∪ t₁.queries (z ∘ projSplit m k) := by
            rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hqS)]
          simp only [DecisionTree.eval_node, DecisionTree.queries_node, Function.comp_apply, hzq,
            Bool.cond_true, hunion]
        rw [Finset.expect_congr rfl hstep_x, Finset.expect_congr rfl hstep_z]
        exact ih₁ P hSinj
    · -- Coordinate `q ∉ S`. Either `projSplit m k q` collides with `S`, or it is fresh.
      by_cases hcoll : ∃ s ∈ S, projSplit m k s = projSplit m k q
      · obtain ⟨s, hsS, hsq⟩ := hcoll
        have hne : s ≠ q := fun h ↦ hqS (h ▸ hsS)
        have hzero (y : Fin (2 * m) → Bool) :
            ¬ Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries y : Finset _) : Set _) := by
          intro hinj
          have hs_mem : s ∈ (S ∪ (DecisionTree.node q t₀ t₁).queries y : Finset _) :=
            Finset.mem_union_left _ hsS
          have hq_mem : q ∈ (S ∪ (DecisionTree.node q t₀ t₁).queries y : Finset _) :=
            Finset.mem_union_right _ (Finset.mem_insert_self q _)
          exact hne (hinj hs_mem hq_mem hsq)
        have hL : (𝔼 x ∈ F_x, if (DecisionTree.node q t₀ t₁).eval x = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries x : Finset _) : Set _)
            then (1 : ℝ) else 0) = 0 := by
          trans 𝔼 _x ∈ F_x, (0 : ℝ)
          · refine Finset.expect_congr rfl fun x _ ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hzero x)
          · simp
        have hR : (𝔼 z ∈ F_z, if (DecisionTree.node q t₀ t₁).eval (z ∘ projSplit m k) = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries (z ∘ projSplit m k) : Finset _) : Set _)
            then (1 : ℝ) else 0) = 0 := by
          trans 𝔼 _z ∈ F_z, (0 : ℝ)
          · refine Finset.expect_congr rfl fun z _ ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (hzero (z ∘ projSplit m k))
          · simp
        rw [hL, hR]
      · -- Fresh bit on both sides: split `F_x` and `F_z` evenly by the value at `q`.
        push Not at hcoll
        let P₀ : Fin (2 * m) → Option Bool := Function.update P q (some false)
        let P₁ : Fin (2 * m) → Option Bool := Function.update P q (some true)
        have hS' (b : Bool) :
            (Finset.univ.filter fun i ↦ (Function.update P q (some b) i).isSome) = insert q S := by
          ext i
          by_cases hiq : i = q <;> simp [S, Function.update, hiq]
        have hS'_inj (b : Bool) :
            Set.InjOn (projSplit m k)
              (((Finset.univ.filter fun i ↦ (Function.update P q (some b) i).isSome) : Finset _) :
                Set _) := by
          rw [hS' b, Finset.coe_insert]
          intro a ha c hc hac
          rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
            rcases Set.mem_insert_iff.mp hc with rfl | hcS
          · rfl
          · exact False.elim (hcoll c hcS hac.symm)
          · exact False.elim (hcoll a haS hac)
          · exact hSinj haS hcS hac
        have hPq_none : P q = none := by
          rw [Finset.mem_filter] at hqS
          simp only [Finset.mem_univ, true_and, Option.not_isSome_iff_eq_none] at hqS
          exact hqS
        let F_x0 := Finset.univ.filter fun x : Fin (2 * m) → Bool ↦
          ∀ i b, P₀ i = some b → x i = b
        let F_x1 := Finset.univ.filter fun x : Fin (2 * m) → Bool ↦
          ∀ i b, P₁ i = some b → x i = b
        let F_z0 := Finset.univ.filter fun z : (Fin k.val ⊕ Fin (m - k.val)) → Bool ↦
          ∀ i b, P₀ i = some b → z (projSplit m k i) = b
        let F_z1 := Finset.univ.filter fun z : (Fin k.val ⊕ Fin (m - k.val)) → Bool ↦
          ∀ i b, P₁ i = some b → z (projSplit m k i) = b
        have hFx_part : F_x = F_x0 ∪ F_x1 ∧ Disjoint F_x0 F_x1 ∧ F_x0.card = F_x1.card := by
          refine ⟨?_, ?_, ?_⟩
          · ext x
            simp only [F_x, F_x0, F_x1, P₀, P₁, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro hx
              cases hxq : x q with
              | false =>
                left; intro i b hi
                by_cases hiq : i = q
                · subst hiq
                  simp only [Function.update_self, Option.some.injEq] at hi
                  rw [← hi, hxq]
                · rw [Function.update_of_ne hiq] at hi; exact hx i b hi
              | true =>
                right; intro i b hi
                by_cases hiq : i = q
                · subst hiq
                  simp only [Function.update_self, Option.some.injEq] at hi
                  rw [← hi, hxq]
                · rw [Function.update_of_ne hiq] at hi; exact hx i b hi
            · rintro (hx | hx) i b hi
              · have hiq : i ≠ q := fun h ↦ by subst h; rw [hPq_none] at hi; cases hi
                exact hx i b (by rw [Function.update_of_ne hiq]; exact hi)
              · have hiq : i ≠ q := fun h ↦ by subst h; rw [hPq_none] at hi; cases hi
                exact hx i b (by rw [Function.update_of_ne hiq]; exact hi)
          · rw [Finset.disjoint_left]
            intro x h0 h1
            have hf := (Finset.mem_filter.mp h0).2 q false (by simp [P₀])
            have ht := (Finset.mem_filter.mp h1).2 q true (by simp [P₁])
            rw [hf] at ht; exact Bool.false_ne_true ht
          · refine Finset.card_bij (fun x _ ↦ Function.update x q true) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ _, fun i b hi ↦ ?_⟩
              by_cases hiq : i = q
              · subst hiq
                simp only [P₁, Function.update_self, Option.some.injEq] at hi
                simp [← hi]
              · rw [Function.update_of_ne hiq]
                exact hx.2 i b (by simpa [P₀, P₁, Function.update_of_ne hiq] using hi)
            · intro x₁ hx₁ x₂ hx₂ heq
              funext i
              by_cases hiq : i = q
              · subst hiq
                have h1 := (Finset.mem_filter.mp hx₁).2 i false (by simp [P₀])
                have h2 := (Finset.mem_filter.mp hx₂).2 i false (by simp [P₀])
                rw [h1, h2]
              · have := congrFun heq i
                simpa [Function.update_of_ne hiq] using this
            · intro x hx
              refine ⟨Function.update x q false, ?_, ?_⟩
              · rw [Finset.mem_filter] at hx ⊢
                refine ⟨Finset.mem_univ _, fun i b hi ↦ ?_⟩
                by_cases hiq : i = q
                · subst hiq
                  simp only [P₀, Function.update_self, Option.some.injEq] at hi
                  simp [← hi]
                · rw [Function.update_of_ne hiq]
                  exact hx.2 i b (by simpa [P₀, P₁, Function.update_of_ne hiq] using hi)
              · funext i
                by_cases hiq : i = q
                · subst hiq
                  have ht := (Finset.mem_filter.mp hx).2 i true (by simp [P₁])
                  simp [ht]
                · simp [Function.update_of_ne hiq]
        have hFz_part : F_z = F_z0 ∪ F_z1 ∧ Disjoint F_z0 F_z1 ∧ F_z0.card = F_z1.card := by
          refine ⟨?_, ?_, ?_⟩
          · ext z
            simp only [F_z, F_z0, F_z1, P₀, P₁, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro hz
              cases hzq : z (projSplit m k q) with
              | false =>
                left; intro i b hi
                by_cases hiq : i = q
                · subst hiq
                  simp only [Function.update_self, Option.some.injEq] at hi
                  rw [← hi, hzq]
                · rw [Function.update_of_ne hiq] at hi; exact hz i b hi
              | true =>
                right; intro i b hi
                by_cases hiq : i = q
                · subst hiq
                  simp only [Function.update_self, Option.some.injEq] at hi
                  rw [← hi, hzq]
                · rw [Function.update_of_ne hiq] at hi; exact hz i b hi
            · rintro (hz | hz) i b hi
              · have hiq : i ≠ q := fun h ↦ by subst h; rw [hPq_none] at hi; cases hi
                exact hz i b (by rw [Function.update_of_ne hiq]; exact hi)
              · have hiq : i ≠ q := fun h ↦ by subst h; rw [hPq_none] at hi; cases hi
                exact hz i b (by rw [Function.update_of_ne hiq]; exact hi)
          · rw [Finset.disjoint_left]
            intro z h0 h1
            have hf := (Finset.mem_filter.mp h0).2 q false (by simp [P₀])
            have ht := (Finset.mem_filter.mp h1).2 q true (by simp [P₁])
            rw [hf] at ht; exact Bool.false_ne_true ht
          · refine Finset.card_bij (fun z _ ↦ Function.update z (projSplit m k q) true) ?_ ?_ ?_
            · intro z hz
              rw [Finset.mem_filter] at hz ⊢
              refine ⟨Finset.mem_univ _, fun i b hi ↦ ?_⟩
              by_cases hiq : i = q
              · subst hiq
                simp only [P₁, Function.update_self, Option.some.injEq] at hi
                simp [← hi]
              · simp only [P₁, Function.update_of_ne hiq] at hi
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
                have hne_u : projSplit m k i ≠ projSplit m k q := hcoll i hiS
                rw [Function.update_of_ne hne_u]
                exact hz.2 i b (by simp only [P₀, Function.update_of_ne hiq]; exact hi)
            · intro z₁ hz₁ z₂ hz₂ heq
              funext u
              by_cases hu : u = projSplit m k q
              · subst hu
                have h1 := (Finset.mem_filter.mp hz₁).2 q false (by simp [P₀])
                have h2 := (Finset.mem_filter.mp hz₂).2 q false (by simp [P₀])
                rw [h1, h2]
              · have := congrFun heq u
                simpa [Function.update_of_ne hu] using this
            · intro z hz
              refine ⟨Function.update z (projSplit m k q) false, ?_, ?_⟩
              · rw [Finset.mem_filter] at hz ⊢
                refine ⟨Finset.mem_univ _, fun i b hi ↦ ?_⟩
                by_cases hiq : i = q
                · subst hiq
                  simp only [P₀, Function.update_self, Option.some.injEq] at hi
                  simp [← hi]
                · simp only [P₀, Function.update_of_ne hiq] at hi
                  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
                  have hne_u : projSplit m k i ≠ projSplit m k q := hcoll i hiS
                  rw [Function.update_of_ne hne_u]
                  exact hz.2 i b (by simp only [P₁, Function.update_of_ne hiq]; exact hi)
              · funext u
                by_cases hu : u = projSplit m k q
                · subst hu
                  have ht := (Finset.mem_filter.mp hz).2 q true (by simp [P₁])
                  simp [ht]
                · simp [Function.update_of_ne hu]
        have hexp_half : ∀ {α : Type} [DecidableEq α] (A B : Finset α) (φ : α → ℝ),
            Disjoint A B → A.card = B.card →
            (𝔼 a ∈ A ∪ B, φ a) = ((𝔼 a ∈ A, φ a) + (𝔼 a ∈ B, φ a)) / 2 := by
          intro α _ A B φ hdisj hcard
          rcases Nat.eq_zero_or_pos A.card with h0 | hpos
          · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
            have hB0 : B = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans h0)
            simp [hA0, hB0]
          · rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
              Finset.expect_eq_sum_div_card, Finset.sum_union hdisj,
              Finset.card_union_of_disjoint hdisj, ← hcard]
            have hne : (A.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
            push_cast
            field_simp [hne]
            ring
        have hstep_x0 : (𝔼 x ∈ F_x0, if (DecisionTree.node q t₀ t₁).eval x = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries x : Finset _) : Set _)
            then (1 : ℝ) else 0) =
            𝔼 x ∈ F_x0, if t₀.eval x = true ∧
              Set.InjOn (projSplit m k) (((insert q S) ∪ t₀.queries x : Finset _) : Set _)
              then (1 : ℝ) else 0 := by
          refine Finset.expect_congr rfl fun x hx ↦ ?_
          have hxq : x q = false := (Finset.mem_filter.mp hx).2 q false (by simp [P₀])
          simp [DecisionTree.eval_node, DecisionTree.queries_node, hxq, Finset.insert_union]
        have hstep_x1 : (𝔼 x ∈ F_x1, if (DecisionTree.node q t₀ t₁).eval x = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries x : Finset _) : Set _)
            then (1 : ℝ) else 0) =
            𝔼 x ∈ F_x1, if t₁.eval x = true ∧
              Set.InjOn (projSplit m k) (((insert q S) ∪ t₁.queries x : Finset _) : Set _)
              then (1 : ℝ) else 0 := by
          refine Finset.expect_congr rfl fun x hx ↦ ?_
          have hxq : x q = true := (Finset.mem_filter.mp hx).2 q true (by simp [P₁])
          simp [DecisionTree.eval_node, DecisionTree.queries_node, hxq, Finset.insert_union]
        have hstep_z0 : (𝔼 z ∈ F_z0,
            if (DecisionTree.node q t₀ t₁).eval (z ∘ projSplit m k) = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries (z ∘ projSplit m k) : Finset _) : Set _)
            then (1 : ℝ) else 0) =
            𝔼 z ∈ F_z0, if t₀.eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                (((insert q S) ∪ t₀.queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0 := by
          refine Finset.expect_congr rfl fun z hz ↦ ?_
          have hzq : z (projSplit m k q) = false :=
            (Finset.mem_filter.mp hz).2 q false (by simp [P₀])
          simp only [DecisionTree.eval_node, DecisionTree.queries_node, Function.comp_apply, hzq,
            Bool.cond_false, Finset.union_insert, Finset.insert_union]
        have hstep_z1 : (𝔼 z ∈ F_z1,
            if (DecisionTree.node q t₀ t₁).eval (z ∘ projSplit m k) = true ∧
            Set.InjOn (projSplit m k)
              ((S ∪ (DecisionTree.node q t₀ t₁).queries (z ∘ projSplit m k) : Finset _) : Set _)
            then (1 : ℝ) else 0) =
            𝔼 z ∈ F_z1, if t₁.eval (z ∘ projSplit m k) = true ∧
              Set.InjOn (projSplit m k)
                (((insert q S) ∪ t₁.queries (z ∘ projSplit m k) : Finset _) : Set _)
              then (1 : ℝ) else 0 := by
          refine Finset.expect_congr rfl fun z hz ↦ ?_
          have hzq : z (projSplit m k q) = true :=
            (Finset.mem_filter.mp hz).2 q true (by simp [P₁])
          simp only [DecisionTree.eval_node, DecisionTree.queries_node, Function.comp_apply, hzq,
            Bool.cond_true, Finset.union_insert, Finset.insert_union]
        rw [hFx_part.1, hFz_part.1,
          hexp_half F_x0 F_x1 _ hFx_part.2.1 hFx_part.2.2,
          hexp_half F_z0 F_z1 _ hFz_part.2.1 hFz_part.2.2,
          hstep_x0, hstep_x1, hstep_z0, hstep_z1]
        have hih0 := ih₀ P₀ (hS'_inj false)
        have hih1 := ih₁ P₁ (hS'_inj true)
        rw [hS' false] at hih0
        rw [hS' true] at hih1
        rw [hih0, hih1]

/-- For any deterministic decision tree `t` of depth at most `q`, the difference in acceptance
probabilities between uniform random double palindromes (averaged over splits `k : Fin (m + 1)`)
and uniform random strings in `Fin (2 * m) → Bool` is at most `q² / (m + 1)`. -/
private theorem abs_acceptProb_doublePalindrome_sub_uniform_le {m q : ℕ}
    (t : DecisionTree (Fin (2 * m)) Bool) (hd : t.depth ≤ q) :
    (𝔼 k : Fin (m + 1), 𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
        if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
      (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0) ≤
      (q : ℝ) ^ 2 / (m + 1 : ℝ) := by
  classical
  have hper_k (k : Fin (m + 1)) :
      (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
        (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0) ≤
        𝔼 x : Fin (2 * m) → Bool,
          if ¬ Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0 := by
    have hcoup := decisionTree_coupling_projSplit k t (fun _ ↦ none) (by simp)
    have hS0 : (Finset.univ.filter fun _ : Fin (2 * m) ↦ (none : Option Bool).isSome) = ∅ := by
      simp
    have hFx0 : (Finset.univ.filter fun x : Fin (2 * m) → Bool ↦
        ∀ (i : Fin (2 * m)) (b : Bool), (none : Option Bool) = some b → x i = b) = Finset.univ := by
      ext x; simp
    have hFz0 : (Finset.univ.filter fun z : (Fin k.val ⊕ Fin (m - k.val)) → Bool ↦
        ∀ (i : Fin (2 * m)) (b : Bool), (none : Option Bool) = some b →
          z (projSplit m k i) = b) = Finset.univ := by
      ext z; simp
    -- Also couple the negation `t.map (!·)` (or even simpler: couple `eval = true` + `eval = false`
    -- via `t.map (fun _ ↦ true)`!) to get equality of no-collision probabilities!
    have hcoup_all :=
      decisionTree_coupling_projSplit k (t.map fun _ ↦ true) (fun _ ↦ none) (by simp)
    have hq_map : ∀ y : Fin (2 * m) → Bool, (t.map fun _ ↦ true).queries y = t.queries y := by
      intro y
      clear hcoup hcoup_all hd
      induction t with
      | leaf => rfl
      | node i t₀ t₁ ih₀ ih₁ =>
        simp only [DecisionTree.map, DecisionTree.queries_node]
        cases y i <;> simp [ih₀, ih₁]
    simp only [hS0, Finset.empty_union, hFx0, hFz0] at hcoup hcoup_all
    have hcoup_nocoll :
        (𝔼 x : Fin (2 * m) → Bool,
          if Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0) =
        (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
            then (1 : ℝ) else 0) := by
      simpa [DecisionTree.eval_map, hq_map] using hcoup_all
    have hnocoll_comp :
        (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if ¬ Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
            then (1 : ℝ) else 0) =
        (𝔼 x : Fin (2 * m) → Bool,
          if ¬ Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0) := by
      have h1 : (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
            then (1 : ℝ) else 0) +
          (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if ¬ Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
              then (1 : ℝ) else 0) = 1 := by
        rw [← Finset.expect_add_distrib]
        trans 𝔼 _z : (Fin k.val ⊕ Fin (m - k.val)) → Bool, (1 : ℝ)
        · refine Finset.expect_congr rfl fun z _ ↦ by split_ifs <;> norm_num
        · exact Fintype.expect_const (1 : ℝ)
      have h2 : (𝔼 x : Fin (2 * m) → Bool,
          if Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0) +
          (𝔼 x : Fin (2 * m) → Bool,
            if ¬ Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0) = 1 := by
        rw [← Finset.expect_add_distrib]
        trans 𝔼 _x : Fin (2 * m) → Bool, (1 : ℝ)
        · refine Finset.expect_congr rfl fun x _ ↦ by split_ifs <;> norm_num
        · exact Fintype.expect_const (1 : ℝ)
      linarith
    have hsplit_z :
        (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) ≤
        (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if t.eval (z ∘ projSplit m k) = true ∧
            Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
            then (1 : ℝ) else 0) +
        (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if ¬ Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _)
            then (1 : ℝ) else 0) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun z _ ↦ ?_
      by_cases h1 : t.eval (z ∘ projSplit m k) = true <;>
        by_cases h2 : Set.InjOn (projSplit m k) (t.queries (z ∘ projSplit m k) : Set _) <;>
        simp [h1, h2]
    have hmono_x :
        (𝔼 x : Fin (2 * m) → Bool,
          if t.eval x = true ∧ Set.InjOn (projSplit m k) (t.queries x : Set _)
            then (1 : ℝ) else 0) ≤
        (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0) := by
      refine Finset.expect_le_expect fun x _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · norm_num
      · exact le_rfl
    linarith
  calc (𝔼 k : Fin (m + 1), 𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
          if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
        (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0)
      = 𝔼 k : Fin (m + 1), ((𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
          (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0)) := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ 𝔼 k : Fin (m + 1), 𝔼 x : Fin (2 * m) → Bool,
          if ¬ Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun k _ ↦ hper_k k
    _ = 𝔼 x : Fin (2 * m) → Bool, 𝔼 k : Fin (m + 1),
          if ¬ Set.InjOn (projSplit m k) (t.queries x : Set _) then (1 : ℝ) else 0 :=
        Finset.expect_comm ..
    _ ≤ 𝔼 _x : Fin (2 * m) → Bool, ((q : ℝ) ^ 2 / (m + 1 : ℝ)) := by
        refine Finset.expect_le_expect fun x _ ↦ ?_
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]
        have hcard_le : #{k : Fin (m + 1) | ¬ Set.InjOn (projSplit m k) (t.queries x : Set _)} ≤
            q ^ 2 := by
          have h1 := card_splits_not_injOn_le (t.queries x)
          have h2 : (t.queries x).card ≤ q := (t.card_queries_le_depth x).trans hd
          exact h1.trans (Nat.pow_le_pow_left h2 2)
        have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
        rw [hcast]
        gcongr
        exact_mod_cast hcard_le
    _ = (q : ℝ) ^ 2 / (m + 1 : ℝ) := Fintype.expect_const _

/-- Elementary exponential bound: `exp (-t) ≤ 1 - t + t² / 2` for all `t ≥ 0`. -/
private theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hsum : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at h
    linarith
  have hprod : 1 ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) := by
    nlinarith [sq_nonneg (t ^ 2)]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hle : 1 ≤ Real.exp t * (1 - t + t ^ 2 / 2) :=
    hprod.trans (mul_le_mul_of_nonneg_right hsum (by nlinarith [sq_nonneg (t - 1)]))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

/-- For a fixed split `k`, the number of mismatched pairs in `x : Fin (2 * m) → Bool` has
exponential MGF `((1 + exp (-t)) / 2) ^ m`. -/
private theorem expect_exp_neg_splitMismatches {m : ℕ} (k : Fin (m + 1)) (t : ℝ) :
    (𝔼 x : Fin (2 * m) → Bool,
      Real.exp (-t * (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ))) =
      ((1 + Real.exp (-t)) / 2) ^ m := by
  -- Bijection between `Fin (2 * m)` and `Fin m × Fin 2` matching each pair `(left p, right p)`.
  let pairMap : Fin m × Fin 2 → Fin (2 * m) := fun ⟨p, b⟩ ↦
    if b = 0 then splitPairLeft k p else splitPairRight k p
  have hbij : Function.Bijective pairMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_prod, mul_comm]⟩
    rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
    dsimp [pairMap] at h
    obtain ⟨hLL, hRR, hLR⟩ := splitPair_disjoint_range k (p₁ := p₁) (p₂ := p₂)
    obtain ⟨-, -, hRL⟩ := splitPair_disjoint_range k (p₁ := p₂) (p₂ := p₁)
    fin_cases b₁ <;> fin_cases b₂
    · exact congrArg (·, (0 : Fin 2)) (hLL (by simpa using h))
    · exact False.elim (hLR (by simpa using h))
    · exact False.elim (hRL (by simpa using h.symm))
    · exact congrArg (·, (1 : Fin 2)) (hRR (by simpa using h))
  let e : (Fin (2 * m) → Bool) ≃ (Fin m → Bool × Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) (Equiv.ofBijective pairMap hbij)).symm.trans
      { toFun := fun f p ↦ (f (p, 0), f (p, 1))
        invFun := fun g q ↦ if q.2 = 0 then (g q.1).1 else (g q.1).2
        left_inv := fun f ↦ funext fun ⟨p, b⟩ ↦ by fin_cases b <;> rfl
        right_inv := fun g ↦ funext fun p ↦ by ext <;> rfl }
  have hrew : ∀ x : Fin (2 * m) → Bool,
      Real.exp (-t * (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ)) =
        ∏ p : Fin m, if (e x p).1 ≠ (e x p).2 then Real.exp (-t) else 1 := by
    intro x
    have hpe : ∀ p : Fin m, (e x p).1 = x (splitPairLeft k p) ∧
        (e x p).2 = x (splitPairRight k p) := fun p ↦
      ⟨by simp [e, pairMap], by simp [e, pairMap]⟩
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
    congr 1
    have hcard : #{p : Fin m | (e x p).1 ≠ (e x p).2} =
        #{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} := by
      congr 1; ext p; simp [hpe p]
    rw [hcard]
    ring
  simp_rw [hrew]
  rw [Fintype.expect_eq_sum_div_card]
  rw [Fintype.sum_equiv e _ (fun g : Fin m → Bool × Bool ↦
      ∏ p : Fin m, if (g p).1 ≠ (g p).2 then Real.exp (-t) else 1) (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum
    (fun (_ : Fin m) (ab : Bool × Bool) ↦ if ab.1 ≠ ab.2 then Real.exp (-t) else 1)]
  have hinner : (∑ ab : Bool × Bool, if ab.1 ≠ ab.2 then Real.exp (-t) else 1) =
      2 * (1 + Real.exp (-t)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    norm_num
    ring
  rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (Fin (2 * m) → Bool) : ℝ) = 4 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      pow_mul]
    norm_num
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [hcard, mul_pow, div_pow, h4]
  field_simp

/-- For any `ε < 1/4`, a uniformly random string of length `2 * m` is `ε`-far from
`DoublePalindrome` with probability at least `11 / 12` for all sufficiently large `m`. -/
private theorem uniform_isFar_doublePalindrome_ge {ε : ℝ} (hε4 : ε < 1 / 4) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ [∀ x, Decidable (IsFar (DoublePalindrome (n := 2 * m)) ε x)],
      (𝔼 x : Fin (2 * m) → Bool,
        if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0) ≤ 1 / 12 := by
  let t : ℝ := 1 - 4 * ε
  have ht_pos : 0 < t := by linarith
  let ρ : ℝ := Real.exp (-t ^ 2 / 4)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  -- Since (m + 1) * ρ^m → 0, find M₀ with (m + 1) * ρ^m ≤ 1/12 for all m ≥ M₀.
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ)) * ρ ^ m) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ_pos.le hρ_lt1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1
    have hsum : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 1 * ρ ^ m + ρ ^ m) Filter.atTop
        (nhds (0 + 0)) := h1.add h2
    simp only [pow_one, add_zero] at hsum
    refine hsum.congr fun m ↦ ?_
    ring
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M₀, hM₀⟩ := hlim (1 / 12) (by norm_num)
  refine ⟨max 1 M₀, fun m hm _ ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hm
  have hmM : M₀ ≤ m := (le_max_right 1 M₀).trans hm
  have hsmall : ((m + 1 : ℝ)) * ρ ^ m ≤ 1 / 12 := by
    have h := hM₀ m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  -- For each split k, bound Pr_x[badCount k x < 2 * ε * m] ≤ ρ ^ m.
  have hper_k (k : Fin (m + 1)) :
      (𝔼 x : Fin (2 * m) → Bool,
        if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
          then (1 : ℝ) else 0) ≤ ρ ^ m := by
    have hmgf := expect_exp_neg_splitMismatches k t
    have hbase : (1 + Real.exp (-t)) / 2 ≤ Real.exp (-t / 2 + t ^ 2 / 4) := by
      have h1 := exp_neg_le_one_sub_add_half_sq ht_pos.le
      have h2 := Real.add_one_le_exp (-t / 2 + t ^ 2 / 4)
      linarith
    have hmarkov : Real.exp (-t * (2 * ε * m)) *
        (𝔼 x : Fin (2 * m) → Bool,
          if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
            then (1 : ℝ) else 0) ≤
        ((1 + Real.exp (-t)) / 2) ^ m := by
      rw [← hmgf, Finset.mul_expect]
      refine Finset.expect_le_expect fun x _ ↦ ?_
      split_ifs with hlt
      · rw [mul_one]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [mul_zero]
        exact (Real.exp_pos _).le
    have hprod_eq : Real.exp (t * (2 * ε * m)) * (Real.exp (-t / 2 + t ^ 2 / 4)) ^ m = ρ ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      dsimp [t]
      ring
    have hexp_pos : 0 < Real.exp (t * (2 * ε * m)) := Real.exp_pos _
    have hpow_le : ((1 + Real.exp (-t)) / 2) ^ m ≤ (Real.exp (-t / 2 + t ^ 2 / 4)) ^ m :=
      pow_le_pow_left₀ (by positivity) hbase m
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans hpow_le) hexp_pos.le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hzero : t * (2 * ε * m) + -t * (2 * ε * m) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul, hprod_eq] at hmul
    exact hmul
  -- Union bound over all m + 1 splits k : Fin (m + 1).
  have hunion : ∀ x : Fin (2 * m) → Bool,
      (if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0) ≤
        ∑ k : Fin (m + 1),
          if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
            then (1 : ℝ) else 0 := by
    intro x
    by_cases hfar : IsFar DoublePalindrome ε x
    · simp only [hfar, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · simp only [hfar, not_false_eq_true, ↓reduceIte]
      rw [isFar_iff] at hfar
      push Not at hfar
      obtain ⟨y, hy_dp, hy_lt⟩ := hfar
      obtain ⟨k, hk⟩ := doublePalindrome_iff_exists_split.mp hy_dp
      have hpair_eq := (isDoublePalindromeSplit_iff_forall_pair k y).mp hk
      -- Every mismatched pair in x differs from y on at least one of its two endpoints.
      have hbad_le : #{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} ≤
          hammingDist x y := by
        have hinj : ∀ p : Fin m, x (splitPairLeft k p) ≠ x (splitPairRight k p) →
            x (splitPairLeft k p) ≠ y (splitPairLeft k p) ∨
            x (splitPairRight k p) ≠ y (splitPairRight k p) := by
          intro p hp
          by_contra! hboth
          exact hp (hboth.1.trans ((hpair_eq p).trans hboth.2.symm))
        let witness : Fin m → Fin (2 * m) := fun p ↦
          if x (splitPairLeft k p) ≠ y (splitPairLeft k p) then splitPairLeft k p
          else splitPairRight k p
        unfold hammingDist
        refine Finset.card_le_card_of_injOn witness ?_ ?_
        · intro p hp
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
          rcases hinj p hp with hL | hR
          · simp [witness, hL]
          · dsimp [witness]
            by_cases hL : x (splitPairLeft k p) ≠ y (splitPairLeft k p)
            · simp only [hL]; exact hL
            · simp only [hL, ↓reduceIte]; exact hR
        · intro p₁ _ p₂ _ heq
          dsimp [witness] at heq
          obtain ⟨hLL, hRR, hLR⟩ := splitPair_disjoint_range k (p₁ := p₁) (p₂ := p₂)
          obtain ⟨-, -, hRL⟩ := splitPair_disjoint_range k (p₁ := p₂) (p₂ := p₁)
          by_cases h1 : x (splitPairLeft k p₁) ≠ y (splitPairLeft k p₁) <;>
            by_cases h2 : x (splitPairLeft k p₂) ≠ y (splitPairLeft k p₂) <;>
            simp only [h1, h2, ↓reduceIte] at heq
          · exact hLL heq
          · exact False.elim (hLR heq)
          · exact False.elim (hRL heq.symm)
          · exact hRR heq
      have hlt_k : (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) <
          2 * ε * m := by
        rw [relHammingDist_eq_div, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
          div_lt_iff₀ (by positivity)] at hy_lt
        have hbad_r : (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) ≤
            (hammingDist x y : ℝ) := by exact_mod_cast hbad_le
        linarith
      calc (1 : ℝ)
          = if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
              then (1 : ℝ) else 0 := by simp [hlt_k]
        _ ≤ ∑ j : Fin (m + 1),
              if (#{p : Fin m | x (splitPairLeft j p) ≠ x (splitPairRight j p)} : ℝ) < 2 * ε * m
                then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
              if (#{p : Fin m | x (splitPairLeft j p) ≠ x (splitPairRight j p)} : ℝ) < 2 * ε * m
                then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k)
  calc (𝔼 x : Fin (2 * m) → Bool, if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0)
      ≤ 𝔼 x : Fin (2 * m) → Bool, ∑ k : Fin (m + 1),
          if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
            then (1 : ℝ) else 0 := Finset.expect_le_expect fun x _ ↦ hunion x
    _ = ∑ k : Fin (m + 1), 𝔼 x : Fin (2 * m) → Bool,
          if (#{p : Fin m | x (splitPairLeft k p) ≠ x (splitPairRight k p)} : ℝ) < 2 * ε * m
            then (1 : ℝ) else 0 := Finset.expect_sum_comm ..
    _ ≤ ∑ _k : Fin (m + 1), ρ ^ m := Finset.sum_le_sum fun k _ ↦ hper_k k
    _ = ((m + 1 : ℝ)) * ρ ^ m := by
        simp [Finset.sum_const]
    _ ≤ 1 / 12 := hsmall

/-- For every proximity parameter `ε < 1/4`, there exists `M₀` such that for all `m ≥ M₀`,
any adaptive two-sided `ε`-tester `μ` for `DoublePalindrome` on inputs of length `2 * m`
satisfies `2 * m ≤ 16 * μ.depth ^ 2` (i.e. `μ.depth ≥ √(2m) / 4`). -/
theorem doublePalindrome_query_lower_bound {ε : ℝ} (hε4 : ε < 1 / 4) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ∀ μ : RandomizedDecisionTree (Fin (2 * m)) Bool,
        IsTester (DoublePalindrome (n := 2 * m)) ε μ → 2 * m ≤ 16 * μ.depth ^ 2 := by
  classical
  obtain ⟨M₀, hM₀⟩ := uniform_isFar_doublePalindrome_ge hε4
  refine ⟨max 1 M₀, fun m hm μ hT ↦ ?_⟩
  have hmM : M₀ ≤ m := (le_max_right 1 M₀).trans hm
  -- Average acceptance over random double palindromes ≥ 2/3.
  have h_yes : (2 : ℝ) / 3 ≤
      𝔼 k : Fin (m + 1), 𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
        acceptProb μ (z ∘ projSplit m k) := by
    calc (2 : ℝ) / 3 = 𝔼 _k : Fin (m + 1), 𝔼 _z : (Fin _ ⊕ Fin _) → Bool, ((2 : ℝ) / 3) := by
          simp
      _ ≤ _ := by
          refine Finset.expect_le_expect fun k _ ↦ Finset.expect_le_expect fun z _ ↦ ?_
          exact hT.complete _ (doublePalindrome_comp_projSplit m k z)
  -- Average acceptance over uniform strings ≤ 1/3 + 1/12 = 5/12.
  have h_no : (𝔼 x : Fin (2 * m) → Bool, acceptProb μ x) ≤ 5 / 12 := by
    have hsplit : ∀ x : Fin (2 * m) → Bool,
        acceptProb μ x ≤ 1 / 3 + if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0 := by
      intro x
      by_cases hfar : IsFar DoublePalindrome ε x
      · simp only [hfar, not_true_eq_false, ↓reduceIte, add_zero]
        exact hT.sound x hfar
      · simp only [hfar, not_false_eq_true, ↓reduceIte]
        linarith [acceptProb_le_one μ x]
    calc (𝔼 x : Fin (2 * m) → Bool, acceptProb μ x)
        ≤ 𝔼 x : Fin (2 * m) → Bool,
            (1 / 3 + if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun x _ ↦ hsplit x
      _ = 1 / 3 + 𝔼 x : Fin (2 * m) → Bool,
            if ¬ IsFar DoublePalindrome ε x then (1 : ℝ) else 0 := by
          rw [Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ 5 / 12 := by linarith [hM₀ m hmM]
  -- Expand acceptProb μ as convex combination over trees t ∈ μ.weights.support.
  have hdiff_le : (𝔼 k : Fin (m + 1), 𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
        acceptProb μ (z ∘ projSplit m k)) -
      (𝔼 x : Fin (2 * m) → Bool, acceptProb μ x) ≤
      (μ.depth : ℝ) ^ 2 / (m + 1 : ℝ) := by
    have hswap_yes : (𝔼 k : Fin (m + 1), 𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
        acceptProb μ (z ∘ projSplit m k)) =
        μ.weights.sum fun t w ↦ w * (𝔼 k : Fin (m + 1),
          𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) := by
      simp_rw [acceptProb_eq_sum]
      have h1 : ∀ k : Fin (m + 1),
          (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            μ.weights.sum fun t w ↦ w * if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) =
          μ.weights.sum fun t w ↦ w * (𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) := by
        intro k
        simp only [Finsupp.sum]
        rw [Finset.expect_sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_expect ..).symm
      simp_rw [h1]
      simp only [Finsupp.sum]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_expect ..).symm
    have hswap_no : (𝔼 x : Fin (2 * m) → Bool, acceptProb μ x) =
        μ.weights.sum fun t w ↦ w * (𝔼 x : Fin (2 * m) → Bool,
          if t.eval x = true then (1 : ℝ) else 0) := by
      simp_rw [acceptProb_eq_sum]
      simp only [Finsupp.sum]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_expect ..).symm
    rw [hswap_yes, hswap_no]
    have hsub : (μ.weights.sum fun t w ↦ w * (𝔼 k : Fin (m + 1),
          𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0)) -
        (μ.weights.sum fun t w ↦ w * (𝔼 x : Fin (2 * m) → Bool,
          if t.eval x = true then (1 : ℝ) else 0)) =
        μ.weights.sum fun t w ↦ w * ((𝔼 k : Fin (m + 1),
          𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
            if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
          (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0)) := by
      simp only [Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsub]
    calc (μ.weights.sum fun t w ↦ w * ((𝔼 k : Fin (m + 1),
            𝔼 z : (Fin k.val ⊕ Fin (m - k.val)) → Bool,
              if t.eval (z ∘ projSplit m k) = true then (1 : ℝ) else 0) -
            (𝔼 x : Fin (2 * m) → Bool, if t.eval x = true then (1 : ℝ) else 0)))
        ≤ μ.weights.sum fun _ w ↦ w * ((μ.depth : ℝ) ^ 2 / (m + 1 : ℝ)) := by
          simp only [Finsupp.sum]
          refine Finset.sum_le_sum fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (abs_acceptProb_doublePalindrome_sub_uniform_le t
              (RandomizedDecisionTree.depth_le_depth ht)) (μ.nonneg t)
      _ = (μ.weights.sum fun _ w ↦ w) * ((μ.depth : ℝ) ^ 2 / (m + 1 : ℝ)) := by
          simp only [Finsupp.sum, Finset.sum_mul]
      _ = (μ.depth : ℝ) ^ 2 / (m + 1 : ℝ) := by rw [μ.total, one_mul]
  have h14 : (1 / 4 : ℝ) ≤ (μ.depth : ℝ) ^ 2 / (m + 1 : ℝ) := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)] at h14
  have hnat : (2 * m : ℝ) ≤ 16 * (μ.depth : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hnat

end CslibFrontier.PropertyTesting.Tolerant
