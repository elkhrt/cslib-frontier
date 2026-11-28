module
-- upstream: candidate

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearly Transitive Graph Cleanup and Generic List Decoding

Two self-contained finite combinatorial lemmas:

1. **Nearly transitive graph cleanup**: any finite simple graph `G` on `n` vertices whose
   non-adjacent distinct vertex pairs share at most a `β`-fraction of common neighbors can be
   made transitive (a disjoint union of cliques) by deleting at most `⌈3 * √β * n²⌉` edges.
2. **Generic list decoding (Johnson-type) bound**: any list of `m` codewords over an alphabet
   of size `M` with pairwise agreement at most `γ` that each agree with a received word on at
   least a `δ`-fraction of coordinates satisfies
   `m ≤ 1 / ((δ - 1 / M)² - (1 - 1 / M) * (γ - 1 / M))` whenever
   `δ > 1 / M + √((γ - 1 / M) * (1 - 1 / M))`.

## Main definitions

* `CslibFrontier.Combinatorics.SimpleGraph.IsTransitiveGraph`: transitivity of a `SimpleGraph`.
* `CslibFrontier.Combinatorics.SimpleGraph.NonAdjCommonBound`: upper bound on the common-neighbor
  fraction of non-adjacent distinct vertices.
* `CslibFrontier.Combinatorics.SimpleGraph.agreeCount`: number of coordinates on which two words
  agree.

## Main results

* `CslibFrontier.Combinatorics.SimpleGraph.razSafra_transitive_delete_edges`: deleting at most
  `⌈3 * √β * n²⌉` edges yields a transitive spanning subgraph.
* `CslibFrontier.Combinatorics.SimpleGraph.generic_list_decoding_bound`: Johnson-type list-size
  upper bound for codes over finite alphabets.
-/

public section

namespace CslibFrontier.Combinatorics.SimpleGraph


/-! ### Nearly Transitive Graph Cleanup -/

/-- A simple graph is transitive if every open wedge `(u, v, w)` with `u ≠ w` closes into a
triangle (equivalently, the graph is a disjoint union of cliques). -/
def IsTransitiveGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

theorem isTransitiveGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsTransitiveGraph G ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := Iff.rfl

/-- Upper bound `β` on the common-neighbor fraction $\beta(H) = \max_{(u,w)\notin E}
\Pr_v[(v,u), (v,w) \in E]$ of non-adjacent distinct vertices. -/
def NonAdjCommonBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) : Prop :=
  ∀ u w : V, u ≠ w → ¬ G.Adj u w →
    ((Finset.univ.filter (fun v : V ↦ G.Adj v u ∧ G.Adj v w)).card : ℝ) ≤
      β * (Fintype.card V : ℝ)

theorem nonAdjCommonBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} :
    NonAdjCommonBound G β ↔
      ∀ u w : V, u ≠ w → ¬ G.Adj u w →
        ((Finset.univ.filter (fun v : V ↦ G.Adj v u ∧ G.Adj v w)).card : ℝ) ≤
          β * (Fintype.card V : ℝ) := Iff.rfl

/-- The finset of unordered edges of `G` with both endpoints inside `U`. -/
private def edgesIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter (fun e ↦ ∀ x ∈ e, x ∈ U)

/-- Classical finset of edges of an arbitrary simple graph on a finite vertex type, avoiding
`Fintype G'.edgeSet` instance diamonds during induction. -/
private noncomputable def edgesOf {V : Type*} [Fintype V]
    (G' : SimpleGraph V) : Finset (Sym2 V) :=
  let _ : DecidablePred (· ∈ G'.edgeSet) := Classical.decPred _
  Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G'.edgeSet)

/-- Number of edges of `G` with one endpoint in `K` and one endpoint in `B` (disjoint from `K`),
bounded by the sum of `K`-degrees over `B`. -/
private theorem card_edges_between_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K B : Finset V} (hKB : Disjoint K B) :
    ((Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
        (fun e ↦ (∃ x ∈ K, x ∈ e) ∧ (∃ y ∈ B, y ∈ e))).card ≤
      ∑ y ∈ B, (K.filter (G.Adj y)).card := by
  classical
  let E := (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
    (fun e ↦ (∃ x ∈ K, x ∈ e) ∧ (∃ y ∈ B, y ∈ e))
  let P := B.biUnion (fun y ↦ (K.filter (G.Adj y)).image (fun x ↦ s(x, y)))
  have hsub : E ⊆ P := by
    intro e he
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨heG, ⟨x, hxK, hxe⟩, ⟨y, hyB, hye⟩⟩ := he
    have hxy_ne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hKB hxK (h ▸ hyB)
    have he_eq : e = s(x, y) := by
      rcases e with ⟨a, b⟩
      simp only [Sym2.mem_iff] at hxe hye
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
      · exact absurd rfl hxy_ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy_ne
    have hadj : G.Adj y x := by
      rw [he_eq] at heG
      have hxy : G.Adj x y := by simpa using heG
      exact hxy.symm
    simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨y, hyB, x, ⟨hxK, hadj⟩, he_eq.symm⟩
  calc E.card
      ≤ P.card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ B, ((K.filter (G.Adj y)).image (fun x ↦ s(x, y))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ y ∈ B, (K.filter (G.Adj y)).card := by
        apply Finset.sum_le_sum
        intro y _
        exact Finset.card_image_le

/-- Core inductive step for Raz–Safra transitivity cleanup when `0 < β < 1 / 9`. -/
private theorem exists_transitive_subgraph_on_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ0 : 0 < β) (hβ9 : β < 1 / 9)
    (hG : NonAdjCommonBound G β) :
    ∀ (m : ℕ) (U : Finset V), U.card ≤ m →
      ∃ G' : SimpleGraph V, G' ≤ G ∧ IsTransitiveGraph G' ∧
        (∀ u v, G'.Adj u v → u ∈ U ∧ v ∈ U) ∧
        ((edgesIn G U \ edgesOf G').card : ℝ) ≤
          (5 / 2 : ℝ) * Real.sqrt β * (Fintype.card V : ℝ) * (U.card : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set sβ : ℝ := Real.sqrt β
  have hsβ_pos : 0 < sβ := Real.sqrt_pos.mpr hβ0
  have hsβ_sq : sβ * sβ = β := Real.mul_self_sqrt (le_of_lt hβ0)
  have hsβ_lt : sβ < 1 / 3 := by
    have h1 : Real.sqrt β < Real.sqrt (1 / 9) := Real.sqrt_lt_sqrt (le_of_lt hβ0) hβ9
    have h2 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  intro m
  induction m with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    refine ⟨⊥, bot_le, ?_, ?_, ?_⟩
    · intro u v w h; exact False.elim h
    · intro u v h; exact False.elim h
    · have hempty : edgesIn G ∅ = ∅ := by
        ext e
        simp only [edgesIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hall
        rcases e with ⟨a, b⟩
        exact hall a (Sym2.mem_mk_left a b)
      simp [hempty]
  | succ m ih =>
    intro U hU
    by_cases hUemp : U = ∅
    · subst hUemp
      exact ih ∅ (Nat.zero_le m)
    have hUnon : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUemp
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hUnon.choose⟩
      exact Nat.cast_pos.mpr this
    -- Case 1: some vertex in `U` has degree `≤ (5/2) * √β * n` inside `U`.
    by_cases hlow : ∃ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ (5 / 2 : ℝ) * sβ * n
    · obtain ⟨v, hvU, hdegv⟩ := hlow
      let U' := U.erase v
      have hU'card : U'.card ≤ m := by
        have h1 : U'.card = U.card - 1 := Finset.card_erase_of_mem hvU
        omega
      obtain ⟨G'', hG''le, hG''tr, hG''supp, hG''del⟩ := ih U' hU'card
      refine ⟨G'', hG''le, hG''tr, ?_, ?_⟩
      · intro u w hadj
        have h := hG''supp u w hadj
        exact ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2⟩
      · -- Every edge in `edgesIn G U \ edgesOf G''` is either in `edgesIn G U' \ edgesOf G''`
        -- or incident to `v` with the other endpoint in `U'`.
        let E_inc := (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
          (fun e ↦ (∃ x ∈ ({v} : Finset V), x ∈ e) ∧ (∃ y ∈ U', y ∈ e))
        have hsub : edgesIn G U \ edgesOf G'' ⊆ (edgesIn G U' \ edgesOf G'') ∪ E_inc := by
          intro e he
          simp only [Finset.mem_sdiff, edgesIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, E_inc, Finset.mem_singleton, exists_eq_left] at he ⊢
          rcases he with ⟨⟨heG, hallU⟩, hnotG''⟩
          by_cases hv_in : v ∈ e
          · right
            refine ⟨heG, hv_in, ?_⟩
            rcases e with ⟨a, b⟩
            have hab_ne : a ≠ b := G.ne_of_adj (by simpa using heG)
            simp only [Sym2.mem_iff] at hv_in ⊢
            rcases hv_in with rfl | rfl
            · exact ⟨b, Finset.mem_erase.mpr ⟨hab_ne.symm, hallU b (by simp)⟩, Or.inr rfl⟩
            · exact ⟨a, Finset.mem_erase.mpr ⟨hab_ne, hallU a (by simp)⟩, Or.inl rfl⟩
          · left
            refine ⟨⟨heG, ?_⟩, hnotG''⟩
            intro x hxe
            exact Finset.mem_erase.mpr ⟨fun hxv ↦ hv_in (hxv ▸ hxe), hallU x hxe⟩
        have hEinc_card : E_inc.card ≤ (U.filter (G.Adj v)).card := by
          have hdisj : Disjoint ({v} : Finset V) U' := by simp [U']
          have hcomm :
              E_inc = (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
                (fun e ↦ (∃ x ∈ U', x ∈ e) ∧ (∃ y ∈ ({v} : Finset V), y ∈ e)) := by
            ext e; simp [E_inc, and_comm]
          rw [hcomm]
          calc ((Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
                  (fun e ↦ (∃ x ∈ U', x ∈ e) ∧ (∃ y ∈ ({v} : Finset V), y ∈ e))).card
              ≤ ∑ y ∈ ({v} : Finset V), (U'.filter (G.Adj y)).card :=
                card_edges_between_le_sum G hdisj.symm
            _ = (U'.filter (G.Adj v)).card := by simp
            _ ≤ (U.filter (G.Adj v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v U))
        have hcard_le :
            ((edgesIn G U \ edgesOf G'').card : ℝ) ≤
              ((edgesIn G U' \ edgesOf G'').card : ℝ) + (E_inc.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hUcard_eq : (U'.card : ℝ) + 1 = (U.card : ℝ) := by
          have h1 : U'.card + 1 = U.card := Finset.card_erase_add_one hvU
          exact_mod_cast h1
        have hEinc_real : (E_inc.card : ℝ) ≤ (5 / 2 : ℝ) * sβ * n :=
          le_trans (Nat.cast_le.mpr hEinc_card) hdegv
        nlinarith
    -- Case 2: every vertex in `U` has degree `> (5/2) * √β * n` inside `U`.
    · push Not at hlow
      -- Count ordered non-edges in `N_U(v)` for each `v ∈ U`, and pick `v` minimizing it.
      let nonEdgesInN (v : V) : Finset (V × V) :=
        ((U.filter (G.Adj v)) ×ˢ (U.filter (G.Adj v))).filter
          (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
      have hsum_nonEdges :
          ∑ v ∈ U, ((nonEdgesInN v).card : ℝ) ≤ β * n * (U.card : ℝ) ^ 2 := by
        let P := (U ×ˢ U).filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
        have hswap :
            ∑ v ∈ U, (nonEdgesInN v).card =
              ∑ p ∈ P, (U.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card := by
          have h1 : ∀ v ∈ U,
              (nonEdgesInN v).card =
                ∑ p ∈ P, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) := by
            intro v _
            simp only [nonEdgesInN, P, Finset.card_filter, Finset.sum_filter]
            have hf : (U.filter (G.Adj v)) ×ˢ (U.filter (G.Adj v)) =
                (U ×ˢ U).filter (fun p : V × V ↦ G.Adj v p.1 ∧ G.Adj v p.2) := by
              ext ⟨a, b⟩; simp [and_left_comm, and_assoc]
            rw [hf, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro p _
            by_cases ha : G.Adj v p.1 ∧ G.Adj v p.2 <;>
              by_cases hb : p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 <;> simp [ha, hb]
          calc ∑ v ∈ U, (nonEdgesInN v).card
              = ∑ v ∈ U, ∑ p ∈ P, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) :=
                Finset.sum_congr rfl h1
            _ = ∑ p ∈ P, ∑ v ∈ U, (if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) :=
                Finset.sum_comm
            _ = ∑ p ∈ P, (U.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card := by
                simp only [Finset.card_filter]
        have hcast :
            ∑ v ∈ U, ((nonEdgesInN v).card : ℝ) =
              ∑ p ∈ P, ((U.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card : ℝ) := by
          exact_mod_cast hswap
        rw [hcast]
        calc ∑ p ∈ P, ((U.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card : ℝ)
            ≤ ∑ _p ∈ P, (β * n) := by
              apply Finset.sum_le_sum
              intro p hp
              obtain ⟨_, hne, hnadj⟩ := Finset.mem_filter.mp hp
              have hle : (U.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card ≤
                  (Finset.univ.filter (fun v ↦ G.Adj v p.1 ∧ G.Adj v p.2)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))
              exact le_trans (Nat.cast_le.mpr hle) (hG p.1 p.2 hne hnadj)
          _ = (P.card : ℝ) * (β * n) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((U ×ˢ U).card : ℝ) * (β * n) := by
              have hP : (P.card : ℝ) ≤ ((U ×ˢ U).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
              have hβn : 0 ≤ β * n := by positivity
              nlinarith
          _ = β * n * (U.card : ℝ) ^ 2 := by
              rw [Finset.card_product, Nat.cast_mul]; ring
      -- By averaging over `v ∈ U`, pick `v` with `|(nonEdgesInN v)| ≤ β * n * |U|`.
      have hv_exists : ∃ v ∈ U, ((nonEdgesInN v).card : ℝ) ≤ β * n * (U.card : ℝ) := by
        by_contra hcontra
        push Not at hcontra
        have hgt : ∑ _v ∈ U, (β * n * (U.card : ℝ)) < ∑ v ∈ U, ((nonEdgesInN v).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hUnon hcontra
        rw [Finset.sum_const, nsmul_eq_mul] at hgt
        nlinarith
      obtain ⟨v, hvU, hbv⟩ := hv_exists
      let N : Finset V := U.filter (G.Adj v)
      set d : ℝ := (N.card : ℝ)
      have hd_gt : (5 / 2 : ℝ) * sβ * n < d := hlow v hvU
      have hUle_n : (U.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ U)
      -- Define the clique `K = insert v K₀`.
      let K₀ : Finset V :=
        N.filter (fun u ↦
          ((N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card : ℝ) < (d - β * n) / 2)
      let K : Finset V := insert v K₀
      have hK₀_sub_N : K₀ ⊆ N := Finset.filter_subset _ _
      have hN_sub_U : N ⊆ U := Finset.filter_subset _ _
      have hK_sub_U : K ⊆ U := Finset.insert_subset hvU (hK₀_sub_N.trans hN_sub_U)
      have hv_notMem_N : v ∉ N := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp h).2
      have hv_notMem_K₀ : v ∉ K₀ := fun h ↦ hv_notMem_N (hK₀_sub_N h)
      -- Prove `K` is a clique in `G`.
      have hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
        intro x hx y hy hxy
        simp only [K, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx₀
        · rcases hy with rfl | hy₀
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hK₀_sub_N hy₀)).2
        · rcases hy with rfl | hy₀
          · exact (Finset.mem_filter.mp (hK₀_sub_N hx₀)).2.symm
          · by_contra hnadj
            have hxN : x ∈ N := hK₀_sub_N hx₀
            have hyN : y ∈ N := hK₀_sub_N hy₀
            have hxd :
                ((N.filter (fun w ↦ w ≠ x ∧ ¬ G.Adj x w)).card : ℝ) < (d - β * n) / 2 :=
              (Finset.mem_filter.mp hx₀).2
            have hyd :
                ((N.filter (fun w ↦ w ≠ y ∧ ¬ G.Adj y w)).card : ℝ) < (d - β * n) / 2 :=
              (Finset.mem_filter.mp hy₀).2
            -- Every `w ∈ N` is either `x`, `y`, non-adjacent to `x`, non-adjacent to `y`,
            -- or a common neighbor of `x` and `y`.
            let Cxy := N.filter (fun w ↦ G.Adj w x ∧ G.Adj w y)
            let Bx := N.filter (fun w ↦ w ≠ x ∧ ¬ G.Adj x w)
            let By := N.filter (fun w ↦ w ≠ y ∧ ¬ G.Adj y w)
            have hcover' : N ⊆ Cxy ∪ (Bx ∪ By) := by
              intro w hwN
              by_cases hwx : G.Adj w x
              · by_cases hwy : G.Adj w y
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwN, hwx, hwy⟩)
                · refine Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hwN, ?_, fun h ↦ hwy h.symm⟩))
                  intro heq; subst heq; exact hnadj hwx.symm
              · by_cases hwx_eq : w = x
                · subst hwx_eq
                  exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hwN, hxy, fun h ↦ hnadj h.symm⟩))
                · exact Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hwN, hwx_eq, fun h ↦ hwx h.symm⟩))
            have hcard_le : N.card ≤ Cxy.card + Bx.card + By.card := by
              calc N.card
                  ≤ (Cxy ∪ (Bx ∪ By)).card := Finset.card_le_card hcover'
                _ ≤ Cxy.card + (Bx ∪ By).card := Finset.card_union_le _ _
                _ ≤ Cxy.card + (Bx.card + By.card) :=
                    Nat.add_le_add_left (Finset.card_union_le _ _) _
                _ = Cxy.card + Bx.card + By.card := by omega
            have hCxy_le : (Cxy.card : ℝ) ≤ β * n := by
              have hsubC : Cxy ⊆ Finset.univ.filter (fun w ↦ G.Adj w x ∧ G.Adj w y) :=
                Finset.filter_subset_filter _ (Finset.subset_univ N)
              exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsubC)) (hG x y hxy hnadj)
            have hcard_real : d ≤ (Cxy.card : ℝ) + (Bx.card : ℝ) + (By.card : ℝ) := by
              dsimp [d]
              exact_mod_cast hcard_le
            linarith
      -- Bound `|(N \ K₀)|` using `hbv`.
      have hbad_bound :
          ((N \ K₀).card : ℝ) * ((d - β * n) / 2) ≤ β * n * n := by
        have hsum_ge :
            ((N \ K₀).card : ℝ) * ((d - β * n) / 2) ≤
              ∑ u ∈ N \ K₀, ((N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card : ℝ) := by
          calc ((N \ K₀).card : ℝ) * ((d - β * n) / 2)
              = ∑ _u ∈ N \ K₀, ((d - β * n) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ N \ K₀, ((N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card : ℝ) := by
                apply Finset.sum_le_sum
                intro u hu
                have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
                have hunK : u ∉ K₀ := (Finset.mem_sdiff.mp hu).2
                simp only [K₀, Finset.mem_filter, huN, true_and, not_lt] at hunK
                exact hunK
        have hsum_le_bv :
            ∑ u ∈ N \ K₀, (N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card ≤
              (nonEdgesInN v).card := by
          have h1 :
              ∑ u ∈ N \ K₀, (N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card ≤
                ∑ u ∈ N, (N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card :=
            Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
          have h2 :
              ∑ u ∈ N, (N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card = (nonEdgesInN v).card := by
            simp only [nonEdgesInN, Finset.card_filter, Finset.sum_product]
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro w _
            by_cases h : u ≠ w ∧ ¬ G.Adj u w
            · have h' : w ≠ u ∧ ¬ G.Adj u w := ⟨h.1.symm, h.2⟩
              simp [h, h']
            · have h' : ¬ (w ≠ u ∧ ¬ G.Adj u w) := fun ⟨hne, hn⟩ ↦ h ⟨hne.symm, hn⟩
              simp [h, h']
          linarith
        have hsum_le_bv_real :
            ∑ u ∈ N \ K₀, ((N.filter (fun w ↦ w ≠ u ∧ ¬ G.Adj u w)).card : ℝ) ≤
              ((nonEdgesInN v).card : ℝ) := by
          exact_mod_cast hsum_le_bv
        have hbn : β * n * (U.card : ℝ) ≤ β * n * n := by
          have h0 : 0 ≤ β * n := by positivity
          nlinarith
        linarith
      -- Deduce `|(N \ K₀)| ≤ (12/13) * √β * n` and `|K| > (3/2) * √β * n`.
      have hβn_lt : β * n < (2 / 15 : ℝ) * d := by
        have h1 : β * n = sβ * (sβ * n) := by rw [← mul_assoc, hsβ_sq]
        have h2 : sβ * (sβ * n) < (1 / 3 : ℝ) * (sβ * n) := by
          nlinarith [mul_pos hsβ_pos hn_pos]
        linarith
      have hdenom_gt : (13 / 15 : ℝ) * d < d - β * n := by linarith
      have hd_pos : 0 < d := by nlinarith [mul_pos hsβ_pos hn_pos]
      have hNK_le : ((N \ K₀).card : ℝ) ≤ (12 / 13 : ℝ) * sβ * n := by
        have h1 : ((N \ K₀).card : ℝ) * ((13 / 30 : ℝ) * d) ≤ β * n * n := by
          have hnn : (0 : ℝ) ≤ ((N \ K₀).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h2 : (13 / 30 : ℝ) * ((5 / 2 : ℝ) * sβ * n) < (13 / 30 : ℝ) * d := by linarith
        have hnn : (0 : ℝ) ≤ ((N \ K₀).card : ℝ) := Nat.cast_nonneg _
        have h3 : ((N \ K₀).card : ℝ) * ((13 / 12 : ℝ) * sβ * n) ≤ (sβ * n) * (sβ * n) := by
          have hrhs : β * n * n = (sβ * n) * (sβ * n) := by
            calc β * n * n = (sβ * sβ) * n * n := by rw [hsβ_sq]
              _ = (sβ * n) * (sβ * n) := by ring
          nlinarith
        nlinarith [mul_pos hsβ_pos hn_pos]
      have hK_card_eq : (K.card : ℝ) = 1 + d - ((N \ K₀).card : ℝ) := by
        have h1 : K.card = 1 + K₀.card := by
          rw [Finset.card_insert_of_notMem hv_notMem_K₀]; omega
        have h2 : (N \ K₀).card + K₀.card = N.card :=
          Finset.card_sdiff_add_card_eq_card hK₀_sub_N
        have h3 : ((N \ K₀).card : ℝ) + (K₀.card : ℝ) = d := by
          dsimp [d]
          exact_mod_cast h2
        have h4 : (K.card : ℝ) = 1 + (K₀.card : ℝ) := by exact_mod_cast h1
        linarith
      have hK_gt : (3 / 2 : ℝ) * sβ * n < (K.card : ℝ) := by linarith
      -- Apply IH to `U' = U \ K`.
      let U' : Finset V := U \ K
      have hU'card_lt : U'.card < U.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have hvU' : v ∈ U' := heq ▸ hvU
        exact (Finset.mem_sdiff.mp hvU').2 (Finset.mem_insert_self v K₀)
      have hU'le : U'.card ≤ m := by omega
      obtain ⟨G'', hG''le, hG''tr, hG''supp, hG''del⟩ := ih U' hU'le
      -- Combine `G''` on `U'` with the clique on `K`.
      let GK : SimpleGraph V := SimpleGraph.fromRel (fun x y ↦ x ∈ K ∧ y ∈ K)
      let G' : SimpleGraph V := G'' ⊔ GK
      have hGK_adj : ∀ x y, GK.Adj x y ↔ x ≠ y ∧ x ∈ K ∧ y ∈ K := by
        intro x y
        simp only [GK, SimpleGraph.fromRel_adj]
        constructor
        · rintro ⟨hne, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ <;> exact ⟨hne, hx, hy⟩
        · rintro ⟨hne, hx, hy⟩; exact ⟨hne, Or.inl ⟨hx, hy⟩⟩
      have hG'_le : G' ≤ G := by
        intro x y hxy
        rcases hxy with h1 | h2
        · exact hG''le h1
        · obtain ⟨hne, hxK, hyK⟩ := (hGK_adj x y).mp h2
          exact hK_clique x hxK y hyK hne
      have hG'_tr : IsTransitiveGraph G' := by
        intro x y z hxy hyz hxz
        rcases hxy with hxy1 | hxy2 <;> rcases hyz with hyz1 | hyz2
        · exact Or.inl (hG''tr x y z hxy1 hyz1 hxz)
        · have hyU' : y ∈ U' := (hG''supp x y hxy1).2
          have hyK : y ∈ K := ((hGK_adj y z).mp hyz2).2.1
          exact False.elim ((Finset.mem_sdiff.mp hyU').2 hyK)
        · have hyK : y ∈ K := ((hGK_adj x y).mp hxy2).2.2
          have hyU' : y ∈ U' := (hG''supp y z hyz1).1
          exact False.elim ((Finset.mem_sdiff.mp hyU').2 hyK)
        · exact Or.inr ((hGK_adj x z).mpr ⟨hxz, ((hGK_adj x y).mp hxy2).2.1,
            ((hGK_adj y z).mp hyz2).2.2⟩)
      have hG'_supp : ∀ x y, G'.Adj x y → x ∈ U ∧ y ∈ U := by
        intro x y hxy
        rcases hxy with h1 | h2
        · have h := hG''supp x y h1
          exact ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
        · obtain ⟨_, hxK, hyK⟩ := (hGK_adj x y).mp h2
          exact ⟨hK_sub_U hxK, hK_sub_U hyK⟩
      refine ⟨G', hG'_le, hG'_tr, hG'_supp, ?_⟩
      -- Partition deleted edges into: inside `U'`, between `K` and `N \ K₀`, and between `K` and
      -- `U \ insert v N`.
      let B₁ : Finset V := N \ K₀
      let B₂ : Finset V := U \ insert v N
      let E₁ := (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
        (fun e ↦ (∃ x ∈ K, x ∈ e) ∧ (∃ y ∈ B₁, y ∈ e))
      let E₂ := (Finset.univ.filter (fun e : Sym2 V ↦ e ∈ G.edgeSet)).filter
        (fun e ↦ (∃ x ∈ K, x ∈ e) ∧ (∃ y ∈ B₂, y ∈ e))
      have hsub :
          edgesIn G U \ edgesOf G' ⊆ (edgesIn G U' \ edgesOf G'') ∪ E₁ ∪ E₂ := by
        intro e he
        simp only [Finset.mem_sdiff, edgesIn, edgesOf, Finset.mem_filter, Finset.mem_univ,
          true_and] at he
        obtain ⟨⟨heG, hallU⟩, hnotG'⟩ := he
        rcases e with ⟨a, b⟩
        have hab_ne : a ≠ b := G.ne_of_adj (by simpa using heG)
        have haU : a ∈ U := hallU a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U := hallU b (Sym2.mem_mk_right a b)
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · -- Both in `K`: impossible since `GK.Adj a b`!
          exfalso
          apply hnotG'
          have hadj' : G'.Adj a b := Or.inr ((hGK_adj a b).mpr ⟨hab_ne, haK, hbK⟩)
          simpa using hadj'
        · -- `a ∈ K`, `b ∉ K`: either `b ∈ B₁` or `b ∈ B₂`.
          by_cases hbN : b ∈ insert v N
          · have hbB₁ : b ∈ B₁ := by
              have hbv_ne : b ≠ v := fun h ↦ hbK (h ▸ Finset.mem_insert_self v K₀)
              have hbN' : b ∈ N := (Finset.mem_insert.mp hbN).resolve_left hbv_ne
              have hbK₀ : b ∉ K₀ := fun h ↦ hbK (Finset.mem_insert_of_mem h)
              exact Finset.mem_sdiff.mpr ⟨hbN', hbK₀⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩,
                ⟨a, haK, Sym2.mem_mk_left a b⟩, ⟨b, hbB₁, Sym2.mem_mk_right a b⟩⟩))
          · have hbB₂ : b ∈ B₂ := Finset.mem_sdiff.mpr ⟨hbU, hbN⟩
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩,
                ⟨a, haK, Sym2.mem_mk_left a b⟩, ⟨b, hbB₂, Sym2.mem_mk_right a b⟩⟩)
        · -- `a ∉ K`, `b ∈ K`: symmetric.
          by_cases haN : a ∈ insert v N
          · have haB₁ : a ∈ B₁ := by
              have hav_ne : a ≠ v := fun h ↦ haK (h ▸ Finset.mem_insert_self v K₀)
              have haN' : a ∈ N := (Finset.mem_insert.mp haN).resolve_left hav_ne
              have haK₀ : a ∉ K₀ := fun h ↦ haK (Finset.mem_insert_of_mem h)
              exact Finset.mem_sdiff.mpr ⟨haN', haK₀⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩,
                ⟨b, hbK, Sym2.mem_mk_right a b⟩, ⟨a, haB₁, Sym2.mem_mk_left a b⟩⟩))
          · have haB₂ : a ∈ B₂ := Finset.mem_sdiff.mpr ⟨haU, haN⟩
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩,
                ⟨b, hbK, Sym2.mem_mk_right a b⟩, ⟨a, haB₂, Sym2.mem_mk_left a b⟩⟩)
        · -- Neither in `K`: both are in `U' = U \ K`, and not in `G''`.
          apply Finset.mem_union_left
          apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, ?_⟩
            intro x hx
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨haU, haK⟩
            · exact Finset.mem_sdiff.mpr ⟨hbU, hbK⟩
          · intro hmem
            apply hnotG'
            simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have hadj'' : G''.Adj a b := by simpa using hmem
            have hadj' : G'.Adj a b := Or.inl hadj''
            simpa using hadj'
      -- Bound `E₁.card ≤ K.card * B₁.card` and `E₂.card ≤ n * β * n`.
      have hdisj₁ : Disjoint K B₁ := by
        rw [Finset.disjoint_left]
        intro x hxK hxB₁
        have hxN : x ∈ N := (Finset.mem_sdiff.mp hxB₁).1
        have hxnotK₀ : x ∉ K₀ := (Finset.mem_sdiff.mp hxB₁).2
        rcases Finset.mem_insert.mp hxK with hxv | hxK₀
        · rw [hxv] at hxN; exact hv_notMem_N hxN
        · exact hxnotK₀ hxK₀
      have hdisj₂ : Disjoint K B₂ := by
        rw [Finset.disjoint_left]
        intro x hxK hxB₂
        have hxnot : x ∉ insert v N := (Finset.mem_sdiff.mp hxB₂).2
        rcases Finset.mem_insert.mp hxK with hxv | hxK₀
        · rw [hxv] at hxnot; exact hxnot (Finset.mem_insert_self v N)
        · exact hxnot (Finset.mem_insert_of_mem (hK₀_sub_N hxK₀))
      have hE₁_le : (E₁.card : ℝ) ≤ (K.card : ℝ) * (B₁.card : ℝ) := by
        have h1 : E₁.card ≤ ∑ _y ∈ B₁, K.card := by
          calc E₁.card ≤ ∑ y ∈ B₁, (K.filter (G.Adj y)).card := card_edges_between_le_sum G hdisj₁
            _ ≤ ∑ _y ∈ B₁, K.card :=
                Finset.sum_le_sum (fun _ _ ↦ Finset.card_le_card (Finset.filter_subset _ _))
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
        exact_mod_cast h1
      have hE₂_le : (E₂.card : ℝ) ≤ β * n * n := by
        have h1 : E₂.card ≤ ∑ y ∈ B₂, (K.filter (G.Adj y)).card :=
          card_edges_between_le_sum G hdisj₂
        have h2 : ∑ y ∈ B₂, ((K.filter (G.Adj y)).card : ℝ) ≤ ∑ _y ∈ B₂, (β * n) := by
          apply Finset.sum_le_sum
          intro y hyB₂
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyB₂).1
          have hynot : y ∉ insert v N := (Finset.mem_sdiff.mp hyB₂).2
          have hyv_ne : y ≠ v := fun h ↦ hynot (h ▸ Finset.mem_insert_self v N)
          have hynadj : ¬ G.Adj v y := fun hadj ↦
            hynot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj⟩))
          have hsubK :
              K.filter (G.Adj y) ⊆ Finset.univ.filter (fun w ↦ G.Adj w v ∧ G.Adj w y) := by
            intro w hw
            obtain ⟨hwK, hwy⟩ := Finset.mem_filter.mp hw
            rcases Finset.mem_insert.mp hwK with hwv | hwK₀
            · rw [hwv] at hwy; exact False.elim (hynadj hwy.symm)
            · have hwv : G.Adj v w := (Finset.mem_filter.mp (hK₀_sub_N hwK₀)).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv.symm, hwy.symm⟩
          exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsubK))
            (hG v y hyv_ne.symm hynadj)
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hB₂_le : (B₂.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ B₂)
        have h1R : (E₂.card : ℝ) ≤ ∑ y ∈ B₂, ((K.filter (G.Adj y)).card : ℝ) := by
          exact_mod_cast h1
        have hβn : 0 ≤ β * n := by positivity
        nlinarith
      -- Combine the bounds!
      have hE₂_amort : (E₂.card : ℝ) ≤ (2 / 3 : ℝ) * sβ * n * (K.card : ℝ) := by
        have hrhs : β * n * n = (sβ * n) * (sβ * n) := by
          calc β * n * n = (sβ * sβ) * n * n := by rw [hsβ_sq]
            _ = (sβ * n) * (sβ * n) := by ring
        nlinarith only [hE₂_le, hrhs, hK_gt, mul_pos hsβ_pos hn_pos]
      have hE₁_amort : (E₁.card : ℝ) ≤ (12 / 13 : ℝ) * sβ * n * (K.card : ℝ) := by
        have hKnn : (0 : ℝ) ≤ (K.card : ℝ) := Nat.cast_nonneg _
        nlinarith only [hE₁_le, hNK_le, hKnn]
      have hcard_union :
          ((edgesIn G U \ edgesOf G').card : ℝ) ≤
            ((edgesIn G U' \ edgesOf G'').card : ℝ) + (E₁.card : ℝ) + (E₂.card : ℝ) := by
        have hnat :
            (edgesIn G U \ edgesOf G').card ≤
              (edgesIn G U' \ edgesOf G'').card + E₁.card + E₂.card := by
          calc (edgesIn G U \ edgesOf G').card
              ≤ ((edgesIn G U' \ edgesOf G'') ∪ E₁ ∪ E₂).card := Finset.card_le_card hsub
            _ ≤ ((edgesIn G U' \ edgesOf G'') ∪ E₁).card + E₂.card := Finset.card_union_le _ _
            _ ≤ (edgesIn G U' \ edgesOf G'').card + E₁.card + E₂.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
        exact_mod_cast hnat
      have hU_split : (U'.card : ℝ) + (K.card : ℝ) = (U.card : ℝ) := by
        have hnat : U'.card + K.card = U.card := Finset.card_sdiff_add_card_eq_card hK_sub_U
        exact_mod_cast hnat
      calc ((edgesIn G U \ edgesOf G').card : ℝ)
          ≤ ((edgesIn G U' \ edgesOf G'').card : ℝ) + (E₁.card : ℝ) + (E₂.card : ℝ) :=
            hcard_union
        _ ≤ (5 / 2 : ℝ) * sβ * n * (U'.card : ℝ) +
              (12 / 13 : ℝ) * sβ * n * (K.card : ℝ) +
              (2 / 3 : ℝ) * sβ * n * (K.card : ℝ) := by
            linarith only [hG''del, hE₁_amort, hE₂_amort]
        _ ≤ (5 / 2 : ℝ) * sβ * n * (U'.card : ℝ) + (5 / 2 : ℝ) * sβ * n * (K.card : ℝ) := by
            have h0 : 0 ≤ sβ * n * (K.card : ℝ) :=
              mul_nonneg (mul_nonneg (le_of_lt hsβ_pos) (le_of_lt hn_pos)) (Nat.cast_nonneg _)
            linarith only [h0]
        _ = (5 / 2 : ℝ) * sβ * n * (U.card : ℝ) := by
            rw [← mul_add, hU_split]

/-- **Nearly transitive graph cleanup**:
any finite graph $H$ on $n$ vertices with non-edge common-neighbor fraction bounded by $\beta \ge 0$
can be made transitive by deleting at most $3\sqrt{\beta}\, n^2$ (hence at most
$\lceil 3\sqrt{\beta}\, n^2 \rceil$) edges. -/
theorem razSafra_transitive_delete_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    {β : ℝ} (hβ : 0 ≤ β) (hG : NonAdjCommonBound G β) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ IsTransitiveGraph G' ∧
      ∀ [Fintype G'.edgeSet],
        ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤
          3 * Real.sqrt β * (Fintype.card V : ℝ) ^ 2 := by
  classical
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · -- `β = 0`: `G` is already transitive!
    refine ⟨G, le_rfl, ?_, ?_⟩
    · intro u v w huv hvw huw
      by_contra hnadj
      have hb := hG u w huw hnadj
      rw [zero_mul] at hb
      have hv_mem : v ∈ Finset.univ.filter (fun x ↦ G.Adj x u ∧ G.Adj x w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.symm, hvw⟩
      have hpos : (0 : ℝ) < ((Finset.univ.filter (fun x ↦ G.Adj x u ∧ G.Adj x w)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv_mem⟩)
      linarith
    · intro _
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (fun e he ↦ by simpa using he)]
      simp
  · by_cases hβ9 : β < 1 / 9
    · obtain ⟨G', hle, htr, _, hdel⟩ :=
        exists_transitive_subgraph_on_aux G hβpos hβ9 hG (Fintype.card V) Finset.univ le_rfl
      refine ⟨G', hle, htr, ?_⟩
      intro inst'
      have heq : G.edgeFinset \ @SimpleGraph.edgeFinset V G' inst' =
          edgesIn G Finset.univ \ edgesOf G' := by
        ext e
        simp [edgesIn, edgesOf]
      rw [heq]
      rw [Finset.card_univ] at hdel
      have hnn : 0 ≤ Real.sqrt β * (Fintype.card V : ℝ) ^ 2 := by positivity
      nlinarith
    · -- `β ≥ 1 / 9`: deleting all edges suffices since `|E(G)| ≤ n^2 ≤ 3 * √β * n^2`.
      push Not at hβ9
      refine ⟨⊥, bot_le, fun _ _ _ h ↦ False.elim h, ?_⟩
      intro inst'
      have hsβ : (1 / 3 : ℝ) ≤ Real.sqrt β := by
        have h1 : Real.sqrt (1 / 9 : ℝ) ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ9
        have h2 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
          rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hedge_le : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have h1 : G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        have h2 : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
          rw [Sym2.card]
          rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
          · simp [h0]
          · rw [Nat.choose_two_right, Nat.add_sub_cancel]
            have hmul : (Fintype.card V + 1) * Fintype.card V ≤
                2 * (Fintype.card V * Fintype.card V) := by nlinarith
            omega
        have h3 : (G.edgeFinset.card : ℝ) ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℝ) :=
          Nat.cast_le.mpr (h1.trans h2)
        push_cast at h3
        nlinarith
      have hbot : G.edgeFinset \ @SimpleGraph.edgeFinset V ⊥ inst' = G.edgeFinset := by
        ext e; simp
      rw [hbot]
      nlinarith [sq_nonneg (Fintype.card V : ℝ)]

/-! ### Generic List Decoding Bound -/

/-- Number of coordinates in `ι` where two words `u, v : ι → α` agree. -/
def agreeCount {ι α : Type*} [Fintype ι] [DecidableEq α] (u v : ι → α) : ℕ :=
  (Finset.univ.filter (fun x : ι ↦ u x = v x)).card

theorem agreeCount_eq_card {ι α : Type*} [Fintype ι] [DecidableEq α] (u v : ι → α) :
    agreeCount u v = (Finset.univ.filter (fun x : ι ↦ u x = v x)).card := by rfl

/-- **Generic list decoding (Johnson-type) bound**: if $C_1, \ldots, C_m \in \Sigma^N$ have
pairwise agreement at most $\gamma N$
and each $C_i$ agrees with $R \in \Sigma^N$ on at least $\delta N$ coordinates, where $M = |\Sigma|$
and $\delta > 1/M + \sqrt{(\gamma - 1/M)(1 - 1/M)}$, then
$m \le \bigl((\delta - 1/M)^2 - (1 - 1/M)(\gamma - 1/M)\bigr)^{-1}$. -/
theorem generic_list_decoding_bound {ι α : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Nonempty α]
    {m : ℕ} (C : Fin m → ι → α) (R : ι → α) {γ δ : ℝ}
    (hγ : 0 ≤ γ)
    (hpair : ∀ i j : Fin m, i ≠ j →
      (agreeCount (C i) (C j) : ℝ) ≤ γ * (Fintype.card ι : ℝ))
    (hagree : ∀ i : Fin m,
      δ * (Fintype.card ι : ℝ) ≤ (agreeCount (C i) R : ℝ))
    (hcond :
      (1 - 1 / (Fintype.card α : ℝ)) * (γ - 1 / (Fintype.card α : ℝ)) <
        (δ - 1 / (Fintype.card α : ℝ)) ^ 2)
    (hδ_ge : 1 / (Fintype.card α : ℝ) ≤ δ) :
    (m : ℝ) ≤
      1 / ((δ - 1 / (Fintype.card α : ℝ)) ^ 2 -
        (1 - 1 / (Fintype.card α : ℝ)) * (γ - 1 / (Fintype.card α : ℝ))) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ)
  set M : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  have hden_pos : 0 < (δ - 1 / M) ^ 2 - (1 - 1 / M) * (γ - 1 / M) := sub_pos.mpr hcond
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero]
    exact div_nonneg zero_le_one (le_of_lt hden_pos)
  -- Embed each word `u : ι → α` as `vec u (x, a) = 1_{u x = a} - 1/M` in `ℝ^{ι × α}`.
  let vec (u : ι → α) (p : ι × α) : ℝ := (if u p.1 = p.2 then 1 else 0) - 1 / M
  -- Exact inner product formula: `∑ p, vec u p * vec v p = agreeCount u v - N / M`.
  have hdot : ∀ u v : ι → α,
      ∑ p : ι × α, vec u p * vec v p = (agreeCount u v : ℝ) - N / M := by
    intro u v
    rw [Fintype.sum_prod_type]
    have hcoord : ∀ x : ι,
        ∑ a : α, vec u (x, a) * vec v (x, a) =
          (if u x = v x then (1 : ℝ) else 0) - 1 / M := by
      intro x
      have h1 : ∀ a : α,
          vec u (x, a) * vec v (x, a) =
            (if u x = a ∧ v x = a then (1 : ℝ) else 0)
            - (1 / M) * (if u x = a then 1 else 0)
            - (1 / M) * (if v x = a then 1 else 0)
            + (1 / M) ^ 2 := by
        intro a
        by_cases hu : u x = a <;> by_cases hv : v x = a <;> simp [vec, hu, hv] <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_eq : ∀ b : α, ∑ a : α, (if b = a then (1 : ℝ) else 0) = 1 := by
        intro b; simp
      have hsum_and : ∑ a : α, (if u x = a ∧ v x = a then (1 : ℝ) else 0) =
          if u x = v x then 1 else 0 := by
        by_cases huv : u x = v x
        · simp [huv]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
          apply Finset.sum_eq_zero
          intro a _
          rw [ite_eq_right_iff]
          rintro ⟨h1, h2⟩
          exact absurd (h1.trans h2.symm) huv
      rw [hsum_and, hsum_eq (u x), hsum_eq (v x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hM_pos]
      ring
    simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_ag : ∑ x : ι, (if u x = v x then (1 : ℝ) else 0) = (agreeCount u v : ℝ) := by
      simp [agreeCount, Finset.sum_boole]
    rw [hsum_ag, mul_one_div]
  have hagree_self : ∀ u : ι → α, (agreeCount u u : ℝ) = N := by
    intro u; simp [agreeCount, N]
  -- Apply Cauchy–Schwarz to `U = ∑ i, vec (C i)` and `W = vec R`.
  let U : ι × α → ℝ := fun p ↦ ∑ i : Fin m, vec (C i) p
  let W : ι × α → ℝ := vec R
  have hCS : (∑ p : ι × α, U p * W p) ^ 2 ≤
      (∑ p : ι × α, U p ^ 2) * (∑ p : ι × α, W p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U W
  -- Evaluate `∑ p, W p ^ 2 = (1 - 1/M) * N`.
  have hWW : ∑ p : ι × α, W p ^ 2 = (1 - 1 / M) * N := by
    have h1 := hdot R R
    simp_rw [sq]
    rw [h1, hagree_self R]
    ring
  -- Lower bound `∑ p, U p * W p ≥ m * (δ - 1/M) * N`.
  have hUW : (m : ℝ) * (δ - 1 / M) * N ≤ ∑ p : ι × α, U p * W p := by
    have hswap : ∑ p : ι × α, U p * W p = ∑ i : Fin m, ∑ p : ι × α, vec (C i) p * W p := by
      simp_rw [U, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    calc (m : ℝ) * (δ - 1 / M) * N
        = ∑ _i : Fin m, ((δ - 1 / M) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin m, ∑ p : ι × α, vec (C i) p * W p := by
          apply Finset.sum_le_sum
          intro i _
          rw [hdot (C i) R]
          have h := hagree i
          have : (δ - 1 / M) * N = δ * N - N / M := by ring
          linarith
  -- Upper bound `∑ p, U p ^ 2 ≤ m * ((1 - 1/M) + (m - 1) * (γ - 1/M)) * N`.
  have hUU : ∑ p : ι × α, U p ^ 2 ≤
      (m : ℝ) * ((1 - 1 / M) + ((m : ℝ) - 1) * (γ - 1 / M)) * N := by
    have hswap :
        ∑ p : ι × α, U p ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, ∑ p : ι × α, vec (C i) p * vec (C j) p := by
      simp_rw [sq, U, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ p : ι × α, vec (C i) p * vec (C j) p
        ≤ ∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (1 - 1 / M) * N else (γ - 1 / M) * N) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [hdot (C i) (C j)]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true, hagree_self (C i)]
            exact le_of_eq (by ring)
          · simp only [hij, ite_false]
            have hp := hpair i j hij
            have : (γ - 1 / M) * N = γ * N - N / M := by ring
            linarith
      _ = (m : ℝ) * ((1 - 1 / M) + ((m : ℝ) - 1) * (γ - 1 / M)) * N := by
          have hinner : ∀ i : Fin m,
              ∑ j : Fin m, (if i = j then (1 - 1 / M) * N else (γ - 1 / M) * N) =
                (1 - 1 / M) * N + ((m : ℝ) - 1) * ((γ - 1 / M) * N) := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [ite_true]
            have hrest :
                ∑ j ∈ Finset.univ.erase i,
                  (if i = j then (1 - 1 / M) * N else (γ - 1 / M) * N) =
                ∑ _j ∈ Finset.univ.erase i, ((γ - 1 / M) * N) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
              simp [hne]
            rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Combine into the final inequality.
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h1M_nn : 0 ≤ 1 - 1 / M := by
    rw [sub_nonneg, div_le_one hM_pos]; exact hM_ge1
  have hLHS_nn : 0 ≤ (m : ℝ) * (δ - 1 / M) * N := by
    have : 0 ≤ δ - 1 / M := sub_nonneg.mpr hδ_ge
    positivity
  have hsq : ((m : ℝ) * (δ - 1 / M) * N) ^ 2 ≤ (∑ p : ι × α, U p * W p) ^ 2 :=
    sq_le_sq' (by linarith) hUW
  have hcomb :
      ((m : ℝ) * (δ - 1 / M) * N) ^ 2 ≤
        ((m : ℝ) * ((1 - 1 / M) + ((m : ℝ) - 1) * (γ - 1 / M)) * N) * ((1 - 1 / M) * N) := by
    have hWW_nn : 0 ≤ (1 - 1 / M) * N := by positivity
    rw [hWW] at hCS
    have h3 : (∑ p : ι × α, U p ^ 2) * ((1 - 1 / M) * N) ≤
        ((m : ℝ) * ((1 - 1 / M) + ((m : ℝ) - 1) * (γ - 1 / M)) * N) * ((1 - 1 / M) * N) :=
      mul_le_mul_of_nonneg_right hUU hWW_nn
    linarith
  -- Cancel `m * N^2 > 0` and isolate `m`.
  have hcancel :
      (m : ℝ) * ((δ - 1 / M) ^ 2 - (1 - 1 / M) * (γ - 1 / M)) ≤ (1 - 1 / M) * (1 - γ) := by
    have hpos_fac : 0 < (m : ℝ) * N ^ 2 := by positivity
    have hexpand :
        ((m : ℝ) * N ^ 2) * ((m : ℝ) * ((δ - 1 / M) ^ 2 - (1 - 1 / M) * (γ - 1 / M))) ≤
          ((m : ℝ) * N ^ 2) * ((1 - 1 / M) * (1 - γ)) := by
      nlinarith
    exact le_of_mul_le_mul_left hexpand hpos_fac
  have hnum_le_one : (1 - 1 / M) * (1 - γ) ≤ 1 := by
    have h1M_le : 1 - 1 / M ≤ 1 := by linarith [div_pos one_pos hM_pos]
    nlinarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness for `razSafra_transitive_delete_edges` on $K_3$ minus an edge (`Fin 3`). -/
theorem razSafra_witness_fin_three :
    ∃ G' : SimpleGraph (Fin 3),
      G' ≤ SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} ∧
      IsTransitiveGraph G' ∧
      ∀ [Fintype G'.edgeSet],
        (((SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}).edgeFinset \ G'.edgeFinset).card
          : ℝ) ≤ 3 * Real.sqrt (1 / 3) * (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  classical
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
  apply razSafra_transitive_delete_edges G (by norm_num)
  intro u w hne hnadj
  have hsub :
      Finset.univ.filter (fun v : Fin 3 ↦ G.Adj v u ∧ G.Adj v w) ⊆
        Finset.univ.erase u \ {w} := by
    intro v hv
    obtain ⟨_, hvu, hvw⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨G.ne_of_adj hvu, Finset.mem_univ v⟩, ?_⟩
    simp [G.ne_of_adj hvw]
  have hcard : (Finset.univ.filter (fun v : Fin 3 ↦ G.Adj v u ∧ G.Adj v w)).card ≤ 1 := by
    have h1 : (Finset.univ.erase u \ {w}).card = 1 := by
      have hw : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩
      have hsubw : ({w} : Finset (Fin 3)) ⊆ Finset.univ.erase u :=
        Finset.singleton_subset_iff.mpr hw
      have h2 := Finset.card_sdiff_add_card_eq_card hsubw
      have h3 : (Finset.univ.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      have h4 : ({w} : Finset (Fin 3)).card = 1 := Finset.card_singleton w
      omega
    exact (Finset.card_le_card hsub).trans (le_of_eq h1)
  have h1 : ((Finset.univ.filter (fun v : Fin 3 ↦ G.Adj v u ∧ G.Adj v w)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have h3 : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  linarith

end CslibFrontier.Combinatorics.SimpleGraph

end
