module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Dependency-Graph Elimination for Bounded-Degree Graphs

This module formalizes combinatorial elimination lemmas for finite left-degree-bounded bipartite
graphs: deleting a small subset of right vertices yields either many pairwise non-connected left
vertices or many pairwise non-connected bounded-size closed left neighborhoods.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.BipartiteDepGraph`: bipartite dependency graph between
  left vertices `L` and right vertices `R`, with right-vertex deletion, left connectedness, closed
  left neighborhoods, and neighborhood connectedness.
* `CslibFrontier.Foundations.Combinatorics.nbhdGrowthScale`: the growth transform
  `x ↦ (1 / d) * exp (32 * d ^ 4 * x ^ 2 * F (2 * d * x))` governing iterative degree-bucketing.

## Main results

* `CslibFrontier.Foundations.Combinatorics.exists_nonConnected_vertices_sharp` and
  `CslibFrontier.Foundations.Combinatorics.exists_nonConnected_vertices`: deleting a small right
  vertex set yields many pairwise non-connected left vertices.
* `CslibFrontier.Foundations.Combinatorics.exists_nonConnected_neighborhoods`: deleting a small
  right vertex set yields many pairwise non-connected bounded-size closed left neighborhoods.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open scoped BigOperators

/-- Bipartite dependency graph between left vertices `L` and right vertices `R`. -/
@[ext] structure BipartiteDepGraph (L R : Type*) where
  /-- Adjacent right vertices for each left vertex. -/
  adj : L → Finset R

namespace BipartiteDepGraph

variable {L R : Type*}

/-- `G` is `d`-left-bounded if every left vertex has at most `d` right neighbors. -/
def IsLeftBounded (G : BipartiteDepGraph L R) (d : ℕ) : Prop :=
  ∀ i : L, (G.adj i).card ≤ d

theorem isLeftBounded_iff {G : BipartiteDepGraph L R} {d : ℕ} :
    G.IsLeftBounded d ↔ ∀ i : L, (G.adj i).card ≤ d :=
  Iff.rfl

theorem IsLeftBounded.card_adj_le {G : BipartiteDepGraph L R} {d : ℕ}
    (hG : G.IsLeftBounded d) (i : L) : (G.adj i).card ≤ d :=
  hG i

/-- Deleting a subset `S ⊆ R` of right vertices and their incident edges. -/
def deleteRight [DecidableEq R] (G : BipartiteDepGraph L R) (S : Finset R) :
    BipartiteDepGraph L R where
  adj i := G.adj i \ S

@[simp] theorem deleteRight_adj [DecidableEq R] (G : BipartiteDepGraph L R) (S : Finset R)
    (i : L) : (G.deleteRight S).adj i = G.adj i \ S := by
  rfl

@[simp] theorem deleteRight_empty [DecidableEq R] (G : BipartiteDepGraph L R) :
    G.deleteRight ∅ = G := by
  ext i e; simp

theorem deleteRight_union [DecidableEq R] (G : BipartiteDepGraph L R) (S₁ S₂ : Finset R) :
    G.deleteRight (S₁ ∪ S₂) = (G.deleteRight S₁).deleteRight S₂ := by
  ext i e
  simp only [deleteRight_adj, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Right-vertex deletion preserves left-degree bounds. -/
theorem IsLeftBounded.deleteRight [DecidableEq R] {G : BipartiteDepGraph L R} {d : ℕ}
    (hG : G.IsLeftBounded d) (S : Finset R) : (G.deleteRight S).IsLeftBounded d :=
  fun i ↦ (Finset.card_le_card Finset.sdiff_subset).trans (hG i)

/-- Two left vertices are connected if they share a right neighbor. -/
def LeftConnected [DecidableEq R] (G : BipartiteDepGraph L R) (i₁ i₂ : L) : Prop :=
  (G.adj i₁ ∩ G.adj i₂).Nonempty

theorem leftConnected_iff [DecidableEq R] {G : BipartiteDepGraph L R} {i₁ i₂ : L} :
    G.LeftConnected i₁ i₂ ↔ (G.adj i₁ ∩ G.adj i₂).Nonempty :=
  Iff.rfl

/-- Closed left neighborhood `{i} ∪ {i' | adj i ∩ adj i' ≠ ∅}`. -/
def leftNbhd [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i : L) : Finset L :=
  insert i (Finset.univ.filter fun i' ↦ (G.adj i ∩ G.adj i').Nonempty)

theorem mem_leftNbhd_self [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i : L) : i ∈ G.leftNbhd i :=
  Finset.mem_insert_self i _

theorem mem_leftNbhd_iff [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {i i' : L} :
    i' ∈ G.leftNbhd i ↔ i' = i ∨ (G.adj i ∩ G.adj i').Nonempty := by
  simp [leftNbhd]

/-- Deleting right vertices shrinks closed left neighborhoods. -/
theorem leftNbhd_deleteRight_subset [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (S : Finset R) (i : L) :
    (G.deleteRight S).leftNbhd i ⊆ G.leftNbhd i := by
  intro i' hi'
  rw [mem_leftNbhd_iff] at hi' ⊢
  rcases hi' with rfl | ⟨e, he⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨e, ?_⟩
    simp only [deleteRight_adj, Finset.mem_inter, Finset.mem_sdiff] at he ⊢
    exact ⟨he.1.1, he.2.1⟩

/-- Two left neighborhoods are connected if some vertices in them share a right neighbor. -/
def NbhdConnected [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (i₁ i₂ : L) : Prop :=
  ∃ u ∈ G.leftNbhd i₁, ∃ v ∈ G.leftNbhd i₂, (G.adj u ∩ G.adj v).Nonempty

theorem nbhdConnected_iff [Fintype L] [DecidableEq L] [DecidableEq R]
    {G : BipartiteDepGraph L R} {i₁ i₂ : L} :
    G.NbhdConnected i₁ i₂ ↔
      ∃ u ∈ G.leftNbhd i₁, ∃ v ∈ G.leftNbhd i₂, (G.adj u ∩ G.adj v).Nonempty :=
  Iff.rfl

/-- Right degree of a right vertex `e ∈ R`. -/
def rightDeg [Fintype L] [DecidableEq R] (G : BipartiteDepGraph L R) (e : R) : ℕ :=
  (Finset.univ.filter fun i : L ↦ e ∈ G.adj i).card

theorem rightDeg_eq_card_filter [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (e : R) :
    G.rightDeg e = (Finset.univ.filter fun i : L ↦ e ∈ G.adj i).card := by
  rfl

/-- Double counting of edges in a bipartite dependency graph. -/
theorem sum_rightDeg_eq_sum_card_adj [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) :
    ∑ e ∈ Finset.univ.biUnion G.adj, G.rightDeg e = ∑ i : L, (G.adj i).card := by
  classical
  simp only [rightDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨i, h⟩, h⟩⟩

end BipartiteDepGraph

private theorem exists_maximal_nonConnected {L R : Type*} [Finite L] [DecidableEq R]
    (G : BipartiteDepGraph L R) :
    ∃ I : Finset L,
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬G.LeftConnected i₁ i₂) ∧
      (∀ w : L, (G.adj w).Nonempty → ∃ u ∈ I, G.LeftConnected w u) := by
  classical
  have := Fintype.ofFinite L
  let P : Finset L → Prop := fun I ↦ ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬G.LeftConnected i₁ i₂
  let valid : Finset (Finset L) := Finset.univ.filter P
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i₁ hi₁
    exact absurd hi₁ (Finset.notMem_empty _)
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image valid Finset.card hvalid_ne
  have hIP : P I := (Finset.mem_filter.mp hI_mem).2
  refine ⟨I, hIP, fun w hw ↦ ?_⟩
  by_cases hwI : w ∈ I
  · exact ⟨w, hwI, BipartiteDepGraph.leftConnected_iff.mpr (by simpa using hw)⟩
  · by_contra hno
    push Not at hno
    have hIns : P (insert w I) := by
      intro i₁ hi₁ i₂ hi₂ hne
      rcases Finset.mem_insert.mp hi₁ with rfl | hi₁' <;>
        rcases Finset.mem_insert.mp hi₂ with rfl | hi₂'
      · exact absurd rfl hne
      · exact hno i₂ hi₂'
      · intro hconn
        apply hno i₁ hi₁'
        rw [BipartiteDepGraph.leftConnected_iff] at hconn ⊢
        simpa [Finset.inter_comm] using hconn
      · exact hIP i₁ hi₁' i₂ hi₂' hne
    have hIns_mem : insert w I ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIns⟩
    have hle := hI_max (insert w I) hIns_mem
    rw [Finset.card_insert_of_notMem hwI] at hle
    omega

private noncomputable def peelStep {L R : Type*} [Finite L] [DecidableEq R]
    (G : BipartiteDepGraph L R) : ℕ → Finset R × Finset L
  | 0 => (∅, (exists_maximal_nonConnected G).choose)
  | t + 1 =>
    let prev := peelStep G t
    let U := prev.2.biUnion fun u ↦ (G.deleteRight prev.1).adj u
    let S' := prev.1 ∪ U
    (S', (exists_maximal_nonConnected (G.deleteRight S')).choose)

private theorem peelStep_spec {L R : Type*} [Finite L] [DecidableEq R]
    (G : BipartiteDepGraph L R) (t : ℕ) :
    let S := (peelStep G t).1
    let I := (peelStep G t).2
    (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).LeftConnected i₁ i₂) ∧
    (∀ w : L, ((G.deleteRight S).adj w).Nonempty →
      ∃ u ∈ I, (G.deleteRight S).LeftConnected w u) := by
  cases t with
  | zero =>
    simpa only [peelStep, BipartiteDepGraph.deleteRight_empty] using
      (exists_maximal_nonConnected G).choose_spec
  | succ t =>
    exact (exists_maximal_nonConnected
      (G.deleteRight ((peelStep G t).1 ∪ (peelStep G t).2.biUnion fun u ↦
        (G.deleteRight (peelStep G t).1).adj u))).choose_spec

private theorem peelStep_card_adj_le {L R : Type*} [Finite L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {d : ℕ} (hG : G.IsLeftBounded d) :
    ∀ t (w : L), ((G.deleteRight (peelStep G t).1).adj w).card ≤ d - t
  | 0, w => by
    simpa only [peelStep, BipartiteDepGraph.deleteRight_empty, Nat.sub_zero] using hG.card_adj_le w
  | t + 1, w => by
    have ih := peelStep_card_adj_le G hG t w
    set S := (peelStep G t).1
    set I := (peelStep G t).2
    set U := I.biUnion fun u ↦ (G.deleteRight S).adj u
    have hrew : (G.deleteRight (peelStep G (t + 1)).1).adj w = G.adj w \ (S ∪ U) := by
      simp [peelStep, S, I, U]
    rw [hrew]
    by_cases hw : ((G.deleteRight S).adj w).Nonempty
    · obtain ⟨u, huI, hconn⟩ := (peelStep_spec G t).2 w hw
      obtain ⟨e, he⟩ := BipartiteDepGraph.leftConnected_iff.mp hconn
      have he_w : e ∈ (G.deleteRight S).adj w := (Finset.mem_inter.mp he).1
      have he_U : e ∈ U := Finset.mem_biUnion.mpr ⟨u, huI, (Finset.mem_inter.mp he).2⟩
      have hsub : G.adj w \ (S ∪ U) ⊆ ((G.deleteRight S).adj w).erase e := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
        rw [Finset.mem_erase, BipartiteDepGraph.deleteRight_adj]
        exact ⟨fun hxe ↦ hx.2.2 (hxe ▸ he_U), Finset.mem_sdiff.mpr ⟨hx.1, hx.2.1⟩⟩
      have hcard : (G.adj w \ (S ∪ U)).card ≤ ((G.deleteRight S).adj w).card - 1 := by
        calc (G.adj w \ (S ∪ U)).card
            ≤ (((G.deleteRight S).adj w).erase e).card := Finset.card_le_card hsub
          _ = ((G.deleteRight S).adj w).card - 1 := Finset.card_erase_of_mem he_w
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hw
      have hemp : G.adj w \ (S ∪ U) = ∅ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Finset.notMem_empty, iff_false,
          not_and]
        intro hx hnotS _
        have : x ∈ (G.deleteRight S).adj w := by
          rw [BipartiteDepGraph.deleteRight_adj]
          exact Finset.mem_sdiff.mpr ⟨hx, hnotS⟩
        rw [hw] at this
        exact Finset.notMem_empty x this
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

private theorem peelStep_card_S_succ_le {L R : Type*} [Finite L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {d : ℕ} (hG : G.IsLeftBounded d) (t : ℕ) :
    ((peelStep G (t + 1)).1).card ≤ ((peelStep G t).1).card + d * ((peelStep G t).2).card := by
  set S := (peelStep G t).1
  set I := (peelStep G t).2
  set U := I.biUnion fun u ↦ (G.deleteRight S).adj u
  have hU : U.card ≤ d * I.card := by
    calc U.card
        ≤ ∑ u ∈ I, ((G.deleteRight S).adj u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ I, d := Finset.sum_le_sum fun u _ ↦ (hG.deleteRight S).card_adj_le u
      _ = I.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = d * I.card := Nat.mul_comm _ _
  calc (S ∪ U).card ≤ S.card + U.card := Finset.card_union_le S U
    _ ≤ S.card + d * I.card := Nat.add_le_add_left hU _

/-- Sharp vertex-elimination lemma for `d`-left-bounded bipartite graphs: for `β ≥ 1` and
`lam ≥ (1 + d * β) ^ d`, deleting some right-vertex set `S` yields a pairwise non-connected left
set `I` with `|S| ≤ |I| / β` and `|I| ≥ |L| / lam`. -/
theorem exists_nonConnected_vertices_sharp {L R : Type*} [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {d : ℕ} (hG : G.IsLeftBounded d)
    {β lam : ℝ} (hβ : 1 ≤ β) (hlam_pos : 0 < lam) (hlam : (1 + (d : ℝ) * β) ^ d ≤ lam) :
    ∃ (S : Finset R) (I : Finset L),
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).LeftConnected i₁ i₂) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / β ∧
      (Fintype.card L : ℝ) / lam ≤ (I.card : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card L) with hL0 | hLpos
  · refine ⟨∅, ∅, by simp, by simp, ?_⟩; simp [hL0]
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr hLpos
  by_contra hno
  push Not at hno
  have hfail (t : ℕ) :
      ((peelStep G t).2.card : ℝ) <
        β * ((peelStep G t).1.card : ℝ) + (Fintype.card L : ℝ) / lam := by
    have h1 := hno (peelStep G t).1 (peelStep G t).2 (peelStep_spec G t).1
    by_cases hS : ((peelStep G t).1.card : ℝ) ≤ ((peelStep G t).2.card : ℝ) / β
    · have h2 := h1 hS
      have hnn : 0 ≤ β * ((peelStep G t).1.card : ℝ) := by positivity
      linarith
    · push Not at hS
      have h2 : ((peelStep G t).2.card : ℝ) < β * ((peelStep G t).1.card : ℝ) := by
        have := (div_lt_iff₀ hβ_pos).mp hS; linarith
      have hpos : 0 < (Fintype.card L : ℝ) / lam := div_pos hL_pos hlam_pos
      linarith
  let A : ℕ → ℝ := fun t ↦ ((peelStep G t).1.card : ℝ) + (Fintype.card L : ℝ) / (β * lam)
  have hA_bound : ∀ t : ℕ, A t ≤ (1 + (d : ℝ) * β) ^ t * ((Fintype.card L : ℝ) / (β * lam)) := by
    intro t
    induction t with
    | zero => simp [A, peelStep]
    | succ t ih =>
      have hstep : ((peelStep G (t + 1)).1.card : ℝ) ≤
          ((peelStep G t).1.card : ℝ) + (d : ℝ) * ((peelStep G t).2.card : ℝ) := by
        exact_mod_cast peelStep_card_S_succ_le G hG t
      have hfail_t : ((peelStep G t).2.card : ℝ) ≤ β * A t := by
        have hf := (hfail t).le
        have hrew : β * A t = β * ((peelStep G t).1.card : ℝ) + (Fintype.card L : ℝ) / lam := by
          dsimp only [A]; field_simp
        linarith
      have hA_succ : A (t + 1) ≤ (1 + (d : ℝ) * β) * A t := by
        dsimp only [A] at hfail_t ⊢
        have hmul : (d : ℝ) * ((peelStep G t).2.card : ℝ) ≤ (d : ℝ) * (β * A t) :=
          mul_le_mul_of_nonneg_left hfail_t (Nat.cast_nonneg d)
        dsimp only [A] at hmul
        nlinarith
      calc A (t + 1)
          ≤ (1 + (d : ℝ) * β) * A t := hA_succ
        _ ≤ (1 + (d : ℝ) * β) * ((1 + (d : ℝ) * β) ^ t * ((Fintype.card L : ℝ) / (β * lam))) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 + (d : ℝ) * β) ^ (t + 1) * ((Fintype.card L : ℝ) / (β * lam)) := by
            rw [pow_succ]; ring
  have hzero_d : ∀ w : L, (G.deleteRight (peelStep G d).1).adj w = ∅ := by
    intro w
    have hcard := peelStep_card_adj_le G hG d w
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hcard
    exact hcard
  have huniv_nc :
      ∀ i₁ ∈ (Finset.univ : Finset L), ∀ i₂ ∈ (Finset.univ : Finset L), i₁ ≠ i₂ →
        ¬(G.deleteRight (peelStep G d).1).LeftConnected i₁ i₂ := by
    intro i₁ _ i₂ _ _ hconn
    obtain ⟨e, he⟩ := BipartiteDepGraph.leftConnected_iff.mp hconn
    rw [Finset.mem_inter, hzero_d i₁] at he
    exact Finset.notMem_empty e he.1
  have hS_d_le : ((peelStep G d).1.card : ℝ) < (Fintype.card L : ℝ) / β := by
    have hAd_le : A d ≤ (Fintype.card L : ℝ) / β := by
      calc A d ≤ (1 + (d : ℝ) * β) ^ d * ((Fintype.card L : ℝ) / (β * lam)) := hA_bound d
        _ ≤ lam * ((Fintype.card L : ℝ) / (β * lam)) :=
            mul_le_mul_of_nonneg_right hlam (by positivity)
        _ = (Fintype.card L : ℝ) / β := by field_simp
    have hpos : 0 < (Fintype.card L : ℝ) / (β * lam) := by positivity
    dsimp only [A] at hAd_le
    linarith
  have hlam_ge_one : 1 ≤ lam := by
    have h1 : (1 : ℝ) ≤ 1 + (d : ℝ) * β := by
      have : (0 : ℝ) ≤ (d : ℝ) * β := mul_nonneg (Nat.cast_nonneg d) hβ_pos.le
      linarith
    exact (one_le_pow₀ h1).trans hlam
  have hcard_univ : (Fintype.card L : ℝ) / lam ≤ ((Finset.univ : Finset L).card : ℝ) := by
    rw [Finset.card_univ]
    exact div_le_self hL_pos.le hlam_ge_one
  exact not_lt_of_ge hcard_univ
    (hno (peelStep G d).1 Finset.univ huniv_nc (by rw [Finset.card_univ]; exact hS_d_le.le))

/-- Bipartite graph elimination for pairwise non-connected left vertices. -/
theorem exists_nonConnected_vertices {L R : Type*} [Fintype L] [DecidableEq R]
    (G : BipartiteDepGraph L R) {d : ℕ} (hd : 1 ≤ d) (hG : G.IsLeftBounded d)
    {β lam : ℝ} (hβ : 1 ≤ β) (hlam : 2 * (d : ℝ) * (2 * (d : ℝ) * β + 1) ^ (2 * d) ≤ lam) :
    ∃ (S : Finset R) (I : Finset L),
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).LeftConnected i₁ i₂) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / β ∧
      (Fintype.card L : ℝ) / lam ≤ (I.card : ℝ) := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hbase : 1 + (d : ℝ) * β ≤ 2 * (d : ℝ) * β + 1 := by nlinarith
  have hpow : (1 + (d : ℝ) * β) ^ d ≤ (2 * (d : ℝ) * β + 1) ^ (2 * d) := by
    calc (1 + (d : ℝ) * β) ^ d
        ≤ (2 * (d : ℝ) * β + 1) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ ≤ (2 * (d : ℝ) * β + 1) ^ (2 * d) := pow_le_pow_right₀ (by nlinarith) (by omega)
  have hlam' : (1 + (d : ℝ) * β) ^ d ≤ lam := by
    have h2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith
    have hnn : 0 ≤ (2 * (d : ℝ) * β + 1) ^ (2 * d) := by positivity
    nlinarith
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (pow_pos (show 0 < 1 + (d : ℝ) * β by positivity) d) hlam'
  exact exists_nonConnected_vertices_sharp G hG hβ hlam_pos hlam'

/-- Growth-scale transform `x ↦ (1 / d) * exp (32 * d ^ 4 * x ^ 2 * F (2 * d * x))` governing
iterative degree-bucketing for neighborhood elimination. -/
noncomputable def nbhdGrowthScale (d : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (d : ℝ)) * Real.exp (32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x))

theorem nbhdGrowthScale_eq (d : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    nbhdGrowthScale d F x =
      (1 / (d : ℝ)) * Real.exp (32 * (d : ℝ) ^ 4 * x ^ 2 * F (2 * (d : ℝ) * x)) := by
  rfl

private theorem nbhd_key_exp_bound {d t : ℕ} {xk Fval : ℝ}
    (hd : 1 ≤ d) (hxk : 1 ≤ xk) (hFval : 1 ≤ Fval) (ht : (t : ℝ) ≤ 2 * (d : ℝ) * xk) :
    4 * (d : ℝ) ^ 2 * (1 + ((d * t : ℕ) : ℝ) * (2 * Fval)) ^ (d * t) * Fval ≤
      Real.exp (32 * (d : ℝ) ^ 4 * xk ^ 2 * Fval) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  set dt : ℝ := ((d * t : ℕ) : ℝ)
  set βstar : ℝ := 2 * Fval
  set lamstar : ℝ := (1 + dt * βstar) ^ (d * t)
  have hdt_le : dt ≤ 2 * (d : ℝ) ^ 2 * xk := by
    have : dt = (d : ℝ) * (t : ℝ) := by simp [dt]
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ (d : ℝ) by linarith)
    nlinarith
  have h1 : 4 * (d : ℝ) ^ 2 ≤ Real.exp (4 * (d : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp (4 * (d : ℝ) ^ 2)]
  have h2 : Fval ≤ Real.exp Fval := by linarith [Real.add_one_le_exp Fval]
  have h3 : lamstar ≤ Real.exp (dt * (dt * βstar)) := by
    have hbase : 1 + dt * βstar ≤ Real.exp (dt * βstar) := by
      linarith [Real.add_one_le_exp (dt * βstar)]
    calc lamstar
        ≤ (Real.exp (dt * βstar)) ^ (d * t) := pow_le_pow_left₀ (by positivity) hbase (d * t)
      _ = Real.exp (dt * (dt * βstar)) := by rw [← Real.exp_nat_mul]
  have hprod : 4 * (d : ℝ) ^ 2 * lamstar * Fval ≤
      Real.exp (4 * (d : ℝ) ^ 2 + dt * (dt * βstar) + Fval) := by
    rw [Real.exp_add, Real.exp_add]
    have h13 : 4 * (d : ℝ) ^ 2 * lamstar ≤
        Real.exp (4 * (d : ℝ) ^ 2) * Real.exp (dt * (dt * βstar)) :=
      mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    exact mul_le_mul h13 h2 (by linarith)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  have hx2 : 1 ≤ xk ^ 2 := one_le_pow₀ hxk
  have hd2 : 1 ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_real
  have hd4 : 1 ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd_real
  have hdt_sq : dt * (dt * βstar) ≤ 8 * (d : ℝ) ^ 4 * xk ^ 2 * Fval := by
    have hsq : dt ^ 2 ≤ (2 * (d : ℝ) ^ 2 * xk) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdt_le 2
    have hmul := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ βstar by positivity)
    have hrew1 : dt ^ 2 * βstar = dt * (dt * βstar) := by ring
    have hrew2 : (2 * (d : ℝ) ^ 2 * xk) ^ 2 * βstar = 8 * (d : ℝ) ^ 4 * xk ^ 2 * Fval := by
      dsimp only [βstar]; ring
    linarith
  have hd2_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 * xk ^ 2 * Fval := by
    have h1' : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
      have : (d : ℝ) ^ 2 * 1 ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      linarith [show (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = (d : ℝ) ^ 4 by ring]
    have h2' : 1 ≤ xk ^ 2 * Fval := by nlinarith
    calc (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := h1'
      _ = (d : ℝ) ^ 4 * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) ^ 4 * (xk ^ 2 * Fval) := mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = (d : ℝ) ^ 4 * xk ^ 2 * Fval := by ring
  have hF_le : Fval ≤ (d : ℝ) ^ 4 * xk ^ 2 * Fval := by
    have h1' : 1 ≤ (d : ℝ) ^ 4 * xk ^ 2 := by nlinarith
    calc Fval = 1 * Fval := (one_mul _).symm
      _ ≤ ((d : ℝ) ^ 4 * xk ^ 2) * Fval := mul_le_mul_of_nonneg_right h1' (by linarith)
  linarith

/-- Bipartite graph elimination for pairwise non-connected bounded-size closed left
neighborhoods. -/
theorem exists_nonConnected_neighborhoods {L R : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq R] (G : BipartiteDepGraph L R) {d : ℕ} (hd : 1 ≤ d) (hG : G.IsLeftBounded d)
    {F H : ℝ → ℝ} {L₀ lam κ : ℝ}
    (hF_mono : Monotone F) (hF_ge : ∀ x, 1 ≤ x → 1 ≤ F x)
    (hL₀ : 1 ≤ L₀) (_hH_mono : Monotone H)
    (hH_ge_scale : ∀ x, L₀ ≤ x → nbhdGrowthScale d F x ≤ H x)
    (hH_ge_two : ∀ x, L₀ ≤ x → 2 * x ≤ H x)
    (hlam_ge : (d : ℝ) * H^[2 * d + 2] L₀ ≤ lam) (hlam_le_κ : lam ≤ κ) :
    ∃ (S : Finset R) (I : Finset L) (t : ℕ),
      1 ≤ t ∧ (t : ℝ) ≤ κ ∧
      (∀ i ∈ I, ((G.deleteRight S).leftNbhd i).card ≤ t) ∧
      (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ¬(G.deleteRight S).NbhdConnected i₁ i₂) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / F t ∧
      (Fintype.card L : ℝ) / lam ≤ (I.card : ℝ) := by
  classical
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  let x : ℕ → ℝ := fun k ↦ H^[k] L₀
  have hx_step (k : ℕ) : x (k + 1) = H (x k) := Function.iterate_succ_apply' H k L₀
  have hx_ge_L₀ : ∀ k, L₀ ≤ x k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [hx_step]; have := hH_ge_two (x k) ih; linarith
  have hx_mono : Monotone x := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hx_step]; have := hH_ge_two (x k) (hx_ge_L₀ k); linarith [hx_ge_L₀ k]
  have hlam_ge_one : 1 ≤ lam := by
    have : 1 ≤ x (2 * d + 2) := hL₀.trans (hx_ge_L₀ _)
    exact (by nlinarith : 1 ≤ (d : ℝ) * x (2 * d + 2)).trans hlam_ge
  have hκ_ge_one : 1 ≤ κ := hlam_ge_one.trans hlam_le_κ
  rcases Nat.eq_zero_or_pos (Fintype.card L) with hL_empty | hL_pos
  · refine ⟨∅, ∅, 1, le_rfl, by simpa using hκ_ge_one, by simp, by simp, by simp, ?_⟩
    simp [hL_empty]
  let activeR : Finset R := Finset.univ.biUnion G.adj
  let T : ℕ → Finset R := fun k ↦ activeR.filter fun e ↦ x k < (G.rightDeg e : ℝ)
  have hT_anti_le : ∀ {a b : ℕ}, a ≤ b → T b ⊆ T a := by
    intro a b hab e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, lt_of_le_of_lt (hx_mono hab) he.2⟩
  let B : Fin (2 * d + 1) → Finset R := fun k ↦ T k.1 \ T (k.1 + 1)
  have hB_disj : ∀ k₁ k₂ : Fin (2 * d + 1), k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_sdiff] at he₁ he₂
    exact he₁.2 (hT_anti_le (Nat.succ_le_of_lt hlt) he₂.1)
  let A : Fin (2 * d + 1) → Finset L := fun k ↦
    Finset.univ.filter fun i ↦ Disjoint (G.adj i) (B k)
  have hdouble : ∑ k : Fin (2 * d + 1), (Finset.univ \ A k).card ≤ d * Fintype.card L := by
    have hrew : ∑ k : Fin (2 * d + 1), (Finset.univ \ A k).card =
        ∑ i : L, (Finset.univ.filter fun k : Fin (2 * d + 1) ↦ ¬Disjoint (G.adj i) (B k)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hLHS (k : Fin (2 * d + 1)) :
          ∑ _i ∈ Finset.univ \ A k, (1 : ℕ) =
            ∑ i : L, if ¬Disjoint (G.adj i) (B k) then 1 else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp [A]
      simp_rw [hLHS]
      exact Finset.sum_comm
    rw [hrew]
    calc ∑ i : L, (Finset.univ.filter fun k : Fin (2 * d + 1) ↦ ¬Disjoint (G.adj i) (B k)).card
        ≤ ∑ i : L, (G.adj i).card := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          set Ki := Finset.univ.filter fun k : Fin (2 * d + 1) ↦ ¬Disjoint (G.adj i) (B k)
          rcases (G.adj i).eq_empty_or_nonempty with hemp | ⟨e₀, _⟩
          · have hKi : Ki = ∅ := by ext k; simp [Ki, hemp]
            rw [hKi, Finset.card_empty]; exact Nat.zero_le _
          · have hinj : ∀ k ∈ Ki, ∃ e ∈ G.adj i, e ∈ B k := fun k hk ↦
              Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
            choose f hf_adj hf_B using hinj
            refine Finset.card_le_card_of_injOn
              (fun k ↦ if h : k ∈ Ki then f k h else e₀) ?_ ?_
            · intro k hk
              have hk' : k ∈ Ki := Finset.mem_coe.mp hk
              change (if h : k ∈ Ki then f k h else e₀) ∈ G.adj i
              rw [dite_eq_left hk']; exact hf_adj k hk'
            · intro k₁ hk₁ k₂ hk₂ heq
              have hk₁' : k₁ ∈ Ki := Finset.mem_coe.mp hk₁
              have hk₂' : k₂ ∈ Ki := Finset.mem_coe.mp hk₂
              change (if h : k₁ ∈ Ki then f k₁ h else e₀) =
                (if h : k₂ ∈ Ki then f k₂ h else e₀) at heq
              rw [dite_eq_left hk₁', dite_eq_left hk₂'] at heq
              by_contra hne
              have h1 := hf_B k₁ hk₁'; rw [heq] at h1
              exact Finset.disjoint_left.mp (hB_disj k₁ k₂ hne) h1 (hf_B k₂ hk₂')
      _ ≤ ∑ _i : L, d := Finset.sum_le_sum fun i _ ↦ hG.card_adj_le i
      _ = d * Fintype.card L := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hex_k : ∃ k₀ : Fin (2 * d + 1), Fintype.card L ≤ 2 * (A k₀).card := by
    by_contra hno
    push Not at hno
    have hcomp (k : Fin (2 * d + 1)) : Fintype.card L < 2 * (Finset.univ \ A k).card := by
      have hcard_add : (A k).card + (Finset.univ \ A k).card = Fintype.card L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have := Finset.card_le_univ (A k); omega
      have := hno k; omega
    have hsum_gt : (2 * d + 1) * Fintype.card L <
        2 * ∑ k : Fin (2 * d + 1), (Finset.univ \ A k).card := by
      calc (2 * d + 1) * Fintype.card L
          = ∑ _k : Fin (2 * d + 1), Fintype.card L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ < ∑ k : Fin (2 * d + 1), 2 * (Finset.univ \ A k).card :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hcomp k
        _ = 2 * ∑ k : Fin (2 * d + 1), (Finset.univ \ A k).card := (Finset.mul_sum ..).symm
    have hle2 : 2 * ∑ k : Fin (2 * d + 1), (Finset.univ \ A k).card ≤ 2 * (d * Fintype.card L) :=
      Nat.mul_le_mul_left 2 hdouble
    have hring : (2 * d + 1) * Fintype.card L = 2 * (d * Fintype.card L) + Fintype.card L := by
      ring
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  let S₁ : Finset R := T (k₀.1 + 1)
  let G' : BipartiteDepGraph L R := G.deleteRight S₁
  have hS₁_card : (S₁.card : ℝ) * x (k₀.1 + 1) ≤ (d : ℝ) * (Fintype.card L : ℝ) := by
    have hedges : ∑ e ∈ S₁, G.rightDeg e ≤ d * Fintype.card L := by
      calc ∑ e ∈ S₁, G.rightDeg e
          ≤ ∑ e ∈ activeR, G.rightDeg e := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ i : L, (G.adj i).card := G.sum_rightDeg_eq_sum_card_adj
        _ ≤ ∑ _i : L, d := Finset.sum_le_sum fun i _ ↦ hG.card_adj_le i
        _ = d * Fintype.card L := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    calc (S₁.card : ℝ) * x (k₀.1 + 1)
        = ∑ _e ∈ S₁, x (k₀.1 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S₁, (G.rightDeg e : ℝ) :=
          Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2.le
      _ = ((∑ e ∈ S₁, G.rightDeg e : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ (d : ℝ) * (Fintype.card L : ℝ) := by exact_mod_cast hedges
  set xk := x k₀.1 with hxk_def
  have hxk_ge_one : 1 ≤ xk := hL₀.trans (hx_ge_L₀ k₀.1)
  let t : ℕ := Nat.floor (2 * (d : ℝ) * xk)
  have ht_pos : 1 ≤ t := by apply Nat.le_floor; push_cast; nlinarith
  have ht_le_real : (t : ℝ) ≤ 2 * (d : ℝ) * xk := Nat.floor_le (by positivity)
  have hnbhd_card (i : L) (hi : i ∈ A k₀) : (G'.leftNbhd i).card ≤ t := by
    have hle_real : ((G'.leftNbhd i).card : ℝ) ≤ 2 * (d : ℝ) * xk := by
      have hsub : G'.leftNbhd i ⊆
          insert i ((G'.adj i).biUnion fun e ↦ Finset.univ.filter fun i' : L ↦ e ∈ G.adj i') := by
        intro i' hi'
        rw [BipartiteDepGraph.mem_leftNbhd_iff] at hi'
        rw [Finset.mem_insert]
        rcases hi' with rfl | ⟨e, he⟩
        · exact Or.inl rfl
        · refine Or.inr (Finset.mem_biUnion.mpr ⟨e, (Finset.mem_inter.mp he).1, ?_⟩)
          have he2 : e ∈ G.adj i' \ S₁ := by
            simpa only [G', BipartiteDepGraph.deleteRight_adj] using (Finset.mem_inter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he2).1⟩
      have hcard_nat : (G'.leftNbhd i).card ≤ 1 + ∑ e ∈ G'.adj i, G.rightDeg e := by
        calc (G'.leftNbhd i).card
            ≤ (insert i ((G'.adj i).biUnion fun e ↦
                Finset.univ.filter fun i' : L ↦ e ∈ G.adj i')).card := Finset.card_le_card hsub
          _ ≤ 1 + ((G'.adj i).biUnion fun e ↦
                Finset.univ.filter fun i' : L ↦ e ∈ G.adj i').card := by
              have h1 := Finset.card_insert_le i
                ((G'.adj i).biUnion fun e ↦ Finset.univ.filter fun i' : L ↦ e ∈ G.adj i')
              omega
          _ ≤ 1 + ∑ e ∈ G'.adj i, G.rightDeg e := by
              refine Nat.add_le_add_left ?_ 1
              simpa only [BipartiteDepGraph.rightDeg_eq_card_filter] using
                (Finset.card_biUnion_le (s := G'.adj i)
                  (t := fun e ↦ Finset.univ.filter fun i' : L ↦ e ∈ G.adj i'))
      have hdeg_le : ∀ e ∈ G'.adj i, (G.rightDeg e : ℝ) ≤ xk := by
        intro e he
        rw [BipartiteDepGraph.deleteRight_adj] at he
        have he_adj : e ∈ G.adj i := (Finset.mem_sdiff.mp he).1
        have he_notS₁ : e ∉ T (k₀.1 + 1) := (Finset.mem_sdiff.mp he).2
        have he_notB : e ∉ B k₀ := Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 he_adj
        have he_notT : e ∉ T k₀.1 := fun hT ↦ he_notB (Finset.mem_sdiff.mpr ⟨hT, he_notS₁⟩)
        have he_act : e ∈ activeR := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he_adj⟩
        by_contra hgt; push Not at hgt
        exact he_notT (Finset.mem_filter.mpr ⟨he_act, hgt⟩)
      have hsum_le : ((∑ e ∈ G'.adj i, G.rightDeg e : ℕ) : ℝ) ≤ (d : ℝ) * xk := by
        rw [Nat.cast_sum]
        calc ∑ e ∈ G'.adj i, (G.rightDeg e : ℝ)
            ≤ ∑ _e ∈ G'.adj i, xk := Finset.sum_le_sum hdeg_le
          _ = ((G'.adj i).card : ℝ) * xk := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * xk :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (hG.deleteRight S₁).card_adj_le i) (by linarith)
      have hcast : ((G'.leftNbhd i).card : ℝ) ≤ 1 + ((∑ e ∈ G'.adj i, G.rightDeg e : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      nlinarith
    exact Nat.le_floor hle_real
  let J : L → Finset R := fun i ↦ (G'.leftNbhd i).biUnion G'.adj
  let Gstar : BipartiteDepGraph (A k₀) R := ⟨fun i ↦ J i.1⟩
  have hGstar_bdd : Gstar.IsLeftBounded (d * t) := by
    rw [BipartiteDepGraph.isLeftBounded_iff]
    intro ⟨i, hi⟩
    calc (J i).card ≤ ∑ u ∈ G'.leftNbhd i, (G'.adj u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G'.leftNbhd i, d := Finset.sum_le_sum fun u _ ↦ (hG.deleteRight S₁).card_adj_le u
      _ = (G'.leftNbhd i).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ t * d := Nat.mul_le_mul_right d (hnbhd_card i hi)
      _ = d * t := Nat.mul_comm _ _
  set Fval := F (2 * (d : ℝ) * xk) with hFval_def
  have hFval_ge_one : 1 ≤ Fval := hF_ge _ (by nlinarith)
  set βstar : ℝ := 2 * Fval
  have hβstar_ge : 1 ≤ βstar := by linarith
  set lamstar : ℝ := (1 + ((d * t : ℕ) : ℝ) * βstar) ^ (d * t)
  have hlamstar_pos : 0 < lamstar := by positivity
  obtain ⟨S₂, Istar, hIstar_nc, hS₂_le, hIstar_card⟩ :=
    exists_nonConnected_vertices_sharp Gstar hGstar_bdd hβstar_ge hlamstar_pos le_rfl
  have hkey_exp : 4 * (d : ℝ) ^ 2 * lamstar * Fval ≤ (d : ℝ) * x (k₀.1 + 1) := by
    have hx_next : nbhdGrowthScale d F xk ≤ x (k₀.1 + 1) := by
      rw [hx_step]; exact hH_ge_scale xk (hx_ge_L₀ k₀.1)
    have htilde : Real.exp (32 * (d : ℝ) ^ 4 * xk ^ 2 * Fval) ≤ (d : ℝ) * x (k₀.1 + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hx_next hd_pos.le
      have hsimp : (d : ℝ) * nbhdGrowthScale d F xk =
          Real.exp (32 * (d : ℝ) ^ 4 * xk ^ 2 * Fval) := by
        dsimp only [nbhdGrowthScale]; rw [← hFval_def]; field_simp
      linarith
    exact (nbhd_key_exp_bound hd hxk_ge_one hFval_ge_one ht_le_real).trans htilde
  let S : Finset R := S₁ ∪ S₂
  let I : Finset L := Istar.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card_eq : I.card = Istar.card := Finset.card_map _
  have hAk0_card : (Fintype.card L : ℝ) / 2 ≤ ((Fintype.card (A k₀)) : ℝ) := by
    rw [Fintype.card_coe]
    have hcast : (Fintype.card L : ℝ) ≤ 2 * ((A k₀).card : ℝ) := by exact_mod_cast hk₀
    linarith
  have hI_ge_half : (Fintype.card L : ℝ) / (2 * lamstar) ≤ (I.card : ℝ) := by
    rw [hI_card_eq]
    calc (Fintype.card L : ℝ) / (2 * lamstar)
        = ((Fintype.card L : ℝ) / 2) / lamstar := by ring
      _ ≤ (Fintype.card (A k₀) : ℝ) / lamstar :=
          div_le_div_of_nonneg_right hAk0_card hlamstar_pos.le
      _ ≤ (Istar.card : ℝ) := hIstar_card
  have h2lam_le_lam : 2 * lamstar ≤ lam := by
    have hxk1_le : x (k₀.1 + 1) ≤ x (2 * d + 2) := hx_mono (by omega)
    have hstep1 : 2 * lamstar ≤ 4 * (d : ℝ) ^ 2 * lamstar * Fval := by
      have hd2 : 1 ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_real
      have h2f : 2 ≤ 4 * (d : ℝ) ^ 2 * Fval := by nlinarith
      calc 2 * lamstar ≤ (4 * (d : ℝ) ^ 2 * Fval) * lamstar :=
            mul_le_mul_of_nonneg_right h2f hlamstar_pos.le
        _ = 4 * (d : ℝ) ^ 2 * lamstar * Fval := by ring
    calc 2 * lamstar ≤ 4 * (d : ℝ) ^ 2 * lamstar * Fval := hstep1
      _ ≤ (d : ℝ) * x (k₀.1 + 1) := hkey_exp
      _ ≤ (d : ℝ) * x (2 * d + 2) := mul_le_mul_of_nonneg_left hxk1_le hd_pos.le
      _ ≤ lam := hlam_ge
  have ht_le_κ : (t : ℝ) ≤ κ := by
    have h1 : 2 * xk ≤ x (k₀.1 + 1) := by rw [hx_step]; exact hH_ge_two xk (hx_ge_L₀ k₀.1)
    have h2 : x (k₀.1 + 1) ≤ x (2 * d + 2) := hx_mono (by omega)
    calc (t : ℝ) ≤ 2 * (d : ℝ) * xk := ht_le_real
      _ = (d : ℝ) * (2 * xk) := by ring
      _ ≤ (d : ℝ) * x (2 * d + 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hd_pos.le
      _ ≤ lam := hlam_ge
      _ ≤ κ := hlam_le_κ
  have hS_sub : (G.deleteRight S) = G'.deleteRight S₂ := BipartiteDepGraph.deleteRight_union G S₁ S₂
  refine ⟨S, I, t, ht_pos, ht_le_κ, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_map.mp hi
    rw [hS_sub]
    exact (Finset.card_le_card (G'.leftNbhd_deleteRight_subset S₂ i')).trans (hnbhd_card i' hi')
  · intro i₁ hi₁ i₂ hi₂ hne hconn
    obtain ⟨u, hu, v, hv, e, he⟩ := BipartiteDepGraph.nbhdConnected_iff.mp hconn
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hi₁
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hi₂
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg Subtype.val h)
    rw [hS_sub] at hu hv he
    have hu' : u ∈ G'.leftNbhd a₁.1 := G'.leftNbhd_deleteRight_subset S₂ a₁.1 hu
    have hv' : v ∈ G'.leftNbhd a₂.1 := G'.leftNbhd_deleteRight_subset S₂ a₂.1 hv
    have he_u : e ∈ G'.adj u ∧ e ∉ S₂ := by
      have h1 := (Finset.mem_inter.mp he).1
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff] at h1; exact h1
    have he_v : e ∈ G'.adj v ∧ e ∉ S₂ := by
      have h2 := (Finset.mem_inter.mp he).2
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff] at h2; exact h2
    have he₁ : e ∈ (Gstar.deleteRight S₂).adj a₁ := by
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff]
      exact ⟨Finset.mem_biUnion.mpr ⟨u, hu', he_u.1⟩, he_u.2⟩
    have he₂ : e ∈ (Gstar.deleteRight S₂).adj a₂ := by
      rw [BipartiteDepGraph.deleteRight_adj, Finset.mem_sdiff]
      exact ⟨Finset.mem_biUnion.mpr ⟨v, hv', he_v.1⟩, he_v.2⟩
    exact hIstar_nc a₁ ha₁ a₂ ha₂ ha_ne
      (BipartiteDepGraph.leftConnected_iff.mpr ⟨e, Finset.mem_inter.mpr ⟨he₁, he₂⟩⟩)
  · have hFt_pos : 0 < F t := lt_of_lt_of_le zero_lt_one (hF_ge t (by exact_mod_cast ht_pos))
    have hFt_le : F t ≤ Fval := hF_mono ht_le_real
    have hS₁_half : (S₁.card : ℝ) ≤ (I.card : ℝ) / (2 * Fval) := by
      have hx1_pos : 0 < x (k₀.1 + 1) := lt_of_lt_of_le zero_lt_one (hL₀.trans (hx_ge_L₀ _))
      have hS₁_div : (S₁.card : ℝ) ≤ (d : ℝ) * (Fintype.card L : ℝ) / x (k₀.1 + 1) :=
        (le_div_iff₀ hx1_pos).mpr hS₁_card
      have hbound : (d : ℝ) * (Fintype.card L : ℝ) / x (k₀.1 + 1) ≤
          (Fintype.card L : ℝ) / (4 * lamstar * Fval) := by
        rw [div_le_div_iff₀ hx1_pos (by positivity)]
        have hL_nn : (0 : ℝ) ≤ (Fintype.card L : ℝ) := Nat.cast_nonneg _
        have h1 : (d : ℝ) * (4 * lamstar * Fval) ≤ x (k₀.1 + 1) := by
          have := mul_le_mul_of_nonneg_left hkey_exp (inv_pos.mpr hd_pos).le
          have hL' : (d : ℝ)⁻¹ * (4 * (d : ℝ) ^ 2 * lamstar * Fval) =
              (d : ℝ) * (4 * lamstar * Fval) := by field_simp
          have hR' : (d : ℝ)⁻¹ * ((d : ℝ) * x (k₀.1 + 1)) = x (k₀.1 + 1) := by field_simp
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hL_nn
        linarith
      calc (S₁.card : ℝ) ≤ (Fintype.card L : ℝ) / (4 * lamstar * Fval) := hS₁_div.trans hbound
        _ = ((Fintype.card L : ℝ) / (2 * lamstar)) / (2 * Fval) := by ring
        _ ≤ (I.card : ℝ) / (2 * Fval) := div_le_div_of_nonneg_right hI_ge_half (by positivity)
    have hS_union : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le S₁ S₂
    calc (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hS_union
      _ ≤ (I.card : ℝ) / (2 * Fval) + (I.card : ℝ) / (2 * Fval) := by
          rw [hI_card_eq] at hS₁_half ⊢
          exact add_le_add hS₁_half hS₂_le
      _ = (I.card : ℝ) / Fval := by ring
      _ ≤ (I.card : ℝ) / F t := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFt_pos hFt_le
  · calc (Fintype.card L : ℝ) / lam
        ≤ (Fintype.card L : ℝ) / (2 * lamstar) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2lam_le_lam
      _ ≤ (I.card : ℝ) := hI_ge_half

end CslibFrontier.Foundations.Combinatorics
