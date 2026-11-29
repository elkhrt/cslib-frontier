/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alon–Hoory–Linial Irregular Moore Bound and Nonbacktracking Walks

Finite-length nonbacktracking walks in simple graphs, cycle extraction, forest path uniqueness,
and the irregular Moore bound for graphs of bounded girth:

* **Nonbacktracking walks (`NBWalk`)**: finite-length nonbacktracking walks in a `SimpleGraph`,
  cycle extraction from closed nonbacktracking walks (`exists_cycle_of_closed_nbWalk`),
  endpoint injectivity under girth `> 2t` (`nbWalk_endpoints_injective`), and path uniqueness
  in forests (`nbWalk_unique_of_isAcyclic`, `nbWalk_length_eq_dist_of_isAcyclic`).
* **Irregular Moore bound (`alon_hoory_linial_moore_bound`)**: for every finite simple graph `G`
  with no cycle of length `≤ 2t` (`t ≥ 1`) and average degree `d̄ > 2`,
  `d̄ * (d̄ - 1)^(t - 1) ≤ |V|`, together with the logarithmic average-degree corollary
  (`sum_degree_le_of_no_short_cycles`).
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open scoped BigOperators
open _root_.SimpleGraph

/-! ### Nonbacktracking walks and cycle extraction -/

/-- A nonbacktracking walk of length `t` in a simple graph `G`. -/
@[ext]
structure NBWalk {V : Type*} (G : SimpleGraph V) (t : ℕ) where
  /-- Sequence of `t + 1` vertices along the walk. -/
  vert : Fin (t + 1) → V
  /-- Consecutive vertices are adjacent in `G`. -/
  adj : ∀ s : Fin t, G.Adj (vert s.castSucc) (vert s.succ)
  /-- No immediate backtracking: `vert s ≠ vert (s + 2)` for `s + 2 ≤ t`. -/
  noBacktrack : ∀ s : Fin (t - 1), vert ⟨s.1, by omega⟩ ≠ vert ⟨s.1 + 2, by omega⟩

instance instDecidableEqNBWalk {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : ℕ) :
    DecidableEq (NBWalk G t) := fun w₁ w₂ ↦
  decidable_of_iff (w₁.vert = w₂.vert) ⟨fun h ↦ NBWalk.ext h, fun h ↦ congr_arg NBWalk.vert h⟩

instance instFintypeNBWalk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Fintype (NBWalk G t) :=
  Fintype.ofEquiv
    { f : Fin (t + 1) → V //
        (∀ s : Fin t, G.Adj (f s.castSucc) (f s.succ)) ∧
        (∀ s : Fin (t - 1), f ⟨s.1, by omega⟩ ≠ f ⟨s.1 + 2, by omega⟩) }
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun w ↦ ⟨w.vert, w.adj, w.noBacktrack⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Convenience wrapper for `NBWalk.noBacktrack` indexed by `s : ℕ` with `s + 2 ≤ t`. -/
theorem NBWalk.noBacktrack_nat {V : Type*} {G : SimpleGraph V} {t : ℕ} (w : NBWalk G t)
    (s : ℕ) (h : s + 2 ≤ t) : w.vert ⟨s, by omega⟩ ≠ w.vert ⟨s + 2, by omega⟩ :=
  w.noBacktrack ⟨s, by omega⟩

/-- Extract a contiguous subwalk `w[a..b]` of a nonbacktracking walk. -/
def NBWalk.subwalk {V : Type*} {G : SimpleGraph V} {t : ℕ} (w : NBWalk G t)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t) : NBWalk G (b - a) where
  vert := fun i ↦ w.vert ⟨a + i.1, by omega⟩
  adj := fun s ↦ by
    have h := w.adj ⟨a + s.1, by omega⟩
    exact h
  noBacktrack := fun s ↦ w.noBacktrack_nat (a + s.1) (by omega)

@[simp]
theorem NBWalk.subwalk_vert {V : Type*} {G : SimpleGraph V} {t : ℕ} (w : NBWalk G t)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t) (i : Fin (b - a + 1)) :
    (w.subwalk a b hab hb).vert i = w.vert ⟨a + i.1, by omega⟩ := by
  unfold NBWalk.subwalk; rfl

/-- Reverse a nonbacktracking walk. -/
def NBWalk.reverse {V : Type*} {G : SimpleGraph V} {t : ℕ} (w : NBWalk G t) : NBWalk G t where
  vert := fun i ↦ w.vert ⟨t - i.1, by omega⟩
  adj := fun s ↦ by
    have h := (w.adj ⟨t - (s.1 + 1), by omega⟩).symm
    have h1 : (⟨t - (s.1 + 1), by omega⟩ : Fin t).succ = ⟨t - s.castSucc.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨t - (s.1 + 1), by omega⟩ : Fin t).castSucc = ⟨t - s.succ.1, by omega⟩ :=
      Fin.ext rfl
    rw [h1, h2] at h
    exact h
  noBacktrack := fun s ↦ by
    have h := (w.noBacktrack_nat (t - (s.1 + 2)) (by omega)).symm
    have h1 : (⟨t - (s.1 + 2) + 2, by omega⟩ : Fin (t + 1)) = ⟨t - s.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1] at h
    exact h

/-- Drop the first edge of a positive-length nonbacktracking walk. -/
private def NBWalk.tail {V : Type*} {G : SimpleGraph V} {t : ℕ} (w : NBWalk G (t + 1)) :
    NBWalk G t where
  vert := fun i ↦ w.vert i.succ
  adj := fun s ↦ w.adj s.succ
  noBacktrack := fun s ↦ by
    have h := w.noBacktrack_nat (s.1 + 1) (by omega)
    have h1 : (⟨s.1 + 1, by omega⟩ : Fin (t + 2)) = (⟨s.1, by omega⟩ : Fin (t + 1)).succ :=
      Fin.ext rfl
    have h2 : (⟨s.1 + 1 + 2, by omega⟩ : Fin (t + 2)) = (⟨s.1 + 2, by omega⟩ : Fin (t + 1)).succ :=
      Fin.ext rfl
    rw [h1, h2] at h
    exact h

/-- Convert a `NBWalk G t` to a `SimpleGraph.Walk`. -/
def NBWalk.toWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {t : ℕ} (w : NBWalk G t), G.Walk (w.vert 0) (w.vert ⟨t, Nat.lt_succ_self t⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | t + 1, w =>
      SimpleGraph.Walk.cons (Fin.castSucc_zero (n := t + 1) ▸ w.adj 0)
        (w.tail.toWalk.copy
          (show w.tail.vert 0 = w.vert (0 : Fin (t + 1)).succ from rfl)
          (show w.tail.vert ⟨t, Nat.lt_succ_self t⟩ = w.vert ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
            from rfl))

theorem NBWalk.toWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ {t : ℕ} (w : NBWalk G t), w.toWalk.length = t
  | 0, _ => rfl
  | _ + 1, w => by
      simp only [NBWalk.toWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
      exact congr_arg (· + 1) w.tail.toWalk_length

theorem NBWalk.toWalk_support {V : Type*} {G : SimpleGraph V} :
    ∀ {t : ℕ} (w : NBWalk G t),
      w.toWalk.support = (List.finRange (t + 1)).map w.vert
  | 0, w => by
      simp [NBWalk.toWalk, List.finRange]
  | _ + 1, w => by
      simp only [NBWalk.toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy]
      rw [w.tail.toWalk_support]
      conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl

theorem NBWalk.toWalk_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {t : ℕ} (w : NBWalk G t),
      w.toWalk.edges = (List.finRange t).map (fun s : Fin t ↦ s(w.vert s.castSucc, w.vert s.succ))
  | 0, _ => by simp [NBWalk.toWalk]
  | _ + 1, w => by
      simp only [NBWalk.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy]
      rw [w.tail.toWalk_edges, List.finRange_succ, List.map_cons, List.map_map]
      rfl

/-- Predicate stating that `G` has a simple cycle of length at most `m`. -/
def HasShortCycle {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length ≤ m

/-- Characterization of `HasShortCycle`. -/
theorem hasShortCycle_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    HasShortCycle G m ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length ≤ m :=
  Iff.rfl

/-- Any closed nonbacktracking walk of length `L ≥ 1` (`w.vert 0 = w.vert L`) yields a simple
cycle of length at most `L`. -/
theorem exists_cycle_of_closed_nbWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (w : NBWalk G L), 1 ≤ L → w.vert 0 = w.vert ⟨L, Nat.lt_succ_self L⟩ →
      HasShortCycle G L := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
      intro w hL hclosed
      have hL_ne1 : L ≠ 1 := by
        intro h1; subst h1
        have hadj := w.adj ⟨0, by omega⟩
        exact G.loopless.irrefl _ (hclosed ▸ hadj)
      have hL_ne2 : L ≠ 2 := by
        intro h2; subst h2
        exact w.noBacktrack_nat 0 le_rfl hclosed
      have hL3 : 3 ≤ L := by omega
      by_cases hrep : ∃ (a b : ℕ) (_ : a < b) (_ : b ≤ L),
          (a ≠ 0 ∨ b ≠ L) ∧ w.vert ⟨a, by omega⟩ = w.vert ⟨b, by omega⟩
      · obtain ⟨a, b, hab, hbL, hne, heq⟩ := hrep
        have hlt : b - a < L := by omega
        have hge : 1 ≤ b - a := by omega
        let w' := w.subwalk a b hab.le hbL
        have hcl' : w'.vert 0 = w'.vert ⟨b - a, Nat.lt_succ_self _⟩ := by
          calc w'.vert 0 = w.vert ⟨a, by omega⟩ := rfl
            _ = w.vert ⟨b, by omega⟩ := heq
            _ = w'.vert ⟨b - a, Nat.lt_succ_self _⟩ :=
                congr_arg w.vert (Fin.ext (by dsimp; omega))
        obtain ⟨u, p, hcyc, hlen⟩ := ih (b - a) hlt w' hge hcl'
        exact ⟨u, p, hcyc, hlen.trans (by omega)⟩
      · push Not at hrep
        let p : G.Walk (w.vert 0) (w.vert 0) := w.toWalk.copy rfl hclosed.symm
        have hplen : p.length = L := by
          simpa [p] using w.toWalk_length
        have hsupp : p.support = (List.finRange (L + 1)).map w.vert := by
          simpa [p] using w.toWalk_support
        have htail_nodup : p.support.tail.Nodup := by
          rw [hsupp, List.finRange_succ, List.map_cons, List.tail_cons, List.map_map]
          rw [List.nodup_map_iff_inj_on (List.nodup_finRange L)]
          intro i _ j _ hij
          simp only [Function.comp_apply] at hij
          by_contra hne_ij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
          · exact hrep (i.1 + 1) (j.1 + 1) (by omega) (by omega) (Or.inl (by omega)) hij
          · exact hrep (j.1 + 1) (i.1 + 1) (by omega) (by omega) (Or.inl (by omega)) hij.symm
        have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
          intro hnil
          have := congr_arg SimpleGraph.Walk.length hnil
          rw [hplen, SimpleGraph.Walk.length_nil] at this
          omega
        have htrail : p.IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def]
          have hedges : p.edges = (List.finRange L).map
              (fun s : Fin L ↦ s(w.vert s.castSucc, w.vert s.succ)) := by
            simpa [p] using w.toWalk_edges
          rw [hedges, List.nodup_map_iff_inj_on (List.nodup_finRange L)]
          intro i _ j _ hij
          by_contra hne_ij
          have hpair : ∀ (a b : Fin L), a.1 < b.1 →
              s(w.vert a.castSucc, w.vert a.succ) ≠ s(w.vert b.castSucc, w.vert b.succ) := by
            intro a b hab heq_e
            rw [Sym2.eq_iff] at heq_e
            rcases heq_e with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hrep a.1 b.1 hab (by omega) (Or.inr (by omega)) h1
            · by_cases ha0 : a.1 = 0
              · have hb1 : b.1 + 1 = L := by
                  by_contra hneL
                  have h1' : w.vert ⟨0, by omega⟩ = w.vert ⟨b.1 + 1, by omega⟩ := by
                    convert h1 using 2
                    · exact Fin.ext (by simp [Fin.val_castSucc, ha0])
                    · exact Fin.ext (by simp [Fin.val_succ])
                  exact hrep 0 (b.1 + 1) (by omega) (by omega) (Or.inr hneL) h1'
                have hb0 : 1 = b.1 := by
                  by_contra h1b
                  have h2' : w.vert ⟨1, by omega⟩ = w.vert ⟨b.1, by omega⟩ := by
                    convert h2 using 2
                    · exact Fin.ext (by simp [Fin.val_succ, ha0])
                    · exact Fin.ext (by simp [Fin.val_castSucc])
                  rcases lt_or_gt_of_ne h1b with hlt' | hgt'
                  · exact hrep 1 b.1 hlt' (by omega) (Or.inl (by omega)) h2'
                  · exact hrep b.1 1 hgt' (by omega) (Or.inr (by omega)) h2'.symm
                omega
              · have h1' : w.vert ⟨a.1, by omega⟩ = w.vert ⟨b.1 + 1, by omega⟩ := by
                  convert h1 using 2
                  · exact Fin.ext (by simp [Fin.val_castSucc])
                  · exact Fin.ext (by simp [Fin.val_succ])
                exact hrep a.1 (b.1 + 1) (by omega) (by omega) (Or.inl ha0) h1'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
          · exact hpair i j hlt hij
          · exact hpair j i hgt hij.symm
        have hcyc : p.IsCycle :=
          SimpleGraph.Walk.IsCycle.mk (SimpleGraph.Walk.IsCircuit.mk htrail hp_ne_nil) htail_nodup
        exact ⟨w.vert 0, p, hcyc, hplen.le⟩

/-- Concatenate two nonbacktracking walks `w₁` (length `L₁`) and `w₂` (length `L₂`) that meet at
`w₁ L₁ = w₂ 0` without backtracking at the junction. -/
def NBWalk.append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : ℕ}
    (w₁ : NBWalk G L₁) (w₂ : NBWalk G L₂)
    (hmeet : w₁.vert ⟨L₁, Nat.lt_succ_self L₁⟩ = w₂.vert 0)
    (hnb : ∀ (h1 : 1 ≤ L₁) (h2 : 1 ≤ L₂),
      w₁.vert ⟨L₁ - 1, by omega⟩ ≠ w₂.vert ⟨1, by omega⟩) :
    NBWalk G (L₁ + L₂) where
  vert := fun i ↦
    if hi : i.1 ≤ L₁ then w₁.vert ⟨i.1, by omega⟩ else w₂.vert ⟨i.1 - L₁, by omega⟩
  adj := fun s ↦ by
    by_cases h1 : s.1 + 1 ≤ L₁
    · have h0 : s.1 ≤ L₁ := by omega
      have hc0 : s.castSucc.1 ≤ L₁ := by simp [Fin.val_castSucc, h0]
      have hc1 : s.succ.1 ≤ L₁ := by simp [Fin.val_succ, h1]
      simp only [hc0, hc1, ↓reduceDIte]
      exact w₁.adj ⟨s.1, by omega⟩
    · by_cases h0 : s.1 = L₁
      · have hc0 : s.castSucc.1 ≤ L₁ := by simp [Fin.val_castSucc, h0]
        have hc1 : ¬ s.succ.1 ≤ L₁ := by simp [Fin.val_succ, h1]
        simp only [hc0, hc1, ↓reduceDIte]
        have hL1 : (⟨s.castSucc.1, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, Nat.lt_succ_self L₁⟩ :=
          Fin.ext (by simp [Fin.val_castSucc, h0])
        have h1' : (⟨s.succ.1 - L₁, by omega⟩ : Fin (L₂ + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ, h0])
        rw [hL1, hmeet, h1']
        exact w₂.adj ⟨0, by omega⟩
      · have hc0 : ¬ s.castSucc.1 ≤ L₁ := by simp [Fin.val_castSucc]; omega
        have hc1 : ¬ s.succ.1 ≤ L₁ := by simp [Fin.val_succ, h1]
        simp only [hc0, hc1, ↓reduceDIte]
        have h2 := w₂.adj ⟨s.1 - L₁, by omega⟩
        have h2a : (⟨s.1 - L₁, by omega⟩ : Fin L₂).castSucc = ⟨s.castSucc.1 - L₁, by omega⟩ :=
          Fin.ext rfl
        have h2b : (⟨s.1 - L₁, by omega⟩ : Fin L₂).succ = ⟨s.succ.1 - L₁, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2a, h2b] at h2
        exact h2
  noBacktrack := fun s ↦ by
    by_cases h2 : s.1 + 2 ≤ L₁
    · have h0 : s.1 ≤ L₁ := by omega
      simp only [h0, h2, ↓reduceDIte]
      exact w₁.noBacktrack_nat s.1 h2
    · by_cases h1 : s.1 + 1 = L₁
      · have h0 : s.1 ≤ L₁ := by omega
        simp only [h0, h2, ↓reduceDIte]
        have heq1 : (⟨s.1, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁ - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨s.1 + 2 - L₁, by omega⟩ : Fin (L₂ + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
        exact hnb (by omega) (by omega)
      · by_cases h0 : s.1 = L₁
        · have h0le : s.1 ≤ L₁ := by omega
          simp only [h0le, h2, ↓reduceDIte]
          have heq1 : (⟨s.1, by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, Nat.lt_succ_self L₁⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨s.1 + 2 - L₁, by omega⟩ : Fin (L₂ + 1)) = ⟨2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1, hmeet, heq2]
          exact w₂.noBacktrack_nat 0 (by omega)
        · have h0gt : ¬ s.1 ≤ L₁ := by omega
          simp only [h0gt, h2, ↓reduceDIte]
          have hnb2 := w₂.noBacktrack_nat (s.1 - L₁) (by omega)
          have heq2 : (⟨s.1 - L₁ + 2, by omega⟩ : Fin (L₂ + 1)) =
              ⟨s.1 + 2 - L₁, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq2] at hnb2
          exact hnb2

/-- Two distinct nonbacktracking walks `w₁` (length `L₁`) and `w₂` (length `L₂`) sharing both
start and end vertices produce a simple cycle of length at most `L₁ + L₂`. -/
theorem exists_cycle_of_distinct_nbWalks {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : ℕ} (w₁ : NBWalk G L₁) (w₂ : NBWalk G L₂)
    (hstart : w₁.vert 0 = w₂.vert 0)
    (hend : w₁.vert ⟨L₁, Nat.lt_succ_self L₁⟩ = w₂.vert ⟨L₂, Nat.lt_succ_self L₂⟩)
    (hne : L₁ ≠ L₂ ∨ ∃ (i : ℕ) (h1 : i ≤ L₁) (h2 : i ≤ L₂),
      w₁.vert ⟨i, by omega⟩ ≠ w₂.vert ⟨i, by omega⟩) :
    HasShortCycle G (L₁ + L₂) := by
  classical
  by_cases hdiv : ∃ (k : ℕ) (_ : k ≤ L₁) (_ : k ≤ L₂),
      w₁.vert ⟨k, by omega⟩ ≠ w₂.vert ⟨k, by omega⟩
  · let P : ℕ → Prop := fun k ↦ ∃ (h1 : k ≤ L₁) (h2 : k ≤ L₂),
      w₁.vert ⟨k, by omega⟩ ≠ w₂.vert ⟨k, by omega⟩
    have hexP : ∃ k, P k := by obtain ⟨k, h1, h2, h⟩ := hdiv; exact ⟨k, h1, h2, h⟩
    let k₀ := Nat.find hexP
    have hk₀ : P k₀ := Nat.find_spec hexP
    obtain ⟨hk1, hk2, hne_k0⟩ := hk₀
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      have h0' : w₁.vert ⟨k₀, by omega⟩ = w₂.vert ⟨k₀, by omega⟩ := by
        convert hstart using 2 <;> exact Fin.ext (by dsimp; omega)
      exact hne_k0 h0'
    let a := k₀ - 1
    have ha_eq : w₁.vert ⟨a, by omega⟩ = w₂.vert ⟨a, by omega⟩ := by
      by_contra hne_a
      have hmin := Nat.find_min hexP (show a < k₀ by omega)
      exact hmin ⟨by omega, by omega, hne_a⟩
    let Q : ℕ → Prop := fun b ↦ ∃ (_ : a < b) (_ : b ≤ L₁),
      ∃ (b' : ℕ) (_ : a < b') (_ : b' ≤ L₂), w₁.vert ⟨b, by omega⟩ = w₂.vert ⟨b', by omega⟩
    have hexQ : ∃ b, Q b := ⟨L₁, by omega, le_rfl, L₂, by omega, le_rfl, hend⟩
    let b := Nat.find hexQ
    obtain ⟨hab, hbL1, b', hab', hb'L2, heqb⟩ := Nat.find_spec hexQ
    by_cases hjm : w₁.vert ⟨b - 1, by omega⟩ = w₂.vert ⟨b' - 1, by omega⟩
    · by_cases hb1 : a < b - 1
      · by_cases hb'1 : a < b' - 1
        · exfalso
          exact Nat.find_min hexQ (show b - 1 < b by omega)
            ⟨hb1, by omega, b' - 1, hb'1, by omega, hjm⟩
        · have hb'eq : b' - 1 = a := by omega
          have hcl : w₁.vert ⟨a, by omega⟩ = w₁.vert ⟨b - 1, by omega⟩ := by
            have h2' : w₂.vert ⟨b' - 1, by omega⟩ = w₂.vert ⟨a, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [ha_eq, ← h2', hjm]
          let sub := w₁.subwalk a (b - 1) (by omega) (by omega)
          have hsub_cl : sub.vert 0 = sub.vert ⟨(b - 1) - a, Nat.lt_succ_self _⟩ := by
            simp only [sub, NBWalk.subwalk]
            have hR : (⟨a + ((b - 1) - a), by omega⟩ : Fin (L₁ + 1)) = ⟨b - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hR]; exact hcl
          obtain ⟨u, p, hcyc, hlen⟩ := exists_cycle_of_closed_nbWalk sub (by omega) hsub_cl
          exact ⟨u, p, hcyc, hlen.trans (by omega)⟩
      · have hbeq : b - 1 = a := by omega
        by_cases hb'1 : a < b' - 1
        · have hcl : w₂.vert ⟨a, by omega⟩ = w₂.vert ⟨b' - 1, by omega⟩ := by
            have h1' : w₁.vert ⟨b - 1, by omega⟩ = w₁.vert ⟨a, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [← ha_eq, ← h1', hjm]
          let sub := w₂.subwalk a (b' - 1) (by omega) (by omega)
          have hsub_cl : sub.vert 0 = sub.vert ⟨(b' - 1) - a, Nat.lt_succ_self _⟩ := by
            simp only [sub, NBWalk.subwalk]
            have hR : (⟨a + ((b' - 1) - a), by omega⟩ : Fin (L₂ + 1)) = ⟨b' - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hR]; exact hcl
          obtain ⟨u, p, hcyc, hlen⟩ := exists_cycle_of_closed_nbWalk sub (by omega) hsub_cl
          exact ⟨u, p, hcyc, hlen.trans (by omega)⟩
        · exfalso
          have hb_eq_k0 : b = k₀ := by omega
          have hb'_eq_k0 : b' = k₀ := by omega
          have hcontra : w₁.vert ⟨k₀, by omega⟩ = w₂.vert ⟨k₀, by omega⟩ := by
            convert heqb using 2 <;> exact Fin.ext (by dsimp; omega)
          exact hne_k0 hcontra
    · let p₁ := w₁.subwalk a b (by omega) hbL1
      let p₂ := (w₂.subwalk a b' (by omega) hb'L2).reverse
      have hmeet : p₁.vert ⟨b - a, Nat.lt_succ_self _⟩ = p₂.vert 0 := by
        simp only [p₁, p₂, NBWalk.subwalk, NBWalk.reverse]
        convert heqb using 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
      have hnb_junc : ∀ (_ : 1 ≤ b - a) (_ : 1 ≤ b' - a),
          p₁.vert ⟨(b - a) - 1, by omega⟩ ≠ p₂.vert ⟨1, by omega⟩ := by
        intro _ _
        simp only [p₁, p₂, NBWalk.subwalk, NBWalk.reverse]
        convert hjm using 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
      let cyc := p₁.append p₂ hmeet hnb_junc
      have hcl : cyc.vert 0 = cyc.vert ⟨(b - a) + (b' - a), Nat.lt_succ_self _⟩ := by
        have hnot : ¬ (b - a) + (b' - a) ≤ b - a := by omega
        simp only [cyc, NBWalk.append, Fin.val_zero, Nat.zero_le, ↓reduceDIte, hnot]
        simp only [p₁, p₂, NBWalk.subwalk, NBWalk.reverse]
        have hR : (⟨a + ((b' - a) - ((b - a) + (b' - a) - (b - a))), by omega⟩ : Fin (L₂ + 1)) =
            ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hR]; exact ha_eq
      obtain ⟨u, p, hcyc, hlen⟩ := exists_cycle_of_closed_nbWalk cyc (by omega) hcl
      exact ⟨u, p, hcyc, hlen.trans (by omega)⟩
  · push Not at hdiv
    have hLne : L₁ ≠ L₂ := by
      rcases hne with h | ⟨i, h1, h2, hne_i⟩
      · exact h
      · exact absurd (hdiv i h1 h2) hne_i
    rcases lt_or_gt_of_ne hLne with hlt | hgt
    · have hmid : w₂.vert ⟨L₁, by omega⟩ = w₂.vert ⟨L₂, Nat.lt_succ_self _⟩ := by
        rw [← hdiv L₁ le_rfl hlt.le, hend]
      let sub := w₂.subwalk L₁ L₂ hlt.le le_rfl
      have hcl : sub.vert 0 = sub.vert ⟨L₂ - L₁, Nat.lt_succ_self _⟩ := by
        simp only [sub, NBWalk.subwalk]
        have hR : (⟨L₁ + (L₂ - L₁), by omega⟩ : Fin (L₂ + 1)) = ⟨L₂, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hR]; exact hmid
      obtain ⟨u, p, hcyc, hlen⟩ := exists_cycle_of_closed_nbWalk sub (by omega) hcl
      exact ⟨u, p, hcyc, hlen.trans (by omega)⟩
    · have hmid : w₁.vert ⟨L₂, by omega⟩ = w₁.vert ⟨L₁, Nat.lt_succ_self _⟩ := by
        rw [hdiv L₂ hgt.le le_rfl, hend]
      let sub := w₁.subwalk L₂ L₁ hgt.le le_rfl
      have hcl : sub.vert 0 = sub.vert ⟨L₁ - L₂, Nat.lt_succ_self _⟩ := by
        simp only [sub, NBWalk.subwalk]
        have hR : (⟨L₂ + (L₁ - L₂), by omega⟩ : Fin (L₁ + 1)) = ⟨L₁, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hR]; exact hmid
      obtain ⟨u, p, hcyc, hlen⟩ := exists_cycle_of_closed_nbWalk sub (by omega) hcl
      exact ⟨u, p, hcyc, hlen.trans (by omega)⟩

/-- If `G` has no cycle of length `≤ 2t`, then the endpoint map `w ↦ (w 0, w t)` is injective
on `NBWalk G t`. -/
theorem nbWalk_endpoints_injective {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hgirth : ¬ HasShortCycle G (2 * t)) :
    Function.Injective (fun w : NBWalk G t ↦ (w.vert 0, w.vert ⟨t, Nat.lt_succ_self t⟩)) := by
  classical
  intro w₁ w₂ heq
  by_contra hne
  have hdiff : ∃ i : Fin (t + 1), w₁.vert i ≠ w₂.vert i := by
    by_contra hall
    push Not at hall
    exact hne (NBWalk.ext (funext hall))
  obtain ⟨i, hi⟩ := hdiff
  have hcyc := exists_cycle_of_distinct_nbWalks w₁ w₂ (congr_arg Prod.fst heq)
    (congr_arg Prod.snd heq) (Or.inr ⟨i.1, by omega, by omega, hi⟩)
  rw [show t + t = 2 * t by omega] at hcyc
  exact hgirth hcyc

/-- In an acyclic graph (forest), any two nonbacktracking walks between the same endpoints have
the exact same length and vertex sequence. -/
theorem nbWalk_unique_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {L₁ L₂ : ℕ} (w₁ : NBWalk G L₁) (w₂ : NBWalk G L₂)
    (hstart : w₁.vert 0 = w₂.vert 0)
    (hend : w₁.vert ⟨L₁, Nat.lt_succ_self L₁⟩ = w₂.vert ⟨L₂, Nat.lt_succ_self L₂⟩) :
    L₁ = L₂ ∧ ∀ (i : ℕ) (h1 : i ≤ L₁) (h2 : i ≤ L₂),
      w₁.vert ⟨i, by omega⟩ = w₂.vert ⟨i, by omega⟩ := by
  classical
  by_contra h
  have hne : L₁ ≠ L₂ ∨ ∃ (i : ℕ) (h1 : i ≤ L₁) (h2 : i ≤ L₂),
      w₁.vert ⟨i, by omega⟩ ≠ w₂.vert ⟨i, by omega⟩ := by
    by_cases hL : L₁ = L₂
    · right
      by_contra hall
      push Not at hall
      exact h ⟨hL, hall⟩
    · exact Or.inl hL
  obtain ⟨u, p, hcyc, _⟩ := exists_cycle_of_distinct_nbWalks w₁ w₂ hstart hend hne
  exact hacyc p hcyc

private theorem getVert_injective_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath →
      ∀ {i j : ℕ}, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j
  | _, _, SimpleGraph.Walk.nil, _, i, j, hi, hj, _ => by
      simp only [SimpleGraph.Walk.length_nil] at hi hj; omega
  | u, v, SimpleGraph.Walk.cons h q, hp, i, j, hi, hj, heq => by
      have hq : q.IsPath := hp.of_cons
      have hu_not : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              exfalso
              simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at heq
              exact hu_not (heq ▸ q.getVert_mem_support j)
      | succ i =>
          cases j with
          | zero =>
              exfalso
              simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at heq
              exact hu_not (heq.symm ▸ q.getVert_mem_support i)
          | succ j =>
              simp only [SimpleGraph.Walk.getVert_cons_succ] at heq
              simp only [SimpleGraph.Walk.length_cons] at hi hj
              exact congr_arg (· + 1) (getVert_injective_of_isPath q hq (by omega) (by omega) heq)

/-- Every path in `G` induces a `NBWalk` of the same length. -/
theorem exists_nbWalk_of_path {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) :
    ∃ w : NBWalk G p.length,
      w.vert 0 = u ∧ w.vert ⟨p.length, Nat.lt_succ_self _⟩ = v := by
  refine ⟨⟨fun i ↦ p.getVert i.1, fun s ↦ p.adj_getVert_succ s.isLt, fun s heq ↦ ?_⟩,
    by simp, by simp⟩
  have h := getVert_injective_of_isPath p hp (by omega) (by omega) heq
  dsimp at h
  omega

/-- In an acyclic graph `F`, every nonbacktracking walk between `u` and `v` has length
`F.dist u v`. -/
theorem nbWalk_length_eq_dist_of_isAcyclic {V : Type*} {F : SimpleGraph V}
    (hacyc : F.IsAcyclic) {L : ℕ} (w : NBWalk F L) :
    L = F.dist (w.vert 0) (w.vert ⟨L, Nat.lt_succ_self L⟩) := by
  classical
  have hreach : F.Reachable (w.vert 0) (w.vert ⟨L, Nat.lt_succ_self L⟩) := ⟨w.toWalk⟩
  obtain ⟨p, hplen⟩ := hreach.exists_walk_length_eq_dist
  have hb_len : p.bypass.length = F.dist (w.vert 0) (w.vert ⟨L, Nat.lt_succ_self L⟩) :=
    le_antisymm (p.length_bypass_le_length.trans hplen.le) (F.dist_le p.bypass)
  obtain ⟨w', h0', hl'⟩ := exists_nbWalk_of_path p.bypass p.bypass_isPath
  have huniq := (nbWalk_unique_of_isAcyclic hacyc w w' h0'.symm hl'.symm).1
  omega

/-! ### Alon–Hoory–Linial Irregular Moore Bound -/

/-- The convex function `φ(x) = x · log(x - 1)` on `[2, ∞)`. -/
private theorem convexOn_mul_log_sub_one :
    ConvexOn ℝ (Set.Ici (2 : ℝ)) (fun x : ℝ ↦ x * Real.log (x - 1)) := by
  have hconv : Convex ℝ (Set.Ici (2 : ℝ)) := convex_Ici 2
  have hint : interior (Set.Ici (2 : ℝ)) = Set.Ioi (2 : ℝ) := interior_Ici
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log (x - 1)) (Set.Ici 2) := by
    refine continuousOn_id.mul ?_
    refine ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_
    have : (2 : ℝ) ≤ x := hx
    linarith
  have hd1 : ∀ x ∈ Set.Ioi (2 : ℝ),
      HasDerivAt (fun y : ℝ ↦ y * Real.log (y - 1)) (Real.log (x - 1) + x / (x - 1)) x := by
    intro x hx
    have hgt : (2 : ℝ) < x := hx
    have hne : x - 1 ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) ((x - 1)⁻¹) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      simpa [one_div] using hsub.log hne
    have hmul := (hasDerivAt_id' x).mul hlog
    convert hmul using 1
    field_simp [hne]
  have hd1_eq : Set.EqOn (deriv (fun y : ℝ ↦ y * Real.log (y - 1)))
      (fun x : ℝ ↦ Real.log (x - 1) + x / (x - 1)) (Set.Ioi 2) :=
    fun x hx ↦ (hd1 x hx).deriv
  have hd2 : ∀ x ∈ Set.Ioi (2 : ℝ),
      HasDerivAt (fun y : ℝ ↦ Real.log (y - 1) + y / (y - 1)) ((x - 2) / (x - 1) ^ 2) x := by
    intro x hx
    have hgt : (2 : ℝ) < x := hx
    have hne : x - 1 ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y - 1)) ((x - 1)⁻¹) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
      simpa [one_div] using hsub.log hne
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / (y - 1)) (-1 / (x - 1) ^ 2) x := by
      have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const 1) hne
      convert h using 1
      ring
    convert hlog.add hdiv using 1
    field_simp [hne]
    ring
  refine convexOn_of_deriv2_nonneg hconv hcont ?_ ?_ ?_
  · rw [hint]
    exact fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx
    have hcongr := (hd2 x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hd1_eq)
    exact hcongr.differentiableAt.differentiableWithinAt
  · rw [hint]
    intro x hx
    have hcongr := (hd2 x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hd1_eq)
    change 0 ≤ deriv (deriv (fun y : ℝ ↦ y * Real.log (y - 1))) x
    rw [hcongr.deriv]
    have hgt : (2 : ℝ) < x := hx
    positivity

/-- Probability weight of a length-`t` nonbacktracking walk in the uniform stationary
nonbacktracking random walk on a graph of minimum degree `≥ 2`. -/
private noncomputable def nbWalkProb {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (w : NBWalk G t) : ℝ :=
  (∑ v : V, (G.degree v : ℝ))⁻¹ *
    ∏ s : Fin (t - 1), ((G.degree (w.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1)⁻¹

/-- Extending a walk of length `t ≥ 1` by one valid nonbacktracking step `v`. -/
private def nbWalkSnoc {V : Type*} {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (w : NBWalk G t) (v : V) (hadj : G.Adj (w.vert ⟨t, Nat.lt_succ_self t⟩) v)
    (hne : w.vert ⟨t - 1, by omega⟩ ≠ v) : NBWalk G (t + 1) where
  vert := Fin.snoc w.vert v
  adj := fun s ↦ by
    by_cases hs : s.1 < t
    · have h1 : s.castSucc = (⟨s.1, by omega⟩ : Fin (t + 1)).castSucc :=
        Fin.ext (by simp [Fin.val_castSucc])
      have h2 : s.succ = (⟨s.1 + 1, by omega⟩ : Fin (t + 1)).castSucc :=
        Fin.ext (by simp [Fin.val_succ])
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact w.adj ⟨s.1, hs⟩
    · have hst : s.1 = t := by omega
      have h1 : s.castSucc = (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc :=
        Fin.ext (by simp [Fin.val_castSucc, hst])
      have h2 : s.succ = Fin.last (t + 1) := Fin.ext (by simp [Fin.val_succ, hst])
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
      exact hadj
  noBacktrack := fun s ↦ by
    by_cases hs2 : s.1 + 2 ≤ t
    · have h1 : (⟨s.1, by omega⟩ : Fin (t + 2)) =
          (⟨s.1, by omega⟩ : Fin (t + 1)).castSucc := rfl
      have h2 : (⟨s.1 + 2, by omega⟩ : Fin (t + 2)) =
          (⟨s.1 + 2, by omega⟩ : Fin (t + 1)).castSucc := rfl
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact w.noBacktrack_nat s.1 hs2
    · have hst : s.1 = t - 1 := by omega
      have h1 : (⟨s.1, by omega⟩ : Fin (t + 2)) = (⟨t - 1, by omega⟩ : Fin (t + 1)).castSucc :=
        Fin.ext (by simp [hst])
      have h2 : (⟨s.1 + 2, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
      exact hne

/-- Factored product relation for one-step extensions of `NBWalk`. -/
private theorem nbWalkProb_snoc_subwalk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs1 : 1 ≤ s)
    (w : NBWalk G (s + 1)) (w₀ : NBWalk G s)
    (hw : w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀) :
    nbWalkProb G (s + 1) w =
      nbWalkProb G s w₀ * ((G.degree (w₀.vert ⟨s, Nat.lt_succ_self s⟩) : ℝ) - 1)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  simp only [nbWalkProb]
  change (∑ v : V, (G.degree v : ℝ))⁻¹ *
      (∏ i : Fin (m + 1), ((G.degree (w.vert ⟨i.1 + 1, by omega⟩) : ℝ) - 1)⁻¹) =
    ((∑ v : V, (G.degree v : ℝ))⁻¹ *
      (∏ i : Fin m, ((G.degree (w₀.vert ⟨i.1 + 1, by omega⟩) : ℝ) - 1)⁻¹)) *
      ((G.degree (w₀.vert ⟨m + 1, Nat.lt_succ_self _⟩) : ℝ) - 1)⁻¹
  rw [Fin.prod_univ_castSucc]
  have h1 : ∏ i : Fin m, ((G.degree (w.vert ⟨i.castSucc.1 + 1, by omega⟩) : ℝ) - 1)⁻¹ =
      ∏ i : Fin m, ((G.degree (w₀.vert ⟨i.1 + 1, by omega⟩) : ℝ) - 1)⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h := congr_arg (fun x : NBWalk G (m + 1) ↦ x.vert ⟨i.1 + 1, by omega⟩) hw
    simp only [NBWalk.subwalk, Nat.zero_add] at h
    have hcast : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (m + 3)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_castSucc])
    rw [hcast, h]
  have h2 : w.vert ⟨(Fin.last m).1 + 1, by omega⟩ = w₀.vert ⟨m + 1, Nat.lt_succ_self _⟩ := by
    have h := congr_arg (fun x : NBWalk G (m + 1) ↦ x.vert ⟨m + 1, Nat.lt_succ_self _⟩) hw
    simp only [NBWalk.subwalk, Nat.zero_add] at h
    simpa [Fin.val_last] using h
  rw [h1, h2]
  ring

/-- Stationarity of the last directed edge in the uniform nonbacktracking random walk. -/
private theorem sum_nbWalkProb_ending_dart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (t : ℕ) (ht : 1 ≤ t) (u v : V) (hadj : G.Adj u v) :
    ∑ w ∈ Finset.univ.filter
        (fun w : NBWalk G t ↦ w.vert ⟨t - 1, by omega⟩ = u ∧ w.vert ⟨t, Nat.lt_succ_self t⟩ = v),
        nbWalkProb G t w = (∑ x : V, (G.degree x : ℝ))⁻¹ := by
  induction t generalizing u v with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero =>
          let w₀ : NBWalk G 1 :=
            ⟨fun i ↦ if i.1 = 0 then u else v,
             fun s ↦ by
               have hs : s = 0 := Subsingleton.elim _ _
               subst hs; simpa using hadj,
             fun s ↦ Fin.elim0 s⟩
          have hfilt : Finset.univ.filter (fun w : NBWalk G 1 ↦
              w.vert ⟨0, by omega⟩ = u ∧ w.vert ⟨1, by omega⟩ = v) = {w₀} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨h0, h1⟩
              ext i
              fin_cases i
              · simpa [w₀] using h0
              · simpa [w₀] using h1
            · rintro rfl; simp [w₀]
          rw [hfilt, Finset.sum_singleton]
          simp [nbWalkProb]
      | succ m =>
          let t' := m + 1
          have ht' : 1 ≤ t' := by omega
          let S := (G.neighborFinset u).erase v
          have hcardS : (S.card : ℝ) = (G.degree u : ℝ) - 1 := by
            have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
            have h1 : S.card = G.degree u - 1 := by
              rw [Finset.card_erase_of_mem hvmem, G.card_neighborFinset_eq_degree]
            have hdu : 1 ≤ G.degree u := by have := hdeg u; omega
            rw [h1, Nat.cast_sub hdu, Nat.cast_one]
          have hdu_ne : (G.degree u : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdeg u
            linarith
          have hbij : ∑ w ∈ Finset.univ.filter
              (fun w : NBWalk G (t' + 1) ↦
                w.vert ⟨t', by omega⟩ = u ∧ w.vert ⟨t' + 1, Nat.lt_succ_self _⟩ = v),
              nbWalkProb G (t' + 1) w =
              ((G.degree u : ℝ) - 1)⁻¹ * ∑ z ∈ S,
                ∑ w' ∈ Finset.univ.filter
                  (fun w' : NBWalk G t' ↦
                    w'.vert ⟨t' - 1, by omega⟩ = z ∧ w'.vert ⟨t', Nat.lt_succ_self _⟩ = u),
                  nbWalkProb G t' w' := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun w : NBWalk G (t' + 1) ↦ w.vert ⟨t' - 1, by omega⟩)
              (t := S)]
            · refine Finset.sum_congr rfl fun z hz ↦ ?_
              have hz_ne : z ≠ v := (Finset.mem_erase.mp hz).1
              rw [Finset.mul_sum]
              refine Finset.sum_bij
                (fun w _ ↦ w.subwalk 0 t' (Nat.zero_le _) (by omega)) ?_ ?_ ?_ ?_
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                refine ⟨?_, ?_⟩
                · simpa [NBWalk.subwalk] using hw.2
                · simpa [NBWalk.subwalk] using hw.1.1
              · intro w₁ hw₁ w₂ hw₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
                ext i
                by_cases hi : i.1 ≤ t'
                · have h := congr_arg (fun w : NBWalk G t' ↦ w.vert ⟨i.1, by omega⟩) heq
                  simpa [NBWalk.subwalk] using h
                · have hieq : i = ⟨t' + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
                  rw [hieq, hw₁.1.2, hw₂.1.2]
              · intro w' hw'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
                let w := nbWalkSnoc ht' w' v (hw'.2.symm ▸ hadj) (hw'.1.symm ▸ hz_ne)
                refine ⟨w, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · have : (⟨t', by omega⟩ : Fin (t' + 2)) =
                        (⟨t', Nat.lt_succ_self t'⟩ : Fin (t' + 1)).castSucc := rfl
                    simp only [w, nbWalkSnoc, this, Fin.snoc_castSucc]; exact hw'.2
                  · have : (⟨t' + 1, Nat.lt_succ_self _⟩ : Fin (t' + 2)) = Fin.last (t' + 1) := rfl
                    simp only [w, nbWalkSnoc, this, Fin.snoc_last]
                  · have : (⟨t' - 1, by omega⟩ : Fin (t' + 2)) =
                        (⟨t' - 1, by omega⟩ : Fin (t' + 1)).castSucc := rfl
                    simp only [w, nbWalkSnoc, this, Fin.snoc_castSucc]; exact hw'.1
                · ext i
                  have : (⟨0 + i.1, by omega⟩ : Fin (t' + 2)) = i.castSucc :=
                    Fin.ext (by simp [Fin.val_castSucc])
                  simp only [NBWalk.subwalk, w, nbWalkSnoc, this, Fin.snoc_castSucc]
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                have hrel := nbWalkProb_snoc_subwalk G ht' w
                  (w.subwalk 0 t' (Nat.zero_le _) (by omega)) rfl
                have hu_eq : (w.subwalk 0 t' (Nat.zero_le _) (by omega)).vert
                    ⟨t', Nat.lt_succ_self t'⟩ = u := by
                  simpa [NBWalk.subwalk] using hw.1.1
                rw [hrel, hu_eq, mul_comm]
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset u _).mpr ?_⟩
              · intro heq
                have hnb := w.noBacktrack_nat (t' - 1) (by omega)
                have h1 : w.vert ⟨t' - 1 + 2, by omega⟩ = v := by
                  convert hw.2 using 2; exact Fin.ext (by dsimp; omega)
                exact hnb (heq.trans h1.symm)
              · have hadj' := (w.adj ⟨t' - 1, by omega⟩).symm
                have h1 : (⟨t' - 1, by omega⟩ : Fin (t' + 1)).succ = ⟨t', by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [h1, hw.1] at hadj'
                exact hadj'
          change ∑ w ∈ Finset.univ.filter
              (fun w : NBWalk G (t' + 1) ↦
                w.vert ⟨t', by omega⟩ = u ∧ w.vert ⟨t' + 1, Nat.lt_succ_self _⟩ = v),
              nbWalkProb G (t' + 1) w = (∑ x : V, (G.degree x : ℝ))⁻¹
          rw [hbij]
          have hinner : ∀ z ∈ S, ∑ w' ∈ Finset.univ.filter
              (fun w' : NBWalk G t' ↦
                w'.vert ⟨t' - 1, by omega⟩ = z ∧ w'.vert ⟨t', Nat.lt_succ_self _⟩ = u),
              nbWalkProb G t' w' = (∑ x : V, (G.degree x : ℝ))⁻¹ := by
            intro z hz
            exact ih ht' z u ((G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz).2).symm
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcardS]
          rw [← mul_assoc, inv_mul_cancel₀ hdu_ne, one_mul]

/-- The probabilities `nbWalkProb G t` sum to `1` over all length-`t` nonbacktracking walks. -/
private theorem sum_nbWalkProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Nonempty V)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (t : ℕ) (ht : 1 ≤ t) :
    ∑ w : NBWalk G t, nbWalkProb G t w = 1 := by
  have hE2_pos : 0 < ∑ x : V, (G.degree x : ℝ) := by
    obtain ⟨v₀⟩ := hV
    have hv0 : (2 : ℝ) ≤ (G.degree v₀ : ℝ) := by exact_mod_cast hdeg v₀
    have hle : (G.degree v₀ : ℝ) ≤ ∑ x : V, (G.degree x : ℝ) :=
      Finset.single_le_sum (f := fun x : V ↦ (G.degree x : ℝ))
        (fun x _ ↦ Nat.cast_nonneg _) (Finset.mem_univ v₀)
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun w : NBWalk G t ↦ (w.vert ⟨t - 1, by omega⟩, w.vert ⟨t, Nat.lt_succ_self t⟩))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ u v : V,
      ∑ w ∈ Finset.univ.filter (fun w : NBWalk G t ↦
        (w.vert ⟨t - 1, by omega⟩, w.vert ⟨t, Nat.lt_succ_self t⟩) = (u, v)),
        nbWalkProb G t w =
      if G.Adj u v then (∑ x : V, (G.degree x : ℝ))⁻¹ else 0 := by
    intro u v
    by_cases hadj : G.Adj u v
    · simp only [hadj, ite_true, Prod.mk.injEq]
      exact sum_nbWalkProb_ending_dart G hdeg t ht u v hadj
    · simp only [hadj, ite_false]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hw
      have ha := w.adj ⟨t - 1, by omega⟩
      have h1 : (⟨t - 1, by omega⟩ : Fin t).succ = ⟨t, Nat.lt_succ_self t⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, hw.2] at ha
      have h0 : (⟨t - 1, by omega⟩ : Fin t).castSucc = ⟨t - 1, by omega⟩ := rfl
      rw [h0, hw.1] at ha
      exact hadj ha
  simp_rw [hterm]
  have hrow : ∀ u : V, ∑ v : V, (if G.Adj u v then (∑ x : V, (G.degree x : ℝ))⁻¹ else 0) =
      (G.degree u : ℝ) * (∑ x : V, (G.degree x : ℝ))⁻¹ := by
    intro u
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    congr 1
    ext v; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hrow, ← Finset.sum_mul, mul_inv_cancel₀ hE2_pos.ne']

/-- One-step marginalization of `nbWalkProb` over all nonbacktracking extensions of `w₀`. -/
private theorem sum_nbWalkProb_extend_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {s : ℕ} (hs1 : 1 ≤ s) (w₀ : NBWalk G s) :
    ∑ w ∈ Finset.univ.filter (fun w : NBWalk G (s + 1) ↦
        w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀),
      nbWalkProb G (s + 1) w = nbWalkProb G s w₀ := by
  let u := w₀.vert ⟨s, Nat.lt_succ_self s⟩
  let z := w₀.vert ⟨s - 1, by omega⟩
  let S := (G.neighborFinset u).erase z
  have hzu : G.Adj z u := by
    have ha := w₀.adj ⟨s - 1, by omega⟩
    have h1 : (⟨s - 1, by omega⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ :=
      Fin.ext (by simp; omega)
    rw [h1] at ha; exact ha
  have hcardS : (S.card : ℝ) = (G.degree u : ℝ) - 1 := by
    have hmem : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr hzu.symm
    have h1 : S.card = G.degree u - 1 := by
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
    have hdu : 1 ≤ G.degree u := by have := hdeg u; omega
    rw [h1, Nat.cast_sub hdu, Nat.cast_one]
  have hdu_ne : (G.degree u : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdeg u
    linarith
  have hsum_eq : ∑ w ∈ Finset.univ.filter (fun w : NBWalk G (s + 1) ↦
        w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀),
      nbWalkProb G (s + 1) w =
      ∑ _ ∈ S, nbWalkProb G s w₀ * ((G.degree u : ℝ) - 1)⁻¹ := by
    refine Finset.sum_bij (fun w _ ↦ w.vert ⟨s + 1, Nat.lt_succ_self _⟩) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hws : w.vert ⟨s, by omega⟩ = u := by
        have := congr_arg (fun x : NBWalk G s ↦ x.vert ⟨s, Nat.lt_succ_self s⟩) hw
        simpa [NBWalk.subwalk, u] using this
      have hwz : w.vert ⟨s - 1, by omega⟩ = z := by
        have := congr_arg (fun x : NBWalk G s ↦ x.vert ⟨s - 1, by omega⟩) hw
        simpa [NBWalk.subwalk, z] using this
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset u _).mpr ?_⟩
      · intro heq
        have hnb := w.noBacktrack_nat (s - 1) (by omega)
        have h1 : w.vert ⟨s - 1 + 2, by omega⟩ = w.vert ⟨s + 1, Nat.lt_succ_self _⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        exact hnb (hwz.trans (heq.symm.trans h1.symm))
      · have ha := w.adj ⟨s, by omega⟩
        have h0 : (⟨s, by omega⟩ : Fin (s + 1)).castSucc = ⟨s, by omega⟩ := rfl
        have h1 : (⟨s, by omega⟩ : Fin (s + 1)).succ = ⟨s + 1, Nat.lt_succ_self _⟩ := rfl
        rw [h0, h1, hws] at ha; exact ha
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      ext i
      by_cases hi : i.1 ≤ s
      · have h1 := congr_arg (fun x : NBWalk G s ↦ x.vert ⟨i.1, by omega⟩) (hw₁.trans hw₂.symm)
        simpa [NBWalk.subwalk] using h1
      · have hieq : i = ⟨s + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]; exact heq
    · intro y hy
      have hy_ne : z ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hy_adj : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy).2
      let w := nbWalkSnoc hs1 w₀ y hy_adj hy_ne
      refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i
        have : (⟨0 + i.1, by omega⟩ : Fin (s + 2)) = i.castSucc :=
          Fin.ext (by simp [Fin.val_castSucc])
        simp only [NBWalk.subwalk, w, nbWalkSnoc, this, Fin.snoc_castSucc]
      · have : (⟨s + 1, Nat.lt_succ_self _⟩ : Fin (s + 2)) = Fin.last (s + 1) := rfl
        simp only [w, nbWalkSnoc, this, Fin.snoc_last]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact nbWalkProb_snoc_subwalk G hs1 w w₀ hw
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hcardS, mul_comm ((G.degree u : ℝ) - 1),
    mul_assoc, inv_mul_cancel₀ hdu_ne, mul_one]

/-- Marginal vertex probability at any intermediate step `1 ≤ s < t` equals `deg(v) / (∑ deg)`. -/
private theorem sum_nbWalkProb_at_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (t s : ℕ) (hs1 : 1 ≤ s) (hst : s < t) (v : V) :
    ∑ w ∈ Finset.univ.filter (fun w : NBWalk G t ↦ w.vert ⟨s, by omega⟩ = v),
      nbWalkProb G t w = (G.degree v : ℝ) * (∑ x : V, (G.degree x : ℝ))⁻¹ := by
  have hgen : ∀ (k : ℕ), 1 ≤ k → ∀ (w₀ : NBWalk G s),
      ∑ w ∈ Finset.univ.filter (fun w : NBWalk G (s + k) ↦
          w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀),
        nbWalkProb G (s + k) w = nbWalkProb G s w₀ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        intro w₀
        cases k with
        | zero => exact sum_nbWalkProb_extend_one G hdeg hs1 w₀
        | succ k' =>
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun w : NBWalk G (s + (k' + 1 + 1)) ↦
                w.subwalk 0 (s + (k' + 1)) (Nat.zero_le _) (by omega))
              (t := Finset.univ.filter (fun w₁ : NBWalk G (s + (k' + 1)) ↦
                w₁.subwalk 0 s (Nat.zero_le _) (by omega) = w₀))]
            · have hinner : ∀ w₁ ∈ Finset.univ.filter (fun w₁ : NBWalk G (s + (k' + 1)) ↦
                  w₁.subwalk 0 s (Nat.zero_le _) (by omega) = w₀),
                  ∑ w ∈ (Finset.univ.filter (fun w : NBWalk G (s + (k' + 1 + 1)) ↦
                      w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀)).filter
                      (fun w ↦ w.subwalk 0 (s + (k' + 1)) (Nat.zero_le _) (by omega) = w₁),
                    nbWalkProb G (s + (k' + 1 + 1)) w = nbWalkProb G (s + (k' + 1)) w₁ := by
                intro w₁ hw₁
                have hsub1 : w₁.subwalk 0 s (Nat.zero_le _) (by omega) = w₀ :=
                  (Finset.mem_filter.mp hw₁).2
                have hfilt : (Finset.univ.filter (fun w : NBWalk G (s + (k' + 1 + 1)) ↦
                      w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀)).filter
                      (fun w ↦ w.subwalk 0 (s + (k' + 1)) (Nat.zero_le _) (by omega) = w₁) =
                    Finset.univ.filter (fun w : NBWalk G (s + (k' + 1 + 1)) ↦
                      w.subwalk 0 (s + (k' + 1)) (Nat.zero_le _) (by omega) = w₁) := by
                  ext w
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
                  intro h
                  rw [← hsub1, ← h]
                  ext i; simp [NBWalk.subwalk]
                rw [hfilt]
                exact sum_nbWalkProb_extend_one G hdeg (by omega) w₁
              rw [Finset.sum_congr rfl hinner]
              exact ih (by omega) w₀
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              rw [← hw]; ext i; simp [NBWalk.subwalk]
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun w : NBWalk G (s + k) ↦ w.subwalk 0 s (Nat.zero_le _) (by omega))
    (t := Finset.univ.filter (fun w₀ : NBWalk G s ↦ w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v))]
  · have hinner : ∀ w₀ ∈ Finset.univ.filter
        (fun w₀ : NBWalk G s ↦ w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v),
        ∑ w ∈ (Finset.univ.filter fun w : NBWalk G (s + k) ↦ w.vert ⟨s, by omega⟩ = v).filter
            (fun w ↦ w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀),
          nbWalkProb G (s + k) w = nbWalkProb G s w₀ := by
      intro w₀ hw₀
      have hv₀ : w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v := (Finset.mem_filter.mp hw₀).2
      have hfilt_eq : (Finset.univ.filter fun w : NBWalk G (s + k) ↦
          w.vert ⟨s, by omega⟩ = v).filter
            (fun w ↦ w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀) =
          Finset.univ.filter (fun w : NBWalk G (s + k) ↦
            w.subwalk 0 s (Nat.zero_le _) (by omega) = w₀) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hsub
        have h := congr_arg (fun x : NBWalk G s ↦ x.vert ⟨s, Nat.lt_succ_self s⟩) hsub
        simpa [NBWalk.subwalk, hv₀] using h
      rw [hfilt_eq]
      exact hgen k hk w₀
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun w₀ : NBWalk G s ↦ w₀.vert ⟨s - 1, by omega⟩)
      (t := G.neighborFinset v)]
    · have hnbr : ∀ u ∈ G.neighborFinset v,
          ∑ w₀ ∈ (Finset.univ.filter fun w₀ : NBWalk G s ↦
              w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v).filter
              (fun w₀ ↦ w₀.vert ⟨s - 1, by omega⟩ = u),
            nbWalkProb G s w₀ = (∑ x : V, (G.degree x : ℝ))⁻¹ := by
        intro u hu
        have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
        have hfilt : (Finset.univ.filter fun w₀ : NBWalk G s ↦
            w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v).filter
            (fun w₀ ↦ w₀.vert ⟨s - 1, by omega⟩ = u) =
            Finset.univ.filter (fun w₀ : NBWalk G s ↦
              w₀.vert ⟨s - 1, by omega⟩ = u ∧ w₀.vert ⟨s, Nat.lt_succ_self s⟩ = v) := by
          ext w₀; simp [and_comm]
        rw [hfilt]
        exact sum_nbWalkProb_ending_dart G hdeg s hs1 u v hadj
      rw [Finset.sum_congr rfl hnbr, Finset.sum_const, nsmul_eq_mul,
        G.card_neighborFinset_eq_degree]
    · intro w₀ hw₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
      refine (G.mem_neighborFinset v _).mpr ?_
      have ha := (w₀.adj ⟨s - 1, by omega⟩).symm
      have h1 : (⟨s - 1, by omega⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, hw₀] at ha
      exact ha
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NBWalk.subwalk] at hw ⊢
    simpa using hw

/-- Alon–Hoory–Linial Irregular Moore Bound for graphs of minimum degree `≥ 2`. -/
private theorem alon_hoory_linial_of_minDeg_ge_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Nonempty V)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) {t : ℕ} (ht : 1 ≤ t)
    (hgirth : ¬ HasShortCycle G (2 * t))
    (hdbar : 2 < (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) :
    let dbar := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
    dbar * (dbar - 1) ^ (t - 1) ≤ (Fintype.card V : ℝ) := by
  classical
  intro dbar
  set w : ℝ := (Fintype.card V : ℝ)
  have hw_pos : 0 < w := Nat.cast_pos.mpr Fintype.card_pos
  set E2 : ℝ := ∑ v : V, (G.degree v : ℝ)
  have hE2_eq : E2 = w * dbar := by
    dsimp only [dbar, E2, w]; field_simp [hw_pos.ne']
  have hE2_pos : 0 < E2 := by nlinarith
  have hdbar_pos : 0 < dbar := by linarith
  have hdbar1_pos : 0 < dbar - 1 := by linarith
  have hcard_le : (Fintype.card (NBWalk G t) : ℝ) ≤ w ^ 2 := by
    have hinj := nbWalk_endpoints_injective hgirth
    have hnat : Fintype.card (NBWalk G t) ≤ Fintype.card (V × V) :=
      Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod] at hnat
    have hcast : (Fintype.card (NBWalk G t) : ℝ) ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [w, sq] using hcast
  have hp_pos : ∀ p : NBWalk G t, 0 < nbWalkProb G t p := by
    intro p
    refine mul_pos (inv_pos.mpr hE2_pos) (Finset.prod_pos fun s _ ↦ inv_pos.mpr ?_)
    have : (2 : ℝ) ≤ (G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) := by
      exact_mod_cast hdeg _
    linarith
  have hp_sum : ∑ p : NBWalk G t, nbWalkProb G t p = 1 :=
    sum_nbWalkProb_eq_one G hV hdeg t ht
  have hcard_pos : (0 : ℝ) < (Fintype.card (NBWalk G t) : ℝ) := by
    have hne : Nonempty (NBWalk G t) := by
      by_contra hempty
      have : IsEmpty (NBWalk G t) := not_nonempty_iff.mp hempty
      simp at hp_sum
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hgibbs : ∑ p : NBWalk G t, nbWalkProb G t p * (-Real.log (nbWalkProb G t p)) ≤
      Real.log (Fintype.card (NBWalk G t) : ℝ) := by
    have hle : ∑ p : NBWalk G t, nbWalkProb G t p *
        Real.log ((nbWalkProb G t p * (Fintype.card (NBWalk G t) : ℝ))⁻¹) ≤ 0 := by
      calc
        ∑ p : NBWalk G t, nbWalkProb G t p *
            Real.log ((nbWalkProb G t p * (Fintype.card (NBWalk G t) : ℝ))⁻¹)
            ≤ ∑ p : NBWalk G t, nbWalkProb G t p *
                ((nbWalkProb G t p * (Fintype.card (NBWalk G t) : ℝ))⁻¹ - 1) := by
              refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_pos p).le
              exact Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (hp_pos p) hcard_pos))
        _ = ∑ p : NBWalk G t, ((Fintype.card (NBWalk G t) : ℝ)⁻¹ - nbWalkProb G t p) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hpne : nbWalkProb G t p ≠ 0 := (hp_pos p).ne'
              field_simp [hpne, hcard_pos.ne']
        _ = 0 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_inv_cancel₀ hcard_pos.ne', hp_sum, sub_self]
    have hexpand : ∑ p : NBWalk G t, nbWalkProb G t p *
        Real.log ((nbWalkProb G t p * (Fintype.card (NBWalk G t) : ℝ))⁻¹) =
        (∑ p : NBWalk G t, nbWalkProb G t p * (-Real.log (nbWalkProb G t p))) -
          Real.log (Fintype.card (NBWalk G t) : ℝ) := by
      have hterm : ∀ p : NBWalk G t,
          nbWalkProb G t p * Real.log ((nbWalkProb G t p * (Fintype.card (NBWalk G t) : ℝ))⁻¹) =
          nbWalkProb G t p * (-Real.log (nbWalkProb G t p)) -
            nbWalkProb G t p * Real.log (Fintype.card (NBWalk G t) : ℝ) := by
        intro p
        rw [Real.log_inv, Real.log_mul (hp_pos p).ne' hcard_pos.ne']
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    linarith
  have hentropy : ∑ p : NBWalk G t, nbWalkProb G t p * (-Real.log (nbWalkProb G t p)) =
      Real.log E2 + ((t - 1 : ℕ) : ℝ) *
        (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / E2 := by
    have hlogp : ∀ p : NBWalk G t,
        -Real.log (nbWalkProb G t p) =
          Real.log E2 + ∑ s : Fin (t - 1),
            Real.log ((G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1) := by
      intro p
      have hprod_pos : ∏ s : Fin (t - 1),
          ((G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1)⁻¹ ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ inv_ne_zero ?_
        have : (2 : ℝ) ≤ (G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) := by exact_mod_cast hdeg _
        linarith
      simp only [nbWalkProb]
      rw [Real.log_mul (inv_ne_zero hE2_pos.ne') hprod_pos, Real.log_inv,
        Real.log_prod (fun s _ ↦ inv_ne_zero (by
          have : (2 : ℝ) ≤ (G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) := by exact_mod_cast hdeg _
          linarith))]
      simp only [Real.log_inv, Finset.sum_neg_distrib]
      ring
    simp_rw [hlogp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ s : Fin (t - 1),
        ∑ p : NBWalk G t, nbWalkProb G t p *
          Real.log ((G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1) =
        (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / E2 := by
      intro s
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun p : NBWalk G t ↦ p.vert ⟨s.1 + 1, by omega⟩)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hv : ∀ v : V,
          ∑ p ∈ Finset.univ.filter (fun p : NBWalk G t ↦ p.vert ⟨s.1 + 1, by omega⟩ = v),
            nbWalkProb G t p * Real.log ((G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1) =
          (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1) * E2⁻¹ := by
        intro v
        have hcongr :
            ∑ p ∈ Finset.univ.filter (fun p : NBWalk G t ↦ p.vert ⟨s.1 + 1, by omega⟩ = v),
              nbWalkProb G t p * Real.log ((G.degree (p.vert ⟨s.1 + 1, by omega⟩) : ℝ) - 1) =
            (∑ p ∈ Finset.univ.filter (fun p : NBWalk G t ↦ p.vert ⟨s.1 + 1, by omega⟩ = v),
              nbWalkProb G t p) * Real.log ((G.degree v : ℝ) - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
        rw [hcongr, sum_nbWalkProb_at_step G hdeg t (s.1 + 1) (by omega) (by omega) v]
        ring
      simp_rw [hv, ← Finset.sum_mul, div_eq_mul_inv]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      ← Finset.mul_sum]
  have hjensen : dbar * Real.log (dbar - 1) ≤
      (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / w := by
    have hj := convexOn_mul_log_sub_one.map_sum_le (t := Finset.univ)
      (w := fun _ : V ↦ w⁻¹) (p := fun v : V ↦ (G.degree v : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hw_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, w])
      (fun v _ ↦ by change (2 : ℝ) ≤ (G.degree v : ℝ); exact_mod_cast hdeg v)
    have hmean : ∑ v : V, w⁻¹ * (G.degree v : ℝ) = dbar := by
      dsimp only [dbar, w]
      rw [← Finset.mul_sum, div_eq_inv_mul]
    have hrhs : ∑ v : V, w⁻¹ * ((G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) =
        (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / w := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    simpa [smul_eq_mul, hmean, hrhs] using hj
  have hlog_div : Real.log (dbar - 1) ≤
      (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / E2 := by
    have h1 : dbar * Real.log (dbar - 1) ≤
        ((∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / E2) * dbar := by
      have hrewrite : ((∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / E2) * dbar =
          (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v : ℝ) - 1)) / w := by
        rw [hE2_eq]; field_simp [hw_pos.ne', hdbar_pos.ne']
      rw [hrewrite]; exact hjensen
    nlinarith
  have hlog_chain : Real.log (E2 * (dbar - 1) ^ (t - 1)) ≤ Real.log (w ^ 2) := by
    have h1 : Real.log (E2 * (dbar - 1) ^ (t - 1)) =
        Real.log E2 + ((t - 1 : ℕ) : ℝ) * Real.log (dbar - 1) := by
      rw [Real.log_mul hE2_pos.ne' (pow_ne_zero _ hdbar1_pos.ne'), Real.log_pow]
    have h2 : Real.log E2 + ((t - 1 : ℕ) : ℝ) * Real.log (dbar - 1) ≤
        Real.log (Fintype.card (NBWalk G t) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_div (Nat.cast_nonneg (t - 1))
      rw [← mul_div_assoc] at hm
      linarith [hgibbs, hentropy]
    have h3 : Real.log (Fintype.card (NBWalk G t) : ℝ) ≤ Real.log (w ^ 2) :=
      Real.log_le_log hcard_pos hcard_le
    linarith
  have hexp : E2 * (dbar - 1) ^ (t - 1) ≤ w ^ 2 := by
    have hpos1 : 0 < E2 * (dbar - 1) ^ (t - 1) := mul_pos hE2_pos (pow_pos hdbar1_pos _)
    have hpos2 : 0 < w ^ 2 := sq_pos_of_pos hw_pos
    exact (Real.log_le_log_iff hpos1 hpos2).mp hlog_chain
  rw [hE2_eq] at hexp
  have hmul : w * (dbar * (dbar - 1) ^ (t - 1)) ≤ w * w := by nlinarith
  exact le_of_mul_le_mul_left hmul hw_pos

/-- **Alon–Hoory–Linial Irregular Moore Bound**: For any finite simple graph `G` with no cycle of
length `≤ 2t` (`t ≥ 1`) and average degree `d̄ > 2`, `d̄ * (d̄ - 1)^(t - 1) ≤ |V|`. -/
theorem alon_hoory_linial_moore_bound.{u} {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hgirth : ¬ HasShortCycle G (2 * t))
    (hdbar : 2 < (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) :
    let dbar := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
    dbar * (dbar - 1) ^ (t - 1) ≤ (Fintype.card V : ℝ) := by
  classical
  suffices hstrong : ∀ (n : ℕ) (W : Type u) [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W = n →
      ¬ HasShortCycle H (2 * t) →
      2 < (∑ v : W, (H.degree v : ℝ)) / (Fintype.card W : ℝ) →
      ((∑ v : W, (H.degree v : ℝ)) / (Fintype.card W : ℝ)) *
        ((∑ v : W, (H.degree v : ℝ)) / (Fintype.card W : ℝ) - 1) ^ (t - 1) ≤ (Fintype.card W : ℝ) by
    exact hstrong (Fintype.card V) V G rfl hgirth hdbar
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro W _ H _ hcard hH_girth hH_dbar
      classical
      have hW_ne : Nonempty W := by
        by_contra hempty
        have : IsEmpty W := not_nonempty_iff.mp hempty
        simp at hH_dbar
        linarith
      by_cases hmin : ∀ v : W, 2 ≤ H.degree v
      · exact alon_hoory_linial_of_minDeg_ge_two H hW_ne hmin ht hH_girth hH_dbar
      · push Not at hmin
        obtain ⟨v₀, hv₀⟩ := hmin
        let W' := { v : W // v ≠ v₀ }
        let H' : SimpleGraph W' := H.comap Subtype.val
        have hcardW' : Fintype.card W' + 1 = Fintype.card W := by
          have h1 : Fintype.card W' = Fintype.card W - 1 := by
            simp [W', Fintype.card_subtype_compl]
          have hpos : 1 ≤ Fintype.card W := Fintype.card_pos
          omega
        have hW'_lt : Fintype.card W' < n := by omega
        have hH'_girth : ¬ HasShortCycle H' (2 * t) := by
          rintro ⟨u, p, hcyc, hlen⟩
          let emb : H' ↪g H := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) H
          have hcyc' : (p.map emb.toHom).IsCycle := hcyc.map emb.injective
          exact hH_girth ⟨emb.toHom u, p.map emb.toHom, hcyc', by
            rw [SimpleGraph.Walk.length_map]; exact hlen⟩
        have hsum_deg : ∑ v : W', (H'.degree v : ℝ) + 2 * (H.degree v₀ : ℝ) =
            ∑ v : W, (H.degree v : ℝ) := by
          have hdeg_v : ∀ v : W', H'.degree v + (if H.Adj v.1 v₀ then 1 else 0) = H.degree v.1 := by
            intro v
            rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
            have hbij : (H'.neighborFinset v).card =
                ((H.neighborFinset v.1).erase v₀).card := by
              refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
              · intro x hx
                exact Finset.mem_erase.mpr ⟨x.2,
                  (H.mem_neighborFinset v.1 x.1).mpr ((H'.mem_neighborFinset v x).mp hx)⟩
              · intro x _ y _ hxy; exact Subtype.ext hxy
              · intro y hy
                refine ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, ?_, rfl⟩
                exact (H'.mem_neighborFinset v _).mpr
                  ((H.mem_neighborFinset v.1 y).mp (Finset.mem_erase.mp hy).2)
            rw [hbij]
            by_cases hadj : H.Adj v.1 v₀
            · have hmem : v₀ ∈ H.neighborFinset v.1 := (H.mem_neighborFinset v.1 v₀).mpr hadj
              simp only [hadj, ite_true]
              rw [Finset.card_erase_of_mem hmem]
              exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨v₀, hmem⟩)
            · have hnot : v₀ ∉ H.neighborFinset v.1 := by
                simpa [SimpleGraph.mem_neighborFinset] using hadj
              simp only [hadj, ite_false, add_zero, Finset.erase_eq_of_notMem hnot]
          have hsum1 : ∑ v : W', (H'.degree v : ℝ) +
              ∑ v : W', (if H.Adj v.1 v₀ then (1 : ℝ) else 0) =
              ∑ v : W', (H.degree v.1 : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have h := hdeg_v v
            by_cases ha : H.Adj v.1 v₀ <;>
              simp only [ha, ite_true, ite_false] at h ⊢ <;> exact_mod_cast h
          have hsum_adj : ∑ v : W', (if H.Adj v.1 v₀ then (1 : ℝ) else 0) = (H.degree v₀ : ℝ) := by
            rw [← H.card_neighborFinset_eq_degree]
            have h1 : (Finset.univ.filter fun v : W' ↦ H.Adj v.1 v₀).card =
                (H.neighborFinset v₀).card := by
              refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
              · intro v hv
                exact (H.mem_neighborFinset v₀ v.1).mpr ((Finset.mem_filter.mp hv).2).symm
              · intro v₁ _ v₂ _ h; exact Subtype.ext h
              · intro y hy
                have ha : H.Adj v₀ y := (H.mem_neighborFinset v₀ y).mp hy
                refine ⟨⟨y, ha.ne.symm⟩, ?_, rfl⟩
                simp [ha.symm]
            rw [← h1, Finset.card_filter]
            simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          have hsum_split : (∑ v : W, (H.degree v : ℝ)) =
              (H.degree v₀ : ℝ) + ∑ v : W', (H.degree v.1 : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
            congr 1
            refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congr_arg Subtype.val h
            · intro v _; exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          linarith
        have hv₀_le : (H.degree v₀ : ℝ) ≤ 1 := by exact_mod_cast (show H.degree v₀ ≤ 1 by omega)
        have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hexcess : 0 < (∑ v : W, (H.degree v : ℝ)) - 2 * (Fintype.card W : ℝ) := by
          have := (lt_div_iff₀ hW_pos).mp hH_dbar
          linarith
        have hW'_pos : 0 < Fintype.card W' := by
          by_contra h0
          have hc0 : Fintype.card W' = 0 := by omega
          have hcard1 : Fintype.card W = 1 := by omega
          have hdeg0 : H.degree v₀ = 0 := by
            have := H.degree_lt_card_verts v₀
            omega
          have hW0 : ∑ v : W, (H.degree v : ℝ) = 0 := by
            have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [Subsingleton.elim v v₀, hdeg0]; simp
          linarith
        have hW'_posR : (0 : ℝ) < (Fintype.card W' : ℝ) := Nat.cast_pos.mpr hW'_pos
        have hcard_cast : (Fintype.card W' : ℝ) + 1 = (Fintype.card W : ℝ) := by
          exact_mod_cast hcardW'
        have hexcess' : (∑ v : W, (H.degree v : ℝ)) - 2 * (Fintype.card W : ℝ) ≤
            (∑ v : W', (H'.degree v : ℝ)) - 2 * (Fintype.card W' : ℝ) := by
          linarith
        set dH := (∑ v : W, (H.degree v : ℝ)) / (Fintype.card W : ℝ)
        set dH' := (∑ v : W', (H'.degree v : ℝ)) / (Fintype.card W' : ℝ)
        have hdH_le : dH ≤ dH' := by
          have h1 : (Fintype.card W : ℝ) * (dH - 2) =
              (∑ v : W, (H.degree v : ℝ)) - 2 * (Fintype.card W : ℝ) := by
            dsimp only [dH]; field_simp [hW_pos.ne']
          have h2 : (Fintype.card W' : ℝ) * (dH' - 2) =
              (∑ v : W', (H'.degree v : ℝ)) - 2 * (Fintype.card W' : ℝ) := by
            dsimp only [dH']; field_simp [hW'_posR.ne']
          have hlt_W : (Fintype.card W' : ℝ) ≤ (Fintype.card W : ℝ) := by linarith
          nlinarith
        have hdH'_gt : 2 < dH' := lt_of_lt_of_le hH_dbar hdH_le
        have hrec := ih (Fintype.card W') hW'_lt W' H' rfl hH'_girth hdH'_gt
        have hmono : dH * (dH - 1) ^ (t - 1) ≤ dH' * (dH' - 1) ^ (t - 1) := by
          have hd1_nn : 0 ≤ dH - 1 := by linarith
          exact mul_le_mul hdH_le (pow_le_pow_left₀ hd1_nn (by linarith) _) (pow_nonneg hd1_nn _)
            (by linarith)
        linarith

/-- Logarithmic average-degree bound: if `G` has no cycle of length `≤ 2t`
(`t ≥ 2`) and `log |V| ≤ (t - 1) / 2`, then `∑ deg(v) ≤ 2|V| + 2|V| log(|V|) / (t - 1)`. -/
theorem sum_degree_le_of_no_short_cycles {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hgirth : ¬ HasShortCycle G (2 * t))
    (hlog : Real.log (Fintype.card V : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / 2) :
    ∑ v : V, (G.degree v : ℝ) ≤
      2 * (Fintype.card V : ℝ) +
        2 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) := by
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    simp
  have hw_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  have hw_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hw_ge1
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    have : 1 ≤ t - 1 := by omega
    exact_mod_cast this
  set dbar := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
  have hE2 : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * dbar := by
    dsimp only [dbar]; field_simp [hw_pos.ne']
  rw [hE2]
  by_cases hd : dbar ≤ 2
  · have hnn : 0 ≤ 2 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) hlog_nn) ht1_pos.le
    nlinarith
  · push Not at hd
    have hmoore := alon_hoory_linial_moore_bound G (by omega) hgirth hd
    set u := dbar - 2
    have hu_pos : 0 < u := by linarith
    have hpow_le : (1 + u) ^ (t - 1) ≤ (Fintype.card V : ℝ) := by
      have h1u : 1 + u = dbar - 1 := by ring
      rw [h1u]
      have hnn : 0 ≤ (dbar - 1) ^ (t - 1) := pow_nonneg (by linarith) _
      nlinarith
    have hlog_u : Real.log (1 + u) ≤ Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (pow_pos (by linarith) _) hpow_le
      rw [Real.log_pow] at h1
      exact (le_div_iff₀ ht1_pos).mpr (by linarith)
    have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + u by linarith)
      have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [show 1 + u ≠ 0 by linarith]; ring
      linarith
    have halph : Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ ht1_pos).mpr (by linarith)
    have hfrac_le : u / (1 + u) ≤ 1 / 2 := hlow.trans (hlog_u.trans halph)
    have hu_le1 : u ≤ 1 := by
      have h1 := (div_le_iff₀ (show (0 : ℝ) < 1 + u by linarith)).mp hfrac_le
      linarith
    have hu_bound : u ≤ 2 * (Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ)) := by
      have h1 : u ≤ (Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ)) * (1 + u) :=
        (div_le_iff₀ (show (0 : ℝ) < 1 + u by linarith)).mp (hlow.trans hlog_u)
      have hnn : 0 ≤ Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) :=
        div_nonneg hlog_nn ht1_pos.le
      nlinarith
    have hdbar_eq : dbar = 2 + u := by ring
    rw [hdbar_eq]
    have hmul := mul_le_mul_of_nonneg_left hu_bound hw_pos.le
    calc
      (Fintype.card V : ℝ) * (2 + u)
          = 2 * (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * u := by ring
      _ ≤ 2 * (Fintype.card V : ℝ) +
            (Fintype.card V : ℝ) * (2 * (Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ))) := by
            linarith
      _ = 2 * (Fintype.card V : ℝ) +
            2 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ((t - 1 : ℕ) : ℝ) := by
            ring

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
