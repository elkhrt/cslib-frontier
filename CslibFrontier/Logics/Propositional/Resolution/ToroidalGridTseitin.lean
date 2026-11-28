/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Tseitin
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution Lower Bounds for Toroidal Grid Tseitin Formulas

Defines the $n \times n$ toroidal rectangular grid multigraph `toroidalGridEnds n` on edge type
`ToroidalGridEdge n` together with its unit-charge Tseitin formula `toroidalGridTseitin n`, and
proves linear Resolution width and exponential Resolution size lower bounds via the
Ben-Sasson–Wigderson expansion method (`Cslib.Logic.PL.Tseitin`).

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.ToroidalGridEdge`: edge of the $n \times n$
  toroidal rectangular grid (`isVertical : Bool`, `row : Fin n`, `col : Fin n`).
* `CslibFrontier.Logics.Propositional.Resolution.toroidalGridEnds`: endpoint map sending horizontal
  edge `(false, i, j)` to `s((i, j), (i, j + 1 mod n))` and vertical edge `(true, i, j)` to
  `s((i, j), (i + 1 mod n, j))`.
* `CslibFrontier.Logics.Propositional.Resolution.toroidalGridTseitin`: unit-charge Tseitin CNF on
  `toroidalGridEnds n`.

## Main results

* `unsatisfiable_toroidalGridTseitin_of_odd`: for odd `n`, `toroidalGridTseitin n` is unsatisfiable.
* `satisfiable_toroidalGridTseitin_of_even`: for even `n ≥ 2`, `toroidalGridTseitin n` is
  satisfiable.
* `connected_toroidalGridEnds`: for `n ≥ 1`, the underlying simple graph of `toroidalGridEnds n` is
  connected.
* `minBalancedCut_toroidalGridEnds_ge`: for `n ≥ 3`, every vertex set `S` with
  `n² / 3 ≤ |S| ≤ 2 n² / 3` has edge boundary at least `2 * (n / 3)`.
* `width_lower_bound_toroidalGridTseitin`: for `n ≥ 3`, every Resolution refutation of
  `toroidalGridTseitin n` has width at least `2 * (n / 3)`.
* `exp_le_of_refutableInSize_toroidalGridTseitin`: for `n ≥ 9`, every Resolution refutation of
  `toroidalGridTseitin n` has size at least `exp (((2 * (n / 3) - 6)² / (16 * n²)))`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib Cslib.Logic.PL Finset

/-- An edge of the $n \times n$ toroidal rectangular grid: `isVertical = false` represents the
horizontal edge from `(row, col)` to `(row, col + 1 mod n)`, and `isVertical = true` represents the
vertical edge from `(row, col)` to `(row + 1 mod n, col)`. -/
@[ext]
structure ToroidalGridEdge (n : ℕ) where
  /-- Orientation flag (`false` for horizontal, `true` for vertical). -/
  isVertical : Bool
  /-- Row coordinate in `Fin n`. -/
  row : Fin n
  /-- Column coordinate in `Fin n`. -/
  col : Fin n
  deriving DecidableEq

/-- Canonical equivalence between `ToroidalGridEdge n` and `Bool × (Fin n × Fin n)`. -/
@[expose]
def toroidalGridEdgeEquiv (n : ℕ) : ToroidalGridEdge n ≃ Bool × (Fin n × Fin n) where
  toFun e := (e.isVertical, (e.row, e.col))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instFintypeToroidalGridEdge (n : ℕ) : Fintype (ToroidalGridEdge n) :=
  Fintype.ofEquiv (Bool × (Fin n × Fin n)) (toroidalGridEdgeEquiv n).symm

/-- Number of edges in the $n \times n$ toroidal rectangular grid is `2 * n ^ 2`. -/
theorem card_toroidalGridEdge (n : ℕ) : Fintype.card (ToroidalGridEdge n) = 2 * n ^ 2 := by
  rw [Fintype.card_congr (toroidalGridEdgeEquiv n), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  ring

/-- Cyclic successor `k ↦ (k + 1) mod n` on `Fin n`. -/
@[expose]
def toroidalStep {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩

/-- Endpoint map of the $n \times n$ toroidal rectangular grid multigraph. -/
@[expose]
def toroidalGridEnds (n : ℕ) (e : ToroidalGridEdge n) : Sym2 (Fin n × Fin n) :=
  if e.isVertical then
    s((e.row, e.col), (toroidalStep e.row, e.col))
  else
    s((e.row, e.col), (e.row, toroidalStep e.col))

/-- Unit-charge Tseitin CNF on the $n \times n$ toroidal rectangular grid. -/
@[expose]
noncomputable def toroidalGridTseitin (n : ℕ) : CNF (ToroidalGridEdge n) :=
  CNF.tseitinFormula (toroidalGridEnds n) (fun _ ↦ true)

/-- For odd `n`, `toroidalGridTseitin n` has odd total charge `n² ≡ 1 (mod 2)` and is
unsatisfiable. -/
theorem unsatisfiable_toroidalGridTseitin_of_odd {n : ℕ} (hodd : Odd n) :
    ¬ (toroidalGridTseitin n).Satisfiable := by
  apply CNF.not_satisfiable_tseitinFormula
  have hf : (univ : Finset (Fin n × Fin n)).filter (fun _ ↦ true = true) = univ :=
    filter_true_of_mem fun _ _ ↦ rfl
  rw [parityOn, hf, card_univ, decide_eq_true_eq, Fintype.card_prod, Fintype.card_fin,
    ← Nat.odd_iff]
  exact hodd.mul hodd

private theorem toroidalStep_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    toroidalStep k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [toroidalStep] at hv
  have hk := k.2
  by_cases hlast : k.1 + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < n)] at hv; omega

private theorem loopless_toroidalGridEnds {n : ℕ} (hn : 2 ≤ n) (e : ToroidalGridEdge n) :
    ¬ (toroidalGridEnds n e).IsDiag := by
  rcases e with ⟨false | true, i, j⟩
  · simp only [toroidalGridEnds, Bool.false_eq_true, ↓reduceIte, Sym2.mk_isDiag_iff,
      Prod.mk.injEq, true_and]
    exact fun h ↦ toroidalStep_ne_self hn j h.symm
  · simp only [toroidalGridEnds, ↓reduceIte, Sym2.mk_isDiag_iff, Prod.mk.injEq, and_true]
    exact fun h ↦ toroidalStep_ne_self hn i h.symm

private theorem incidence_toroidalGridEnds_subset {n : ℕ} (hn : 1 ≤ n) (v : Fin n × Fin n) :
    Multigraph.incidence (toroidalGridEnds n) v ⊆
      {⟨false, v.1, v.2⟩,
       ⟨false, v.1, ⟨(v.2.1 + n - 1) % n, Nat.mod_lt _ hn⟩⟩,
       ⟨true, v.1, v.2⟩,
       ⟨true, ⟨(v.1.1 + n - 1) % n, Nat.mod_lt _ hn⟩, v.2⟩} := by
  rintro ⟨false | true, i, j⟩ he
  · have hmem := (Multigraph.mem_incidence.mp he).1
    simp only [toroidalGridEnds, Bool.false_eq_true, ↓reduceIte, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp
    · obtain ⟨rfl, hj⟩ := Prod.mk.inj h2
      have hpred : (⟨(v.2.1 + n - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
        ext
        dsimp only
        have hv2 : v.2.1 = (j.1 + 1) % n := congrArg Fin.val hj
        rw [hv2]
        have hj_lt := j.2
        by_cases hlast : j.1 + 1 = n
        · simp [hlast, Nat.mod_eq_of_lt (show n - 1 < n by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < n)]
          have : j.1 + 1 + n - 1 = j.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      simp [hpred]
  · have hmem := (Multigraph.mem_incidence.mp he).1
    simp only [toroidalGridEnds, ↓reduceIte, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      simp
    · obtain ⟨hi, rfl⟩ := Prod.mk.inj h2
      have hpred : (⟨(v.1.1 + n - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
        ext
        dsimp only
        have hv1 : v.1.1 = (i.1 + 1) % n := congrArg Fin.val hi
        rw [hv1]
        have hi_lt := i.2
        by_cases hlast : i.1 + 1 = n
        · simp [hlast, Nat.mod_eq_of_lt (show n - 1 < n by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
          have : i.1 + 1 + n - 1 = i.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
      simp [hpred]

/-- Every vertex in `toroidalGridEnds n` (`n ≥ 1`) has non-loop degree at most `4`. -/
theorem card_incidence_toroidalGridEnds_le_four {n : ℕ} (hn : 1 ≤ n) (v : Fin n × Fin n) :
    #(Multigraph.incidence (toroidalGridEnds n) v) ≤ 4 :=
  (card_le_card (incidence_toroidalGridEnds_subset hn v)).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1))

/-- For even `n ≥ 2`, `toroidalGridTseitin n` is satisfiable: setting horizontal edges to `false`
and vertical edges `(true, i, j)` to `decide (Even i.1)` gives unit parity at every vertex. -/
theorem satisfiable_toroidalGridTseitin_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (toroidalGridTseitin n).Satisfiable := by
  let σ : ToroidalGridEdge n → Bool := fun e ↦ e.isVertical && decide (Even e.row.1)
  refine ⟨σ, (CNF.eval_tseitinFormula_eq_true_iff σ).mpr fun ⟨i, j⟩ ↦ ?_⟩
  let p_prev : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hv_filt : (Multigraph.incidence (toroidalGridEnds n) (i, j)).filter (fun e ↦ σ e = true) =
      if Even i.1 then {⟨true, i, j⟩} else {⟨true, p_prev, j⟩} := by
    have hp_even : Even p_prev.1 ↔ ¬ Even i.1 := by
      change Even ((i.1 + n - 1) % n) ↔ ¬ Even i.1
      rw [Nat.even_iff, Nat.even_iff]
      obtain ⟨m, rfl⟩ := heven
      have hi := i.2
      by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show m + m - 1 < m + m by omega)]
        omega
      · rw [show i.1 + (m + m) - 1 = (i.1 - 1) + (m + m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < m + m by omega)]
        omega
    have hmem_cur : (⟨true, i, j⟩ : ToroidalGridEdge n) ∈
        Multigraph.incidence (toroidalGridEnds n) (i, j) := by
      rw [Multigraph.mem_incidence]
      exact ⟨by simp [toroidalGridEnds], loopless_toroidalGridEnds hn _⟩
    have hmem_prev : (⟨true, p_prev, j⟩ : ToroidalGridEdge n) ∈
        Multigraph.incidence (toroidalGridEnds n) (i, j) := by
      rw [Multigraph.mem_incidence]
      refine ⟨?_, loopless_toroidalGridEnds hn _⟩
      have hstep : toroidalStep p_prev = i := by
        ext
        dsimp only [toroidalStep, p_prev]
        have hi := i.2
        rw [Nat.mod_add_mod]
        by_cases hi0 : i.1 = 0
        · rw [hi0, show 0 + n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show i.1 + n - 1 + 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      simp [toroidalGridEnds, hstep]
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he_inc, hσ⟩
      have he4 := incidence_toroidalGridEnds_subset (by omega) (i, j) he_inc
      simp only [mem_insert, mem_singleton] at he4
      rcases he4 with rfl | rfl | rfl | rfl
      · simp [σ] at hσ
      · simp [σ] at hσ
      · simp only [σ, Bool.true_and, decide_eq_true_eq] at hσ
        simp [hσ]
      · simp only [σ, Bool.true_and, decide_eq_true_eq] at hσ
        have hnot : ¬ Even i.1 := hp_even.mp hσ
        simp [hnot, p_prev]
    · intro hrhs
      by_cases hei : Even i.1
      · simp only [hei, ↓reduceIte, mem_singleton] at hrhs
        subst hrhs
        exact ⟨hmem_cur, by simp [σ, hei]⟩
      · simp only [hei, ↓reduceIte, mem_singleton] at hrhs
        subst hrhs
        exact ⟨hmem_prev, by simp [σ, hp_even.mpr hei]⟩
  rw [parityOn, hv_filt]
  split_ifs <;> simp

/-- For `n ≥ 1`, the underlying simple graph of `toroidalGridEnds n` is connected. -/
theorem connected_toroidalGridEnds {n : ℕ} (hn : 1 ≤ n) :
    (Multigraph.toSimpleGraph (toroidalGridEnds n)).Connected := by
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hH : ∀ (i : Fin n) (k : ℕ),
      (Multigraph.toSimpleGraph (toroidalGridEnds n)).Reachable
        (i, ⟨0, hn⟩) (i, ⟨k % n, Nat.mod_lt _ hn⟩) := fun i k ↦ by
    induction k with
    | zero =>
      have h0 : (⟨0 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.zero_mod n)
      rw [h0]
    | succ k ih =>
      refine ih.trans ?_
      let cur : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩
      have hnext : (⟨(k + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = toroidalStep cur :=
        Fin.ext (by dsimp only [toroidalStep, cur]; rw [Nat.mod_add_mod])
      rw [hnext]
      by_cases heq : (i, cur) = (i, toroidalStep cur)
      · rw [← heq]
      · exact SimpleGraph.Adj.reachable ⟨⟨⟨false, i, cur⟩, rfl⟩, heq⟩
  have hV : ∀ k : ℕ,
      (Multigraph.toSimpleGraph (toroidalGridEnds n)).Reachable
        (⟨0, hn⟩, ⟨0, hn⟩) (⟨k % n, Nat.mod_lt _ hn⟩, ⟨0, hn⟩) := fun k ↦ by
    induction k with
    | zero =>
      have h0 : (⟨0 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.zero_mod n)
      rw [h0]
    | succ k ih =>
      refine ih.trans ?_
      let cur : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩
      have hnext : (⟨(k + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = toroidalStep cur :=
        Fin.ext (by dsimp only [toroidalStep, cur]; rw [Nat.mod_add_mod])
      rw [hnext]
      by_cases heq : (cur, (⟨0, hn⟩ : Fin n)) = (toroidalStep cur, ⟨0, hn⟩)
      · rw [← heq]
      · exact SimpleGraph.Adj.reachable ⟨⟨⟨true, cur, ⟨0, hn⟩⟩, rfl⟩, heq⟩
  have hr : ∀ i j : Fin n,
      (Multigraph.toSimpleGraph (toroidalGridEnds n)).Reachable (⟨0, hn⟩, ⟨0, hn⟩) (i, j) :=
    fun i j ↦ by
      have hi : (⟨i.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      have hj : (⟨j.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      exact (hi ▸ hV i.1).trans (hj ▸ hH i j.1)
  exact (hr i₁ j₁).symm.trans (hr i₂ j₂)

private theorem two_le_toroidal_cycle_cut {n : ℕ} (hn : 3 ≤ n) (T : Finset (Fin n))
    (hnonempty : T.Nonempty) (hne : T ≠ univ) :
    2 ≤ #((univ : Finset (Fin n)).filter fun k ↦
      decide (k ∈ T) != decide (toroidalStep k ∈ T)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨a, ha⟩ := hnonempty
  obtain ⟨b, hb⟩ : ∃ b, b ∉ T := by
    by_contra hall; push Not at hall; exact hne (eq_univ_of_forall hall)
  let stepA : ℕ → Fin n := fun m ↦ ⟨(a.1 + m) % n, Nat.mod_lt _ hn1⟩
  have hA_succ : ∀ m, stepA (m + 1) = toroidalStep (stepA m) := fun m ↦
    Fin.ext (by dsimp only [stepA, toroidalStep]; rw [Nat.mod_add_mod, Nat.add_assoc])
  have hfirst : ∃ k₁ : Fin n, k₁ ∈ T ∧ toroidalStep k₁ ∉ T := by
    let d := (b.1 + n - a.1) % n
    have hd_eq : stepA d = b := by
      ext
      dsimp only [stepA, d]
      have hba : a.1 + (b.1 + n - a.1) = b.1 + n := by have := a.2; omega
      rw [Nat.add_mod a.1, Nat.mod_mod, ← Nat.add_mod, hba, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.2]
    have hwalk : ∀ m, stepA m ∉ T → ∃ k₁ : Fin n, k₁ ∈ T ∧ toroidalStep k₁ ∉ T := by
      intro m
      induction m with
      | zero =>
        have h0 : stepA 0 = a := Fin.ext (by simp [stepA, Nat.mod_eq_of_lt a.2])
        intro h; exact False.elim (h (h0 ▸ ha))
      | succ m ih =>
        intro hm_out
        by_cases hm_in : stepA m ∈ T
        · exact ⟨stepA m, hm_in, hA_succ m ▸ hm_out⟩
        · exact ih hm_in
    exact hwalk d (hd_eq.symm ▸ hb)
  have hsecond : ∃ k₂ : Fin n, k₂ ∉ T ∧ toroidalStep k₂ ∈ T := by
    let stepB : ℕ → Fin n := fun m ↦ ⟨(b.1 + m) % n, Nat.mod_lt _ hn1⟩
    have hB_succ : ∀ m, stepB (m + 1) = toroidalStep (stepB m) := fun m ↦
      Fin.ext (by dsimp only [stepB, toroidalStep]; rw [Nat.mod_add_mod, Nat.add_assoc])
    let d := (a.1 + n - b.1) % n
    have hd_eq : stepB d = a := by
      ext
      dsimp only [stepB, d]
      have hba : b.1 + (a.1 + n - b.1) = a.1 + n := by have := b.2; omega
      rw [Nat.add_mod b.1, Nat.mod_mod, ← Nat.add_mod, hba, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.2]
    have hwalk : ∀ m, stepB m ∈ T → ∃ k₂ : Fin n, k₂ ∉ T ∧ toroidalStep k₂ ∈ T := by
      intro m
      induction m with
      | zero =>
        have h0 : stepB 0 = b := Fin.ext (by simp [stepB, Nat.mod_eq_of_lt b.2])
        intro h; exact False.elim (hb (h0 ▸ h))
      | succ m ih =>
        intro hsucc
        by_cases hm_in : stepB m ∈ T
        · exact ih hm_in
        · exact ⟨stepB m, hm_in, hB_succ m ▸ hsucc⟩
    exact hwalk d (hd_eq.symm ▸ ha)
  obtain ⟨k₁, hk₁_in, hk₁_out⟩ := hfirst
  obtain ⟨k₂, hk₂_out, hk₂_in⟩ := hsecond
  have hne12 : k₁ ≠ k₂ := fun h ↦ hk₂_out (h ▸ hk₁_in)
  refine (card_pair hne12).symm.le.trans (card_le_card ?_)
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · simp [hk₁_in, hk₁_out]
  · simp [hk₂_out, hk₂_in]

/-- **Balanced Edge-Expansion of the Toroidal Grid**: for every `n ≥ 3`, the minimum balanced edge
cut of `toroidalGridEnds n` is at least `2 * (n / 3)`. -/
theorem minBalancedCut_toroidalGridEnds_ge {n : ℕ} (hn : 3 ≤ n) :
    2 * (n / 3) ≤ Multigraph.minBalancedCut (toroidalGridEnds n) := by
  have hV : 2 ≤ Fintype.card (Fin n × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  obtain ⟨S, hS₁, hS₂, hcut⟩ :=
    Multigraph.exists_card_edgeCut_eq_minBalancedCut (toroidalGridEnds n) hV
  rw [← hcut]
  simp only [Fintype.card_prod, Fintype.card_fin] at hS₁ hS₂
  have hrow_bound : ∀ T : Finset (Fin n × Fin n),
      let M := (univ : Finset (Fin n)).filter fun i ↦
        (∃ j, (i, j) ∈ T) ∧ (∃ j, (i, j) ∉ T)
      2 * #M ≤ #(Multigraph.edgeCut (toroidalGridEnds n) T) := by
    intro T M
    let rowEdges (i : Fin n) : Finset (ToroidalGridEdge n) :=
      ((univ : Finset (Fin n)).filter fun j ↦
        decide ((i, j) ∈ T) != decide ((i, toroidalStep j) ∈ T)).image
        fun j ↦ ⟨false, i, j⟩
    have hsub : M.biUnion rowEdges ⊆ Multigraph.edgeCut (toroidalGridEnds n) T := by
      intro e he
      obtain ⟨i, _, he_row⟩ := mem_biUnion.mp he
      obtain ⟨j, hj_filt, rfl⟩ := mem_image.mp he_row
      have hdiff : (decide ((i, j) ∈ T) != decide ((i, toroidalStep j) ∈ T)) = true :=
        (mem_filter.mp hj_filt).2
      rw [Multigraph.mem_edgeCut]
      by_cases hij : (i, j) ∈ T
      · have hnot : (i, toroidalStep j) ∉ T := by simpa [hij] using hdiff
        exact ⟨(i, j), hij, (i, toroidalStep j), mem_compl.mpr hnot, rfl⟩
      · have hin : (i, toroidalStep j) ∈ T := by simpa [hij] using hdiff
        exact ⟨(i, toroidalStep j), hin, (i, j), mem_compl.mpr hij, Sym2.eq_swap⟩
    have hdisj : (M : Set (Fin n)).PairwiseDisjoint rowEdges := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro e h1 h2
      obtain ⟨j₁, -, rfl⟩ := mem_image.mp h1
      obtain ⟨j₂, -, h⟩ := mem_image.mp h2
      exact hne (congrArg ToroidalGridEdge.row h).symm
    calc 2 * #M
        = ∑ _i ∈ M, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ M, #(rowEdges i) := sum_le_sum fun i hi ↦ by
          obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := (mem_filter.mp hi).2
          rw [card_image_of_injective _ fun a b h ↦ congrArg ToroidalGridEdge.col h]
          let Ti : Finset (Fin n) := univ.filter fun j ↦ (i, j) ∈ T
          have hTi_ne : Ti.Nonempty := ⟨j₁, mem_filter.mpr ⟨mem_univ _, hj₁⟩⟩
          have hTi_univ : Ti ≠ univ := fun h ↦
            hj₂ (by have hj₂' : j₂ ∈ Ti := h ▸ mem_univ j₂; exact (mem_filter.mp hj₂').2)
          simpa [Ti] using two_le_toroidal_cycle_cut hn Ti hTi_ne hTi_univ
      _ = #(M.biUnion rowEdges) := (card_biUnion hdisj).symm
      _ ≤ #(Multigraph.edgeCut (toroidalGridEnds n) T) := card_le_card hsub
  have hcol_bound : ∀ T : Finset (Fin n × Fin n),
      let M := (univ : Finset (Fin n)).filter fun j ↦
        (∃ i, (i, j) ∈ T) ∧ (∃ i, (i, j) ∉ T)
      2 * #M ≤ #(Multigraph.edgeCut (toroidalGridEnds n) T) := by
    intro T M
    let colEdges (j : Fin n) : Finset (ToroidalGridEdge n) :=
      ((univ : Finset (Fin n)).filter fun i ↦
        decide ((i, j) ∈ T) != decide ((toroidalStep i, j) ∈ T)).image
        fun i ↦ ⟨true, i, j⟩
    have hsub : M.biUnion colEdges ⊆ Multigraph.edgeCut (toroidalGridEnds n) T := by
      intro e he
      obtain ⟨j, _, he_col⟩ := mem_biUnion.mp he
      obtain ⟨i, hi_filt, rfl⟩ := mem_image.mp he_col
      have hdiff : (decide ((i, j) ∈ T) != decide ((toroidalStep i, j) ∈ T)) = true :=
        (mem_filter.mp hi_filt).2
      rw [Multigraph.mem_edgeCut]
      by_cases hij : (i, j) ∈ T
      · have hnot : (toroidalStep i, j) ∉ T := by simpa [hij] using hdiff
        exact ⟨(i, j), hij, (toroidalStep i, j), mem_compl.mpr hnot, rfl⟩
      · have hin : (toroidalStep i, j) ∈ T := by simpa [hij] using hdiff
        exact ⟨(toroidalStep i, j), hin, (i, j), mem_compl.mpr hij, Sym2.eq_swap⟩
    have hdisj : (M : Set (Fin n)).PairwiseDisjoint colEdges := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro e h1 h2
      obtain ⟨i₁, -, rfl⟩ := mem_image.mp h1
      obtain ⟨i₂, -, h⟩ := mem_image.mp h2
      exact hne (congrArg ToroidalGridEdge.col h).symm
    calc 2 * #M
        = ∑ _j ∈ M, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ M, #(colEdges j) := sum_le_sum fun j hj ↦ by
          obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := (mem_filter.mp hj).2
          rw [card_image_of_injective _ fun a b h ↦ congrArg ToroidalGridEdge.row h]
          let Tj : Finset (Fin n) := univ.filter fun i ↦ (i, j) ∈ T
          have hTj_ne : Tj.Nonempty := ⟨i₁, mem_filter.mpr ⟨mem_univ _, hi₁⟩⟩
          have hTj_univ : Tj ≠ univ := fun h ↦
            hi₂ (by have hi₂' : i₂ ∈ Tj := h ▸ mem_univ i₂; exact (mem_filter.mp hi₂').2)
          simpa [Tj] using two_le_toroidal_cycle_cut hn Tj hTj_ne hTj_univ
      _ = #(M.biUnion colEdges) := (card_biUnion hdisj).symm
      _ ≤ #(Multigraph.edgeCut (toroidalGridEnds n) T) := card_le_card hsub
  by_cases hall_rows : ∀ i : Fin n, (∃ j, (i, j) ∈ S) ∧ (∃ j, (i, j) ∉ S)
  · have hM : ((univ : Finset (Fin n)).filter fun i ↦
        (∃ j, (i, j) ∈ S) ∧ (∃ j, (i, j) ∉ S)) = univ :=
      filter_true_of_mem fun i _ ↦ hall_rows i
    have hb := hrow_bound S
    dsimp only at hb
    rw [hM, card_univ, Fintype.card_fin] at hb
    exact (Nat.mul_le_mul_left 2 (Nat.div_le_self n 3)).trans hb
  by_cases hall_cols : ∀ j : Fin n, (∃ i, (i, j) ∈ S) ∧ (∃ i, (i, j) ∉ S)
  · have hM : ((univ : Finset (Fin n)).filter fun j ↦
        (∃ i, (i, j) ∈ S) ∧ (∃ i, (i, j) ∉ S)) = univ :=
      filter_true_of_mem fun j _ ↦ hall_cols j
    have hb := hcol_bound S
    dsimp only at hb
    rw [hM, card_univ, Fintype.card_fin] at hb
    exact (Nat.mul_le_mul_left 2 (Nat.div_le_self n 3)).trans hb
  push Not at hall_rows hall_cols
  obtain ⟨i₀, hi₀⟩ := hall_rows
  obtain ⟨j₀, hj₀⟩ := hall_cols
  by_cases h00 : (i₀, j₀) ∈ S
  · have hcol_in : ∀ i : Fin n, (i, j₀) ∈ S := hj₀ ⟨i₀, h00⟩
    let M := (univ : Finset (Fin n)).filter fun i ↦ (∃ j, (i, j) ∈ S) ∧ (∃ j, (i, j) ∉ S)
    have hcompl_sub : Sᶜ ⊆ M ×ˢ (univ : Finset (Fin n)) := by
      intro ⟨i, j⟩ hij
      have hij' : (i, j) ∉ S := mem_compl.mp hij
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ i, ⟨j₀, hcol_in i⟩, ⟨j, hij'⟩⟩, mem_univ j⟩
    have hcard_compl : #Sᶜ ≤ #M * n := by
      have := card_le_card hcompl_sub
      simpa [card_product, Fintype.card_fin] using this
    have hsum : #S + #Sᶜ = n * n := by simp [Fintype.card_prod, Fintype.card_fin]
    have h3M : n ≤ 3 * #M := by nlinarith
    exact (Nat.mul_le_mul_left 2 (Nat.div_le_of_le_mul (by omega))).trans (hrow_bound S)
  · have hcol_out : ∀ i : Fin n, (i, j₀) ∉ S := fun i hin ↦ h00 (hj₀ ⟨i, hin⟩ i₀)
    let M := (univ : Finset (Fin n)).filter fun i ↦ (∃ j, (i, j) ∈ Sᶜ) ∧ (∃ j, (i, j) ∉ Sᶜ)
    have hS_sub : S ⊆ M ×ˢ (univ : Finset (Fin n)) := by
      intro ⟨i, j⟩ hij
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ i, ⟨j₀, mem_compl.mpr (hcol_out i)⟩,
        ⟨j, by simp [hij]⟩⟩, mem_univ j⟩
    have hcard_S : #S ≤ #M * n := by
      have := card_le_card hS_sub
      simpa [card_product, Fintype.card_fin] using this
    have h3M : n ≤ 3 * #M := by nlinarith
    rw [← Multigraph.edgeCut_compl (toroidalGridEnds n) S]
    exact (Nat.mul_le_mul_left 2 (Nat.div_le_of_le_mul (by omega))).trans (hrow_bound Sᶜ)

/-- **Resolution Width Lower Bound on Toroidal Grid Tseitin Formulas**: for `n ≥ 3`, every
Resolution refutation of `toroidalGridTseitin n` has width at least `2 * (n / 3)`. -/
theorem width_lower_bound_toroidalGridTseitin {n w : ℕ} (hn : 3 ≤ n)
    (hw : (toroidalGridTseitin n).RefutableInWidth w) : 2 * (n / 3) ≤ w :=
  (minBalancedCut_toroidalGridEnds_ge hn).trans
    (Tseitin.minBalancedCut_le_of_refutableInWidth (connected_toroidalGridEnds (by omega)) hw)

/-- **Exponential Resolution Size Lower Bound on Toroidal Grid Tseitin Formulas**: for `n ≥ 9`,
every Resolution refutation of `toroidalGridTseitin n` has size at least
`exp (((2 * (n / 3) - 6)² / (16 * n²)))`. -/
theorem exp_le_of_refutableInSize_toroidalGridTseitin {n s : ℕ} (hn : 9 ≤ n)
    (hs : (toroidalGridTseitin n).RefutableInSize s) :
    Real.exp ((((2 * (n / 3) : ℕ) : ℝ) - 6) ^ 2 / (16 * (n : ℝ) ^ 2)) ≤ (s : ℝ) := by
  have hexp := Tseitin.exp_le_of_refutableInSize
    (ends := toroidalGridEnds n) (χ := fun _ ↦ true)
    (connected_toroidalGridEnds (by omega))
    (card_incidence_toroidalGridEnds_le_four (by omega))
    (card_toroidalGridEdge n).le
    ((show 4 + 2 ≤ 2 * (n / 3) by omega).trans (minBalancedCut_toroidalGridEnds_ge (by omega)))
    hs
  refine le_trans ?_ hexp
  apply Real.exp_le_exp.mpr
  have hcut : ((2 * (n / 3) : ℕ) : ℝ) ≤ (Multigraph.minBalancedCut (toroidalGridEnds n) : ℝ) := by
    exact_mod_cast minBalancedCut_toroidalGridEnds_ge (by omega)
  have h6 : (6 : ℝ) ≤ ((2 * (n / 3) : ℕ) : ℝ) := by
    have : 6 ≤ 2 * (n / 3) := by omega
    exact_mod_cast this
  have hsq : (((2 * (n / 3) : ℕ) : ℝ) - 6) ^ 2 ≤
      ((Multigraph.minBalancedCut (toroidalGridEnds n) : ℝ) - 4 - 2) ^ 2 := by
    nlinarith
  have hden : (8 : ℝ) * ((2 * n ^ 2 : ℕ) : ℝ) = 16 * (n : ℝ) ^ 2 := by
    push_cast
    ring
  rw [hden]
  exact div_le_div_of_nonneg_right hsq (by positivity)

end CslibFrontier.Logics.Propositional.Resolution

end
