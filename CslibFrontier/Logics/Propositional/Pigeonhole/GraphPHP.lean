module

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
import CslibFrontier.Foundations.Combinatorics.Multigraph
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Onto-Functional Bipartite Graph Pigeonhole Principle

This module formalizes the onto-functional bipartite graph pigeonhole principle (`BipartitePHP`)
over a bipartite graph between `n + 1` pigeons and `n` holes, together with:

* `BipartitePHP.formula`: the onto-functional graph PHP CNF encoding over edge variables.
* `exists_expander_bipartitePHP`: a deterministic construction of bounded-degree bipartite graphs
  containing a 2-edge alternating path and satisfying linear vertex expansion.
* `AlmostPerfectMatching` and `duplicatorStrategy_ontoFuncGraphPHP`: linear Resolution width lower
  bounds on expanding bipartite graph PHP instances via `Cslib.Logic.PL.CNF.DuplicatorStrategy`.
* `ns_refutableInDegree_ontoFuncGraphPHP`: bounded-degree Nullstellensatz refutations of
  `BipartitePHP.formula` over any commutative ring `R`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Pigeonhole.GraphPHP

open Finset Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- A bipartite graph between `Fin (n + 1)` (pigeons) and `Fin n` (holes) given by its edge set
`E ⊆ Fin (n + 1) × Fin n`. -/
structure BipartitePHP (n : ℕ) where
  /-- The edge set `E ⊆ Fin (n + 1) × Fin n`. -/
  edges : Finset (Fin (n + 1) × Fin n)

/-- Edges of `G` incident to pigeon `u : Fin (n + 1)`. -/
@[expose] def BipartitePHP.incL {n : ℕ} (G : BipartitePHP n) (u : Fin (n + 1)) :
    Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges} :=
  univ.filter fun e => e.1.1 = u

/-- Edges of `G` incident to hole `v : Fin n`. -/
@[expose] def BipartitePHP.incR {n : ℕ} (G : BipartitePHP n) (v : Fin n) :
    Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges} :=
  univ.filter fun e => e.1.2 = v

/-- Right neighborhood `N_G(S) ⊆ Fin n` of a set of pigeons `S ⊆ Fin (n + 1)`. -/
@[expose] def BipartitePHP.nbhd {n : ℕ} (G : BipartitePHP n) (S : Finset (Fin (n + 1))) :
    Finset (Fin n) :=
  univ.filter fun v => ∃ u ∈ S, (u, v) ∈ G.edges

/-- **Onto-functional graph PHP** CNF formula over edge variables `G.edges`:
* Pigeon clauses: `⋁_{e ∈ incL u} x_e` for each `u : Fin (n + 1)`.
* Onto (hole) clauses: `⋁_{e ∈ incR v} x_e` for each `v : Fin n`.
* Functional clauses: `¬ x_{e₁} ∨ ¬ x_{e₂}` for distinct `e₁, e₂ ∈ incL u`.
* Injective clauses: `¬ x_{e₁} ∨ ¬ x_{e₂}` for distinct `e₁, e₂ ∈ incR v`. -/
@[expose] noncomputable def BipartitePHP.formula {n : ℕ} (G : BipartitePHP n) :
    CNF {e : Fin (n + 1) × Fin n // e ∈ G.edges} := by
  classical
  let pigeonClauses : CNF _ :=
    (List.finRange (n + 1)).map fun u => (G.incL u).toList.map fun e => (e, true)
  let ontoClauses : CNF _ :=
    (List.finRange n).map fun v => (G.incR v).toList.map fun e => (e, true)
  let funcClauses : CNF _ :=
    (List.finRange (n + 1)).flatMap fun u =>
      (G.incL u).toList.flatMap fun e₁ =>
        ((G.incL u).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]
  let injClauses : CNF _ :=
    (List.finRange n).flatMap fun v =>
      (G.incR v).toList.flatMap fun e₁ =>
        ((G.incR v).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]
  exact pigeonClauses ++ ontoClauses ++ funcClauses ++ injClauses

/-- Every clause of `G.formula` is duplicate-free (`c.Nodup`), and its length is bounded by the
maximum degree (or `2`). -/
theorem BipartitePHP.formula_nodup_and_length {n d : ℕ} (hd : 2 ≤ d) (G : BipartitePHP n)
    (hL : ∀ u, (G.incL u).card ≤ d) (hR : ∀ v, (G.incR v).card ≤ d) :
    ∀ c ∈ G.formula, c.Nodup ∧ c.length ≤ d := by
  classical
  intro c hc
  simp only [BipartitePHP.formula, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with ((⟨u, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨u, _, e₁, _, e₂, ⟨_, hne⟩, rfl⟩) |
      ⟨v, _, e₁, _, e₂, ⟨_, hne⟩, rfl⟩
  · refine ⟨(Finset.nodup_toList _).map fun _ _ h => by simpa using h, ?_⟩
    simpa [List.length_map] using hL u
  · refine ⟨(Finset.nodup_toList _).map fun _ _ h => by simpa using h, ?_⟩
    simpa [List.length_map] using hR v
  · exact ⟨by simp [hne], by simpa using hd⟩
  · exact ⟨by simp [hne], by simpa using hd⟩

private theorem list_flatMap_length_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

/-- Clause count bound on `G.formula`. -/
theorem BipartitePHP.formula_length_le {n d : ℕ} (G : BipartitePHP n)
    (hL : ∀ u, (G.incL u).card ≤ d) (hR : ∀ v, (G.incR v).card ≤ d) :
    G.formula.length ≤ (2 * n + 1) * (1 + d ^ 2) := by
  classical
  simp only [BipartitePHP.formula, List.length_append, List.length_map, List.length_finRange]
  have hf : ((List.finRange (n + 1)).flatMap fun u =>
      (G.incL u).toList.flatMap fun e₁ =>
        ((G.incL u).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]).length ≤ (n + 1) * d ^ 2 := by
    have h1 := list_flatMap_length_le (List.finRange (n + 1)) (fun u =>
      (G.incL u).toList.flatMap fun e₁ =>
        ((G.incL u).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]) (d ^ 2) fun u _ => by
      refine (list_flatMap_length_le _ _ d fun e₁ _ => ?_).trans ?_
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simpa using hL u)
      · have hlen : (G.incL u).toList.length ≤ d := by simpa using hL u
        rw [sq]; exact Nat.mul_le_mul_right d hlen
    simpa [List.length_finRange] using h1
  have hi : ((List.finRange n).flatMap fun v =>
      (G.incR v).toList.flatMap fun e₁ =>
        ((G.incR v).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]).length ≤ n * d ^ 2 := by
    have h1 := list_flatMap_length_le (List.finRange n) (fun v =>
      (G.incR v).toList.flatMap fun e₁ =>
        ((G.incR v).toList.filter fun e₂ => decide (e₁ ≠ e₂)).map fun e₂ =>
          [(e₁, false), (e₂, false)]) (d ^ 2) fun v _ => by
      refine (list_flatMap_length_le _ _ d fun e₁ _ => ?_).trans ?_
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simpa using hR v)
      · have hlen : (G.incR v).toList.length ≤ d := by simpa using hR v
        rw [sq]; exact Nat.mul_le_mul_right d hlen
    simpa [List.length_finRange] using h1
  nlinarith

/-- Explicit expander bipartite graph `G` on `(Fin (n + 1), Fin n)` built from the degree-`≤ 120`
expander multigraph (`Tseitin.exists_expander_tseitinFormula`) plus the 2-edge path
`(i.castSucc, i)` and `(i.succ, i)`. -/
theorem exists_expander_bipartitePHP (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : BipartitePHP n,
      n ≤ G.edges.card ∧ G.edges.card ≤ 122 * n ∧
      (∀ u, (G.incL u).card ≤ 122) ∧
      (∀ v, (G.incR v).card ≤ 122) ∧
      (∀ i : Fin n, (i.castSucc, i) ∈ G.edges ∧ (i.succ, i) ∈ G.edges) ∧
      (∀ S : Finset (Fin (n + 1)), n + 1 ≤ 3 * S.card → 3 * S.card ≤ 2 * n →
        ((S.card : ℝ) - 2) + (n : ℝ) / (120 * 18000) ≤ ((G.nbhd S).card : ℝ)) := by
  classical
  obtain ⟨m₀, _, ends, _, hdeg, _, hcut, _, _, _, _⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hm0_pos : 0 < m₀ := by
    have hpos : (0 : ℝ) < (n : ℝ) / 18000 := by positivity
    have hcut_pos : 0 < Multigraph.minBalancedCut ends := by
      by_contra hc0; have : (Multigraph.minBalancedCut ends : ℝ) = 0 := by
        exact_mod_cast (by omega : Multigraph.minBalancedCut ends = 0)
      linarith
    obtain ⟨S, _, _, hSc⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (ends := ends)
      (by simp; omega)
    obtain ⟨e, _⟩ := Finset.card_pos.mp (hSc.symm ▸ hcut_pos)
    exact Nat.pos_of_ne_zero fun hz => by have := e.isLt; omega
  let Epath1 : Finset (Fin (n + 1) × Fin n) := univ.image fun i : Fin n => (i.castSucc, i)
  let Epath2 : Finset (Fin (n + 1) × Fin n) := univ.image fun i : Fin n => (i.succ, i)
  let Eexp : Finset (Fin (n + 1) × Fin n) :=
    univ.filter fun p => ∃ (u : Fin n) (e : Fin m₀), p.1 = u.castSucc ∧ ends e = s(u, p.2) ∧ u ≠ p.2
  let G : BipartitePHP n := ⟨Epath1 ∪ Epath2 ∪ Eexp⟩
  have hpath (i : Fin n) : (i.castSucc, i) ∈ G.edges ∧ (i.succ, i) ∈ G.edges :=
    ⟨mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)),
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))⟩
  have hEcard_lb : n ≤ G.edges.card := by
    have hsub : Epath1 ⊆ G.edges := subset_union_left.trans subset_union_left
    have hc : Epath1.card = n := by
      rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, Fintype.card_fin]
    calc n = Epath1.card := hc.symm
      _ ≤ G.edges.card := card_le_card hsub
  -- Degree bounds `≤ 122` on left and right.
  have hL (u : Fin (n + 1)) : (G.incL u).card ≤ 122 := by
    have hbij : (G.incL u).card = (G.edges.filter fun p => p.1 = u).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp =>
          ⟨⟨p, (mem_filter.mp hp).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    rw [hbij]
    have hsub : G.edges.filter (fun p => p.1 = u) ⊆
        (Epath1.filter fun p => p.1 = u) ∪ (Epath2.filter fun p => p.1 = u) ∪
          (Eexp.filter fun p => p.1 = u) := by
      intro p hp
      obtain ⟨hmem, hpu⟩ := mem_filter.mp hp
      rcases mem_union.mp hmem with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h1, hpu⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h2, hpu⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h3, hpu⟩)
    have h1 : (Epath1.filter fun p => p.1 = u).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hp1, hpu⟩ := mem_filter.mp hp
      obtain ⟨hq1, hqu⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq1
      have hij : i = j := Fin.castSucc_injective n (hpu.trans hqu.symm)
      subst hij; rfl
    have h2 : (Epath2.filter fun p => p.1 = u).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hp1, hpu⟩ := mem_filter.mp hp
      obtain ⟨hq1, hqu⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq1
      have hij : i = j := Fin.succ_injective n (hpu.trans hqu.symm)
      subst hij; rfl
    have h3 : (Eexp.filter fun p => p.1 = u).card ≤ 120 := by
      by_cases hu : u.val < n
      · let u0 : Fin n := ⟨u.val, hu⟩
        have hu_eq : u = u0.castSucc := Fin.ext rfl
        have hmaps : (Eexp.filter fun p => p.1 = u).card ≤ #(Multigraph.incidence ends u0) := by
          have hex (p : Fin (n + 1) × Fin n) (hp : p ∈ Eexp.filter fun p => p.1 = u) :
              ∃ e ∈ Multigraph.incidence ends u0, ends e = s(u0, p.2) := by
            obtain ⟨hpe, hpu⟩ := mem_filter.mp hp
            obtain ⟨u', e, hu'1, he, hne⟩ := (mem_filter.mp hpe).2
            have hu' : u' = u0 := Fin.castSucc_injective n (hu'1.symm.trans (hpu.trans hu_eq))
            subst hu'
            exact ⟨e, (Multigraph.mem_incidence_of_ends_eq he).mpr ⟨.inl rfl, hne⟩, he⟩
          refine Finset.card_le_card_of_injOn
            (fun p =>
              if hp : p ∈ Eexp.filter (fun p => p.1 = u) then (hex p hp).choose else ⟨0, hm0_pos⟩)
            (fun p hp => by
              have hp' : p ∈ Eexp.filter (fun p => p.1 = u) := hp
              simp only [hp', ↓reduceDIte]
              exact (hex p hp').choose_spec.1)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              have hp₁' : p₁ ∈ Eexp.filter (fun p => p.1 = u) := hp₁
              have hp₂' : p₂ ∈ Eexp.filter (fun p => p.1 = u) := hp₂
              simp only [hp₁', hp₂', ↓reduceDIte] at heq
              have hs1 := (hex p₁ hp₁').choose_spec.2
              have hs2 := (hex p₂ hp₂').choose_spec.2
              rw [heq] at hs1
              have hpair := hs1.symm.trans hs2
              have h1eq : p₁.1 = p₂.1 :=
                ((mem_filter.mp hp₁').2).trans ((mem_filter.mp hp₂').2).symm
              have h2eq : p₁.2 = p₂.2 := by
                rcases Sym2.eq_iff.mp hpair with ⟨_, h⟩ | ⟨h1, h2⟩
                · exact h
                · exact h2.trans h1
              exact Prod.ext h1eq h2eq)
        exact hmaps.trans (hdeg u0)
      · have hemp : Eexp.filter (fun p => p.1 = u) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpe, hpu⟩ := mem_filter.mp hp
          obtain ⟨u', _, hu'1, _, _⟩ := (mem_filter.mp hpe).2
          have : u.val = u'.val := congrArg Fin.val (hpu.symm.trans hu'1)
          omega
        rw [hemp]; simp
    calc (G.edges.filter fun p => p.1 = u).card
        ≤ ((Epath1.filter fun p => p.1 = u) ∪ (Epath2.filter fun p => p.1 = u) ∪
            (Eexp.filter fun p => p.1 = u)).card := card_le_card hsub
      _ ≤ (Epath1.filter fun p => p.1 = u).card + (Epath2.filter fun p => p.1 = u).card +
            (Eexp.filter fun p => p.1 = u).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ 1 + 1 + 120 := by omega
  have hR (v : Fin n) : (G.incR v).card ≤ 122 := by
    have hbij : (G.incR v).card = (G.edges.filter fun p => p.2 = v).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp =>
          ⟨⟨p, (mem_filter.mp hp).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    rw [hbij]
    have hsub : G.edges.filter (fun p => p.2 = v) ⊆
        (Epath1.filter fun p => p.2 = v) ∪ (Epath2.filter fun p => p.2 = v) ∪
          (Eexp.filter fun p => p.2 = v) := by
      intro p hp
      obtain ⟨hmem, hpv⟩ := mem_filter.mp hp
      rcases mem_union.mp hmem with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h1, hpv⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h2, hpv⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h3, hpv⟩)
    have h1 : (Epath1.filter fun p => p.2 = v).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hp1, hpv⟩ := mem_filter.mp hp
      obtain ⟨hq1, hqv⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq1
      have hij : i = j := hpv.trans hqv.symm
      subst hij; rfl
    have h2 : (Epath2.filter fun p => p.2 = v).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hp1, hpv⟩ := mem_filter.mp hp
      obtain ⟨hq1, hqv⟩ := mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq1
      have hij : i = j := hpv.trans hqv.symm
      subst hij; rfl
    have h3 : (Eexp.filter fun p => p.2 = v).card ≤ 120 := by
      have hex (p : Fin (n + 1) × Fin n) (hp : p ∈ Eexp.filter fun p => p.2 = v) :
          ∃ e ∈ Multigraph.incidence ends v, ∃ u : Fin n, p.1 = u.castSucc ∧ ends e = s(u, v) := by
        obtain ⟨hpe, hpv⟩ := mem_filter.mp hp
        obtain ⟨u', e, hu'1, he, hne⟩ := (mem_filter.mp hpe).2
        rw [hpv] at he hne
        exact ⟨e, (Multigraph.mem_incidence_of_ends_eq he).mpr ⟨.inr rfl, hne⟩, u', hu'1, he⟩
      have hmaps : (Eexp.filter fun p => p.2 = v).card ≤ #(Multigraph.incidence ends v) := by
        refine Finset.card_le_card_of_injOn
          (fun p =>
            if hp : p ∈ Eexp.filter (fun p => p.2 = v) then (hex p hp).choose else ⟨0, hm0_pos⟩)
          (fun p hp => by
            have hp' : p ∈ Eexp.filter (fun p => p.2 = v) := hp
            simp only [hp', ↓reduceDIte]
            exact (hex p hp').choose_spec.1)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            have hp₁' : p₁ ∈ Eexp.filter (fun p => p.2 = v) := hp₁
            have hp₂' : p₂ ∈ Eexp.filter (fun p => p.2 = v) := hp₂
            simp only [hp₁', hp₂', ↓reduceDIte] at heq
            obtain ⟨u₁, hu₁, hs₁⟩ := (hex p₁ hp₁').choose_spec.2
            obtain ⟨u₂, hu₂, hs₂⟩ := (hex p₂ hp₂').choose_spec.2
            rw [heq] at hs₁
            have hpair := hs₁.symm.trans hs₂
            have hu_eq : u₁ = u₂ := by
              rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h1, h2⟩
              · exact h
              · exact h1.trans h2
            exact Prod.ext (hu₁.trans (hu_eq ▸ hu₂.symm))
              (((mem_filter.mp hp₁').2).trans ((mem_filter.mp hp₂').2).symm))
      exact hmaps.trans (hdeg v)
    calc (G.edges.filter fun p => p.2 = v).card
        ≤ ((Epath1.filter fun p => p.2 = v) ∪ (Epath2.filter fun p => p.2 = v) ∪
            (Eexp.filter fun p => p.2 = v)).card := card_le_card hsub
      _ ≤ (Epath1.filter fun p => p.2 = v).card + (Epath2.filter fun p => p.2 = v).card +
            (Eexp.filter fun p => p.2 = v).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ 1 + 1 + 120 := by omega
  have hEcard_ub : G.edges.card ≤ 122 * n := by
    have hsum : G.edges.card = ∑ v : Fin n, (G.incR v).card := by
      have h1 : (univ : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}) =
          univ.biUnion fun v : Fin n => G.incR v := by
        ext e; simp [BipartitePHP.incR]
      have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) G.incR := by
        intro v₁ _ v₂ _ hne
        change Disjoint (G.incR v₁) (G.incR v₂)
        rw [Finset.disjoint_left]
        intro e h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      calc G.edges.card = Fintype.card {e : Fin (n + 1) × Fin n // e ∈ G.edges} :=
            (Fintype.card_coe G.edges).symm
        _ = (univ : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}).card := rfl
        _ = (univ.biUnion fun v : Fin n => G.incR v).card := by rw [h1]
        _ = ∑ v : Fin n, (G.incR v).card := card_biUnion (fun a _ b _ h => hdisj trivial trivial h)
    calc G.edges.card = ∑ v : Fin n, (G.incR v).card := hsum
      _ ≤ ∑ _v : Fin n, 122 := sum_le_sum fun v _ => hR v
      _ = 122 * n := by simp [mul_comm]
  -- Balanced vertex expansion of `G.nbhd S` for `n + 1 ≤ 3 * S.card ≤ 2 * n`.
  have hexp (S : Finset (Fin (n + 1))) (hS1 : n + 1 ≤ 3 * S.card) (hS2 : 3 * S.card ≤ 2 * n) :
      ((S.card : ℝ) - 2) + (n : ℝ) / (120 * 18000) ≤ ((G.nbhd S).card : ℝ) := by
    let S₀ : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ S
    have hS₀_card_lb : S.card ≤ S₀.card + 1 := by
      have hsub : S ⊆ insert (Fin.last n) (S₀.image Fin.castSucc) := by
        intro u hu
        by_cases hlt : u.val < n
        · refine mem_insert_of_mem (mem_image.mpr ⟨⟨u.val, hlt⟩, ?_, Fin.ext rfl⟩)
          exact mem_filter.mpr ⟨mem_univ _, by simpa using hu⟩
        · exact mem_insert.mpr (.inl (Fin.ext (by have := u.isLt; simp [Fin.val_last]; omega)))
      have hc := (card_le_card hsub).trans (card_insert_le _ _)
      rwa [card_image_of_injective _ (Fin.castSucc_injective n)] at hc
    have hS₀_card_ub : S₀.card ≤ S.card := by
      have hsub : S₀.image Fin.castSucc ⊆ S := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hi).2
      rw [← card_image_of_injective S₀ (Fin.castSucc_injective n)]
      exact card_le_card hsub
    have hS₀_sub : S₀ ⊆ G.nbhd S := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, i.castSucc, (mem_filter.mp hi).2, (hpath i).1⟩
    have hcut_sub : Multigraph.edgeCut ends S₀ ⊆
        (G.nbhd S \ S₀).biUnion fun v => Multigraph.incidence ends v := by
      intro e he
      obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.mp he
      have hne : a ≠ b := fun h => by subst h; exact (mem_compl.mp hb) ha
      refine mem_biUnion.mpr ⟨b, mem_sdiff.mpr ⟨?_, mem_compl.mp hb⟩,
        (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inr rfl, hne⟩⟩
      refine mem_filter.mpr ⟨mem_univ _, a.castSucc, (mem_filter.mp ha).2, ?_⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, e, rfl, hab, hne⟩)
    have hdiff_lb : #(Multigraph.edgeCut ends S₀) ≤ 120 * (G.nbhd S \ S₀).card := by
      calc #(Multigraph.edgeCut ends S₀)
          ≤ #((G.nbhd S \ S₀).biUnion fun v => Multigraph.incidence ends v) := card_le_card hcut_sub
        _ ≤ ∑ v ∈ G.nbhd S \ S₀, #(Multigraph.incidence ends v) := card_biUnion_le
        _ ≤ ∑ _v ∈ G.nbhd S \ S₀, 120 := sum_le_sum fun v _ => hdeg v
        _ = 120 * (G.nbhd S \ S₀).card := by simp [mul_comm]
    -- Show `minBalancedCut ends ≤ #(edgeCut ends S₀) + 120` (adding ≤ 1 vertex if `3 * |S₀| < n`).
    have hcut_S₀_plus : Multigraph.minBalancedCut ends ≤ #(Multigraph.edgeCut ends S₀) + 120 := by
      by_cases hbal : Fintype.card (Fin n) ≤ 3 * S₀.card
      · have hbal2 : 3 * S₀.card ≤ 2 * Fintype.card (Fin n) := by simp; omega
        exact (Multigraph.minBalancedCut_le_card_edgeCut ends hbal hbal2).trans
          (Nat.le_add_right _ _)
      · -- `3 * S₀.card < n ≤ 3 * (S₀.card + 1) ≤ 2 * n`; pick `j ∉ S₀`, set `S₁ := insert j S₀`.
        have hlt_n : S₀.card < n := by simp at hbal; omega
        have hex_j : ∃ j : Fin n, j ∉ S₀ := by
          by_contra hall; push Not at hall
          have : S₀ = univ := eq_univ_iff_forall.mpr hall
          rw [this, card_univ, Fintype.card_fin] at hlt_n; omega
        obtain ⟨j, hj⟩ := hex_j
        let S₁ := insert j S₀
        have hS₁_card : S₁.card = S₀.card + 1 := card_insert_of_notMem hj
        have hbal1 : Fintype.card (Fin n) ≤ 3 * S₁.card := by simp [hS₁_card]; omega
        have hbal2 : 3 * S₁.card ≤ 2 * Fintype.card (Fin n) := by simp [hS₁_card] at hbal ⊢; omega
        have hc1 := Multigraph.minBalancedCut_le_card_edgeCut ends hbal1 hbal2
        have hsub1 : Multigraph.edgeCut ends S₁ ⊆
            Multigraph.edgeCut ends S₀ ∪ Multigraph.incidence ends j := by
          intro e he
          obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.mp he
          have hne : a ≠ b := fun h => by subst h; exact (mem_compl.mp hb) ha
          rcases mem_insert.mp ha with rfl | ha0
          · exact mem_union_right _ ((Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inl rfl, hne⟩)
          · have hb0 : b ∈ S₀ᶜ := mem_compl.mpr fun hm => (mem_compl.mp hb) (mem_insert_of_mem hm)
            exact mem_union_left _ (Multigraph.mem_edgeCut.mpr ⟨a, ha0, b, hb0, hab⟩)
        exact hc1.trans ((card_le_card hsub1).trans
          ((card_union_le _ _).trans (Nat.add_le_add_left (hdeg j) _)))
    have hnbhd_split : (G.nbhd S).card = S₀.card + (G.nbhd S \ S₀).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hS₀_sub]
    have h1 : (n : ℝ) / 18000 ≤ 120 * (((G.nbhd S \ S₀).card : ℝ) + 1) := by
      have hnat : Multigraph.minBalancedCut ends ≤ 120 * ((G.nbhd S \ S₀).card + 1) := by
        have := hcut_S₀_plus.trans (Nat.add_le_add_right hdiff_lb 120)
        omega
      have hcast : (Multigraph.minBalancedCut ends : ℝ) ≤
          120 * (((G.nbhd S \ S₀).card : ℝ) + 1) := by exact_mod_cast hnat
      exact hcut.trans hcast
    have h2 : (S.card : ℝ) - 1 ≤ (S₀.card : ℝ) := by
      have : (S.card : ℝ) ≤ (S₀.card : ℝ) + 1 := by exact_mod_cast hS₀_card_lb
      linarith
    have h3 : ((G.nbhd S).card : ℝ) = (S₀.card : ℝ) + ((G.nbhd S \ S₀).card : ℝ) := by
      exact_mod_cast hnbhd_split
    linarith
  exact ⟨G, hEcard_lb, hEcard_ub, hL, hR, hpath, hexp⟩

/-! ### Part 2: Linear Resolution width via matching-freedom `DuplicatorStrategy` -/

/-- An almost-perfect matching of `G` leaving pigeon `u0` unmatched: a bijection
`f : {u // u ≠ u0} → Fin n` whose edges `(u, f u)` all lie in `G.edges`. -/
structure AlmostPerfectMatching {n : ℕ} (G : BipartitePHP n) (u0 : Fin (n + 1)) where
  /-- Maps each pigeon `u ≠ u0` to its matched hole. -/
  toHole : {u : Fin (n + 1) // u ≠ u0} → Fin n
  /-- Maps each hole `v` back to its matched pigeon `≠ u0`. -/
  toPigeon : Fin n → {u : Fin (n + 1) // u ≠ u0}
  /-- Left inverse. -/
  left_inv : ∀ u, toPigeon (toHole u) = u
  /-- Right inverse. -/
  right_inv : ∀ v, toHole (toPigeon v) = v
  /-- Every matched pair is an edge of `G`. -/
  mem_edges : ∀ v, ((toPigeon v).1, v) ∈ G.edges

/-- Whether edge `e` belongs to `M`. -/
@[expose] def AlmostPerfectMatching.hasEdge {n : ℕ} {G : BipartitePHP n} {u0 : Fin (n + 1)}
    (M : AlmostPerfectMatching G u0) (e : {e : Fin (n + 1) × Fin n // e ∈ G.edges}) : Prop :=
  (M.toPigeon e.1.2).1 = e.1.1

/-- `M` agrees with `(σ, d)` on every queried edge `e ∈ d`. -/
@[expose] def AlmostPerfectMatching.Agrees {n : ℕ} {G : BipartitePHP n} {u0 : Fin (n + 1)}
    (M : AlmostPerfectMatching G u0) (σ : {e : Fin (n + 1) × Fin n // e ∈ G.edges} → Bool)
    (d : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}) : Prop :=
  ∀ e ∈ d, σ e = true ↔ M.hasEdge e

/-- The explicit path matching leaving `u0 : Fin (n + 1)` unmatched when `G` contains all edges
`(i.castSucc, i)` and `(i.succ, i)`. -/
def pathMatching {n : ℕ} (G : BipartitePHP n)
    (hpath : ∀ i : Fin n, (i.castSucc, i) ∈ G.edges ∧ (i.succ, i) ∈ G.edges)
    (u0 : Fin (n + 1)) : AlmostPerfectMatching G u0 where
  toHole u :=
    if h : u.1.val < u0.val then ⟨u.1.val, by omega⟩ else ⟨u.1.val - 1, by omega⟩
  toPigeon v :=
    if h : v.val < u0.val then
      ⟨v.castSucc, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
    else
      ⟨v.succ, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
  left_inv u := by
    apply Subtype.ext; apply Fin.ext
    have hne : u.1.val ≠ u0.val := fun h => u.2 (Fin.ext h)
    by_cases h : u.1.val < u0.val
    · simp [h]
    · have hge : ¬ (u.1.val - 1 < u0.val) := by omega
      simp [h, hge]; omega
  right_inv v := by
    apply Fin.ext
    by_cases h : v.val < u0.val
    · simp [h]
    · have hge : ¬ (v.val + 1 < u0.val) := by omega
      simp [h, hge]
  mem_edges v := by
    split_ifs
    · exact (hpath v).1
    · exact (hpath v).2

/-- Set of pigeons `u0` that can be left unmatched by an almost-perfect matching agreeing with
`(σ, d)`. -/
noncomputable def freePigeons {n : ℕ} (G : BipartitePHP n)
    (σ : {e : Fin (n + 1) × Fin n // e ∈ G.edges} → Bool)
    (d : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}) : Finset (Fin (n + 1)) := by
  classical
  exact univ.filter fun u0 => ∃ M : AlmostPerfectMatching G u0, M.Agrees σ d

/-- Single-step rerouting along `M₀` avoiding `d`: `a → b` if there is a hole `v` such that
`(a, v) ∈ E \ d` and `(b, v) ∈ M₀ \ d`. -/
private def rerouteStep {n : ℕ} {G : BipartitePHP n} {u0 : Fin (n + 1)}
    (M₀ : AlmostPerfectMatching G u0)
    (d : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}) (a b : Fin (n + 1)) : Prop :=
  ∃ (v : Fin n) (hav : (a, v) ∈ G.edges) (hbv : (b, v) ∈ G.edges),
    ⟨(a, v), hav⟩ ∉ d ∧ (M₀.toPigeon v).1 = b ∧ ⟨(b, v), hbv⟩ ∉ d

/-- Flipping a `Nodup` `rerouteStep`-path `u0 = p_0 → p_1 → ... → p_r` in `M₀` produces an
almost-perfect matching leaving `p_r` unmatched and still agreeing with `(σ, d)`. -/
private theorem exists_matching_of_reroute_path {n : ℕ} {G : BipartitePHP n}
    {σ : {e : Fin (n + 1) × Fin n // e ∈ G.edges} → Bool}
    {d : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges}}
    {u0 : Fin (n + 1)} (M₀ : AlmostPerfectMatching G u0) (hM₀ : M₀.Agrees σ d)
    (L : List (Fin (n + 1))) (hLne : L ≠ []) (hhead : L.head hLne = u0)
    (hnd : L.Nodup)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < L.length),
      rerouteStep M₀ d (L[i]'(by omega)) (L[i + 1]'hi)) :
    ∃ M : AlmostPerfectMatching G (L.getLast hLne), M.Agrees σ d := by
  classical
  -- Extract the step holes `vStep i` for `i : Fin (L.length - 1)`.
  let r := L.length - 1
  have hlen : L.length = r + 1 := by
    cases L with | nil => exact absurd rfl hLne | cons _ _ => simp [r]
  let p (i : Fin (r + 1)) : Fin (n + 1) := L[i.val]'(by omega)
  have hp_inj : Function.Injective p := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hp0 : p 0 = u0 := by
    cases L with
    | nil => exact absurd rfl hLne
    | cons a tl => simpa [p] using hhead
  have hplast : p ⟨r, by omega⟩ = L.getLast hLne := by
    simp [p, List.getLast_eq_getElem, r]
  let vStep (i : Fin r) : Fin n := (hchain i.val (by omega)).choose
  have hvStep_edge (i : Fin r) : (p i.castSucc, vStep i) ∈ G.edges :=
    (hchain i.val (by omega)).choose_spec.choose
  have hvStep_edge2 (i : Fin r) : (p i.succ, vStep i) ∈ G.edges :=
    (hchain i.val (by omega)).choose_spec.choose_spec.choose
  have hvStep_notd1 (i : Fin r) : ⟨(p i.castSucc, vStep i), hvStep_edge i⟩ ∉ d :=
    (hchain i.val (by omega)).choose_spec.choose_spec.choose_spec.1
  have hvStep_M0 (i : Fin r) : (M₀.toPigeon (vStep i)).1 = p i.succ :=
    (hchain i.val (by omega)).choose_spec.choose_spec.choose_spec.2.1
  have hvStep_notd2 (i : Fin r) : ⟨(p i.succ, vStep i), hvStep_edge2 i⟩ ∉ d :=
    (hchain i.val (by omega)).choose_spec.choose_spec.choose_spec.2.2
  have hvStep_inj : Function.Injective vStep := fun i j hij => by
    have h1 : p i.succ = p j.succ := (hvStep_M0 i).symm.trans (hij ▸ hvStep_M0 j)
    have h2 := hp_inj h1
    exact Fin.ext (by have := congrArg Fin.val h2; simp at this; omega)
  -- Build the flipped matching `toPigeon' : Fin n → {u // u ≠ p ⟨r, _⟩}` and `toHole'`.
  let toPigeonVal (v : Fin n) : Fin (n + 1) :=
    if h : ∃ i : Fin r, vStep i = v then p h.choose.castSucc else (M₀.toPigeon v).1
  have htoPigeon_ne (v : Fin n) : toPigeonVal v ≠ L.getLast hLne := by
    rw [← hplast]
    dsimp only [toPigeonVal]
    split_ifs with h
    · intro heq; have := hp_inj heq; have := congrArg Fin.val this; simp at this; omega
    · intro heq
      -- `M₀.toPigeon v = p ⟨r, _⟩`. If `r = 0`, `p 0 = u0`, impossible since `(M₀.toPigeon v).2`.
      -- If `r > 0`, `⟨r, _⟩ = ⟨r-1, _⟩.succ`, so `M₀.toPigeon v = M₀.toPigeon (vStep ⟨r-1, _⟩)`,
      -- giving `v = vStep ⟨r-1, _⟩`, contradicting `¬ h`.
      by_cases hr : r = 0
      · have hpr : p ⟨r, by omega⟩ = u0 := by
          have : (⟨r, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hr
          rw [this, hp0]
        exact (M₀.toPigeon v).2 (heq.trans hpr)
      · let ilast : Fin r := ⟨r - 1, by omega⟩
        have hsucc : ilast.succ = ⟨r, by omega⟩ := Fin.ext (by simp [ilast]; omega)
        have h1 : (M₀.toPigeon (vStep ilast)).1 = (M₀.toPigeon v).1 := by
          rw [hvStep_M0 ilast, hsucc, ← heq]
        have h2 : M₀.toPigeon (vStep ilast) = M₀.toPigeon v := Subtype.ext h1
        have hv_eq : vStep ilast = v := by
          have := congrArg M₀.toHole h2
          rwa [M₀.right_inv, M₀.right_inv] at this
        exact h ⟨ilast, hv_eq⟩
  have htoHole_ne (u : {u : Fin (n + 1) // u ≠ L.getLast hLne})
      (h : ¬ ∃ i : Fin r, p i.castSucc = u.1) : u.1 ≠ u0 := by
    intro hu0
    have : u.1 = p 0 := hu0.trans hp0.symm
    by_cases hr : r = 0
    · have hpr : p 0 = L.getLast hLne := by
        rw [← hplast]; congr 1; exact Fin.ext hr.symm
      exact u.2 (this.trans hpr)
    · exact h ⟨⟨0, by omega⟩, this.symm⟩
  let toHoleVal (u : {u : Fin (n + 1) // u ≠ L.getLast hLne}) : Fin n :=
    if h : ∃ i : Fin r, p i.castSucc = u.1 then vStep h.choose
    else M₀.toHole ⟨u.1, htoHole_ne u h⟩
  let M : AlmostPerfectMatching G (L.getLast hLne) := {
    toHole := toHoleVal
    toPigeon := fun v => ⟨toPigeonVal v, htoPigeon_ne v⟩
    left_inv := fun u => by
      apply Subtype.ext
      dsimp only [toPigeonVal, toHoleVal]
      by_cases h1 : ∃ i : Fin r, p i.castSucc = u.1
      · simp only [h1, ↓reduceDIte]
        have h2 : ∃ i : Fin r, vStep i = vStep h1.choose := ⟨h1.choose, rfl⟩
        simp only [h2, ↓reduceDIte]
        have hch : h2.choose = h1.choose := hvStep_inj h2.choose_spec
        rw [hch, h1.choose_spec]
      · simp only [h1, ↓reduceDIte]
        split_ifs with h2
        · exfalso
          obtain ⟨i, hi⟩ := h2
          have hu_eq : u.1 = (M₀.toPigeon (vStep i)).1 := by
            have h1' := congrArg (fun x => (M₀.toPigeon x).1) hi
            simpa [M₀.left_inv] using h1'.symm
          rw [hvStep_M0 i] at hu_eq
          have hlt : i.val + 1 < r := by
            have hne : u.1 ≠ p ⟨r, by omega⟩ := hplast.symm ▸ u.2
            have hne2 : i.val + 1 ≠ r := fun heq => hne (hu_eq.trans (congrArg p (Fin.ext heq)))
            omega
          exact h1 ⟨⟨i.val + 1, hlt⟩, hu_eq.symm⟩
        · simp [M₀.left_inv]
    right_inv := fun v => by
      dsimp only [toPigeonVal, toHoleVal]
      by_cases h1 : ∃ i : Fin r, vStep i = v
      · simp only [h1, ↓reduceDIte]
        have h2 : ∃ i : Fin r, p i.castSucc = p h1.choose.castSucc := ⟨h1.choose, rfl⟩
        simp only [h2, ↓reduceDIte]
        have hch : h2.choose = h1.choose := by
          have h3 := hp_inj h2.choose_spec
          exact Fin.ext (by have := congrArg Fin.val h3; simpa using this)
        rw [hch, h1.choose_spec]
      · simp only [h1, ↓reduceDIte]
        split_ifs with h2
        · exfalso
          obtain ⟨i, hi⟩ := h2
          by_cases hi0 : i.val = 0
          · have : p i.castSucc = u0 := by
              rw [← hp0]; congr 1; exact Fin.ext hi0
            exact (M₀.toPigeon v).2 (hi.symm.trans this)
          · let iprev : Fin r := ⟨i.val - 1, by omega⟩
            have hps : iprev.succ = i.castSucc := Fin.ext (by simp [iprev]; omega)
            have hpeq : M₀.toPigeon (vStep iprev) = M₀.toPigeon v :=
              Subtype.ext (by rw [hvStep_M0 iprev, hps, hi])
            have hveq : vStep iprev = v := by
              have := congrArg M₀.toHole hpeq; rwa [M₀.right_inv, M₀.right_inv] at this
            exact h1 ⟨iprev, hveq⟩
        · simp [M₀.right_inv]
    mem_edges := fun v => by
      dsimp only [toPigeonVal]
      split_ifs with h
      · convert hvStep_edge h.choose using 2
        exact h.choose_spec.symm
      · exact M₀.mem_edges v
  }
  refine ⟨M, fun e he => ?_⟩
  rw [hM₀ e he]
  simp only [AlmostPerfectMatching.hasEdge, M, toPigeonVal]
  split_ifs with h
  · have he1 : p h.choose.castSucc ≠ e.1.1 := by
      intro hpeq
      have hsub : e = ⟨(p h.choose.castSucc, vStep h.choose), hvStep_edge h.choose⟩ :=
        Subtype.ext (Prod.ext hpeq.symm h.choose_spec.symm)
      exact hvStep_notd1 h.choose (hsub ▸ he)
    have he2 : (M₀.toPigeon e.1.2).1 ≠ e.1.1 := by
      intro hpeq
      have h1 : (M₀.toPigeon e.1.2).1 = p h.choose.succ :=
        (congrArg (fun v => (M₀.toPigeon v).1) h.choose_spec.symm).trans (hvStep_M0 h.choose)
      have hsub : e = ⟨(p h.choose.succ, vStep h.choose), hvStep_edge2 h.choose⟩ :=
        Subtype.ext (Prod.ext (h1.symm.trans hpeq).symm h.choose_spec.symm)
      exact hvStep_notd2 h.choose (hsub ▸ he)
    simp [he1, he2]
  · exact Iff.rfl

/-- Matching-freedom closure: for any `u0 ∈ freePigeons G σ d` with matching `M₀`, any neighbor
`v ∈ G.nbhd (freePigeons G σ d)` not hit by `d` has `(M₀.toPigeon v).1 ∈ freePigeons G σ d`. -/
private theorem nbhd_freePigeons_card_le {n : ℕ} (G : BipartitePHP n)
    (σ : {e : Fin (n + 1) × Fin n // e ∈ G.edges} → Bool)
    (d : Finset {e : Fin (n + 1) × Fin n // e ∈ G.edges})
    {u0 : Fin (n + 1)} (hu0 : u0 ∈ freePigeons G σ d) :
    (G.nbhd (freePigeons G σ d)).card + 1 ≤ (freePigeons G σ d).card + d.card := by
  classical
  obtain ⟨M₀, hM₀⟩ := (mem_filter.mp hu0).2
  -- Define `Reach` inductively as reflexive-transitive closure of `rerouteStep M₀ d` from `u0`.
  let Reach (u : Fin (n + 1)) : Prop := Relation.ReflTransGen (rerouteStep M₀ d) u0 u
  -- First show `Reach u → u ∈ freePigeons G σ d` (extract shortest/nodup path and flip).
  have hReach_sub : ∀ u, Reach u → u ∈ freePigeons G σ d := by
    intro u hu
    -- Convert `ReflTransGen` to a list path, then take a minimal-length list path (`Nodup`).
    have hex_list : ∃ L : List (Fin (n + 1)), ∃ hne : L ≠ [],
        L.head hne = u0 ∧ L.getLast hne = u ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), rerouteStep M₀ d (L[i]'(by omega)) (L[i + 1]'hi) := by
      induction hu with
      | refl => exact ⟨[u0], List.cons_ne_nil _ _, rfl, rfl, fun i hi => by simp at hi⟩
      | tail _h₁ hstep ih =>
        rename_i b c
        obtain ⟨L, hne, hhd, hlt, hch⟩ := ih
        refine ⟨L ++ [c], List.append_ne_nil_of_left_ne_nil hne _, ?_, ?_, ?_⟩
        · rwa [List.head_append_of_ne_nil]
        · simp
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases h1 : i + 1 < L.length
          · simpa [List.getElem_append_left (by omega : i < L.length),
              List.getElem_append_left h1] using hch i h1
          · have hi_eq : i + 1 = L.length := by omega
            have hi_last : L[i]'(by omega) = L.getLast hne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [List.getElem_append_left (by omega : i < L.length), hi_last, hlt,
              List.getElem_append_right (by omega : L.length ≤ i + 1)]
            simpa [hi_eq] using hstep
    -- Minimize `L.length` using `Nat.find`.
    let HasLen (len : ℕ) : Prop := ∃ L : List (Fin (n + 1)), ∃ hne : L ≠ [],
      L.length = len ∧ L.head hne = u0 ∧ L.getLast hne = u ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), rerouteStep M₀ d (L[i]'(by omega)) (L[i + 1]'hi)
    have hex_len : ∃ len, HasLen len := by
      obtain ⟨L, hne, h1, h2, h3⟩ := hex_list
      exact ⟨L.length, L, hne, rfl, h1, h2, h3⟩
    let minLen := Nat.find hex_len
    obtain ⟨L, hne, hLlen, hhd, hlt, hch⟩ := Nat.find_spec hex_len
    have hnd : L.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      suffices h : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
          i < j → L[i]'hi ≠ L[j]'hj by
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (h i j hi hj hlt)
        · rfl
        · exact absurd heq.symm (h j i hj hi hgt)
      intro i j hi hj hij heq
      -- Shortcut `L` by removing indices `(i, j]` to get a strictly shorter valid path!
      let L' : List (Fin (n + 1)) := L.take (i + 1) ++ L.drop (j + 1)
      have hL'len : L'.length = i + 1 + (L.length - (j + 1)) := by
        simp [L', List.length_take, List.length_drop]; omega
      have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
      have hL'lt : L'.length < minLen := by omega
      have hL'hd : L'.head hL'ne = u0 := by
        have htlen : (L.take (i + 1)).length = i + 1 := by simp; omega
        rw [List.head_eq_getElem]
        rw [List.getElem_append_left (by omega : 0 < (L.take (i + 1)).length), List.getElem_take]
        exact (List.head_eq_getElem hne).symm.trans hhd
      have hL'last : L'.getLast hL'ne = u := by
        by_cases hdrop : L.drop (j + 1) = []
        · have hj_last : j = L.length - 1 := by
            have := congrArg List.length hdrop; simp at this; omega
          have hL'_eq : L' = L.take (i + 1) := by simp [L', hdrop]
          have hget : L'.getLast hL'ne = L[i]'hi := by
            rw [List.getLast_eq_getElem]
            simp only [hL'_eq, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ L.length),
              Nat.add_sub_cancel, List.getElem_take]
          rw [hget, heq, ← hlt, List.getLast_eq_getElem]
          congr 1
        · have htlen : (L.take (i + 1)).length = i + 1 := by simp; omega
          have hdlen : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
          have hdrop_pos : 0 < (L.drop (j + 1)).length := by
            cases hd : L.drop (j + 1) with
            | nil => exact absurd hd hdrop
            | cons _ _ => simp
          have hlast_eq : L'.getLast hL'ne = L[L.length - 1]'(by omega) := by
            rw [List.getLast_eq_getElem]
            rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ L'.length - 1),
              List.getElem_drop]
            congr 1; omega
          exact hlast_eq.trans ((List.getLast_eq_getElem hne).symm.trans hlt)
      have hL'ch : ∀ (k : ℕ) (hk : k + 1 < L'.length),
          rerouteStep M₀ d (L'[k]'(by omega)) (L'[k + 1]'hk) := by
        intro k hk
        have htlen : (L.take (i + 1)).length = i + 1 := by simp; omega
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by omega : k < (L.take (i + 1)).length),
            List.getElem_append_left (by omega : k + 1 < (L.take (i + 1)).length),
            List.getElem_take, List.getElem_take]
          exact hch k (by omega)
        · by_cases hk2 : k = i
          · subst k
            rw [List.getElem_append_left (by omega : i < (L.take (i + 1)).length),
              List.getElem_take, heq,
              List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ i + 1),
              List.getElem_drop]
            convert hch j (by omega) using 2; omega
          · rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k),
              List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k + 1),
              List.getElem_drop, List.getElem_drop]
            convert hch (j + 1 + (k - (L.take (i + 1)).length)) (by omega) using 2; omega
      exact Nat.find_min hex_len hL'lt ⟨L', hL'ne, rfl, hL'hd, hL'last, hL'ch⟩
    obtain ⟨M, hM⟩ := exists_matching_of_reroute_path M₀ hM₀ L hne hhd hnd hch
    rw [← hlt]
    exact mem_filter.mpr ⟨mem_univ _, M, hM⟩
  -- Second show `u ∈ freePigeons G σ d → Reach u` by following `a ↦ M₀⁻¹(M_u(a))` from `u0`!
  have hFree_sub : ∀ u ∈ freePigeons G σ d, Reach u := by
    intro u hu
    obtain ⟨Mu, hMu⟩ := (mem_filter.mp hu).2
    -- Define the orbit `seq t` stopping at `u`.
    let stepFun (a : Fin (n + 1)) : Fin (n + 1) :=
      if ha : a = u then u else (M₀.toPigeon (Mu.toHole ⟨a, ha⟩)).1
    let seq (t : ℕ) : Fin (n + 1) := stepFun^[t] u0
    have hseq_step (t : ℕ) : seq (t + 1) = stepFun (seq t) :=
      Function.iterate_succ_apply' stepFun t u0
    have hstep_reach (a : Fin (n + 1)) (ha : Reach a) : Reach (stepFun a) := by
      dsimp only [stepFun]
      split_ifs with hau
      · exact hau ▸ ha
      · let v := Mu.toHole ⟨a, hau⟩
        let b := (M₀.toPigeon v).1
        by_cases hab : a = b
        · change Reach b; rwa [← hab]
        · refine Relation.ReflTransGen.tail ha ?_
          have hav : (a, v) ∈ G.edges := by
            have h1 := Mu.mem_edges v
            simpa [v, Mu.left_inv] using h1
          have hnotd1 : ⟨(a, v), hav⟩ ∉ d := by
            intro hmem
            have h1 : σ ⟨(a, v), hav⟩ = true := (hMu _ hmem).mpr (by
              simp [AlmostPerfectMatching.hasEdge, v, Mu.left_inv])
            have h2 : M₀.hasEdge ⟨(a, v), hav⟩ := (hM₀ _ hmem).mp h1
            exact hab h2.symm
          have hnotd2 : ⟨(b, v), M₀.mem_edges v⟩ ∉ d := by
            intro hmem
            have h1 : σ ⟨(b, v), M₀.mem_edges v⟩ = true := (hM₀ _ hmem).mpr rfl
            have h2 : Mu.hasEdge ⟨(b, v), M₀.mem_edges v⟩ := (hMu _ hmem).mp h1
            have h3 : (Mu.toPigeon v).1 = a := by simp [v, Mu.left_inv]
            exact hab (h3.symm.trans h2)
          exact ⟨v, hav, M₀.mem_edges v, hnotd1, rfl, hnotd2⟩
    have hseq_reach : ∀ t, Reach (seq t) := by
      intro t; induction t with
      | zero => exact Relation.ReflTransGen.refl
      | succ t ih => rw [hseq_step]; exact hstep_reach (seq t) ih
    -- Show `∃ t, seq t = u`: otherwise `seq` is injective on `Fin (n + 2)` into `Fin (n + 1)`!
    have hex_hit : ∃ t, seq t = u := by
      by_contra hno
      push Not at hno
      have hseq_inj : Function.Injective seq := by
        -- Prove by strong induction on `i + j` that `seq i = seq j → i = j`.
        have hinj : ∀ s i j, i + j = s → seq i = seq j → i = j := by
          intro s
          induction s using Nat.strongRecOn with
          | ind s ih =>
            intro i j hij heq
            cases i with
            | zero =>
              cases j with
              | zero => rfl
              | succ j =>
                exfalso
                have hne : seq j ≠ u := hno j
                have h1 : seq (j + 1) = (M₀.toPigeon (Mu.toHole ⟨seq j, hne⟩)).1 := by
                  rw [hseq_step]; simp [stepFun, hne]
                exact (M₀.toPigeon _).2 (h1.symm.trans heq.symm)
            | succ i =>
              cases j with
              | zero =>
                exfalso
                have hne : seq i ≠ u := hno i
                have h1 : seq (i + 1) = (M₀.toPigeon (Mu.toHole ⟨seq i, hne⟩)).1 := by
                  rw [hseq_step]; simp [stepFun, hne]
                exact (M₀.toPigeon _).2 (h1.symm.trans heq)
              | succ j =>
                have hni : seq i ≠ u := hno i
                have hnj : seq j ≠ u := hno j
                rw [hseq_step, hseq_step] at heq
                have h1 : (M₀.toPigeon (Mu.toHole ⟨seq i, hni⟩)).1 =
                    (M₀.toPigeon (Mu.toHole ⟨seq j, hnj⟩)).1 := by
                  simpa [stepFun, hni, hnj] using heq
                have h2 : M₀.toPigeon (Mu.toHole ⟨seq i, hni⟩) =
                    M₀.toPigeon (Mu.toHole ⟨seq j, hnj⟩) := Subtype.ext h1
                have h3 : Mu.toHole ⟨seq i, hni⟩ = Mu.toHole ⟨seq j, hnj⟩ := by
                  have := congrArg M₀.toHole h2; rwa [M₀.right_inv, M₀.right_inv] at this
                have h4 : (⟨seq i, hni⟩ : {a // a ≠ u}) = ⟨seq j, hnj⟩ := by
                  have := congrArg Mu.toPigeon h3; rwa [Mu.left_inv, Mu.left_inv] at this
                have h5 : seq i = seq j := congrArg Subtype.val h4
                exact congrArg Nat.succ (ih (i + j) (by omega) i j rfl h5)
        exact fun i j heq => hinj (i + j) i j rfl heq
      have hcard := Fintype.card_le_of_injective (fun t : Fin (n + 2) => seq t.val)
        (fun a b h => Fin.ext (hseq_inj h))
      simp at hcard
    obtain ⟨t, ht⟩ := hex_hit
    exact ht ▸ hseq_reach t
  -- Now bound `|G.nbhd F \ Vd| ≤ |F.erase u0|` via the injection `v ↦ (M₀.toPigeon v).1`!
  let F := freePigeons G σ d
  let Vd : Finset (Fin n) := d.image fun e => e.1.2
  have hinj : (G.nbhd F \ Vd).card ≤ (F.erase u0).card := by
    refine Finset.card_le_card_of_injOn (fun v => (M₀.toPigeon v).1) (fun v hv => ?_)
      (fun v₁ _ v₂ _ heq => by
        have h1 : M₀.toPigeon v₁ = M₀.toPigeon v₂ := Subtype.ext heq
        have h2 := congrArg M₀.toHole h1
        rwa [M₀.right_inv, M₀.right_inv] at h2)
    obtain ⟨hvN, hvNot⟩ := mem_sdiff.mp hv
    obtain ⟨a, haF, hav⟩ := (mem_filter.mp hvN).2
    have hnotd1 : ⟨(a, v), hav⟩ ∉ d := fun hm =>
      hvNot (mem_image.mpr ⟨⟨(a, v), hav⟩, hm, rfl⟩)
    have hnotd2 : ⟨((M₀.toPigeon v).1, v), M₀.mem_edges v⟩ ∉ d := fun hm =>
      hvNot (mem_image.mpr ⟨⟨((M₀.toPigeon v).1, v), M₀.mem_edges v⟩, hm, rfl⟩)
    have hreach_b : Reach (M₀.toPigeon v).1 :=
      Relation.ReflTransGen.tail (hFree_sub a haF) ⟨v, hav, M₀.mem_edges v, hnotd1, rfl, hnotd2⟩
    exact mem_erase.mpr ⟨(M₀.toPigeon v).2, hReach_sub _ hreach_b⟩
  have hcover : (G.nbhd F).card ≤ (G.nbhd F \ Vd).card + Vd.card := by
    have h1 : G.nbhd F ⊆ (G.nbhd F \ Vd) ∪ Vd := by
      intro v hv; by_cases h : v ∈ Vd
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
    exact (card_le_card h1).trans (card_union_le _ _)
  have herase : (F.erase u0).card + 1 = F.card := card_erase_add_one hu0
  have hVd : Vd.card ≤ d.card := card_image_le
  change (G.nbhd F).card + 1 ≤ F.card + d.card
  omega

/-- **Duplicator strategy for onto-functional graph PHP**: when `G` contains the 2-edge path and
satisfies balanced vertex expansion `|G.nbhd S| ≥ |S| - 2 + n / (120 * 18000)`, `G.formula` has
a `DuplicatorStrategy` of width `k` for any `k` with `k + 1 < n / (120 * 18000)`. -/
noncomputable def duplicatorStrategy_ontoFuncGraphPHP {n k : ℕ} (hn : 12 ≤ n)
    (G : BipartitePHP n)
    (hpath : ∀ i : Fin n, (i.castSucc, i) ∈ G.edges ∧ (i.succ, i) ∈ G.edges)
    (hexp : ∀ S : Finset (Fin (n + 1)), n + 1 ≤ 3 * S.card → 3 * S.card ≤ 2 * n →
      ((S.card : ℝ) - 2) + (n : ℝ) / (120 * 18000) ≤ ((G.nbhd S).card : ℝ))
    (hk : (k : ℝ) + 1 < (n : ℝ) / (120 * 18000)) :
    CNF.DuplicatorStrategy G.formula k where
  Mem σ d := d.card ≤ k ∧ 2 * n < 3 * (freePigeons G σ d).card
  nonempty := by
    refine ⟨fun _ => false, ∅, Nat.zero_le k, ?_⟩
    have hall : freePigeons G (fun _ => false) ∅ = univ := by
      ext u0
      simp only [freePigeons, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨pathMatching G hpath u0, fun _ h => (notMem_empty _ h).elim⟩
    rw [hall, card_univ, Fintype.card_fin]; omega
  card_le h := h.1
  restrict h hed := by
    classical
    refine ⟨(card_le_card hed).trans h.1, lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 3 ?_)⟩
    refine card_le_card fun u0 hu0 => ?_
    obtain ⟨M, hM⟩ := (mem_filter.mp hu0).2
    exact mem_filter.mpr ⟨mem_univ _, M, fun e he => hM e (hed he)⟩
  extend := by
    classical
    intro σ d ⟨hdk, hbig⟩ hlt e0
    by_cases he0 : e0 ∈ d
    · exact ⟨σ, fun _ _ => rfl, by rw [insert_eq_of_mem he0]; exact ⟨hdk, hbig⟩⟩
    let σ0 := Function.update σ e0 false
    let σ1 := Function.update σ e0 true
    let d' := insert e0 d
    have hd'_card : d'.card ≤ k := (card_insert_le _ _).trans hlt
    -- Every `u0 ∈ freePigeons G σ d` lands in `freePigeons G σ0 d'` or `freePigeons G σ1 d'`.
    have hsplit : freePigeons G σ d ⊆ freePigeons G σ0 d' ∪ freePigeons G σ1 d' := by
      intro u0 hu0
      obtain ⟨M, hM⟩ := (mem_filter.mp hu0).2
      by_cases hme : M.hasEdge e0
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, M, fun e he => ?_⟩)
        rcases mem_insert.mp he with rfl | hed
        · simp [σ1, hme]
        · by_cases heq : e = e0
          · subst heq; simp [σ1, hme]
          · simpa [σ1, Function.update_of_ne heq] using hM e hed
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, M, fun e he => ?_⟩)
        rcases mem_insert.mp he with rfl | hed
        · simp [σ0, hme]
        · by_cases heq : e = e0
          · subst heq; simp [σ0, hme]
          · simpa [σ0, Function.update_of_ne heq] using hM e hed
    have hsum : (freePigeons G σ d).card ≤
        (freePigeons G σ0 d').card + (freePigeons G σ1 d').card :=
      (card_le_card hsplit).trans (card_union_le _ _)
    -- Helper: if `n + 1 ≤ 3 * |freePigeons G τ d'|`, then `2 * n < 3 * |freePigeons G τ d'|`.
    have hgap : ∀ τ : {e : Fin (n + 1) × Fin n // e ∈ G.edges} → Bool,
        n + 1 ≤ 3 * (freePigeons G τ d').card → 2 * n < 3 * (freePigeons G τ d').card := by
      intro τ hlb
      by_contra hle
      push Not at hle
      have hne : (freePigeons G τ d').Nonempty := card_pos.mp (by omega)
      obtain ⟨u0, hu0⟩ := hne
      have hub_nat := nbhd_freePigeons_card_le G τ d' hu0
      have hub : ((G.nbhd (freePigeons G τ d')).card : ℝ) + 1 ≤
          ((freePigeons G τ d').card : ℝ) + (d'.card : ℝ) := by exact_mod_cast hub_nat
      have hlb_exp := hexp (freePigeons G τ d') hlb hle
      have hd'_r : (d'.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd'_card
      linarith
    -- Pick the larger of `freePigeons G σ0 d'` and `freePigeons G σ1 d'`.
    by_cases h0 : (freePigeons G σ1 d').card ≤ (freePigeons G σ0 d').card
    · exact ⟨σ0, fun x hx => Function.update_of_ne (fun h : x = e0 => he0 (h ▸ hx)) _ _,
        hd'_card, hgap σ0 (by omega)⟩
    · exact ⟨σ1, fun x hx => Function.update_of_ne (fun h : x = e0 => he0 (h ▸ hx)) _ _,
        hd'_card, hgap σ1 (by omega)⟩
  not_falsifies := by
    classical
    intro σ d ⟨_, hbig⟩ c hcF hfals
    have hcard2 : 2 ≤ (freePigeons G σ d).card := by omega
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (freePigeons G σ d).card)
    obtain ⟨M1, hM1⟩ := (mem_filter.mp hu1).2
    obtain ⟨M2, hM2⟩ := (mem_filter.mp hu2).2
    -- If a matching `M` agrees with `(σ, d)` and satisfies `c`, then `(σ, d)` cannot falsify `c`.
    have hnot_of_sat : ∀ {u0 : Fin (n + 1)} (M : AlmostPerfectMatching G u0), M.Agrees σ d →
        c.eval (fun e => decide (M.hasEdge e)) = true → False := by
      intro u0 M hM hsat
      obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ c).mp hsat
      have hlf := hfals l hl
      rcases hlf with ⟨hld, hle⟩
      have hag := hM l.1 hld
      cases hb : l.2 with
      | true =>
        have hm : M.hasEdge l.1 := by simpa [hb] using hlt
        have hst : σ l.1 = true := hag.mpr hm
        simp [hb, hst] at hle
      | false =>
        have hm : ¬ M.hasEdge l.1 := by simpa [hb] using hlt
        have hsf : σ l.1 = false := by cases h : σ l.1 <;> simp_all
        simp [hb, hsf] at hle
    simp only [BipartitePHP.formula, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hcF
    rcases hcF with ((⟨u, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨u, _, e1, he1, e2, ⟨he2, hne⟩, rfl⟩) |
        ⟨v, _, e1, he1, e2, ⟨he2, hne⟩, rfl⟩
    · -- Pigeon clause for `u`: pick `M1` if `u ≠ u1`, else `M2` (since `u1 ≠ u2`).
      by_cases hu : u = u1
      · subst hu
        refine hnot_of_sat M2 hM2 ((Clause.eval_eq_true_iff _ _).mpr ?_)
        let v := M2.toHole ⟨u, hu12⟩
        let e : {e : Fin (n + 1) × Fin n // e ∈ G.edges} :=
          ⟨(u, v), by simpa [v, M2.left_inv] using M2.mem_edges v⟩
        refine ⟨(e, true),
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩), rfl⟩, ?_⟩
        simp [AlmostPerfectMatching.hasEdge, e, v, M2.left_inv]
      · refine hnot_of_sat M1 hM1 ((Clause.eval_eq_true_iff _ _).mpr ?_)
        let v := M1.toHole ⟨u, hu⟩
        let e : {e : Fin (n + 1) × Fin n // e ∈ G.edges} :=
          ⟨(u, v), by simpa [v, M1.left_inv] using M1.mem_edges v⟩
        refine ⟨(e, true),
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩), rfl⟩, ?_⟩
        simp [AlmostPerfectMatching.hasEdge, e, v, M1.left_inv]
    · -- Onto (hole) clause for `v`: satisfied by `M1`!
      refine hnot_of_sat M1 hM1 ((Clause.eval_eq_true_iff _ _).mpr ?_)
      let e : {e : Fin (n + 1) × Fin n // e ∈ G.edges} := ⟨((M1.toPigeon v).1, v), M1.mem_edges v⟩
      refine ⟨(e, true),
        List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩), rfl⟩, ?_⟩
      simp [AlmostPerfectMatching.hasEdge, e]
    · -- Functional clause `[(e1, false), (e2, false)]` at pigeon `u`: satisfied by `M1`!
      refine hnot_of_sat M1 hM1 ((Clause.eval_eq_true_iff _ _).mpr ?_)
      have he1u : e1.1.1 = u := (mem_filter.mp (Finset.mem_toList.mp he1)).2
      have he2u : e2.1.1 = u := (mem_filter.mp (Finset.mem_toList.mp he2)).2
      by_cases hm1 : M1.hasEdge e1
      · refine ⟨(e2, false), by simp, ?_⟩
        simp only [decide_eq_false_iff_not]
        intro hm2
        have h1 : M1.toPigeon e1.1.2 = M1.toPigeon e2.1.2 :=
          Subtype.ext (hm1.trans (he1u.trans (he2u.symm.trans hm2.symm)))
        have h2 : e1.1.2 = e2.1.2 := by
          have := congrArg M1.toHole h1; rwa [M1.right_inv, M1.right_inv] at this
        exact hne (Subtype.ext (Prod.ext (he1u.trans he2u.symm) h2))
      · exact ⟨(e1, false), by simp, by simp [hm1]⟩
    · -- Injective clause `[(e1, false), (e2, false)]` at hole `v`: satisfied by `M1`!
      refine hnot_of_sat M1 hM1 ((Clause.eval_eq_true_iff _ _).mpr ?_)
      have he1v : e1.1.2 = v := (mem_filter.mp (Finset.mem_toList.mp he1)).2
      have he2v : e2.1.2 = v := (mem_filter.mp (Finset.mem_toList.mp he2)).2
      by_cases hm1 : M1.hasEdge e1
      · refine ⟨(e2, false), by simp, ?_⟩
        simp only [decide_eq_false_iff_not]
        intro hm2
        have h1 : e1.1.1 = e2.1.1 := hm1.symm.trans (by rw [he1v, ← he2v]; exact hm2)
        exact hne (Subtype.ext (Prod.ext h1 (he1v.trans he2v.symm)))
      · exact ⟨(e1, false), by simp, by simp [hm1]⟩


/-- Every clause of `G.formula` has pairwise distinct variables (`(c.map Prod.fst).Nodup`). -/
theorem BipartitePHP.formula_var_nodup {n : ℕ} (G : BipartitePHP n) :
    ∀ c ∈ G.formula, (c.map Prod.fst).Nodup := by
  classical
  intro c hc
  simp only [BipartitePHP.formula, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq] at hc
  rcases hc with ((⟨u, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨u, _, e₁, _, e₂, ⟨_, hne⟩, rfl⟩) |
      ⟨v, _, e₁, _, e₂, ⟨_, hne⟩, rfl⟩
  · simpa [List.map_map, Function.comp_def] using Finset.nodup_toList (G.incL u)
  · simpa [List.map_map, Function.comp_def] using Finset.nodup_toList (G.incR v)
  · simp [hne]
  · simp [hne]

/-! ### Bounded-degree Nullstellensatz refutation over any commutative ring -/

section Nullstellensatz

variable {R : Type*} [CommRing R]

/-- Expansion of `∏_{e ∈ S} (1 - X e) = ∑_{T ⊆ S} (-1)^|T| ∏_{e ∈ T} X e`. -/
private theorem prod_one_sub_X {σ : Type*} (S : Finset σ) :
    ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) =
      ∑ T ∈ S.powerset, ((-1 : MvPolynomial σ R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
  classical
  have h1 : ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) =
      ∏ e ∈ S, ((-MvPolynomial.X e : MvPolynomial σ R) + 1) := by
    refine prod_congr rfl fun e _ => by ring
  rw [h1, Finset.prod_add]
  refine sum_congr rfl fun T _ => ?_
  simp only [prod_const_one, mul_one]
  rw [show (∏ e ∈ T, (-MvPolynomial.X e : MvPolynomial σ R)) =
      ∏ e ∈ T, ((-1 : MvPolynomial σ R) * MvPolynomial.X e) from
    prod_congr rfl fun e _ => by ring]
  rw [Finset.prod_mul_distrib, prod_const]

/-- `toBoolPoly` of a list of positive literals `S.toList.map (·, true)` equals
`∏_{e ∈ S} (1 - X e)`. -/
private theorem toBoolPoly_pos_list {σ : Type*} (S : Finset σ) :
    Clause.toBoolPoly R (S.toList.map fun e => (e, true)) =
      ∏ e ∈ S, (1 - MvPolynomial.X e : MvPolynomial σ R) := by
  classical
  have hgen : ∀ L : List σ,
      Clause.toBoolPoly R (L.map fun e => (e, true)) =
        (L.map fun e => (1 - MvPolynomial.X e : MvPolynomial σ R)).prod := by
    intro L
    induction L with
    | nil => simp [Clause.toBoolPoly_nil]
    | cons a tl ih =>
      simp only [List.map_cons, Clause.toBoolPoly_cons, Literal.truthPoly,
        ↓reduceIte, List.prod_cons, ih]
  rw [hgen, Finset.prod_eq_multiset_prod, ← Finset.coe_toList S, Multiset.map_coe,
    Multiset.prod_coe]

/-- `toBoolPoly` of `[(e₁, false), (e₂, false)]` equals `X e₁ * X e₂`. -/
private theorem toBoolPoly_pair_false {σ : Type*} (e₁ e₂ : σ) :
    Clause.toBoolPoly R [(e₁, false), (e₂, false)] =
      (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial σ R) := by
  simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]

/-- **Unlifted Nullstellensatz refutation of `G.formula`** over ANY commutative ring `R` in degree
at most `d` (`2 ≤ d`, `∀ u, deg u ≤ d`, `∀ v, deg v ≤ d`), using ONLY `G.formula.toBoolPolys R`
(no `boolAxioms` needed). -/
theorem ns_refutableInDegree_ontoFuncGraphPHP {n d : ℕ} (hd : 2 ≤ d) (G : BipartitePHP n)
    (hL : ∀ u, (G.incL u).card ≤ d) (hR : ∀ v, (G.incR v).card ≤ d) :
    NS.RefutableInDegree (G.formula.toBoolPolys R) d := by
  classical
  let V := {e : Fin (n + 1) × Fin n // e ∈ G.edges}
  -- Helper: for any subset `S : Finset V` with `|S| ≤ d` whose positive clause and negative pair
  -- clauses belong to `G.formula`, `1 - ∑_{e ∈ S} X e` has an NS proof from `G.formula.toBoolPolys
  -- R`
  -- of degree `≤ d`.
  have hstar : ∀ (S : Finset V), S.card ≤ d →
      (S.toList.map fun e => (e, true)) ∈ G.formula →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → [(e₁, false), (e₂, false)] ∈ G.formula) →
      ∃ P : Fin (G.formula.toBoolPolys R).length → MvPolynomial V R,
        NS.IsProof (G.formula.toBoolPolys R) P (1 - ∑ e ∈ S, MvPolynomial.X e) ∧
        NS.degree (G.formula.toBoolPolys R) P ≤ d := by
    intro S hSd hpos hpair
    -- Identity: `1 - ∑_{e ∈ S} X e = ∏_{e ∈ S} (1 - X e) - ∑_{T ⊆ S, |T| ≥ 2} (-1)^|T| ∏_{e ∈ T} X
    -- e`.
    let bigT := S.powerset.filter fun T => 2 ≤ T.card
    have hid : (1 - ∑ e ∈ S, (MvPolynomial.X e : MvPolynomial V R)) =
        (∏ e ∈ S, (1 - MvPolynomial.X e)) +
          ∑ T ∈ bigT, (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e := by
      have hexp := prod_one_sub_X (R := R) S
      -- Partition `S.powerset` into `|T| = 0`, `|T| = 1`, and `|T| ≥ 2`.
      have hpart : ∑ T ∈ S.powerset, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T,
        MvPolynomial.X e =
          1 - (∑ e ∈ S, MvPolynomial.X e) +
            ∑ T ∈ bigT, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
        let small01 := S.powerset.filter fun T => T.card < 2
        have hdisj : Disjoint small01 bigT := by
          rw [Finset.disjoint_left]; intro T h1 h2
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hunion : small01 ∪ bigT = S.powerset := by
          ext T
          simp only [mem_union, small01, bigT, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hlt : T.card < 2
            · exact .inl ⟨h, hlt⟩
            · exact .inr ⟨h, by omega⟩
        rw [← hunion, sum_union hdisj]
        congr 1
        have h01 : small01 = insert ∅ (S.image fun e => ({e} : Finset V)) := by
          ext T
          simp only [small01, mem_filter, mem_powerset, mem_insert, mem_image]
          constructor
          · rintro ⟨hTS, hlt⟩
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
            · left; exact card_eq_zero.mp h0
            · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
              exact .inr ⟨e, hTS (mem_singleton_self e), rfl⟩
          · rintro (rfl | ⟨e, heS, rfl⟩)
            · exact ⟨empty_subset _, by simp⟩
            · exact ⟨singleton_subset_iff.mpr heS, by simp⟩
        rw [h01, sum_insert (by simp), sum_image (fun _ _ _ _ h => singleton_injective h)]
        simp [sub_eq_add_neg, Finset.sum_neg_distrib]
      rw [hexp, hpart]
      have hneg : ∑ T ∈ bigT, (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e =
          - ∑ T ∈ bigT, ((-1 : MvPolynomial V R) ^ T.card) * ∏ e ∈ T, MvPolynomial.X e := by
        rw [← Finset.sum_neg_distrib]
        exact sum_congr rfl fun T _ => by ring
      rw [hneg]; ring
    -- Build index set `Option bigT`: `none` for positive clause, `some T` for each `T ∈ bigT`.
    have hpick (T : Finset V) (hT : T ∈ bigT) :
        ∃ (e₁ e₂ : V), e₁ ∈ T ∧ e₂ ∈ T ∧ e₁ ≠ e₂ := by
      have h2 : 1 < T.card := by have := (mem_filter.mp hT).2; omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
      exact ⟨e₁, e₂, he₁, he₂, hne⟩
    let idxSet : Finset (Option (Finset V)) := insert none (bigT.image some)
    let fIdx : Option (Finset V) → MvPolynomial V R
      | none => Clause.toBoolPoly R (S.toList.map fun e => (e, true))
      | some T =>
        if hT : T ∈ bigT then
          let e₁ := (hpick T hT).choose
          let e₂ := (hpick T hT).choose_spec.choose
          Clause.toBoolPoly R [(e₁, false), (e₂, false)]
        else 0
    let gIdx : Option (Finset V) → MvPolynomial V R
      | none => 1
      | some T =>
        if hT : T ∈ bigT then
          let e₁ := (hpick T hT).choose
          let e₂ := (hpick T hT).choose_spec.choose
          (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e
        else 0
    have hsum_eq : ∑ t ∈ idxSet, fIdx t * gIdx t = 1 - ∑ e ∈ S, MvPolynomial.X e := by
      rw [hid, show idxSet = insert none (bigT.image some) from rfl,
        sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [fIdx, gIdx, mul_one, toBoolPoly_pos_list]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      simp only [hT, ↓reduceDIte, toBoolPoly_pair_false]
      set e₁ := (hpick T hT).choose
      set e₂ := (hpick T hT).choose_spec.choose
      have he₁ : e₁ ∈ T := (hpick T hT).choose_spec.choose_spec.1
      have he₂ : e₂ ∈ T := (hpick T hT).choose_spec.choose_spec.2.1
      have hne : e₁ ≠ e₂ := (hpick T hT).choose_spec.choose_spec.2.2
      have he₂' : e₂ ∈ T.erase e₁ := mem_erase.mpr ⟨hne.symm, he₂⟩
      have hprod : MvPolynomial.X e₁ * MvPolynomial.X e₂ *
          ∏ e ∈ (T.erase e₁).erase e₂, (MvPolynomial.X e : MvPolynomial V R) =
          ∏ e ∈ T, MvPolynomial.X e := by
        rw [mul_assoc, Finset.mul_prod_erase (T.erase e₁) _ he₂', Finset.mul_prod_erase T _ he₁]
      calc (MvPolynomial.X e₁ * MvPolynomial.X e₂) *
            ((-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e)
          = (-((-1 : MvPolynomial V R) ^ T.card)) *
              (MvPolynomial.X e₁ * MvPolynomial.X e₂ *
                ∏ e ∈ (T.erase e₁).erase e₂, MvPolynomial.X e) := by ring
        _ = (-((-1 : MvPolynomial V R) ^ T.card)) * ∏ e ∈ T, MvPolynomial.X e := by rw [hprod]
    obtain ⟨P, hPproof, hPdeg⟩ := NS.exists_isProof_of_sum (F := G.formula.toBoolPolys R)
      idxSet fIdx gIdx
      (fun t ht => by
        rcases mem_insert.mp ht with rfl | ht'
        · exact List.mem_map.mpr ⟨_, hpos, rfl⟩
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp ht'
          simp only [fIdx, hT, ↓reduceDIte]
          have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
          have h1 := (hpick T hT).choose_spec.choose_spec
          exact List.mem_map.mpr ⟨_, hpair _ (hTS h1.1) _ (hTS h1.2.1) h1.2.2, rfl⟩)
      (d := d)
      (fun t ht _ => by
        rcases mem_insert.mp ht with rfl | ht'
        · simp only [fIdx, gIdx, MvPolynomial.totalDegree_one, add_zero]
          refine (Clause.totalDegree_toBoolPoly_le _).trans ?_
          simpa using hSd
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp ht'
          simp only [fIdx, gIdx, hT, ↓reduceDIte]
          have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
          have hTle : T.card ≤ d := (card_le_card hTS).trans hSd
          have hTge2 : 2 ≤ T.card := (mem_filter.mp hT).2
          have h1 := (hpick T hT).choose_spec.choose_spec
          have hf_deg : (Clause.toBoolPoly R [((hpick T hT).choose, false),
              ((hpick T hT).choose_spec.choose, false)]).totalDegree ≤ 2 :=
            (Clause.totalDegree_toBoolPoly_le _).trans (by simp)
          have hsign_deg : (-((-1 : MvPolynomial V R) ^ T.card)).totalDegree = 0 := by
            rw [MvPolynomial.totalDegree_neg]
            have h1' : (-1 : MvPolynomial V R) ^ T.card = MvPolynomial.C ((-1 : R) ^ T.card) := by
              rw [map_pow, map_neg, map_one]
            rw [h1', MvPolynomial.totalDegree_C]
          have hprod_deg :
              (∏ e ∈ (T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose,
                (MvPolynomial.X e : MvPolynomial V R)).totalDegree ≤ T.card - 2 := by
            refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc ∑ e ∈ (T.erase _).erase _, (MvPolynomial.X e : MvPolynomial V R).totalDegree
                ≤ ∑ _e ∈ (T.erase _).erase _, 1 :=
                  sum_le_sum fun _ _ => MvPolynomial.totalDegree_X_le _
              _ = ((T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose).card := by
                simp
              _ = T.card - 2 := by
                have he₂' : (hpick T hT).choose_spec.choose ∈ T.erase (hpick T hT).choose :=
                  mem_erase.mpr ⟨h1.2.2.symm, h1.2.1⟩
                rw [card_erase_of_mem he₂', card_erase_of_mem h1.1]; omega
          have hg_deg : ((-((-1 : MvPolynomial V R) ^ T.card)) *
              ∏ e ∈ (T.erase (hpick T hT).choose).erase (hpick T hT).choose_spec.choose,
                MvPolynomial.X e).totalDegree ≤ T.card - 2 := by
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [hsign_deg, zero_add]; exact hprod_deg
          omega)
    rw [hsum_eq] at hPproof
    exact ⟨P, hPproof, hPdeg⟩
  -- Apply `hstar` to every pigeon `u : Fin (n + 1)` and every hole `v : Fin n`, then sum!
  have hL_proof (u : Fin (n + 1)) := hstar (G.incL u) (hL u)
    (by
      simp only [BipartitePHP.formula, List.mem_append, List.mem_map]
      exact .inl (.inl (.inl ⟨u, List.mem_finRange u, rfl⟩)))
    (fun e₁ he₁ e₂ he₂ hne => by
      simp only [BipartitePHP.formula, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact .inl (.inr ⟨u, List.mem_finRange u, e₁, Finset.mem_toList.mpr he₁,
        e₂, ⟨Finset.mem_toList.mpr he₂, hne⟩, rfl⟩))
  have hR_proof (v : Fin n) := hstar (G.incR v) (hR v)
    (by
      simp only [BipartitePHP.formula, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨v, List.mem_finRange v, rfl⟩)))
    (fun e₁ he₁ e₂ he₂ hne => by
      simp only [BipartitePHP.formula, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact .inr ⟨v, List.mem_finRange v, e₁, Finset.mem_toList.mpr he₁,
        e₂, ⟨Finset.mem_toList.mpr he₂, hne⟩, rfl⟩)
  let PL (u : Fin (n + 1)) := (hL_proof u).choose
  let PR (v : Fin n) := (hR_proof v).choose
  let Ptot : Fin (G.formula.toBoolPolys R).length → MvPolynomial V R := fun i =>
    (∑ u : Fin (n + 1), PL u i) - ∑ v : Fin n, PR v i
  refine ⟨Ptot, ?_, ?_⟩
  · -- Verify `∑ i, F_i * Ptot i = 1`.
    unfold NS.IsProof
    have hsum1 : ∑ i : Fin (G.formula.toBoolPolys R).length,
        (G.formula.toBoolPolys R).get i * Ptot i =
        (∑ u : Fin (n + 1), ∑ i, (G.formula.toBoolPolys R).get i * PL u i) -
          (∑ v : Fin n, ∑ i, (G.formula.toBoolPolys R).get i * PR v i) := by
      simp only [Ptot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hsum1]
    have h1 : ∀ u, ∑ i, (G.formula.toBoolPolys R).get i * PL u i =
        1 - ∑ e ∈ G.incL u, MvPolynomial.X e := fun u => (hL_proof u).choose_spec.1
    have h2 : ∀ v, ∑ i, (G.formula.toBoolPolys R).get i * PR v i =
        1 - ∑ e ∈ G.incR v, MvPolynomial.X e := fun v => (hR_proof v).choose_spec.1
    simp only [h1, h2, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hedgeL : ∑ u : Fin (n + 1), ∑ e ∈ G.incL u, (MvPolynomial.X e : MvPolynomial V R) =
        ∑ e : V, MvPolynomial.X e := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext e; simp [BipartitePHP.incL]
      · intro u₁ _ u₂ _ hne
        change Disjoint (G.incL u₁) (G.incL u₂)
        rw [Finset.disjoint_left]
        intro e ha hb
        simp only [BipartitePHP.incL, mem_filter] at ha hb
        exact hne (ha.2.symm.trans hb.2)
    have hedgeR : ∑ v : Fin n, ∑ e ∈ G.incR v, (MvPolynomial.X e : MvPolynomial V R) =
        ∑ e : V, MvPolynomial.X e := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext e; simp [BipartitePHP.incR]
      · intro v₁ _ v₂ _ hne
        change Disjoint (G.incR v₁) (G.incR v₂)
        rw [Finset.disjoint_left]
        intro e ha hb
        simp only [BipartitePHP.incR, mem_filter] at ha hb
        exact hne (ha.2.symm.trans hb.2)
    rw [hedgeL, hedgeR]
    push_cast; ring
  · -- Verify degree `≤ d`.
    rw [NS.degree_le_iff]
    intro i _
    have hPL_deg (u : Fin (n + 1)) :
        PL u i = 0 ∨ ((G.formula.toBoolPolys R).get i).totalDegree + (PL u i).totalDegree ≤ d := by
      by_cases hz : PL u i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp (hL_proof u).choose_spec.2) i hz)
    have hPR_deg (v : Fin n) :
        PR v i = 0 ∨ ((G.formula.toBoolPolys R).get i).totalDegree + (PR v i).totalDegree ≤ d := by
      by_cases hz : PR v i = 0
      · exact .inl hz
      · exact .inr ((NS.degree_le_iff.mp (hR_proof v).choose_spec.2) i hz)
    -- Bound `(Ptot i).totalDegree ≤ d - ((G.formula.toBoolPolys R).get i).totalDegree` whenever
    -- `Ptot i ≠ 0`!
    have hdeg_le_fi : ((G.formula.toBoolPolys R).get i).totalDegree ≤ d := by
      have hmem : (G.formula.toBoolPolys R).get i ∈ G.formula.toBoolPolys R := List.get_mem _ i
      obtain ⟨c, hcF, hceq⟩ := List.mem_map.mp hmem
      rw [← hceq]
      exact (Clause.totalDegree_toBoolPoly_le c).trans
        ((BipartitePHP.formula_nodup_and_length hd G hL hR c hcF).2)
    have hPtot_deg : (Ptot i).totalDegree ≤ d - ((G.formula.toBoolPolys R).get i).totalDegree := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ => ?_)
        rcases hPL_deg u with hz | hle
        · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
        rcases hPR_deg v with hz | hle
        · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · omega
    omega

end Nullstellensatz

end CslibFrontier.Logics.Propositional.Pigeonhole.GraphPHP
