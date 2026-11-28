module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Reversible Resolution and MaxSAT Resolution

Reversible Resolution (`RevRes`) is a multiset-based propositional proof system whose transition
steps preserve the number of clauses falsified by every Boolean assignment. Each step either
reversibly weakens a clause `C` into `C ∨ v` and `C ∨ ¬v` (for a variable `v` not occurring in
`C`), or applies the exact inverse resolution step combining `C ∨ v` and `C ∨ ¬v` back into `C`.

This module defines reversible clauses, steps, derivations, refutations (`IsRefutation` and
terminal-weakening refutations `IsRefutationT`), and MaxSAT Resolution with weakening (`MaxResW`),
and establishes:
- Reversal symmetry, composition, and framing combinators for `RevResDeriv`.
- Exact invariance of the count of falsified clauses under every `RevRes` derivation and
  consequent soundness (`revRes_sound`).
- Simulation of every `MaxResW` step and refutation in `RevRes` (`revRes_simulate_maxResW`).
- Size- and width-preserving simulation of `RevRes` refutations in standard Resolution
  (`resolution_of_revRes`).

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.RevClause`: clauses as finite sets of literals.
* `CslibFrontier.Logics.Propositional.Resolution.RevResStep`: single reversible weakening or
  resolution step on clause multisets.
* `CslibFrontier.Logics.Propositional.Resolution.RevResDeriv`: chain of reversible steps with
  size and width complexity measures.
* `CslibFrontier.Logics.Propositional.Resolution.MaxResStep`,
  `CslibFrontier.Logics.Propositional.Resolution.MaxResRefutation`: MaxSAT Resolution steps and
  refutations.

## Main results

* `CslibFrontier.Logics.Propositional.Resolution.revResDeriv_count_false`: every `RevRes`
  derivation preserves the number of falsified clauses under every truth assignment.
* `CslibFrontier.Logics.Propositional.Resolution.revRes_sound`: soundness of `RevRes`.
* `CslibFrontier.Logics.Propositional.Resolution.revRes_simulate_maxResW`: `RevRes` simulates
  `MaxResW`.
* `CslibFrontier.Logics.Propositional.Resolution.resolution_of_revRes`: Resolution simulates
  `RevRes` with no increase in size or width.
-/

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib Cslib.Logic.PL

public section

/-- A clause represented as a finite set of literals, for multiset-based proof systems. -/
public abbrev RevClause (V : Type*) := Finset (Literal V)

/-- Evaluate a `RevClause` under a Boolean assignment. -/
@[expose] public def evalRevClause {V : Type*} (σ : V → Bool) (C : RevClause V) : Bool :=
  decide (∃ l ∈ C, σ l.1 = l.2)

public theorem evalRevClause_eq_true_iff {V : Type*} (σ : V → Bool) (C : RevClause V) :
    evalRevClause σ C = true ↔ ∃ l ∈ C, σ l.1 = l.2 := by
  simp [evalRevClause]

public theorem evalRevClause_insert {V : Type*} [DecidableEq V] (σ : V → Bool)
    (l : Literal V) (C : RevClause V) :
    evalRevClause σ (insert l C) = (decide (σ l.1 = l.2) || evalRevClause σ C) := by
  apply Bool.eq_iff_iff.mpr
  simp [evalRevClause_eq_true_iff]

public theorem evalRevClause_toFinset {V : Type*} [DecidableEq V]
    (σ : V → Bool) (c : Clause V) :
    evalRevClause σ c.toFinset = c.eval σ := by
  apply Bool.eq_iff_iff.mpr
  rw [evalRevClause_eq_true_iff, Clause.eval_eq_true_iff]
  simp

/-- Maximum width of a clause list. -/
@[expose] public def maxClauseWidth {V : Type*} [DecidableEq V] (ls : List (Clause V)) : ℕ :=
  ls.foldr (fun c acc => max c.width acc) 0

/-- Single Reversible Resolution step on multisets of clauses: either reversible weakening
`C ⊢ C ∨ v, C ∨ ¬v` or reversible resolution `C ∨ v, C ∨ ¬v ⊢ C`. -/
public inductive RevResStep (V : Type*) [DecidableEq V] :
    Multiset (RevClause V) → Multiset (RevClause V) → Prop
  | weaken (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) :
      RevResStep V (C ::ₘ rest) (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest)
  | resolve (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) :
      RevResStep V (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest) (C ::ₘ rest)

public theorem RevResStep.symm {V : Type*} [DecidableEq V] {M N : Multiset (RevClause V)}
    (h : RevResStep V M N) : RevResStep V N M := by
  cases h with
  | weaken rest C v hp hn => exact RevResStep.resolve rest C v hp hn
  | resolve rest C v hp hn => exact RevResStep.weaken rest C v hp hn

public theorem RevResStep.add_right {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) (K : Multiset (RevClause V)) :
    RevResStep V (M + K) (N + K) := by
  cases h with
  | weaken rest C v hp hn =>
    simpa [Multiset.cons_add] using RevResStep.weaken (rest + K) C v hp hn
  | resolve rest C v hp hn =>
    simpa [Multiset.cons_add] using RevResStep.resolve (rest + K) C v hp hn

/-- A Reversible Resolution derivation: a nonempty list of configurations where adjacent
configurations differ by one `RevResStep`. -/
public structure RevResDeriv (V : Type*) [DecidableEq V] where
  /-- Sequence of clause multisets. -/
  configs : List (Multiset (RevClause V))
  /-- Nonempty sequence. -/
  nonempty : configs ≠ []
  /-- Each transition is a valid reversible step. -/
  valid : configs.IsChain (RevResStep V)

/-- Initial configuration of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.start {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    Multiset (RevClause V) :=
  π.configs.head π.nonempty

/-- Final configuration of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.finish {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    Multiset (RevClause V) :=
  π.configs.getLast π.nonempty

/-- Configuration-sum size `∑_{i} |𝒞_i|` of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.size {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  (π.configs.map Multiset.card).sum

/-- Number of rule applications of a `RevRes` derivation. -/
@[expose] public def RevResDeriv.steps {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  π.configs.length - 1

/-- Width of a `RevRes` derivation: maximum cardinality of any clause in any configuration. -/
@[expose] public def RevResDeriv.width {V : Type*} [DecidableEq V] (π : RevResDeriv V) : ℕ :=
  π.configs.foldr (fun M acc => max (M.toFinset.sup Finset.card) acc) 0

/-- A `RevRes` refutation of `φ`: starts from a multiset of clauses from `φ` and contains `∅`
in its final configuration. -/
@[expose] public def RevResDeriv.IsRefutation {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (φ : CNF V) : Prop :=
  (∀ C ∈ π.start, ∃ c ∈ φ, c.toFinset = C) ∧ (∅ : RevClause V) ∈ π.finish

/-- A `RevResT` refutation of `φ`: a `RevRes` refutation whose final configuration consists of
one distinguished copy of `∅` together with terminal clauses that are each weakenings of clauses
in `φ`. -/
@[expose] public def RevResDeriv.IsRefutationT {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (φ : CNF V) : Prop :=
  (∀ C ∈ π.start, ∃ c ∈ φ, c.toFinset = C) ∧
  ∃ rest : Multiset (RevClause V), π.finish = (∅ : RevClause V) ::ₘ rest ∧
    ∀ C ∈ rest, ∃ c ∈ φ, c.toFinset ⊆ C

private theorem revWidth_list_le_iff {V : Type*} [DecidableEq V]
    (L : List (Multiset (RevClause V))) (d : ℕ) :
    L.foldr (fun M acc => max (M.toFinset.sup Finset.card) acc) 0 ≤ d ↔
      ∀ M ∈ L, ∀ C ∈ M, C.card ≤ d := by
  induction L with
  | nil => simp
  | cons M tl ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp,
      Finset.sup_le_iff, Multiset.mem_toFinset]

public theorem RevResDeriv.width_le_iff {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (d : ℕ) :
    π.width ≤ d ↔ ∀ M ∈ π.configs, ∀ C ∈ M, C.card ≤ d :=
  revWidth_list_le_iff π.configs d

public theorem RevResDeriv.card_le_width {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) {M : Multiset (RevClause V)} (hM : M ∈ π.configs)
    {C : RevClause V} (hC : C ∈ M) :
    C.card ≤ π.width :=
  (π.width_le_iff π.width).mp le_rfl M hM C hC

/-- Reflexive 1-configuration `RevRes` derivation. -/
public def RevResDeriv.refl {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    RevResDeriv V where
  configs := [M]
  nonempty := List.cons_ne_nil _ _
  valid := List.isChain_singleton M

/-- Single-step `RevRes` derivation. -/
public def RevResDeriv.single {V : Type*} [DecidableEq V] {M N : Multiset (RevClause V)}
    (h : RevResStep V M N) : RevResDeriv V where
  configs := [M, N]
  nonempty := List.cons_ne_nil _ _
  valid := by simp [h]

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: tl, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_reverse_of_symm hsym h.2
    rw [List.reverse_cons]
    have hne : (b :: tl).reverse ≠ [] := by simp
    have hlast : (b :: tl).reverse.getLast hne = b := by simp
    rw [List.isChain_append]
    refine ⟨ih, List.isChain_singleton a, ?_⟩
    intro x hx y hy
    simp only [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hlast]
    exact hsym h.1

/-- Reverse a `RevRes` derivation using reversibility of `RevResStep`. -/
public def RevResDeriv.symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    RevResDeriv V where
  configs := π.configs.reverse
  nonempty := by simp [π.nonempty]
  valid := isChain_reverse_of_symm RevResStep.symm π.valid

public theorem RevResDeriv.start_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.start = π.finish := by
  simp [RevResDeriv.symm, RevResDeriv.start, RevResDeriv.finish, List.head_reverse]

public theorem RevResDeriv.finish_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.finish = π.start := by
  simp [RevResDeriv.symm, RevResDeriv.start, RevResDeriv.finish, List.getLast_reverse]

public theorem RevResDeriv.size_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.size = π.size := by
  simp [RevResDeriv.symm, RevResDeriv.size, List.map_reverse, List.sum_reverse]

public theorem RevResDeriv.width_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.width = π.width := by
  apply le_antisymm
  · rw [RevResDeriv.width_le_iff]
    intro M hM C hC
    exact π.card_le_width (List.mem_reverse.mp hM) hC
  · rw [RevResDeriv.width_le_iff]
    intro M hM C hC
    exact π.symm.card_le_width (List.mem_reverse.mpr hM) hC

/-- Compose two `RevRes` derivations when `π₁.finish = π₂.start`. -/
public def RevResDeriv.trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) : RevResDeriv V where
  configs := π₁.configs ++ π₂.configs.tail
  nonempty := List.append_ne_nil_of_left_ne_nil π₁.nonempty _
  valid := by
    cases h2 : π₂.configs with
    | nil => exact absurd h2 π₂.nonempty
    | cons m2 tl2 =>
      simp only [List.tail_cons]
      have hv2 := π₂.valid
      rw [h2] at hv2
      cases tl2 with
      | nil => simpa using π₁.valid
      | cons m3 tl3 =>
        rw [List.isChain_cons_cons] at hv2
        rw [List.isChain_append]
        refine ⟨π₁.valid, hv2.2, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_eq_some_getLast π₁.nonempty, Option.mem_def,
          Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        have hstart2 : π₂.start = m2 := by simp [RevResDeriv.start, h2]
        have hfin1 : π₁.configs.getLast π₁.nonempty = m2 := hlink.trans hstart2
        rw [hfin1]
        exact hv2.1

public theorem RevResDeriv.start_trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).start = π₁.start := by
  simp [RevResDeriv.trans, RevResDeriv.start, List.head_append_of_ne_nil π₁.nonempty]

public theorem RevResDeriv.finish_trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).finish = π₂.finish := by
  rcases π₂ with ⟨configs, nonempty, valid⟩
  unfold RevResDeriv.trans RevResDeriv.finish
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons m2 tl2 =>
    cases tl2 with
    | nil =>
      simp only [List.tail_cons, List.append_nil]
      simpa [RevResDeriv.start, RevResDeriv.finish] using hlink
    | cons m3 tl3 =>
      simp only [List.tail_cons]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl

public theorem RevResDeriv.size_trans_le {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).size ≤ π₁.size + π₂.size := by
  unfold RevResDeriv.trans RevResDeriv.size
  rw [List.map_append, List.sum_append]
  cases h2 : π₂.configs with
  | nil => exact absurd h2 π₂.nonempty
  | cons m2 tl2 =>
    simp only [List.tail_cons, List.map_cons, List.sum_cons]
    omega

public theorem RevResDeriv.width_trans_le {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).width ≤ max π₁.width π₂.width := by
  rw [RevResDeriv.width_le_iff]
  intro M hM C hC
  rcases List.mem_append.mp hM with h1 | h2
  · exact le_trans (π₁.card_le_width h1 hC) (le_max_left _ _)
  · exact le_trans (π₂.card_le_width (List.mem_of_mem_tail h2) hC) (le_max_right _ _)

/-- Frame a `RevRes` derivation by adding a passive multiset `K` to every configuration. -/
@[expose] public def RevResDeriv.addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) : RevResDeriv V where
  configs := π.configs.map (· + K)
  nonempty := by simp [π.nonempty]
  valid := by
    have hmap : ∀ {L : List (Multiset (RevClause V))},
        L.IsChain (RevResStep V) → (L.map (· + K)).IsChain (RevResStep V) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a tl ih =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [List.isChain_cons_cons] at hL
          simp only [List.map_cons, List.isChain_cons_cons]
          exact ⟨hL.1.add_right K, ih hL.2⟩
    exact hmap π.valid

public theorem RevResDeriv.start_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).start = π.start + K := by
  simp [RevResDeriv.addRight, RevResDeriv.start, List.head_map]

public theorem RevResDeriv.finish_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).finish = π.finish + K := by
  simp [RevResDeriv.addRight, RevResDeriv.finish, List.getLast_map]

public theorem RevResDeriv.size_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).size = π.size + π.configs.length * K.card := by
  unfold RevResDeriv.addRight RevResDeriv.size
  rw [List.map_map]
  induction π.configs with
  | nil => simp
  | cons M tl ih =>
    simp only [List.map_cons, Function.comp_def, Multiset.card_add, List.sum_cons,
      List.length_cons] at ih ⊢
    linarith

/-- Every `RevResStep` preserves the number of falsified clauses under every truth assignment. -/
public theorem revResStep_count_false {V : Type*} [DecidableEq V]
    (σ : V → Bool) {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (M.filter fun C => evalRevClause σ C = false).card =
      (N.filter fun C => evalRevClause σ C = false).card := by
  have hweaken : ∀ (rest : Multiset (RevClause V)) (C : RevClause V) (v : V),
      ((C ::ₘ rest).filter fun D => evalRevClause σ D = false).card =
      ((insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest).filter
        fun D => evalRevClause σ D = false).card := by
    intro rest C v
    simp only [Multiset.filter_cons, evalRevClause_insert]
    cases hC : evalRevClause σ C <;> cases hv : σ v <;> simp
  cases h with
  | weaken rest C v _ _ => exact hweaken rest C v
  | resolve rest C v _ _ => exact (hweaken rest C v).symm

/-- Every `RevRes` derivation preserves the number of falsified clauses under every assignment. -/
public theorem revResDeriv_count_false {V : Type*} [DecidableEq V]
    (σ : V → Bool) (π : RevResDeriv V) :
    (π.start.filter fun C => evalRevClause σ C = false).card =
      (π.finish.filter fun C => evalRevClause σ C = false).card := by
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) →
      ((L.head hne).filter fun C => evalRevClause σ C = false).card =
        ((L.getLast hne).filter fun C => evalRevClause σ C = false).card := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch
      cases tl with
      | nil => rfl
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b tl')]
        exact (revResStep_count_false σ hch.1).trans (ih (List.cons_ne_nil b tl') hch.2)
  exact hchain π.configs π.nonempty π.valid

/-- Soundness of Reversible Resolution: if `π` is a `RevRes` refutation of `φ`, then `φ` is
unsatisfiable. -/
public theorem revRes_sound {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hfin_pos : 0 < (π.finish.filter fun C => evalRevClause σ C = false).card := by
    rw [Multiset.card_pos_iff_exists_mem]
    refine ⟨∅, Multiset.mem_filter.mpr ⟨href.2, ?_⟩⟩
    simp [evalRevClause]
  rw [← revResDeriv_count_false σ π, Multiset.card_pos_iff_exists_mem] at hfin_pos
  rcases hfin_pos with ⟨C, hC⟩
  rcases Multiset.mem_filter.mp hC with ⟨hCstart, hCfalse⟩
  rcases href.1 C hCstart with ⟨c, hcφ, rfl⟩
  rw [evalRevClause_toFinset] at hCfalse
  have hctrue : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hcφ
  rw [hctrue] at hCfalse
  exact Bool.false_ne_true hCfalse.symm

private theorem revRes_configs_card_pos {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) {M : Multiset (RevClause V)}
    (hM : M ∈ π.configs) : 1 ≤ M.card := by
  let σ : V → Bool := fun _ => false
  have hinv : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) → ∀ N ∈ L,
      (N.filter fun C => evalRevClause σ C = false).card =
        ((L.getLast hne).filter fun C => evalRevClause σ C = false).card := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch N hN
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hN; subst hN; rfl
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.getLast_cons (List.cons_ne_nil b tl')]
        rcases List.mem_cons.mp hN with rfl | hNtl
        · exact (revResStep_count_false σ hch.1).trans
            (ih (List.cons_ne_nil b tl') hch.2 b List.mem_cons_self)
        · exact ih (List.cons_ne_nil b tl') hch.2 N hNtl
  have hcnt := hinv π.configs π.nonempty π.valid M hM
  have hpos : 0 < (π.finish.filter fun C => evalRevClause σ C = false).card := by
    rw [Multiset.card_pos_iff_exists_mem]
    exact ⟨∅, Multiset.mem_filter.mpr ⟨href.2, by simp [evalRevClause]⟩⟩
  have hle : (M.filter fun C => evalRevClause σ C = false).card ≤ M.card :=
    Multiset.card_le_card (Multiset.filter_le _ M)
  change (M.filter fun C => evalRevClause σ C = false).card =
    (π.finish.filter fun C => evalRevClause σ C = false).card at hcnt
  omega

private theorem revRes_start_add_steps_le_size {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    π.start.card + π.steps ≤ π.size := by
  have hmem_all : ∀ M ∈ π.configs, 1 ≤ M.card := fun M hM =>
    revRes_configs_card_pos π href hM
  rcases π with ⟨configs, nonempty, valid⟩
  unfold RevResDeriv.start RevResDeriv.steps RevResDeriv.size
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons M₀ tl =>
    simp only [List.head_cons, List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
    have htl : tl.length ≤ (tl.map Multiset.card).sum := by
      suffices ∀ l : List (Multiset (RevClause V)), (∀ M ∈ l, 1 ≤ M.card) →
          l.length ≤ (l.map Multiset.card).sum by
        exact this tl (fun M hM => hmem_all M (List.mem_cons_of_mem M₀ hM))
      intro l
      induction l with
      | nil => intro _; simp
      | cons a bs ih =>
        intro hmem
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hmem a List.mem_cons_self
        have h2 := ih (fun M hM => hmem M (List.mem_cons_of_mem a hM))
        omega
    omega

/-- Auxiliary side clauses produced by the MaxSAT resolution rule. -/
@[expose] public def maxResSideClauses {V : Type*} [DecidableEq V]
    (base : RevClause V) : List (Literal V) → Multiset (RevClause V)
  | [] => 0
  | l :: ls =>
    insert l.negate base ::ₘ maxResSideClauses (insert l base) ls

/-- Single MaxSAT resolution step (optionally allowing reversible weakening when `allowWeak`),
on variable-disjoint non-tautological clause parts `A, B`. -/
public inductive MaxResStep (V : Type*) [DecidableEq V] (allowWeak : Bool) :
    Multiset (RevClause V) → Multiset (RevClause V) → Prop
  | resolve (rest : Multiset (RevClause V)) (v : V) (A B : List (Literal V))
      (hA : ∀ l ∈ A, l.1 ≠ v) (hB : ∀ l ∈ B, l.1 ≠ v)
      (hAnd : (A.map Prod.fst).Nodup) (hBnd : (B.map Prod.fst).Nodup)
      (hAB : ∀ a ∈ A, ∀ b ∈ B, a.1 ≠ b.1) :
      MaxResStep V allowWeak
        (insert (v, true) A.toFinset ::ₘ insert (v, false) B.toFinset ::ₘ rest)
        ((A.toFinset ∪ B.toFinset) ::ₘ
          maxResSideClauses (insert (v, true) A.toFinset) B +
          maxResSideClauses (insert (v, false) B.toFinset) A + rest)
  | weaken (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (hp : (v, true) ∉ C) (hn : (v, false) ∉ C) (hallow : allowWeak = true) :
      MaxResStep V allowWeak
        (C ::ₘ rest) (insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest)

/-- A `MaxRes` (`allowWeak = false`) or `MaxResW` (`allowWeak = true`) refutation of `φ`. -/
public structure MaxResRefutation {V : Type*} [DecidableEq V] (φ : CNF V) (allowWeak : Bool) where
  /-- Sequence of clause multisets. -/
  configs : List (Multiset (RevClause V))
  /-- Nonempty sequence. -/
  nonempty : configs ≠ []
  /-- Starts with the exact multiset of clauses of `φ`. -/
  init : configs.head nonempty = (φ.map List.toFinset : Multiset (RevClause V))
  /-- Ends with a configuration containing the empty clause. -/
  goal : (∅ : RevClause V) ∈ configs.getLast nonempty
  /-- Adjacent configurations follow `MaxResStep`. -/
  valid : configs.IsChain (MaxResStep V allowWeak)

private theorem revRes_weaken_chain {V : Type*} [DecidableEq V]
    (base : RevClause V) (L : List (Literal V))
    (hnd : (L.map Prod.fst).Nodup)
    (hdisj : ∀ l ∈ L, ∀ l' ∈ base, l'.1 ≠ l.1) :
    ∃ π : RevResDeriv V,
      π.start = {base} ∧
      π.finish = (base ∪ L.toFinset) ::ₘ maxResSideClauses base L := by
  induction L generalizing base with
  | nil =>
    refine ⟨RevResDeriv.refl {base}, rfl, ?_⟩
    simp [RevResDeriv.refl, RevResDeriv.finish, maxResSideClauses]
  | cons l ls ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hp : (l.1, true) ∉ base := fun h => hdisj l List.mem_cons_self _ h rfl
    have hn : (l.1, false) ∉ base := fun h => hdisj l List.mem_cons_self _ h rfl
    have hstep : RevResStep V {base} (insert l base ::ₘ insert l.negate base ::ₘ 0) := by
      have hbase := RevResStep.weaken (0 : Multiset (RevClause V)) base l.1 hp hn
      rcases l with ⟨v, b⟩
      cases b
      · rw [Std.Sat.Literal.negate, Bool.not_false, Multiset.cons_swap]
        exact hbase
      · rw [Std.Sat.Literal.negate, Bool.not_true]
        exact hbase
    have hdisj' : ∀ l' ∈ ls, ∀ l'' ∈ insert l base, l''.1 ≠ l'.1 := by
      intro l' hl' l'' hl''
      rcases Finset.mem_insert.mp hl'' with rfl | hb
      · intro heq; exact hnd.1 ⟨l', hl', heq.symm⟩
      · exact hdisj l' (List.mem_cons_of_mem l hl') l'' hb
    obtain ⟨π', hstart', hfin'⟩ := ih (insert l base) hnd.2 hdisj'
    let π1 := RevResDeriv.single hstep
    let π2 := π'.addRight {insert l.negate base}
    have hlink : π1.finish = π2.start := by
      rw [RevResDeriv.start_addRight, hstart']
      simp [π1, RevResDeriv.single, RevResDeriv.finish]
    refine ⟨π1.trans π2 hlink, ?_, ?_⟩
    · rw [RevResDeriv.start_trans]; rfl
    · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfin']
      simp only [maxResSideClauses, List.toFinset_cons]
      have hunion : insert l base ∪ ls.toFinset = base ∪ insert l ls.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hunion]
      simp only [← Multiset.singleton_add]
      abel

/-- Every `MaxResW` step is simulated by a `RevRes` derivation. -/
public theorem revRes_of_maxResStep {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : MaxResStep V true M N) :
    ∃ π : RevResDeriv V, π.start = M ∧ π.finish = N := by
  cases h with
  | weaken rest C v hp hn _ =>
    exact ⟨RevResDeriv.single (RevResStep.weaken rest C v hp hn), rfl, rfl⟩
  | resolve rest v A B hA hB hAnd hBnd hAB =>
    have hdisjB : ∀ b ∈ B, ∀ l' ∈ insert (v, true) A.toFinset, l'.1 ≠ b.1 := by
      intro b hb l' hl'
      rcases Finset.mem_insert.mp hl' with rfl | hA'
      · exact (hB b hb).symm
      · exact hAB l' (List.mem_toFinset.mp hA') b hb
    have hdisjA : ∀ a ∈ A, ∀ l' ∈ insert (v, false) B.toFinset, l'.1 ≠ a.1 := by
      intro a ha l' hl'
      rcases Finset.mem_insert.mp hl' with rfl | hB'
      · exact (hA a ha).symm
      · exact (hAB a ha l' (List.mem_toFinset.mp hB')).symm
    obtain ⟨πB, hstartB, hfinB⟩ := revRes_weaken_chain (insert (v, true) A.toFinset) B hBnd hdisjB
    obtain ⟨πA, hstartA, hfinA⟩ := revRes_weaken_chain (insert (v, false) B.toFinset) A hAnd hdisjA
    let K1 : Multiset (RevClause V) := insert (v, false) B.toFinset ::ₘ rest
    let π1 := πB.addRight K1
    let K2 : Multiset (RevClause V) :=
      insert (v, true) (A.toFinset ∪ B.toFinset) ::ₘ
        maxResSideClauses (insert (v, true) A.toFinset) B + rest
    let π2 := πA.addRight K2
    have hU1 : insert (v, true) A.toFinset ∪ B.toFinset =
        insert (v, true) (A.toFinset ∪ B.toFinset) := by ext x; simp
    have hU2 : insert (v, false) B.toFinset ∪ A.toFinset =
        insert (v, false) (A.toFinset ∪ B.toFinset) := by ext x; simp [or_comm]
    have hlink12 : π1.finish = π2.start := by
      rw [RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hfinB, hstartA, hU1]
      dsimp only [K1, K2]
      simp only [← Multiset.singleton_add]
      abel
    have hp : (v, true) ∉ A.toFinset ∪ B.toFinset := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hA _ (List.mem_toFinset.mp h1) rfl
      · exact hB _ (List.mem_toFinset.mp h2) rfl
    have hn : (v, false) ∉ A.toFinset ∪ B.toFinset := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hA _ (List.mem_toFinset.mp h1) rfl
      · exact hB _ (List.mem_toFinset.mp h2) rfl
    let sideRest :=
      maxResSideClauses (insert (v, true) A.toFinset) B +
      maxResSideClauses (insert (v, false) B.toFinset) A + rest
    let π3 := RevResDeriv.single (RevResStep.resolve sideRest (A.toFinset ∪ B.toFinset) v hp hn)
    let π12 := π1.trans π2 hlink12
    have hlink23 : π12.finish = π3.start := by
      rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfinA, hU2]
      dsimp only [K2, π3, RevResDeriv.single, RevResDeriv.start, sideRest]
      simp only [List.head_cons, ← Multiset.singleton_add]
      abel
    refine ⟨π12.trans π3 hlink23, ?_, ?_⟩
    · rw [RevResDeriv.start_trans, RevResDeriv.start_trans, RevResDeriv.start_addRight, hstartB]
      dsimp only [K1]
      rw [Multiset.singleton_add]
    · rw [RevResDeriv.finish_trans]
      simp [π3, RevResDeriv.single, RevResDeriv.finish, sideRest, Multiset.cons_add]

/-- Every `MaxResW` refutation of `φ` can be simulated by a `RevRes` refutation of `φ`. -/
public theorem revRes_simulate_maxResW {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : MaxResRefutation φ true) :
    ∃ π' : RevResDeriv V, π'.IsRefutation φ := by
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (MaxResStep V true) →
      ∃ π' : RevResDeriv V, π'.start = L.head hne ∧ π'.finish = L.getLast hne := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch
      cases tl with
      | nil => exact ⟨RevResDeriv.refl a, rfl, rfl⟩
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨π1, hs1, hf1⟩ := revRes_of_maxResStep hch.1
        obtain ⟨π2, hs2, hf2⟩ := ih (List.cons_ne_nil b tl') hch.2
        have hlink : π1.finish = π2.start := hf1.trans hs2.symm
        exact ⟨π1.trans π2 hlink, (RevResDeriv.start_trans _ _ _).trans hs1,
          (RevResDeriv.finish_trans _ _ _).trans hf2⟩
  obtain ⟨π', hs, hf⟩ := hchain π.configs π.nonempty π.valid
  refine ⟨π', ?_, hf.symm ▸ π.goal⟩
  intro C hC
  rw [hs, π.init] at hC
  rcases Multiset.mem_coe.mp hC |> List.mem_map.mp with ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

/-- Every `RevRes` refutation of width `d` and size `L` yields a Resolution refutation of width
at most `d` and length at most `L`. -/
public theorem resolution_of_revRes {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    ∃ ls : List (Clause V),
      φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ π.size ∧ maxClauseWidth ls ≤ π.width := by
  have hmax_le : ∀ (ls : List (Clause V)) (d : ℕ),
      maxClauseWidth ls ≤ d ↔ ∀ c ∈ ls, c.width ≤ d := by
    intro ls d
    induction ls with
    | nil => simp [maxClauseWidth]
    | cons a tl ih =>
      change max a.width (maxClauseWidth tl) ≤ d ↔ _
      rw [max_le_iff, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
  have hinit : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, ∃ c ∈ φ, c.toFinset = C) →
      (∀ C ∈ M, C.card ≤ π.width) →
      ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ M.card ∧
        (∀ c ∈ ls, c.width ≤ π.width) ∧ (∀ C ∈ M, ∃ c ∈ ls, c.toFinset ⊆ C) := by
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      intro _ _; exact ⟨[], CNF.IsProof.nil, by simp, by simp, by simp⟩
    | cons C rest ih =>
      intro hmem hw
      obtain ⟨c, hcφ, hcEq⟩ := hmem C (Multiset.mem_cons_self C rest)
      obtain ⟨ls, hls, hlen, hls_w, hcov⟩ :=
        ih (fun D hD => hmem D (Multiset.mem_cons_of_mem hD))
          (fun D hD => hw D (Multiset.mem_cons_of_mem hD))
      refine ⟨c :: ls, hls.mem hcφ, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Multiset.card_cons]; omega
      · intro c' hc'
        rcases List.mem_cons.mp hc' with hcc | hc'
        · rw [hcc]
          have hcw : c.width = C.card := by change c.toFinset.card = C.card; rw [hcEq]
          rw [hcw]; exact hw C (Multiset.mem_cons_self C rest)
        · exact hls_w c' hc'
      · intro D hD
        rcases Multiset.mem_cons.mp hD with rfl | hD
        · exact ⟨c, List.mem_cons_self, by rw [hcEq]⟩
        · rcases hcov D hD with ⟨c', hc', hsub⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hsub⟩
  have hstep : ∀ {M N : Multiset (RevClause V)} (hs : RevResStep V M N)
      (hNw : ∀ C ∈ N, C.card ≤ π.width)
      (ls : List (Clause V)),
      φ.IsProof ls → (∀ c ∈ ls, c.width ≤ π.width) →
      (∀ C ∈ M, ∃ c ∈ ls, c.toFinset ⊆ C) →
      ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧
        (∀ c ∈ ls', c.width ≤ π.width) ∧ (∀ C ∈ N, ∃ c ∈ ls', c.toFinset ⊆ C) := by
    intro M N hs hNw ls hls hw hcov
    cases hs with
    | weaken rest C v _ _ =>
      refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · rcases hcov C (Multiset.mem_cons_self C rest) with ⟨c, hc, hsub⟩
        exact ⟨c, hc, hsub.trans (Finset.subset_insert _ C)⟩
      · rcases Multiset.mem_cons.mp hD with rfl | hD
        · rcases hcov C (Multiset.mem_cons_self C rest) with ⟨c, hc, hsub⟩
          exact ⟨c, hc, hsub.trans (Finset.subset_insert _ C)⟩
        · exact hcov D (Multiset.mem_cons_of_mem hD)
    | resolve rest C v _ _ =>
      rcases hcov (insert (v, true) C) (Multiset.mem_cons_self _ _) with ⟨c₁, hc₁, hsub₁⟩
      rcases hcov (insert (v, false) C)
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with ⟨c₂, hc₂, hsub₂⟩
      by_cases hv1 : (v, true) ∈ c₁
      · by_cases hv2 : (v, false) ∈ c₂
        · let cr := c₁.resolvent c₂ v
          have hcr_sub : cr.toFinset ⊆ C := by
            intro l hl
            rw [List.mem_toFinset, Clause.mem_resolvent] at hl
            rcases hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
            · have := hsub₁ (List.mem_toFinset.mpr h1)
              exact (Finset.mem_insert.mp this).resolve_left hne
            · have := hsub₂ (List.mem_toFinset.mpr h2)
              exact (Finset.mem_insert.mp this).resolve_left hne
          refine ⟨cr :: ls, hls.resolvent v hc₁ hc₂ hv1 hv2, by simp, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact le_trans (Finset.card_le_card hcr_sub) (hNw C (Multiset.mem_cons_self C rest))
            · exact hw c hc
          · intro D hD
            rcases Multiset.mem_cons.mp hD with rfl | hD
            · exact ⟨cr, List.mem_cons_self, hcr_sub⟩
            · rcases hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD)) with
                ⟨c, hc, hsub⟩
              exact ⟨c, List.mem_cons_of_mem cr hc, hsub⟩
        · have hsub2' : c₂.toFinset ⊆ C := by
            intro l hl
            have hmem := hsub₂ hl
            exact (Finset.mem_insert.mp hmem).resolve_left
              (fun heq => hv2 (heq ▸ List.mem_toFinset.mp hl))
          refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
          rcases Multiset.mem_cons.mp hD with rfl | hD
          · exact ⟨c₂, hc₂, hsub2'⟩
          · exact hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD))
      · have hsub1' : c₁.toFinset ⊆ C := by
          intro l hl
          have hmem := hsub₁ hl
          exact (Finset.mem_insert.mp hmem).resolve_left
            (fun heq => hv1 (heq ▸ List.mem_toFinset.mp hl))
        refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
        rcases Multiset.mem_cons.mp hD with rfl | hD
        · exact ⟨c₁, hc₁, hsub1'⟩
        · exact hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD))
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) →
      (∀ M ∈ L, ∀ C ∈ M, C.card ≤ π.width) →
      ∀ ls : List (Clause V), φ.IsProof ls → (∀ c ∈ ls, c.width ≤ π.width) →
      (∀ C ∈ L.head hne, ∃ c ∈ ls, c.toFinset ⊆ C) →
      ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + (L.length - 1) ∧
        (∀ c ∈ ls', c.width ≤ π.width) ∧ (∀ C ∈ L.getLast hne, ∃ c ∈ ls', c.toFinset ⊆ C) := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch hw ls hls hls_w hcov
      cases tl with
      | nil => exact ⟨ls, hls, by simp, hls_w, hcov⟩
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨ls1, hls1, hlen1, hw1, hcov1⟩ :=
          hstep hch.1 (hw b (List.mem_cons_of_mem a List.mem_cons_self)) ls hls hls_w hcov
        obtain ⟨ls2, hls2, hlen2, hw2, hcov2⟩ :=
          ih (List.cons_ne_nil b tl') hch.2 (fun M hM => hw M (List.mem_cons_of_mem a hM))
            ls1 hls1 hw1 hcov1
        refine ⟨ls2, hls2, ?_, hw2, by simpa using hcov2⟩
        simp only [List.length_cons] at hlen2 ⊢
        omega
  obtain ⟨ls0, hls0, hlen0, hw0, hcov0⟩ :=
    hinit π.start href.1 (fun C hC => π.card_le_width (List.head_mem π.nonempty) hC)
  obtain ⟨ls, hls, hlen, hw, hcov⟩ :=
    hchain π.configs π.nonempty π.valid (fun M hM C hC => π.card_le_width hM hC)
      ls0 hls0 hw0 hcov0
  rcases hcov ∅ href.2 with ⟨c, hc, hsub⟩
  have hc_nil : c = [] := by
    cases c with
    | nil => rfl
    | cons l tl =>
      have := hsub (List.mem_toFinset.mpr List.mem_cons_self)
      simp at this
  have hsteps := revRes_start_add_steps_le_size π href
  refine ⟨ls, hls, hc_nil ▸ hc, ?_, (hmax_le ls π.width).mpr hw⟩
  unfold RevResDeriv.steps at hsteps
  omega

end

end CslibFrontier.Logics.Propositional.Resolution
