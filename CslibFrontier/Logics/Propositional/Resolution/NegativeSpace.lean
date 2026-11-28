module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Eval
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card

/-!
# Configuration-Style Negative and Positive Resolution Clause Space

This module defines configuration-style negative Resolution (`N-CS`) and positive Resolution
(`P-CS`) over set-clauses (`Finset (Literal V)`), proves the exact polarity duality
`pClauseSpace φ = nClauseSpace (negateCNF φ)`, proves lazy-download normalization
(`exists_lazyNRun_of_mTr`), and proves clause-space lifting of lazy negative Resolution runs under
partial assignments (`lift_lazyNRun_neg`).

## Main definitions

* `Cslib.Logic.PL.SetClause`, `Cslib.Logic.PL.SetCNF`, `Cslib.Logic.PL.toSetCNF`: set-clause
  representation of CNF formulas.
* `Cslib.Logic.PL.NConfigStep`, `Cslib.Logic.PL.PConfigStep`: single steps of configuration-style
  negative and positive Resolution.
* `Cslib.Logic.PL.NRefutableInSpace`, `Cslib.Logic.PL.PRefutableInSpace`,
  `Cslib.Logic.PL.nClauseSpace`, `Cslib.Logic.PL.pClauseSpace`: configuration-style negative and
  positive clause space.
* `Cslib.Logic.PL.LazyNRun`: negative Resolution runs whose download steps occur at memory size
  `≤ s - 2`.

## Main results

* `Cslib.Logic.PL.pClauseSpace_eq_nClauseSpace_negateCNF`: exact polarity duality between positive
  and negative Resolution clause space.
* `Cslib.Logic.PL.exists_lazyNRun_of_mTr`: lazy-download normalization preserving clause space.
* `Cslib.Logic.PL.lift_lazyNRun_neg`: lifting a lazy negative Resolution run under a partial
  assignment `ρ` with a covering set `K` of negative clauses in space `s + K.card`.
-/

public section

namespace Cslib.Logic.PL

section NegativePositiveSpace

variable {V : Type*}

/-- A clause represented as a finite set of literals. -/
abbrev SetClause (V : Type*) := Finset (Literal V)

/-- A CNF formula represented as a finite set of set-clauses. -/
abbrev SetCNF (V : Type*) := Finset (SetClause V)

/-- Convert a list-based `CNF V` to a `SetCNF V`. -/
@[expose] def toSetCNF [DecidableEq V] (φ : CNF V) : SetCNF V :=
  (φ.map List.toFinset).toFinset

/-- Set-clause resolvent of `c₁` and `c₂` on variable `v` (`(v, true) ∈ c₁`, `(v, false) ∈ c₂`). -/
@[expose] def setResolvent [DecidableEq V] (c₁ c₂ : SetClause V) (v : V) : SetClause V :=
  c₁.erase (v, true) ∪ c₂.erase (v, false)

/-- A set-clause is **purely negative** if all its literals are negated (`l.2 = false`). -/
@[expose] def IsNegSetClause (c : SetClause V) : Prop :=
  ∀ l ∈ c, l.2 = false

/-- A set-clause is **purely positive** if all its literals are positive (`l.2 = true`). -/
@[expose] def IsPosSetClause (c : SetClause V) : Prop :=
  ∀ l ∈ c, l.2 = true

/-- Negating every literal of a set-clause. -/
@[expose] def negateSetClause [DecidableEq V] (c : SetClause V) : SetClause V :=
  c.image fun l => (l.1, !l.2)

/-- Negating every literal of a list-based clause. -/
@[expose] def negateClause (c : Clause V) : Clause V :=
  c.map fun l => (l.1, !l.2)

/-- Negating every literal of every clause in a CNF formula. -/
@[expose] def negateCNF (φ : CNF V) : CNF V :=
  φ.map negateClause

/-- Moves of configurational set-clause Resolution. -/
inductive SetConfigMove (V : Type*) where
  /-- Download an axiom clause. -/
  | download (c : SetClause V)
  /-- Resolve `c₁` (containing `v`) and `c₂` (containing `¬v`) on `v`. -/
  | infer (c₁ c₂ : SetClause V) (v : V)
  /-- Erase a clause from memory. -/
  | erase (c : SetClause V)

/-- Single step of **negative Resolution** (`N-Resolution`) from set-clause formula `Φ`:
in every resolution step, the clause containing `(v, false)` must be purely negative. -/
inductive NConfigStep [DecidableEq V] (Φ : SetCNF V) :
    Finset (SetClause V) → SetConfigMove V → Finset (SetClause V) → Prop where
  | download {M : Finset (SetClause V)} {c : SetClause V} (hc : c ∈ Φ) :
      NConfigStep Φ M (.download c) (insert c M)
  | infer {M : Finset (SetClause V)} {c₁ c₂ : SetClause V} (v : V)
      (h₁ : c₁ ∈ M) (h₂ : c₂ ∈ M) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hneg : IsNegSetClause c₂) :
      NConfigStep Φ M (.infer c₁ c₂ v) (insert (setResolvent c₁ c₂ v) M)
  | erase {M : Finset (SetClause V)} (c : SetClause V) :
      NConfigStep Φ M (.erase c) (M.erase c)

/-- Single step of **positive Resolution** (`P-Resolution`) from set-clause formula `Φ`:
in every resolution step, the clause containing `(v, true)` must be purely positive. -/
inductive PConfigStep [DecidableEq V] (Φ : SetCNF V) :
    Finset (SetClause V) → SetConfigMove V → Finset (SetClause V) → Prop where
  | download {M : Finset (SetClause V)} {c : SetClause V} (hc : c ∈ Φ) :
      PConfigStep Φ M (.download c) (insert c M)
  | infer {M : Finset (SetClause V)} {c₁ c₂ : SetClause V} (v : V)
      (h₁ : c₁ ∈ M) (h₂ : c₂ ∈ M) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hpos : IsPosSetClause c₁) :
      PConfigStep Φ M (.infer c₁ c₂ v) (insert (setResolvent c₁ c₂ v) M)
  | erase {M : Finset (SetClause V)} (c : SetClause V) :
      PConfigStep Φ M (.erase c) (M.erase c)

/-- Negative Resolution configuration LTS with space bound `s`. -/
@[expose] def nConfigLTS [DecidableEq V] (Φ : SetCNF V) (s : ℕ) :
    Cslib.LTS (Finset (SetClause V)) (SetConfigMove V) where
  Tr M m M' := NConfigStep Φ M m M' ∧ M'.card ≤ s

/-- Positive Resolution configuration LTS with space bound `s`. -/
@[expose] def pConfigLTS [DecidableEq V] (Φ : SetCNF V) (s : ℕ) :
    Cslib.LTS (Finset (SetClause V)) (SetConfigMove V) where
  Tr M m M' := PConfigStep Φ M m M' ∧ M'.card ≤ s

/-- `NRefutableInSpace φ s` holds when `φ` has a negative Resolution refutation in clause space
at most `s`. -/
@[expose] def NRefutableInSpace [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (SetConfigMove V)) (M : Finset (SetClause V)),
    (nConfigLTS (toSetCNF φ) s).MTr ∅ ms M ∧ (∅ : SetClause V) ∈ M

/-- `PRefutableInSpace φ s` holds when `φ` has a positive Resolution refutation in clause space
at most `s`. -/
@[expose] def PRefutableInSpace [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ms : List (SetConfigMove V)) (M : Finset (SetClause V)),
    (pConfigLTS (toSetCNF φ) s).MTr ∅ ms M ∧ (∅ : SetClause V) ∈ M

/-- Negative Resolution clause space `N-CS(φ)`. -/
noncomputable def nClauseSpace [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf {s | NRefutableInSpace φ s}

/-- Positive Resolution clause space `P-CS(φ)`. -/
noncomputable def pClauseSpace [DecidableEq V] (φ : CNF V) : ℕ :=
  sInf {s | PRefutableInSpace φ s}

/-- Monotonicity of negative Resolution multi-step transitions in the space bound. -/
theorem nConfigLTS_mTr_mono [DecidableEq V] {Φ : SetCNF V} {s t : ℕ} (hst : s ≤ t)
    {M M' : Finset (SetClause V)} {ms : List (SetConfigMove V)}
    (h : (nConfigLTS Φ s).MTr M ms M') : (nConfigLTS Φ t).MTr M ms M' := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL ⟨h.1, h.2.trans hst⟩ ih

/-- Monotonicity of negative Resolution multi-step transitions in the axiom set. -/
theorem nConfigLTS_mTr_mono_formula [DecidableEq V] {Φ Ψ : SetCNF V} (hsub : Φ ⊆ Ψ) {s : ℕ}
    {M M' : Finset (SetClause V)} {ms : List (SetConfigMove V)}
    (h : (nConfigLTS Φ s).MTr M ms M') : (nConfigLTS Ψ s).MTr M ms M' := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih =>
    refine .stepL ⟨?_, h.2⟩ ih
    cases h.1 with
    | download hc => exact .download (hsub hc)
    | infer v h1 h2 hv1 hv2 hn => exact .infer v h1 h2 hv1 hv2 hn
    | erase c => exact .erase c

/-- Any configuration `M` of size `≤ s` can erase down to any subset `N ⊆ M` in space `s`. -/
theorem exists_nConfigLTS_erase_to_subset [DecidableEq V] {Φ : SetCNF V} {s : ℕ}
    {M N : Finset (SetClause V)} (hNM : N ⊆ M) (hM : M.card ≤ s) :
    ∃ ms, (nConfigLTS Φ s).MTr M ms N := by
  induction h : (M \ N).card generalizing M with
  | zero =>
    obtain rfl : M = N :=
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h)).antisymm hNM
    exact ⟨[], .refl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ : (M \ N).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨_, hcN⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨ms, hms⟩ := ih (M := M.erase c)
      (fun x hx => Finset.mem_erase.2 ⟨fun hxc => hcN (hxc ▸ hx), hNM hx⟩)
      (Finset.card_erase_le.trans hM)
      (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hc, h]; rfl)
    exact ⟨.erase c :: ms, .stepL ⟨.erase c, Finset.card_erase_le.trans hM⟩ hms⟩

/-- Keeping a fixed set `F` of clauses in memory throughout a negative Resolution run adds at most
`F.card` to the clause space. -/
theorem exists_nConfigLTS_mTr_union [DecidableEq V] {Φ : SetCNF V} {s : ℕ}
    {M M' : Finset (SetClause V)} {ms : List (SetConfigMove V)}
    (h : (nConfigLTS Φ s).MTr M ms M') (F : Finset (SetClause V)) :
    ∃ ms', (nConfigLTS Φ (s + F.card)).MTr (M ∪ F) ms' (M' ∪ F) := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL M₁ m M₂ ms M₃ hstep _ ih =>
    obtain ⟨ms', hms'⟩ := ih
    have hcard' : (M₂ ∪ F).card ≤ s + F.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right hstep.2 _)
    cases hstep.1 with
    | @download c hc =>
      refine ⟨.download c :: ms', .stepL ⟨?_, hcard'⟩ hms'⟩
      rw [Finset.insert_union]
      exact .download hc
    | @infer c₁ c₂ v h1 h2 hv1 hv2 hn =>
      refine ⟨.infer c₁ c₂ v :: ms', .stepL ⟨?_, hcard'⟩ hms'⟩
      rw [Finset.insert_union]
      exact .infer v (Finset.mem_union_left _ h1) (Finset.mem_union_left _ h2) hv1 hv2 hn
    | @erase c =>
      by_cases hcF : c ∈ F
      · exact ⟨ms', Finset.erase_union_of_mem hcF M₁ ▸ hms'⟩
      · have her : M₁.erase c ∪ F = (M₁ ∪ F).erase c := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hcF]
        exact ⟨.erase c :: ms', .stepL ⟨her ▸ .erase c, hcard'⟩ hms'⟩

/-- Upper bound on `nClauseSpace` from an explicit refutation in space `s`. -/
theorem nClauseSpace_le [DecidableEq V] {φ : CNF V} {s : ℕ} (h : NRefutableInSpace φ s) :
    nClauseSpace φ ≤ s :=
  Nat.sInf_le h

/-- Upper bound on `pClauseSpace` from an explicit refutation in space `s`. -/
theorem pClauseSpace_le [DecidableEq V] {φ : CNF V} {s : ℕ} (h : PRefutableInSpace φ s) :
    pClauseSpace φ ≤ s :=
  Nat.sInf_le h

/-- Lower bound on `nClauseSpace` from a uniform lower bound on all space-`s` refutations. -/
theorem le_nClauseSpace [DecidableEq V] {φ : CNF V} {k : ℕ}
    (hne : ∃ s, NRefutableInSpace φ s) (h : ∀ s, NRefutableInSpace φ s → k ≤ s) :
    k ≤ nClauseSpace φ :=
  le_csInf hne h

/-- Lower bound on `pClauseSpace` from a uniform lower bound on all space-`s` refutations. -/
theorem le_pClauseSpace [DecidableEq V] {φ : CNF V} {k : ℕ}
    (hne : ∃ s, PRefutableInSpace φ s) (h : ∀ s, PRefutableInSpace φ s → k ≤ s) :
    k ≤ pClauseSpace φ :=
  le_csInf hne h

/-- Negation is involutive on `SetClause V`. -/
private theorem negateSetClause_involutive [DecidableEq V] :
    Function.Involutive (negateSetClause (V := V)) := by
  intro c
  ext ⟨v, b⟩
  simp only [negateSetClause, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨w, a⟩, ⟨⟨u, d⟩, hu, rfl, rfl⟩, rfl, rfl⟩
    simpa using hu
  · intro h
    refine ⟨(v, !b), ⟨(v, b), h, ?_⟩, ?_⟩ <;> simp

/-- Negating a set-resolvent swaps the two premises cleanly. -/
private theorem negateSetClause_setResolvent [DecidableEq V] (c₁ c₂ : SetClause V) (v : V) :
    negateSetClause (setResolvent c₁ c₂ v) =
      setResolvent (negateSetClause c₂) (negateSetClause c₁) v := by
  ext ⟨u, b⟩
  simp only [negateSetClause, setResolvent, Finset.mem_image, Finset.mem_union, Finset.mem_erase,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨w, a⟩, ⟨hne, h1⟩ | ⟨hne, h2⟩, rfl, rfl⟩
    · right
      exact ⟨fun h => hne (Prod.ext (Prod.mk.inj h).1 (by cases a <;> simp_all)),
        ⟨(w, a), h1, rfl, rfl⟩⟩
    · left
      exact ⟨fun h => hne (Prod.ext (Prod.mk.inj h).1 (by cases a <;> simp_all)),
        ⟨(w, a), h2, rfl, rfl⟩⟩
  · rintro (⟨hne, ⟨w, a⟩, h2, rfl, rfl⟩ | ⟨hne, ⟨w, a⟩, h1, rfl, rfl⟩)
    · exact ⟨(w, a), Or.inr ⟨fun h => hne (Prod.ext (Prod.mk.inj h).1 (by cases a <;> simp_all)),
        h2⟩, rfl, rfl⟩
    · exact ⟨(w, a), Or.inl ⟨fun h => hne (Prod.ext (Prod.mk.inj h).1 (by cases a <;> simp_all)),
        h1⟩, rfl, rfl⟩

/-- Exact dual symmetry between positive and negative Resolution clause space:
`PRefutableInSpace φ s ↔ NRefutableInSpace (negateCNF φ) s`. -/
theorem pRefutableInSpace_iff_nRefutableInSpace_negateCNF [DecidableEq V] (φ : CNF V) (s : ℕ) :
    PRefutableInSpace φ s ↔ NRefutableInSpace (negateCNF φ) s := by
  have hneg_inj : Function.Injective (negateSetClause (V := V)) :=
    negateSetClause_involutive.injective
  have htoSet : toSetCNF (negateCNF φ) = (toSetCNF φ).image negateSetClause := by
    ext c
    simp only [toSetCNF, negateCNF, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨d.toFinset, ⟨d, hd, rfl⟩, ?_⟩
      ext ⟨u, b⟩
      simp only [negateSetClause, negateClause, Finset.mem_image, List.mem_toFinset, List.mem_map,
        Prod.mk.injEq]
    · rintro ⟨d', ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨negateClause d, ⟨d, hd, rfl⟩, ?_⟩
      ext ⟨u, b⟩
      simp only [negateSetClause, negateClause, Finset.mem_image, List.mem_toFinset, List.mem_map,
        Prod.mk.injEq]
  constructor
  · rintro ⟨ms, M, hM, hemp⟩
    have hsim : ∀ {A B : Finset (SetClause V)} {ms : List (SetConfigMove V)},
        (pConfigLTS (toSetCNF φ) s).MTr A ms B →
        ∃ ms', (nConfigLTS (toSetCNF (negateCNF φ)) s).MTr
          (A.image negateSetClause) ms' (B.image negateSetClause) := by
      intro A B ms hm
      induction hm with
      | refl => exact ⟨[], .refl⟩
      | @stepL M₁ mv M₂ ms M₃ hstep _ ih =>
        obtain ⟨ms', hms'⟩ := ih
        have hcard : (M₂.image negateSetClause).card ≤ s := Finset.card_image_le.trans hstep.2
        cases hstep.1 with
        | @download c hc =>
          refine ⟨.download (negateSetClause c) :: ms', .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_insert]
          exact .download (htoSet ▸ Finset.mem_image_of_mem _ hc)
        | @infer c₁ c₂ v h1 h2 hv1 hv2 hpos =>
          refine ⟨.infer (negateSetClause c₂) (negateSetClause c₁) v :: ms',
            .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_insert, negateSetClause_setResolvent]
          refine .infer v (Finset.mem_image_of_mem _ h2) (Finset.mem_image_of_mem _ h1)
            (Finset.mem_image.2 ⟨(v, false), hv2, rfl⟩)
            (Finset.mem_image.2 ⟨(v, true), hv1, rfl⟩) ?_
          intro l hl
          rcases Finset.mem_image.1 hl with ⟨l', hl', rfl⟩
          simp [hpos l' hl']
        | @erase c =>
          refine ⟨.erase (negateSetClause c) :: ms', .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_erase hneg_inj]
          exact .erase _
    obtain ⟨ms', hms'⟩ := hsim hM
    rw [Finset.image_empty] at hms'
    refine ⟨ms', M.image negateSetClause, hms',
      Finset.mem_image.2 ⟨∅, hemp, by simp [negateSetClause]⟩⟩
  · rintro ⟨ms, M, hM, hemp⟩
    have hsim : ∀ {A B : Finset (SetClause V)} {ms : List (SetConfigMove V)},
        (nConfigLTS (toSetCNF (negateCNF φ)) s).MTr A ms B →
        ∃ ms', (pConfigLTS (toSetCNF φ) s).MTr
          (A.image negateSetClause) ms' (B.image negateSetClause) := by
      intro A B ms hm
      induction hm with
      | refl => exact ⟨[], .refl⟩
      | @stepL M₁ mv M₂ ms M₃ hstep _ ih =>
        obtain ⟨ms', hms'⟩ := ih
        have hcard : (M₂.image negateSetClause).card ≤ s := Finset.card_image_le.trans hstep.2
        cases hstep.1 with
        | @download c hc =>
          rw [htoSet] at hc
          rcases Finset.mem_image.1 hc with ⟨d, hd, rfl⟩
          refine ⟨.download d :: ms', .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_insert, negateSetClause_involutive d]
          exact .download hd
        | @infer c₁ c₂ v h1 h2 hv1 hv2 hneg =>
          refine ⟨.infer (negateSetClause c₂) (negateSetClause c₁) v :: ms',
            .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_insert, negateSetClause_setResolvent]
          refine .infer v (Finset.mem_image_of_mem _ h2) (Finset.mem_image_of_mem _ h1)
            (Finset.mem_image.2 ⟨(v, false), hv2, rfl⟩)
            (Finset.mem_image.2 ⟨(v, true), hv1, rfl⟩) ?_
          intro l hl
          rcases Finset.mem_image.1 hl with ⟨l', hl', rfl⟩
          simp [hneg l' hl']
        | @erase c =>
          refine ⟨.erase (negateSetClause c) :: ms', .stepL ⟨?_, hcard⟩ hms'⟩
          rw [Finset.image_erase hneg_inj]
          exact .erase _
    obtain ⟨ms', hms'⟩ := hsim hM
    rw [Finset.image_empty] at hms'
    refine ⟨ms', M.image negateSetClause, hms',
      Finset.mem_image.2 ⟨∅, hemp, by simp [negateSetClause]⟩⟩

/-- Exact dual symmetry: `pClauseSpace φ = nClauseSpace (negateCNF φ)`. -/
theorem pClauseSpace_eq_nClauseSpace_negateCNF [DecidableEq V] (φ : CNF V) :
    pClauseSpace φ = nClauseSpace (negateCNF φ) := by
  unfold pClauseSpace nClauseSpace
  congr 1; ext s
  exact pRefutableInSpace_iff_nRefutableInSpace_negateCNF φ s

end NegativePositiveSpace

section LazyDownloadAndLifting

variable {V : Type*} [DecidableEq V]

/-- Predicate on a negative Resolution multi-step run asserting that every download step happens
from a configuration of size at most `s - 2`. -/
inductive LazyNRun (Φ : SetCNF V) (s : ℕ) :
    Finset (SetClause V) → Finset (SetClause V) → Prop where
  | refl {M : Finset (SetClause V)} : LazyNRun Φ s M M
  | download {M : Finset (SetClause V)} {c : SetClause V} (hc : c ∈ Φ)
      (hcard : M.card + 2 ≤ s) {M' : Finset (SetClause V)}
      (hrest : LazyNRun Φ s (insert c M) M') : LazyNRun Φ s M M'
  | infer {M : Finset (SetClause V)} {c₁ c₂ : SetClause V} (v : V)
      (h₁ : c₁ ∈ M) (h₂ : c₂ ∈ M) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hneg : IsNegSetClause c₂) (hcard : (insert (setResolvent c₁ c₂ v) M).card ≤ s)
      {M' : Finset (SetClause V)}
      (hrest : LazyNRun Φ s (insert (setResolvent c₁ c₂ v) M) M') : LazyNRun Φ s M M'
  | erase {M : Finset (SetClause V)} (c : SetClause V) (hcard : (M.erase c).card ≤ s)
      {M' : Finset (SetClause V)} (hrest : LazyNRun Φ s (M.erase c) M') : LazyNRun Φ s M M'

/-- Any `nConfigLTS Φ s` run from `M₀` to `∅ ∈ M_end` (with `∅ ∉ Φ` and `|M₀| ≤ s`) converts to a
`LazyNRun Φ s` reaching `∅` in the same space `s`. -/
theorem exists_lazyNRun_of_mTr {Φ : SetCNF V} (hnil : (∅ : SetClause V) ∉ Φ) {s : ℕ} :
    ∀ (n : ℕ) {M₀ M_end : Finset (SetClause V)} {ms : List (SetConfigMove V)},
      ms.length ≤ n → M₀.card ≤ s →
      (nConfigLTS Φ s).MTr M₀ ms M_end → (∅ : SetClause V) ∈ M_end →
      ∃ M', LazyNRun Φ s M₀ M' ∧ (∅ : SetClause V) ∈ M' := by
  intro n
  induction n with
  | zero =>
    intro M₀ M_end ms hlen _ hm hend
    cases hm with
    | refl => exact ⟨M₀, .refl, hend⟩
    | stepL => simp at hlen
  | succ n ih =>
    intro M₀ M_end ms hlen hM₀ hm hend
    by_cases hemp : (∅ : SetClause V) ∈ M₀
    · exact ⟨M₀, .refl, hemp⟩
    cases hm with
    | refl => exact (hemp hend).elim
    | @stepL _ mv M₁ rest _ hstep hrest =>
      simp only [List.length_cons] at hlen
      cases hstep.1 with
      | @download c hc =>
        by_cases hcM : c ∈ M₀
        · rw [Finset.insert_eq_of_mem hcM] at hrest
          exact ih (by omega) hM₀ hrest hend
        · by_cases hsmall : M₀.card + 2 ≤ s
          · obtain ⟨M', hL, hE⟩ := ih (by omega) hstep.2 hrest hend
            exact ⟨M', .download hc hsmall hL, hE⟩
          · -- Here `|M₀| = s - 1` and `|insert c M₀| = s`.
            have hcard1 : (insert c M₀).card = s := by
              have hst_card := hstep.2
              rw [Finset.card_insert_of_notMem hcM] at hst_card ⊢; omega
            have hnotnil1 : (∅ : SetClause V) ∉ insert c M₀ := fun h =>
              (Finset.mem_insert.1 h).elim (fun h' => hnil (h' ▸ hc)) hemp
            -- Strip leading no-op steps until the first effective erasure `d ∈ insert c M₀`.
            have hstrip : ∀ {A B : Finset (SetClause V)} {rest' : List (SetConfigMove V)},
                (nConfigLTS Φ s).MTr A rest' B →
                A = insert c M₀ → (∅ : SetClause V) ∈ B → rest'.length ≤ n →
                ∃ (d : SetClause V) (tail : List (SetConfigMove V)),
                  d ∈ insert c M₀ ∧ tail.length < rest'.length ∧
                  (nConfigLTS Φ s).MTr ((insert c M₀).erase d) tail B := by
              intro A B rest' hr
              induction hr with
              | refl => intro hAeq hBend _; exact (hnotnil1 (hAeq ▸ hBend)).elim
              | @stepL A' mv2 B' tail C' hst2 htl ih2 =>
                intro hAeq hBend hrlen
                subst hAeq
                simp only [List.length_cons] at hrlen
                cases hst2.1 with
                | @download c' _ =>
                  have hc'A : c' ∈ insert c M₀ := by
                    by_contra hnot
                    have hlt := Finset.card_insert_of_notMem hnot
                    have := hst2.2
                    omega
                  obtain ⟨d, t', hd, ht', hmt⟩ :=
                    ih2 (Finset.insert_eq_of_mem hc'A) hBend (by omega)
                  exact ⟨d, t', hd, by simp only [List.length_cons]; omega, hmt⟩
                | @infer c₁ c₂ v _ _ _ _ _ =>
                  have hrA : setResolvent c₁ c₂ v ∈ insert c M₀ := by
                    by_contra hnot
                    have hlt := Finset.card_insert_of_notMem hnot
                    have := hst2.2
                    omega
                  obtain ⟨d, t', hd, ht', hmt⟩ :=
                    ih2 (Finset.insert_eq_of_mem hrA) hBend (by omega)
                  exact ⟨d, t', hd, by simp only [List.length_cons]; omega, hmt⟩
                | @erase d =>
                  by_cases hdA : d ∈ insert c M₀
                  · exact ⟨d, tail, hdA, Nat.lt_succ_self _, htl⟩
                  · obtain ⟨d', t', hd', ht', hmt⟩ :=
                      ih2 (Finset.erase_eq_of_notMem hdA) hBend (by omega)
                    exact ⟨d', t', hd', by simp only [List.length_cons]; omega, hmt⟩
            obtain ⟨d, tail, hdA, hlt_tail, htail⟩ := hstrip hrest rfl hend (by omega)
            by_cases hdc : d = c
            · subst hdc
              rw [Finset.erase_insert hcM] at htail
              exact ih (by omega) hM₀ htail hend
            · have hdM : d ∈ M₀ := (Finset.mem_insert.1 hdA).resolve_left hdc
              have hswap : (insert c M₀).erase d = insert c (M₀.erase d) :=
                Finset.erase_insert_of_ne (Ne.symm hdc)
              rw [hswap] at htail
              have hcard_er : (M₀.erase d).card + 2 ≤ s := by
                have hpos : 0 < M₀.card := Finset.card_pos.2 ⟨d, hdM⟩
                rw [Finset.card_erase_of_mem hdM]
                rw [Finset.card_insert_of_notMem hcM] at hcard1
                omega
              obtain ⟨M', hL, hE⟩ := ih (by omega)
                (by rw [← hswap]; exact Finset.card_erase_le.trans hstep.2) htail hend
              exact ⟨M', .erase d (Finset.card_erase_le.trans hM₀) (.download hc hcard_er hL), hE⟩
      | @infer c₁ c₂ v h1 h2 hv1 hv2 hneg =>
        obtain ⟨M', hL, hE⟩ := ih (by omega) hstep.2 hrest hend
        exact ⟨M', .infer v h1 h2 hv1 hv2 hneg hstep.2 hL, hE⟩
      | @erase c =>
        obtain ⟨M', hL, hE⟩ := ih (by omega) hstep.2 hrest hend
        exact ⟨M', .erase c hstep.2 hL, hE⟩

/-- Restriction of a `SetClause` by a partial assignment `ρ`: removes literals falsified by `ρ`. -/
@[expose] def restrictSetClause (ρ : V → Option Bool) (c : SetClause V) : SetClause V :=
  c.filter fun l => ρ l.1 ≠ some (!l.2)

/-- Satisfaction predicate for set-clauses under partial assignment `ρ`. -/
@[expose] def SetClauseSatisfiedBy (ρ : V → Option Bool) (c : SetClause V) : Prop :=
  ∃ l ∈ c, ρ l.1 = some l.2

/-- Restriction of a `SetCNF` by a partial assignment `ρ`: drops satisfied clauses and removes
falsified literals from the remaining clauses. -/
@[expose] noncomputable def restrictSetCNF (ρ : V → Option Bool) (Φ : SetCNF V) : SetCNF V := by
  classical
  exact (Φ.filter fun c => ¬ SetClauseSatisfiedBy ρ c).image (restrictSetClause ρ)

/-- Helper: starting from `insert B L_base` where `K ⊆ L_base` and `L_base.card + 2 ≤ s + K.card`,
resolve away all positive literals `(x, true) ∈ B` with `ρ x = some false` one by one using clauses
in `K`, arriving at `insert B' L_base` with no remaining `ρ`-falsified positive literals, all
within clause space `s + K.card`. -/
private theorem resolve_away_false_pos {Φ : SetCNF V} {K : Finset (SetClause V)} {T : Finset V}
    {s : ℕ} (ρ : V → Option Bool)
    (hK_neg : ∀ C ∈ K, IsNegSetClause C)
    (hK_cov : ∀ x : V, ρ x = some false →
      ∃ C ∈ K, (x, false) ∈ C ∧ ∀ l ∈ C, l = (x, false) ∨ (l.2 = false ∧ l.1 ∈ T))
    {c : SetClause V} (hc_no_f : ∀ l ∈ c, ρ l.1 ≠ some (!l.2))
    {L_base : Finset (SetClause V)} (hKL : K ⊆ L_base) (hL_small : L_base.card + 2 ≤ s + K.card) :
    ∀ (n : ℕ) (B : SetClause V),
      (B.filter fun l => l.2 = true ∧ ρ l.1 = some false).card ≤ n →
      c ⊆ B →
      (∀ l ∈ B, l ∈ c ∨ (l.2 = false ∧ l.1 ∈ T) ∨ (l.2 = true ∧ ρ l.1 = some false)) →
      ∃ (ms : List (SetConfigMove V)) (B' : SetClause V),
        (nConfigLTS Φ (s + K.card)).MTr (insert B L_base) ms (insert B' L_base) ∧
        c ⊆ B' ∧ ∀ l ∈ B', l ∈ c ∨ (l.2 = false ∧ l.1 ∈ T) := by
  intro n
  induction n with
  | zero =>
    intro B hlen hcB hB
    refine ⟨[], B, .refl, hcB, fun l hl => ?_⟩
    rcases hB l hl with h1 | h2 | ⟨h2t, hρ⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      have hne : (B.filter fun l => l.2 = true ∧ ρ l.1 = some false).Nonempty :=
        ⟨l, Finset.mem_filter.2 ⟨hl, h2t, hρ⟩⟩
      have := Finset.card_pos.2 hne
      omega
  | succ n ih =>
    intro B hlen hcB hB
    by_cases hemp : (B.filter fun l => l.2 = true ∧ ρ l.1 = some false) = ∅
    · refine ⟨[], B, .refl, hcB, fun l hl => ?_⟩
      rcases hB l hl with h1 | h2 | ⟨h2t, hρ⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exfalso
        have hmem : l ∈ B.filter fun l => l.2 = true ∧ ρ l.1 = some false :=
          Finset.mem_filter.2 ⟨hl, h2t, hρ⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty l hmem
    · obtain ⟨⟨x, b⟩, hxb⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      obtain ⟨hxbB, hb, hρx⟩ := Finset.mem_filter.1 hxb
      subst hb
      obtain ⟨C, hCK, hxfC, hC_lits⟩ := hK_cov x hρx
      set B₁ := setResolvent B C x
      have hB₁_ne : B₁ ≠ B := by
        intro heq
        have hmem : (x, true) ∈ B₁ := heq ▸ hxbB
        rcases Finset.mem_union.1 hmem with h1 | h2
        · exact (Finset.mem_erase.1 h1).1 rfl
        · have := hK_neg C hCK (x, true) (Finset.mem_of_mem_erase h2)
          simp at this
      -- Step from `insert B L_base` to `insert B₁ L_base` in space `s + K.card`.
      have hstep_to_B₁ : ∃ ms₀,
          (nConfigLTS Φ (s + K.card)).MTr (insert B L_base) ms₀ (insert B₁ L_base) := by
        have hC_in : C ∈ insert B L_base := Finset.mem_insert_of_mem (hKL hCK)
        have hB_in : B ∈ insert B L_base := Finset.mem_insert_self _ _
        have hinf : NConfigStep Φ (insert B L_base) (.infer B C x)
            (insert B₁ (insert B L_base)) :=
          .infer x hB_in hC_in hxbB hxfC (hK_neg C hCK)
        by_cases hBL : B ∈ L_base
        · rw [Finset.insert_eq_of_mem hBL] at hinf ⊢
          have hcard1 : (insert B₁ L_base).card ≤ s + K.card :=
            (Finset.card_insert_le _ _).trans (by omega)
          exact ⟨[.infer B C x], .stepL ⟨hinf, hcard1⟩ .refl⟩
        · have hcard1 : (insert B₁ (insert B L_base)).card ≤ s + K.card := by
            have h1 := Finset.card_insert_le B₁ (insert B L_base)
            have h2 := Finset.card_insert_le B L_base
            omega
          have her_eq : (insert B₁ (insert B L_base)).erase B = insert B₁ L_base := by
            rw [Finset.erase_insert_of_ne hB₁_ne, Finset.erase_insert hBL]
          have hcard2 : (insert B₁ L_base).card ≤ s + K.card :=
            (Finset.card_insert_le _ _).trans (by omega)
          exact ⟨[.infer B C x, .erase B],
            .stepL ⟨hinf, hcard1⟩ (.stepL ⟨her_eq ▸ .erase B, hcard2⟩ .refl)⟩
      have hcB₁ : c ⊆ B₁ := by
        intro l hl
        refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun heq => ?_, hcB hl⟩)
        have := hc_no_f l hl
        rw [heq] at this
        simp [hρx] at this
      have hB₁_inv : ∀ l ∈ B₁,
          l ∈ c ∨ (l.2 = false ∧ l.1 ∈ T) ∨ (l.2 = true ∧ ρ l.1 = some false) := by
        intro l hl
        rcases Finset.mem_union.1 hl with h1 | h2
        · exact hB l (Finset.mem_of_mem_erase h1)
        · rcases Finset.mem_erase.1 h2 with ⟨hne, hlC⟩
          rcases hC_lits l hlC with rfl | hT
          · exact (hne rfl).elim
          · exact Or.inr (Or.inl hT)
      have hflt_sub : (B₁.filter fun l => l.2 = true ∧ ρ l.1 = some false) ⊂
          (B.filter fun l => l.2 = true ∧ ρ l.1 = some false) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun heq => ?_⟩
        · obtain ⟨hlB₁, hlt, hlρ⟩ := Finset.mem_filter.1 hl
          refine Finset.mem_filter.2 ⟨?_, hlt, hlρ⟩
          rcases Finset.mem_union.1 hlB₁ with h1 | h2
          · exact Finset.mem_of_mem_erase h1
          · exfalso
            have := hK_neg C hCK l (Finset.mem_of_mem_erase h2)
            rw [hlt] at this; cases this
        · have hmem : (x, true) ∈ B₁.filter fun l => l.2 = true ∧ ρ l.1 = some false :=
            heq ▸ hxb
          obtain ⟨hmem1, _, _⟩ := Finset.mem_filter.1 hmem
          rcases Finset.mem_union.1 hmem1 with h1 | h2
          · exact (Finset.mem_erase.1 h1).1 rfl
          · have := hK_neg C hCK (x, true) (Finset.mem_of_mem_erase h2); simp at this
      have hlen' : (B₁.filter fun l => l.2 = true ∧ ρ l.1 = some false).card ≤ n := by
        have := Finset.card_lt_card hflt_sub; omega
      obtain ⟨ms₀, hms₀⟩ := hstep_to_B₁
      obtain ⟨ms₁, B', hms₁, hcB', hB'⟩ := ih B₁ hlen' hcB₁ hB₁_inv
      exact ⟨ms₀ ++ ms₁, B', Cslib.LTS.MTr.comp _ hms₀ hms₁, hcB', hB'⟩

/-- **Generalized lifting of a lazy negative Resolution run under a partial assignment `ρ`**:
holding a set `K` of purely negative clauses covering every variable mapped to `false` by `ρ`
(and introducing only negated literals from `T ⊆ {y | ρ y = some true}`), any `LazyNRun` of
`restrictSetCNF ρ Φ` in space `s` lifts to an `nConfigLTS Φ (s + K.card)` run preserving `K`. -/
theorem lift_lazyNRun_neg {Φ : SetCNF V} {K : Finset (SetClause V)} {T : Finset V} {s : ℕ}
    (ρ : V → Option Bool)
    (hK_neg : ∀ C ∈ K, IsNegSetClause C)
    (hK_cov : ∀ x : V, ρ x = some false →
      ∃ C ∈ K, (x, false) ∈ C ∧ ∀ l ∈ C, l = (x, false) ∨ (l.2 = false ∧ l.1 ∈ T))
    (hρ_dom : ∀ x b, ρ x = some b → b = false ∨ x ∈ T)
    {M₀ M_end : Finset (SetClause V)}
    (hrun : LazyNRun (restrictSetCNF ρ Φ) s M₀ M_end) :
    ∀ (L₀ : Finset (SetClause V)),
      K ⊆ L₀ → M₀.card ≤ s → L₀.card ≤ M₀.card + K.card →
      (∀ c ∈ M₀, ∃ c' ∈ L₀, c ⊆ c' ∧ ∀ l ∈ c', l ∈ c ∨ (l.2 = false ∧ l.1 ∈ T)) →
      ∃ (ms : List (SetConfigMove V)) (L_end : Finset (SetClause V)),
        (nConfigLTS Φ (s + K.card)).MTr L₀ ms L_end ∧
        K ⊆ L_end ∧
        ∀ c ∈ M_end, ∃ c' ∈ L_end, c ⊆ c' ∧ ∀ l ∈ c', l ∈ c ∨ (l.2 = false ∧ l.1 ∈ T) := by
  classical
  induction hrun with
  | refl =>
    intro L₀ hKL _ _ hcov
    exact ⟨[], L₀, .refl, hKL, hcov⟩
  | @download M c hc hcard M' _ ih =>
    intro L₀ hKL hMle hLcard hcov
    by_cases hcM : c ∈ M
    · rw [Finset.insert_eq_of_mem hcM] at ih
      exact ih L₀ hKL hMle hLcard hcov
    · simp only [restrictSetCNF, Finset.mem_image, Finset.mem_filter] at hc
      obtain ⟨A, ⟨hAΦ, hAsat⟩, rfl⟩ := hc
      have hL_small : L₀.card + 2 ≤ s + K.card := by omega
      have hdl_card : (insert A L₀).card ≤ s + K.card :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hcA : restrictSetClause ρ A ⊆ A := Finset.filter_subset _ _
      have hc_no_f : ∀ l ∈ restrictSetClause ρ A, ρ l.1 ≠ some (!l.2) :=
        fun l hl => (Finset.mem_filter.1 hl).2
      have hA_inv : ∀ l ∈ A,
          l ∈ restrictSetClause ρ A ∨ (l.2 = false ∧ l.1 ∈ T) ∨
          (l.2 = true ∧ ρ l.1 = some false) := by
        intro l hl
        by_cases hfl : ρ l.1 = some (!l.2)
        · rcases l with ⟨x, b⟩
          cases b
          · simp only [Bool.not_false] at hfl
            rcases hρ_dom x true hfl with hf | hxT
            · cases hf
            · exact Or.inr (Or.inl ⟨rfl, hxT⟩)
          · simp only [Bool.not_true] at hfl
            exact Or.inr (Or.inr ⟨rfl, hfl⟩)
        · exact Or.inl (Finset.mem_filter.2 ⟨hl, hfl⟩)
      obtain ⟨ms_res, B', hms_res, hcB', hB'⟩ := resolve_away_false_pos (Φ := Φ) (K := K) (T := T)
        (s := s) ρ hK_neg hK_cov hc_no_f hKL hL_small _ A le_rfl hcA hA_inv
      have hM1_le : (insert (restrictSetClause ρ A) M).card ≤ s :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hL1_card : (insert B' L₀).card ≤ (insert (restrictSetClause ρ A) M).card + K.card := by
        rw [Finset.card_insert_of_notMem hcM]
        have := Finset.card_insert_le B' L₀
        omega
      have hcov1 : ∀ d ∈ insert (restrictSetClause ρ A) M,
          ∃ d' ∈ insert B' L₀, d ⊆ d' ∧ ∀ l ∈ d', l ∈ d ∨ (l.2 = false ∧ l.1 ∈ T) := by
        intro d hd
        rcases Finset.mem_insert.1 hd with rfl | hdM
        · exact ⟨B', Finset.mem_insert_self _ _, hcB', hB'⟩
        · obtain ⟨d', hd', hsub, hlit⟩ := hcov d hdM
          exact ⟨d', Finset.mem_insert_of_mem hd', hsub, hlit⟩
      obtain ⟨ms_rest, L_end, hms_rest, hKL_end, hcov_end⟩ :=
        ih (insert B' L₀) (hKL.trans (Finset.subset_insert _ _)) hM1_le hL1_card hcov1
      exact ⟨.download A :: (ms_res ++ ms_rest), L_end,
        .stepL ⟨.download hAΦ, hdl_card⟩ (Cslib.LTS.MTr.comp _ hms_res hms_rest), hKL_end, hcov_end⟩
  | @infer M c₁ c₂ v h1 h2 hv1 hv2 hneg hcard M' _ ih =>
    intro L₀ hKL hMle hLcard hcov
    by_cases hrM : setResolvent c₁ c₂ v ∈ M
    · rw [Finset.insert_eq_of_mem hrM] at ih
      exact ih L₀ hKL hMle hLcard hcov
    · obtain ⟨c₁', hc₁', hsub1, hlit1⟩ := hcov c₁ h1
      obtain ⟨c₂', hc₂', hsub2, hlit2⟩ := hcov c₂ h2
      have hneg' : IsNegSetClause c₂' := by
        intro l hl
        rcases hlit2 l hl with h | ⟨hf, _⟩
        · exact hneg l h
        · exact hf
      set r' := setResolvent c₁' c₂' v
      have hsub_r : setResolvent c₁ c₂ v ⊆ r' := by
        intro l hl
        rcases Finset.mem_union.1 hl with h | h
        · rcases Finset.mem_erase.1 h with ⟨hne, hl1⟩
          exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hsub1 hl1⟩)
        · rcases Finset.mem_erase.1 h with ⟨hne, hl2⟩
          exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hsub2 hl2⟩)
      have hlit_r : ∀ l ∈ r', l ∈ setResolvent c₁ c₂ v ∨ (l.2 = false ∧ l.1 ∈ T) := by
        intro l hl
        rcases Finset.mem_union.1 hl with h | h
        · rcases Finset.mem_erase.1 h with ⟨hne, hl1⟩
          rcases hlit1 l hl1 with hm | hT
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hm⟩))
          · exact Or.inr hT
        · rcases Finset.mem_erase.1 h with ⟨hne, hl2⟩
          rcases hlit2 l hl2 with hm | hT
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hm⟩))
          · exact Or.inr hT
      have hL1_card : (insert r' L₀).card ≤ (insert (setResolvent c₁ c₂ v) M).card + K.card := by
        rw [Finset.card_insert_of_notMem hrM]
        have := Finset.card_insert_le r' L₀
        omega
      have hcov1 : ∀ d ∈ insert (setResolvent c₁ c₂ v) M,
          ∃ d' ∈ insert r' L₀, d ⊆ d' ∧ ∀ l ∈ d', l ∈ d ∨ (l.2 = false ∧ l.1 ∈ T) := by
        intro d hd
        rcases Finset.mem_insert.1 hd with rfl | hdM
        · exact ⟨r', Finset.mem_insert_self _ _, hsub_r, hlit_r⟩
        · obtain ⟨d', hd', hsub, hlit⟩ := hcov d hdM
          exact ⟨d', Finset.mem_insert_of_mem hd', hsub, hlit⟩
      obtain ⟨ms_rest, L_end, hms_rest, hKL_end, hcov_end⟩ :=
        ih (insert r' L₀) (hKL.trans (Finset.subset_insert _ _)) hcard hL1_card hcov1
      exact ⟨.infer c₁' c₂' v :: ms_rest, L_end,
        .stepL ⟨.infer v hc₁' hc₂' (hsub1 hv1) (hsub2 hv2) hneg',
          hL1_card.trans (Nat.add_le_add_right hcard _)⟩ hms_rest, hKL_end, hcov_end⟩
  | @erase M c hcard M' _ ih =>
    intro L₀ hKL hMle hLcard hcov
    let pick : SetClause V → SetClause V := fun d =>
      if hd : d ∈ M.erase c then (hcov d (Finset.mem_of_mem_erase hd)).choose else ∅
    let L₁ := K ∪ (M.erase c).image pick
    have hL₁_sub : L₁ ⊆ L₀ := by
      intro a ha
      rcases Finset.mem_union.1 ha with haK | haImg
      · exact hKL haK
      · rcases Finset.mem_image.1 haImg with ⟨d, hd, rfl⟩
        simp only [pick, hd, ↓reduceDIte]
        exact (hcov d (Finset.mem_of_mem_erase hd)).choose_spec.1
    have hL₁_card : L₁.card ≤ (M.erase c).card + K.card := by
      dsimp only [L₁]
      have h1 := Finset.card_union_le K ((M.erase c).image pick)
      have h2 : ((M.erase c).image pick).card ≤ (M.erase c).card := Finset.card_image_le
      omega
    have hL₁_cov : ∀ d ∈ M.erase c,
        ∃ d' ∈ L₁, d ⊆ d' ∧ ∀ l ∈ d', l ∈ d ∨ (l.2 = false ∧ l.1 ∈ T) := by
      intro d hd
      refine ⟨pick d, Finset.mem_union_right _ (Finset.mem_image_of_mem pick hd), ?_⟩
      simp only [pick, hd, ↓reduceDIte]
      exact (hcov d (Finset.mem_of_mem_erase hd)).choose_spec.2
    obtain ⟨ms_er, hms_er⟩ := exists_nConfigLTS_erase_to_subset (Φ := Φ) (s := s + K.card)
      hL₁_sub (hLcard.trans (Nat.add_le_add_right hMle _))
    obtain ⟨ms_rest, L_end, hms_rest, hKL_end, hcov_end⟩ :=
      ih L₁ Finset.subset_union_left hcard hL₁_card hL₁_cov
    exact ⟨ms_er ++ ms_rest, L_end, Cslib.LTS.MTr.comp _ hms_er hms_rest, hKL_end, hcov_end⟩

end LazyDownloadAndLifting

end Cslib.Logic.PL
