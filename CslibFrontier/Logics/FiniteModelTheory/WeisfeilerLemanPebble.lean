/-
Copyright (c) 2026 The Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CountingHintikka
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.TFAE
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI
import CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# `k`-Dimensional Weisfeiler–Lehman, Bijective Pebble Games, and Counting Logic `C^k`

This module develops the general theory of the (folklore) `k`-dimensional Weisfeiler–Lehman
(`k`-WL) tuple-coloring refinement algorithm on arbitrary finite first-order relational structures,
explicit Duplicator winning strategies for the bijective `k`-pebble Ehrenfeucht–Fraïssé game, and
their exact equivalence with the `(k + 1)`-variable counting logic `C^{k+1}` (and its infinitary
extension `C^{k+1}_{∞ω}`).

It composes directly with `Cslib.Logic.FO`'s bijective pebble game (`BijPebbleWins`,
`BijPebbleWinsForever`), counting logic (`FiniteVariable.CountingFormula`,
`FiniteVariable.InfinitaryCountingFormula`), and `SimpleGraph`'s graph-level `k`-WL coloring
(`SimpleGraph.wlColoring`, `SimpleGraph.wlHistogram`).

## Main definitions

* `Cslib.Logic.FiniteModelTheory.PebblePosition`: a board position in the `k`-pebble game.
* `Cslib.Logic.FiniteModelTheory.BijPebbleStrategy`,
  `Cslib.Logic.FiniteModelTheory.BijPebbleStrategy.IsWinning`: explicit finite-round Duplicator
  strategies for the bijective `k`-pebble game.
* `Cslib.Logic.FiniteModelTheory.BijPebblePosStrategy`,
  `Cslib.Logic.FiniteModelTheory.BijPebblePosStrategy.play`,
  `Cslib.Logic.FiniteModelTheory.BijPebblePosStrategy.IsWinningFrom`: positional Duplicator
  strategies for the infinite bijective `k`-pebble game.
* `Cslib.Logic.FiniteModelTheory.TupleAtom`, `Cslib.Logic.FiniteModelTheory.tupleAtom`: the
  ordered atomic isomorphism type of a tuple in an arbitrary `L`-structure.
* `Cslib.Logic.FiniteModelTheory.WLStepProfile`, `Cslib.Logic.FiniteModelTheory.WLColor`,
  `Cslib.Logic.FiniteModelTheory.wlStepProfile`, `Cslib.Logic.FiniteModelTheory.wlRefine`,
  `Cslib.Logic.FiniteModelTheory.wlColoring`, `Cslib.Logic.FiniteModelTheory.stableWLColoring`,
  `Cslib.Logic.FiniteModelTheory.wlHistogram`: `k`-WL iterative tuple-coloring refinement and
  histograms on arbitrary finite `L`-structures.
* `Cslib.Logic.FiniteModelTheory.IsWLStable`,
  `Cslib.Logic.FiniteModelTheory.IsWLStablePartition`: `k`-WL-stable tuple colorings and
  partitions.
* `Cslib.Logic.FiniteModelTheory.ternaryLang`, `Cslib.Logic.FiniteModelTheory.CyclicTriple`,
  `Cslib.Logic.FiniteModelTheory.DistinctTriple`: concrete ternary relational structures
  separating `2`-WL / `C³` from `1`-WL / `C²`.

## Main results

* `Cslib.Logic.FiniteModelTheory.bijPebbleWins_iff_exists_strategy`,
  `Cslib.Logic.FiniteModelTheory.bijPebbleWinsForever_iff_exists_posStrategy`: exact equivalence
  between winning positions of the finite and infinite bijective `k`-pebble games and explicit
  Duplicator winning strategies.
* `Cslib.Logic.FiniteModelTheory.bijPebbleWins_comp_injective`,
  `Cslib.Logic.FiniteModelTheory.bijPebbleWinsForever_comp_injective`: pebble-count monotonicity
  of the bijective pebble game.
* `Cslib.Logic.FiniteModelTheory.ker_wlRefine_le`,
  `Cslib.Logic.FiniteModelTheory.ker_wlRefine_mono`,
  `Cslib.Logic.FiniteModelTheory.antitone_ker_wlColoring`,
  `Cslib.Logic.FiniteModelTheory.blocks_ker_wlColoring_lt_succ`: refinement monotonicity of
  `k`-WL on arbitrary finite structures.
* `Cslib.Logic.FiniteModelTheory.ker_wlColoring_eq`,
  `Cslib.Logic.FiniteModelTheory.ker_stableWLColoring`,
  `Cslib.Logic.FiniteModelTheory.ker_wlColoring_eq_sub_one`,
  `Cslib.Logic.FiniteModelTheory.isGreatest_ker_stableWLColoring`: stabilization of `k`-WL within
  `|M| ^ k - k₀` (hence `|M| ^ k`, and `|M| ^ k - 1` when `M` is nonempty) rounds, and universal
  characterization of the stable partition as the coarsest `k`-WL-stable refinement of the atomic
  tuple partition.
* `Cslib.Logic.FiniteModelTheory.equiv_wlHistogram_eq`,
  `Cslib.Logic.FiniteModelTheory.isEmpty_equiv_of_wlHistogram_ne`: isomorphism invariance and
  soundness of the `k`-WL test on arbitrary finite structures.
* `Cslib.Logic.FiniteModelTheory.forall_wlColoring_eq_iff`,
  `Cslib.Logic.FiniteModelTheory.forall_wlHistogram_eq_iff`: joint stabilization across two
  structures within `|M| ^ k + |N| ^ k` rounds.
* `Cslib.Logic.FiniteModelTheory.bijPebbleWins_range_castSucc_iff`,
  `Cslib.Logic.FiniteModelTheory.wlColoring_tfae`,
  `Cslib.Logic.FiniteModelTheory.wlHistogram_tfae`,
  `Cslib.Logic.FiniteModelTheory.forall_realize_infinitaryCountingFormula_empty_iff_wlHistogram_eq`:
  exact equivalence between `k`-WL color/histogram indistinguishability, Duplicator winning
  strategies in the bijective `(k + 1)`-pebble game, and `C^{k+1}` (and `C^{k+1}_{∞ω}`)
  equivalence.
* `Cslib.Logic.FiniteModelTheory.wlHistogram_eq_of_le_dim`: dimension monotonicity of `k`-WL.
* `Cslib.Logic.FiniteModelTheory.nonempty_equiv_iff_forall_wlHistogram_eq_of_card_le`:
  completeness of `k`-WL and `C^{k+1}` for isomorphism on finite relational structures of order
  at most `k + 1`.
* `Cslib.Logic.FiniteModelTheory.wlColoring_graph_eq_iff`,
  `Cslib.Logic.FiniteModelTheory.wlHistogram_graph_eq_iff`: exact compatibility with
  `SimpleGraph.wlColoring` and `SimpleGraph.wlHistogram`.
* `Cslib.Logic.FiniteModelTheory.ternary_wlHistogram_one_eq`,
  `Cslib.Logic.FiniteModelTheory.ternary_wlHistogram_two_one_ne`,
  `Cslib.Logic.FiniteModelTheory.ternary_c3_separates`,
  `Cslib.Logic.FiniteModelTheory.pathGraph_four_strict_refinement_step`,
  `Cslib.Logic.FiniteModelTheory.exists_nonisomorphic_wlHistogram_eq`: concrete non-vacuity and
  separation theorems across ternary structures and graphs.
-/

public section

universe u v w w' w''

open FirstOrder Language Structure Finset
open Cslib.Logic.FO
open Cslib.Logic.FO.FiniteVariable

namespace Cslib.Logic.FiniteModelTheory

/-! ### Explicit Duplicator winning strategies for the bijective `k`-pebble game -/

section Strategies

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ}

/-- A board position in the `k`-pebble game between `M` and `N`: the set of placed pebble
indices together with total assignments into `M` and `N`. -/
structure PebblePosition (M : Type w) (N : Type w') (k : ℕ) : Type (max w w') where
  /-- The subset of pebble indices currently placed on the board. -/
  placed : Set (Fin k)
  /-- The pebble assignment in the left structure `M`. -/
  left : Fin k → M
  /-- The pebble assignment in the right structure `N`. -/
  right : Fin k → N

/-- An explicit Duplicator strategy for the `n`-round bijective `k`-pebble game from the position
`(S, a, b)`: for each pebble index `i` chosen by Spoiler, Duplicator provides a bijection
`f : M ≃ N` together with a continuation strategy for every element `c : M` where Spoiler places
the `M`-pebble of pair `i`. -/
@[expose] def BijPebbleStrategy :
    ℕ → Set (Fin k) → (Fin k → M) → (Fin k → N) → Type (max w w')
  | 0, _, _, _ => PUnit
  | n + 1, S, a, b =>
      ∀ i : Fin k, Σ f : M ≃ N, ∀ c : M,
        BijPebbleStrategy n (insert i S) (Function.update a i c) (Function.update b i (f c))

/-- A finite-round strategy for the bijective `k`-pebble game is winning when the initial position
is a partial isomorphism and every continuation strategy after Spoiler's move is winning. -/
@[expose] def BijPebbleStrategy.IsWinning (L : Language.{u, v}) [L.Structure M] [L.Structure N] :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      BijPebbleStrategy n S a b → Prop
  | 0, S, a, b, _ => PartialIsoOn L S a b
  | _ + 1, S, a, b, σ =>
      PartialIsoOn L S a b ∧ ∀ i c, ((σ i).2 c).IsWinning L

@[simp] theorem BijPebbleStrategy.isWinning_zero {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (σ : BijPebbleStrategy 0 S a b) :
    σ.IsWinning L ↔ PartialIsoOn L S a b :=
  Iff.rfl

@[simp] theorem BijPebbleStrategy.isWinning_succ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} (σ : BijPebbleStrategy (n + 1) S a b) :
    σ.IsWinning L ↔ PartialIsoOn L S a b ∧ ∀ i c, ((σ i).2 c).IsWinning L :=
  Iff.rfl

/-- **Finite-round bijective pebble game and explicit strategies.** Duplicator wins the `n`-round
bijective `k`-pebble game from `(S, a, b)` if and only if she has a winning `n`-round strategy. -/
theorem bijPebbleWins_iff_exists_strategy :
    ∀ {n : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N},
      BijPebbleWins L n S a b ↔ ∃ σ : BijPebbleStrategy n S a b, σ.IsWinning L
  | 0, _, _, _ => bijPebbleWins_zero.trans ⟨fun h => ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, S, a, b => by
    rw [bijPebbleWins_succ]
    refine ⟨fun ⟨hp, hmove⟩ => ?_, fun ⟨σ, hp, hcont⟩ =>
      ⟨hp, fun i => ⟨(σ i).1, fun c => bijPebbleWins_iff_exists_strategy.2 ⟨(σ i).2 c, hcont i c⟩⟩⟩⟩
    have hstep : ∀ i : Fin k, ∃ f : M ≃ N, ∀ c : M,
        ∃ τ : BijPebbleStrategy n (insert i S) (Function.update a i c) (Function.update b i (f c)),
          τ.IsWinning L := fun i =>
      let ⟨f, hf⟩ := hmove i
      ⟨f, fun c => bijPebbleWins_iff_exists_strategy.1 (hf c)⟩
    choose f hf using hstep
    choose τ hτ using hf
    exact ⟨fun i => ⟨f i, τ i⟩, hp, hτ⟩

/-- A positional Duplicator strategy in the infinite bijective `k`-pebble game: given a board
position and Spoiler's chosen pebble index `i`, Duplicator responds with a bijection `M ≃ N`. -/
structure BijPebblePosStrategy (M : Type w) (N : Type w') (k : ℕ) : Type (max w w') where
  /-- Duplicator's bijection response at position `pos` when Spoiler selects pebble `i`. -/
  respond : PebblePosition M N k → Fin k → M ≃ N

/-- One round of play under a positional strategy `σ`: Spoiler selects pebble `i` and element `c`
in `M`, and Duplicator places the matching `N`-pebble at `σ.respond pos i c`. -/
def BijPebblePosStrategy.step (σ : BijPebblePosStrategy M N k) (pos : PebblePosition M N k)
    (i : Fin k) (c : M) : PebblePosition M N k where
  placed := insert i pos.placed
  left := Function.update pos.left i c
  right := Function.update pos.right i (σ.respond pos i c)

/-- The position reached from `pos` after playing a finite sequence of Spoiler moves against `σ`. -/
def BijPebblePosStrategy.play (σ : BijPebblePosStrategy M N k) (pos : PebblePosition M N k) :
    List (Fin k × M) → PebblePosition M N k
  | [] => pos
  | (i, c) :: moves => σ.play (σ.step pos i c) moves

@[simp] theorem BijPebblePosStrategy.play_nil (σ : BijPebblePosStrategy M N k)
    (pos : PebblePosition M N k) : σ.play pos [] = pos := by
  rw [BijPebblePosStrategy.play]

@[simp] theorem BijPebblePosStrategy.play_cons (σ : BijPebblePosStrategy M N k)
    (pos : PebblePosition M N k) (i : Fin k) (c : M) (moves : List (Fin k × M)) :
    σ.play pos ((i, c) :: moves) = σ.play (σ.step pos i c) moves := by
  rw [BijPebblePosStrategy.play]

/-- Playing a concatenated move sequence is playing the prefix and continuing from the resulting
position. -/
theorem BijPebblePosStrategy.play_append (σ : BijPebblePosStrategy M N k) :
    ∀ (pos : PebblePosition M N k) (m₁ m₂ : List (Fin k × M)),
      σ.play pos (m₁ ++ m₂) = σ.play (σ.play pos m₁) m₂
  | _, [], _ => rfl
  | pos, (i, c) :: m₁, m₂ => σ.play_append (σ.step pos i c) m₁ m₂

/-- A positional strategy `σ` is winning from `pos` when every position reachable from `pos` under
any finite sequence of Spoiler moves defines a partial isomorphism on its placed pebbles. -/
def BijPebblePosStrategy.IsWinningFrom (L : Language.{u, v}) [L.Structure M] [L.Structure N]
    (σ : BijPebblePosStrategy M N k) (pos : PebblePosition M N k) : Prop :=
  ∀ moves : List (Fin k × M),
    let p := σ.play pos moves
    PartialIsoOn L p.placed p.left p.right

/-- **Infinite bijective pebble game and positional winning strategies.** Duplicator wins the
infinite bijective `k`-pebble game from `(S, a, b)` if and only if she has a positional winning
strategy from `⟨S, a, b⟩`. -/
theorem bijPebbleWinsForever_iff_exists_posStrategy {S : Set (Fin k)} {a : Fin k → M}
    {b : Fin k → N} :
    BijPebbleWinsForever L S a b ↔
      ∃ σ : BijPebblePosStrategy M N k, σ.IsWinningFrom L ⟨S, a, b⟩ := by
  constructor
  · intro h
    classical
    obtain ⟨I, hI, h₀⟩ := bijPebbleWinsForever_iff_exists_isBijPebbleBackAndForth.1 h
    let σ : BijPebblePosStrategy M N k :=
      ⟨fun pos i =>
        if hp : I pos.placed pos.left pos.right then
          (hI.move hp i).choose
        else
          (hI.move h₀ i).choose⟩
    have hstay : ∀ (moves : List (Fin k × M)) (pos : PebblePosition M N k),
        I pos.placed pos.left pos.right →
        I (σ.play pos moves).placed (σ.play pos moves).left (σ.play pos moves).right := by
      intro moves
      induction moves with
      | nil => exact fun _ hp => hp
      | cons m rest ih =>
        rcases m with ⟨i, c⟩
        intro pos hp
        apply ih
        change I (insert i pos.placed) (Function.update pos.left i c)
          (Function.update pos.right i (σ.respond pos i c))
        have hresp : σ.respond pos i = (hI.move hp i).choose := by
          simp only [σ, hp, ↓reduceDIte]
        rw [hresp]
        exact (hI.move hp i).choose_spec c
    exact ⟨σ, fun moves => hI.partialIsoOn (hstay moves ⟨S, a, b⟩ h₀)⟩
  · rintro ⟨σ, hσ⟩
    refine bijPebbleWinsForever_iff_exists_isBijPebbleBackAndForth.2
      ⟨fun S' a' b' => ∃ moves : List (Fin k × M), σ.play ⟨S, a, b⟩ moves = ⟨S', a', b'⟩,
        ⟨?_, ?_⟩, ⟨[], rfl⟩⟩
    · rintro S' a' b' ⟨moves, hmoves⟩
      have hp := hσ moves
      rw [hmoves] at hp
      exact hp
    · rintro S' a' b' ⟨moves, hmoves⟩ i
      refine ⟨σ.respond ⟨S', a', b'⟩ i, fun c => ⟨moves ++ [(i, c)], ?_⟩⟩
      rw [BijPebblePosStrategy.play_append, hmoves, BijPebblePosStrategy.play_cons,
        BijPebblePosStrategy.play_nil]
      rfl

/-! ### Pebble-count monotonicity for bijective pebble games -/

private theorem partialIsoOn_comp_injective {d : ℕ} {ι : Fin d → Fin k}
    {S : Set (Fin d)} {a : Fin k → M} {b : Fin k → N}
    (h : PartialIsoOn L (ι '' S) a b) :
    PartialIsoOn L S (a ∘ ι) (b ∘ ι) where
  eq_iff i hi j hj := h.eq_iff (ι i) ⟨i, hi, rfl⟩ (ι j) ⟨j, hj, rfl⟩
  relMap_iff R f hf := h.relMap_iff R (ι ∘ f) fun t => ⟨f t, hf t, rfl⟩

private theorem update_comp_injective {α : Type*} {d : ℕ} {ι : Fin d → Fin k}
    (hι : Function.Injective ι) (a : Fin k → α) (i : Fin d) (c : α) :
    Function.update a (ι i) c ∘ ι = Function.update (a ∘ ι) i c := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [Function.comp_apply, Function.update_self]
  · simp only [Function.comp_apply, Function.update_of_ne (hι.ne hji), Function.update_of_ne hji]

/-- Restricting pebble indices along an injection `ι : Fin d → Fin k` preserves winning positions
of the finite bijective pebble game. -/
theorem bijPebbleWins_comp_injective {d : ℕ} {ι : Fin d → Fin k} (hι : Function.Injective ι) :
    ∀ {n : ℕ} {S : Set (Fin d)} {a : Fin k → M} {b : Fin k → N},
      BijPebbleWins L n (ι '' S) a b → BijPebbleWins L n S (a ∘ ι) (b ∘ ι)
  | 0, _, _, _, h => bijPebbleWins_zero.2 (partialIsoOn_comp_injective (bijPebbleWins_zero.1 h))
  | _ + 1, S, a, b, h => by
    refine bijPebbleWins_succ.2 ⟨partialIsoOn_comp_injective h.partialIsoOn, fun i => ?_⟩
    obtain ⟨f, hf⟩ := h.move (ι i)
    refine ⟨f, fun c => ?_⟩
    rw [← update_comp_injective hι a i c, ← update_comp_injective hι b i (f c)]
    exact bijPebbleWins_comp_injective hι (Set.image_insert_eq.symm ▸ hf c)

/-- Restricting pebble indices along an injection `ι : Fin d → Fin k` preserves winning positions
of the infinite bijective pebble game. -/
theorem bijPebbleWinsForever_comp_injective {d : ℕ} {ι : Fin d → Fin k} (hι : Function.Injective ι)
    {S : Set (Fin d)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWinsForever L (ι '' S) a b) :
    BijPebbleWinsForever L S (a ∘ ι) (b ∘ ι) := by
  obtain ⟨I, hI, hS⟩ := bijPebbleWinsForever_iff_exists_isBijPebbleBackAndForth.1 h
  refine IsBijPebbleBackAndForth.bijPebbleWinsForever
    (I := fun S' a' b' => ∃ (a₀ : Fin k → M) (b₀ : Fin k → N),
      a' = a₀ ∘ ι ∧ b' = b₀ ∘ ι ∧ I (ι '' S') a₀ b₀) ⟨?_, ?_⟩ ⟨a, b, rfl, rfl, hS⟩
  · rintro S' _ _ ⟨a₀, b₀, rfl, rfl, h₀⟩
    exact partialIsoOn_comp_injective (hI.partialIsoOn h₀)
  · rintro S' _ _ ⟨a₀, b₀, rfl, rfl, h₀⟩ i
    obtain ⟨f, hf⟩ := hI.move h₀ (ι i)
    refine ⟨f, fun c => ⟨Function.update a₀ (ι i) c, Function.update b₀ (ι i) (f c),
      (update_comp_injective hι a₀ i c).symm, (update_comp_injective hι b₀ i (f c)).symm, ?_⟩⟩
    rw [Set.image_insert_eq]
    exact hf c

/-- Winning the `n`-round bijective `k`-pebble game from `∅` implies winning the `n`-round
bijective `d`-pebble game from `∅` for every `d ≤ k`. -/
theorem bijPebbleWins_empty_of_le {d : ℕ} (hdk : d ≤ k) {n : ℕ} {a : Fin k → M} {b : Fin k → N}
    (a' : Fin d → M) (b' : Fin d → N) (h : BijPebbleWins L n ∅ a b) :
    BijPebbleWins L n ∅ a' b' := by
  have h1 : BijPebbleWins L n ∅ (a ∘ Fin.castLE hdk) (b ∘ Fin.castLE hdk) :=
    bijPebbleWins_comp_injective (Fin.castLE_injective hdk) (by rwa [Set.image_empty])
  exact bijPebbleWins_congr (Set.eqOn_empty _ _) (Set.eqOn_empty _ _) h1

/-- Winning the infinite bijective `k`-pebble game from `∅` implies winning the infinite
bijective `d`-pebble game from `∅` for every `d ≤ k`. -/
theorem bijPebbleWinsForever_empty_of_le {d : ℕ} (hdk : d ≤ k) {a : Fin k → M} {b : Fin k → N}
    (a' : Fin d → M) (b' : Fin d → N) (h : BijPebbleWinsForever L ∅ a b) :
    BijPebbleWinsForever L ∅ a' b' := by
  have h1 : BijPebbleWinsForever L ∅ (a ∘ Fin.castLE hdk) (b ∘ Fin.castLE hdk) :=
    bijPebbleWinsForever_comp_injective (Fin.castLE_injective hdk) (by rwa [Set.image_empty])
  obtain ⟨I, hI, h₀⟩ := bijPebbleWinsForever_iff_exists_isBijPebbleBackAndForth.1 h1
  refine IsBijPebbleBackAndForth.bijPebbleWinsForever
    (I := fun S x y => ∃ x₀ y₀, Set.EqOn x₀ x S ∧ Set.EqOn y₀ y S ∧ I S x₀ y₀)
    ⟨?_, ?_⟩ ⟨a ∘ Fin.castLE hdk, b ∘ Fin.castLE hdk, Set.eqOn_empty _ _, Set.eqOn_empty _ _, h₀⟩
  · rintro S x y ⟨x₀, y₀, hx, hy, hxy⟩
    exact (hI.partialIsoOn hxy).congr hx hy
  · rintro S x y ⟨x₀, y₀, hx, hy, hxy⟩ i
    obtain ⟨f, hf⟩ := hI.move hxy i
    refine ⟨f, fun c => ⟨Function.update x₀ i c, Function.update y₀ i (f c), ?_, ?_, hf c⟩⟩
    · intro j hj
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hji, hx ((Set.mem_insert_iff.1 hj).resolve_left hji)]
    · intro j hj
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]
      · simp only [Function.update_of_ne hji, hy ((Set.mem_insert_iff.1 hj).resolve_left hji)]

end Strategies

/-! ### Atomic tuple types and `k`-WL refinement on general finite `L`-structures -/

section StructureWLDefs

/-- The ordered atomic isomorphism type of an `m`-tuple in an `L`-structure: the set of atomic
formulas in `m` variables (equations and relation applications) satisfied by the tuple. -/
abbrev TupleAtom (L : Language.{u, v}) (m : ℕ) : Type v :=
  Set (AtomicIndex L m)

variable (L : Language.{u, v})

/-- The ordered atomic isomorphism type of `t : Fin m → M` in an `L`-structure `M`. -/
def tupleAtom {M : Type w} [L.Structure M] {m : ℕ} (t : Fin m → M) : TupleAtom L m :=
  {i | i.Holds t}

@[simp] theorem mem_tupleAtom {M : Type w} [L.Structure M] {m : ℕ} {t : Fin m → M}
    {i : AtomicIndex L m} :
    i ∈ tupleAtom L t ↔ i.Holds t :=
  Iff.rfl

/-- Two tuples have the same atomic isomorphism type iff they define a partial isomorphism. -/
theorem tupleAtom_eq_iff_partialIso {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {m : ℕ} {t₁ : Fin m → M} {t₂ : Fin m → N} :
    tupleAtom L t₁ = tupleAtom L t₂ ↔ PartialIso L t₁ t₂ := by
  rw [partialIso_iff_holds, Set.ext_iff]
  rfl

/-- Two tuples have the same atomic isomorphism type iff they satisfy the same equalities and
relations on all coordinates. -/
theorem tupleAtom_eq_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {m : ℕ} {t₁ : Fin m → M} {t₂ : Fin m → N} :
    tupleAtom L t₁ = tupleAtom L t₂ ↔
      (∀ i j, t₁ i = t₁ j ↔ t₂ i = t₂ j) ∧
        ∀ {l} (R : L.Relations l) (f : Fin l → Fin m),
          RelMap R (t₁ ∘ f) ↔ RelMap R (t₂ ∘ f) := by
  rw [tupleAtom_eq_iff_partialIso]
  exact ⟨fun h => ⟨h.eq_iff, h.relMap_iff⟩, fun ⟨heq, hrel⟩ => ⟨heq, hrel⟩⟩

/-- With all pebbles placed, a partial isomorphism is equality of `tupleAtom`. -/
theorem tupleAtom_eq_iff_partialIsoOn_univ {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {m : ℕ} {t₁ : Fin m → M} {t₂ : Fin m → N} :
    tupleAtom L t₁ = tupleAtom L t₂ ↔ PartialIsoOn L Set.univ t₁ t₂ :=
  (tupleAtom_eq_iff_partialIso L).trans partialIsoOn_univ_iff.symm

/-- On `Set.range Fin.castSucc`, a partial isomorphism between `Fin.snoc u v₀` and `Fin.snoc w w₀`
is equality of `tupleAtom` on `u` and `w`. -/
theorem tupleAtom_eq_iff_partialIsoOn_range_castSucc {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {k : ℕ} {u : Fin k → M} {w : Fin k → N} {v₀ : M} {w₀ : N} :
    tupleAtom L u = tupleAtom L w ↔
      PartialIsoOn L (Set.range Fin.castSucc) (Fin.snoc u v₀) (Fin.snoc w w₀) := by
  rw [tupleAtom_eq_iff]
  constructor
  · rintro ⟨heq, hrel⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      simpa only [Fin.snoc_castSucc] using heq i j
    · intro l R f hf
      choose g hg using hf
      have hfg : f = Fin.castSucc ∘ g := funext fun t => (hg t).symm
      rw [hfg, ← Function.comp_assoc, ← Function.comp_assoc, Fin.snoc_comp_castSucc,
        Fin.snoc_comp_castSucc]
      exact hrel R g
  · intro h
    refine ⟨fun i j => ?_, fun R f => ?_⟩
    · simpa only [Fin.snoc_castSucc] using h.eq_iff i.castSucc ⟨i, rfl⟩ j.castSucc ⟨j, rfl⟩
    · have hrel := h.relMap_iff R (Fin.castSucc ∘ f) fun t => ⟨f t, rfl⟩
      rwa [← Function.comp_assoc, ← Function.comp_assoc, Fin.snoc_comp_castSucc,
        Fin.snoc_comp_castSucc] at hrel

/-- Coordinate reindexing preserves equality of atomic isomorphism types. -/
theorem tupleAtom_comp_eq {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {m r : ℕ}
    {t₁ : Fin m → M} {t₂ : Fin m → N} (h : tupleAtom L t₁ = tupleAtom L t₂)
    (g : Fin r → Fin m) :
    tupleAtom L (t₁ ∘ g) = tupleAtom L (t₂ ∘ g) := by
  rw [tupleAtom_eq_iff] at h ⊢
  exact ⟨fun i j => h.1 (g i) (g j), fun R f => h.2 R (g ∘ f)⟩

/-- Structure isomorphisms preserve the atomic isomorphism type of every tuple. -/
theorem equiv_tupleAtom_comp {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {m : ℕ} (t : Fin m → M) :
    tupleAtom L (e ∘ t) = tupleAtom L t := by
  rw [tupleAtom_eq_iff]
  refine ⟨fun i j => e.injective.eq_iff, fun R f => ?_⟩
  rw [Function.comp_assoc, e.map_rel]

/-- The `k`-WL step profile of extending a `k`-tuple `u` by an element `v` under a tuple coloring
`χ`: the atomic isomorphism type of `Fin.snoc u v` paired with the `k`-tuple of colors obtained by
substituting `v` at each coordinate of `u`. -/
@[ext]
structure WLStepProfile (k : ℕ) (β : Type*) where
  /-- The atomic isomorphism type of the `(k + 1)`-tuple `Fin.snoc u v`. -/
  atom : TupleAtom L (k + 1)
  /-- The colors of the `k` tuples obtained by replacing each coordinate `i` with `v`. -/
  neighbors : Fin k → β

/-- The type of round-`n` colors of `k`-dimensional Weisfeiler–Leman over language `L`: round `0`
records the atomic isomorphism type of a `k`-tuple, and round `n + 1` pairs the round-`n` color
with a multiset of step profiles. The color type is independent of the domain type and its
universe, allowing direct comparison of tuples across different `L`-structures. -/
@[expose] def WLColor (k : ℕ) : ℕ → Type v
  | 0 => TupleAtom L k
  | n + 1 => WLColor k n × Multiset (WLStepProfile L k (WLColor k n))

/-- The step profile of `(u, v)` under a `k`-tuple coloring `χ` of `M`. -/
def wlStepProfile {M : Type w} [L.Structure M] {k : ℕ} {β : Type*}
    (χ : (Fin k → M) → β) (u : Fin k → M) (v : M) : WLStepProfile L k β where
  atom := tupleAtom L (Fin.snoc u v)
  neighbors i := χ (Function.update u i v)

/-- One round of `k`-dimensional Weisfeiler–Leman refinement on `u : Fin k → M`. -/
def wlRefine {M : Type w} [L.Structure M] [Fintype M] {k : ℕ} {β : Type*}
    (χ : (Fin k → M) → β) (u : Fin k → M) :
    β × Multiset (WLStepProfile L k β) :=
  (χ u, (univ : Finset M).val.map (wlStepProfile L χ u))

/-- The `k`-dimensional Weisfeiler–Leman coloring of a finite `L`-structure `M` after `n`
rounds. -/
def wlColoring {M : Type w} [L.Structure M] [Fintype M] {k : ℕ} :
    (n : ℕ) → (Fin k → M) → WLColor L k n
  | 0 => tupleAtom L
  | n + 1 => wlRefine L (wlColoring n)

/-- The `k`-WL coloring of a finite `L`-structure `M` after `|M| ^ k` rounds, whose tuple
partition is stable (`ker_stableWLColoring`). -/
def stableWLColoring (M : Type w) [L.Structure M] [Fintype M] (k : ℕ) :
    (Fin k → M) → WLColor L k (Fintype.card M ^ k) :=
  wlColoring L (Fintype.card M ^ k)

/-- The `k`-WL color histogram of round `n` on a finite `L`-structure `M`: the multiset of
round-`n` colors of all `k`-tuples in `M`. -/
def wlHistogram (M : Type w) [L.Structure M] [Fintype M] (k n : ℕ) : Multiset (WLColor L k n) :=
  (univ : Finset (Fin k → M)).val.map (wlColoring L n)

section BasicLemmas

variable {L} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {k : ℕ} {β γ : Type*}

theorem wlStepProfile_atom (χ : (Fin k → M) → β) (u : Fin k → M) (v : M) :
    (wlStepProfile L χ u v).atom = tupleAtom L (Fin.snoc u v) := by
  rw [wlStepProfile]

theorem wlStepProfile_neighbors (χ : (Fin k → M) → β) (u : Fin k → M) (v : M) (i : Fin k) :
    (wlStepProfile L χ u v).neighbors i = χ (Function.update u i v) := by
  rw [wlStepProfile]

theorem wlStepProfile_eq_iff {χ : (Fin k → M) → β} {ψ : (Fin k → N) → β}
    {u : Fin k → M} {w : Fin k → N} {v : M} {z : N} :
    wlStepProfile L χ u v = wlStepProfile L ψ w z ↔
      tupleAtom L (Fin.snoc u v) = tupleAtom L (Fin.snoc w z) ∧
        ∀ i, χ (Function.update u i v) = ψ (Function.update w i z) := by
  rw [WLStepProfile.ext_iff, funext_iff]
  rfl

variable [Fintype M]

theorem wlRefine_apply (χ : (Fin k → M) → β) (u : Fin k → M) :
    wlRefine L χ u = (χ u, (univ : Finset M).val.map (wlStepProfile L χ u)) := by
  rw [wlRefine]

theorem wlColoring_zero : wlColoring L (M := M) (k := k) 0 = tupleAtom L := by
  rw [wlColoring]

theorem wlColoring_succ (n : ℕ) :
    wlColoring L (M := M) (k := k) (n + 1) = wlRefine L (wlColoring L n) := by
  rw [wlColoring]

theorem stableWLColoring_eq :
    stableWLColoring L M k = wlColoring L (Fintype.card M ^ k) := by
  rw [stableWLColoring]

theorem wlHistogram_eq (k n : ℕ) :
    wlHistogram L M k n = (univ : Finset (Fin k → M)).val.map (wlColoring L n) := by
  rw [wlHistogram]

theorem card_wlRefine_snd (χ : (Fin k → M) → β) (u : Fin k → M) :
    Multiset.card (wlRefine L χ u).2 = Fintype.card M := by
  rw [wlRefine, Multiset.card_map, Finset.card_val, Finset.card_univ]

theorem card_wlHistogram (k n : ℕ) :
    Multiset.card (wlHistogram L M k n) = Fintype.card M ^ k := by
  rw [wlHistogram, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

theorem mem_wlHistogram {n : ℕ} {c : WLColor L k n} :
    c ∈ wlHistogram L M k n ↔ ∃ u : Fin k → M, wlColoring L n u = c := by
  simp only [wlHistogram, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

theorem wlRefine_eq_wlRefine_iff [Fintype N] {χ : (Fin k → M) → β} {ψ : (Fin k → N) → β}
    {u : Fin k → M} {w : Fin k → N} :
    wlRefine L χ u = wlRefine L ψ w ↔
      χ u = ψ w ∧
        (univ : Finset M).val.map (wlStepProfile L χ u) =
          (univ : Finset N).val.map (wlStepProfile L ψ w) :=
  Prod.ext_iff

theorem wlColoring_zero_eq_iff [Fintype N] {u : Fin k → M} {w : Fin k → N} :
    wlColoring L 0 u = wlColoring L 0 w ↔ PartialIso L u w :=
  tupleAtom_eq_iff_partialIso L

theorem wlColoring_succ_eq_iff [Fintype N] {n : ℕ} {u : Fin k → M} {w : Fin k → N} :
    wlColoring L (n + 1) u = wlColoring L (n + 1) w ↔
      wlColoring L n u = wlColoring L n w ∧
        (univ : Finset M).val.map (wlStepProfile L (wlColoring L n) u) =
          (univ : Finset N).val.map (wlStepProfile L (wlColoring L n) w) :=
  wlRefine_eq_wlRefine_iff

/-- Cross-structure monotonicity of a `k`-WL refinement step: if `χ₁ u' = ψ₁ w'` implies
`χ₂ u' = ψ₂ w'` for all `k`-tuples, then the same implication holds after one round of `k`-WL
refinement. -/
theorem wlRefine_eq_of_imp [Fintype N] {χ₁ : (Fin k → M) → β} {ψ₁ : (Fin k → N) → β}
    {χ₂ : (Fin k → M) → γ} {ψ₂ : (Fin k → N) → γ}
    (himp : ∀ (u' : Fin k → M) (w' : Fin k → N), χ₁ u' = ψ₁ w' → χ₂ u' = ψ₂ w')
    {u : Fin k → M} {w : Fin k → N} (h : wlRefine L χ₁ u = wlRefine L ψ₁ w) :
    wlRefine L χ₂ u = wlRefine L ψ₂ w := by
  obtain ⟨huw, hmset⟩ := wlRefine_eq_wlRefine_iff.1 h
  refine wlRefine_eq_wlRefine_iff.2 ⟨himp u w huw, ?_⟩
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hmset
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1 ⟨f, fun v => ?_⟩
  obtain ⟨hatom, hupd⟩ := wlStepProfile_eq_iff.1 (hf v).symm
  exact (wlStepProfile_eq_iff.2 ⟨hatom, fun i => himp _ _ (hupd i)⟩).symm

/-- Each `k`-WL refinement step refines the tuple partition. -/
theorem ker_wlRefine_le (χ : (Fin k → M) → β) :
    Setoid.ker (wlRefine L χ) ≤ Setoid.ker χ :=
  fun _ _ h => (wlRefine_eq_wlRefine_iff.1 h).1

/-- One round of `k`-WL refinement is monotone in the tuple partition order. -/
theorem ker_wlRefine_mono {χ : (Fin k → M) → β} {ψ : (Fin k → M) → γ}
    (h : Setoid.ker χ ≤ Setoid.ker ψ) :
    Setoid.ker (wlRefine L χ) ≤ Setoid.ker (wlRefine L ψ) :=
  fun _ _ hu => wlRefine_eq_of_imp (fun _ _ h' => h h') hu

end BasicLemmas

end StructureWLDefs

/-! ### Refinement monotonicity, stabilization within `|M| ^ k` rounds, and coarsest stable
partition -/

section Stabilization

open Cslib.SetPartition

/-- Generic finite-partition stabilization: an antitone sequence of kernels on a finite type `X`
whose one-step stabilization propagates forever stabilizes by round
`|X| - blocks (ker (Φ 0))`. -/
private theorem ker_eq_of_antitone_step {X : Type*} [Fintype X] {C : ℕ → Type*}
    (Φ : (n : ℕ) → X → C n)
    (hle : ∀ n, Setoid.ker (Φ (n + 1)) ≤ Setoid.ker (Φ n))
    (hstep : ∀ n, Setoid.ker (Φ (n + 1)) = Setoid.ker (Φ n) →
      Setoid.ker (Φ (n + 2)) = Setoid.ker (Φ (n + 1)))
    {m : ℕ} (hm : Fintype.card X - blocks (Setoid.ker (Φ 0)) ≤ m) :
    Setoid.ker (Φ m) = Setoid.ker (Φ (Fintype.card X - blocks (Setoid.ker (Φ 0)))) := by
  have hprop {n r} (hn : Setoid.ker (Φ (n + 1)) = Setoid.ker (Φ n)) (hnr : n ≤ r) :
      Setoid.ker (Φ r) = Setoid.ker (Φ n) := by
    have hsucc (t) (hnt : n ≤ t) : Setoid.ker (Φ (t + 1)) = Setoid.ker (Φ t) := by
      induction t, hnt using Nat.le_induction with
      | base => exact hn
      | succ t _ ih => exact hstep t ih
    induction r, hnr using Nat.le_induction with
    | base => rfl
    | succ t hnt ih => rw [hsucc t hnt, ih]
  set N := Fintype.card X - blocks (Setoid.ker (Φ 0))
  suffices ∃ i ≤ N, Setoid.ker (Φ (i + 1)) = Setoid.ker (Φ i) by
    obtain ⟨i, hi, h⟩ := this
    rw [hprop h (hi.trans hm), hprop h hi]
  by_contra! hne
  have key (i) (hi : i ≤ N + 1) :
      blocks (Setoid.ker (Φ 0)) + i ≤ blocks (Setoid.ker (Φ i)) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (ih (by omega)).trans_lt (blocks_lt_of_lt (lt_of_le_of_ne (hle i) (hne i (by omega))))
  have h1 := key (N + 1) le_rfl
  have h2 := blocks_le_card (Setoid.ker (Φ (N + 1)))
  have h3 := blocks_le_card (Setoid.ker (Φ 0))
  rw [Nat.card_eq_fintype_card] at h2 h3
  omega

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Fintype M] {k : ℕ}

/-- Each round of `k`-WL refines the tuple partition of the previous round. -/
theorem ker_wlColoring_succ_le (n : ℕ) :
    Setoid.ker (wlColoring L (M := M) (k := k) (n + 1)) ≤
      Setoid.ker (wlColoring L (M := M) (k := k) n) :=
  ker_wlRefine_le _

/-- The sequence of `k`-WL tuple partitions is antitone in the refinement order. -/
theorem antitone_ker_wlColoring :
    Antitone fun n => Setoid.ker (wlColoring L (M := M) (k := k) n) :=
  antitone_nat_of_succ_le ker_wlColoring_succ_le

/-- Every round of `k`-WL refines the atomic tuple partition of round `0`. -/
theorem ker_wlColoring_le_zero (n : ℕ) :
    Setoid.ker (wlColoring L (M := M) (k := k) n) ≤
      Setoid.ker (wlColoring L (M := M) (k := k) 0) :=
  antitone_ker_wlColoring (Nat.zero_le n)

/-- Once one round of `k`-WL does not split any tuple class, no later round ever does. -/
theorem ker_wlColoring_eq_of_succ_eq {n : ℕ}
    (h : Setoid.ker (wlColoring L (M := M) (k := k) (n + 1)) =
      Setoid.ker (wlColoring L (M := M) (k := k) n))
    {m : ℕ} (hm : n ≤ m) :
    Setoid.ker (wlColoring L (M := M) (k := k) m) =
      Setoid.ker (wlColoring L (M := M) (k := k) n) := by
  have hsucc (t) (hnt : n ≤ t) :
      Setoid.ker (wlColoring L (M := M) (k := k) (t + 1)) =
        Setoid.ker (wlColoring L (M := M) (k := k) t) := by
    induction t, hnt using Nat.le_induction with
    | base => exact h
    | succ t _ ih => exact le_antisymm (ker_wlColoring_succ_le _) (ker_wlRefine_mono ih.ge)
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ t hnt ih => rw [hsucc t hnt, ih]

/-- The number of `k`-WL tuple color classes never decreases from one round to the next. -/
theorem blocks_ker_wlColoring_le_succ (n : ℕ) :
    blocks (Setoid.ker (wlColoring L (M := M) (k := k) n)) ≤
      blocks (Setoid.ker (wlColoring L (M := M) (k := k) (n + 1))) :=
  blocks_le_of_le (ker_wlColoring_succ_le n)

/-- The number of `k`-WL tuple color classes strictly increases whenever the partition changes. -/
theorem blocks_ker_wlColoring_lt_succ {n : ℕ}
    (h : Setoid.ker (wlColoring L (M := M) (k := k) (n + 1)) ≠
      Setoid.ker (wlColoring L (M := M) (k := k) n)) :
    blocks (Setoid.ker (wlColoring L (M := M) (k := k) n)) <
      blocks (Setoid.ker (wlColoring L (M := M) (k := k) (n + 1))) :=
  blocks_lt_of_lt (lt_of_le_of_ne (ker_wlColoring_succ_le n) h)

/-- **Stabilization of `k`-WL**: if round `0` has `k₀` atomic tuple classes, then the tuple
partition does not change after round `|M| ^ k - k₀`. -/
theorem ker_wlColoring_eq {m : ℕ}
    (hm : Fintype.card M ^ k - blocks (Setoid.ker (wlColoring L (M := M) (k := k) 0)) ≤ m) :
    Setoid.ker (wlColoring L (M := M) (k := k) m) =
      Setoid.ker (wlColoring L (M := M) (k := k)
        (Fintype.card M ^ k - blocks (Setoid.ker (wlColoring L (M := M) (k := k) 0)))) := by
  have hcard : Fintype.card (Fin k → M) = Fintype.card M ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← hcard] at hm ⊢
  exact ker_eq_of_antitone_step (wlColoring L (M := M) (k := k)) ker_wlColoring_succ_le
    (fun n hn => le_antisymm (ker_wlColoring_succ_le _) (ker_wlRefine_mono hn.ge)) hm

/-- **Stabilization within `|M| ^ k` rounds**: from round `|M| ^ k` onward, the `k`-WL tuple
partition coincides with that of `stableWLColoring`. -/
theorem ker_stableWLColoring {m : ℕ} (hm : Fintype.card M ^ k ≤ m) :
    Setoid.ker (wlColoring L (M := M) (k := k) m) = Setoid.ker (stableWLColoring L M k) := by
  rw [stableWLColoring, ker_wlColoring_eq ((Nat.sub_le _ _).trans hm),
    ker_wlColoring_eq ((Nat.sub_le _ _).trans le_rfl)]

/-- On a nonempty finite structure, round `0` already has at least one tuple class, so `k`-WL
stabilizes within `|M| ^ k - 1` rounds. -/
theorem ker_wlColoring_eq_sub_one [Nonempty M] {m : ℕ} (hm : Fintype.card M ^ k - 1 ≤ m) :
    Setoid.ker (wlColoring L (M := M) (k := k) m) = Setoid.ker (stableWLColoring L M k) := by
  have hpos : 1 ≤ blocks (Setoid.ker (wlColoring L (M := M) (k := k) 0)) :=
    blocks_pos _
  have hsub : Fintype.card M ^ k - blocks (Setoid.ker (wlColoring L (M := M) (k := k) 0)) ≤
      Fintype.card M ^ k - 1 := Nat.sub_le_sub_left hpos _
  rw [stableWLColoring, ker_wlColoring_eq (hsub.trans hm),
    ker_wlColoring_eq ((Nat.sub_le _ _).trans le_rfl)]

variable (L) in
/-- A `k`-tuple coloring `χ` of a finite `L`-structure `M` is *`k`-WL-stable* when one round of
`k`-WL refinement does not split any color class. -/
def IsWLStable {β : Type*} (χ : (Fin k → M) → β) : Prop :=
  Setoid.ker (wlRefine L χ) = Setoid.ker χ

theorem isWLStable_iff {β : Type*} (χ : (Fin k → M) → β) :
    IsWLStable L χ ↔
      ∀ u w : Fin k → M, χ u = χ w →
        (univ : Finset M).val.map (wlStepProfile L χ u) =
          (univ : Finset M).val.map (wlStepProfile L χ w) := by
  constructor
  · intro h u w huw
    have href : wlRefine L χ u = wlRefine L χ w := h.ge huw
    exact (wlRefine_eq_wlRefine_iff.1 href).2
  · intro h
    refine le_antisymm (ker_wlRefine_le χ) fun u w huw => ?_
    exact wlRefine_eq_wlRefine_iff.2 ⟨huw, h u w huw⟩

variable (L) in
/-- A partition `r` of `Fin k → M` is *`k`-WL-stable* when its canonical quotient coloring is
`k`-WL-stable. -/
def IsWLStablePartition (r : Setoid (Fin k → M)) : Prop :=
  IsWLStable L (Quotient.mk r)

private theorem ker_quotient_mk {α : Type*} (r : Setoid α) :
    Setoid.ker (Quotient.mk r) = r :=
  Setoid.ext fun _ _ => Quotient.eq

/-- A tuple coloring is `k`-WL-stable if and only if its kernel partition is `k`-WL-stable. -/
theorem isWLStable_iff_isWLStablePartition_ker {β : Type*} (χ : (Fin k → M) → β) :
    IsWLStable L χ ↔ IsWLStablePartition L (Setoid.ker χ) := by
  have hker : Setoid.ker (Quotient.mk (Setoid.ker χ)) = Setoid.ker χ := ker_quotient_mk _
  have href : Setoid.ker (wlRefine L (Quotient.mk (Setoid.ker χ))) = Setoid.ker (wlRefine L χ) :=
    le_antisymm (ker_wlRefine_mono hker.le) (ker_wlRefine_mono hker.ge)
  rw [IsWLStable, IsWLStablePartition, IsWLStable, href, hker]

/-- The stabilized `k`-WL coloring `stableWLColoring L M k` is `k`-WL-stable. -/
theorem isWLStable_stableWLColoring : IsWLStable L (stableWLColoring L M k) := by
  rw [IsWLStable, stableWLColoring, ← wlColoring_succ]
  exact ker_stableWLColoring (Nat.le_succ _)

/-- The stabilized `k`-WL partition is `k`-WL-stable. -/
theorem isWLStablePartition_ker_stableWLColoring :
    IsWLStablePartition L (Setoid.ker (stableWLColoring L M k)) :=
  (isWLStable_iff_isWLStablePartition_ker _).1 isWLStable_stableWLColoring

/-- Every `k`-WL-stable partition refining the atomic tuple partition refines every round of
`k`-WL. -/
theorem le_ker_wlColoring_of_isWLStablePartition {r : Setoid (Fin k → M)}
    (h0 : r ≤ Setoid.ker (tupleAtom L (M := M) (m := k))) (hstab : IsWLStablePartition L r) :
    ∀ n : ℕ, r ≤ Setoid.ker (wlColoring L (M := M) (k := k) n)
  | 0 => h0
  | n + 1 => by
    have ih := le_ker_wlColoring_of_isWLStablePartition h0 hstab n
    have hr : Setoid.ker (Quotient.mk r) = r := ker_quotient_mk r
    calc
      r = Setoid.ker (Quotient.mk r) := hr.symm
      _ = Setoid.ker (wlRefine L (Quotient.mk r)) := hstab.symm
      _ ≤ Setoid.ker (wlRefine L (wlColoring L n)) := ker_wlRefine_mono (hr.le.trans ih)
      _ = Setoid.ker (wlColoring L (n + 1)) := rfl

/-- **Universal property of `k`-WL**: the stabilized `k`-WL partition is the coarsest
`k`-WL-stable partition refining the atomic `k`-tuple partition. -/
theorem isGreatest_ker_stableWLColoring :
    IsGreatest
      {r : Setoid (Fin k → M) |
        r ≤ Setoid.ker (tupleAtom L (M := M) (m := k)) ∧ IsWLStablePartition L r}
      (Setoid.ker (stableWLColoring L M k)) :=
  ⟨⟨ker_wlColoring_le_zero _, isWLStablePartition_ker_stableWLColoring⟩,
    fun _ ⟨h0, hstab⟩ => le_ker_wlColoring_of_isWLStablePartition h0 hstab _⟩

end Stabilization

/-! ### Isomorphism invariance, truncation, and joint stabilization within `|M| ^ k + |N| ^ k` -/

section IsoAndCompleteness

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  [Fintype M] [Fintype N] {k : ℕ}

/-- A structure isomorphism preserves the `k`-WL color of every tuple in every round. -/
theorem equiv_wlColoring_comp (e : M ≃[L] N) (n : ℕ) (u : Fin k → M) :
    wlColoring L n (e ∘ u) = wlColoring L n u := by
  induction n generalizing u with
  | zero => exact equiv_tupleAtom_comp L e u
  | succ n ih =>
    refine wlColoring_succ_eq_iff.2 ⟨ih u, ?_⟩
    rw [← Finset.map_univ_equiv e.toEquiv, Finset.map_val, Multiset.map_map]
    refine congrArg ((univ : Finset M).val.map ·) (funext fun v => wlStepProfile_eq_iff.2 ⟨?_, ?_⟩)
    · change tupleAtom L (Fin.snoc (⇑e ∘ u) (e v)) = tupleAtom L (Fin.snoc u v)
      simpa only [Fin.comp_snoc] using equiv_tupleAtom_comp L e (Fin.snoc u v)
    · intro i
      change wlColoring L n (Function.update (⇑e ∘ u) i (e v)) =
        wlColoring L n (Function.update u i v)
      simpa only [Function.comp_update] using ih (Function.update u i v)

/-- Isomorphic finite `L`-structures have the same `k`-WL histogram in every round. -/
theorem equiv_wlHistogram_eq (e : M ≃[L] N) (k n : ℕ) :
    wlHistogram L N k n = wlHistogram L M k n := by
  let eTuple : (Fin k → M) ≃ (Fin k → N) := Equiv.arrowCongr (Equiv.refl (Fin k)) e.toEquiv
  rw [wlHistogram, wlHistogram, ← Finset.map_univ_equiv eTuple, Finset.map_val, Multiset.map_map]
  exact congrArg (Multiset.map · (univ : Finset (Fin k → M)).val)
    (funext fun u => equiv_wlColoring_comp e n u)

/-- **Soundness of the `k`-WL isomorphism test**: if two finite `L`-structures have different
`k`-WL histograms in some round, then they are not isomorphic. -/
theorem isEmpty_equiv_of_wlHistogram_ne {n : ℕ}
    (h : wlHistogram L M k n ≠ wlHistogram L N k n) :
    IsEmpty (M ≃[L] N) :=
  ⟨fun e => h (equiv_wlHistogram_eq e k n).symm⟩

/-- Forget the last `r` rounds of a round-`(n + r)` `k`-WL color. -/
def WLColor.truncate (n : ℕ) : (r : ℕ) → WLColor L k (n + r) → WLColor L k n
  | 0, c => c
  | r + 1, c => truncate n r c.1

/-- The `k`-WL color of round `n + r` determines the color of round `n`. -/
theorem truncate_wlColoring (n r : ℕ) (u : Fin k → M) :
    (wlColoring L (n + r) u).truncate n r = wlColoring L n u := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- `k`-WL tuple colors that agree in round `m` agree in every earlier round `n ≤ m`. -/
theorem wlColoring_eq_of_le {m n : ℕ} (hnm : n ≤ m) {u : Fin k → M} {w : Fin k → N}
    (h : wlColoring L m u = wlColoring L m w) :
    wlColoring L n u = wlColoring L n w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [← truncate_wlColoring n r u, ← truncate_wlColoring n r w, h]

/-- The `k`-WL histogram of round `n + r` determines the histogram of round `n`. -/
theorem wlHistogram_map_truncate (k n r : ℕ) :
    (wlHistogram L M k (n + r)).map (WLColor.truncate n r) = wlHistogram L M k n := by
  rw [wlHistogram, wlHistogram, Multiset.map_map]
  exact congrArg (Multiset.map · (univ : Finset (Fin k → M)).val) (funext (truncate_wlColoring n r))

/-- `k`-WL histograms that agree in round `m` agree in every earlier round `n ≤ m`. -/
theorem wlHistogram_eq_of_le {m n : ℕ} (hnm : n ≤ m)
    (h : wlHistogram L M k m = wlHistogram L N k m) :
    wlHistogram L M k n = wlHistogram L N k n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [← wlHistogram_map_truncate k n r, ← wlHistogram_map_truncate k n r, h]

private theorem ker_sum_wlColoring_le {m : ℕ}
    (hm : Fintype.card M ^ k + Fintype.card N ^ k ≤ m) :
    Setoid.ker (Sum.elim
        (wlColoring L (M := M) (k := k) (Fintype.card M ^ k + Fintype.card N ^ k))
        (wlColoring L (M := N) (k := k) (Fintype.card M ^ k + Fintype.card N ^ k))) ≤
      Setoid.ker (Sum.elim (wlColoring L (M := M) (k := k) m)
        (wlColoring L (M := N) (k := k) m)) := by
  let Φ : (n : ℕ) → (Fin k → M) ⊕ (Fin k → N) → WLColor L k n :=
    fun n => Sum.elim (wlColoring L n) (wlColoring L n)
  have hle : ∀ n, Setoid.ker (Φ (n + 1)) ≤ Setoid.ker (Φ n) := by
    rintro n (u₁ | w₁) (u₂ | w₂) h <;> exact wlColoring_eq_of_le (Nat.le_succ n) h
  have hstep (n) (hn : Setoid.ker (Φ (n + 1)) = Setoid.ker (Φ n)) :
      Setoid.ker (Φ (n + 2)) = Setoid.ker (Φ (n + 1)) := by
    refine le_antisymm (hle (n + 1)) ?_
    rintro (u₁ | w₁) (u₂ | w₂) h1
    · exact wlRefine_eq_of_imp (fun a b hab => hn.ge (x := .inl a) (y := .inl b) hab) h1
    · exact wlRefine_eq_of_imp (fun a b hab => hn.ge (x := .inl a) (y := .inr b) hab) h1
    · exact wlRefine_eq_of_imp (fun a b hab => hn.ge (x := .inr a) (y := .inl b) hab) h1
    · exact wlRefine_eq_of_imp (fun a b hab => hn.ge (x := .inr a) (y := .inr b) hab) h1
  have hcard : Fintype.card ((Fin k → M) ⊕ (Fin k → N)) =
      Fintype.card M ^ k + Fintype.card N ^ k := by
    simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
  exact ((ker_eq_of_antitone_step Φ hle hstep (hcard ▸ Nat.sub_le _ _)).trans
    (ker_eq_of_antitone_step Φ hle hstep (hcard ▸ (Nat.sub_le _ _).trans hm)).symm).le

/-- **Joint tuple stabilization**: `k`-WL distinguishes two `k`-tuples of `M` and `N` in some
round if and only if it distinguishes them by round `|M| ^ k + |N| ^ k`. -/
theorem forall_wlColoring_eq_iff {u : Fin k → M} {w : Fin k → N} :
    (∀ n, wlColoring L n u = wlColoring L n w) ↔
      wlColoring L (Fintype.card M ^ k + Fintype.card N ^ k) u =
        wlColoring L (Fintype.card M ^ k + Fintype.card N ^ k) w := by
  refine ⟨fun h => h _, fun h m => ?_⟩
  rcases le_total m (Fintype.card M ^ k + Fintype.card N ^ k) with hm | hm
  · exact wlColoring_eq_of_le hm h
  · exact ker_sum_wlColoring_le hm (x := .inl u) (y := .inr w) h

/-- **Joint histogram stabilization**: `k`-WL distinguishes two finite `L`-structures `M` and `N`
in some round if and only if it distinguishes them by round `|M| ^ k + |N| ^ k`. -/
theorem forall_wlHistogram_eq_iff :
    (∀ n, wlHistogram L M k n = wlHistogram L N k n) ↔
      wlHistogram L M k (Fintype.card M ^ k + Fintype.card N ^ k) =
        wlHistogram L N k (Fintype.card M ^ k + Fintype.card N ^ k) := by
  refine ⟨fun h => h _, fun h m => ?_⟩
  rcases le_total m (Fintype.card M ^ k + Fintype.card N ^ k) with hm | hm
  · exact wlHistogram_eq_of_le hm h
  let Φ (n : ℕ) : (Fin k → M) ⊕ (Fin k → N) → WLColor L k n :=
    Sum.elim (wlColoring L n) (wlColoring L n)
  have hM (n) : wlHistogram L M k n = ((univ : Finset (Fin k → M)).val.map Sum.inl).map (Φ n) :=
    (Multiset.map_map (Φ n) Sum.inl _).symm
  have hN (n) : wlHistogram L N k n = ((univ : Finset (Fin k → N)).val.map Sum.inr).map (Φ n) :=
    (Multiset.map_map (Φ n) Sum.inr _).symm
  rw [hM, hN] at h ⊢
  exact Multiset.map_eq_map_of_ker_le (ker_sum_wlColoring_le hm) h

end IsoAndCompleteness

/-! ### Exact equivalence between `k`-WL, bijective `(k + 1)`-pebble strategies, and `C^{k+1}` -/

section GameAndLogicEquiv

private theorem insert_last_range_castSucc (k : ℕ) :
    insert (Fin.last k) (Set.range (Fin.castSucc : Fin k → Fin (k + 1))) = Set.univ := by
  ext j
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
  exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j

private theorem insert_castSucc_range_castSucc {k : ℕ} (i : Fin k) :
    insert i.castSucc (Set.range (Fin.castSucc : Fin k → Fin (k + 1))) =
      Set.range Fin.castSucc :=
  Set.insert_eq_of_mem ⟨i, rfl⟩

private theorem snoc_comp_swap_castSucc_last {α : Type*} {k : ℕ} (u : Fin k → α) (v : α)
    (i : Fin k) :
    Fin.snoc u v ∘ Equiv.swap i.castSucc (Fin.last k) =
      Fin.snoc (Function.update u i v) (u i) := by
  ext j
  refine Fin.lastCases (by simp) (fun r => ?_) j
  rcases eq_or_ne r i with rfl | hri
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective k).ne hri) r.castSucc_ne_last, hri]

private theorem update_snoc_castSucc_comp_swap {α : Type*} {k : ℕ} (u : Fin k → α) (v c : α)
    (i : Fin k) :
    Function.update (Fin.snoc u v) i.castSucc c ∘ Equiv.swap i.castSucc (Fin.last k) =
      Fin.snoc (Function.update u i v) c := by
  rw [← Fin.snoc_update, snoc_comp_swap_castSucc_last, Function.update_idem, Function.update_self]

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  [Fintype M] [Fintype N] {k : ℕ}

private theorem exists_equiv_stepProfile_iff (v₀ : M) (n : ℕ) (u : Fin k → M) (w : Fin k → N) :
    (∃ f : M ≃ N, ∀ c,
      wlColoring L n u = wlColoring L n w ∧
        wlStepProfile L (wlColoring L n) u c = wlStepProfile L (wlColoring L n) w (f c)) ↔
      wlColoring L (n + 1) u = wlColoring L (n + 1) w := by
  rw [wlColoring_succ_eq_iff, ← Equiv.exists_apply_eq_iff_map_univ_eq]
  exact ⟨fun ⟨f, hf⟩ => ⟨(hf v₀).1, f, fun c => (hf c).2.symm⟩,
    fun ⟨huw, f, hf⟩ => ⟨f, fun c => ⟨huw, (hf c).symm⟩⟩⟩

/-- With all `k + 1` pebbles placed on `Fin.snoc u v` and `Fin.snoc w z`, Duplicator wins the
`n`-round bijective `(k + 1)`-pebble game iff `u` and `w` receive the same round-`n` `k`-WL color
and `(u, v)` and `(w, z)` have the same round-`n` step profile. -/
theorem bijPebbleWins_univ_snoc_iff (n : ℕ) (u : Fin k → M) (w : Fin k → N) (v : M) (z : N) :
    BijPebbleWins L n Set.univ (Fin.snoc u v) (Fin.snoc w z) ↔
      wlColoring L n u = wlColoring L n w ∧
        wlStepProfile L (wlColoring L n) u v = wlStepProfile L (wlColoring L n) w z := by
  induction n generalizing u w v z with
  | zero =>
    rw [bijPebbleWins_zero, ← tupleAtom_eq_iff_partialIsoOn_univ, wlStepProfile_eq_iff,
      wlColoring_zero, wlColoring_zero]
    refine ⟨fun hatom => ⟨?_, hatom, fun i => ?_⟩, fun ⟨_, hatom, _⟩ => hatom⟩
    · exact (show tupleAtom L u = tupleAtom L w by
        simpa only [Fin.snoc_comp_castSucc] using tupleAtom_comp_eq L hatom Fin.castSucc)
    · have hswap := tupleAtom_comp_eq L hatom (Equiv.swap i.castSucc (Fin.last k) ∘ Fin.castSucc)
      rwa [← Function.comp_assoc, ← Function.comp_assoc, snoc_comp_swap_castSucc_last,
        snoc_comp_swap_castSucc_last, Fin.snoc_comp_castSucc, Fin.snoc_comp_castSucc] at hswap
  | succ n ih =>
    have hreidx (i : Fin k) (c : M) (d : N) :
        BijPebbleWins L n Set.univ (Function.update (Fin.snoc u v) i.castSucc c)
          (Function.update (Fin.snoc w z) i.castSucc d) ↔
        BijPebbleWins L n Set.univ (Fin.snoc (Function.update u i v) c)
          (Fin.snoc (Function.update w i z) d) := by
      rw [← bijPebbleWins_comp_equiv_iff (Equiv.swap i.castSucc (Fin.last k)), Set.preimage_univ,
        update_snoc_castSucc_comp_swap, update_snoc_castSucc_comp_swap]
    rw [bijPebbleWins_succ, ← tupleAtom_eq_iff_partialIsoOn_univ, Fin.forall_iff_castSucc]
    simp only [Set.insert_eq_of_mem (Set.mem_univ _), Fin.update_snoc_last, hreidx, ih,
      exists_equiv_stepProfile_iff v]
    simp only [wlStepProfile_eq_iff]
    tauto

/-- **Bijective `(k + 1)`-pebble game and `k`-WL tuple colors.** With the first `k` pebbles placed
on `u : Fin k → M` and `w : Fin k → N`, Duplicator wins the `n`-round bijective `(k + 1)`-pebble
game if and only if `u` and `w` receive the same `k`-WL color in round `n`. -/
theorem bijPebbleWins_range_castSucc_iff (n : ℕ) (u : Fin k → M) (w : Fin k → N)
    (v₀ : M) (w₀ : N) :
    BijPebbleWins L n (Set.range Fin.castSucc) (Fin.snoc u v₀) (Fin.snoc w w₀) ↔
      wlColoring L n u = wlColoring L n w := by
  induction n generalizing u w with
  | zero =>
    rw [bijPebbleWins_zero, ← tupleAtom_eq_iff_partialIsoOn_range_castSucc, wlColoring_zero,
      wlColoring_zero]
    rfl
  | succ n ih =>
    rw [bijPebbleWins_succ, ← tupleAtom_eq_iff_partialIsoOn_range_castSucc, Fin.forall_iff_castSucc]
    simp only [insert_last_range_castSucc, Fin.update_snoc_last, bijPebbleWins_univ_snoc_iff,
      exists_equiv_stepProfile_iff v₀ n u w, insert_castSucc_range_castSucc, ← Fin.snoc_update, ih]
    refine ⟨fun ⟨_, hlast, _⟩ => hlast, fun hcol => ?_⟩
    obtain ⟨_, hmset⟩ := wlColoring_succ_eq_iff.1 hcol
    obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hmset
    exact ⟨wlColoring_eq_of_le (Nat.zero_le _) hcol, hcol,
      fun i => ⟨f, fun c => (wlStepProfile_eq_iff.1 (hf c).symm).2 i⟩⟩

/-- Finite-round strategy form of `bijPebbleWins_range_castSucc_iff`. -/
theorem exists_strategy_range_castSucc_iff (n : ℕ) (u : Fin k → M) (w : Fin k → N)
    (v₀ : M) (w₀ : N) :
    (∃ σ : BijPebbleStrategy n (Set.range Fin.castSucc) (Fin.snoc u v₀) (Fin.snoc w w₀),
      σ.IsWinning L) ↔ wlColoring L n u = wlColoring L n w :=
  (bijPebbleWins_iff_exists_strategy).symm.trans (bijPebbleWins_range_castSucc_iff n u w v₀ w₀)

/-- Duplicator wins the infinite bijective `(k + 1)`-pebble game from `(Set.range Fin.castSucc,
Fin.snoc u v₀, Fin.snoc w w₀)` if and only if `u` and `w` receive the same `k`-WL color in every
round. -/
theorem bijPebbleWinsForever_range_castSucc_iff {u : Fin k → M} {w : Fin k → N}
    {v₀ : M} {w₀ : N} :
    BijPebbleWinsForever L (Set.range Fin.castSucc) (Fin.snoc u v₀) (Fin.snoc w w₀) ↔
      ∀ n, wlColoring L n u = wlColoring L n w :=
  bijPebbleWinsForever_iff_forall_bijPebbleWins.trans
    (forall_congr' fun n => bijPebbleWins_range_castSucc_iff n u w v₀ w₀)

/-- Positional-strategy form of `bijPebbleWinsForever_range_castSucc_iff`. -/
theorem exists_posStrategy_range_castSucc_iff {u : Fin k → M} {w : Fin k → N} {v₀ : M} {w₀ : N} :
    (∃ σ : BijPebblePosStrategy M N (k + 1),
      σ.IsWinningFrom L ⟨Set.range Fin.castSucc, Fin.snoc u v₀, Fin.snoc w w₀⟩) ↔
      ∀ n, wlColoring L n u = wlColoring L n w :=
  bijPebbleWinsForever_iff_exists_posStrategy.symm.trans bijPebbleWinsForever_range_castSucc_iff

/-- Bounded-rank tuple equivalence between `C^{k+1}` and `k`-WL over a finite relational
vocabulary. -/
theorem forall_realize_countingFormula_castSucc_le_iff [Finite (Σ l, L.Relations l)]
    {n : ℕ} {u : Fin k → M} {w : Fin k → N} {v₀ : M} {w₀ : N} :
    (∀ φ : CountingFormula L (k + 1), φ.quantifierRank ≤ n →
      ↑φ.freeVars ⊆ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) →
        (φ.Realize (Fin.snoc u v₀) ↔ φ.Realize (Fin.snoc w w₀))) ↔
      wlColoring L n u = wlColoring L n w := by
  rw [← bijPebbleWins_iff_forall_realize_iff, bijPebbleWins_range_castSucc_iff]

/-- Infinitary `C^{k+1}_{∞ω}` tuple equivalence and `k`-WL, with no vocabulary finiteness
assumption. -/
theorem forall_realize_infinitaryCountingFormula_castSucc_iff {u : Fin k → M} {w : Fin k → N}
    {v₀ : M} {w₀ : N} :
    (∀ φ : InfinitaryCountingFormula.{w'', u, v} L (k + 1),
      φ.freeVars ⊆ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) →
        (φ.Realize (Fin.snoc u v₀) ↔ φ.Realize (Fin.snoc w w₀))) ↔
      ∀ n, wlColoring L n u = wlColoring L n w := by
  rw [← bijPebbleWinsForever_iff_forall_infinitaryCountingFormula.{w''},
    bijPebbleWinsForever_range_castSucc_iff]

/-- **Main equivalence theorem (tuple form).** On finite structures over a finite relational
vocabulary, the following four conditions on `k`-tuples `u : Fin k → M` and `w : Fin k → N` are
equivalent:
1. `u` and `w` receive the same `k`-WL color in every round;
2. `u` and `w` receive the same `k`-WL color in round `|M| ^ k + |N| ^ k`;
3. Duplicator has a positional winning strategy in the infinite bijective `(k + 1)`-pebble game
   starting with the first `k` pebbles on `u` and `w`;
4. `u` and `w` satisfy the same `C^{k+1}` formulas in the first `k` variables. -/
theorem wlColoring_tfae [Finite (Σ l, L.Relations l)] {u : Fin k → M} {w : Fin k → N}
    {v₀ : M} {w₀ : N} :
    List.TFAE
      [ ∀ n, wlColoring L n u = wlColoring L n w,
        wlColoring L (Fintype.card M ^ k + Fintype.card N ^ k) u =
          wlColoring L (Fintype.card M ^ k + Fintype.card N ^ k) w,
        ∃ σ : BijPebblePosStrategy M N (k + 1),
          σ.IsWinningFrom L ⟨Set.range Fin.castSucc, Fin.snoc u v₀, Fin.snoc w w₀⟩,
        ∀ φ : CountingFormula L (k + 1),
          ↑φ.freeVars ⊆ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) →
            (φ.Realize (Fin.snoc u v₀) ↔ φ.Realize (Fin.snoc w w₀)) ] := by
  tfae_have 1 ↔ 2 := forall_wlColoring_eq_iff
  tfae_have 1 ↔ 3 := exists_posStrategy_range_castSucc_iff.symm
  tfae_have 1 ↔ 4 := by
    rw [← bijPebbleWinsForever_range_castSucc_iff (v₀ := v₀) (w₀ := w₀),
      bijPebbleWinsForever_iff_forall_realize_iff]
  tfae_finish

/-! ### Prefix placement and structure-level (`freeVars = ∅`) equivalence -/

private def prefixPebbles (k m : ℕ) : Set (Fin (k + 1)) :=
  {j : Fin (k + 1) | j.val < m}

private def extendPrefix {α : Type*} (k : ℕ) {m : ℕ} (t : Fin m → α) (a₀ : α) :
    Fin (k + 1) → α :=
  fun j => if hj : j.val < m then t ⟨j.val, hj⟩ else a₀

private def snocCongrEquiv {α β : Type*} {m : ℕ} (F : (Fin m → α) ≃ (Fin m → β))
    (g : (Fin m → α) → (α ≃ β)) : (Fin (m + 1) → α) ≃ (Fin (m + 1) → β) where
  toFun t := Fin.snoc (F (Fin.init t)) (g (Fin.init t) (t (Fin.last m)))
  invFun s := Fin.snoc (F.symm (Fin.init s)) ((g (F.symm (Fin.init s))).symm (s (Fin.last m)))
  left_inv t := by
    simp only [Fin.init_snoc, Fin.snoc_last, F.symm_apply_apply, Equiv.symm_apply_apply,
      Fin.snoc_init_self]
  right_inv s := by
    simp only [Fin.init_snoc, Fin.snoc_last, F.apply_symm_apply, Equiv.apply_symm_apply,
      Fin.snoc_init_self]

private theorem prefixPebbles_zero (k : ℕ) : prefixPebbles k 0 = ∅ := by
  ext j
  simp only [prefixPebbles, Set.mem_ofPred_eq, Nat.not_lt_zero, Set.mem_empty_iff_false]

private theorem prefixPebbles_self (k : ℕ) :
    prefixPebbles k k = Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := by
  ext j
  simp only [prefixPebbles, Set.mem_ofPred_eq, Set.mem_range]
  refine Fin.lastCases ?_ (fun i => iff_of_true i.isLt ⟨i, rfl⟩) j
  simp [Fin.castSucc_ne_last]

private theorem insert_prefixPebbles {k m : ℕ} (hm : m < k) :
    insert (⟨m, by omega⟩ : Fin (k + 1)) (prefixPebbles k m) = prefixPebbles k (m + 1) := by
  ext j
  simp only [Set.mem_insert_iff, prefixPebbles, Set.mem_ofPred_eq, Fin.ext_iff]
  omega

private theorem extendPrefix_self {α : Type*} {k : ℕ} (u : Fin k → α) (a₀ : α) :
    extendPrefix k u a₀ = Fin.snoc u a₀ := by
  ext j
  refine Fin.lastCases (by simp [extendPrefix]) (fun i => ?_) j
  simp only [extendPrefix, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, Fin.snoc_castSucc]

private theorem eqOn_update_extendPrefix {α : Type*} {k m : ℕ} (hm : m < k) (t : Fin m → α)
    (a₀ c : α) :
    Set.EqOn (Function.update (extendPrefix k t a₀) ⟨m, Nat.lt_succ_of_lt hm⟩ c)
      (extendPrefix k (Fin.snoc t c) a₀) (prefixPebbles k (m + 1)) := by
  intro j hj
  rcases eq_or_ne j.val m with hjm | hne
  · have hj' : j = ⟨m, Nat.lt_succ_of_lt hm⟩ := Fin.ext hjm
    simp [hj', extendPrefix, Fin.snoc]
  · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne
    have hne' : j ≠ ⟨m, Nat.lt_succ_of_lt hm⟩ := fun h => hne (congrArg Fin.val h)
    simp [hne', extendPrefix, hlt, Nat.lt_succ_of_lt hlt, Fin.snoc]

/-- If `M` and `N` have the same round-`n` `k`-WL histogram, then Duplicator wins the `n`-round
bijective `(k + 1)`-pebble game from `∅`. -/
theorem bijPebbleWins_empty_of_wlHistogram_eq {n : ℕ}
    (h : wlHistogram L M k n = wlHistogram L N k n) (a : Fin (k + 1) → M) (b : Fin (k + 1) → N) :
    BijPebbleWins L n ∅ a b := by
  let u₀ : Fin k → M := fun _ => a 0
  obtain ⟨w₀, hw₀⟩ := mem_wlHistogram.1 (h ▸ mem_wlHistogram.2 ⟨u₀, rfl⟩ :
    wlColoring L n u₀ ∈ wlHistogram L N k n)
  have hcast := (bijPebbleWins_range_castSucc_iff n u₀ w₀ (a 0) (b 0)).2 hw₀.symm
  exact bijPebbleWins_congr (Set.eqOn_empty _ _) (Set.eqOn_empty _ _)
    (hcast.of_subset (Set.empty_subset _))

/-- If Duplicator wins `n + k` rounds of the bijective `(k + 1)`-pebble game from `∅`, then `M`
and `N` have the same round-`n` `k`-WL histogram. -/
theorem wlHistogram_eq_of_bijPebbleWins_empty {n : ℕ} {a : Fin (k + 1) → M} {b : Fin (k + 1) → N}
    (h : BijPebbleWins L (n + k) ∅ a b) :
    wlHistogram L M k n = wlHistogram L N k n := by
  have hprefix (m : ℕ) (hm : m ≤ k) : ∃ F : (Fin m → M) ≃ (Fin m → N), ∀ t : Fin m → M,
      BijPebbleWins L (n + (k - m)) (prefixPebbles k m)
        (extendPrefix k t (a 0)) (extendPrefix k (F t) (b 0)) := by
    induction m with
    | zero =>
      refine ⟨Equiv.ofUnique _ _, fun _ => ?_⟩
      rw [Nat.sub_zero, prefixPebbles_zero]
      exact bijPebbleWins_congr (Set.eqOn_empty _ _) (Set.eqOn_empty _ _) h
    | succ m ih =>
      obtain ⟨F, hF⟩ := ih (Nat.le_of_succ_le hm)
      have hmove : ∀ t : Fin m → M, ∃ f : M ≃ N, ∀ c : M,
          BijPebbleWins L (n + (k - (m + 1))) (prefixPebbles k (m + 1))
            (extendPrefix k (Fin.snoc t c) (a 0))
            (extendPrefix k (Fin.snoc (F t) (f c)) (b 0)) := fun t => by
        obtain ⟨f, hf⟩ := ((show n + (k - m) = n + (k - (m + 1)) + 1 by omega) ▸ hF t).move
          ⟨m, by omega⟩
        exact ⟨f, fun c => bijPebbleWins_congr (eqOn_update_extendPrefix hm t (a 0) c)
          (eqOn_update_extendPrefix hm (F t) (b 0) (f c)) (insert_prefixPebbles hm ▸ hf c)⟩
      choose g hg using hmove
      exact ⟨snocCongrEquiv F g, fun t' => by
        simpa only [Fin.snoc_init_self, snocCongrEquiv, Equiv.coe_fn_mk] using
          hg (Fin.init t') (t' (Fin.last m))⟩
  obtain ⟨F, hF⟩ := hprefix k le_rfl
  rw [wlHistogram_eq, wlHistogram_eq]
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1
    ⟨F, fun u => ((bijPebbleWins_range_castSucc_iff n u (F u) (a 0) (b 0)).1 ?_).symm⟩
  simpa only [Nat.sub_self, Nat.add_zero, prefixPebbles_self, extendPrefix_self] using hF u

/-- With no pebbles placed, Duplicator wins the infinite bijective `(k + 1)`-pebble game on finite
`L`-structures iff their `k`-WL histograms agree in every round. -/
theorem bijPebbleWinsForever_empty_iff_wlHistogram_eq {a : Fin (k + 1) → M} {b : Fin (k + 1) → N} :
    BijPebbleWinsForever L ∅ a b ↔ ∀ n, wlHistogram L M k n = wlHistogram L N k n := by
  rw [bijPebbleWinsForever_iff_forall_bijPebbleWins]
  exact ⟨fun h n => wlHistogram_eq_of_bijPebbleWins_empty (h (n + k)),
    fun h n => bijPebbleWins_empty_of_wlHistogram_eq (h n) a b⟩

/-- Positional-strategy form of `bijPebbleWinsForever_empty_iff_wlHistogram_eq`. -/
theorem exists_posStrategy_empty_iff_wlHistogram_eq {a : Fin (k + 1) → M} {b : Fin (k + 1) → N} :
    (∃ σ : BijPebblePosStrategy M N (k + 1), σ.IsWinningFrom L ⟨∅, a, b⟩) ↔
      ∀ n, wlHistogram L M k n = wlHistogram L N k n :=
  bijPebbleWinsForever_iff_exists_posStrategy.symm.trans
    bijPebbleWinsForever_empty_iff_wlHistogram_eq

/-- **Dimension monotonicity of `k`-WL**: if two nonempty finite `L`-structures are `k`-WL
indistinguishable, then they are `d`-WL indistinguishable for every `d ≤ k`. -/
theorem wlHistogram_eq_of_le_dim [Nonempty M] [Nonempty N] {d : ℕ} (hdk : d ≤ k)
    (h : ∀ n, wlHistogram L M k n = wlHistogram L N k n) :
    ∀ n, wlHistogram L M d n = wlHistogram L N d n := by
  let a : Fin (k + 1) → M := fun _ => Classical.arbitrary M
  let b : Fin (k + 1) → N := fun _ => Classical.arbitrary N
  let a' : Fin (d + 1) → M := fun _ => Classical.arbitrary M
  let b' : Fin (d + 1) → N := fun _ => Classical.arbitrary N
  have hk : BijPebbleWinsForever L ∅ a b := bijPebbleWinsForever_empty_iff_wlHistogram_eq.2 h
  have hd : BijPebbleWinsForever L ∅ a' b' :=
    bijPebbleWinsForever_empty_of_le (Nat.succ_le_succ hdk) a' b' hk
  exact bijPebbleWinsForever_empty_iff_wlHistogram_eq.1 hd

/-- **Sentence equivalence with infinitary counting logic `C^{k+1}_{∞ω}`**: over any vocabulary
(even infinite), two nonempty finite `L`-structures satisfy the same `C^{k+1}_{∞ω}` sentences iff
their `k`-WL histograms agree in every round. -/
theorem forall_realize_infinitaryCountingFormula_empty_iff_wlHistogram_eq
    [Nonempty M] [Nonempty N] :
    (∀ φ : InfinitaryCountingFormula.{w'', u, v} L (k + 1),
      φ.freeVars = ∅ → ∀ (a : Fin (k + 1) → M) (b : Fin (k + 1) → N),
        (φ.Realize a ↔ φ.Realize b)) ↔
      ∀ n, wlHistogram L M k n = wlHistogram L N k n := by
  let a₀ : Fin (k + 1) → M := fun _ => Classical.arbitrary M
  let b₀ : Fin (k + 1) → N := fun _ => Classical.arbitrary N
  rw [← bijPebbleWinsForever_empty_iff_wlHistogram_eq (a := a₀) (b := b₀)]
  constructor
  · intro h
    exact bijPebbleWinsForever_iff_forall_infinitaryCountingFormula.{w''}.2 fun φ hS =>
      h φ (Set.subset_empty_iff.1 hS) a₀ b₀
  · intro h φ hφ a b
    have hwl := bijPebbleWinsForever_empty_iff_wlHistogram_eq.1 h
    have hab : BijPebbleWinsForever L ∅ a b :=
      bijPebbleWinsForever_empty_iff_wlHistogram_eq.2 hwl
    exact hab.realize_infinitaryCountingFormula_iff (by simp only [hφ, Set.Subset.rfl])

/-- **Main equivalence theorem (sentence / structure form).** For nonempty finite structures `M`
and `N` over a finite relational vocabulary, the following four conditions are equivalent:
1. `M` and `N` have the same `k`-WL histogram in every round;
2. `M` and `N` have the same `k`-WL histogram in round `|M| ^ k + |N| ^ k`;
3. Duplicator has a positional winning strategy in the infinite bijective `(k + 1)`-pebble game
   starting with no pebbles placed (`a`, `b` arbitrary);
4. `M` and `N` satisfy the same `C^{k+1}` sentences. -/
theorem wlHistogram_tfae [Finite (Σ l, L.Relations l)]
    (a₀ : Fin (k + 1) → M) (b₀ : Fin (k + 1) → N) :
    List.TFAE
      [ ∀ n, wlHistogram L M k n = wlHistogram L N k n,
        wlHistogram L M k (Fintype.card M ^ k + Fintype.card N ^ k) =
          wlHistogram L N k (Fintype.card M ^ k + Fintype.card N ^ k),
        ∃ σ : BijPebblePosStrategy M N (k + 1), σ.IsWinningFrom L ⟨∅, a₀, b₀⟩,
        ∀ φ : CountingFormula L (k + 1), φ.freeVars = ∅ →
          ∀ (a : Fin (k + 1) → M) (b : Fin (k + 1) → N), (φ.Realize a ↔ φ.Realize b) ] := by
  tfae_have 1 ↔ 2 := forall_wlHistogram_eq_iff
  tfae_have 1 ↔ 3 := exists_posStrategy_empty_iff_wlHistogram_eq.symm
  tfae_have 1 ↔ 4 := by
    rw [← bijPebbleWinsForever_empty_iff_wlHistogram_eq (a := a₀) (b := b₀)]
    constructor
    · intro h φ hφ a b
      have hab : BijPebbleWinsForever L ∅ a b :=
        bijPebbleWinsForever_empty_iff_wlHistogram_eq.2
          (bijPebbleWinsForever_empty_iff_wlHistogram_eq.1 h)
      exact hab.realize_iff (by simp only [hφ, Finset.coe_empty, Set.empty_subset])
    · intro h
      exact bijPebbleWinsForever_iff_forall_realize_iff.2 fun φ hS =>
        h φ (Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hS)) a₀ b₀
  tfae_finish

end GameAndLogicEquiv

/-! ### Completeness on small structures (`|M| ≤ k + 1`) and compatibility with `SimpleGraph` -/

section SmallStructuresAndGraphs

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- If `L` is relational and `|M| ≤ k`, then winning `|M|` rounds of the bijective `k`-pebble
game from `∅` yields a structure isomorphism `M ≃[L] N`. -/
theorem nonempty_equiv_of_bijPebbleWins_empty_of_card_le [L.IsRelational] [Fintype M] [Nonempty M]
    {k : ℕ} (hk : Fintype.card M ≤ k) {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWins L (Fintype.card M) ∅ a b) :
    Nonempty (M ≃[L] N) := by
  have hpos : 0 < Fintype.card M := Fintype.card_pos
  have hfN : Nonempty (M ≃ N) := by
    have h' : BijPebbleWins L ((Fintype.card M - 1) + 1) ∅ a b := by
      rwa [Nat.sub_add_cancel hpos]
    exact h'.nonempty_equiv ⟨0, by omega⟩
  let _ : Fintype N := Fintype.ofEquiv M hfN.some
  have hcard : Fintype.card M = Fintype.card N := Fintype.card_congr hfN.some
  let e : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
  have hplace : ∀ r : ℕ, r ≤ Fintype.card M →
      ∃ (a' : Fin k → M) (b' : Fin k → N),
        BijPebbleWins L (Fintype.card M - r) {j : Fin k | j.val < r} a' b' ∧
          ∀ (t : Fin (Fintype.card M)), t.val < r → a' ⟨t.val, by omega⟩ = e t := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨a, b, ?_, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
      have hemp : ({j : Fin k | j.val < 0} : Set (Fin k)) = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Nat.not_lt_zero, Set.mem_empty_iff_false]
      rw [Nat.sub_zero, hemp]
      exact h
    | succ r ih =>
      intro hr
      obtain ⟨a', b', hwin, ha'⟩ := ih (Nat.le_of_succ_le hr)
      have hwin' : BijPebbleWins L ((Fintype.card M - (r + 1)) + 1)
          {j : Fin k | j.val < r} a' b' := by
        have heq : Fintype.card M - r = (Fintype.card M - (r + 1)) + 1 := by omega
        rwa [← heq]
      let p : Fin k := ⟨r, by omega⟩
      obtain ⟨f, hf⟩ := hwin'.move p
      let c : M := e ⟨r, by omega⟩
      refine ⟨Function.update a' p c, Function.update b' p (f c), ?_, ?_⟩
      · have hins : insert p {j : Fin k | j.val < r} = {j : Fin k | j.val < r + 1} := by
          ext j
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Fin.ext_iff, p]
          omega
        exact hins ▸ hf c
      · intro t ht
        rcases eq_or_ne t.val r with htr | hne
        · have hp : (⟨t.val, by omega⟩ : Fin k) = p := Fin.ext htr
          have ht' : t = ⟨r, by omega⟩ := Fin.ext htr
          rw [hp, Function.update_self, ht']
        · have hp : (⟨t.val, by omega⟩ : Fin k) ≠ p := fun hEq => hne (congrArg Fin.val hEq)
          rw [Function.update_of_ne hp]
          exact ha' t (by omega)
  obtain ⟨a', b', hwin, ha'⟩ := hplace (Fintype.card M) le_rfl
  have hiso := hwin.partialIsoOn
  let g : M → N := fun x => b' ⟨(e.symm x).val, by omega⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hx := (hiso.eq_iff ⟨(e.symm x).val, by omega⟩ (e.symm x).isLt
      ⟨(e.symm y).val, by omega⟩ (e.symm y).isLt).2 hxy
    rw [ha' (e.symm x) (e.symm x).isLt, ha' (e.symm y) (e.symm y).isLt,
      e.apply_symm_apply, e.apply_symm_apply] at hx
    exact hx
  let gEquiv : M ≃ N :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, hcard⟩)
  refine ⟨{
    toEquiv := gEquiv
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun {l} R x => ?_
  }⟩
  let idx : Fin l → Fin k := fun t => ⟨(e.symm (x t)).val, by omega⟩
  have hax : a' ∘ idx = x := funext fun t => by
    change a' ⟨(e.symm (x t)).val, by omega⟩ = x t
    rw [ha' (e.symm (x t)) (e.symm (x t)).isLt, e.apply_symm_apply]
  have hbx : b' ∘ idx = gEquiv ∘ x := rfl
  have hrel := hiso.relMap_iff R idx fun t => (e.symm (x t)).isLt
  rw [hax, hbx] at hrel
  exact hrel.symm

/-- On finite nonempty relational structures of order `|M| ≤ k + 1`, agreement of the `k`-WL
histogram at round `|M|` already implies isomorphism `M ≃[L] N`. -/
theorem nonempty_equiv_of_wlHistogram_eq_of_card_le [L.IsRelational] [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] {k : ℕ} (hk : Fintype.card M ≤ k + 1)
    (h : wlHistogram L M k (Fintype.card M) = wlHistogram L N k (Fintype.card M)) :
    Nonempty (M ≃[L] N) :=
  nonempty_equiv_of_bijPebbleWins_empty_of_card_le hk
    (bijPebbleWins_empty_of_wlHistogram_eq h
      (fun _ => Classical.arbitrary M) (fun _ => Classical.arbitrary N))

/-- **Completeness of `k`-WL on small structures**: on finite nonempty relational structures with
`|M| ≤ k + 1`, isomorphism is equivalent to `k`-WL histogram indistinguishability. -/
theorem nonempty_equiv_iff_forall_wlHistogram_eq_of_card_le [L.IsRelational]
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] {k : ℕ} (hk : Fintype.card M ≤ k + 1) :
    Nonempty (M ≃[L] N) ↔ ∀ n, wlHistogram L M k n = wlHistogram L N k n :=
  ⟨fun ⟨e⟩ n => (equiv_wlHistogram_eq e k n).symm,
    fun h => nonempty_equiv_of_wlHistogram_eq_of_card_le hk (h (Fintype.card M))⟩

/-- **Exact compatibility with `SimpleGraph.wlColoring`**: on finite simple graphs viewed as
`Language.graph`-structures, the general `L`-structure `k`-WL coloring induces the exact same
round-by-round tuple equivalence as `SimpleGraph.wlColoring`. -/
theorem wlColoring_graph_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    ∀ {n : ℕ} {u : Fin k → V} {w : Fin k → W},
      (letI := G.structure; letI := H.structure
        wlColoring Language.graph n u = wlColoring Language.graph n w) ↔
        G.wlColoring n u = H.wlColoring n w
  | 0, u, w => by
    let := G.structure
    let := H.structure
    rw [wlColoring_zero_eq_iff, ← partialIsoOn_univ_iff, partialIsoOn_graph_univ_iff_tupleAtom,
      SimpleGraph.tupleAtom_eq_iff, SimpleGraph.wlColoring_zero_eq_iff]
  | n + 1, u, w => by
    let := G.structure
    let := H.structure
    rw [wlColoring_succ_eq_iff, SimpleGraph.wlColoring_succ_eq_iff,
      ← Equiv.exists_apply_eq_iff_map_univ_eq, ← Equiv.exists_apply_eq_iff_map_univ_eq,
      wlColoring_graph_eq_iff (n := n)]
    refine and_congr Iff.rfl (exists_congr fun f => forall_congr' fun c => ?_)
    rw [wlStepProfile_eq_iff, SimpleGraph.wlStepProfile_eq_iff,
      tupleAtom_eq_iff_partialIsoOn_univ, partialIsoOn_graph_univ_iff_tupleAtom]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [eq_comm, eq_comm (a := H.wlColoring n _)]
    exact wlColoring_graph_eq_iff (n := n)

/-- **Exact compatibility with `SimpleGraph.wlHistogram`**: on finite simple graphs viewed as
`Language.graph`-structures, the general `L`-structure `k`-WL histogram agrees in round `n` iff
`SimpleGraph.wlHistogram` agrees in round `n`. -/
theorem wlHistogram_graph_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k n : ℕ} :
    (letI := G.structure; letI := H.structure
      wlHistogram Language.graph V k n = wlHistogram Language.graph W k n) ↔
      G.wlHistogram k n = H.wlHistogram k n := by
  let := G.structure
  let := H.structure
  rw [wlHistogram_eq, wlHistogram_eq, SimpleGraph.wlHistogram_eq, SimpleGraph.wlHistogram_eq,
    ← Equiv.exists_apply_eq_iff_map_univ_eq, ← Equiv.exists_apply_eq_iff_map_univ_eq]
  refine exists_congr fun F => forall_congr' fun u => ?_
  rw [eq_comm, eq_comm (a := H.wlColoring n _)]
  exact wlColoring_graph_eq_iff

end SmallStructuresAndGraphs

/-! ### Concrete non-vacuity and separation examples -/

section Examples

/-! #### Ternary relational structures: `1`-WL / `C²` agrees forever, `2`-WL / `C³` separates -/

/-- A single ternary relation symbol. -/
inductive TernaryRel : ℕ → Type
  /-- The sole ternary relation symbol of `ternaryLang`. -/
  | tri : TernaryRel 3

/-- The purely relational language with one ternary relation symbol. -/
@[expose] def ternaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := TernaryRel

/-- The sole ternary relation symbol viewed as a relation symbol of `ternaryLang`. -/
@[expose] def ternaryTri : ternaryLang.Relations 3 :=
  TernaryRel.tri

instance : ternaryLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

instance : Finite (Σ l, ternaryLang.Relations l) :=
  Finite.of_surjective
    (fun _ : Unit => (⟨3, TernaryRel.tri⟩ : Σ l, ternaryLang.Relations l))
    (fun ⟨_, r⟩ => by cases r; exact ⟨(), rfl⟩)

/-- Domain wrapper for the cyclic ternary structure on `Fin 3`, where `R(a, b, c)` holds iff
`b = a + 1` and `c = a + 2`. -/
structure CyclicTriple where
  /-- The underlying element of `Fin 3`. -/
  val : Fin 3
deriving DecidableEq, Fintype

/-- Domain wrapper for the all-distinct ternary structure on `Fin 3`, where `R(a, b, c)` holds
iff `a`, `b`, and `c` are pairwise distinct. -/
structure DistinctTriple where
  /-- The underlying element of `Fin 3`. -/
  val : Fin 3
deriving DecidableEq, Fintype

instance : Nonempty CyclicTriple := ⟨⟨0⟩⟩
instance : Nonempty DistinctTriple := ⟨⟨0⟩⟩

instance : ternaryLang.Structure CyclicTriple where
  funMap f := isEmptyElim f
  RelMap {l} R x :=
    match l, R with
    | 3, TernaryRel.tri => (x 1).val = (x 0).val + 1 ∧ (x 2).val = (x 0).val + 2

instance : ternaryLang.Structure DistinctTriple where
  funMap f := isEmptyElim f
  RelMap {l} R x :=
    match l, R with
    | 3, TernaryRel.tri =>
      (x 0).val ≠ (x 1).val ∧ (x 0).val ≠ (x 2).val ∧ (x 1).val ≠ (x 2).val

private theorem fin3_to_fin2_collision (f : Fin 3 → Fin 2) :
    f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have hv : (f 0).val = (f 1).val ∨ (f 0).val = (f 2).val ∨ (f 1).val = (f 2).val := by omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem fin3_ne_add_one (x : Fin 3) : x ≠ x + 1 := by
  fin_cases x <;> decide

private theorem fin3_ne_add_two (x : Fin 3) : x ≠ x + 2 := by
  fin_cases x <;> decide

private theorem fin3_add_one_ne_add_two (x : Fin 3) : x + 1 ≠ x + 2 := by
  fin_cases x <;> decide

/-- Duplicator wins the infinite bijective `2`-pebble game between `CyclicTriple` and
`DistinctTriple`, because no ternary tuple using at most two pebbles has three distinct entries. -/
theorem bijPebbleWinsForever_ternary_two (a : Fin 2 → CyclicTriple)
    (b : Fin 2 → DistinctTriple) :
    BijPebbleWinsForever ternaryLang ∅ a b := by
  let I : Set (Fin 2) → (Fin 2 → CyclicTriple) → (Fin 2 → DistinctTriple) → Prop :=
    fun S x y => ∀ i ∈ S, ∀ j ∈ S, x i = x j ↔ y i = y j
  refine IsBijPebbleBackAndForth.bijPebbleWinsForever (I := I) ⟨?_, ?_⟩
    (fun _ hi => absurd hi (Set.notMem_empty _))
  · intro S x y hxy
    refine ⟨hxy, fun {l} R f _ => ?_⟩
    cases R
    refine iff_of_false ?_ ?_
    · rintro ⟨h1, h2⟩
      rcases fin3_to_fin2_collision f with h01 | h02 | h12
      · have hval : (x (f 1)).val = (x (f 0)).val := congrArg (fun p => (x p).val) h01.symm
        exact fin3_ne_add_one (x (f 0)).val (hval.symm.trans h1)
      · have hval : (x (f 2)).val = (x (f 0)).val := congrArg (fun p => (x p).val) h02.symm
        exact fin3_ne_add_two (x (f 0)).val (hval.symm.trans h2)
      · have hval : (x (f 2)).val = (x (f 1)).val := congrArg (fun p => (x p).val) h12.symm
        exact fin3_add_one_ne_add_two (x (f 0)).val ((h1.symm.trans hval.symm).trans h2)
    · rintro ⟨h01, h02, h12⟩
      rcases fin3_to_fin2_collision f with heq | heq | heq
      · exact h01 (congrArg (fun p => (y p).val) heq)
      · exact h02 (congrArg (fun p => (y p).val) heq)
      · exact h12 (congrArg (fun p => (y p).val) heq)
  · intro S x y _ i
    let δ : Fin 3 := (y (i + 1)).val - (x (i + 1)).val
    let f : CyclicTriple ≃ DistinctTriple :=
      { toFun := fun c => ⟨c.val + δ⟩
        invFun := fun d => ⟨d.val - δ⟩
        left_inv := fun ⟨v⟩ => by simp only [add_sub_cancel_right]
        right_inv := fun ⟨v⟩ => by simp only [sub_add_cancel] }
    have hfi : f (x (i + 1)) = y (i + 1) := by
      cases hy : y (i + 1) with
      | mk w =>
        change DistinctTriple.mk ((x (i + 1)).val + ((y (i + 1)).val - (x (i + 1)).val)) = ⟨w⟩
        rw [hy]
        simp only [add_sub_cancel]
    refine ⟨f, fun c r hr q hq => ?_⟩
    have hcase : ∀ p : Fin 2, p = i ∨ p = i + 1 := by
      intro p; fin_cases i <;> fin_cases p <;> decide
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    rcases hcase r with rfl | rfl <;> rcases hcase q with rfl | rfl
    · exact iff_of_true rfl rfl
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hne,
        Function.update_of_ne hne, ← hfi]
      exact f.injective.eq_iff.symm
    · rw [Function.update_self, Function.update_self, Function.update_of_ne hne,
        Function.update_of_ne hne, ← hfi]
      exact f.injective.eq_iff.symm
    · exact iff_of_true rfl rfl

/-- `CyclicTriple` and `DistinctTriple` have identical `1`-WL histograms in every round. -/
theorem ternary_wlHistogram_one_eq (n : ℕ) :
    wlHistogram ternaryLang CyclicTriple 1 n = wlHistogram ternaryLang DistinctTriple 1 n :=
  bijPebbleWinsForever_empty_iff_wlHistogram_eq.1
    (bijPebbleWinsForever_ternary_two (fun _ => ⟨0⟩) (fun _ => ⟨0⟩)) n

/-- Round `1` of `2`-WL separates `CyclicTriple` from `DistinctTriple`: the pair `![⟨0⟩, ⟨1⟩]` in
`CyclicTriple` has a third element `⟨2⟩` with `R(0, 1, 2)` and `¬R(1, 0, 2)`, whereas `R` is
symmetric on the first two coordinates in `DistinctTriple`. -/
theorem ternary_wlHistogram_two_one_ne :
    wlHistogram ternaryLang CyclicTriple 2 1 ≠ wlHistogram ternaryLang DistinctTriple 2 1 := by
  intro h
  have hmem : wlColoring ternaryLang 1 (![⟨0⟩, ⟨1⟩] : Fin 2 → CyclicTriple) ∈
      wlHistogram ternaryLang DistinctTriple 2 1 := by
    rw [← h, mem_wlHistogram]
    exact ⟨![⟨0⟩, ⟨1⟩], rfl⟩
  obtain ⟨w, hw⟩ := mem_wlHistogram.1 hmem
  obtain ⟨_, hmset⟩ := wlColoring_succ_eq_iff.1 hw
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hmset
  have hatom := (tupleAtom_eq_iff ternaryLang).1
    (wlStepProfile_eq_iff.1 (hf (f.symm ⟨2⟩))).1
  rw [Equiv.apply_symm_apply] at hatom
  have hrel012 : RelMap ternaryTri (Fin.snoc w (f.symm ⟨2⟩) ∘ ![0, 1, 2]) := by
    have hiff := hatom.2 ternaryTri ![0, 1, 2]
    refine hiff.1 ?_
    change ((1 : Fin 3) = 0 + 1 ∧ (2 : Fin 3) = 0 + 2)
    decide
  have hrel102 : RelMap ternaryTri (Fin.snoc w (f.symm ⟨2⟩) ∘ ![1, 0, 2]) := by
    obtain ⟨h01, h02, h12⟩ := hrel012
    exact ⟨h01.symm, h12, h02⟩
  have hcyc102 : RelMap ternaryTri
      (Fin.snoc (![⟨0⟩, ⟨1⟩] : Fin 2 → CyclicTriple) ⟨2⟩ ∘ ![1, 0, 2]) :=
    (hatom.2 ternaryTri ![1, 0, 2]).2 hrel102
  have hbad : (0 : Fin 3) = 1 + 1 := hcyc102.1
  revert hbad
  decide

/-- Purely combinatorial non-isomorphism of `CyclicTriple` and `DistinctTriple` deduced from
`2`-WL at round `1`. -/
theorem ternary_isEmpty_equiv : IsEmpty (CyclicTriple ≃[ternaryLang] DistinctTriple) :=
  isEmpty_equiv_of_wlHistogram_ne ternary_wlHistogram_two_one_ne

/-- A `C³` sentence expressing that `R` is not symmetric in its first two arguments:
`∃ x₀ ∃ x₁ ∃ x₂ (R(x₀, x₁, x₂) ∧ ¬R(x₁, x₀, x₂))`. -/
def asymmetricTripleSentence : CountingFormula ternaryLang 3 :=
  .ex 0 (.ex 1 (.ex 2 (.rel ternaryTri ![0, 1, 2] ⊓ (GenFormula.rel ternaryTri ![1, 0, 2]).not)))

theorem freeVars_asymmetricTripleSentence : asymmetricTripleSentence.freeVars = ∅ := by
  ext j
  fin_cases j <;> simp [asymmetricTripleSentence]

/-- Explicit `C³` separation of `CyclicTriple` and `DistinctTriple`, matching
`ternary_wlHistogram_two_one_ne`. -/
theorem ternary_c3_separates (a : Fin 3 → CyclicTriple) (b : Fin 3 → DistinctTriple) :
    asymmetricTripleSentence.Realize a ∧ ¬asymmetricTripleSentence.Realize b := by
  constructor
  · simp only [asymmetricTripleSentence, GenFormula.realize_ex, GenFormula.realize_inf,
      GenFormula.realize_not, GenFormula.realize_rel]
    refine ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ?_, ?_⟩
    · change (1 : Fin 3) = 0 + 1 ∧ (2 : Fin 3) = 0 + 2
      decide
    · intro h
      have h0 : (0 : Fin 3) = 1 + 1 := h.1
      revert h0
      decide
  · simp only [asymmetricTripleSentence, GenFormula.realize_ex, GenFormula.realize_inf,
      GenFormula.realize_not, GenFormula.realize_rel, not_exists, not_and, not_not]
    intro x y z hxyz
    obtain ⟨hxy, hxz, hyz⟩ := hxyz
    exact ⟨hxy.symm, hyz, hxz⟩

/-! #### Strict refinement step before stabilization on `P₄` -/

/-- On the path graph `P₄`, round `0` of `1`-WL does not distinguish endpoint `0` from interior
vertex `1`, while round `1` separates them, witnessing a strict partition refinement step
`ker (wlColoring 1) < ker (wlColoring 0)`. -/
theorem pathGraph_four_strict_refinement_step :
    letI := (SimpleGraph.pathGraph 4).structure
    Setoid.ker (wlColoring Language.graph (M := Fin 4) (k := 1) 1) <
      Setoid.ker (wlColoring Language.graph (M := Fin 4) (k := 1) 0) := by
  let := (SimpleGraph.pathGraph 4).structure
  refine lt_of_le_of_ne (ker_wlColoring_succ_le 0) fun heq => ?_
  have h0 : wlColoring Language.graph (M := Fin 4) 0 (![0] : Fin 1 → Fin 4) =
      wlColoring Language.graph (M := Fin 4) 0 (![1] : Fin 1 → Fin 4) := by
    rw [wlColoring_graph_eq_iff, SimpleGraph.wlColoring_zero_eq_iff]
    intro i j
    fin_cases i; fin_cases j
    exact ⟨iff_of_true rfl rfl,
      iff_of_false (SimpleGraph.pathGraph 4).irrefl (SimpleGraph.pathGraph 4).irrefl⟩
  have h1 : wlColoring Language.graph (M := Fin 4) 1 (![0] : Fin 1 → Fin 4) =
      wlColoring Language.graph (M := Fin 4) 1 (![1] : Fin 1 → Fin 4) := heq.ge h0
  rw [wlColoring_graph_eq_iff, SimpleGraph.wlColoring_succ_eq_iff] at h1
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 h1.2
  have hadj : ∀ z : Fin 4, (SimpleGraph.pathGraph 4).Adj 1 z →
      (SimpleGraph.pathGraph 4).Adj 0 (f.symm z) := by
    intro z hz
    have hatom := SimpleGraph.tupleAtom_eq_iff.1
      (SimpleGraph.wlStepProfile_eq_iff.1 (hf (f.symm z))).1
    rw [Equiv.apply_symm_apply] at hatom
    have h0z := (hatom (0 : Fin 1).castSucc (Fin.last 1)).2
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero] at h0z
    exact h0z.1 hz
  have hdeg2 : ∃ y₁ y₂ : Fin 4, y₁ ≠ y₂ ∧
      (SimpleGraph.pathGraph 4).Adj 0 y₁ ∧ (SimpleGraph.pathGraph 4).Adj 0 y₂ :=
    ⟨f.symm 0, f.symm 2, f.symm.injective.ne (by decide), hadj 0 (by decide), hadj 2 (by decide)⟩
  revert hdeg2
  decide

/-! #### Incompleteness of `k`-WL for every dimension `k` -/

/-- **Incompleteness of `k`-WL and `C^{k+1}` on finite structures**: for every dimension `k : ℕ`,
there exist a finite nonempty domain `V` and two non-isomorphic `Language.graph`-structures on `V`
whose `k`-WL histograms agree in every round, on which Duplicator has a positional winning strategy
in the infinite bijective `(k + 1)`-pebble game, and which satisfy the same `C^{k+1}` sentences. -/
theorem exists_nonisomorphic_wlHistogram_eq (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (s₁ s₂ : Language.graph.Structure V),
      @IsEmpty (@Language.Equiv Language.graph V V s₁ s₂) ∧
        (∀ n, @wlHistogram Language.graph V s₁ _ k n = @wlHistogram Language.graph V s₂ _ k n) ∧
        (∀ a b : Fin (k + 1) → V,
          ∃ σ : BijPebblePosStrategy V V (k + 1),
            @BijPebblePosStrategy.IsWinningFrom V V (k + 1) Language.graph s₁ s₂ σ ⟨∅, a, b⟩) ∧
        ∀ φ : CountingFormula Language.graph (k + 1), φ.freeVars = ∅ →
          ∀ a b : Fin (k + 1) → V,
            (@GenFormula.Realize CountingQuant Language.graph (k + 1) V s₁ _ φ a ↔
              @GenFormula.Realize CountingQuant Language.graph (k + 1) V s₂ _ φ b) := by
  obtain ⟨V, _, _, G, H, hne, hwl, hc⟩ := Cslib.Logic.FO.exists_nonisomorphic_wlHistogram_eq k
  refine ⟨V, inferInstance, inferInstance, G.structure, H.structure, ?_, ?_, ?_, hc⟩
  · exact ⟨fun e => hne.false (SimpleGraph.Iso.ofLanguageEquiv e)⟩
  · intro n
    exact (@wlHistogram_graph_eq_iff V V _ _ G H k n).2 (hwl n)
  · intro a b
    exact (@exists_posStrategy_empty_iff_wlHistogram_eq Language.graph V V
      G.structure H.structure _ _ k a b).2 fun n =>
      (@wlHistogram_graph_eq_iff V V _ _ G H k n).2 (hwl n)

end Examples

end Cslib.Logic.FiniteModelTheory
