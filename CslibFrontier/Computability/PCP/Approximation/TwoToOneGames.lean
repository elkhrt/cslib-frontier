module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Encoded.AddTrivial
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $d$-to-$1$ Games, $2$-to-$2$ Games, and Reductions to Unique Games

This module defines the $d$-to-$1$ Games, strong vertex-deletion $2$-to-$1$ Games, $2$-to-$2$ Games,
Max-Cut-Gain, and $(k, \varepsilon)$-almost colorability promise gap problems on top of
`Cslib.PCP.Encoded.Graph` and `Cslib.Complexity.PromiseProblem`, and establishes exact
polynomial-time gap reductions strictly under standard Lean axioms:

1. **2-to-1 to 2-to-2 reduction** (`polyTimeReducible_GapTwoToOne_GapTwoToTwo`): splitting left
   and right vertices into even and odd indices and pairing every right label with a canonical
   2-to-1 projection preserves `unsatVal` identically.
2. **2-to-2 to Unique Games reduction** (`polyTimeReducible_GapTwoToTwo_GapUniqueGames`):
   decomposing each 2-to-2 constraint into two complementary bijections across two disjoint copies
   of the vertex set and padding with self-loop identity constraints yields a polynomial-time
   reduction from `GapTwoToTwoGames (Fin (2 * k)) (Fin k) (1 - ε) s` to
   `GapUniqueGames (Fin (2 * k)) (1 / 2) (s + 2 * ε)`.
3. **Almost-colorability independence bound** (`exists_indepSet_of_isAlmostColorable`): any
   `(k, ε)`-almost colorable graph has an independent set of size at least
   `((1 - ε) / k) * |V(G)|`.

## Main definitions

* `CslibFrontier.Complexity.IsDToOne`, `CslibFrontier.Complexity.IsDToOneGame`,
  `CslibFrontier.Complexity.GapDToOneGames`, `CslibFrontier.Complexity.GapTwoToOneGames`:
  $d$-to-$1$ and $2$-to-$1$ projection games.
* `CslibFrontier.Complexity.HasStrongSatisfaction`,
  `CslibFrontier.Complexity.GapTwoToOneGamesStrong`:
  2-to-1 games with vertex-deletion completeness.
* `CslibFrontier.Complexity.DToOneGamesConjecture`: the $d$-to-$1$ Games Conjecture.
* `CslibFrontier.Complexity.twoToTwoEval`, `CslibFrontier.Complexity.IsTwoToTwo`,
  `CslibFrontier.Complexity.IsTwoToTwoGame`, `CslibFrontier.Complexity.GapTwoToTwoGames`:
  2-to-2 games.
* `CslibFrontier.Complexity.maxCutFraction`, `CslibFrontier.Complexity.GapMaxCutGain`:
  unweighted Max-Cut-Gain gap problem.
* `CslibFrontier.Complexity.IsAlmostColorable`,
  `CslibFrontier.Complexity.GapAlmostColorableIndepSet`:
  $(k, \varepsilon)$-almost colorability versus bounded independence number.

## Main results

* `CslibFrontier.Complexity.isDToOne_one_iff_bijective`: $1$-to-$1$ maps are precisely bijections.
* `CslibFrontier.Complexity.one_sub_unsatVal_ge_of_hasStrongSatisfaction`: strong vertex-deletion
  completeness implies standard game-value completeness.
* `CslibFrontier.Complexity.polyTimeReducible_GapTwoToOne_GapTwoToTwo`: exact polynomial-time
  reduction from `GapTwoToOneGames` to `GapTwoToTwoGames`.
* `CslibFrontier.Complexity.polyTimeReducible_GapTwoToTwo_GapUniqueGames`: polynomial-time
  reduction from `GapTwoToTwoGames` to `1/2`-complete `GapUniqueGames`.
* `CslibFrontier.Complexity.exists_indepSet_of_isAlmostColorable`: lower bound on the
  independence number of an almost-colorable graph.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

section DToOneGames

/-- A map `π : β → γ` is **$d$-to-$1$** when every fiber `π ⁻¹' {b}` has cardinality exactly `d`. -/
@[expose] def IsDToOne (d : ℕ) {β γ : Type*} (π : β → γ) : Prop :=
  ∀ b : γ, Nat.card {a : β // π a = b} = d

/-- Characterization of `IsDToOne`. -/
theorem isDToOne_iff {d : ℕ} {β γ : Type*} {π : β → γ} :
    IsDToOne d π ↔ ∀ b : γ, Nat.card {a : β // π a = b} = d :=
  Iff.rfl

/-- A map `π : β → γ` is `1`-to-`1` iff it is bijective. -/
theorem isDToOne_one_iff_bijective {β γ : Type*} {π : β → γ} :
    IsDToOne 1 π ↔ Function.Bijective π := by
  classical
  rw [isDToOne_iff]
  constructor
  · intro h
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun b ↦ ?_⟩
    · have hfin : Finite {a : β // π a = π a₂} :=
        Nat.finite_of_card_ne_zero (by rw [h (π a₂)]; exact one_ne_zero)
      let : Fintype {a : β // π a = π a₂} := Fintype.ofFinite _
      have hcard : Fintype.card {a : β // π a = π a₂} = 1 := by
        rw [← Nat.card_eq_fintype_card]; exact h (π a₂)
      have hsub : Subsingleton {a : β // π a = π a₂} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨a₁, ha⟩ ⟨a₂, rfl⟩)
    · have hfin : Finite {a : β // π a = b} :=
        Nat.finite_of_card_ne_zero (by rw [h b]; exact one_ne_zero)
      let : Fintype {a : β // π a = b} := Fintype.ofFinite _
      have hcard : 0 < Fintype.card {a : β // π a = b} := by
        rw [← Nat.card_eq_fintype_card, h b]; exact Nat.zero_lt_one
      obtain ⟨a, ha⟩ := Fintype.card_pos_iff.mp hcard
      exact ⟨a, ha⟩
  · intro h b
    obtain ⟨a, rfl⟩ := h.2 b
    have : Unique {x : β // π x = π a} :=
      { default := ⟨a, rfl⟩
        uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (h.1 hx) }
    exact Nat.card_unique

/-- If `π : β → γ` is `d`-to-`1`, then `|β| = d * |γ|`. -/
theorem card_eq_mul_of_isDToOne {d : ℕ} {β γ : Type*} [Fintype β] [Fintype γ] {π : β → γ}
    (hπ : IsDToOne d π) : Fintype.card β = d * Fintype.card γ := by
  classical
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv π)
  rw [Fintype.card_sigma] at he
  have hfib (b : γ) : Fintype.card {a : β // π a = b} = d := by
    rw [← Nat.card_eq_fintype_card]; exact hπ b
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at he
  exact he.symm

/-- A constraint graph `g : Graph (β → γ)` is a **$d$-to-$1$ game** when every edge carries a
`d`-to-`1` projection. -/
@[expose] def IsDToOneGame (d : ℕ) {β γ : Type} (g : Graph (β → γ)) : Prop :=
  ∀ e ∈ g.edges, IsDToOne d e.constraint

/-- The gap problem of **$d$-to-$1$ Games** with left labels `β`, right labels `γ`, completeness
`c`, and soundness `s`. -/
@[expose] noncomputable def GapDToOneGames (d : ℕ) (β γ : Type) [DecidableEq γ]
    (c s : ℝ) : PromiseProblem (Graph (β → γ)) :=
  (GapLabelCover β γ c s).restrict {g | IsDToOneGame d g}

/-- The gap problem of **$2$-to-$1$ Games**. -/
noncomputable abbrev GapTwoToOneGames (β γ : Type) [DecidableEq γ]
    (c s : ℝ) : PromiseProblem (Graph (β → γ)) :=
  GapDToOneGames 2 β γ c s

/-- **Vertex-deletion completeness**: there exist an assignment `σ` and retained left/right vertex
sets `keepL, keepR` covering at least a `c` fraction of edges such that every edge whose endpoints
both lie in `keepL` and `keepR` is satisfied by `σ` (and `c ≤ 1` when `g.edges = []`). -/
@[expose] def HasStrongSatisfaction {β γ : Type} [DecidableEq γ]
    (g : Graph (β → γ)) (c : ℝ) : Prop :=
  ∃ (σ : ℕ → β × γ) (keepL keepR : Set ℕ),
    (∀ i : Fin g.edges.length,
      (g.edges.get i).src ∈ keepL → (g.edges.get i).dst ∈ keepR →
        (g.toGraph projectionEval).Satisfies σ i) ∧
    (g.edges = [] → c ≤ 1) ∧
    (g.edges ≠ [] →
      c * (g.edges.length : ℝ) ≤
        (Nat.card {i : Fin g.edges.length //
          (g.edges.get i).src ∈ keepL ∧ (g.edges.get i).dst ∈ keepR} : ℝ))

/-- Strong vertex-deletion satisfaction at threshold `c` implies ordinary satisfaction at
threshold `c`. -/
theorem one_sub_unsatVal_ge_of_hasStrongSatisfaction {β γ : Type} [DecidableEq γ]
    {g : Graph (β → γ)} {c : ℝ} (h : HasStrongSatisfaction g c) :
    c ≤ 1 - (g.toGraph projectionEval).unsatVal := by
  classical
  obtain ⟨σ, keepL, keepR, hsat, hnil, hne⟩ := h
  rcases eq_or_ne g.edges [] with h0 | hne0
  · have : IsEmpty (Fin g.edges.length) := by
      rw [h0, List.length_nil]; exact Fin.isEmpty
    rw [ConstraintGraph.unsatVal_of_isEmpty, sub_zero]
    exact hnil h0
  · have hlen_pos : (0 : ℝ) < g.edges.length :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne0)
    let kept : Finset (Fin g.edges.length) :=
      Finset.univ.filter fun i : Fin g.edges.length ↦
        (g.edges.get i).src ∈ keepL ∧ (g.edges.get i).dst ∈ keepR
    have hkept_card : Nat.card {i : Fin g.edges.length //
        (g.edges.get i).src ∈ keepL ∧ (g.edges.get i).dst ∈ keepR} = kept.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hkept_le : kept.card + ((g.toGraph projectionEval).unsatEdges σ).card ≤
        g.edges.length := by
      have hdisj : Disjoint kept ((g.toGraph projectionEval).unsatEdges σ) := by
        rw [Finset.disjoint_left]
        intro i hi hunsat
        have hk := (Finset.mem_filter.mp hi).2
        exact (ConstraintGraph.mem_unsatEdges.mp hunsat) (hsat i hk.1 hk.2)
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin g.edges.length)
    have hfrac : (g.toGraph projectionEval).unsatFrac σ ≤ 1 - c := by
      rw [ConstraintGraph.unsatFrac, Fintype.card_fin, div_le_iff₀ hlen_pos]
      have hcast : (kept.card : ℝ) +
          (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) ≤ g.edges.length := by
        exact_mod_cast hkept_le
      have hge := hne hne0
      rw [hkept_card] at hge
      linarith
    linarith [(g.toGraph projectionEval).unsatVal_le σ]

/-- The **strong $2$-to-$1$ Games** gap problem, whose YES-instances satisfy vertex-deletion
completeness `HasStrongSatisfaction g c` and whose NO-instances have value at most `s`. -/
@[expose] noncomputable def GapTwoToOneGamesStrong (β γ : Type) [DecidableEq γ]
    (c s : ℝ) : PromiseProblem (Graph (β → γ)) where
  yes := {g | IsDToOneGame 2 g ∧ HasStrongSatisfaction g c}
  no := {g | IsDToOneGame 2 g ∧ 1 - (g.toGraph projectionEval).unsatVal ≤ s ∧ s < c}
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hy⟩ ⟨_, hn, hsc⟩ ↦ by
    have := one_sub_unsatVal_ge_of_hasStrongSatisfaction hy
    linarith

/-- Any strong `2`-to-`1` YES-instance is also an ordinary `GapTwoToOneGames` YES-instance,
and the NO-instances coincide. -/
theorem gapTwoToOneGamesStrong_subset {β γ : Type} [DecidableEq γ] {c s : ℝ} :
    (GapTwoToOneGamesStrong β γ c s).yes ⊆ (GapTwoToOneGames β γ c s).yes ∧
      (GapTwoToOneGamesStrong β γ c s).no ⊆ (GapTwoToOneGames β γ c s).no := by
  refine ⟨fun g ⟨hd, hs⟩ ↦ ?_, fun g ⟨hd, hn, hsc⟩ ↦ ?_⟩
  · exact ⟨one_sub_unsatVal_ge_of_hasStrongSatisfaction hs, hd⟩
  · exact ⟨⟨hn, hsc⟩, hd⟩

/-- **The $d$-to-$1$ Games Conjecture**: for every integer `d ≥ 2` and every
`δ ∈ (0, 1)`, there exists an alphabet size `r ≥ 1` such that
`GapDToOneGames d (Fin (d * r)) (Fin r) 1 δ` is NP-hard. -/
@[expose] def DToOneGamesConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ r : ℕ, 0 < r ∧
      PromiseProblem.NPHard
        (Graph.encoding (encPi (encFinEnum (Fin r))))
        (GapDToOneGames d (Fin (d * r)) (Fin r) 1 δ)

/-- Characterization of `DToOneGamesConjecture`. -/
theorem dToOneGamesConjecture_iff :
    DToOneGamesConjecture ↔
      ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ r : ℕ, 0 < r ∧
          PromiseProblem.NPHard
            (Graph.encoding (encPi (encFinEnum (Fin r))))
            (GapDToOneGames d (Fin (d * r)) (Fin r) 1 δ) :=
  Iff.rfl

end DToOneGames

section TwoToTwoGames

/-- Constraint evaluator for a **$2$-to-$2$ constraint** represented as a pair of $2$-to-$1$
projections `(π₁, π₂) : (Σ → γ) × (Σ → γ)`: accepted iff `π₁ a = π₂ b`. -/
@[expose] def twoToTwoEval {α γ : Type} [DecidableEq γ]
    (π : (α → γ) × (α → γ)) (a b : α) : Bool :=
  decide (π.1 a = π.2 b)

/-- A pair `(π₁, π₂) : (α → γ) × (α → γ)` is a **$2$-to-$2$ constraint** when both `π₁` and `π₂`
are $2$-to-$1$ maps (equivalently, partitioning `α` into `|γ|` pairs `A_i = π₁⁻¹(i)` and
`B_i = π₂⁻¹(i)` with accepted relation `⋃ i, A_i × B_i`). -/
@[expose] def IsTwoToTwo {α γ : Type} (π : (α → γ) × (α → γ)) : Prop :=
  IsDToOne 2 π.1 ∧ IsDToOne 2 π.2

/-- A constraint graph `g : Graph ((α → γ) × (α → γ))` is a **$2$-to-$2$ game** when every edge
carries a $2$-to-$2$ constraint. -/
@[expose] def IsTwoToTwoGame {α γ : Type} (g : Graph ((α → γ) × (α → γ))) : Prop :=
  ∀ e ∈ g.edges, IsTwoToTwo e.constraint

/-- The gap problem of **$2$-to-$2$ Games** with alphabet `α`, quotient index `γ`
(`|α| = 2 |γ|`), completeness `c`, and soundness `s`. -/
@[expose] noncomputable def GapTwoToTwoGames (α γ : Type) [DecidableEq γ]
    (c s : ℝ) : PromiseProblem (Graph ((α → γ) × (α → γ))) :=
  (PromiseProblem.gapMax (fun g ↦ 1 - (g.toGraph twoToTwoEval).unsatVal) (fun _ ↦ c)
    (fun _ ↦ s)).restrict {g | IsTwoToTwoGame g}

/-- Canonical `2`-to-`1` projection `Fin (2 * k) → Fin k` sending `2i` and `2i + 1` to `i`. -/
@[expose] def divTwoProj (k : ℕ) (a : Fin (2 * k)) : Fin k :=
  ⟨a.1 / 2, by omega⟩

/-- `divTwoProj k` is a `2`-to-`1` map. -/
theorem isDToOne_divTwoProj (k : ℕ) : IsDToOne 2 (divTwoProj k) := by
  intro b
  let e : {a : Fin (2 * k) // divTwoProj k a = b} ≃ Bool :=
    { toFun := fun ⟨a, _⟩ ↦ decide (a.1 % 2 = 1)
      invFun := fun bit ↦
        ⟨⟨2 * b.1 + if bit then 1 else 0, by cases bit <;> dsimp <;> omega⟩,
         Fin.ext (by cases bit <;> dsimp [divTwoProj] <;> omega)⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        have hdiv : a.1 / 2 = b.1 := congrArg Fin.val ha
        apply Subtype.ext; apply Fin.ext
        by_cases hodd : a.1 % 2 = 1
        · simp [hodd]; omega
        · simp [hodd]; omega
      right_inv := fun bit ↦ by
        cases bit <;> simp [Nat.add_mod] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Reduction from a `2`-to-`1` game on `(Fin (2 * k), Fin k)` to a `2`-to-`2` game on
`Fin (2 * k)` preserving the game value identically. -/
@[expose] def twoToOneToTwoToTwo (k : ℕ) (g : Graph (Fin (2 * k) → Fin k)) :
    Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)) :=
  ⟨2 * g.vertices, g.edges.map fun e ↦ ⟨2 * e.src, 2 * e.dst + 1, (e.constraint, divTwoProj k)⟩⟩

/-- `twoToOneToTwoToTwo` preserves `2`-to-`2` structure. -/
theorem isTwoToTwoGame_twoToOneToTwoToTwo {k : ℕ} {g : Graph (Fin (2 * k) → Fin k)}
    (hg : IsDToOneGame 2 g) : IsTwoToTwoGame (twoToOneToTwoToTwo k g) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨hg d hd, isDToOne_divTwoProj k⟩

/-- `twoToOneToTwoToTwo` preserves `unsatVal` identically. -/
theorem unsatVal_twoToOneToTwoToTwo (k : ℕ) (g : Graph (Fin (2 * k) → Fin k)) :
    ((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatVal =
      (g.toGraph projectionEval).unsatVal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty (ℕ → Fin (2 * 0)) := ⟨fun f ↦ (f 0).elim0⟩
    have : IsEmpty (ℕ → Fin (2 * 0) × Fin 0) := ⟨fun f ↦ (f 0).1.elim0⟩
    simp only [ConstraintGraph.unsatVal, Real.iInf_of_isEmpty]
  · have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hlen : (twoToOneToTwoToTwo k g).edges.length = g.edges.length := by
      simp [twoToOneToTwoToTwo]
    refine le_antisymm ?_ ?_
    · rw [ConstraintGraph.unsatVal_le_iff]
      obtain ⟨σ, hσ⟩ := (g.toGraph projectionEval).exists_unsatFrac_eq_unsatVal
      let τ : ℕ → Fin (2 * k) := fun v ↦
        if v % 2 = 0 then (σ (v / 2)).1
        else ⟨2 * (σ (v / 2)).2.1, by omega⟩
      refine ⟨τ, ?_⟩
      rw [← hσ]
      have hcard :
          (((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatEdges τ).card =
            ((g.toGraph projectionEval).unsatEdges σ).card := by
        refine Finset.card_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) ?_ ?_ ?_
        · intro i hi
          have hi' : i.1 < g.edges.length := hlen ▸ i.2
          rw [ConstraintGraph.mem_unsatEdges] at hi ⊢
          intro hsat
          apply hi
          simp only [ConstraintGraph.Satisfies, Graph.toGraph, twoToOneToTwoToTwo,
            twoToTwoEval, List.get_eq_getElem, List.getElem_map, decide_eq_true_eq]
          simp only [ConstraintGraph.Satisfies, Graph.toGraph, projectionEval,
            List.get_eq_getElem, decide_eq_true_eq] at hsat
          have heven : (2 * (g.edges[i.1]'hi').src) % 2 = 0 := by omega
          have hodd : (2 * (g.edges[i.1]'hi').dst + 1) % 2 ≠ 0 := by omega
          simp only [τ, heven, ↓reduceIte, hodd,
            show 2 * (g.edges[i.1]'hi').src / 2 = (g.edges[i.1]'hi').src by omega,
            show (2 * (g.edges[i.1]'hi').dst + 1) / 2 = (g.edges[i.1]'hi').dst by omega,
            divTwoProj]
          rw [hsat]
          exact Fin.ext (by dsimp only; omega)
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          refine ⟨⟨j.1, hlen.symm ▸ j.2⟩, ?_, Fin.ext rfl⟩
          rw [ConstraintGraph.mem_unsatEdges] at hj ⊢
          intro hsat
          apply hj
          simp only [ConstraintGraph.Satisfies, Graph.toGraph, twoToOneToTwoToTwo,
            twoToTwoEval, List.get_eq_getElem, List.getElem_map, decide_eq_true_eq] at hsat
          simp only [ConstraintGraph.Satisfies, Graph.toGraph, projectionEval,
            List.get_eq_getElem, decide_eq_true_eq]
          have heven : (2 * g.edges[j.1].src) % 2 = 0 := by omega
          have hodd : (2 * g.edges[j.1].dst + 1) % 2 ≠ 0 := by omega
          simp only [τ, heven, ↓reduceIte, hodd,
            show 2 * g.edges[j.1].src / 2 = g.edges[j.1].src by omega,
            show (2 * g.edges[j.1].dst + 1) / 2 = g.edges[j.1].dst by omega, divTwoProj] at hsat
          exact hsat.trans (Fin.ext (by dsimp only; omega))
      simp only [ConstraintGraph.unsatFrac, Fintype.card_fin, hlen, hcard, le_refl]
    · rw [ConstraintGraph.le_unsatVal_iff]
      intro τ
      let σ : ℕ → Fin (2 * k) × Fin k := fun v ↦ (τ (2 * v), divTwoProj k (τ (2 * v + 1)))
      have hcard :
          ((g.toGraph projectionEval).unsatEdges σ).card =
            (((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatEdges τ).card := by
        refine Finset.card_bij (fun i _ ↦ ⟨i.1, hlen.symm ▸ i.2⟩) ?_ ?_ ?_
        · intro i hi
          rw [ConstraintGraph.mem_unsatEdges] at hi ⊢
          simpa [ConstraintGraph.Satisfies, Graph.toGraph, twoToOneToTwoToTwo, twoToTwoEval,
            projectionEval, σ, List.get_eq_getElem] using hi
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          refine ⟨⟨j.1, hlen ▸ j.2⟩, ?_, Fin.ext rfl⟩
          rw [ConstraintGraph.mem_unsatEdges] at hj ⊢
          simpa [ConstraintGraph.Satisfies, Graph.toGraph, twoToOneToTwoToTwo, twoToTwoEval,
            projectionEval, σ, List.get_eq_getElem] using hj
      have hfrac : (g.toGraph projectionEval).unsatFrac σ =
          ((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatFrac τ := by
        simp only [ConstraintGraph.unsatFrac, Fintype.card_fin, hlen, hcard]
      exact hfrac ▸ (g.toGraph projectionEval).unsatVal_le σ

/-- Polynomial-time computability of `twoToOneToTwoToTwo k`. -/
@[fun_prop]
theorem isPolyTime_twoToOneToTwoToTwo (k : ℕ) :
    ComputableInPolyTime (twoToOneToTwoToTwo k)
      (Graph.encoding (encPi (encFinEnum (Fin k))))
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k))))) := by
  have hmul2 : ComputableInPolyTime (fun n : ℕ ↦ 2 * n) encUnary encUnary := by
    have h : (fun n : ℕ ↦ 2 * n) = fun n ↦ n + n := funext fun n ↦ by omega
    rw [h]
    exact ComputableInPolyTime.unary_add' .id' .id'
  have hmul2_add1 : ComputableInPolyTime (fun n : ℕ ↦ 2 * n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hmul2 (.const 1)
  have hedge : ComputableInPolyTime
      (fun e : Edge (Fin (2 * k) → Fin k) ↦
        (⟨2 * e.src, 2 * e.dst + 1, (e.constraint, divTwoProj k)⟩ :
          Edge ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))))
      (Edge.encoding (encPi (encFinEnum (Fin k))))
      (Edge.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k))))) :=
    Edge.isPolyTime_mk (hmul2.comp (Edge.isPolyTime_src .id'))
      (hmul2_add1.comp (Edge.isPolyTime_dst .id'))
      ((Edge.isPolyTime_constraint .id').prod (.const (divTwoProj k)))
  exact Graph.isPolyTime_mk (hmul2.comp (Graph.isPolyTime_vertices .id'))
    ((ComputableInPolyTime.map hedge).comp (Graph.isPolyTime_edges .id'))

/-- **Polynomial-time reduction from $2$-to-$1$ Games to $2$-to-$2$ Games** preserving completeness
`c` and soundness `s` identically. -/
theorem polyTimeReducible_GapTwoToOne_GapTwoToTwo (k : ℕ) (c s : ℝ) :
    PromiseProblem.PolyTimeReducible
      (Graph.encoding (encPi (encFinEnum (Fin k))))
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (GapTwoToOneGames (Fin (2 * k)) (Fin k) c s)
      (GapTwoToTwoGames (Fin (2 * k)) (Fin k) c s) := by
  refine ⟨twoToOneToTwoToTwo k, isPolyTime_twoToOneToTwoToTwo k, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨hval, hd⟩ := hg
    refine ⟨?_, isTwoToTwoGame_twoToOneToTwoToTwo hd⟩
    change c ≤ 1 - ((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatVal
    rw [unsatVal_twoToOneToTwoToTwo]
    exact hval
  · obtain ⟨⟨hval, hsc⟩, hd⟩ := hg
    refine ⟨⟨?_, hsc⟩, isTwoToTwoGame_twoToOneToTwoToTwo hd⟩
    change 1 - ((twoToOneToTwoToTwo k g).toGraph twoToTwoEval).unsatVal ≤ s
    rw [unsatVal_twoToOneToTwoToTwo]
    exact hval

end TwoToTwoGames

section TwoToTwoToUniqueGames

private def boolNotEquiv : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- Given a `2`-to-`2` constraint `(π₁, π₂)` on `Fin (2 * k) → Fin k`, canonically decompose it
into two complementary bijections `(φ₀, φ₁)` on `Fin (2 * k)` when `IsTwoToTwo (π₁, π₂)` holds
(returning `(id, id)` otherwise). -/
noncomputable def decomposeTwoToTwo (k : ℕ)
    (π : (Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)) :
    (Fin (2 * k) → Fin (2 * k)) × (Fin (2 * k) → Fin (2 * k)) := by
  classical
  exact if h : IsTwoToTwo π then
    let e1 : Fin (2 * k) ≃ Fin k × Bool :=
      (Equiv.sigmaFiberEquiv π.1).symm.trans <|
        (Equiv.sigmaCongrRight fun b ↦
          Fintype.equivOfCardEq
            (by rw [← Nat.card_eq_fintype_card, h.1 b, Fintype.card_bool])).trans
          (Equiv.sigmaEquivProd (Fin k) Bool)
    let e2 : Fin (2 * k) ≃ Fin k × Bool :=
      (Equiv.sigmaFiberEquiv π.2).symm.trans <|
        (Equiv.sigmaCongrRight fun b ↦
          Fintype.equivOfCardEq
            (by rw [← Nat.card_eq_fintype_card, h.2 b, Fintype.card_bool])).trans
          (Equiv.sigmaEquivProd (Fin k) Bool)
    let flip : Fin k × Bool ≃ Fin k × Bool :=
      Equiv.prodCongr (Equiv.refl (Fin k)) boolNotEquiv
    (fun a ↦ e2.symm (e1 a), fun a ↦ e2.symm (flip (e1 a)))
  else (id, id)

/-- Both components of `decomposeTwoToTwo k π` are bijections. -/
theorem bijective_decomposeTwoToTwo (k : ℕ)
    (π : (Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)) :
    Function.Bijective (decomposeTwoToTwo k π).1 ∧
      Function.Bijective (decomposeTwoToTwo k π).2 := by
  classical
  unfold decomposeTwoToTwo
  split_ifs with h
  · constructor
    · exact (Equiv.bijective _).comp (Equiv.bijective _)
    · exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))
  · exact ⟨Function.bijective_id, Function.bijective_id⟩

/-- For a valid `2`-to-`2` constraint `π`, `π.1 a = π.2 b` holds iff `b` equals either
`(decomposeTwoToTwo k π).1 a` or `(decomposeTwoToTwo k π).2 a`, which are distinct. -/
theorem decomposeTwoToTwo_spec {k : ℕ}
    {π : (Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)} (h : IsTwoToTwo π)
    (a b : Fin (2 * k)) :
    (π.1 a = π.2 b ↔ (decomposeTwoToTwo k π).1 a = b ∨ (decomposeTwoToTwo k π).2 a = b) ∧
      (decomposeTwoToTwo k π).1 a ≠ (decomposeTwoToTwo k π).2 a := by
  classical
  simp only [decomposeTwoToTwo, h, ↓reduceDIte]
  set e1 : Fin (2 * k) ≃ Fin k × Bool :=
    (Equiv.sigmaFiberEquiv π.1).symm.trans <|
      (Equiv.sigmaCongrRight fun c ↦
        Fintype.equivOfCardEq
          (by rw [← Nat.card_eq_fintype_card, h.1 c, Fintype.card_bool])).trans
        (Equiv.sigmaEquivProd (Fin k) Bool)
  set e2 : Fin (2 * k) ≃ Fin k × Bool :=
    (Equiv.sigmaFiberEquiv π.2).symm.trans <|
      (Equiv.sigmaCongrRight fun c ↦
        Fintype.equivOfCardEq
          (by rw [← Nat.card_eq_fintype_card, h.2 c, Fintype.card_bool])).trans
        (Equiv.sigmaEquivProd (Fin k) Bool)
  have he1_fst (x : Fin (2 * k)) : (e1 x).1 = π.1 x := rfl
  have he2_fst (y : Fin (2 * k)) : (e2 y).1 = π.2 y := rfl
  constructor
  · constructor
    · intro heq
      have hfst : (e1 a).1 = (e2 b).1 := heq
      rcases Bool.eq_or_eq_not (e1 a).2 (e2 b).2 with hbit | hbit
      · left
        apply e2.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hfst hbit
      · right
        apply e2.injective
        rw [Equiv.apply_symm_apply]
        refine Prod.ext hfst ?_
        simp only [Equiv.prodCongr_apply, Prod.map_snd, boolNotEquiv, Equiv.coe_fn_mk, hbit,
          Bool.not_not]
    · rintro (h0 | h1)
      · rw [← h0, ← he2_fst, Equiv.apply_symm_apply, he1_fst]
      · rw [← h1, ← he2_fst, Equiv.apply_symm_apply]
        exact (he1_fst a).symm
  · intro hsame
    have hbit := congrArg (fun x ↦ (e2 x).2) hsame
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hbit
    change (e1 a).2 = !(e1 a).2 at hbit
    cases hc : (e1 a).2 <;> simp [hc] at hbit

/-- Step 1 of the 2-to-2 to Unique Games reduction: split each edge into two complementary
bijective edges on two disjoint vertex copies `2 * v` and `2 * v + 1`. -/
noncomputable def twoToTwoSplitEdges (k : ℕ)
    (g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))) :
    List (Edge (Fin (2 * k) → Fin (2 * k))) :=
  g.edges.flatMap fun e ↦
    let p := decomposeTwoToTwo k e.constraint
    [⟨2 * e.src, 2 * e.dst, p.1⟩, ⟨2 * e.src + 1, 2 * e.dst + 1, p.2⟩]

/-- Full padded reduction from `2`-to-`2` Games to Unique Games: repeat the split edges `p` times
and append `q * (2 * g.edges.length)` trivially satisfied identity self-loops on vertex `0`. -/
noncomputable def twoToTwoToUniqueGames (k p q : ℕ)
    (g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))) :
    Graph (Fin (2 * k) → Fin (2 * k)) :=
  let base := twoToTwoSplitEdges k g
  let rep := (List.replicate p base).flatten
  let pad := List.replicate (q * base.length) (⟨0, 0, id⟩ : Edge (Fin (2 * k) → Fin (2 * k)))
  ⟨2 * g.vertices + 1, rep ++ pad⟩

/-- The output of `twoToTwoToUniqueGames` is always a valid Unique Game. -/
theorem isUniqueGame_twoToTwoToUniqueGames (k p q : ℕ)
    (g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))) :
    IsUniqueGame (twoToTwoToUniqueGames k p q g) := by
  intro e he
  simp only [twoToTwoToUniqueGames, List.mem_append, List.mem_flatten, List.mem_replicate] at he
  rcases he with ⟨l, ⟨_, rfl⟩, hl⟩ | ⟨_, rfl⟩
  · simp only [twoToTwoSplitEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    obtain ⟨d, _, rfl | rfl⟩ := hl
    · exact (bijective_decomposeTwoToTwo k d.constraint).1
    · exact (bijective_decomposeTwoToTwo k d.constraint).2
  · exact Function.bijective_id

private theorem splitEdges_length (k : ℕ)
    (l : List (Edge ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)))) :
    (l.flatMap fun e ↦
      let p := decomposeTwoToTwo k e.constraint
      [Edge.mk (2 * e.src) (2 * e.dst) p.1, Edge.mk (2 * e.src + 1) (2 * e.dst + 1) p.2]).length =
      2 * l.length := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
    omega

private theorem splitEdges_getElem_even (k : ℕ)
    (l : List (Edge ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))))
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun e ↦
      let p := decomposeTwoToTwo k e.constraint
      [Edge.mk (2 * e.src) (2 * e.dst) p.1, Edge.mk (2 * e.src + 1) (2 * e.dst + 1) p.2])[2 * i]'(by
        rw [splitEdges_length]; omega) =
      Edge.mk (2 * (l[i]'hi).src) (2 * (l[i]'hi).dst)
        (decomposeTwoToTwo k (l[i]'hi).constraint).1 := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons d ds ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < ds.length := by simpa using hi
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.getElem_cons_succ] using ih j hj

private theorem splitEdges_getElem_odd (k : ℕ)
    (l : List (Edge ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))))
    (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun e ↦
      let p := decomposeTwoToTwo k e.constraint
      [Edge.mk (2 * e.src) (2 * e.dst) p.1,
        Edge.mk (2 * e.src + 1) (2 * e.dst + 1) p.2])[2 * i + 1]'(by
        rw [splitEdges_length]; omega) =
      Edge.mk (2 * (l[i]'hi).src + 1) (2 * (l[i]'hi).dst + 1)
        (decomposeTwoToTwo k (l[i]'hi).constraint).2 := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons d ds ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < ds.length := by simpa using hi
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, List.getElem_cons_succ] using ih j hj

/-- Unsatisfied-value bounds for `twoToTwoSplitEdges`:
1. Completeness: `unsatVal (split) ≤ (1 + unsatVal g) / 2` (equivalently
   `1 - unsatVal (split) ≥ (1 - unsatVal g) / 2`).
2. Soundness: `unsatVal g ≤ unsatVal (split)` (equivalently
   `1 - unsatVal (split) ≤ 1 - unsatVal g`). -/
theorem unsatVal_twoToTwoSplitEdges {k : ℕ} (hk : 0 < k)
    {g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))} (hg : IsTwoToTwoGame g) :
    ((Graph.mk (2 * g.vertices) (twoToTwoSplitEdges k g)).toGraph permutationEval).unsatVal ≤
        (1 + (g.toGraph twoToTwoEval).unsatVal) / 2 ∧
      (g.toGraph twoToTwoEval).unsatVal ≤
        ((Graph.mk (2 * g.vertices)
          (twoToTwoSplitEdges k g)).toGraph permutationEval).unsatVal := by
  classical
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  set G' := Graph.mk (2 * g.vertices) (twoToTwoSplitEdges k g)
  have hlen : G'.edges.length = 2 * g.edges.length := splitEdges_length k g.edges
  have hget_even (i : Fin g.edges.length) :
      G'.edges[2 * i.1]'(by omega) =
        ⟨2 * g.edges[i.1].src, 2 * g.edges[i.1].dst,
          (decomposeTwoToTwo k g.edges[i.1].constraint).1⟩ :=
    splitEdges_getElem_even k g.edges i.1 i.2
  have hget_odd (i : Fin g.edges.length) :
      G'.edges[2 * i.1 + 1]'(by omega) =
        ⟨2 * g.edges[i.1].src + 1, 2 * g.edges[i.1].dst + 1,
          (decomposeTwoToTwo k g.edges[i.1].constraint).2⟩ :=
    splitEdges_getElem_odd k g.edges i.1 i.2
  -- Partition `Fin G'.edges.length` into `Fin g.edges.length × Bool`.
  let eIdx : Fin g.edges.length × Bool ≃ Fin G'.edges.length :=
    { toFun := fun ⟨i, b⟩ ↦ ⟨2 * i.1 + if b then 1 else 0, by cases b <;> simp <;> omega⟩
      invFun := fun j ↦ (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
      left_inv := fun ⟨i, b⟩ ↦ by
        cases b
        · simp
        · simp [Fin.ext_iff]; omega
      right_inv := fun j ↦ by
        apply Fin.ext
        by_cases hodd : j.1 % 2 = 1 <;> simp [hodd] <;> omega }
  constructor
  · -- Completeness
    rcases Nat.eq_zero_or_pos g.edges.length with h0 | hpos
    · have : IsEmpty (Fin G'.edges.length) := by
        rw [hlen, h0, mul_zero]; exact Fin.isEmpty
      rw [ConstraintGraph.unsatVal_of_isEmpty]
      linarith [(g.toGraph twoToTwoEval).unsatVal_nonneg]
    · obtain ⟨A, hA⟩ := (g.toGraph twoToTwoEval).exists_unsatFrac_eq_unsatVal
      let B : ℕ → Fin (2 * k) := fun v ↦ A (v / 2)
      have hcount :
          ((G'.toGraph permutationEval).unsatEdges B).card ≤
            g.edges.length + ((g.toGraph twoToTwoEval).unsatEdges A).card := by
        have hsum :
            ((G'.toGraph permutationEval).unsatEdges B).card =
              ∑ i : Fin g.edges.length,
                ((if (G'.toGraph permutationEval).Satisfies B (eIdx (i, false)) then 0 else 1) +
                 (if (G'.toGraph permutationEval).Satisfies B (eIdx (i, true)) then 0 else 1)) := by
          have hcard_sum : ((G'.toGraph permutationEval).unsatEdges B).card =
              ∑ j : Fin G'.edges.length,
                if j ∈ (G'.toGraph permutationEval).unsatEdges B then 1 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_sum]
          have hbij := Finset.sum_equiv eIdx.symm
            (s := Finset.univ) (t := Finset.univ)
            (f := fun j : Fin G'.edges.length ↦
              if j ∈ (G'.toGraph permutationEval).unsatEdges B then 1 else 0)
            (g := fun p : Fin g.edges.length × Bool ↦
              if (G'.toGraph permutationEval).Satisfies B (eIdx p) then 0 else 1)
            (fun _ ↦ by simp) (fun j _ ↦ by
              simp only [Equiv.apply_symm_apply, ConstraintGraph.mem_unsatEdges]
              split_ifs <;> rfl)
          rw [hbij, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_bool, add_comm]
        rw [hsum]
        have hle_per (i : Fin g.edges.length) :
            (if (G'.toGraph permutationEval).Satisfies B (eIdx (i, false)) then 0 else 1) +
            (if (G'.toGraph permutationEval).Satisfies B (eIdx (i, true)) then 0 else 1) ≤
              1 + if i ∈ (g.toGraph twoToTwoEval).unsatEdges A then 1 else 0 := by
          by_cases hsat : (g.toGraph twoToTwoEval).Satisfies A i
          · have hnotmem : i ∉ (g.toGraph twoToTwoEval).unsatEdges A :=
              fun hm ↦ (ConstraintGraph.mem_unsatEdges.mp hm) hsat
            simp only [hnotmem, ↓reduceIte, add_zero]
            have hrel : g.edges[i.1].constraint.1 (A g.edges[i.1].src) =
                g.edges[i.1].constraint.2 (A g.edges[i.1].dst) := by
              simpa [ConstraintGraph.Satisfies, Graph.toGraph, twoToTwoEval,
                List.get_eq_getElem] using hsat
            have hspec := (decomposeTwoToTwo_spec (hg g.edges[i.1] (List.getElem_mem i.2))
              (A g.edges[i.1].src) (A g.edges[i.1].dst)).1.mp hrel
            rcases hspec with h0 | h1
            · have hs0 : (G'.toGraph permutationEval).Satisfies B (eIdx (i, false)) := by
                simp only [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval,
                  List.get_eq_getElem, eIdx, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
                  add_zero, hget_even i, decide_eq_true_eq, B]
                simpa [show 2 * g.edges[i.1].src / 2 = g.edges[i.1].src by omega,
                  show 2 * g.edges[i.1].dst / 2 = g.edges[i.1].dst by omega] using h0
              simp only [hs0, ↓reduceIte, zero_add]
              split_ifs <;> omega
            · have hs1 : (G'.toGraph permutationEval).Satisfies B (eIdx (i, true)) := by
                simp only [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval,
                  List.get_eq_getElem, eIdx, Equiv.coe_fn_mk, ↓reduceIte,
                  hget_odd i, decide_eq_true_eq, B]
                simpa [show (2 * g.edges[i.1].src + 1) / 2 = g.edges[i.1].src by omega,
                  show (2 * g.edges[i.1].dst + 1) / 2 = g.edges[i.1].dst by omega] using h1
              simp only [hs1, ↓reduceIte, add_zero]
              split_ifs <;> omega
          · have hmem : i ∈ (g.toGraph twoToTwoEval).unsatEdges A :=
              ConstraintGraph.mem_unsatEdges.mpr hsat
            simp only [hmem, ↓reduceIte]
            split_ifs <;> omega
        calc ∑ i : Fin g.edges.length,
              ((if (G'.toGraph permutationEval).Satisfies B (eIdx (i, false)) then 0 else 1) +
               (if (G'.toGraph permutationEval).Satisfies B (eIdx (i, true)) then 0 else 1))
            ≤ ∑ i : Fin g.edges.length,
                (1 + if i ∈ (g.toGraph twoToTwoEval).unsatEdges A then 1 else 0) :=
              Finset.sum_le_sum fun i _ ↦ hle_per i
          _ = g.edges.length + ((g.toGraph twoToTwoEval).unsatEdges A).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
              rfl
      have hfrac : (G'.toGraph permutationEval).unsatFrac B ≤
          (1 + (g.toGraph twoToTwoEval).unsatFrac A) / 2 := by
        rw [ConstraintGraph.unsatFrac, ConstraintGraph.unsatFrac, Fintype.card_fin,
          Fintype.card_fin]
        have hlenR : (G'.edges.length : ℝ) = 2 * g.edges.length := by exact_mod_cast hlen
        have hposR : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr hpos
        have hcast : (((G'.toGraph permutationEval).unsatEdges B).card : ℝ) ≤
            g.edges.length + ((g.toGraph twoToTwoEval).unsatEdges A).card := by
          exact_mod_cast hcount
        rw [hlenR, div_le_iff₀ (by positivity)]
        field_simp
        linarith
      exact ((G'.toGraph permutationEval).unsatVal_le B).trans (hA ▸ hfrac)
  · -- Soundness
    rcases Nat.eq_zero_or_pos g.edges.length with h0 | hpos
    · have : IsEmpty (Fin g.edges.length) := by rw [h0]; exact Fin.isEmpty
      rw [ConstraintGraph.unsatVal_of_isEmpty]
      exact (G'.toGraph permutationEval).unsatVal_nonneg
    · rw [ConstraintGraph.le_unsatVal_iff]
      intro B
      let A₀ : ℕ → Fin (2 * k) := fun u ↦ B (2 * u)
      let A₁ : ℕ → Fin (2 * k) := fun u ↦ B (2 * u + 1)
      have hcount :
          ((g.toGraph twoToTwoEval).unsatEdges A₀).card +
            ((g.toGraph twoToTwoEval).unsatEdges A₁).card ≤
          ((G'.toGraph permutationEval).unsatEdges B).card := by
        have hsum :
            ((G'.toGraph permutationEval).unsatEdges B).card =
              ∑ i : Fin g.edges.length,
                ((if (G'.toGraph permutationEval).Satisfies B (eIdx (i, false)) then 0 else 1) +
                 (if (G'.toGraph permutationEval).Satisfies B (eIdx (i, true)) then 0 else 1)) := by
          have hcard_sum : ((G'.toGraph permutationEval).unsatEdges B).card =
              ∑ j : Fin G'.edges.length,
                if j ∈ (G'.toGraph permutationEval).unsatEdges B then 1 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_sum]
          have hbij := Finset.sum_equiv eIdx.symm
            (s := Finset.univ) (t := Finset.univ)
            (f := fun j : Fin G'.edges.length ↦
              if j ∈ (G'.toGraph permutationEval).unsatEdges B then 1 else 0)
            (g := fun p : Fin g.edges.length × Bool ↦
              if (G'.toGraph permutationEval).Satisfies B (eIdx p) then 0 else 1)
            (fun _ ↦ by simp) (fun j _ ↦ by
              simp only [Equiv.apply_symm_apply, ConstraintGraph.mem_unsatEdges]
              split_ifs <;> rfl)
          rw [hbij, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_bool, add_comm]
        rw [hsum]
        have hA0 : ((g.toGraph twoToTwoEval).unsatEdges A₀).card =
            ∑ i : Fin g.edges.length, if (g.toGraph twoToTwoEval).Satisfies A₀ i then 0 else 1 := by
          have hcard_sum : ((g.toGraph twoToTwoEval).unsatEdges A₀).card =
              ∑ i : Fin g.edges.length,
                if i ∈ (g.toGraph twoToTwoEval).unsatEdges A₀ then 1 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [ConstraintGraph.mem_unsatEdges]; split_ifs <;> rfl
        have hA1 : ((g.toGraph twoToTwoEval).unsatEdges A₁).card =
            ∑ i : Fin g.edges.length, if (g.toGraph twoToTwoEval).Satisfies A₁ i then 0 else 1 := by
          have hcard_sum : ((g.toGraph twoToTwoEval).unsatEdges A₁).card =
              ∑ i : Fin g.edges.length,
                if i ∈ (g.toGraph twoToTwoEval).unsatEdges A₁ then 1 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hcard_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [ConstraintGraph.mem_unsatEdges]; split_ifs <;> rfl
        rw [hA0, hA1, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ?_ ?_
        · by_cases h0 : (G'.toGraph permutationEval).Satisfies B (eIdx (i, false))
          · have hs : (g.toGraph twoToTwoEval).Satisfies A₀ i := by
              simp only [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval,
                List.get_eq_getElem, eIdx, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
                add_zero, hget_even i, decide_eq_true_eq] at h0
              simp only [ConstraintGraph.Satisfies, Graph.toGraph, twoToTwoEval,
                List.get_eq_getElem, decide_eq_true_eq, A₀]
              exact (decomposeTwoToTwo_spec (hg g.edges[i.1] (List.getElem_mem i.2)) _ _).1.mpr
                (Or.inl h0)
            simp [h0, hs]
          · simp only [h0, ↓reduceIte]; split_ifs <;> omega
        · by_cases h1 : (G'.toGraph permutationEval).Satisfies B (eIdx (i, true))
          · have hs : (g.toGraph twoToTwoEval).Satisfies A₁ i := by
              simp only [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval,
                List.get_eq_getElem, eIdx, Equiv.coe_fn_mk, ↓reduceIte,
                hget_odd i, decide_eq_true_eq] at h1
              simp only [ConstraintGraph.Satisfies, Graph.toGraph, twoToTwoEval,
                List.get_eq_getElem, decide_eq_true_eq, A₁]
              exact (decomposeTwoToTwo_spec (hg g.edges[i.1] (List.getElem_mem i.2)) _ _).1.mpr
                (Or.inr h1)
            simp [h1, hs]
          · simp only [h1, ↓reduceIte]; split_ifs <;> omega
      have hposR : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr hpos
      have hlenR : (G'.edges.length : ℝ) = 2 * g.edges.length := by exact_mod_cast hlen
      have h1 := (g.toGraph twoToTwoEval).unsatVal_le A₀
      have h2 := (g.toGraph twoToTwoEval).unsatVal_le A₁
      simp only [ConstraintGraph.unsatFrac, Fintype.card_fin] at h1 h2 ⊢
      have hcast : (((g.toGraph twoToTwoEval).unsatEdges A₀).card : ℝ) +
          ((g.toGraph twoToTwoEval).unsatEdges A₁).card ≤
          ((G'.toGraph permutationEval).unsatEdges B).card := by
        exact_mod_cast hcount
      rw [hlenR, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hposR] at h1 h2
      linarith

/-- Exact `unsatVal` scaling of `twoToTwoToUniqueGames k p q`: repeating edges `p` times and
adding `q * |base|` self-loop identity edges scales `unsatVal` by `p / (p + q)`. -/
theorem unsatVal_twoToTwoToUniqueGames {k p q : ℕ} (hk : 0 < k) (hp : 0 < p)
    (g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k))) :
    ((twoToTwoToUniqueGames k p q g).toGraph permutationEval).unsatVal =
      (p : ℝ) / (p + q) *
        ((Graph.mk (2 * g.vertices)
          (twoToTwoSplitEdges k g)).toGraph permutationEval).unsatVal := by
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  set base := twoToTwoSplitEdges k g
  set G0 := Graph.mk (2 * g.vertices) base
  set G1 := twoToTwoToUniqueGames k p q g
  have hrep_len : (List.replicate p base).flatten.length = p * base.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hG1_len : G1.edges.length = (p + q) * base.length := by
    simp [G1, twoToTwoToUniqueGames, hrep_len, base]
    ring
  rcases Nat.eq_zero_or_pos base.length with h0 | hpos
  · have : IsEmpty (Fin base.length) := by rw [h0]; exact Fin.isEmpty
    have : IsEmpty (Fin G1.edges.length) := by rw [hG1_len, h0, mul_zero]; exact Fin.isEmpty
    simp only [G0, ConstraintGraph.unsatVal_of_isEmpty, mul_zero]
  · -- For every assignment `σ`, `G1.unsatFrac σ = (p / (p + q)) * G0.unsatFrac σ`.
    have hfrac (σ : ℕ → Fin (2 * k)) :
        (G1.toGraph permutationEval).unsatFrac σ =
          (p : ℝ) / (p + q) * (G0.toGraph permutationEval).unsatFrac σ := by
      have hcard_rep :
          ∀ r : ℕ, (((Graph.mk (2 * g.vertices + 1) (List.replicate r base).flatten).toGraph
            permutationEval).unsatEdges σ).card =
            r * ((G0.toGraph permutationEval).unsatEdges σ).card := by
        intro r
        induction r with
        | zero => simp [ConstraintGraph.unsatEdges]
        | succ r ih =>
          rw [List.replicate_succ, List.flatten_cons]
          have hcomap := Graph.toGraph_append (2 * g.vertices + 1) base
            (List.replicate r base).flatten permutationEval
          have h1 := ConstraintGraph.card_unsatEdges_comap_equiv
            ((Graph.mk (2 * g.vertices + 1) (base ++ (List.replicate r base).flatten)).toGraph
              permutationEval)
            (List.appendIndexEquiv base (List.replicate r base).flatten) σ
          rw [hcomap, ConstraintGraph.card_unsatEdges_union] at h1
          have hbase_eq :
              ((Graph.mk (2 * g.vertices + 1) base).toGraph permutationEval).unsatEdges σ =
                (G0.toGraph permutationEval).unsatEdges σ := rfl
          rw [← h1, hbase_eq, ih]
          ring
      have hcard_pad :
          ((Graph.mk (2 * g.vertices + 1)
            (List.replicate (q * base.length) ⟨0, 0, id⟩)).toGraph permutationEval).unsatEdges σ =
            ∅ := by
        rw [ConstraintGraph.unsatEdges_eq_empty_iff]
        intro i
        simp only [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval, List.get_eq_getElem,
          List.getElem_replicate, id_eq, decide_true]
      let padEdge : Edge (Fin (2 * k) → Fin (2 * k)) := ⟨0, 0, id⟩
      have hcomap := Graph.toGraph_append (2 * g.vertices + 1)
        (List.replicate p base).flatten
        (List.replicate (q * base.length) padEdge) permutationEval
      have h1 := ConstraintGraph.card_unsatEdges_comap_equiv
        ((Graph.mk (2 * g.vertices + 1)
          ((List.replicate p base).flatten ++
            List.replicate (q * base.length) padEdge)).toGraph permutationEval)
        (List.appendIndexEquiv (List.replicate p base).flatten
          (List.replicate (q * base.length) padEdge)) σ
      rw [hcomap, ConstraintGraph.card_unsatEdges_union, hcard_rep p, hcard_pad,
        Finset.card_empty, add_zero] at h1
      have hG1_lenR : (G1.edges.length : ℝ) = ((p : ℝ) + q) * base.length := by
        exact_mod_cast hG1_len
      simp only [ConstraintGraph.unsatFrac, Fintype.card_fin]
      have hcard_eq : (((G1.toGraph permutationEval).unsatEdges σ).card : ℝ) =
          (p : ℝ) * (((G0.toGraph permutationEval).unsatEdges σ).card : ℝ) := by
        exact_mod_cast h1.symm
      rw [hG1_lenR, hcard_eq]
      dsimp only [G0]
      have hpq : (0 : ℝ) < (p : ℝ) + q := by positivity
      have hb : (0 : ℝ) < base.length := Nat.cast_pos.mpr hpos
      field_simp
    rw [ConstraintGraph.unsatVal, ConstraintGraph.unsatVal, Real.mul_iInf_of_nonneg (by positivity)]
    exact iInf_congr hfrac

private theorem isPolyTime_pairList {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ [f x, g x]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp
    (hf.prod ((ComputableInPolyTime.cons encB).comp (hg.prod (.const []))))

private theorem isPolyTime_flatMap_pair {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun l : List α ↦ l.flatMap fun x ↦ [f x, g x])
      (encList encA) (encList encB) := by
  have hflat : (fun l : List α ↦ l.flatMap fun x ↦ [f x, g x]) =
      fun l ↦ (l.map fun x ↦ [f x, g x]).flatten := by
    funext l
    induction l with
    | nil => rfl
    | cons d ds ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
  rw [hflat]
  exact (ComputableInPolyTime.flatten encB).comp
    (ComputableInPolyTime.map (isPolyTime_pairList hf hg))

/-- Polynomial-time computability of `twoToTwoToUniqueGames k p q`. -/
@[fun_prop]
theorem isPolyTime_twoToTwoToUniqueGames (k p q : ℕ) :
    ComputableInPolyTime (twoToTwoToUniqueGames k p q)
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (Graph.encoding (encPi (encFinEnum (Fin (2 * k))))) := by
  have hmul2 : ComputableInPolyTime (fun n : ℕ ↦ 2 * n) encUnary encUnary := by
    have h : (fun n : ℕ ↦ 2 * n) = fun n ↦ n + n := funext fun n ↦ by omega
    rw [h]; exact ComputableInPolyTime.unary_add' .id' .id'
  have hmul2_add1 : ComputableInPolyTime (fun n : ℕ ↦ 2 * n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hmul2 (.const 1)
  have hdec1 : ComputableInPolyTime
      (fun c : (Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k) ↦ (decomposeTwoToTwo k c).1)
      (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k))))
      (encPi (encFinEnum (Fin (2 * k)))) := .of_finite _
  have hdec2 : ComputableInPolyTime
      (fun c : (Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k) ↦ (decomposeTwoToTwo k c).2)
      (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k))))
      (encPi (encFinEnum (Fin (2 * k)))) := .of_finite _
  have he1 := Edge.isPolyTime_mk (hmul2.comp (Edge.isPolyTime_src .id'))
    (hmul2.comp (Edge.isPolyTime_dst .id')) (hdec1.comp (Edge.isPolyTime_constraint .id'))
  have he2 := Edge.isPolyTime_mk (hmul2_add1.comp (Edge.isPolyTime_src .id'))
    (hmul2_add1.comp (Edge.isPolyTime_dst .id')) (hdec2.comp (Edge.isPolyTime_constraint .id'))
  have hsplit : ComputableInPolyTime (twoToTwoSplitEdges k)
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (encList (Edge.encoding (encPi (encFinEnum (Fin (2 * k)))))) :=
    (isPolyTime_flatMap_pair he1 he2).comp (Graph.isPolyTime_edges .id')
  have hrep : ComputableInPolyTime
      (fun g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)) ↦
        (List.replicate p (twoToTwoSplitEdges k g)).flatten)
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (encList (Edge.encoding (encPi (encFinEnum (Fin (2 * k)))))) := by
    induction p with
    | zero => exact .const []
    | succ r ih =>
      have heq : (fun g ↦ (List.replicate (r + 1) (twoToTwoSplitEdges k g)).flatten) =
          fun g ↦ twoToTwoSplitEdges k g ++ (List.replicate r (twoToTwoSplitEdges k g)).flatten :=
        funext fun _ ↦ rfl
      rw [heq]
      exact ComputableInPolyTime.listAppend' hsplit ih
  have hpad : ComputableInPolyTime
      (fun g : Graph ((Fin (2 * k) → Fin k) × (Fin (2 * k) → Fin k)) ↦
        List.replicate (q * (twoToTwoSplitEdges k g).length)
          (⟨0, 0, id⟩ : Edge (Fin (2 * k) → Fin (2 * k))))
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (encList (Edge.encoding (encPi (encFinEnum (Fin (2 * k)))))) := by
    induction q with
    | zero =>
      simp only [zero_mul, List.replicate_zero]
      exact .const []
    | succ r ih =>
      have heq : (fun g ↦ List.replicate ((r + 1) * (twoToTwoSplitEdges k g).length)
            (⟨0, 0, id⟩ : Edge (Fin (2 * k) → Fin (2 * k)))) =
          fun g ↦ (twoToTwoSplitEdges k g).map (fun _ ↦ (⟨0, 0, id⟩ : Edge _)) ++
            List.replicate (r * (twoToTwoSplitEdges k g).length) ⟨0, 0, id⟩ := by
        funext g
        rw [Nat.add_mul, one_mul, add_comm, List.replicate_add, List.map_const']
      rw [heq]
      exact ComputableInPolyTime.listAppend'
        ((ComputableInPolyTime.map (.const (⟨0, 0, id⟩ : Edge _))).comp hsplit) ih
  exact Graph.isPolyTime_mk (hmul2_add1.comp (Graph.isPolyTime_vertices .id'))
    (ComputableInPolyTime.listAppend' hrep hpad)

/-- **Polynomial-time reduction from $2$-to-$2$ Games to Unique Games with completeness `1 / 2`**:
for any `k ≥ 1`, `0 < ε`, and `0 ≤ s` with `s + 2 * ε < 1 / 2`, `GapTwoToTwoGames (Fin (2 * k))
(Fin k) (1 - ε) s` reduces in polynomial time to `GapUniqueGames (Fin (2 * k)) (1 / 2) (s + 2 * ε)`.
-/
theorem polyTimeReducible_GapTwoToTwo_GapUniqueGames {k : ℕ} (hk : 0 < k) {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) (hgap : s + 2 * ε < 1 / 2) :
    PromiseProblem.PolyTimeReducible
      (Graph.encoding (encPair (encPi (encFinEnum (Fin k))) (encPi (encFinEnum (Fin k)))))
      (Graph.encoding (encPi (encFinEnum (Fin (2 * k)))))
      (GapTwoToTwoGames (Fin (2 * k)) (Fin k) (1 - ε) s)
      (GapUniqueGames (Fin (2 * k)) (1 / 2) (s + 2 * ε)) := by
  -- Choose positive integers `p, q` with `ε ≤ q / p ≤ 2 * ε` (namely `q = 1` if `ε ≤ 1 / 2`
  -- with `p = ⌊1 / (2 * ε)⌋ + 1`? Even simpler: `p = Nat.ceil (1 / ε)`, `q = 2`, wait:
  -- `1 / ε ≤ p < 1 / ε + 1` gives `1 / p ≤ ε`, and `q = 2` gives `2 / p ≤ 2 * ε` while
  -- `p ≤ 2 / ε` for `ε ≤ 1` so `ε ≤ 2 / p`!!).
  have hε1 : ε < 1 / 4 := by linarith
  let p : ℕ := Nat.ceil (1 / ε)
  have hp_ge : 1 / ε ≤ (p : ℝ) := Nat.le_ceil _
  have hp_lt : (p : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp_ge
    exact_mod_cast this
  have h2_ge : (p : ℝ) * ε ≤ 2 := by
    have h1 : (p : ℝ) * ε < 1 + ε := by
      have := mul_lt_mul_of_pos_right hp_lt hε
      rwa [add_mul, one_div_mul_cancel hε.ne', one_mul] at this
    linarith
  have h2_le : (2 : ℝ) / p ≤ 2 * ε := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos : (0 : ℝ) < p)]
    have := mul_le_mul_of_nonneg_right hp_ge hε.le
    rw [one_div_mul_cancel hε.ne'] at this
    linarith
  have h1_le_pε : 1 ≤ (p : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hp_ge hε.le
    rwa [one_div_mul_cancel hε.ne'] at this
  refine ⟨twoToTwoToUniqueGames k p 2, isPolyTime_twoToTwoToUniqueGames k p 2,
    fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨hval, h22⟩ := hg
    refine ⟨?_, isUniqueGame_twoToTwoToUniqueGames k p 2 g⟩
    change (1 / 2 : ℝ) ≤ 1 - ((twoToTwoToUniqueGames k p 2 g).toGraph permutationEval).unsatVal
    have hsplit := (unsatVal_twoToTwoSplitEdges hk h22).1
    have hpad := unsatVal_twoToTwoToUniqueGames (q := 2) hk hp_pos g
    have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
    rw [hpad]
    have hval' : 1 - ε ≤ 1 - (g.toGraph twoToTwoEval).unsatVal := hval
    have hun : (g.toGraph twoToTwoEval).unsatVal ≤ ε := by linarith
    have hbound : (p : ℝ) / ((p : ℝ) + 2) * ((1 + ε) / 2) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp2_pos]
      nlinarith
    have hstep : (p : ℝ) / ((p : ℝ) + 2) *
        ((Graph.mk (2 * g.vertices) (twoToTwoSplitEdges k g)).toGraph permutationEval).unsatVal ≤
        (p : ℝ) / ((p : ℝ) + 2) * ((1 + ε) / 2) :=
      mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) (by positivity)
    linarith
  · obtain ⟨⟨hval, _⟩, h22⟩ := hg
    refine ⟨⟨?_, hgap⟩, isUniqueGame_twoToTwoToUniqueGames k p 2 g⟩
    change 1 - ((twoToTwoToUniqueGames k p 2 g).toGraph permutationEval).unsatVal ≤ s + 2 * ε
    have hsplit := (unsatVal_twoToTwoSplitEdges hk h22).2
    have hpad := unsatVal_twoToTwoToUniqueGames (q := 2) hk hp_pos g
    have hp2_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
    rw [hpad]
    have hval' : 1 - (g.toGraph twoToTwoEval).unsatVal ≤ s := hval
    have hun : 1 - s ≤ (g.toGraph twoToTwoEval).unsatVal := by linarith
    have hstep : (p : ℝ) / ((p : ℝ) + 2) * (1 - s) ≤
        (p : ℝ) / ((p : ℝ) + 2) *
          ((Graph.mk (2 * g.vertices) (twoToTwoSplitEdges k g)).toGraph permutationEval).unsatVal :=
      mul_le_mul_of_nonneg_left (hun.trans hsplit) (by positivity)
    have h2_div : (2 : ℝ) / ((p : ℝ) + 2) ≤ 2 * ε := by
      calc (2 : ℝ) / ((p : ℝ) + 2) ≤ (2 : ℝ) / p :=
            div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp_pos) (by linarith)
        _ ≤ 2 * ε := h2_le
    have hcalc : 1 - (p : ℝ) / ((p : ℝ) + 2) * (1 - s) ≤ s + 2 * ε := by
      have hid : 1 - (p : ℝ) / ((p : ℝ) + 2) * (1 - s) =
          (2 : ℝ) / ((p : ℝ) + 2) + (p : ℝ) / ((p : ℝ) + 2) * s := by
        field_simp
        ring
      have hp_le1 : (p : ℝ) / ((p : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hp2_pos]; linarith
      rw [hid]
      nlinarith
    linarith

end TwoToTwoToUniqueGames

section MaxCutAndColoring

/-- The maximum unweighted cut fraction of an explicit graph `G : Cslib.Complexity.Graph`:
the maximum over cuts `S : ℕ → Bool` of the fraction of edges in `G.edges` crossing `S`
(defined as `0` when `G.edges = []`). -/
@[expose] noncomputable def maxCutFraction (G : Cslib.Complexity.Graph) : ℝ :=
  if G.edges = [] then 0
  else ⨆ side : ℕ → Bool,
    ((G.edges.filter fun e ↦ side e.1 != side e.2).length : ℝ) / (G.edges.length : ℝ)

/-- **Gap Max-Cut-Gain** with completeness `c` and soundness `s` on unweighted explicit graphs:
YES-instances have a cut crossing at least a `c` fraction of edges; NO-instances have every cut
crossing at most an `s` fraction of edges. -/
@[expose] noncomputable def GapMaxCutGain (c s : ℝ) : PromiseProblem Cslib.Complexity.Graph :=
  PromiseProblem.gapMax maxCutFraction (fun _ ↦ c) (fun _ ↦ s)

/-- A graph `G : Cslib.Complexity.Graph` is **$(k, \varepsilon)$-almost colorable** if there exists
a subset `U'` of its declared vertices of size at least `(1 - ε) * |V(G)|` whose induced subgraph
is `k`-colorable. -/
@[expose] def IsAlmostColorable (G : Cslib.Complexity.Graph) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ U' : Finset ℕ,
    (∀ v ∈ U', v ∈ G.vertices) ∧
    (1 - ε) * (G.vertices.toFinset.card : ℝ) ≤ (U'.card : ℝ) ∧
    Nonempty ((G.toSimpleGraph.induce (U' : Set ℕ)).Coloring (Fin k))

/-- Characterization of `IsAlmostColorable`. -/
theorem isAlmostColorable_iff {G : Cslib.Complexity.Graph} {k : ℕ} {ε : ℝ} :
    IsAlmostColorable G k ε ↔
      ∃ U' : Finset ℕ,
        (∀ v ∈ U', v ∈ G.vertices) ∧
        (1 - ε) * (G.vertices.toFinset.card : ℝ) ≤ (U'.card : ℝ) ∧
        Nonempty ((G.toSimpleGraph.induce (U' : Set ℕ)).Coloring (Fin k)) :=
  Iff.rfl

/-- Any `(k, ε)`-almost colorable graph with `0 < k` and `0 < |V(G)|` has an independent set of
size at least `((1 - ε) / k) * |V(G)|`. -/
theorem exists_indepSet_of_isAlmostColorable {G : Cslib.Complexity.Graph} {k : ℕ} {ε : ℝ}
    (hk : 0 < k) (h : IsAlmostColorable G k ε) :
    (1 - ε) * (G.vertices.toFinset.card : ℝ) / k ≤ (G.indepNum : ℝ) := by
  classical
  obtain ⟨U', hU'sub, hU'card, ⟨col⟩⟩ := h
  -- By pigeonhole over `c : Fin k`, some color class in `U'` has size `≥ U'.card / k`.
  have hsum : ∑ c : Fin k, (U'.filter fun v ↦
      ∃ hv : v ∈ U', col ⟨v, hv⟩ = c).card = U'.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨col ⟨v, hv⟩, hv, hv, rfl⟩⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro v hv1 hv2
      obtain ⟨_, hv, h1⟩ := Finset.mem_filter.mp hv1
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hv2
      exact hne (h1.symm.trans h2)
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun c ↦ (U'.filter fun v ↦ ∃ hv : v ∈ U', col ⟨v, hv⟩ = c).card) hne_fin
  let I : Finset ℕ := U'.filter fun v ↦ ∃ hv : v ∈ U', col ⟨v, hv⟩ = c
  have hIcard : U'.card ≤ k * I.card := by
    calc U'.card = ∑ c' : Fin k, (U'.filter fun v ↦ ∃ hv : v ∈ U', col ⟨v, hv⟩ = c').card :=
          hsum.symm
      _ ≤ ∑ _c' : Fin k, I.card := Finset.sum_le_sum fun c' hc' ↦ hcmax c' hc'
      _ = k * I.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hIindep : I.card ≤ G.indepNum := by
    rw [Cslib.Complexity.Graph.le_indepNum_iff, Cslib.Complexity.mem_IndependentSet_iff_mk]
    refine ⟨I, fun v hv ↦ hU'sub v (Finset.mem_filter.mp hv).1, ?_, rfl⟩
    intro u hu v hv hne hadj
    obtain ⟨huU, huU', hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvU, hvU', hcv⟩ := Finset.mem_filter.mp hv
    have hadj' : (G.toSimpleGraph.induce (U' : Set ℕ)).Adj ⟨u, huU⟩ ⟨v, hvU⟩ := hadj
    exact col.valid hadj' (hcu.trans hcv.symm)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkR]
  have hcast1 : (U'.card : ℝ) ≤ k * I.card := by exact_mod_cast hIcard
  have hcast2 : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hIindep
  nlinarith

/-- The promise problem separating **$(k, \varepsilon)$-almost colorable graphs** from graphs with
no independent set of fractional size `δ` (when `δ < (1 - ε) / k`). -/
@[expose] noncomputable def GapAlmostColorableIndepSet (k : ℕ) (ε δ : ℝ) :
    PromiseProblem Cslib.Complexity.Graph where
  yes := {G | 0 < G.vertices.toFinset.card ∧ IsAlmostColorable G k ε}
  no := {G | 0 < k ∧ δ < (1 - ε) / k ∧ 0 < G.vertices.toFinset.card ∧
    (G.indepNum : ℝ) < δ * (G.vertices.toFinset.card : ℝ)}
  disjoint := Set.disjoint_left.mpr fun G ⟨hpos, halm⟩ ⟨hk, hδ, _, hind⟩ ↦ by
    have hge := exists_indepSet_of_isAlmostColorable hk halm
    have hposR : (0 : ℝ) < G.vertices.toFinset.card := Nat.cast_pos.mpr hpos
    have hlt : δ * (G.vertices.toFinset.card : ℝ) <
        ((1 - ε) / k) * (G.vertices.toFinset.card : ℝ) :=
      mul_lt_mul_of_pos_right hδ hposR
    rw [div_mul_eq_mul_div] at hlt
    linarith

end MaxCutAndColoring

end CslibFrontier.Complexity
