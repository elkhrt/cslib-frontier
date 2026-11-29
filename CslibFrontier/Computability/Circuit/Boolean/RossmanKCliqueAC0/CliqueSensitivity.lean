/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.ErdosRenyi
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.Basic
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Tactic.Ring

/-!
# Clique-sensitive cores, the circuit lemma, and decision-tree counting bounds

For a graph function `f : BitString (edgeCount n) → α`, a base graph `x`, and a vertex subset
`A ⊆ Fin n`, the *clique-sensitive core* `cliqueSensitiveCore f x A` consists of those vertices
`a ∈ A` whose inclusion in some subclique `B ⊆ A` changes the value of `f (plantClique x B)`.
A set `B` is *fully clique-sensitive* when `cliqueSensitiveCore f x B = B`, and the *`s`-bounded
clique-sensitive core* `boundedCliqueSensitiveCore s f x A` is the union of all fully
clique-sensitive subsets of `A` of cardinality at most `s`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.cliqueSensitiveCore`: the clique-sensitive core
  `T_{f, x}(A)`.
* `Cslib.Circuits.Boolean.RossmanKClique.IsFullyCliqueSensitive`: predicate `T_{f, x}(A) = A`.
* `Cslib.Circuits.Boolean.RossmanKClique.boundedCliqueSensitiveCore`: the `s`-bounded
  clique-sensitive core `T^{⟨s⟩}_{f, x}(A)`.
* `Cslib.Circuits.Boolean.RossmanKClique.nodeTuple`: tuple of a circuit gate and its child wires.
* `Cslib.Circuits.Boolean.RossmanKClique.evalTrees`: tuple evaluation of `M` decision trees.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.eval_plantClique_inter_core`: vertices outside the
  clique-sensitive core do not affect `f (plantClique x B)`.
* `Cslib.Circuits.Boolean.RossmanKClique.eval_plantClique_boundedCore_eq`: invariance of `f`
  between the `s`-bounded core `T` and any `B` with `T ⊆ B ⊆ A` and `#B ≤ s`.
* `Cslib.Circuits.Boolean.RossmanKClique.exists_pair_of_lt_card_boundedCore`: if the `s`-bounded
  core has size exceeding `s`, then `A` contains two fully clique-sensitive subsets `B, C` of size
  at most `s` whose union has size exceeding `s`.
* `Cslib.Circuits.Boolean.RossmanKClique.circuit_eval_plantClique_eq`: the Circuit Lemma for
  unbounded fan-in Boolean circuits.
* `Cslib.Circuits.Boolean.RossmanKClique.card_fullyCliqueSensitive_evalTrees_le`: any tuple of
  `M` decision trees of depth at most `w` has at most `(2 ^ a * M * w) ^ a` fully clique-sensitive
  `a`-sets in any fixed base graph `x`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.DecisionTree Finset

section CliqueSensitiveCore

variable {n s : ℕ} {α β : Type*}

/-- The clique-sensitive core `T_{f, x}(A)`: vertices `a ∈ A` that are pivotal for some subclique
`B ⊆ A` planted into `x`. -/
noncomputable def cliqueSensitiveCore (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact A.filter fun a =>
    ∃ B ∈ A.powerset, f (plantClique x B) ≠ f (plantClique x (B.erase a))

/-- Membership characterization of `cliqueSensitiveCore`. -/
theorem mem_cliqueSensitiveCore {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A : Finset (Fin n)} {a : Fin n} :
    a ∈ cliqueSensitiveCore f x A ↔
      a ∈ A ∧ ∃ B ⊆ A, f (plantClique x B) ≠ f (plantClique x (B.erase a)) := by
  classical
  simp [cliqueSensitiveCore, mem_powerset]

/-- The clique-sensitive core of `A` is a subset of `A`. -/
theorem cliqueSensitiveCore_subset (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    cliqueSensitiveCore f x A ⊆ A := by
  intro a ha
  exact (mem_cliqueSensitiveCore.1 ha).1

/-- Monotonicity of the clique-sensitive core in the vertex set. -/
theorem cliqueSensitiveCore_mono {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    cliqueSensitiveCore f x A ⊆ cliqueSensitiveCore f x B := by
  intro a ha
  obtain ⟨haA, C, hCA, hne⟩ := mem_cliqueSensitiveCore.1 ha
  exact mem_cliqueSensitiveCore.2 ⟨hAB haA, C, hCA.trans hAB, hne⟩

/-- Vertices outside `cliqueSensitiveCore f x A` can be removed without changing `f`. -/
theorem eval_plantClique_inter_core (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    ∀ B ⊆ A, f (plantClique x B) = f (plantClique x (B ∩ cliqueSensitiveCore f x A)) := by
  intro B hBA
  set T := cliqueSensitiveCore f x A
  have haux : ∀ m, ∀ C ⊆ A, (C \ T).card = m → f (plantClique x C) = f (plantClique x (C ∩ T)) := by
    intro m
    induction m with
    | zero =>
      intro C _ hm
      have hsub : C ⊆ T := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hm)
      rw [inter_eq_left.2 hsub]
    | succ m ih =>
      intro C hCA hm
      obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (C \ T).card)
      obtain ⟨haC, haT⟩ := mem_sdiff.1 ha
      have heq : f (plantClique x C) = f (plantClique x (C.erase a)) := by
        by_contra hne
        exact haT (mem_cliqueSensitiveCore.2 ⟨hCA haC, C, hCA, hne⟩)
      have hcard : ((C.erase a) \ T).card = m := by
        have hs : (C.erase a) \ T = (C \ T).erase a := by
          ext v; simp only [mem_sdiff, mem_erase]; tauto
        rw [hs, card_erase_of_mem ha]
        omega
      have hinter : (C.erase a) ∩ T = C ∩ T := by
        ext v
        simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hvC⟩, hvT⟩ => ⟨hvC, hvT⟩,
          fun ⟨hvC, hvT⟩ => ⟨⟨fun h => haT (h ▸ hvT), hvC⟩, hvT⟩⟩
      rw [heq, ih (C.erase a) ((erase_subset a C).trans hCA) hcard, hinter]
  exact haux (B \ T).card B hBA rfl

/-- A vertex subset `A` is *fully clique-sensitive* for `f` at `x` if every vertex of `A` lies in
its clique-sensitive core. -/
def IsFullyCliqueSensitive (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) : Prop :=
  cliqueSensitiveCore f x A = A

/-- Classical decidability of `IsFullyCliqueSensitive`. -/
noncomputable instance (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    Decidable (IsFullyCliqueSensitive f x A) :=
  Classical.propDecidable _

/-- If `f` and `g` induce the same equality relation on `{plantClique x C | C ⊆ A}`, then they
have the same clique-sensitive core on `A`. -/
theorem cliqueSensitiveCore_congr {f : BitString (edgeCount n) → α}
    {g : BitString (edgeCount n) → β} {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    (h : ∀ C₁ ⊆ A, ∀ C₂ ⊆ A, f (plantClique x C₁) = f (plantClique x C₂) ↔
      g (plantClique x C₁) = g (plantClique x C₂)) :
    cliqueSensitiveCore f x A = cliqueSensitiveCore g x A := by
  ext a
  simp only [mem_cliqueSensitiveCore]
  refine and_congr_right fun _ => exists_congr fun B => and_congr_right fun hBA => ?_
  exact not_congr (h B hBA (B.erase a) ((erase_subset a B).trans hBA))

/-- Congruence of `IsFullyCliqueSensitive` under functions inducing the same equality relation on
`{plantClique x C | C ⊆ A}`. -/
theorem isFullyCliqueSensitive_congr {f : BitString (edgeCount n) → α}
    {g : BitString (edgeCount n) → β} {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    (h : ∀ C₁ ⊆ A, ∀ C₂ ⊆ A, f (plantClique x C₁) = f (plantClique x C₂) ↔
      g (plantClique x C₁) = g (plantClique x C₂)) :
    IsFullyCliqueSensitive f x A ↔ IsFullyCliqueSensitive g x A := by
  simp only [IsFullyCliqueSensitive, cliqueSensitiveCore_congr h]

/-- The empty set is always fully clique-sensitive. -/
theorem isFullyCliqueSensitive_empty (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) : IsFullyCliqueSensitive f x ∅ :=
  subset_empty.1 (cliqueSensitiveCore_subset f x ∅)

/-- The clique-sensitive core of any set `A` is itself fully clique-sensitive. -/
theorem isFullyCliqueSensitive_core (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    IsFullyCliqueSensitive f x (cliqueSensitiveCore f x A) := by
  set T := cliqueSensitiveCore f x A
  refine subset_antisymm (cliqueSensitiveCore_subset f x T) fun a ha => ?_
  obtain ⟨_, B, hBA, hne⟩ := mem_cliqueSensitiveCore.1 ha
  refine mem_cliqueSensitiveCore.2 ⟨ha, B ∩ T, inter_subset_right, ?_⟩
  have h1 := eval_plantClique_inter_core f x A B hBA
  have h2 := eval_plantClique_inter_core f x A (B.erase a) ((erase_subset a B).trans hBA)
  have h3 : (B ∩ T).erase a = (B.erase a) ∩ T := by
    ext v; simp only [mem_erase, mem_inter]; tauto
  rw [h3, ← h1, ← h2]
  exact hne

/-- Every fully clique-sensitive subset of `A` is contained in `cliqueSensitiveCore f x A`. -/
theorem subset_core_of_isFullyCliqueSensitive {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A B : Finset (Fin n)} (hBA : B ⊆ A)
    (hB : IsFullyCliqueSensitive f x B) : B ⊆ cliqueSensitiveCore f x A :=
  hB ▸ cliqueSensitiveCore_mono hBA

/-- The union of two fully clique-sensitive sets is fully clique-sensitive. -/
theorem isFullyCliqueSensitive_union {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {B C : Finset (Fin n)}
    (hB : IsFullyCliqueSensitive f x B) (hC : IsFullyCliqueSensitive f x C) :
    IsFullyCliqueSensitive f x (B ∪ C) := by
  refine subset_antisymm (cliqueSensitiveCore_subset f x (B ∪ C)) ?_
  exact union_subset (subset_core_of_isFullyCliqueSensitive subset_union_left hB)
    (subset_core_of_isFullyCliqueSensitive subset_union_right hC)

/-- Post-composition cannot create new fully clique-sensitive sets. -/
theorem isFullyCliqueSensitive_of_comp {f : BitString (edgeCount n) → α} (g : α → β)
    {x : BitString (edgeCount n)} {B : Finset (Fin n)}
    (hB : IsFullyCliqueSensitive (g ∘ f) x B) : IsFullyCliqueSensitive f x B := by
  refine subset_antisymm (cliqueSensitiveCore_subset f x B) fun a ha => ?_
  have ha' : a ∈ cliqueSensitiveCore (g ∘ f) x B := hB.symm ▸ ha
  obtain ⟨haB, C, hCB, hne⟩ := mem_cliqueSensitiveCore.1 ha'
  exact mem_cliqueSensitiveCore.2 ⟨haB, C, hCB, fun heq => hne (congrArg g heq)⟩

/-- No nonempty set of size at most `1` is fully clique-sensitive. -/
theorem not_isFullyCliqueSensitive_of_card_le_one {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {B : Finset (Fin n)} (hB1 : B.card ≤ 1) (hne : B.Nonempty) :
    ¬ IsFullyCliqueSensitive f x B := by
  intro hfull
  obtain ⟨a, haB⟩ := hne
  have ha : a ∈ cliqueSensitiveCore f x B := hfull.symm ▸ haB
  obtain ⟨_, C, hCB, hdiff⟩ := mem_cliqueSensitiveCore.1 ha
  have hC1 : C.card ≤ 1 := (card_le_card hCB).trans hB1
  have hCe1 : (C.erase a).card ≤ 1 := (card_le_card (erase_subset a C)).trans hC1
  rw [plantClique_of_card_le_one x hC1, plantClique_of_card_le_one x hCe1] at hdiff
  exact hdiff rfl

/-- The `s`-bounded clique-sensitive core `T^{⟨s⟩}_{f, x}(A)`: the union of all fully
clique-sensitive subsets of `A` of cardinality at most `s`. -/
noncomputable def boundedCliqueSensitiveCore (s : ℕ) (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (A.powerset.filter fun B => B.card ≤ s ∧ IsFullyCliqueSensitive f x B).biUnion id

/-- Membership characterization of `boundedCliqueSensitiveCore`. -/
theorem mem_boundedCliqueSensitiveCore {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A : Finset (Fin n)} {a : Fin n} :
    a ∈ boundedCliqueSensitiveCore s f x A ↔
      ∃ B ⊆ A, B.card ≤ s ∧ IsFullyCliqueSensitive f x B ∧ a ∈ B := by
  classical
  simp only [boundedCliqueSensitiveCore, mem_biUnion, mem_filter, mem_powerset, id_eq]
  exact ⟨fun ⟨B, ⟨hBA, hBs, hBf⟩, haB⟩ => ⟨B, hBA, hBs, hBf, haB⟩,
    fun ⟨B, hBA, hBs, hBf, haB⟩ => ⟨B, ⟨hBA, hBs, hBf⟩, haB⟩⟩

/-- The `s`-bounded clique-sensitive core of `A` is a subset of `A`. -/
theorem boundedCliqueSensitiveCore_subset (s : ℕ) (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    boundedCliqueSensitiveCore s f x A ⊆ A := by
  intro a ha
  obtain ⟨B, hBA, _, _, haB⟩ := mem_boundedCliqueSensitiveCore.1 ha
  exact hBA haB

/-- Every fully clique-sensitive subset of `A` of size at most `s` lies in the `s`-bounded core. -/
theorem subset_boundedCliqueSensitiveCore {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A B : Finset (Fin n)} (hBA : B ⊆ A) (hBs : B.card ≤ s)
    (hBf : IsFullyCliqueSensitive f x B) : B ⊆ boundedCliqueSensitiveCore s f x A :=
  fun _ ha => mem_boundedCliqueSensitiveCore.2 ⟨B, hBA, hBs, hBf, ha⟩

/-- Post-composition shrinks the `s`-bounded clique-sensitive core. -/
theorem boundedCliqueSensitiveCore_comp_subset (s : ℕ) (f : BitString (edgeCount n) → α)
    (g : α → β) (x : BitString (edgeCount n)) (A : Finset (Fin n)) :
    boundedCliqueSensitiveCore s (g ∘ f) x A ⊆ boundedCliqueSensitiveCore s f x A := by
  intro a ha
  obtain ⟨B, hBA, hBs, hBf, haB⟩ := mem_boundedCliqueSensitiveCore.1 ha
  exact mem_boundedCliqueSensitiveCore.2 ⟨B, hBA, hBs, isFullyCliqueSensitive_of_comp g hBf, haB⟩

/-- **Invariance on bounded supersets of the `s`-bounded core**: if `T = T^{⟨s⟩}_{f, x}(A)` and
`T ⊆ B ⊆ A` with `#B ≤ s`, then `f (plantClique x T) = f (plantClique x B)`. -/
theorem eval_plantClique_boundedCore_eq (s : ℕ) (f : BitString (edgeCount n) → α)
    (x : BitString (edgeCount n)) (A : Finset (Fin n)) {B : Finset (Fin n)}
    (hTB : boundedCliqueSensitiveCore s f x A ⊆ B) (hBA : B ⊆ A) (hBs : B.card ≤ s) :
    f (plantClique x (boundedCliqueSensitiveCore s f x A)) = f (plantClique x B) := by
  set T := boundedCliqueSensitiveCore s f x A
  set B' := cliqueSensitiveCore f x B
  have hB'B : B' ⊆ B := cliqueSensitiveCore_subset f x B
  have hB'T : B' ⊆ T :=
    subset_boundedCliqueSensitiveCore (hB'B.trans hBA) ((card_le_card hB'B).trans hBs)
      (isFullyCliqueSensitive_core f x B)
  have h1 : f (plantClique x B) = f (plantClique x B') := by
    have := eval_plantClique_inter_core f x B B Subset.rfl
    rwa [inter_eq_right.2 hB'B] at this
  have h2 : f (plantClique x T) = f (plantClique x B') := by
    have := eval_plantClique_inter_core f x B T hTB
    rwa [inter_eq_right.2 hB'T] at this
  exact h2.trans h1.symm

/-- **Pair decomposition when the `s`-bounded core exceeds `s`**: if `#(T^{⟨s⟩}_{f, x}(A)) > s`,
then `A` contains two fully clique-sensitive subsets `B` and `C`, each of cardinality at most `s`,
whose union has cardinality strictly greater than `s`. -/
theorem exists_pair_of_lt_card_boundedCore {f : BitString (edgeCount n) → α}
    {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    (hlt : s < (boundedCliqueSensitiveCore s f x A).card) :
    ∃ B ⊆ A, ∃ C ⊆ A, B.card ≤ s ∧ C.card ≤ s ∧ s < (B ∪ C).card ∧
      IsFullyCliqueSensitive f x B ∧ IsFullyCliqueSensitive f x C := by
  classical
  set fam := A.powerset.filter fun B => B.card ≤ s ∧ IsFullyCliqueSensitive f x B
  have haux : ∀ F : Finset (Finset (Fin n)), F ⊆ fam → s < (F.biUnion id).card →
      ∃ B ⊆ A, ∃ C ⊆ A, B.card ≤ s ∧ C.card ≤ s ∧ s < (B ∪ C).card ∧
        IsFullyCliqueSensitive f x B ∧ IsFullyCliqueSensitive f x C := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ hcard
      simp at hcard
    | @insert C F hCF ih =>
      intro hsub hcard
      have hCfam : C ∈ fam := hsub (mem_insert_self C F)
      have hFsub : F ⊆ fam := (subset_insert C F).trans hsub
      obtain ⟨hCA, hCs, hCfull⟩ := by
        simpa only [fam, mem_filter, mem_powerset] using hCfam
      by_cases hFbig : s < (F.biUnion id).card
      · exact ih hFsub hFbig
      · push Not at hFbig
        set B := F.biUnion id
        have hBA : B ⊆ A := by
          intro v hv
          obtain ⟨D, hDF, hvD⟩ := mem_biUnion.1 hv
          have hDfam := hFsub hDF
          exact (mem_powerset.1 (mem_filter.1 hDfam).1) hvD
        have hBfull : IsFullyCliqueSensitive f x (F.biUnion id) := by
          clear hsub hcard hFbig hBA ih hCF hCfam hCA hCs hCfull B
          induction F using Finset.induction_on with
          | empty => exact isFullyCliqueSensitive_empty f x
          | @insert D F' _ ih' =>
            rw [biUnion_insert, id_eq]
            have hDfam : D ∈ fam := hFsub (mem_insert_self D F')
            exact isFullyCliqueSensitive_union (mem_filter.1 hDfam).2.2
              (ih' ((subset_insert D F').trans hFsub))
        have hunion : (insert C F).biUnion id = B ∪ C := by
          rw [biUnion_insert, id_eq, union_comm]
        rw [hunion] at hcard
        exact ⟨B, hBA, C, hCA, hFbig, hCs, hcard, hBfull, hCfull⟩
  exact haux fam Subset.rfl hlt

/-- If neither `x` nor any `plantClique x B` for `B ⊆ A` with `#B ≤ s` contains a `k`-clique,
then the `s`-bounded clique-sensitive core of `clique n k` on `A` is empty. -/
theorem boundedCliqueSensitiveCore_clique_eq_empty {k : ℕ}
    {x : BitString (edgeCount n)} {A : Finset (Fin n)}
    (hno : ∀ B ⊆ A, B.card ≤ s → clique n k (plantClique x B) = false) :
    boundedCliqueSensitiveCore s (clique n k) x A = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun a ha => ?_
  obtain ⟨B, hBA, hBs, hBfull, haB⟩ := mem_boundedCliqueSensitiveCore.1 ha
  have ha' : a ∈ cliqueSensitiveCore (clique n k) x B := hBfull.symm ▸ haB
  obtain ⟨_, C, hCB, hne⟩ := mem_cliqueSensitiveCore.1 ha'
  have h1 := hno C (hCB.trans hBA) ((card_le_card hCB).trans hBs)
  have h2 := hno (C.erase a) ((erase_subset a C).trans (hCB.trans hBA))
    ((card_le_card (erase_subset a C)).trans ((card_le_card hCB).trans hBs))
  rw [h1, h2] at hne
  exact hne rfl

end CliqueSensitiveCore

section CircuitLemma

variable {n : ℕ}

/-- The tuple-valued function of a gate `j` together with all of its child wires in an unbounded
fan-in Boolean circuit. -/
def nodeTuple (C : Circuit Unbounded.signature (edgeCount n) 1) (j : Fin C.size)
    (x : BitString (edgeCount n)) :
    Bool × (Fin (C.program.lines j).op.arity → Bool) :=
  (C.program.eval Unbounded.interpretation x j,
    fun a => C.program.trace Unbounded.interpretation x ((C.program.lines j).wires a))

/-- For any single edge input wire `i`, its clique-sensitive core lies in the endpoints of `i`
and therefore has cardinality at most `2`. -/
theorem cliqueSensitiveCore_input_subset (i : Fin (edgeCount n)) (x : BitString (edgeCount n))
    (A : Finset (Fin n)) :
    cliqueSensitiveCore (fun y : BitString (edgeCount n) => y i) x A ⊆
      ((edgeEquiv n).symm i).1.toFinset := by
  intro a ha
  obtain ⟨_, B, _, hne⟩ := mem_cliqueSensitiveCore.1 ha
  by_contra hae
  have hiff : ((edgeEquiv n).symm i).1.toFinset ⊆ B ↔
      ((edgeEquiv n).symm i).1.toFinset ⊆ B.erase a := by
    constructor
    · intro hsub v hv
      exact mem_erase.2 ⟨fun h => hae (h ▸ hv), hsub hv⟩
    · intro hsub
      exact hsub.trans (erase_subset a B)
  apply hne
  simp only [plantClique, Clique.ofFinset]
  rw [decide_eq_decide.2 hiff]

/-- Every non-diagonal edge has exactly `2` endpoints. -/
theorem card_toFinset_edgeEquiv_symm (i : Fin (edgeCount n)) :
    ((edgeEquiv n).symm i).1.toFinset.card = 2 := by
  rcases (edgeEquiv n).symm i with ⟨z, hz⟩
  induction z using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := by simpa using hz
    simp [Sym2.toFinset_mk_eq, card_pair huv]

/-- **The Circuit Lemma**: for any unbounded fan-in Boolean circuit `C`, base graph `x`, vertex
subset `A`, and `s ≥ 2`, if every node tuple `nodeTuple C j` of depth at most `C.depth` has
`s`-bounded clique-sensitive core of size at most `s` and the output has empty `s`-bounded core,
then `C` outputs the same value on `x` and `plantClique x A`. -/
theorem circuit_eval_plantClique_eq {s : ℕ} (hs : 2 ≤ s)
    (C : Circuit Unbounded.signature (edgeCount n) 1) (x : BitString (edgeCount n))
    (A : Finset (Fin n))
    (hnodes : ∀ j : Fin C.size, C.program.depths j ≤ C.depth →
      (boundedCliqueSensitiveCore s (nodeTuple C j) x A).card ≤ s)
    (hout : boundedCliqueSensitiveCore s
      (fun y => C.eval Unbounded.interpretation y 0) x A = ∅) :
    C.eval Unbounded.interpretation (plantClique x A) 0 =
      C.eval Unbounded.interpretation x 0 := by
  have hwire : ∀ w : Wire (edgeCount n) C.size, C.program.wireDepths w ≤ C.depth →
      C.program.trace Unbounded.interpretation (plantClique x A) w =
        C.program.trace Unbounded.interpretation
          (plantClique x (boundedCliqueSensitiveCore s
            (fun y => C.program.trace Unbounded.interpretation y w) x A)) w := by
    intro w
    refine C.program.wire_induction (P := fun w =>
      C.program.wireDepths w ≤ C.depth →
        C.program.trace Unbounded.interpretation (plantClique x A) w =
          C.program.trace Unbounded.interpretation
            (plantClique x (boundedCliqueSensitiveCore s
              (fun y => C.program.trace Unbounded.interpretation y w) x A)) w) ?_ ?_ w
    · intro i _
      simp only [Program.trace_input]
      set f : BitString (edgeCount n) → Bool := fun y => y i
      set T := cliqueSensitiveCore f x A
      have hTcard : T.card ≤ 2 :=
        (card_le_card (cliqueSensitiveCore_input_subset i x A)).trans
          (card_toFinset_edgeEquiv_symm i).le
      have hTsub : T ⊆ boundedCliqueSensitiveCore s f x A :=
        subset_boundedCliqueSensitiveCore (cliqueSensitiveCore_subset f x A) (hTcard.trans hs)
          (isFullyCliqueSensitive_core f x A)
      have h1 : f (plantClique x A) = f (plantClique x T) := by
        have := eval_plantClique_inter_core f x A A Subset.rfl
        rwa [inter_eq_right.2 (cliqueSensitiveCore_subset f x A)] at this
      have h2 : f (plantClique x (boundedCliqueSensitiveCore s f x A)) = f (plantClique x T) := by
        have := eval_plantClique_inter_core f x A (boundedCliqueSensitiveCore s f x A)
          (boundedCliqueSensitiveCore_subset s f x A)
        rwa [inter_eq_right.2 hTsub] at this
      exact h1.trans h2.symm
    · intro j ih hj
      have hj' : C.program.depths j ≤ C.depth := by
        simpa only [Program.wireDepths_gateWire] using hj
      set Tbul := boundedCliqueSensitiveCore s (nodeTuple C j) x A
      have hTbul_sub : Tbul ⊆ A := boundedCliqueSensitiveCore_subset s (nodeTuple C j) x A
      have hTbul_card : Tbul.card ≤ s := hnodes j hj'
      have hchildren : ∀ a : Fin (C.program.lines j).op.arity,
          C.program.trace Unbounded.interpretation (plantClique x A) ((C.program.lines j).wires a) =
            C.program.trace Unbounded.interpretation (plantClique x Tbul)
              ((C.program.lines j).wires a) := by
        intro a
        have ha_depth : C.program.wireDepths ((C.program.lines j).wires a) ≤ C.depth :=
          (C.program.wireDepths_lines_lt j a).le.trans hj'
        have hsub : boundedCliqueSensitiveCore s
            (fun y => C.program.trace Unbounded.interpretation y ((C.program.lines j).wires a)) x A
            ⊆ Tbul :=
          boundedCliqueSensitiveCore_comp_subset s (nodeTuple C j) (fun t => t.2 a) x A
        exact (ih a ha_depth).trans (eval_plantClique_boundedCore_eq s
          (fun y => C.program.trace Unbounded.interpretation y ((C.program.lines j).wires a))
          x A hsub hTbul_sub hTbul_card)
      have hgate_eq :
          C.program.trace Unbounded.interpretation (plantClique x A) (.gate j) =
            C.program.trace Unbounded.interpretation (plantClique x Tbul) (.gate j) := by
        rw [Program.trace_gate, Program.trace_gate]
        congr 1
        funext a
        exact hchildren a
      have hgate_sub : boundedCliqueSensitiveCore s
          (fun y => C.program.trace Unbounded.interpretation y (.gate j)) x A ⊆ Tbul := by
        have heq_fn : (fun y => C.program.trace Unbounded.interpretation y (.gate j)) =
            Prod.fst ∘ nodeTuple C j := rfl
        rw [heq_fn]
        exact boundedCliqueSensitiveCore_comp_subset s (nodeTuple C j) Prod.fst x A
      have hgate_core := eval_plantClique_boundedCore_eq s
        (fun y => C.program.trace Unbounded.interpretation y (.gate j))
        x A hgate_sub hTbul_sub hTbul_card
      exact hgate_eq.trans hgate_core.symm
  have h0 := hwire (C.outputs 0) (C.outputDepths_le_depth 0)
  change C.eval Unbounded.interpretation (plantClique x A) 0 =
    C.eval Unbounded.interpretation
      (plantClique x (boundedCliqueSensitiveCore s
        (fun y => C.eval Unbounded.interpretation y 0) x A)) 0 at h0
  rw [hout, plantClique_empty] at h0
  exact h0

end CircuitLemma

section DecisionTreeBound

variable {n : ℕ}

/-- Evaluate a tuple of `M` decision trees on a bit string. -/
def evalTrees {M : ℕ} (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool)
    (x : BitString (edgeCount n)) : Fin M → Bool :=
  fun m => (F m).eval x

/-- The edges queried by any of the `M` decision trees on any `plantClique x B'` with `B' ⊆ U`. -/
noncomputable def queriedEdges {M : ℕ} (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool)
    (x : BitString (edgeCount n)) (U : Finset (Fin n)) : Finset (Fin (edgeCount n)) :=
  U.powerset.biUnion fun B' => Finset.univ.biUnion fun m : Fin M => (F m).queries (plantClique x B')

/-- Upper bound on the number of edges queried across all `B' ⊆ U` and all `M` trees of depth at
most `w`. -/
theorem card_queriedEdges_le {M w : ℕ} (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool)
    (hw : ∀ m, (F m).depth ≤ w) (x : BitString (edgeCount n)) (U : Finset (Fin n)) :
    (queriedEdges F x U).card ≤ 2 ^ U.card * M * w := by
  calc (queriedEdges F x U).card
      ≤ ∑ B' ∈ U.powerset, (Finset.univ.biUnion fun m : Fin M =>
          (F m).queries (plantClique x B')).card := card_biUnion_le
    _ ≤ ∑ B' ∈ U.powerset, ∑ m : Fin M, ((F m).queries (plantClique x B')).card :=
        sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _B' ∈ U.powerset, ∑ _m : Fin M, w :=
        sum_le_sum fun B' _ => sum_le_sum fun m _ =>
          ((F m).card_queries_le_depth (plantClique x B')).trans (hw m)
    _ = 2 ^ U.card * (M * w) := by
        simp [card_powerset]
    _ = 2 ^ U.card * M * w := by ring

/-- If `U` is a proper subset of a fully clique-sensitive set `B` for `evalTrees F` at `x`, then
some edge queried by `F` on `{plantClique x B' : B' ⊆ U}` lies inside `B` and is not contained in
`U`. -/
theorem exists_queriedEdge_expanding {M : ℕ} (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool)
    (x : BitString (edgeCount n)) {U B : Finset (Fin n)} (hUB : U ⊆ B) (hUlt : U.card < B.card)
    (hBfull : IsFullyCliqueSensitive (evalTrees F) x B) :
    ∃ i ∈ queriedEdges F x U,
      ((edgeEquiv n).symm i).1.toFinset ⊆ B ∧ ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ U) := by
  by_contra hno
  push Not at hno
  -- Every `C ⊆ B` agrees with `C ∩ U` on all queries of `F m` at `plantClique x (C ∩ U)`.
  have heval_eq : ∀ C ⊆ B, evalTrees F (plantClique x C) = evalTrees F (plantClique x (C ∩ U)) := by
    intro C hCB
    funext m
    refine DecisionTree.eval_eq_of_forall_mem_queries (F m) fun i hi => ?_
    have hiQ : i ∈ queriedEdges F x U :=
      mem_biUnion.2 ⟨C ∩ U, mem_powerset.2 inter_subset_right,
        mem_biUnion.2 ⟨m, mem_univ m, hi⟩⟩
    by_cases heB : ((edgeEquiv n).symm i).1.toFinset ⊆ B
    · have heU : ((edgeEquiv n).symm i).1.toFinset ⊆ U := hno i hiQ heB
      have hiff : ((edgeEquiv n).symm i).1.toFinset ⊆ C ↔
          ((edgeEquiv n).symm i).1.toFinset ⊆ C ∩ U :=
        ⟨fun h => subset_inter h heU, fun h => h.trans inter_subset_left⟩
      simp only [plantClique, Clique.ofFinset]
      rw [decide_eq_decide.2 hiff]
    · have hnotC : ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ C) := fun h => heB (h.trans hCB)
      have hnotCU : ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ C ∩ U) :=
        fun h => hnotC (h.trans inter_subset_left)
      simp only [plantClique, Clique.ofFinset, hnotC, hnotCU]
  -- Pick a vertex `v ∈ B \ U`; it cannot be clique-sensitive in `B`, contradiction.
  have hsdiff_pos : 0 < (B \ U).card := by
    have := card_sdiff_add_card_inter B U
    rw [inter_eq_right.2 hUB] at this
    omega
  obtain ⟨v, hv⟩ := card_pos.1 hsdiff_pos
  obtain ⟨hvB, hvU⟩ := mem_sdiff.1 hv
  have hvcore : v ∈ cliqueSensitiveCore (evalTrees F) x B := hBfull.symm ▸ hvB
  obtain ⟨_, C, hCB, hne⟩ := mem_cliqueSensitiveCore.1 hvcore
  have h1 := heval_eq C hCB
  have h2 := heval_eq (C.erase v) ((erase_subset v C).trans hCB)
  have hinter : (C.erase v) ∩ U = C ∩ U := by
    ext u
    simp only [mem_inter, mem_erase]
    exact ⟨fun ⟨⟨_, huC⟩, huU⟩ => ⟨huC, huU⟩,
      fun ⟨huC, huU⟩ => ⟨⟨fun h => hvU (h ▸ huU), huC⟩, huU⟩⟩
  rw [h1, h2, hinter] at hne
  exact hne rfl

/-- Strong-induction counting lemma: for any `U` with `#U + r = a`, the number of fully
clique-sensitive `a`-sets `B ⊇ U` for `evalTrees F` at `x` is at most `(2 ^ a * M * w) ^ r`. -/
theorem card_fullyCliqueSensitive_evalTrees_supset_le {M w a : ℕ}
    (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool) (hw : ∀ m, (F m).depth ≤ w)
    (x : BitString (edgeCount n)) :
    ∀ r : ℕ, ∀ U : Finset (Fin n), U.card + r = a →
      #{B ∈ (univ : Finset (Fin n)).powersetCard a |
          U ⊆ B ∧ IsFullyCliqueSensitive (evalTrees F) x B} ≤ (2 ^ a * M * w) ^ r := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro U hUr
    cases r with
    | zero =>
      rw [pow_zero]
      refine card_le_one.2 fun B₁ hB₁ B₂ hB₂ => ?_
      obtain ⟨hB₁c, hUB₁, _⟩ := mem_filter.1 hB₁
      obtain ⟨hB₂c, hUB₂, _⟩ := mem_filter.1 hB₂
      have h1 : U = B₁ := eq_of_subset_of_card_le hUB₁ (by rw [(mem_powersetCard.1 hB₁c).2]; omega)
      have h2 : U = B₂ := eq_of_subset_of_card_le hUB₂ (by rw [(mem_powersetCard.1 hB₂c).2]; omega)
      exact h1.symm.trans h2
    | succ r =>
      set E := (queriedEdges F x U).filter fun i => ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ U)
      have hsub : {B ∈ (univ : Finset (Fin n)).powersetCard a |
            U ⊆ B ∧ IsFullyCliqueSensitive (evalTrees F) x B} ⊆
          E.biUnion fun i =>
            {B ∈ (univ : Finset (Fin n)).powersetCard a |
              U ∪ ((edgeEquiv n).symm i).1.toFinset ⊆ B ∧
                IsFullyCliqueSensitive (evalTrees F) x B} := by
        intro B hB
        obtain ⟨hBc, hUB, hBfull⟩ := mem_filter.1 hB
        have hBcard : B.card = a := (mem_powersetCard.1 hBc).2
        obtain ⟨i, hiQ, hieB, hieU⟩ :=
          exists_queriedEdge_expanding F x hUB (by omega) hBfull
        exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨hiQ, hieU⟩,
          mem_filter.2 ⟨hBc, union_subset hUB hieB, hBfull⟩⟩
      have hEcard : E.card ≤ 2 ^ a * M * w := by
        calc E.card ≤ (queriedEdges F x U).card := card_le_card (filter_subset _ _)
          _ ≤ 2 ^ U.card * M * w := card_queriedEdges_le F hw x U
          _ ≤ 2 ^ a * M * w :=
              Nat.mul_le_mul_right w (Nat.mul_le_mul_right M
                (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hfiber : ∀ i ∈ E,
          #{B ∈ (univ : Finset (Fin n)).powersetCard a |
              U ∪ ((edgeEquiv n).symm i).1.toFinset ⊆ B ∧
                IsFullyCliqueSensitive (evalTrees F) x B} ≤ (2 ^ a * M * w) ^ r := by
        intro i hi
        set U' := U ∪ ((edgeEquiv n).symm i).1.toFinset
        have hnotU : ¬ (((edgeEquiv n).symm i).1.toFinset ⊆ U) := (mem_filter.1 hi).2
        have hUlt : U.card < U'.card := by
          obtain ⟨v, hve, hvU⟩ := not_subset.1 hnotU
          exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h =>
            hvU (h ▸ mem_union_right U hve)⟩)
        by_cases hU'a : U'.card ≤ a
        · set r' := a - U'.card
          have hr'lt : r' < r + 1 := by omega
          have hbase : 1 ≤ 2 ^ a * M * w := by
            have hEpos : 1 ≤ E.card := card_pos.2 ⟨i, hi⟩
            omega
          exact (ih r' hr'lt U' (by omega)).trans
            (Nat.pow_le_pow_right hbase (by omega : r' ≤ r))
        · have hemp : {B ∈ (univ : Finset (Fin n)).powersetCard a |
              U' ⊆ B ∧ IsFullyCliqueSensitive (evalTrees F) x B} = ∅ := by
            refine eq_empty_iff_forall_notMem.2 fun B hB => ?_
            obtain ⟨hBc, hU'B, _⟩ := mem_filter.1 hB
            have := card_le_card hU'B
            rw [(mem_powersetCard.1 hBc).2] at this
            omega
          rw [hemp, card_empty]
          exact Nat.zero_le _
      calc #{B ∈ (univ : Finset (Fin n)).powersetCard a |
              U ⊆ B ∧ IsFullyCliqueSensitive (evalTrees F) x B}
          ≤ ∑ i ∈ E, #{B ∈ (univ : Finset (Fin n)).powersetCard a |
              U ∪ ((edgeEquiv n).symm i).1.toFinset ⊆ B ∧
                IsFullyCliqueSensitive (evalTrees F) x B} :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _i ∈ E, (2 ^ a * M * w) ^ r := sum_le_sum hfiber
        _ = E.card * (2 ^ a * M * w) ^ r := by rw [sum_const, smul_eq_mul]
        _ ≤ (2 ^ a * M * w) * (2 ^ a * M * w) ^ r := Nat.mul_le_mul_right _ hEcard
        _ = (2 ^ a * M * w) ^ (r + 1) := by rw [pow_succ']

/-- **Decision-tree clique-sensitivity counting bound**: any tuple of `M` decision trees of depth
at most `w` has at most `(2 ^ a * M * w) ^ a` fully clique-sensitive `a`-sets in any fixed base
graph `x`. -/
theorem card_fullyCliqueSensitive_evalTrees_le {M w : ℕ}
    (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool) (hw : ∀ m, (F m).depth ≤ w)
    (x : BitString (edgeCount n)) (a : ℕ) :
    #{B ∈ (univ : Finset (Fin n)).powersetCard a |
        IsFullyCliqueSensitive (evalTrees F) x B} ≤ (2 ^ a * M * w) ^ a := by
  classical
  have h := card_fullyCliqueSensitive_evalTrees_supset_le (a := a) F hw x a ∅ (by simp)
  simpa only [empty_subset, true_and] using h

/-- **Pair counting bound**: for any tuple of `M` decision trees of depth at most `w`, the number
of pairs `(B, C)` of fully clique-sensitive sets of sizes `a` and `b` in any fixed base graph `x`
is at most `(2 ^ a * M * w) ^ a * (2 ^ b * M * w) ^ b`. -/
theorem card_fullyCliqueSensitive_evalTrees_pair_le {M w : ℕ}
    (F : Fin M → DecisionTree (Fin (edgeCount n)) Bool) (hw : ∀ m, (F m).depth ≤ w)
    (x : BitString (edgeCount n)) (a b : ℕ) :
    #{p ∈ (univ : Finset (Fin n)).powersetCard a ×ˢ (univ : Finset (Fin n)).powersetCard b |
        IsFullyCliqueSensitive (evalTrees F) x p.1 ∧
          IsFullyCliqueSensitive (evalTrees F) x p.2} ≤
      (2 ^ a * M * w) ^ a * (2 ^ b * M * w) ^ b := by
  classical
  have hprod :
      {p ∈ (univ : Finset (Fin n)).powersetCard a ×ˢ (univ : Finset (Fin n)).powersetCard b |
          IsFullyCliqueSensitive (evalTrees F) x p.1 ∧
            IsFullyCliqueSensitive (evalTrees F) x p.2} =
      {B ∈ (univ : Finset (Fin n)).powersetCard a | IsFullyCliqueSensitive (evalTrees F) x B} ×ˢ
        {C ∈ (univ : Finset (Fin n)).powersetCard b |
          IsFullyCliqueSensitive (evalTrees F) x C} := by
    ext ⟨B, C⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hprod, card_product]
  exact Nat.mul_le_mul (card_fullyCliqueSensitive_evalTrees_le F hw x a)
    (card_fullyCliqueSensitive_evalTrees_le F hw x b)

end DecisionTreeBound

end Cslib.Circuits.Boolean.RossmanKClique
