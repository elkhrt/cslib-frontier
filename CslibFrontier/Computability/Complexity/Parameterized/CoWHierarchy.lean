-- upstream: candidate
module

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP

/-!
# The `coW`-Hierarchy and `coW[t]`-Hardness

This module defines the complementary parameterized complexity classes `coW[t]` and
`coW[t]`-hardness under fixed-parameter tractable many-one reductions (`FPTReducible`).

A parameterized problem `(A, κ)` belongs to `coW[t]` if its complement `Aᶜ` belongs to `W[t]`, and a
problem `(B, κ_B)` is `coW[t]`-hard if every problem in `coW[t]` fpt-reduces to `B` — equivalently,
every problem in `W[t]` fpt-reduces to `Bᶜ`.

## Main definitions

* `CslibFrontier.Complexity.coW`: the parameterized class `coW[t]` of complements of `W[t]`
  problems.
* `CslibFrontier.Complexity.coWHard`: hardness for `coW[t]` under `FPTReducible`.

## Main results

* `CslibFrontier.Complexity.coWHard_iff_wHard_compl`: `B` is `coW[t]`-hard iff `Bᶜ` is
  `W[t]`-hard.
* `CslibFrontier.Complexity.coWHard_of_fptReducible_compl`: an fpt-reduction from a `W[t]`-hard
  problem `A` to `Bᶜ` establishes `coW[t]`-hardness of `B`.
* `CslibFrontier.Complexity.fpt_subset_coW`: `FPT ⊆ coW[t]` for every `t`.
* `CslibFrontier.Complexity.coW_subset_xp`: `coW[t] ⊆ XP` for every `t`.
* `CslibFrontier.Complexity.w_eq_fpt_of_coWHard_mem_fpt`: if a `coW[t]`-hard problem belongs to
  `FPT`, then `W[t] = FPT` and `coW[t] = FPT`.
* `CslibFrontier.Complexity.compl_clique_coWHard`: the complement of parameterized `Clique` is
  `coW[1]`-hard.
-/

public section

namespace CslibFrontier.Complexity

open Cslib.Complexity

/-- The parameterized complexity class `coW[t]`: a problem `A` with encoding `enc` and parameter
`κ` lies in `coW t enc κ` when its complement `Aᶜ` lies in `W t enc κ`. -/
def coW (t : ℕ) {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | Aᶜ ∈ W t enc κ}

/-- Membership characterization for `coW[t]`. -/
@[simp]
theorem mem_coW {t : ℕ} {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    A ∈ coW t enc κ ↔ Aᶜ ∈ W t enc κ :=
  Iff.rfl

/-- Complement duality: `Aᶜ ∈ coW[t]` iff `A ∈ W[t]`. -/
theorem compl_mem_coW_iff {t : ℕ} {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    Aᶜ ∈ coW t enc κ ↔ A ∈ W t enc κ := by
  simp [coW]

/-- `coW[t]` is closed downwards under fixed-parameter tractable many-one reductions. -/
theorem mem_coW_of_fptReducible {t : ℕ} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hAB : FPTReducible encA encB κA κB A B) (hB : B ∈ coW t encB κB) :
    A ∈ coW t encA κA :=
  hAB.compl.mem_W hB

/-- Monotonicity of the `coW`-hierarchy in the weft `t`. -/
@[gcongr]
theorem coW_mono {t t' : ℕ} {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} (h : t ≤ t') :
    coW t enc κ ⊆ coW t' enc κ :=
  fun _ hA ↦ W_mono h hA

/-- `FPT` is contained in `coW[t]` for every `t : ℕ`. -/
theorem fpt_subset_coW (t : ℕ) {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} :
    FPT enc κ ⊆ coW t enc κ :=
  fun _ hA ↦ FPT_subset_W t (compl_mem_FPT hA)

/-- Every problem in `coW[t]` belongs to `XP`. -/
theorem coW_subset_xp (t : ℕ) {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} :
    coW t enc κ ⊆ XP enc κ := by
  intro A hA
  have hAc : Aᶜ ∈ XP enc κ := W_subset_XP t hA
  simpa using compl_mem_XP hAc

/-- A parameterized problem `(B, κ)` with encoding `enc` is `coW[t]`-hard if every problem in
`coW[t]` (with any encoding and parameter) is `FPTReducible` to `B`. -/
abbrev coWHard (t : ℕ) {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard (@coW t) enc κ B

/-- A problem `B` is `coW[t]`-hard if and only if its complement `Bᶜ` is `W[t]`-hard. -/
theorem coWHard_iff_wHard_compl {t : ℕ} {β : Type} {enc : β ↪ List Bool} {κ : β → ℕ}
    {B : Set β} :
    coWHard t enc κ B ↔ WHard t enc κ Bᶜ := by
  constructor
  · intro h α encA κA A hA
    have hred := h encA κA Aᶜ (by simpa using hA)
    simpa using hred.compl
  · intro h α encA κA A hA
    have hred := h encA κA Aᶜ hA
    simpa using hred.compl

/-- Complement of a `W[t]`-hard problem is `coW[t]`-hard. -/
theorem coWHard_compl_of_wHard {t : ℕ} {β : Type} {enc : β ↪ List Bool} {κ : β → ℕ}
    {B : Set β} (h : WHard t enc κ B) :
    coWHard t enc κ Bᶜ :=
  coWHard_iff_wHard_compl.mpr (by simpa using h)

/-- Standard reduction template for `coW[t]`-hardness: if `A` is `W[t]`-hard and fpt-reduces to
`Bᶜ` (i.e., YES-instances of `A` correspond to NO-instances of `B`), then `B` is `coW[t]`-hard. -/
theorem coWHard_of_fptReducible_compl {t : ℕ} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hA : WHard t encA κA A) (hred : FPTReducible encA encB κA κB A Bᶜ) :
    coWHard t encB κB B :=
  coWHard_iff_wHard_compl.mpr (hA.trans hred)

/-- If any `coW[t]`-hard problem lies in `FPT`, then `W[t]` collapses to `FPT`. -/
theorem w_eq_fpt_of_coWHard_mem_fpt {t : ℕ} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {B : Set β}
    (hHard : coWHard t encB κB B) (hFPT : B ∈ FPT encB κB) :
    W t encA κA = FPT encA κA :=
  Set.Subset.antisymm
    ((coWHard_iff_wHard_compl.mp hHard).subset_FPT (compl_mem_FPT hFPT))
    (FPT_subset_W t)

/-- If any `coW[t]`-hard problem lies in `FPT`, then `coW[t]` collapses to `FPT`. -/
theorem coW_eq_fpt_of_coWHard_mem_fpt {t : ℕ} {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {B : Set β}
    (hHard : coWHard t encB κB B) (hFPT : B ∈ FPT encB κB) :
    coW t encA κA = FPT encA κA :=
  Set.Subset.antisymm (hHard.subset_FPT hFPT) (fpt_subset_coW t)

/-- The complement of parameterized `Clique` (testing absence of an `m`-clique, parameterized by
`m`) is `coW[1]`-hard. -/
theorem compl_clique_coWHard : coWHard 1 encCliqueInstance (·.m) Cliqueᶜ :=
  coWHard_compl_of_wHard Clique_wHard

end CslibFrontier.Complexity
