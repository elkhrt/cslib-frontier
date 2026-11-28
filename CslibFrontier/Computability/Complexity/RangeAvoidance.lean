/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Computability.Complexity.ObliviousSymmetric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Range Avoidance and Single-Valued Symmetric Search Algorithms

This module defines the Range Avoidance predicate `Avoids` on expanding De Morgan Boolean circuits
and general bitstring maps, proves totality via the pigeonhole principle together with sharpness
for non-expanding circuits, defines single-valued `FS₂P` search algorithms (both in the symmetric
`∃ π₂ ∀ π₁` formulation and the weaker `∀ π₁ ∃ π₂` literal quantifier order), and proves uniqueness
and separation between the two quantifier orders, all under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.Avoids`: a bitstring `y : Fin k → Bool` lies outside the range of a
  Boolean circuit `C : Circuit Boolean.signature m k`.
* `CslibFrontier.Complexity.AvoidsMap`: a bitstring `y : List Bool` of length `k` lies outside the
  image of `G : List Bool → List Bool` on length-`m` inputs.
* `CslibFrontier.Complexity.IsSingleValuedFS2P`: single-valued symmetric two-prover search
  specification with an irrefutable soundness witness `∃ π₂ ∀ π₁`.
* `CslibFrontier.Complexity.IsSingleValuedFS2PLiteral`: weaker `∀ π₁ ∃ π₂` quantifier order.

## Main results

* `CslibFrontier.Complexity.avoids_iff_notMem_range`: `Avoids C y ↔ y ∉ Set.range (C.eval ...)`.
* `CslibFrontier.Complexity.exists_avoids_of_lt`: every expanding circuit (`m < k`) has a
  range-avoiding output (`Avoids C y`).
* `CslibFrontier.Complexity.not_exists_avoids_id`: the identity circuit on `m` bits has no
  range-avoiding output, showing sharpness of `m < k`.
* `CslibFrontier.Complexity.IsSingleValuedFS2P.unique`: the output `y` of a single-valued `FS₂P`
  algorithm is unique.
* `CslibFrontier.Complexity.IsSingleValuedFS2P.toLiteral` and
`CslibFrontier.Complexity.exists_literal_not_symmetric`: the symmetric `∃ π₂ ∀ π₁` condition
strictly implies the `∀ π₁ ∃ π₂` quantifier order.
-/

namespace CslibFrontier.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

public section

/-! ### Range Avoidance predicates and pigeonhole totality -/

/-- A string `y : Fin k → Bool` **avoids the range** of a Boolean circuit
`C : Circuit Boolean.signature m k` when no input `x : Fin m → Bool` maps to `y`. -/
@[expose] def Avoids {m k : ℕ} (C : Circuit Boolean.signature m k) (y : Fin k → Bool) : Prop :=
  ∀ x : Fin m → Bool, C.eval Boolean.interpretation x ≠ y

/-- Characterization of `Avoids` via non-membership in `Set.range`. -/
theorem avoids_iff_notMem_range {m k : ℕ} {C : Circuit Boolean.signature m k} {y : Fin k → Bool} :
    Avoids C y ↔ y ∉ Set.range (C.eval Boolean.interpretation) := by
  simp only [Avoids, Set.mem_range, not_exists]

/-- A list `y : List Bool` of length `k` avoids the image of a bitstring map `G` on length-`m`
bitstrings. -/
@[expose] def AvoidsMap (m k : ℕ) (G : List Bool → List Bool) (y : List Bool) : Prop :=
  y.length = k ∧ ∀ x : List Bool, x.length = m → G x ≠ y

/-- Agreement between `Avoids` on circuits and `AvoidsMap` on their list-level evaluators. -/
theorem avoidsMap_of_avoids {m k : ℕ} {C : Circuit Boolean.signature m k}
    {G : List Bool → List Bool}
    (hG : ∀ x : Fin m → Bool, G (List.ofFn x) = List.ofFn (C.eval Boolean.interpretation x))
    {y : List Bool} (hy_len : y.length = k)
    (hy : Avoids C (BitString.ofList k y)) :
    AvoidsMap m k G y := by
  refine ⟨hy_len, fun x hx hEq => ?_⟩
  have hx_of : List.ofFn (BitString.ofList m x) = x := by
    rw [BitString.ofFn_ofList_eq_take, List.take_append, List.take_of_length_le hx.le]
    simp [hx]
  have h1 := hG (BitString.ofList m x)
  rw [hx_of, hEq] at h1
  apply hy (BitString.ofList m x)
  funext j
  have hget := congrArg (fun l => l.getD j.val false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val < y.length),
    List.getElem?_eq_getElem (by simp : j.val < (List.ofFn (C.eval Boolean.interpretation
      (BitString.ofList m x))).length),
    List.getElem_ofFn, Option.getD_some] at hget
  have hbl : BitString.ofList k y j = y[j.val]'(by omega) := by
    simp [BitString.ofList, show j.val < y.length by omega]
  rw [hbl, hget]

/-- **Pigeonhole totality of Range Avoidance**: every expanding Boolean circuit (`m < k`) admits
at least one range-avoiding output `y : Fin k → Bool`. -/
theorem exists_avoids_of_lt {m k : ℕ} (hmk : m < k) (C : Circuit Boolean.signature m k) :
    ∃ y : Fin k → Bool, Avoids C y := by
  classical
  have hcard_lt : Fintype.card (Fin m → Bool) < Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hmk
  have hrange_le : (Finset.univ.image (C.eval Boolean.interpretation)).card ≤
      Fintype.card (Fin m → Bool) :=
    Finset.card_image_le
  have hne : (Finset.univ \ Finset.univ.image (C.eval Boolean.interpretation)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : Finset.univ.image (C.eval Boolean.interpretation) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ]
    omega
  obtain ⟨y, hy⟩ := hne
  refine ⟨y, fun x hx => ?_⟩
  have hmem : y ∈ Finset.univ.image (C.eval Boolean.interpretation) :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  exact (Finset.mem_sdiff.mp hy).2 hmem

/-- The identity circuit on `m` bits admits no range-avoiding output. -/
@[simp] theorem not_avoids_id {m : ℕ} (y : Fin m → Bool) :
    ¬ Avoids (Circuit.id Boolean.signature m) y :=
  fun hy => hy y (by simp [Circuit.id])

/-- **Sharpness of expansion**: the identity circuit `Circuit.id` (`m = k`) is surjective, so no
string avoids its range. -/
theorem not_exists_avoids_id (m : ℕ) :
    ¬ ∃ y : Fin m → Bool, Avoids (Circuit.id Boolean.signature m) y := by
  rintro ⟨y, hy⟩
  exact not_avoids_id y hy

/-- The identity bitstring map admits no range-avoiding output of the same length. -/
@[simp] theorem not_avoidsMap_id (m : ℕ) (y : List Bool) : ¬ AvoidsMap m m id y :=
  fun ⟨hlen, hall⟩ => hall y hlen rfl

/-- Every circuit with `m = 0` inputs and `1` output has a unique range-avoiding bit, namely the
negation of its sole output value. -/
theorem avoids_zero_one (C : Circuit Boolean.signature 0 1) :
    Avoids C (fun _ => !C.eval Boolean.interpretation Fin.elim0 0) := by
  intro x hEq
  have hx : x = Fin.elim0 := funext fun i => i.elim0
  subst hx
  have h0 := congrFun hEq 0
  exact Bool.not_ne_self _ h0.symm

/-! ### Single-valued `FS₂P` search algorithms and quantifier-order comparison -/

/-- **Single-valued `FS₂P` specification (symmetric form)**: on input `x` with witness length `ℓ`,
there exists an irrefutable prover witness `π₁` forcing `V (x, π₁, π₂) = some y` for every `π₂`,
and an irrefutable refuter witness `π₂` forcing `V (x, π₁, π₂) ∈ {some y, none}` for every `π₁`. -/
@[expose] def IsSingleValuedFS2P (ℓ : ℕ)
    (V : List Bool × List Bool × List Bool → Option (List Bool)) (x y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ ∧
    ∀ π₂ : List Bool, π₂.length = ℓ → V (x, π₁, π₂) = some y) ∧
  (∃ π₂ : List Bool, π₂.length = ℓ ∧
    ∀ π₁ : List Bool, π₁.length = ℓ → V (x, π₁, π₂) = some y ∨ V (x, π₁, π₂) = none)

/-- **Weaker `∀ π₁ ∃ π₂` literal quantifier order** for single-valued `FS₂P` output checking. -/
@[expose] def IsSingleValuedFS2PLiteral (ℓ : ℕ)
    (V : List Bool × List Bool × List Bool → Option (List Bool)) (x y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ ∧
    ∀ π₂ : List Bool, π₂.length = ℓ → V (x, π₁, π₂) = some y) ∧
  (∀ π₁ : List Bool, π₁.length = ℓ → ∃ π₂ : List Bool, π₂.length = ℓ ∧
    (V (x, π₁, π₂) = some y ∨ V (x, π₁, π₂) = none))

/-- A single-valued `FS₂P` verifier (in either the symmetric or literal form) outputs at most one
canonical string `y` on any fixed input `x`. -/
theorem IsSingleValuedFS2PLiteral.unique {ℓ : ℕ}
    {V : List Bool × List Bool × List Bool → Option (List Bool)} {x y₁ y₂ : List Bool}
    (h₁ : IsSingleValuedFS2PLiteral ℓ V x y₁) (h₂ : IsSingleValuedFS2PLiteral ℓ V x y₂) :
    y₁ = y₂ := by
  obtain ⟨π₁, hπ₁, hval₁⟩ := h₁.1
  obtain ⟨π₂, hπ₂, hval₂⟩ := h₂.2 π₁ hπ₁
  have hv := hval₁ π₂ hπ₂
  rw [hv] at hval₂
  rcases hval₂ with hEq | hNone
  · exact Option.some.inj hEq
  · exact nomatch hNone

/-- Symmetric single-valued `FS₂P` implies the weaker `∀ π₁ ∃ π₂` condition. -/
theorem IsSingleValuedFS2P.toLiteral {ℓ : ℕ}
    {V : List Bool × List Bool × List Bool → Option (List Bool)} {x y : List Bool}
    (h : IsSingleValuedFS2P ℓ V x y) : IsSingleValuedFS2PLiteral ℓ V x y :=
  ⟨h.1, fun π₁ hπ₁ => let ⟨π₂, hπ₂, hall⟩ := h.2; ⟨π₂, hπ₂, hall π₁ hπ₁⟩⟩

/-- The canonical output of a symmetric single-valued `FS₂P` verifier is unique. -/
theorem IsSingleValuedFS2P.unique {ℓ : ℕ}
    {V : List Bool × List Bool × List Bool → Option (List Bool)} {x y₁ y₂ : List Bool}
    (h₁ : IsSingleValuedFS2P ℓ V x y₁) (h₂ : IsSingleValuedFS2P ℓ V x y₂) :
    y₁ = y₂ :=
  h₁.toLiteral.unique h₂.toLiteral

/-- The everywhere-`none` verifier satisfies neither `IsSingleValuedFS2P` nor its literal form. -/
@[simp] theorem not_isSingleValuedFS2PLiteral_none (ℓ : ℕ) (x y : List Bool) :
    ¬ IsSingleValuedFS2PLiteral ℓ (fun _ => none) x y := by
  rintro ⟨⟨π₁, _, hall⟩, _⟩
  exact nomatch hall (List.replicate ℓ false) List.length_replicate

/-- The everywhere-`none` verifier does not satisfy `IsSingleValuedFS2P`. -/
@[simp] theorem not_isSingleValuedFS2P_none (ℓ : ℕ) (x y : List Bool) :
    ¬ IsSingleValuedFS2P ℓ (fun _ => none) x y :=
  fun h => not_isSingleValuedFS2PLiteral_none ℓ x y h.toLiteral

/-- **Strict separation between `∃ π₂ ∀ π₁` and `∀ π₁ ∃ π₂`**: there exists a verifier `V`
satisfying `IsSingleValuedFS2PLiteral 2 V [] [true]` that admits no single universal refuter
witness `π₂` (`¬ IsSingleValuedFS2P 2 V [] [true]`). -/
theorem exists_literal_not_symmetric :
    ∃ V : List Bool × List Bool × List Bool → Option (List Bool),
      IsSingleValuedFS2PLiteral 2 V [] [true] ∧ ¬ IsSingleValuedFS2P 2 V [] [true] := by
  let V : List Bool × List Bool × List Bool → Option (List Bool) := fun p =>
    if p.2.1 = [false, false] then some [true]
    else if p.2.2 = p.2.1 then none
    else some [false]
  refine ⟨V, ⟨⟨[false, false], rfl, fun _ _ => by simp [V]⟩, fun π₁ hπ₁ => ?_⟩, ?_⟩
  · refine ⟨π₁, hπ₁, ?_⟩
    by_cases h : π₁ = [false, false]
    · exact Or.inl (by simp [V, h])
    · exact Or.inr (by simp [V, h])
  · rintro ⟨_, ⟨π₂, hπ₂, hall⟩⟩
    by_cases h : π₂ = [true, false]
    · have bad := hall [true, true] rfl
      simp [V, h] at bad
    · have bad := hall [true, false] rfl
      simp [V, h] at bad

end

end CslibFrontier.Complexity
