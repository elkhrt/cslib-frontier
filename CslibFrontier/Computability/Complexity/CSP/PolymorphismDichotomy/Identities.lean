/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CSP.PolymorphismDichotomy.Clones
public import CslibFrontier.Logics.BooleanClone.Classification
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Algebraic Polymorphism Identities, Clone Homomorphisms, and Structural Theorems

This module develops the algebraic polymorphism conditions governing finite-domain constraint
satisfaction complexity:

* Core polymorphism identities: idempotence (`IsIdempotent`), projections (`IsProjection`),
  essential unarity (`IsEssentiallyUnary`), semilattice (`IsSemilattice`), majority (`IsMajority`),
  near-unanimity (`IsNearUnanimity`), weak near-unanimity (`IsWNU`), Maltsev (`IsMaltsev`),
  4-ary and 6-ary Siggers (`IsSiggers4`, `IsSiggers6`), and Taylor (`IsTaylor`).
* Explicit equational implications and clone term constructions:
  `Majority ↔ NU₃ → NUₘ → WNUₘ → Taylor`, `Semilattice → WNU₂`, `Semilattice → Siggers₄`,
  `Maltsev → Siggers₄ → Siggers₆ → Taylor`, `WNU₂ → Siggers₆`, and the generation of an
  `(|D| + 1)`-ary WNU from the affine Maltsev operation `x - y + z` on any finite abelian group.
* Separation from projection clones: no Taylor operation (hence no Siggers, WNU, Maltsev,
  majority, or semilattice operation) is essentially unary on any nontrivial domain.
* Functorial preservation of all height-1 / linear identities along clone homomorphisms and
  multi-dimensional pp-interpretations.
* Structural consequences for invariant relations: Maltsev rectangularity (difunctionality),
  the Baker–Pixley theorem for near-unanimity and majority polymorphisms, and the 3-consistency
  extension lemma for majority-preserved binary constraint networks.
* Complete equivalence on the Boolean domain: for any Boolean clone `C`, its idempotent subclone
  satisfies `HasTaylor ↔ HasSiggers4 ↔ HasSiggers6 ↔ HasWNU ↔ ¬ IsProjectionClone`.

## Main definitions

* `Cslib.Complexity.CSP.IsIdempotent`, `Cslib.Complexity.CSP.IsProjection`,
  `Cslib.Complexity.CSP.IsEssentiallyUnary`, `Cslib.Complexity.CSP.IsProjectionClone`.
* `Cslib.Complexity.CSP.IsSemilattice`, `Cslib.Complexity.CSP.IsMajority`,
  `Cslib.Complexity.CSP.IsNearUnanimity`, `Cslib.Complexity.CSP.IsWNU`,
  `Cslib.Complexity.CSP.IsMaltsev`, `Cslib.Complexity.CSP.IsSiggers4`,
  `Cslib.Complexity.CSP.IsSiggers6`, `Cslib.Complexity.CSP.IsTaylor`.
* `Cslib.Complexity.CSP.Clone.HasSemilattice`, `Cslib.Complexity.CSP.Clone.HasMajority`,
  `Cslib.Complexity.CSP.Clone.HasNearUnanimity`, `Cslib.Complexity.CSP.Clone.HasWNU`,
  `Cslib.Complexity.CSP.Clone.HasMaltsev`, `Cslib.Complexity.CSP.Clone.HasSiggers4`,
  `Cslib.Complexity.CSP.Clone.HasSiggers6`, `Cslib.Complexity.CSP.Clone.HasTaylor`.

## Main results

* `Cslib.Complexity.CSP.Clone.hasSiggers4_of_hasMaltsev`,
  `Cslib.Complexity.CSP.Clone.hasSiggers4_of_hasSemilattice`,
  `Cslib.Complexity.CSP.Clone.hasSiggers6_of_hasSiggers4`,
  `Cslib.Complexity.CSP.Clone.hasNearUnanimity_succ`.
* `Cslib.Complexity.CSP.IsTaylor.not_isEssentiallyUnary`,
  `Cslib.Complexity.CSP.IsProjectionClone.not_hasTaylor`.
* `Cslib.Complexity.CSP.CloneHom.map_minor_eq`: preservation of arbitrary height-1 identities.
* `Cslib.Complexity.CSP.IsMaltsev.rectangular`: difunctionality of Maltsev-invariant binary
  relations.
* `Cslib.Complexity.CSP.IsNearUnanimity.bakerPixley`,
  `Cslib.Complexity.CSP.IsMajority.bakerPixley`,
  `Cslib.Complexity.CSP.IsMajority.exists_common_extension`.
* `Cslib.Complexity.CSP.Clone.boolean_idem_identities_iff`: complete Boolean equivalence of
  Taylor, 4-ary Siggers, 6-ary Siggers, WNU, and non-projection idempotent clones.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic

variable {D D₁ D₂ : Type*}

/-! ### Core algebraic identities on finitary operations -/

/-- An operation is idempotent if `f(x, …, x) = x` for all `x`. -/
@[expose] def IsIdempotent {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  ∀ x : D, f (fun _ => x) = x

/-- An operation is a coordinate projection if it returns a fixed input coordinate. -/
@[expose] def IsProjection {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  ∃ i : Fin m, ∀ a, f a = a i

/-- An operation is essentially unary if it depends on at most one coordinate. -/
@[expose] def IsEssentiallyUnary {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  ∃ i : Fin m, ∃ u : D → D, ∀ a, f a = u (a i)

/-- A clone is a projection clone if every operation in it is a coordinate projection. -/
@[expose] def IsProjectionClone (C : Clone D) : Prop :=
  ∀ m, ∀ f ∈ C.ops m, IsProjection f

/-- A binary semilattice operation: idempotent, commutative, and associative. -/
@[expose] def IsSemilattice (f : (Fin 2 → D) → D) : Prop :=
  IsIdempotent f ∧
  (∀ x y : D, f ![x, y] = f ![y, x]) ∧
  (∀ x y z : D, f ![f ![x, y], z] = f ![x, f ![y, z]])

/-- A ternary majority operation: `f(x, x, y) = f(x, y, x) = f(y, x, x) = x`. -/
@[expose] def IsMajority (f : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, f ![x, x, y] = x ∧ f ![x, y, x] = x ∧ f ![y, x, x] = x

/-- An `m`-ary near-unanimity (`NU`) operation (`m ≥ 3`): returning `x` whenever at most one
coordinate differs from `x`. -/
@[expose] def IsNearUnanimity {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  3 ≤ m ∧ ∀ x y : D, ∀ i : Fin m, f (Function.update (fun _ => x) i y) = x

/-- An `m`-ary weak near-unanimity (`WNU`) operation (`m ≥ 2`): idempotent, with
`f(y, x, …, x) = f(x, y, x, …, x) = … = f(x, …, x, y)`. -/
@[expose] def IsWNU {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  2 ≤ m ∧ IsIdempotent f ∧
  ∀ x y : D, ∀ i j : Fin m,
    f (Function.update (fun _ => x) i y) = f (Function.update (fun _ => x) j y)

/-- A ternary Maltsev operation: `p(x, y, y) = x` and `p(x, x, y) = y`. -/
@[expose] def IsMaltsev (f : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, f ![x, y, y] = x ∧ f ![x, x, y] = y

/-- A 4-ary Siggers operation: idempotent and satisfying `s(a, r, e, a) = s(r, a, r, e)`. -/
@[expose] def IsSiggers4 (f : (Fin 4 → D) → D) : Prop :=
  IsIdempotent f ∧ ∀ a r e : D, f ![a, r, e, a] = f ![r, a, r, e]

/-- A 6-ary Siggers operation: idempotent and satisfying
`s(x, y, x, z, y, z) = s(y, x, z, x, z, y)`. -/
@[expose] def IsSiggers6 (f : (Fin 6 → D) → D) : Prop :=
  IsIdempotent f ∧ ∀ x y z : D, f ![x, y, x, z, y, z] = f ![y, x, z, x, z, y]

/-- An `m`-ary Taylor operation: idempotent, and for every coordinate `i : Fin m` there exist two
binary patterns `u, v : Fin m → Bool` differing at `i` on which `f` agrees identically. -/
@[expose] def IsTaylor {m : ℕ} (f : (Fin m → D) → D) : Prop :=
  IsIdempotent f ∧
  ∀ i : Fin m, ∃ u v : Fin m → Bool, u i ≠ v i ∧
    ∀ x y : D, f (fun j => if u j then x else y) = f (fun j => if v j then x else y)

/-! ### Clone-level algebraic properties -/

namespace Clone

/-- A clone has a semilattice operation. -/
@[expose] def HasSemilattice (C : Clone D) : Prop :=
  ∃ f ∈ C.ops 2, IsSemilattice f

/-- A clone has a majority operation. -/
@[expose] def HasMajority (C : Clone D) : Prop :=
  ∃ f ∈ C.ops 3, IsMajority f

/-- A clone has an `m`-ary near-unanimity operation. -/
@[expose] def HasNearUnanimity (C : Clone D) (m : ℕ) : Prop :=
  ∃ f ∈ C.ops m, IsNearUnanimity f

/-- A clone has a weak near-unanimity (`WNU`) operation of some arity `m ≥ 2`. -/
@[expose] def HasWNU (C : Clone D) : Prop :=
  ∃ m, ∃ f ∈ C.ops m, IsWNU f

/-- A clone has a Maltsev operation. -/
@[expose] def HasMaltsev (C : Clone D) : Prop :=
  ∃ f ∈ C.ops 3, IsMaltsev f

/-- A clone has a 4-ary Siggers operation. -/
@[expose] def HasSiggers4 (C : Clone D) : Prop :=
  ∃ f ∈ C.ops 4, IsSiggers4 f

/-- A clone has a 6-ary Siggers operation. -/
@[expose] def HasSiggers6 (C : Clone D) : Prop :=
  ∃ f ∈ C.ops 6, IsSiggers6 f

/-- A clone has a Taylor operation of some arity. -/
@[expose] def HasTaylor (C : Clone D) : Prop :=
  ∃ m, ∃ f ∈ C.ops m, IsTaylor f

end Clone

/-! ### Basic properties and equational implications -/

/-- Every projection is essentially unary. -/
theorem IsProjection.isEssentiallyUnary {m : ℕ} {f : (Fin m → D) → D} (h : IsProjection f) :
    IsEssentiallyUnary f := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, id, hi⟩

/-- An idempotent essentially unary operation is a projection. -/
theorem IsEssentiallyUnary.isProjection {m : ℕ} {f : (Fin m → D) → D}
    (h : IsEssentiallyUnary f) (hid : IsIdempotent f) : IsProjection f := by
  obtain ⟨i, u, hu⟩ := h
  refine ⟨i, fun a => ?_⟩
  exact (hu a).trans ((hu (fun _ => a i)).symm.trans (hid (a i)))

/-- A clone is a projection clone iff it equals `Clone.projClone D`. -/
theorem isProjectionClone_iff_eq_projClone (C : Clone D) :
    IsProjectionClone C ↔ C = Clone.projClone D := by
  constructor
  · intro h
    ext n f
    constructor
    · intro hf
      obtain ⟨i, hi⟩ := h n f hf
      exact ⟨i, funext hi⟩
    · rintro ⟨i, rfl⟩
      exact C.projection i
  · rintro rfl m f ⟨i, rfl⟩
    exact ⟨i, fun _ => rfl⟩

/-- Every majority operation is idempotent. -/
theorem IsMajority.isIdempotent {f : (Fin 3 → D) → D} (h : IsMajority f) : IsIdempotent f := by
  intro x
  have hconst : (fun _ : Fin 3 => x) = ![x, x, x] := by
    funext i; fin_cases i <;> rfl
  rw [hconst]
  exact (h x x).1

/-- Every near-unanimity operation is idempotent. -/
theorem IsNearUnanimity.isIdempotent {m : ℕ} {f : (Fin m → D) → D}
    (h : IsNearUnanimity f) : IsIdempotent f := by
  intro x
  have hm : 3 ≤ m := h.1
  let i₀ : Fin m := ⟨0, by omega⟩
  have hupd : Function.update (fun _ : Fin m => x) i₀ x = fun _ => x := by
    funext j; simp [Function.update]
  simpa only [hupd] using h.2 x x i₀

/-- Every Maltsev operation is idempotent. -/
theorem IsMaltsev.isIdempotent {f : (Fin 3 → D) → D} (h : IsMaltsev f) : IsIdempotent f := by
  intro x
  have hconst : (fun _ : Fin 3 => x) = ![x, x, x] := by
    funext i; fin_cases i <;> rfl
  rw [hconst]
  exact (h x x).1

/-- Ternary near-unanimity is equivalent to majority. -/
theorem isMajority_iff_isNearUnanimity_three {f : (Fin 3 → D) → D} :
    IsMajority f ↔ IsNearUnanimity f := by
  constructor
  · intro h
    refine ⟨le_rfl, fun x y i => ?_⟩
    fin_cases i
    · convert (h x y).2.2 using 2; funext j; fin_cases j <;> rfl
    · convert (h x y).2.1 using 2; funext j; fin_cases j <;> rfl
    · convert (h x y).1 using 2; funext j; fin_cases j <;> rfl
  · intro h x y
    refine ⟨?_, ?_, ?_⟩
    · convert h.2 x y 2 using 2; funext j; fin_cases j <;> rfl
    · convert h.2 x y 1 using 2; funext j; fin_cases j <;> rfl
    · convert h.2 x y 0 using 2; funext j; fin_cases j <;> rfl

/-- Every near-unanimity operation is a weak near-unanimity operation. -/
theorem IsNearUnanimity.isWNU {m : ℕ} {f : (Fin m → D) → D} (h : IsNearUnanimity f) :
    IsWNU f :=
  ⟨by have := h.1; omega, h.isIdempotent, fun x y i j => (h.2 x y i).trans (h.2 x y j).symm⟩

/-- Every majority operation is a 3-ary weak near-unanimity operation. -/
theorem IsMajority.isWNU {f : (Fin 3 → D) → D} (h : IsMajority f) : IsWNU f :=
  (isMajority_iff_isNearUnanimity_three.mp h).isWNU

/-- Every semilattice operation is a binary weak near-unanimity operation. -/
theorem IsSemilattice.isWNU {f : (Fin 2 → D) → D} (h : IsSemilattice f) : IsWNU f := by
  refine ⟨le_rfl, h.1, fun x y i j => ?_⟩
  have h0 : Function.update (fun _ : Fin 2 => x) 0 y = ![y, x] := by
    funext k; fin_cases k <;> rfl
  have h1 : Function.update (fun _ : Fin 2 => x) 1 y = ![x, y] := by
    funext k; fin_cases k <;> rfl
  fin_cases i <;> fin_cases j
  · rfl
  · change f (Function.update (fun _ : Fin 2 => x) 0 y) =
      f (Function.update (fun _ : Fin 2 => x) 1 y)
    rw [h0, h1, h.2.1]
  · change f (Function.update (fun _ : Fin 2 => x) 1 y) =
      f (Function.update (fun _ : Fin 2 => x) 0 y)
    rw [h0, h1, h.2.1]
  · rfl

/-- Every weak near-unanimity operation is a Taylor operation. -/
theorem IsWNU.isTaylor {m : ℕ} {f : (Fin m → D) → D} (h : IsWNU f) : IsTaylor f := by
  have hm : 2 ≤ m := h.1
  refine ⟨h.2.1, fun i => ?_⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; intro heq; have := congrArg Fin.val heq; simp at this⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  refine ⟨fun k => decide (k ≠ i), fun k => decide (k ≠ j), by simp [hij.symm], fun x y => ?_⟩
  have hu : (fun k : Fin m => if decide (k ≠ i) then x else y) =
      Function.update (fun _ => x) i y := by
    funext k; by_cases hk : k = i <;> simp [hk, Function.update]
  have hv : (fun k : Fin m => if decide (k ≠ j) then x else y) =
      Function.update (fun _ => x) j y := by
    funext k; by_cases hk : k = j <;> simp [hk, Function.update]
  rw [hu, hv]
  exact h.2.2 x y i j

/-- Every Maltsev operation is a 3-ary Taylor operation. -/
theorem IsMaltsev.isTaylor {f : (Fin 3 → D) → D} (h : IsMaltsev f) : IsTaylor f := by
  refine ⟨h.isIdempotent, fun i => ?_⟩
  fin_cases i
  · refine ⟨![true, true, false], ![false, false, false], by decide, fun x y => ?_⟩
    have hl : (fun j : Fin 3 => if (![true, true, false] : Fin 3 → Bool) j then x else y) =
        ![x, x, y] := by funext j; fin_cases j <;> rfl
    have hr : (fun j : Fin 3 => if (![false, false, false] : Fin 3 → Bool) j then x else y) =
        fun _ => y := by funext j; fin_cases j <;> rfl
    rw [hl, hr, (h x y).2, h.isIdempotent]
  · refine ⟨![true, true, false], ![false, false, false], by decide, fun x y => ?_⟩
    have hl : (fun j : Fin 3 => if (![true, true, false] : Fin 3 → Bool) j then x else y) =
        ![x, x, y] := by funext j; fin_cases j <;> rfl
    have hr : (fun j : Fin 3 => if (![false, false, false] : Fin 3 → Bool) j then x else y) =
        fun _ => y := by funext j; fin_cases j <;> rfl
    rw [hl, hr, (h x y).2, h.isIdempotent]
  · refine ⟨![true, false, false], ![true, true, true], by decide, fun x y => ?_⟩
    have hl : (fun j : Fin 3 => if (![true, false, false] : Fin 3 → Bool) j then x else y) =
        ![x, y, y] := by funext j; fin_cases j <;> rfl
    have hr : (fun j : Fin 3 => if (![true, true, true] : Fin 3 → Bool) j then x else y) =
        fun _ => x := by funext j; fin_cases j <;> rfl
    rw [hl, hr, (h x y).1, h.isIdempotent]

/-- Every 4-ary Siggers operation is a 4-ary Taylor operation. -/
theorem IsSiggers4.isTaylor {f : (Fin 4 → D) → D} (h : IsSiggers4 f) : IsTaylor f := by
  refine ⟨h.1, fun i => ?_⟩
  fin_cases i
  · refine ⟨![true, false, false, true], ![false, true, false, false], by decide, fun x y => ?_⟩
    convert h.2 x y y using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, false, true], ![false, true, false, false], by decide, fun x y => ?_⟩
    convert h.2 x y y using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, true], ![false, true, false, true], by decide, fun x y => ?_⟩
    convert h.2 x y x using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, false, true], ![false, true, false, false], by decide, fun x y => ?_⟩
    convert h.2 x y y using 2 <;> (funext j; fin_cases j <;> rfl)

/-- Every 6-ary Siggers operation is a 6-ary Taylor operation. -/
theorem IsSiggers6.isTaylor {f : (Fin 6 → D) → D} (h : IsSiggers6 f) : IsTaylor f := by
  refine ⟨h.1, fun i => ?_⟩
  fin_cases i
  · refine ⟨![true, false, true, true, false, true], ![false, true, true, true, true, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y x using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, true, false, true], ![false, true, true, true, true, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y x using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, false, false, false], ![false, true, false, true, false, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y y using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, false, false, false], ![false, true, false, true, false, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y y using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, true, false, true], ![false, true, true, true, true, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y x using 2 <;> (funext j; fin_cases j <;> rfl)
  · refine ⟨![true, false, true, true, false, true], ![false, true, true, true, true, false],
      by decide, fun x y => ?_⟩
    convert h.2 x y x using 2 <;> (funext j; fin_cases j <;> rfl)

/-! ### Clone-level term constructions -/

namespace Clone

/-- Any clone with an `m`-ary near-unanimity operation also has an `(m + 1)`-ary near-unanimity
operation via `g(x₀, …, xₘ) = f(x₀, …, xₘ₋₂, f(x₁, …, xₘ))`. -/
theorem hasNearUnanimity_succ {C : Clone D} {m : ℕ} (h : C.HasNearUnanimity m) :
    C.HasNearUnanimity (m + 1) := by
  obtain ⟨f, hfC, hm, hnu⟩ := h
  let inner : (Fin (m + 1) → D) → D := fun a => f (fun j => a j.succ)
  have hinner : inner ∈ C.ops (m + 1) := C.minor hfC Fin.succ
  let args : Fin m → (Fin (m + 1) → D) → D := fun j a =>
    if hlt : j.val + 1 < m then a ⟨j.val, by omega⟩ else inner a
  have hargs (j : Fin m) : args j ∈ C.ops (m + 1) := by
    dsimp only [args]
    split_ifs with hlt
    · exact C.projection ⟨j.val, by omega⟩
    · exact hinner
  let g : (Fin (m + 1) → D) → D := fun a => f (fun j => args j a)
  refine ⟨g, C.comp hfC hargs, by omega, fun x y i => ?_⟩
  let a := Function.update (fun _ : Fin (m + 1) => x) i y
  -- Compute `inner a = x` in every case.
  have hinner_eq : inner a = x := by
    by_cases hi0 : i = 0
    · have hall : (fun j : Fin m => a j.succ) = fun _ => x := by
        funext j
        simp [a, hi0, Fin.succ_ne_zero]
      change f (fun j => a j.succ) = x
      rw [hall]
      exact (IsNearUnanimity.isIdempotent ⟨hm, hnu⟩) x
    · let i' : Fin m := i.pred hi0
      have hupd : (fun j : Fin m => a j.succ) = Function.update (fun _ => x) i' y := by
        funext j
        by_cases hj : j = i'
        · subst hj
          simp [a, i', Function.update]
        · have hne : j.succ ≠ i := fun heq => hj (by
            apply Fin.ext
            have := congrArg Fin.val heq
            simp only [Fin.val_succ] at this
            simp only [i', Fin.val_pred]
            omega)
          simp [a, hj, hne, Function.update]
      change f (fun j => a j.succ) = x
      rw [hupd]
      exact hnu x y i'
  -- Compute `g a = x` depending on whether `i.val + 1 < m`.
  by_cases hi : i.val + 1 < m
  · let k : Fin m := ⟨i.val, by omega⟩
    have hvec : (fun j : Fin m => args j a) = Function.update (fun _ => x) k y := by
      funext j
      dsimp only [args]
      split_ifs with hlt
      · by_cases hjk : j = k
        · subst hjk
          simp [a, k, Function.update]
        · have hne : (⟨j.val, by omega⟩ : Fin (m + 1)) ≠ i := fun heq =>
            hjk (Fin.ext (by
              have hval : j.val = i.val := congrArg Fin.val heq
              simpa [k] using hval))
          simp [a, hjk, hne, Function.update]
      · have hjk : j ≠ k := fun heq => hlt (by rw [heq]; exact hi)
        simp [hjk, hinner_eq, Function.update]
    change f (fun j => args j a) = x
    rw [hvec]
    exact hnu x y k
  · have hvec : (fun j : Fin m => args j a) = fun _ => x := by
      funext j
      dsimp only [args]
      split_ifs with hlt
      · have hne : (⟨j.val, by omega⟩ : Fin (m + 1)) ≠ i := fun heq => by
          have hval : j.val = i.val := congrArg Fin.val heq
          omega
        simp [a, hne]
      · exact hinner_eq
    change f (fun j => args j a) = x
    rw [hvec]
    exact (IsNearUnanimity.isIdempotent ⟨hm, hnu⟩) x

/-- Any clone with a majority operation has an `m`-ary near-unanimity operation for all `m ≥ 3`. -/
theorem hasNearUnanimity_of_hasMajority {C : Clone D} (h : C.HasMajority) :
    ∀ m, 3 ≤ m → C.HasNearUnanimity m := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    obtain ⟨f, hfC, hmaj⟩ := h
    exact ⟨f, hfC, isMajority_iff_isNearUnanimity_three.mp hmaj⟩
  | succ k ih =>
    exact hasNearUnanimity_succ (ih (by omega))

/-- Every clone with a Maltsev operation `p` has a 4-ary Siggers operation
`s(x₀, x₁, x₂, x₃) = p(x₂, x₀, x₃)`. -/
theorem hasSiggers4_of_hasMaltsev {C : Clone D} (h : C.HasMaltsev) : C.HasSiggers4 := by
  obtain ⟨p, hpC, hmal⟩ := h
  refine ⟨fun a => p (a ∘ (![2, 0, 3] : Fin 3 → Fin 4)), C.minor hpC ![2, 0, 3], ?_, ?_⟩
  · intro x
    exact hmal.isIdempotent x
  · intro a r e
    have hl : (![a, r, e, a] : Fin 4 → D) ∘ ![2, 0, 3] = ![e, a, a] := by
      funext i; fin_cases i <;> rfl
    have hr : (![r, a, r, e] : Fin 4 → D) ∘ ![2, 0, 3] = ![r, r, e] := by
      funext i; fin_cases i <;> rfl
    dsimp only
    rw [hl, hr, (hmal e a).1, (hmal r e).2]

/-- Every clone with a semilattice operation `f` has a 4-ary Siggers operation
`s(x₀, x₁, x₂, x₃) = f(f(x₀, x₁), f(x₂, x₃))`. -/
theorem hasSiggers4_of_hasSemilattice {C : Clone D} (h : C.HasSemilattice) : C.HasSiggers4 := by
  obtain ⟨f, hfC, hid, hcomm, hassoc⟩ := h
  let g01 : (Fin 4 → D) → D := fun a => f (a ∘ (![0, 1] : Fin 2 → Fin 4))
  let g23 : (Fin 4 → D) → D := fun a => f (a ∘ (![2, 3] : Fin 2 → Fin 4))
  let g : Fin 2 → (Fin 4 → D) → D := ![g01, g23]
  have hg (i : Fin 2) : g i ∈ C.ops 4 := by
    fin_cases i
    · exact C.minor hfC ![0, 1]
    · exact C.minor hfC ![2, 3]
  have hpair (u v : D) : f ![u, v] = f (fun i : Fin 2 => if i = 0 then u else v) := by
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨fun a => f (fun i => g i a), C.comp hfC hg, ?_, ?_⟩
  · intro x
    have h1 : g01 (fun _ => x) = x := hid x
    have h2 : g23 (fun _ => x) = x := hid x
    have hvec : (fun i : Fin 2 => g i (fun _ => x)) = fun _ => x := by
      funext i; fin_cases i <;> simp [g, h1, h2]
    dsimp only
    rw [hvec, hid]
  · intro a r e
    have eval4 (w x y z : D) :
        f (fun i => g i ![w, x, y, z]) = f ![f ![w, x], f ![y, z]] := by
      have h0 : g01 ![w, x, y, z] = f ![w, x] :=
        congrArg f (funext fun i => by fin_cases i <;> rfl)
      have h1 : g23 ![w, x, y, z] = f ![y, z] :=
        congrArg f (funext fun i => by fin_cases i <;> rfl)
      refine congrArg f (funext fun i => ?_)
      fin_cases i
      · exact h0
      · exact h1
    dsimp only
    rw [eval4 a r e a, eval4 r a r e]
    have hxx (x : D) : f ![x, x] = x := by
      have hc : (![x, x] : Fin 2 → D) = fun _ => x := by funext i; fin_cases i <;> rfl
      rw [hc, hid]
    calc
      f ![f ![a, r], f ![e, a]]
          = f ![f ![a, r], f ![a, e]] := by rw [hcomm e a]
      _ = f ![a, f ![r, f ![a, e]]] := hassoc a r (f ![a, e])
      _ = f ![a, f ![f ![r, a], e]] := by rw [← hassoc r a e]
      _ = f ![a, f ![f ![a, r], e]] := by rw [hcomm r a]
      _ = f ![f ![a, f ![a, r]], e] := (hassoc a (f ![a, r]) e).symm
      _ = f ![f ![f ![a, a], r], e] := by rw [← hassoc a a r]
      _ = f ![f ![a, r], e] := by rw [hxx a]
      _ = f ![f ![r, a], e] := by rw [hcomm a r]
      _ = f ![f ![f ![r, r], a], e] := by rw [hxx r]
      _ = f ![f ![r, f ![r, a]], e] := by rw [hassoc r r a]
      _ = f ![f ![r, f ![a, r]], e] := by rw [hcomm r a]
      _ = f ![f ![f ![r, a], r], e] := by rw [← hassoc r a r]
      _ = f ![f ![r, a], f ![r, e]] := hassoc (f ![r, a]) r e

/-- Every clone with a 4-ary Siggers operation `s` has a 6-ary Siggers operation
`s'(x₀, x₁, x₂, x₃, x₄, x₅) = s(x₀, x₁, x₅, x₂)`. -/
theorem hasSiggers6_of_hasSiggers4 {C : Clone D} (h : C.HasSiggers4) : C.HasSiggers6 := by
  obtain ⟨s, hsC, hid, hsig⟩ := h
  refine ⟨fun a => s (a ∘ (![0, 1, 5, 2] : Fin 4 → Fin 6)), C.minor hsC ![0, 1, 5, 2], ?_, ?_⟩
  · intro x
    exact hid x
  · intro x y z
    have hl : (![x, y, x, z, y, z] : Fin 6 → D) ∘ ![0, 1, 5, 2] = ![x, y, z, x] := by
      funext i; fin_cases i <;> rfl
    have hr : (![y, x, z, x, z, y] : Fin 6 → D) ∘ ![0, 1, 5, 2] = ![y, x, y, z] := by
      funext i; fin_cases i <;> rfl
    dsimp only
    rw [hl, hr, hsig]

/-- Every clone with a binary WNU (commutative idempotent) operation has a 6-ary Siggers
operation `s(x₀, …, x₅) = f(x₀, x₁)`. -/
theorem hasSiggers6_of_hasWNU_two {C : Clone D} {f : (Fin 2 → D) → D}
    (hfC : f ∈ C.ops 2) (hf : IsWNU f) : C.HasSiggers6 := by
  refine ⟨fun a => f (a ∘ (![0, 1] : Fin 2 → Fin 6)), C.minor hfC ![0, 1], ?_, ?_⟩
  · intro x
    exact hf.2.1 x
  · intro x y z
    have hl : (![x, y, x, z, y, z] : Fin 6 → D) ∘ ![0, 1] =
        Function.update (fun _ : Fin 2 => x) 1 y := by
      funext i; fin_cases i <;> rfl
    have hr : (![y, x, z, x, z, y] : Fin 6 → D) ∘ ![0, 1] =
        Function.update (fun _ : Fin 2 => x) 0 y := by
      funext i; fin_cases i <;> rfl
    dsimp only
    rw [hl, hr]
    exact hf.2.2 x y 1 0

/-- `HasWNU → HasTaylor`. -/
theorem HasWNU.hasTaylor {C : Clone D} (h : C.HasWNU) : C.HasTaylor := by
  obtain ⟨m, f, hfC, hwnu⟩ := h
  exact ⟨m, f, hfC, hwnu.isTaylor⟩

/-- `HasMaltsev → HasTaylor`. -/
theorem HasMaltsev.hasTaylor {C : Clone D} (h : C.HasMaltsev) : C.HasTaylor := by
  obtain ⟨f, hfC, hmal⟩ := h
  exact ⟨3, f, hfC, hmal.isTaylor⟩

/-- `HasSiggers4 → HasTaylor`. -/
theorem HasSiggers4.hasTaylor {C : Clone D} (h : C.HasSiggers4) : C.HasTaylor := by
  obtain ⟨f, hfC, hsig⟩ := h
  exact ⟨4, f, hfC, hsig.isTaylor⟩

/-- `HasSiggers6 → HasTaylor`. -/
theorem HasSiggers6.hasTaylor {C : Clone D} (h : C.HasSiggers6) : C.HasTaylor := by
  obtain ⟨f, hfC, hsig⟩ := h
  exact ⟨6, f, hfC, hsig.isTaylor⟩

/-- `HasMajority → HasWNU`. -/
theorem HasMajority.hasWNU {C : Clone D} (h : C.HasMajority) : C.HasWNU := by
  obtain ⟨f, hfC, hmaj⟩ := h
  exact ⟨3, f, hfC, hmaj.isWNU⟩

/-- `HasSemilattice → HasWNU`. -/
theorem HasSemilattice.hasWNU {C : Clone D} (h : C.HasSemilattice) : C.HasWNU := by
  obtain ⟨f, hfC, hsemi⟩ := h
  exact ⟨2, f, hfC, hsemi.isWNU⟩

end Clone

/-! ### Separation of Taylor / WNU / Siggers / Maltsev / Majority from projection clones -/

/-- On a nontrivial domain (`|D| ≥ 2`), no Taylor operation is essentially unary. -/
theorem IsTaylor.not_isEssentiallyUnary [Nontrivial D] {m : ℕ} {f : (Fin m → D) → D}
    (ht : IsTaylor f) : ¬ IsEssentiallyUnary f := by
  intro hu
  obtain ⟨i, hi⟩ := hu.isProjection ht.1
  obtain ⟨u, v, huv, heq⟩ := ht.2 i
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  have h := heq x y
  rw [hi, hi] at h
  cases hu_i : u i <;> cases hv_i : v i
  · exact huv (hu_i.trans hv_i.symm)
  · simp only [hu_i, hv_i, Bool.false_eq_true, ↓reduceIte] at h
    exact hxy h.symm
  · simp only [hu_i, hv_i, Bool.false_eq_true, ↓reduceIte] at h
    exact hxy h
  · exact huv (hu_i.trans hv_i.symm)

/-- On a nontrivial domain, no Taylor operation is a projection. -/
theorem IsTaylor.not_isProjection [Nontrivial D] {m : ℕ} {f : (Fin m → D) → D}
    (ht : IsTaylor f) : ¬ IsProjection f :=
  fun hp => ht.not_isEssentiallyUnary hp.isEssentiallyUnary

/-- On a nontrivial domain, a projection clone contains no Taylor operation. -/
theorem IsProjectionClone.not_hasTaylor [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasTaylor := by
  rintro ⟨m, f, hfC, ht⟩
  exact ht.not_isProjection (h m f hfC)

/-- On a nontrivial domain, a projection clone contains no WNU operation. -/
theorem IsProjectionClone.not_hasWNU [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasWNU :=
  fun hwnu => h.not_hasTaylor hwnu.hasTaylor

/-- On a nontrivial domain, a projection clone contains no 4-ary Siggers operation. -/
theorem IsProjectionClone.not_hasSiggers4 [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasSiggers4 :=
  fun hsig => h.not_hasTaylor hsig.hasTaylor

/-- On a nontrivial domain, a projection clone contains no 6-ary Siggers operation. -/
theorem IsProjectionClone.not_hasSiggers6 [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasSiggers6 :=
  fun hsig => h.not_hasTaylor hsig.hasTaylor

/-- On a nontrivial domain, a projection clone contains no Maltsev operation. -/
theorem IsProjectionClone.not_hasMaltsev [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasMaltsev :=
  fun hmal => h.not_hasTaylor hmal.hasTaylor

/-- On a nontrivial domain, a projection clone contains no majority operation. -/
theorem IsProjectionClone.not_hasMajority [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasMajority :=
  fun hmaj => h.not_hasWNU hmaj.hasWNU

/-- On a nontrivial domain, a projection clone contains no semilattice operation. -/
theorem IsProjectionClone.not_hasSemilattice [Nontrivial D] {C : Clone D}
    (h : IsProjectionClone C) : ¬ C.HasSemilattice :=
  fun hsemi => h.not_hasWNU hsemi.hasWNU

/-! ### Preservation of algebraic identities along clone homomorphisms and pp-interpretations -/

namespace CloneHom

variable {C₁ : Clone D₁} {C₂ : Clone D₂}

/-- **Height-1 identity preservation:** any minor equality `f (x ∘ p) = f (x ∘ q)` holding
identically in `C₁` is preserved by every clone homomorphism `φ : CloneHom C₁ C₂`. -/
theorem map_minor_eq (φ : CloneHom C₁ C₂) {m r : ℕ} (f : {f // f ∈ C₁.ops m})
    (p q : Fin m → Fin r) (h : ∀ x : Fin r → D₁, f.1 (x ∘ p) = f.1 (x ∘ q)) :
    ∀ y : Fin r → D₂, (φ.map f).1 (y ∘ p) = (φ.map f).1 (y ∘ q) := by
  have heq : (⟨fun x => f.1 (x ∘ p), C₁.minor f.2 p⟩ : {g // g ∈ C₁.ops r}) =
      ⟨fun x => f.1 (x ∘ q), C₁.minor f.2 q⟩ :=
    Subtype.ext (funext h)
  have hmap := congrArg (fun g => (φ.map g).1) heq
  rw [φ.map_minor f p, φ.map_minor f q] at hmap
  exact congrFun hmap

/-- Any minor equality `f (x ∘ p) = x k` (projection identity) is preserved by every clone
homomorphism. -/
theorem map_minor_eq_proj (φ : CloneHom C₁ C₂) {m r : ℕ} (f : {f // f ∈ C₁.ops m})
    (p : Fin m → Fin r) (k : Fin r) (h : ∀ x : Fin r → D₁, f.1 (x ∘ p) = x k) :
    ∀ y : Fin r → D₂, (φ.map f).1 (y ∘ p) = y k := by
  have heq : (⟨fun x => f.1 (x ∘ p), C₁.minor f.2 p⟩ : {g // g ∈ C₁.ops r}) =
      ⟨fun x => x k, C₁.projection k⟩ :=
    Subtype.ext (funext h)
  have hmap := congrArg (fun g => (φ.map g).1) heq
  rw [φ.map_minor f p, φ.map_projection k] at hmap
  exact congrFun hmap

/-- Clone homomorphisms preserve idempotence. -/
theorem map_isIdempotent (φ : CloneHom C₁ C₂) {m : ℕ} (f : {f // f ∈ C₁.ops m})
    (h : IsIdempotent f.1) : IsIdempotent (φ.map f).1 := by
  intro y
  exact φ.map_minor_eq_proj f (fun _ => (0 : Fin 1)) 0 (fun x => h (x 0)) (fun _ => y)

/-- Clone homomorphisms preserve majority operations. -/
theorem map_isMajority (φ : CloneHom C₁ C₂) (f : {f // f ∈ C₁.ops 3})
    (h : IsMajority f.1) : IsMajority (φ.map f).1 := by
  intro x y
  have h1 := φ.map_minor_eq_proj f ![0, 0, 1] 0 (fun a => by
    have ha : a ∘ ![0, 0, 1] = ![a 0, a 0, a 1] := by funext i; fin_cases i <;> rfl
    rw [ha]; exact (h (a 0) (a 1)).1) ![x, y]
  have h2 := φ.map_minor_eq_proj f ![0, 1, 0] 0 (fun a => by
    have ha : a ∘ ![0, 1, 0] = ![a 0, a 1, a 0] := by funext i; fin_cases i <;> rfl
    rw [ha]; exact (h (a 0) (a 1)).2.1) ![x, y]
  have h3 := φ.map_minor_eq_proj f ![1, 0, 0] 0 (fun a => by
    have ha : a ∘ ![1, 0, 0] = ![a 1, a 0, a 0] := by funext i; fin_cases i <;> rfl
    rw [ha]; exact (h (a 0) (a 1)).2.2) ![x, y]
  refine ⟨?_, ?_, ?_⟩
  · have ha : (![x, y] : Fin 2 → D₂) ∘ ![0, 0, 1] = ![x, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [ha] at h1; exact h1
  · have ha : (![x, y] : Fin 2 → D₂) ∘ ![0, 1, 0] = ![x, y, x] := by
      funext i; fin_cases i <;> rfl
    rw [ha] at h2; exact h2
  · have ha : (![x, y] : Fin 2 → D₂) ∘ ![1, 0, 0] = ![y, x, x] := by
      funext i; fin_cases i <;> rfl
    rw [ha] at h3; exact h3

/-- Clone homomorphisms preserve near-unanimity operations. -/
theorem map_isNearUnanimity (φ : CloneHom C₁ C₂) {m : ℕ} (f : {f // f ∈ C₁.ops m})
    (h : IsNearUnanimity f.1) : IsNearUnanimity (φ.map f).1 := by
  refine ⟨h.1, fun x y i => ?_⟩
  let p : Fin m → Fin 2 := fun j => if j = i then 1 else 0
  have hp := φ.map_minor_eq_proj f p 0 (fun a => by
    have ha : a ∘ p = Function.update (fun _ => a 0) i (a 1) := by
      funext j; by_cases hj : j = i <;> simp [p, hj, Function.update]
    rw [ha]; exact h.2 (a 0) (a 1) i) ![x, y]
  have hy : (![x, y] : Fin 2 → D₂) ∘ p = Function.update (fun _ => x) i y := by
    funext j; by_cases hj : j = i <;> simp [p, hj, Function.update]
  rw [hy] at hp
  exact hp

/-- Clone homomorphisms preserve weak near-unanimity (`WNU`) operations. -/
theorem map_isWNU (φ : CloneHom C₁ C₂) {m : ℕ} (f : {f // f ∈ C₁.ops m})
    (h : IsWNU f.1) : IsWNU (φ.map f).1 := by
  refine ⟨h.1, φ.map_isIdempotent f h.2.1, fun x y i j => ?_⟩
  let pi : Fin m → Fin 2 := fun k => if k = i then 1 else 0
  let pj : Fin m → Fin 2 := fun k => if k = j then 1 else 0
  have heq := φ.map_minor_eq f pi pj (fun a => by
    have hai : a ∘ pi = Function.update (fun _ => a 0) i (a 1) := by
      funext k; by_cases hk : k = i <;> simp [pi, hk, Function.update]
    have haj : a ∘ pj = Function.update (fun _ => a 0) j (a 1) := by
      funext k; by_cases hk : k = j <;> simp [pj, hk, Function.update]
    rw [hai, haj]; exact h.2.2 (a 0) (a 1) i j) ![x, y]
  have hyi : (![x, y] : Fin 2 → D₂) ∘ pi = Function.update (fun _ => x) i y := by
    funext k; by_cases hk : k = i <;> simp [pi, hk, Function.update]
  have hyj : (![x, y] : Fin 2 → D₂) ∘ pj = Function.update (fun _ => x) j y := by
    funext k; by_cases hk : k = j <;> simp [pj, hk, Function.update]
  simpa only [hyi, hyj] using heq

/-- Clone homomorphisms preserve Maltsev operations. -/
theorem map_isMaltsev (φ : CloneHom C₁ C₂) (f : {f // f ∈ C₁.ops 3})
    (h : IsMaltsev f.1) : IsMaltsev (φ.map f).1 := by
  intro x y
  have h1 := φ.map_minor_eq_proj f ![0, 1, 1] 0 (fun a => by
    have ha : a ∘ ![0, 1, 1] = ![a 0, a 1, a 1] := by funext i; fin_cases i <;> rfl
    rw [ha]; exact (h (a 0) (a 1)).1) ![x, y]
  have h2 := φ.map_minor_eq_proj f ![0, 0, 1] 1 (fun a => by
    have ha : a ∘ ![0, 0, 1] = ![a 0, a 0, a 1] := by funext i; fin_cases i <;> rfl
    rw [ha]; exact (h (a 0) (a 1)).2) ![x, y]
  refine ⟨?_, ?_⟩
  · have ha : (![x, y] : Fin 2 → D₂) ∘ ![0, 1, 1] = ![x, y, y] := by
      funext i; fin_cases i <;> rfl
    rw [ha] at h1; exact h1
  · have ha : (![x, y] : Fin 2 → D₂) ∘ ![0, 0, 1] = ![x, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [ha] at h2; exact h2

/-- Clone homomorphisms preserve 4-ary Siggers operations. -/
theorem map_isSiggers4 (φ : CloneHom C₁ C₂) (f : {f // f ∈ C₁.ops 4})
    (h : IsSiggers4 f.1) : IsSiggers4 (φ.map f).1 := by
  refine ⟨φ.map_isIdempotent f h.1, fun a r e => ?_⟩
  have heq := φ.map_minor_eq f ![0, 1, 2, 0] ![1, 0, 1, 2] (fun x => by
    have hl : x ∘ ![0, 1, 2, 0] = ![x 0, x 1, x 2, x 0] := by funext i; fin_cases i <;> rfl
    have hr : x ∘ ![1, 0, 1, 2] = ![x 1, x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hl, hr]; exact h.2 (x 0) (x 1) (x 2)) ![a, r, e]
  convert heq using 2 <;> (funext i; fin_cases i <;> rfl)

/-- Clone homomorphisms preserve 6-ary Siggers operations. -/
theorem map_isSiggers6 (φ : CloneHom C₁ C₂) (f : {f // f ∈ C₁.ops 6})
    (h : IsSiggers6 f.1) : IsSiggers6 (φ.map f).1 := by
  refine ⟨φ.map_isIdempotent f h.1, fun x y z => ?_⟩
  have heq := φ.map_minor_eq f ![0, 1, 0, 2, 1, 2] ![1, 0, 2, 0, 2, 1] (fun a => by
    have hl : a ∘ ![0, 1, 0, 2, 1, 2] = ![a 0, a 1, a 0, a 2, a 1, a 2] := by
      funext i; fin_cases i <;> rfl
    have hr : a ∘ ![1, 0, 2, 0, 2, 1] = ![a 1, a 0, a 2, a 0, a 2, a 1] := by
      funext i; fin_cases i <;> rfl
    rw [hl, hr]; exact h.2 (a 0) (a 1) (a 2)) ![x, y, z]
  convert heq using 2 <;> (funext i; fin_cases i <;> rfl)

/-- Clone homomorphisms preserve Taylor operations. -/
theorem map_isTaylor (φ : CloneHom C₁ C₂) {m : ℕ} (f : {f // f ∈ C₁.ops m})
    (h : IsTaylor f.1) : IsTaylor (φ.map f).1 := by
  refine ⟨φ.map_isIdempotent f h.1, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := h.2 i
  refine ⟨u, v, huv, fun x y => ?_⟩
  let pu : Fin m → Fin 2 := fun j => if u j then 0 else 1
  let pv : Fin m → Fin 2 := fun j => if v j then 0 else 1
  have hm := φ.map_minor_eq f pu pv (fun a => by
    have hu : a ∘ pu = fun j => if u j then a 0 else a 1 := by
      funext j; cases hj : u j <;> simp [pu, hj]
    have hv : a ∘ pv = fun j => if v j then a 0 else a 1 := by
      funext j; cases hj : v j <;> simp [pv, hj]
    rw [hu, hv]; exact heq (a 0) (a 1)) ![x, y]
  have hyu : (![x, y] : Fin 2 → D₂) ∘ pu = fun j => if u j then x else y := by
    funext j; cases hj : u j <;> simp [pu, hj]
  have hyv : (![x, y] : Fin 2 → D₂) ∘ pv = fun j => if v j then x else y := by
    funext j; cases hj : v j <;> simp [pv, hj]
  simpa only [hyu, hyv] using hm

/-- Clone homomorphisms preserve semilattice operations. -/
theorem map_isSemilattice (φ : CloneHom C₁ C₂) (f : {f // f ∈ C₁.ops 2})
    (h : IsSemilattice f.1) : IsSemilattice (φ.map f).1 := by
  refine ⟨φ.map_isIdempotent f h.1, fun x y => ?_, fun x y z => ?_⟩
  · have hcomm := φ.map_minor_eq f ![0, 1] ![1, 0] (fun a => by
      have hl : a ∘ ![0, 1] = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
      have hr : a ∘ ![1, 0] = ![a 1, a 0] := by funext i; fin_cases i <;> rfl
      rw [hl, hr]; exact h.2.1 (a 0) (a 1)) ![x, y]
    convert hcomm using 2 <;> (funext i; fin_cases i <;> rfl)
  · let g01 : {h // h ∈ C₁.ops 3} := ⟨fun a => f.1 (a ∘ ![0, 1]), C₁.minor f.2 ![0, 1]⟩
    let g12 : {h // h ∈ C₁.ops 3} := ⟨fun a => f.1 (a ∘ ![1, 2]), C₁.minor f.2 ![1, 2]⟩
    let p0 : {h // h ∈ C₁.ops 3} := ⟨fun a => a 0, C₁.projection 0⟩
    let p2 : {h // h ∈ C₁.ops 3} := ⟨fun a => a 2, C₁.projection 2⟩
    let lhsArg : Fin 2 → {h // h ∈ C₁.ops 3} := ![g01, p2]
    let rhsArg : Fin 2 → {h // h ∈ C₁.ops 3} := ![p0, g12]
    have heq : (⟨fun a => f.1 (fun i => (lhsArg i).1 a),
        C₁.comp f.2 (fun i => (lhsArg i).2)⟩ : {h // h ∈ C₁.ops 3}) =
        ⟨fun a => f.1 (fun i => (rhsArg i).1 a),
        C₁.comp f.2 (fun i => (rhsArg i).2)⟩ := by
      apply Subtype.ext
      funext a
      have hl : (fun i : Fin 2 => (lhsArg i).1 a) = ![f.1 ![a 0, a 1], a 2] := by
        funext i; fin_cases i
        · exact congrArg f.1 (funext fun j => by fin_cases j <;> rfl)
        · rfl
      have hr : (fun i : Fin 2 => (rhsArg i).1 a) = ![a 0, f.1 ![a 1, a 2]] := by
        funext i; fin_cases i
        · rfl
        · exact congrArg f.1 (funext fun j => by fin_cases j <;> rfl)
      dsimp only
      rw [hl, hr, h.2.2]
    have hmap := congrArg (fun k => (φ.map k).1) heq
    rw [φ.map_comp f lhsArg, φ.map_comp f rhsArg] at hmap
    have hval := congrFun hmap ![x, y, z]
    have hl' : (fun i : Fin 2 => (φ.map (lhsArg i)).1 ![x, y, z]) =
        ![(φ.map f).1 ![x, y], z] := by
      funext i; fin_cases i
      · change (φ.map g01).1 ![x, y, z] = (φ.map f).1 ![x, y]
        rw [φ.map_minor f ![0, 1]]
        exact congrArg (φ.map f).1 (funext fun j => by fin_cases j <;> rfl)
      · change (φ.map p2).1 ![x, y, z] = z
        rw [φ.map_projection 2]
        rfl
    have hr' : (fun i : Fin 2 => (φ.map (rhsArg i)).1 ![x, y, z]) =
        ![x, (φ.map f).1 ![y, z]] := by
      funext i; fin_cases i
      · change (φ.map p0).1 ![x, y, z] = x
        rw [φ.map_projection 0]
        rfl
      · change (φ.map g12).1 ![x, y, z] = (φ.map f).1 ![y, z]
        rw [φ.map_minor f ![1, 2]]
        exact congrArg (φ.map f).1 (funext fun j => by fin_cases j <;> rfl)
    rwa [hl', hr'] at hval

/-- Clone homomorphisms transport `HasTaylor`. -/
theorem hasTaylor (φ : CloneHom C₁ C₂) (h : C₁.HasTaylor) : C₂.HasTaylor := by
  obtain ⟨m, f, hfC, ht⟩ := h
  exact ⟨m, (φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isTaylor ⟨f, hfC⟩ ht⟩

/-- Clone homomorphisms transport `HasWNU`. -/
theorem hasWNU (φ : CloneHom C₁ C₂) (h : C₁.HasWNU) : C₂.HasWNU := by
  obtain ⟨m, f, hfC, hw⟩ := h
  exact ⟨m, (φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isWNU ⟨f, hfC⟩ hw⟩

/-- Clone homomorphisms transport `HasSiggers4`. -/
theorem hasSiggers4 (φ : CloneHom C₁ C₂) (h : C₁.HasSiggers4) : C₂.HasSiggers4 := by
  obtain ⟨f, hfC, hs⟩ := h
  exact ⟨(φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isSiggers4 ⟨f, hfC⟩ hs⟩

/-- Clone homomorphisms transport `HasSiggers6`. -/
theorem hasSiggers6 (φ : CloneHom C₁ C₂) (h : C₁.HasSiggers6) : C₂.HasSiggers6 := by
  obtain ⟨f, hfC, hs⟩ := h
  exact ⟨(φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isSiggers6 ⟨f, hfC⟩ hs⟩

/-- Clone homomorphisms transport `HasMaltsev`. -/
theorem hasMaltsev (φ : CloneHom C₁ C₂) (h : C₁.HasMaltsev) : C₂.HasMaltsev := by
  obtain ⟨f, hfC, hm⟩ := h
  exact ⟨(φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isMaltsev ⟨f, hfC⟩ hm⟩

/-- Clone homomorphisms transport `HasMajority`. -/
theorem hasMajority (φ : CloneHom C₁ C₂) (h : C₁.HasMajority) : C₂.HasMajority := by
  obtain ⟨f, hfC, hm⟩ := h
  exact ⟨(φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isMajority ⟨f, hfC⟩ hm⟩

/-- Clone homomorphisms transport `HasSemilattice`. -/
theorem hasSemilattice (φ : CloneHom C₁ C₂) (h : C₁.HasSemilattice) : C₂.HasSemilattice := by
  obtain ⟨f, hfC, hs⟩ := h
  exact ⟨(φ.map ⟨f, hfC⟩).1, (φ.map ⟨f, hfC⟩).2, φ.map_isSemilattice ⟨f, hfC⟩ hs⟩

end CloneHom

namespace PPInterpretation

variable {Γ₁ : RelFamily D₁} {Γ₂ : RelFamily D₂}

/-- If `Γ₁` is pp-interpretable in `Γ₂` and `Pol(Γ₂)` has a Taylor operation, then so does
`Pol(Γ₁)`. -/
theorem hasTaylor (I : PPInterpretation Γ₁ Γ₂) (h : (PolClone Γ₂).HasTaylor) :
    (PolClone Γ₁).HasTaylor :=
  I.cloneHom.hasTaylor h

/-- If `Γ₁` is pp-interpretable in `Γ₂` and `Pol(Γ₂)` has a WNU operation, then so does
`Pol(Γ₁)`. -/
theorem hasWNU (I : PPInterpretation Γ₁ Γ₂) (h : (PolClone Γ₂).HasWNU) :
    (PolClone Γ₁).HasWNU :=
  I.cloneHom.hasWNU h

/-- If `Γ₁` is pp-interpretable in `Γ₂` and `Pol(Γ₂)` has a 4-ary Siggers operation, then so
does `Pol(Γ₁)`. -/
theorem hasSiggers4 (I : PPInterpretation Γ₁ Γ₂) (h : (PolClone Γ₂).HasSiggers4) :
    (PolClone Γ₁).HasSiggers4 :=
  I.cloneHom.hasSiggers4 h

/-- If `Γ₁` is pp-interpretable in `Γ₂` and `Pol(Γ₂)` has a 6-ary Siggers operation, then so
does `Pol(Γ₁)`. -/
theorem hasSiggers6 (I : PPInterpretation Γ₁ Γ₂) (h : (PolClone Γ₂).HasSiggers6) :
    (PolClone Γ₁).HasSiggers6 :=
  I.cloneHom.hasSiggers6 h

/-- Contrapositive obstruction: if `Γ₁` is pp-interpretable in `Γ₂` and `Pol(Γ₁)` is a projection
clone on a nontrivial domain `D₁`, then `Pol(Γ₂)` has no Taylor (and hence no WNU, Siggers,
Maltsev, majority, or semilattice) operation. -/
theorem not_hasTaylor_of_projectionClone [Nontrivial D₁] (I : PPInterpretation Γ₁ Γ₂)
    (hproj : IsProjectionClone (PolClone Γ₁)) : ¬ (PolClone Γ₂).HasTaylor :=
  fun ht => hproj.not_hasTaylor (I.hasTaylor ht)

end PPInterpretation

/-! ### Structural theorems: Maltsev rectangularity, finite abelian WNU, Baker–Pixley -/

/-- **Maltsev rectangularity (difunctionality):** every binary relation preserved by a Maltsev
operation is rectangular: if `(a, b), (a, d), (c, d) ∈ R`, then `(c, b) ∈ R`. -/
theorem IsMaltsev.rectangular {p : (Fin 3 → D) → D} (hp : IsMaltsev p)
    {R : Set (Fin 2 → D)} (hpol : IsPolymorphism p R) {a b c d : D}
    (hab : ![a, b] ∈ R) (had : ![a, d] ∈ R) (hcd : ![c, d] ∈ R) : ![c, b] ∈ R := by
  let rows : Fin 3 → Fin 2 → D := ![![c, d], ![a, d], ![a, b]]
  have hrows : ∀ j : Fin 3, rows j ∈ R := by
    intro j; fin_cases j <;> assumption
  have hres := hpol rows hrows
  have heq : (fun i : Fin 2 => p (fun j : Fin 3 => rows j i)) = ![c, b] := by
    funext i; fin_cases i
    · have h0 : (fun j : Fin 3 => rows j 0) = ![c, a, a] := by funext j; fin_cases j <;> rfl
      change p (fun j => rows j 0) = c
      rw [h0, (hp c a).1]
    · have h1 : (fun j : Fin 3 => rows j 1) = ![d, d, b] := by funext j; fin_cases j <;> rfl
      change p (fun j => rows j 1) = b
      rw [h1, (hp d b).2]
  rwa [heq] at hres

/-- The canonical affine Maltsev operation `x - y + z` on an additive commutative group. -/
@[expose] def affineMaltsev (G : Type*) [AddCommGroup G] : (Fin 3 → G) → G :=
  fun a => a 0 - a 1 + a 2

/-- `affineMaltsev G` satisfies the Maltsev identities on every additive commutative group. -/
theorem affineMaltsev_isMaltsev (G : Type*) [AddCommGroup G] :
    IsMaltsev (affineMaltsev G) := fun x y => by
  simp [affineMaltsev]

/-- On any finite nonempty additive commutative group `G` of order `n = Fintype.card G`, the
`(n + 1)`-ary sum `fun a => ∑ i, a i` belongs to every clone containing `affineMaltsev G` and is
a weak near-unanimity operation. -/
theorem affineMaltsev_generates_wnu {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    {C : Clone G} (hmal : affineMaltsev G ∈ C.ops 3) :
    (fun a : Fin (Fintype.card G + 1) → G => ∑ i, a i) ∈ C.ops (Fintype.card G + 1) ∧
    IsWNU (fun a : Fin (Fintype.card G + 1) → G => ∑ i, a i) := by
  -- Inductively build `affSum k a = ∑ i : Fin (k + 1), a i - k • a 0` in `C.ops (k + 1)`.
  have hbuild : ∀ k : ℕ,
      (fun a : Fin (k + 1) → G => (∑ i : Fin (k + 1), a i) - k • a 0) ∈ C.ops (k + 1) := by
    intro k
    induction k with
    | zero =>
      have heq : (fun a : Fin 1 → G => (∑ i : Fin 1, a i) - (0 : ℕ) • a 0) =
          fun a : Fin 1 → G => a 0 := by
        funext a; simp
      rw [heq]
      exact C.projection 0
    | succ k ih =>
      let prev : (Fin (k + 2) → G) → G :=
        fun a => (∑ i : Fin (k + 1), a i.castSucc) - k • a 0
      have hprev : prev ∈ C.ops (k + 2) := by
        simpa only [prev, Function.comp_def, Fin.castSucc_zero] using C.minor ih Fin.castSucc
      let args : Fin 3 → (Fin (k + 2) → G) → G :=
        ![prev, fun a => a 0, fun a => a (Fin.last (k + 1))]
      have hargs (i : Fin 3) : args i ∈ C.ops (k + 2) := by
        fin_cases i
        · exact hprev
        · exact C.projection 0
        · exact C.projection (Fin.last (k + 1))
      have hcomp := C.comp hmal hargs
      convert hcomp using 1
      funext a
      have h0 : args 0 a = (∑ i : Fin (k + 1), a i.castSucc) - k • a 0 := rfl
      have h1 : args 1 a = a 0 := rfl
      have h2 : args 2 a = a (Fin.last (k + 1)) := rfl
      dsimp only [affineMaltsev]
      rw [h0, h1, h2, Fin.sum_univ_castSucc, succ_nsmul]
      abel
  have hcard : ∀ x : G, Fintype.card G • x = 0 := fun x => card_nsmul_eq_zero (x := x)
  have hsumEq : (fun a : Fin (Fintype.card G + 1) → G => ∑ i, a i) =
      fun a => (∑ i : Fin (Fintype.card G + 1), a i) - Fintype.card G • a 0 := by
    funext a
    rw [hcard, sub_zero]
  refine ⟨hsumEq ▸ hbuild (Fintype.card G), ?_, ?_, ?_⟩
  · have := Fintype.card_pos (α := G); omega
  · intro x
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, succ_nsmul, hcard, zero_add]
  · intro x y i j
    have heval (k : Fin (Fintype.card G + 1)) :
        (∑ t : Fin (Fintype.card G + 1), Function.update (fun _ => x) k y t) = y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : ∑ t ∈ Finset.univ.erase k, Function.update (fun _ => x) k y t =
          Fintype.card G • x := by
        have hcongr : ∀ t ∈ Finset.univ.erase k, Function.update (fun _ => x) k y t = x := by
          intro t ht
          simp [Function.update, Finset.ne_of_mem_erase ht]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      rw [hrest, hcard, add_zero]
    exact (heval i).trans (heval j).symm

/-- **Baker–Pixley Theorem:** any finitary relation `R : Set (Fin k → D)` preserved by a `d`-ary
near-unanimity polymorphism (`3 ≤ d`) is completely determined by its projections onto coordinate
subsets of size `< d`. -/
theorem IsNearUnanimity.bakerPixley {d k : ℕ} {f : (Fin d → D) → D}
    (hnu : IsNearUnanimity f) {R : Set (Fin k → D)} (hpol : IsPolymorphism f R)
    (a : Fin k → D) :
    a ∈ R ↔ ∀ S : Finset (Fin k), S.card < d → ∃ t ∈ R, ∀ i ∈ S, t i = a i := by
  constructor
  · intro ha _ _
    exact ⟨a, ha, fun _ _ => rfl⟩
  · intro hproj
    -- Prove by induction on `n = S.card` that every `S : Finset (Fin k)` has a matching `t ∈ R`.
    have hstrong : ∀ n, ∀ S : Finset (Fin k), S.card = n → ∃ t ∈ R, ∀ i ∈ S, t i = a i := by
      intro n
      induction n with
      | zero =>
        intro S hS
        have hd3 : 3 ≤ d := hnu.1
        exact hproj S (by omega)
      | succ n ih =>
        intro S hS
        by_cases hlt : n + 1 < d
        · exact hproj S (by omega)
        · -- `d ≤ S.card`: pick `d` distinct elements `e 0, …, e (d - 1) ∈ S`.
          have hd_le : d ≤ S.card := by omega
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hd_le
          let e : Fin d ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
          have hsub (j : Fin d) : (S.erase (e j).1).card = n := by
            rw [Finset.card_erase_of_mem (hTS (e j).2), hS]
            omega
          classical
          choose t htR htEq using fun j : Fin d => ih (S.erase (e j).1) (hsub j)
          refine ⟨fun i => f (fun j => t j i), hpol t htR, fun i hi => ?_⟩
          by_cases hiT : i ∈ T
          · let j₀ : Fin d := e.symm ⟨i, hiT⟩
            have hupd : (fun j : Fin d => t j i) =
                Function.update (fun _ => a i) j₀ (t j₀ i) := by
              funext j
              by_cases hj : j = j₀
              · subst hj; simp [Function.update]
              · have hne : i ≠ (e j).1 := fun heq => hj (by
                  have hsubEq : e j = ⟨i, hiT⟩ := Subtype.ext heq.symm
                  exact (e.eq_symm_apply).mpr hsubEq)
                simp [Function.update, hj, htEq j i (Finset.mem_erase.mpr ⟨hne, hi⟩)]
            dsimp only
            rw [hupd]
            exact hnu.2 (a i) (t j₀ i) j₀
          · have hall : (fun j : Fin d => t j i) = fun _ => a i := by
              funext j
              have hne : i ≠ (e j).1 := fun heq => hiT (heq ▸ (e j).2)
              exact htEq j i (Finset.mem_erase.mpr ⟨hne, hi⟩)
            dsimp only
            rw [hall]
            exact hnu.isIdempotent (a i)
    obtain ⟨t, htR, htEq⟩ := hstrong (Finset.univ : Finset (Fin k)).card Finset.univ rfl
    have heq : a = t := funext fun i => (htEq i (Finset.mem_univ i)).symm
    rwa [heq]

/-- **Baker–Pixley for Majority:** a relation `R : Set (Fin k → D)` preserved by a majority
polymorphism contains `a` iff `R` is nonempty and every pair of coordinates `(a i, a j)` occurs in
some tuple of `R`. -/
theorem IsMajority.bakerPixley {k : ℕ} {f : (Fin 3 → D) → D}
    (hmaj : IsMajority f) {R : Set (Fin k → D)} (hpol : IsPolymorphism f R)
    (a : Fin k → D) :
    a ∈ R ↔ R.Nonempty ∧ ∀ i j : Fin k, ∃ t ∈ R, t i = a i ∧ t j = a j := by
  rw [(isMajority_iff_isNearUnanimity_three.mp hmaj).bakerPixley hpol a]
  constructor
  · intro h
    refine ⟨?_, fun i j => ?_⟩
    · obtain ⟨t, htR, _⟩ := h ∅ (by simp)
      exact ⟨t, htR⟩
    · obtain ⟨t, htR, hteq⟩ := h {i, j} (by
        have := Finset.card_le_two (a := i) (b := j); omega)
      exact ⟨t, htR, hteq i (by simp), hteq j (by simp)⟩
  · rintro ⟨⟨t₀, ht₀⟩, hpair⟩ S hS
    have hle : S.card ≤ 2 := by omega
    rcases Nat.lt_or_eq_of_le (Nat.zero_le S.card) with hpos | hzero
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      by_cases h1 : (S.erase i).Nonempty
      · obtain ⟨j, hj⟩ := h1
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hSub : S = {i, j} := by
          apply Finset.Subset.antisymm
          · intro x hx
            by_contra hxnot
            have hxi : x ≠ i := fun h => hxnot (by simp [h])
            have hxj : x ≠ j := fun h => hxnot (by simp [h])
            have h3 : ({i, j, x} : Finset (Fin k)) ⊆ S := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have hcard3 : ({i, j, x} : Finset (Fin k)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [hxj.symm]
              · simp [hji.symm, hxi.symm]
            have := Finset.card_le_card h3
            omega
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        obtain ⟨t, htR, hti, htj⟩ := hpair i j
        refine ⟨t, htR, fun x hx => ?_⟩
        rw [hSub] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        obtain ⟨t, htR, hti, _⟩ := hpair i i
        refine ⟨t, htR, fun x hx => ?_⟩
        have hxi : x = i := by
          by_contra hne
          have : x ∈ S.erase i := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [h1] at this
          exact Finset.notMem_empty x this
        rwa [hxi]
    · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hzero.symm
      exact ⟨t₀, ht₀, fun x hx => absurd (hEmpty ▸ hx) (Finset.notMem_empty x)⟩

/-- **3-Consistency extension theorem for majority polymorphisms:** given a family of binary
relations `P i : Set (Fin 2 → D)` (`i : Fin n`) preserved by a majority operation `f`, if some
`d₀ : D` admits witnesses in every `P i` (2-consistency), and every pair `(σ i, σ j)` admits a
common witness `d : D` in `P i` and `P j` (3-consistency), then the entire tuple `σ` admits a
single common witness `d : D` satisfying `![σ i, d] ∈ P i` for all `i : Fin n`. -/
theorem IsMajority.exists_common_extension {n : ℕ} {f : (Fin 3 → D) → D} (hmaj : IsMajority f)
    {P : Fin n → Set (Fin 2 → D)} (hpol : ∀ i, IsPolymorphism f (P i))
    (h2 : ∃ d₀ : D, ∀ i : Fin n, ∃ x : D, ![x, d₀] ∈ P i)
    (σ : Fin n → D)
    (h3 : ∀ i j : Fin n, ∃ d : D, ![σ i, d] ∈ P i ∧ ![σ j, d] ∈ P j ∧
      ∀ k : Fin n, ∃ x : D, ![x, d] ∈ P k) :
    ∃ d : D, ∀ i : Fin n, ![σ i, d] ∈ P i := by
  let R : Set (Fin n → D) := {x | ∃ d : D, ∀ i : Fin n, ![x i, d] ∈ P i}
  have hRpol : IsPolymorphism f R := by
    classical
    intro a ha
    choose d hd using ha
    refine ⟨f d, fun i => ?_⟩
    have hrow := hpol i (fun j => ![a j i, d j]) (fun j => hd j i)
    have heq : (fun p : Fin 2 => f (fun j => (![a j i, d j] : Fin 2 → D) p)) =
        ![f (fun j => a j i), f d] := by
      funext p; fin_cases p <;> rfl
    rwa [heq] at hrow
  have hRne : R.Nonempty := by
    classical
    obtain ⟨d₀, hd₀⟩ := h2
    choose x hx using hd₀
    exact ⟨x, d₀, hx⟩
  refine (hmaj.bakerPixley hRpol σ).mpr ⟨hRne, fun i j => ?_⟩
  classical
  obtain ⟨d, hdi, hdj, hdk⟩ := h3 i j
  choose x hx using hdk
  let t : Fin n → D := fun k => if k = i then σ i else if k = j then σ j else x k
  have htR : t ∈ R := by
    refine ⟨d, fun k => ?_⟩
    dsimp only [t]
    split_ifs with hki hkj
    · subst hki; exact hdi
    · subst hkj; exact hdj
    · exact hx k
  have hti : t i = σ i := by simp [t]
  have htj : t j = σ j := by
    by_cases hji : j = i
    · simp [t, hji]
    · simp [t, hji]
  exact ⟨t, htR, hti, htj⟩

/-! ### Complete Boolean algebraic equivalence -/

/-- Boolean AND (`BooleanClone.andOp`) is a semilattice operation. -/
theorem andOp_isSemilattice : IsSemilattice BooleanClone.andOp := by
  refine ⟨fun x => by cases x <;> rfl, fun x y => by cases x <;> cases y <;> rfl,
    fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩

/-- Boolean OR (`BooleanClone.orOp`) is a semilattice operation. -/
theorem orOp_isSemilattice : IsSemilattice BooleanClone.orOp := by
  refine ⟨fun x => by cases x <;> rfl, fun x y => by cases x <;> cases y <;> rfl,
    fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩

/-- Boolean ternary majority (`Cslib.majority 3`) satisfies `IsMajority`. -/
theorem boolMajority_isMajority : IsMajority (Cslib.majority 3) := by
  intro x y
  cases x <;> cases y <;> decide

/-- Boolean ternary parity (`Cslib.parity 3`) is a Maltsev operation. -/
theorem boolParity_isMaltsev : IsMaltsev (Cslib.parity 3) := by
  intro x y
  cases x <;> cases y <;> decide

/-- Boolean ternary parity (`Cslib.parity 3`) is a 3-ary WNU operation. -/
theorem boolParity_isWNU : IsWNU (Cslib.parity 3) := by
  refine ⟨by decide, fun x => by cases x <;> decide, fun x y i j => ?_⟩
  cases x <;> cases y <;> fin_cases i <;> fin_cases j <;> decide

/-- Any Boolean clone containing `Cslib.majority 3` contains a 4-ary Siggers operation. -/
theorem Clone.hasSiggers4_of_boolMajority {C : Clone Bool}
    (hm : Cslib.majority 3 ∈ C.ops 3) : C.HasSiggers4 := by
  let m := Cslib.majority 3
  let g1 : (Fin 4 → Bool) → Bool := fun a => m (a ∘ (![1, 0, 2] : Fin 3 → Fin 4))
  let g2 : (Fin 4 → Bool) → Bool := fun a => m (a ∘ (![1, 2, 3] : Fin 3 → Fin 4))
  let g3 : (Fin 4 → Bool) → Bool := fun a => m (a ∘ (![0, 3, 1] : Fin 3 → Fin 4))
  let gs : Fin 3 → (Fin 4 → Bool) → Bool := ![g1, g2, g3]
  have hgs (i : Fin 3) : gs i ∈ C.ops 4 := by
    fin_cases i
    · exact C.minor hm ![1, 0, 2]
    · exact C.minor hm ![1, 2, 3]
    · exact C.minor hm ![0, 3, 1]
  refine ⟨fun a => m (fun i => gs i a), C.comp hm hgs, ?_, ?_⟩
  · intro x
    cases x <;> decide
  · intro a r e
    cases a <;> cases r <;> cases e <;> decide

/-- **Complete Boolean algebraic equivalence:** for any Boolean clone `C`, the following five
conditions on its idempotent subclone `C.idemClone` are pairwise equivalent:
1. `C.idemClone` contains a Taylor operation;
2. `C.idemClone` contains a 4-ary Siggers operation;
3. `C.idemClone` contains a 6-ary Siggers operation;
4. `C.idemClone` contains a weak near-unanimity (`WNU`) operation;
5. `C.idemClone` is not a projection clone;
6. `C` contains one of the four idempotent Schaefer generators (`andOp`, `orOp`, `majority 3`,
   `parity 3`). -/
theorem Clone.boolean_idem_identities_iff (C : Clone Bool) :
    (C.idemClone.HasTaylor ↔ C.idemClone.HasSiggers4) ∧
    (C.idemClone.HasSiggers4 ↔ C.idemClone.HasSiggers6) ∧
    (C.idemClone.HasSiggers6 ↔ C.idemClone.HasWNU) ∧
    (C.idemClone.HasWNU ↔ ¬ IsProjectionClone C.idemClone) ∧
    (¬ IsProjectionClone C.idemClone ↔
      BooleanClone.andOp ∈ C.ops 2 ∨ BooleanClone.orOp ∈ C.ops 2 ∨
      Cslib.majority 3 ∈ C.ops 3 ∨ Cslib.parity 3 ∈ C.ops 3) := by
  have hgen_sig4 : (BooleanClone.andOp ∈ C.ops 2 ∨ BooleanClone.orOp ∈ C.ops 2 ∨
      Cslib.majority 3 ∈ C.ops 3 ∨ Cslib.parity 3 ∈ C.ops 3) → C.idemClone.HasSiggers4 := by
    rintro (h | h | h | h)
    · exact hasSiggers4_of_hasSemilattice ⟨_, ⟨h, andOp_isSemilattice.1⟩, andOp_isSemilattice⟩
    · exact hasSiggers4_of_hasSemilattice ⟨_, ⟨h, orOp_isSemilattice.1⟩, orOp_isSemilattice⟩
    · exact hasSiggers4_of_boolMajority ⟨h, boolMajority_isMajority.isIdempotent⟩
    · exact hasSiggers4_of_hasMaltsev ⟨_, ⟨h, boolParity_isMaltsev.isIdempotent⟩,
        boolParity_isMaltsev⟩
  have hgen_wnu : (BooleanClone.andOp ∈ C.ops 2 ∨ BooleanClone.orOp ∈ C.ops 2 ∨
      Cslib.majority 3 ∈ C.ops 3 ∨ Cslib.parity 3 ∈ C.ops 3) → C.idemClone.HasWNU := by
    rintro (h | h | h | h)
    · exact ⟨2, _, ⟨h, andOp_isSemilattice.1⟩, andOp_isSemilattice.isWNU⟩
    · exact ⟨2, _, ⟨h, orOp_isSemilattice.1⟩, orOp_isSemilattice.isWNU⟩
    · exact ⟨3, _, ⟨h, boolMajority_isMajority.isIdempotent⟩, boolMajority_isMajority.isWNU⟩
    · exact ⟨3, _, ⟨h, boolParity_isMaltsev.isIdempotent⟩, boolParity_isWNU⟩
  have hnotProj_gen : ¬ IsProjectionClone C.idemClone →
      BooleanClone.andOp ∈ C.ops 2 ∨ BooleanClone.orOp ∈ C.ops 2 ∨
      Cslib.majority 3 ∈ C.ops 3 ∨ Cslib.parity 3 ∈ C.ops 3 := by
    intro hnp
    by_contra hmiss
    push Not at hmiss
    obtain ⟨hand, hor, hmaj, hpar⟩ := hmiss
    apply hnp
    intro m f ⟨hfC, hfid⟩
    cases m with
    | zero =>
      exfalso
      have h0 := hfid false
      have h1 := hfid true
      have heq : (fun _ : Fin 0 => false) = (fun _ : Fin 0 => true) := funext Fin.elim0
      rw [heq] at h0
      exact Bool.false_ne_true (h0.symm.trans h1)
    | succ m =>
      have heu := C.toBooleanClone.essentiallyUnary_of_missing_generators
        (fun h => hand h.2) (fun h => hor h.2) (fun h => hmaj h.2) (fun h => hpar h.2)
        (Nat.succ_pos m) ⟨Nat.succ_pos m, hfC⟩
      exact heu.exists_projection hfid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun ht => hgen_sig4 (hnotProj_gen fun hp => hp.not_hasTaylor ht),
      fun hs => hs.hasTaylor⟩
  · exact ⟨fun hs => hasSiggers6_of_hasSiggers4 hs,
      fun hs => hgen_sig4 (hnotProj_gen fun hp => hp.not_hasSiggers6 hs)⟩
  · exact ⟨fun hs => hgen_wnu (hnotProj_gen fun hp => hp.not_hasSiggers6 hs),
      fun hw => hasSiggers6_of_hasSiggers4
        (hgen_sig4 (hnotProj_gen fun hp => hp.not_hasWNU hw))⟩
  · exact ⟨fun hw hp => hp.not_hasWNU hw, fun hnp => hgen_wnu (hnotProj_gen hnp)⟩
  · exact ⟨hnotProj_gen, fun hg hp => hp.not_hasWNU (hgen_wnu hg)⟩

end Cslib.Complexity.CSP
