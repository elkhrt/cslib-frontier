/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Logics.Propositional.CSP.MaxCSP
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Birkhoff
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodular and supermodular lattice functions, Lovász extension, VCSP multimorphisms,
and AP-reductions

This module develops four connected mathematical and complexity-theoretic foundations for
combinatorial optimization and Valued Constraint Satisfaction Problems (`VCSP`):

1. **Lattice submodularity and supermodularity:** subtraction-free definitions
   `f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y` (`IsLatticeSubmodular`), the dual inequality
   (`IsLatticeSupermodular`), and modularity (`IsLatticeModular`) on general lattices and finite
   distributive lattices, including negation duality, exact equivalence with set-function
   submodularity on `Finset α`, closure under nonnegative combinations, lattice homomorphisms,
   partial minimization/maximization over finite product factors, sublattice structure of
   minimizers and maximizers, and Birkhoff representation transport onto lower sets of
   join-irreducible elements.
2. **Lovász piecewise-linear extension and convexity equivalence:** the canonical level-set
   Lovász extension `lovaszExt` on `Finset α → ℝ` and its generalization `latticeLovaszExt` to
   arbitrary finite distributive lattices over the Birkhoff order polytope and antitone cone,
   Edmonds' greedy vertex and base polyhedron characterization, exact continuous-to-discrete
   minimization and maximization, and the full equivalence between submodularity (resp.
   supermodularity) and convexity (resp. concavity) of the Lovász extension.
3. **Valued CSPs, fractional polymorphisms, and multimorphisms:** weighted valued constraint
   satisfaction instances (`VCSPInstance`), an exact bridge from `WeightedMaxCSP`, finite
   fractional operations (`FractionalOp`), minimization and maximization fractional polymorphisms
   and multimorphisms, exact characterization of lattice submodularity and supermodularity via the
   binary lattice multimorphism `⟨⊔, ⊓⟩`, preservation under VCSP instances, variable substitution,
   convex combinations, multimorphism composition, and auxiliary-variable elimination
   (minimization/maximization projection), and the support theorem showing that every operation in
   the positive support of a fractional polymorphism is a crisp polymorphism (`IsPolymorphism`) of
   the optimizer set.
4. **Approximation classes and AP-reductions:** multiplicative performance ratios
   (`NPOptimizationProblem.HasApproxRatio`), exact equivalence with `PTAS`, optimization classes
   `PO` and `APX` with the inclusion chain `PO → FPTAS → PTAS → APX`, `APReduction` and
   `StrictReduction` with reflexivity, transitivity, closure of `PTAS`, `APX`, `PO`, and `FPTAS`,
   a bridge from minimization `LReduction`s to `APReduction`s, `APEquiv`, `IsAPXHard`, and concrete
   non-vacuity examples.

## Main definitions

* `Cslib.Complexity.CSP.IsLatticeSubmodular`, `Cslib.Complexity.CSP.IsLatticeSupermodular`,
  `Cslib.Complexity.CSP.IsLatticeModular`: submodular, supermodular, and modular functions on
  lattices.
* `Cslib.Complexity.CSP.lovaszExt`, `Cslib.Complexity.CSP.basePolyhedron`,
  `Cslib.Complexity.CSP.edmondsGreedy`: the Lovász extension on `Finset α → ℝ` and Edmonds' base
  polyhedron.
* `Cslib.Complexity.CSP.antitoneCone`, `Cslib.Complexity.CSP.orderPolytope`,
  `Cslib.Complexity.CSP.latticeLovaszExt`: Birkhoff order-polytope Lovász extension on finite
  distributive lattices.
* `Cslib.Complexity.CSP.ValuedConstraint`, `Cslib.Complexity.CSP.VCSPInstance`,
  `Cslib.Complexity.CSP.FractionalOp`: Valued CSP instances and fractional operations.
* `Cslib.Complexity.CSP.IsMinFractionalPolymorphism`,
  `Cslib.Complexity.CSP.IsMaxFractionalPolymorphism`,
  `Cslib.Complexity.CSP.IsMinMultimorphism`, `Cslib.Complexity.CSP.IsMaxMultimorphism`:
  fractional polymorphisms and multimorphisms of cost and payoff functions.
* `Cslib.Complexity.NPOptimizationProblem.HasApproxRatio`,
  `Cslib.Complexity.NPOptimizationProblem.PO`, `Cslib.Complexity.NPOptimizationProblem.APX`,
  `Cslib.Complexity.APReduction`, `Cslib.Complexity.StrictReduction`: approximation ratios,
  optimization classes, and approximation-preserving reductions.

## Main results

* `Cslib.Complexity.CSP.isLatticeSubmodular_iff_lowerSetSupIrred`: Birkhoff representation
  transport for submodular functions on finite distributive lattices.
* `Cslib.Complexity.CSP.isLatticeSubmodular_iff_convexOn_lovaszExt`,
  `Cslib.Complexity.CSP.isLatticeSupermodular_iff_concaveOn_lovaszExt`: equivalence between
  submodularity/supermodularity and convexity/concavity of the Lovász extension.
* `Cslib.Complexity.CSP.isLatticeSubmodular_iff_convexOn_latticeLovaszExt`,
  `Cslib.Complexity.CSP.isLatticeSupermodular_iff_concaveOn_latticeLovaszExt`: Birkhoff
  order-polytope convexity/concavity equivalence for finite distributive lattices.
* `Cslib.Complexity.CSP.isLatticeSubmodular_iff_isMinMultimorphism_supInf`,
  `Cslib.Complexity.CSP.isLatticeSupermodular_iff_isMaxMultimorphism_supInf`: characterization of
  lattice submodularity and supermodularity as `⟨⊔, ⊓⟩`-multimorphisms.
* `Cslib.Complexity.CSP.IsMinFractionalPolymorphism.min_aux`,
  `Cslib.Complexity.CSP.IsMaxFractionalPolymorphism.max_aux`: preservation of fractional
  polymorphisms under auxiliary-variable elimination.
* `Cslib.Complexity.CSP.IsMinFractionalPolymorphism.isPolymorphism_minimizers`,
  `Cslib.Complexity.CSP.IsMaxFractionalPolymorphism.isPolymorphism_maximizers`: support theorem
  linking VCSP fractional polymorphisms to crisp polymorphisms of optimizer sets.
* `Cslib.Complexity.APReduction.trans`, `Cslib.Complexity.APReduction.ptas`,
  `Cslib.Complexity.APReduction.apx`, `Cslib.Complexity.LReduction.toAPReduction_of_minimize`:
  composition and approximation-class closure properties of AP-reductions.
-/

public section

namespace Cslib.Complexity.CSP

/-! ## : Submodular and supermodular functions on lattices -/

section LatticeModularity

variable {L L₁ L₂ β : Type*}

/-- A function `f : L → β` on a lattice is **submodular** if
`f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y` for all `x, y : L`. -/
@[expose] def IsLatticeSubmodular [Lattice L] [AddCommMonoid β] [Preorder β]
    (f : L → β) : Prop :=
  ∀ x y : L, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

/-- A function `f : L → β` on a lattice is **supermodular** if
`f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)` for all `x, y : L`. -/
@[expose] def IsLatticeSupermodular [Lattice L] [AddCommMonoid β] [Preorder β]
    (f : L → β) : Prop :=
  ∀ x y : L, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- A function `f : L → β` on a lattice is **modular** if
`f (x ⊔ y) + f (x ⊓ y) = f x + f y` for all `x, y : L`. -/
@[expose] def IsLatticeModular [Lattice L] [AddCommMonoid β]
    (f : L → β) : Prop :=
  ∀ x y : L, f (x ⊔ y) + f (x ⊓ y) = f x + f y

/-- A lattice function is modular iff it is both submodular and supermodular. -/
theorem isLatticeModular_iff [Lattice L] [AddCommMonoid β] [PartialOrder β] {f : L → β} :
    IsLatticeModular f ↔ IsLatticeSubmodular f ∧ IsLatticeSupermodular f :=
  ⟨fun h => ⟨fun x y => (h x y).le, fun x y => (h x y).ge⟩,
    fun ⟨hsub, hsup⟩ x y => le_antisymm (hsub x y) (hsup x y)⟩

/-- Negating a lattice function exchanges submodularity and supermodularity. -/
theorem isLatticeSubmodular_neg_iff [Lattice L] [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f : L → β} :
    IsLatticeSubmodular (fun x => -f x) ↔ IsLatticeSupermodular f := by
  constructor <;> intro h x y
  · have hxy := h x y
    rw [← neg_add, ← neg_add] at hxy
    exact neg_le_neg_iff.mp hxy
  · rw [← neg_add, ← neg_add]
    exact neg_le_neg (h x y)

/-- Negating a lattice function exchanges supermodularity and submodularity. -/
theorem isLatticeSupermodular_neg_iff [Lattice L] [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f : L → β} :
    IsLatticeSupermodular (fun x => -f x) ↔ IsLatticeSubmodular f := by
  constructor <;> intro h x y
  · have hxy := h x y
    rw [← neg_add, ← neg_add] at hxy
    exact neg_le_neg_iff.mp hxy
  · rw [← neg_add, ← neg_add]
    exact neg_le_neg (h x y)

/-- Submodularity is invariant under reversing the lattice order. -/
theorem isLatticeSubmodular_orderDual_iff [Lattice L] [AddCommMonoid β] [Preorder β]
    {f : L → β} :
    IsLatticeSubmodular (fun x : OrderDual L => f (OrderDual.ofDual x)) ↔
      IsLatticeSubmodular f := by
  constructor <;> intro h x y
  · have hxy : f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y :=
      h (OrderDual.toDual x) (OrderDual.toDual y)
    rwa [add_comm] at hxy
  · have hxy : f (OrderDual.ofDual x ⊔ OrderDual.ofDual y) +
        f (OrderDual.ofDual x ⊓ OrderDual.ofDual y) ≤
        f (OrderDual.ofDual x) + f (OrderDual.ofDual y) :=
      h (OrderDual.ofDual x) (OrderDual.ofDual y)
    change f (OrderDual.ofDual x ⊓ OrderDual.ofDual y) +
        f (OrderDual.ofDual x ⊔ OrderDual.ofDual y) ≤
        f (OrderDual.ofDual x) + f (OrderDual.ofDual y)
    rwa [add_comm]

/-- Supermodularity is invariant under reversing the lattice order. -/
theorem isLatticeSupermodular_orderDual_iff [Lattice L] [AddCommMonoid β] [Preorder β]
    {f : L → β} :
    IsLatticeSupermodular (fun x : OrderDual L => f (OrderDual.ofDual x)) ↔
      IsLatticeSupermodular f := by
  constructor <;> intro h x y
  · have hxy : f x + f y ≤ f (x ⊓ y) + f (x ⊔ y) :=
      h (OrderDual.toDual x) (OrderDual.toDual y)
    rwa [add_comm (f (x ⊓ y))] at hxy
  · have hxy : f (OrderDual.ofDual x) + f (OrderDual.ofDual y) ≤
        f (OrderDual.ofDual x ⊔ OrderDual.ofDual y) +
        f (OrderDual.ofDual x ⊓ OrderDual.ofDual y) :=
      h (OrderDual.ofDual x) (OrderDual.ofDual y)
    change f (OrderDual.ofDual x) + f (OrderDual.ofDual y) ≤
        f (OrderDual.ofDual x ⊓ OrderDual.ofDual y) +
        f (OrderDual.ofDual x ⊔ OrderDual.ofDual y)
    rwa [add_comm (f (OrderDual.ofDual x ⊓ OrderDual.ofDual y))]

/-- On the powerset lattice `Finset α`, `IsLatticeSubmodular` coincides with
`Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
theorem isLatticeSubmodular_finset_iff {α : Type*} [DecidableEq α] [AddCommMonoid β] [Preorder β]
    {f : Finset α → β} :
    IsLatticeSubmodular f ↔ Cslib.Algorithms.Lean.Submodular.IsSubmodular f :=
  Iff.rfl

/-- Every function on a linear order is lattice modular, hence both submodular and supermodular. -/
theorem isLatticeModular_of_linearOrder [LinearOrder L] [AddCommMonoid β] (f : L → β) :
    IsLatticeModular f := by
  intro x y
  rcases le_total x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, add_comm]
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]

theorem isLatticeSubmodular_of_linearOrder [LinearOrder L] [AddCommMonoid β] [Preorder β]
    (f : L → β) : IsLatticeSubmodular f :=
  fun x y => (isLatticeModular_of_linearOrder f x y).le

theorem isLatticeSupermodular_of_linearOrder [LinearOrder L] [AddCommMonoid β] [Preorder β]
    (f : L → β) : IsLatticeSupermodular f :=
  fun x y => (isLatticeModular_of_linearOrder f x y).ge

theorem isLatticeSubmodular_const [Lattice L] [AddCommMonoid β] [Preorder β] (c : β) :
    IsLatticeSubmodular (fun _ : L => c) :=
  fun _ _ => le_rfl

theorem isLatticeSupermodular_const [Lattice L] [AddCommMonoid β] [Preorder β] (c : β) :
    IsLatticeSupermodular (fun _ : L => c) :=
  fun _ _ => le_rfl

theorem IsLatticeSubmodular.add [Lattice L] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : L → β} (hf : IsLatticeSubmodular f) (hg : IsLatticeSubmodular g) :
    IsLatticeSubmodular (fun x => f x + g x) := fun x y => calc
  (f (x ⊔ y) + g (x ⊔ y)) + (f (x ⊓ y) + g (x ⊓ y))
      = (f (x ⊔ y) + f (x ⊓ y)) + (g (x ⊔ y) + g (x ⊓ y)) := by ac_rfl
  _ ≤ (f x + f y) + (g x + g y) := add_le_add (hf x y) (hg x y)
  _ = (f x + g x) + (f y + g y) := by ac_rfl

theorem IsLatticeSupermodular.add [Lattice L] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : L → β} (hf : IsLatticeSupermodular f) (hg : IsLatticeSupermodular g) :
    IsLatticeSupermodular (fun x => f x + g x) := fun x y => calc
  (f x + g x) + (f y + g y)
      = (f x + f y) + (g x + g y) := by ac_rfl
  _ ≤ (f (x ⊔ y) + f (x ⊓ y)) + (g (x ⊔ y) + g (x ⊓ y)) := add_le_add (hf x y) (hg x y)
  _ = (f (x ⊔ y) + g (x ⊔ y)) + (f (x ⊓ y) + g (x ⊓ y)) := by ac_rfl

theorem isLatticeSubmodular_sum {ι : Type*} [Lattice L] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] (s : Finset ι) {g : ι → L → β}
    (hg : ∀ i ∈ s, IsLatticeSubmodular (g i)) :
    IsLatticeSubmodular (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using isLatticeSubmodular_const (L := L) (0 : β)
  | insert i s' hi ih =>
    intro x y
    simpa only [Finset.sum_insert hi] using
      ((hg i (Finset.mem_insert_self i s')).add
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))) x y

theorem isLatticeSupermodular_sum {ι : Type*} [Lattice L] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] (s : Finset ι) {g : ι → L → β}
    (hg : ∀ i ∈ s, IsLatticeSupermodular (g i)) :
    IsLatticeSupermodular (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using isLatticeSupermodular_const (L := L) (0 : β)
  | insert i s' hi ih =>
    intro x y
    simpa only [Finset.sum_insert hi] using
      ((hg i (Finset.mem_insert_self i s')).add
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))) x y

theorem IsLatticeSubmodular.mul_nonneg [Lattice L] {f : L → ℝ}
    (hf : IsLatticeSubmodular f) {c : ℝ} (hc : 0 ≤ c) :
    IsLatticeSubmodular (fun x => c * f x) := fun x y => by
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hf x y) hc

theorem IsLatticeSupermodular.mul_nonneg [Lattice L] {f : L → ℝ}
    (hf : IsLatticeSupermodular f) {c : ℝ} (hc : 0 ≤ c) :
    IsLatticeSupermodular (fun x => c * f x) := fun x y => by
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hf x y) hc

/-- Precomposition with a lattice homomorphism preserves submodularity. -/
theorem IsLatticeSubmodular.comp_latticeHom [Lattice L₁] [Lattice L₂] [AddCommMonoid β]
    [Preorder β] {f : L₂ → β} (hf : IsLatticeSubmodular f) (h : LatticeHom L₁ L₂) :
    IsLatticeSubmodular (fun x => f (h x)) := fun x y => by
  dsimp only
  rw [map_sup, map_inf]
  exact hf (h x) (h y)

/-- Precomposition with a lattice homomorphism preserves supermodularity. -/
theorem IsLatticeSupermodular.comp_latticeHom [Lattice L₁] [Lattice L₂] [AddCommMonoid β]
    [Preorder β] {f : L₂ → β} (hf : IsLatticeSupermodular f) (h : LatticeHom L₁ L₂) :
    IsLatticeSupermodular (fun x => f (h x)) := fun x y => by
  dsimp only
  rw [map_sup, map_inf]
  exact hf (h x) (h y)

/-- Variable-scope restriction `x ↦ x ∘ scope` preserves submodularity on product lattices. -/
theorem IsLatticeSubmodular.comp_scope {V I D : Type*} [Lattice D] [AddCommMonoid β] [Preorder β]
    {f : (I → D) → β} (hf : IsLatticeSubmodular f) (scope : I → V) :
    IsLatticeSubmodular (fun x : V → D => f (x ∘ scope)) :=
  fun x y => hf (x ∘ scope) (y ∘ scope)

/-- Variable-scope restriction `x ↦ x ∘ scope` preserves supermodularity on product lattices. -/
theorem IsLatticeSupermodular.comp_scope {V I D : Type*} [Lattice D] [AddCommMonoid β] [Preorder β]
    {f : (I → D) → β} (hf : IsLatticeSupermodular f) (scope : I → V) :
    IsLatticeSupermodular (fun x : V → D => f (x ∘ scope)) :=
  fun x y => hf (x ∘ scope) (y ∘ scope)

/-- Global minimizers of a submodular lattice function are closed under join and meet. -/
theorem IsLatticeSubmodular.minimizer_sup_inf [Lattice L] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedCancelAddMonoid β] {f : L → β} (hf : IsLatticeSubmodular f) {x y : L}
    (hx : ∀ z, f x ≤ f z) (hy : ∀ z, f y ≤ f z) :
    f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x := by
  have hxy : f x = f y := le_antisymm (hx y) (hy x)
  have hsup : f x ≤ f (x ⊔ y) := hx (x ⊔ y)
  have hinf : f x ≤ f (x ⊓ y) := hx (x ⊓ y)
  have hsum : f (x ⊔ y) + f (x ⊓ y) ≤ f x + f x := by
    simpa only [hxy] using hf x y
  constructor
  · exact le_antisymm
      (le_of_add_le_add_right ((add_le_add le_rfl hinf).trans hsum)) hsup
  · exact le_antisymm
      (le_of_add_le_add_left ((add_le_add hsup le_rfl).trans hsum)) hinf

/-- Global maximizers of a supermodular lattice function are closed under join and meet. -/
theorem IsLatticeSupermodular.maximizer_sup_inf [Lattice L] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedCancelAddMonoid β] {f : L → β} (hf : IsLatticeSupermodular f) {x y : L}
    (hx : ∀ z, f z ≤ f x) (hy : ∀ z, f z ≤ f y) :
    f (x ⊔ y) = f x ∧ f (x ⊓ y) = f x := by
  have hxy : f x = f y := le_antisymm (hy x) (hx y)
  have hsup : f (x ⊔ y) ≤ f x := hx (x ⊔ y)
  have hinf : f (x ⊓ y) ≤ f x := hx (x ⊓ y)
  have hsum : f x + f x ≤ f (x ⊔ y) + f (x ⊓ y) := by
    simpa only [hxy] using hf x y
  constructor
  · exact le_antisymm hsup
      (le_of_add_le_add_right (hsum.trans (add_le_add le_rfl hinf)))
  · exact le_antisymm hinf
      (le_of_add_le_add_left (hsum.trans (add_le_add hsup le_rfl)))

/-- Minimizing a submodular function over a finite nonempty lattice factor preserves
submodularity. -/
theorem IsLatticeSubmodular.inf'_snd [Lattice L₁] [Lattice L₂] [Fintype L₂] [Nonempty L₂]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : L₁ × L₂ → β} (hf : IsLatticeSubmodular f) :
    IsLatticeSubmodular (fun x => Finset.univ.inf' Finset.univ_nonempty fun y => f (x, y)) := by
  intro x₁ x₂
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => f (x₁, y))
  obtain ⟨y₂, _, hy₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => f (x₂, y))
  calc
    (Finset.univ.inf' Finset.univ_nonempty fun y => f (x₁ ⊔ x₂, y)) +
        (Finset.univ.inf' Finset.univ_nonempty fun y => f (x₁ ⊓ x₂, y))
        ≤ f (x₁ ⊔ x₂, y₁ ⊔ y₂) + f (x₁ ⊓ x₂, y₁ ⊓ y₂) :=
          add_le_add
            (Finset.inf'_le (fun y => f (x₁ ⊔ x₂, y)) (Finset.mem_univ (y₁ ⊔ y₂)))
            (Finset.inf'_le (fun y => f (x₁ ⊓ x₂, y)) (Finset.mem_univ (y₁ ⊓ y₂)))
    _ ≤ f (x₁, y₁) + f (x₂, y₂) := hf (x₁, y₁) (x₂, y₂)
    _ = (Finset.univ.inf' Finset.univ_nonempty fun y => f (x₁, y)) +
          (Finset.univ.inf' Finset.univ_nonempty fun y => f (x₂, y)) := by
          rw [hy₁, hy₂]

/-- Maximizing a supermodular function over a finite nonempty lattice factor preserves
supermodularity. -/
theorem IsLatticeSupermodular.sup'_snd [Lattice L₁] [Lattice L₂] [Fintype L₂] [Nonempty L₂]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : L₁ × L₂ → β} (hf : IsLatticeSupermodular f) :
    IsLatticeSupermodular (fun x => Finset.univ.sup' Finset.univ_nonempty fun y => f (x, y)) := by
  intro x₁ x₂
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => f (x₁, y))
  obtain ⟨y₂, _, hy₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => f (x₂, y))
  calc
    (Finset.univ.sup' Finset.univ_nonempty fun y => f (x₁, y)) +
        (Finset.univ.sup' Finset.univ_nonempty fun y => f (x₂, y))
        = f (x₁, y₁) + f (x₂, y₂) := by rw [hy₁, hy₂]
    _ ≤ f (x₁ ⊔ x₂, y₁ ⊔ y₂) + f (x₁ ⊓ x₂, y₁ ⊓ y₂) := hf (x₁, y₁) (x₂, y₂)
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun y => f (x₁ ⊔ x₂, y)) +
          (Finset.univ.sup' Finset.univ_nonempty fun y => f (x₁ ⊓ x₂, y)) :=
          add_le_add
            (Finset.le_sup' (fun y => f (x₁ ⊔ x₂, y)) (Finset.mem_univ (y₁ ⊔ y₂)))
            (Finset.le_sup' (fun y => f (x₁ ⊓ x₂, y)) (Finset.mem_univ (y₁ ⊓ y₂)))

/-- **Birkhoff representation transport for submodularity**: a function on a nonempty finite
distributive lattice is submodular iff its transport along `OrderIso.lowerSetSupIrred` is
submodular on the ring family of lower sets of join-irreducible elements. -/
theorem isLatticeSubmodular_iff_lowerSetSupIrred [DistribLattice L] [Fintype L] [OrderBot L]
    [DecidablePred (SupIrred (α := L))] [AddCommMonoid β] [Preorder β] {f : L → β} :
    IsLatticeSubmodular f ↔
      IsLatticeSubmodular (fun s : LowerSet {a : L // SupIrred a} =>
        f (OrderIso.lowerSetSupIrred.symm s)) := by
  let e : L ≃o LowerSet {a : L // SupIrred a} := OrderIso.lowerSetSupIrred
  constructor
  · intro hf s t
    have hsup : e.symm (s ⊔ t) = e.symm s ⊔ e.symm t := map_sup e.symm s t
    have hinf : e.symm (s ⊓ t) = e.symm s ⊓ e.symm t := map_inf e.symm s t
    simpa only [e, hsup, hinf] using hf (e.symm s) (e.symm t)
  · intro hf x y
    have h := hf (e x) (e y)
    have hsup : e.symm (e x ⊔ e y) = x ⊔ y := by
      rw [← map_sup e, OrderIso.symm_apply_apply]
    have hinf : e.symm (e x ⊓ e y) = x ⊓ y := by
      rw [← map_inf e, OrderIso.symm_apply_apply]
    simpa only [e, hsup, hinf, OrderIso.symm_apply_apply] using h

/-- **Birkhoff representation transport for supermodularity**: a function on a nonempty finite
distributive lattice is supermodular iff its transport along `OrderIso.lowerSetSupIrred` is
supermodular on the ring family of lower sets of join-irreducible elements. -/
theorem isLatticeSupermodular_iff_lowerSetSupIrred [DistribLattice L] [Fintype L] [OrderBot L]
    [DecidablePred (SupIrred (α := L))] [AddCommMonoid β] [Preorder β] {f : L → β} :
    IsLatticeSupermodular f ↔
      IsLatticeSupermodular (fun s : LowerSet {a : L // SupIrred a} =>
        f (OrderIso.lowerSetSupIrred.symm s)) := by
  let e : L ≃o LowerSet {a : L // SupIrred a} := OrderIso.lowerSetSupIrred
  constructor
  · intro hf s t
    have hsup : e.symm (s ⊔ t) = e.symm s ⊔ e.symm t := map_sup e.symm s t
    have hinf : e.symm (s ⊓ t) = e.symm s ⊓ e.symm t := map_inf e.symm s t
    simpa only [e, hsup, hinf] using hf (e.symm s) (e.symm t)
  · intro hf x y
    have h := hf (e x) (e y)
    have hsup : e.symm (e x ⊔ e y) = x ⊔ y := by
      rw [← map_sup e, OrderIso.symm_apply_apply]
    have hinf : e.symm (e x ⊓ e y) = x ⊓ y := by
      rw [← map_inf e, OrderIso.symm_apply_apply]
    simpa only [e, hsup, hinf, OrderIso.symm_apply_apply] using h

end LatticeModularity

/-! ## : Lovász piecewise-linear extension and convexity equivalence -/

section LovaszExtension

/-! ### Elementary summation and topological-sorting helpers -/

private theorem sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g (i + 1) - g i) = g b - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      ring

private theorem sum_fin_mul_sub_eq_abel :
    ∀ {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (g : ℕ → ℝ), g 0 = 0 →
      ∑ k : Fin n, c k * (g (k.val + 1) - g k.val) =
        c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * g n +
          ∑ k : Fin (n - 1),
            (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * g (k.val + 1)
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, c, g, hg0 => by
    simp [hg0]
  | m + 2, _, c, g, hg0 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih :
        ∑ k : Fin (m + 1), c k.castSucc * (g (k.val + 1) - g k.val) =
          c (⟨m, by omega⟩ : Fin (m + 1)).castSucc * g (m + 1) +
            ∑ k : Fin m,
              (c (⟨k.val, by omega⟩ : Fin (m + 1)).castSucc -
               c (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc) * g (k.val + 1) :=
      sum_fin_mul_sub_eq_abel (n := m + 1) (Nat.succ_pos m) (fun k => c k.castSucc) g hg0
    rw [ih]
    have hsplit :
        ∑ k : Fin (m + 2 - 1),
          (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * g (k.val + 1) =
        (∑ k : Fin m,
          (c (⟨k.val, by omega⟩ : Fin (m + 1)).castSucc -
           c (⟨k.val + 1, by omega⟩ : Fin (m + 1)).castSucc) * g (k.val + 1)) +
        (c ⟨m, by omega⟩ - c ⟨m + 1, by omega⟩) * g (m + 1) := by
      change ∑ k : Fin (m + 1),
          (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * g (k.val + 1) = _
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hlast : Fin.last (m + 1) = ⟨m + 1, by omega⟩ := rfl
    have hc1 : (⟨m, by omega⟩ : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := rfl
    have hc2 : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = (⟨m + 1, by omega⟩ : Fin (m + 2)) := rfl
    rw [hlast, hc1, hc2]
    ring

private theorem le_add_sum_chain_of_antitone_unit {n : ℕ} (c : Fin n → ℝ) (g : ℕ → ℝ) (m : ℝ)
    (hc_anti : Antitone c) (hc_unit : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (hg_lb : ∀ k ≤ n, m ≤ g k) :
    m ≤ g 0 + ∑ k : Fin n, c k * (g (k.val + 1) - g k.val) := by
  by_cases hn : n = 0
  · subst hn
    simpa using hg_lb 0 (le_refl 0)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let G : ℕ → ℝ := fun k => g k - g 0
    have hG0 : G 0 = 0 := by simp [G]
    have hrew :
        ∑ k : Fin n, c k * (g (k.val + 1) - g k.val) =
        ∑ k : Fin n, c k * (G (k.val + 1) - G k.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [G]
      ring
    rw [hrew, sum_fin_mul_sub_eq_abel hpos c G hG0]
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
    let firstIdx : Fin n := ⟨0, hpos⟩
    have h1 : c lastIdx * (m - g 0) ≤ c lastIdx * G n :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hg_lb n le_rfl) (g 0)) (hc_unit lastIdx).1
    have h2 :
        ∑ k : Fin (n - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * (m - g 0) ≤
        ∑ k : Fin (n - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * G (k.val + 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hdiff : 0 ≤ c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩ :=
        sub_nonneg.mpr (hc_anti (show (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ from
          Nat.le_succ k.val))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hg_lb (k.val + 1) (by omega)) (g 0)) hdiff
    have htele :
        ∑ k : Fin (n - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) =
          c firstIdx - c lastIdx := by
      let u : ℕ → ℝ := fun j => if hj : j < n then c ⟨j, hj⟩ else 0
      have hico :
          ∑ k : Fin (n - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) =
          -(∑ i ∈ Finset.Ico 0 (n - 1), (u (i + 1) - u i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro k _
          have hk1 : k.val < n := by omega
          have hk2 : k.val + 1 < n := by omega
          simp only [u, hk1, hk2, ↓reduceDIte]
          ring
      rw [hico, sum_Ico_sub_succ u (Nat.zero_le _)]
      have h0 : 0 < n := hpos
      have hlast : n - 1 < n := Nat.sub_lt hpos Nat.one_pos
      simp only [u, h0, hlast, ↓reduceDIte]
      ring
    have hsum_const :
        (∑ k : Fin (n - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * (m - g 0)) =
        (c firstIdx - c lastIdx) * (m - g 0) := by
      rw [← Finset.sum_mul, htele]
    have hcoeff : 0 ≤ 1 - c firstIdx := sub_nonneg.mpr (hc_unit firstIdx).2
    have hmg : m ≤ g 0 := hg_lb 0 (Nat.zero_le n)
    have hcomb : m ≤ g 0 + (c lastIdx * (m - g 0) + (c firstIdx - c lastIdx) * (m - g 0)) := by
      nlinarith
    linarith

private theorem exists_equiv_of_isStrictOrder_aux :
    ∀ (n : ℕ) {P : Type*} [Fintype P] (_hcard : Fintype.card P = n)
      (r : P → P → Prop) [IsStrictOrder P r],
      ∃ π : Fin n ≃ P, ∀ i j : Fin n, r (π i) (π j) → i < j
  | 0, P, _, hcard, _, _ => by
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) P, fun i => Fin.elim0 i⟩
  | n + 1, P, _, hcard, r, hr => by
    classical
    have hpos : 0 < Fintype.card P := by omega
    have : Nonempty P := Fintype.card_pos_iff.mp hpos
    have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
    let m : P := hwf.min Set.univ Set.univ_nonempty
    have hm : ∀ y : P, ¬ r y m := fun y => hwf.not_lt_min Set.univ (Set.mem_univ y)
    let P' := {p : P // p ≠ m}
    have hcard' : Fintype.card P' = n := by
      change Fintype.card {p : P // ¬ p = m} = n
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    let r' : P' → P' → Prop := fun a b => r a.val b.val
    have : IsStrictOrder P' r' :=
      { irrefl := fun a => hr.irrefl a.val
        trans := fun _ _ _ h1 h2 => hr.trans _ _ _ h1 h2 }
    obtain ⟨π', hπ'⟩ := exists_equiv_of_isStrictOrder_aux n hcard' r'
    let toFun : Fin (n + 1) → P := Fin.cases m (fun i => (π' i).val)
    let invFun : P → Fin (n + 1) := fun p =>
      if hp : p = m then 0 else (π'.symm ⟨p, hp⟩).succ
    let π : Fin (n + 1) ≃ P :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp [toFun, invFun]
          · intro j
            have hne : (π' j).val ≠ m := (π' j).property
            simp [toFun, invFun, hne]
        right_inv := fun p => by
          by_cases hp : p = m
          · subst hp
            simp [toFun, invFun]
          · simp [toFun, invFun, hp] }
    refine ⟨π, fun i j => ?_⟩
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd hij (hr.irrefl m)
      · intro j' _; exact Fin.succ_pos j'
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd hij (hm (π' i').val)
      · intro j' hij; exact Fin.succ_lt_succ_iff.mpr (hπ' i' j' hij)

private theorem exists_equiv_of_isStrictOrder {P : Type*} [Fintype P]
    (r : P → P → Prop) [IsStrictOrder P r] :
    ∃ π : Fin (Fintype.card P) ≃ P, ∀ i j : Fin (Fintype.card P), r (π i) (π j) → i < j :=
  exists_equiv_of_isStrictOrder_aux (Fintype.card P) rfl r

private theorem exists_antitone_equiv {α : Type*} [Fintype α] (x : α → ℝ) :
    ∃ π : Fin (Fintype.card α) ≃ α, Antitone (x ∘ π) := by
  let r : α → α → Prop := fun a b => x b < x a
  have : IsStrictOrder α r :=
    { irrefl := fun a => lt_irrefl (x a)
      trans := fun _ _ _ h1 h2 => lt_trans h2 h1 }
  obtain ⟨π, hπ⟩ := exists_equiv_of_isStrictOrder r
  refine ⟨π, fun i j hij => ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd (hπ j i hlt) (not_lt.mpr hij)

private theorem exists_linearExtension_antitone {P : Type*} [Fintype P] [PartialOrder P]
    {x : P → ℝ} (hx : Antitone x) :
    ∃ π : Fin (Fintype.card P) ≃ P,
      Antitone (x ∘ π) ∧ ∀ p q : P, p < q → π.symm p < π.symm q := by
  let r : P → P → Prop := fun p q => x q < x p ∨ (x p = x q ∧ p < q)
  have : IsStrictOrder P r :=
    { irrefl := fun p h => by
        rcases h with hlt | ⟨_, hlt⟩
        · exact lt_irrefl _ hlt
        · exact lt_irrefl _ hlt
      trans := fun p q s h1 h2 => by
        rcases h1 with h1 | ⟨heq1, hlt1⟩ <;> rcases h2 with h2 | ⟨heq2, hlt2⟩
        · exact Or.inl (lt_trans h2 h1)
        · exact Or.inl (heq2 ▸ h1)
        · exact Or.inl (heq1.symm ▸ h2)
        · exact Or.inr ⟨heq1.trans heq2, lt_trans hlt1 hlt2⟩ }
  obtain ⟨π, hπ⟩ := exists_equiv_of_isStrictOrder r
  refine ⟨π, ?_, ?_⟩
  · intro i j hij
    by_contra hlt
    push Not at hlt
    exact absurd (hπ j i (Or.inl hlt)) (not_lt.mpr hij)
  · intro p q hpq
    have hle : x q ≤ x p := hx hpq.le
    have hr : r p q := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq.symm, hpq⟩
    have hπ' := hπ (π.symm p) (π.symm q)
    simpa only [Equiv.apply_symm_apply] using hπ' (by simpa only [Equiv.apply_symm_apply] using hr)

/-! ### Boolean set-function Lovász extension on `Finset α → ℝ` -/

section BooleanLovasz

variable {α : Type*}

/-- Indicator vector `1_S : α → ℝ` of a finite set `S : Finset α`. -/
@[expose] def indicator [DecidableEq α] (S : Finset α) : α → ℝ :=
  fun a => if a ∈ S then 1 else 0

/-- The unit hypercube `[0, 1]^α ⊆ (α → ℝ)`. -/
@[expose] def unitCube (α : Type*) : Set (α → ℝ) :=
  {x | ∀ a, 0 ≤ x a ∧ x a ≤ 1}

theorem indicator_mem_unitCube [DecidableEq α] (S : Finset α) :
    indicator S ∈ unitCube α := fun a => by
  dsimp only [indicator]
  split_ifs <;> constructor <;> norm_num

theorem convex_unitCube (α : Type*) : Convex ℝ (unitCube α) := by
  intro x hx y hy a b ha hb hab p
  have hx' := hx p
  have hy' := hy p
  constructor
  · change 0 ≤ a * x p + b * y p
    nlinarith
  · change a * x p + b * y p ≤ 1
    nlinarith

/-- The canonical piecewise-linear **Lovász extension** of a set function `f : Finset α → ℝ` to
all of `α → ℝ`, expressed directly as a finite sum over the distinct coordinate levels of `x`. -/
noncomputable def lovaszExt [Fintype α] [DecidableEq α] (f : Finset α → ℝ) (x : α → ℝ) : ℝ :=
  open scoped Classical in
  f ∅ + ∑ v ∈ Finset.univ.image x,
    v * (f (Finset.univ.filter fun a => v ≤ x a) - f (Finset.univ.filter fun a => v < x a))

/-- Adding values outside the coordinate image of `x` does not change `lovaszExt f x`. -/
theorem lovaszExt_eq_sum_of_image_subset [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    (x : α → ℝ) {T : Finset ℝ} (hT : Finset.univ.image x ⊆ T) :
    lovaszExt f x =
      open scoped Classical in
      f ∅ + ∑ v ∈ T,
        v * (f (Finset.univ.filter fun a => v ≤ x a) -
             f (Finset.univ.filter fun a => v < x a)) := by
  classical
  unfold lovaszExt
  congr 1
  refine Finset.sum_subset hT fun v _ hv => ?_
  have hne : ∀ a : α, x a ≠ v := fun a hax => hv (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hax⟩)
  have hfilt : (Finset.univ.filter fun a => v ≤ x a) = Finset.univ.filter fun a => v < x a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne h (hne a).symm, le_of_lt⟩
  rw [hfilt, sub_self, mul_zero]

/-- The Lovász extension agrees with `f` on every `{0, 1}` indicator vector. -/
theorem lovaszExt_indicator [Fintype α] [DecidableEq α] (f : Finset α → ℝ) (S : Finset α) :
    lovaszExt f (indicator S) = f S := by
  classical
  have hsub : Finset.univ.image (indicator S) ⊆ ({0, 1} : Finset ℝ) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    dsimp only [indicator]
    split_ifs <;> simp
  rw [lovaszExt_eq_sum_of_image_subset f (indicator S) hsub]
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  rw [Finset.sum_pair hne]
  have hge1 : (Finset.univ.filter fun a => (1 : ℝ) ≤ indicator S a) = S := by
    ext a
    rw [Finset.mem_filter]
    by_cases ha : a ∈ S <;> simp [indicator, ha]
  have hgt1 : (Finset.univ.filter fun a => (1 : ℝ) < indicator S a) = ∅ := by
    ext a
    rw [Finset.mem_filter]
    by_cases ha : a ∈ S <;> simp [indicator, ha]
  rw [hge1, hgt1]
  ring

@[simp] theorem lovaszExt_zero [Fintype α] [DecidableEq α] (f : Finset α → ℝ) :
    lovaszExt f 0 = f ∅ := by
  have h0 : (0 : α → ℝ) = indicator (∅ : Finset α) := by
    funext a
    simp [indicator]
  rw [h0, lovaszExt_indicator]

/-- On the midpoint of two indicator vectors, `lovaszExt` evaluates to the average of
`f (A ∪ B)` and `f (A ∩ B)`. -/
theorem lovaszExt_midpoint_indicator [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    (A B : Finset α) :
    lovaszExt f ((1 / 2 : ℝ) • indicator A + (1 / 2 : ℝ) • indicator B) =
      (f (A ∪ B) + f (A ∩ B)) / 2 := by
  classical
  set z : α → ℝ := (1 / 2 : ℝ) • indicator A + (1 / 2 : ℝ) • indicator B
  have hsub : Finset.univ.image z ⊆ ({0, 1 / 2, 1} : Finset ℝ) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    change (1 / 2 : ℝ) * indicator A a + (1 / 2 : ℝ) * indicator B a ∈ ({0, 1 / 2, 1} : Finset ℝ)
    dsimp only [indicator]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB]
    norm_num
  rw [lovaszExt_eq_sum_of_image_subset f z hsub]
  have h01 : (0 : ℝ) ∉ ({1 / 2, 1} : Finset ℝ) := by simp
  have h12 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [Finset.sum_insert h01, Finset.sum_pair h12]
  have hgeHalf : (Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ z a) = A ∪ B := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * indicator A a + (1 / 2 : ℝ) * indicator B a ↔ _
    dsimp only [indicator]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB]
  have hgtHalf : (Finset.univ.filter fun a => (1 / 2 : ℝ) < z a) = A ∩ B := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    change (1 / 2 : ℝ) < (1 / 2 : ℝ) * indicator A a + (1 / 2 : ℝ) * indicator B a ↔ _
    dsimp only [indicator]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB]
  have hgeOne : (Finset.univ.filter fun a => (1 : ℝ) ≤ z a) = A ∩ B := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    change (1 : ℝ) ≤ (1 / 2 : ℝ) * indicator A a + (1 / 2 : ℝ) * indicator B a ↔ _
    dsimp only [indicator]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB] <;> norm_num
  have hgtOne : (Finset.univ.filter fun a => (1 : ℝ) < z a) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    change ¬ ((1 : ℝ) < (1 / 2 : ℝ) * indicator A a + (1 / 2 : ℝ) * indicator B a)
    dsimp only [indicator]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB] <;> norm_num
  rw [hgeHalf, hgtHalf, hgeOne, hgtOne]
  ring

theorem lovaszExt_neg [Fintype α] [DecidableEq α] (f : Finset α → ℝ) (x : α → ℝ) :
    lovaszExt (fun S => -f S) x = -lovaszExt f x := by
  classical
  unfold lovaszExt
  simp only [neg_sub_neg]
  have hterm :
      ∑ v ∈ Finset.univ.image x,
        v * (f (Finset.univ.filter fun a => v < x a) -
             f (Finset.univ.filter fun a => v ≤ x a)) =
      -(∑ v ∈ Finset.univ.image x,
        v * (f (Finset.univ.filter fun a => v ≤ x a) -
             f (Finset.univ.filter fun a => v < x a))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hterm]
  ring

theorem lovaszExt_add [Fintype α] [DecidableEq α] (f g : Finset α → ℝ) (x : α → ℝ) :
    lovaszExt (fun S => f S + g S) x = lovaszExt f x + lovaszExt g x := by
  classical
  unfold lovaszExt
  have hsum :
      ∑ v ∈ Finset.univ.image x,
        v * ((f (Finset.univ.filter fun a => v ≤ x a) +
              g (Finset.univ.filter fun a => v ≤ x a)) -
             (f (Finset.univ.filter fun a => v < x a) +
              g (Finset.univ.filter fun a => v < x a))) =
      (∑ v ∈ Finset.univ.image x,
        v * (f (Finset.univ.filter fun a => v ≤ x a) -
             f (Finset.univ.filter fun a => v < x a))) +
      (∑ v ∈ Finset.univ.image x,
        v * (g (Finset.univ.filter fun a => v ≤ x a) -
             g (Finset.univ.filter fun a => v < x a))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hsum]
  ring

/-- Positive homogeneity (up to the `f ∅` offset) of the Lovász extension:
`lovaszExt f (c • x) = (1 - c) * f ∅ + c * lovaszExt f x` for all `c ≥ 0`. -/
theorem lovaszExt_smul_nonneg [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : α → ℝ) :
    lovaszExt f (c • x) = (1 - c) * f ∅ + c * lovaszExt f x := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [lovaszExt_zero]
  · unfold lovaszExt
    have himg : Finset.univ.image (c • x) = (Finset.univ.image x).image (fun v => c * v) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun ⟨a, ha⟩ => ⟨x a, ⟨a, rfl⟩, ha⟩, fun ⟨v, ⟨a, hv⟩, hvy⟩ => ⟨a, hv ▸ hvy⟩⟩
    rw [himg, Finset.sum_image (fun u _ v _ huv => mul_left_cancel₀ hcpos.ne' huv)]
    have hsum :
        ∑ v ∈ Finset.univ.image x,
          c * v * (f (Finset.univ.filter fun a => c * v ≤ (c • x) a) -
                   f (Finset.univ.filter fun a => c * v < (c • x) a)) =
        c * ∑ v ∈ Finset.univ.image x,
          v * (f (Finset.univ.filter fun a => v ≤ x a) -
               f (Finset.univ.filter fun a => v < x a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hge : (Finset.univ.filter fun a => c * v ≤ (c • x) a) =
          Finset.univ.filter fun a => v ≤ x a := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_iff_right₀ hcpos
      have hgt : (Finset.univ.filter fun a => c * v < (c • x) a) =
          Finset.univ.filter fun a => v < x a := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
        exact mul_lt_mul_iff_right₀ hcpos
      rw [hge, hgt, mul_assoc]
    rw [hsum]
    ring

/-- The `k`-element prefix `{π 0, …, π (k - 1)}` induced by an ordering `π : Fin n ≃ α`. -/
@[expose] def chainPrefix [Fintype α] {n : ℕ} (π : Fin n ≃ α) (k : ℕ) : Finset α :=
  Finset.univ.filter fun a => (π.symm a).val < k

@[simp] theorem chainPrefix_zero [Fintype α] {n : ℕ} (π : Fin n ≃ α) :
    chainPrefix π 0 = ∅ := by
  ext a
  simp [chainPrefix]

@[simp] theorem chainPrefix_card [Fintype α] (π : Fin (Fintype.card α) ≃ α) :
    chainPrefix π (Fintype.card α) = Finset.univ := by
  ext a
  simp [chainPrefix]

theorem chainPrefix_succ [Fintype α] [DecidableEq α] {n : ℕ} (π : Fin n ≃ α) (k : Fin n) :
    chainPrefix π (k.val + 1) = insert (π k) (chainPrefix π k.val) := by
  ext a
  simp only [chainPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
    · exact Or.inr hlt
    · left
      have hsymm : π.symm a = k := Fin.ext heq
      rw [← hsymm, Equiv.apply_symm_apply]
  · rintro (rfl | hlt)
    · simp
    · omega

theorem notMem_chainPrefix [Fintype α] {n : ℕ} (π : Fin n ≃ α) (k : Fin n) :
    π k ∉ chainPrefix π k.val := by
  simp [chainPrefix]

/-- **Sorted-chain piecewise-linear representation of `lovaszExt`**: for every ordering
`π : Fin (Fintype.card α) ≃ α` sorting `x` in non-increasing order, `lovaszExt f x` equals the
affine functional `f ∅ + ∑ k, x (π k) * (f (S_{k+1}) - f (S_k))`. -/
theorem lovaszExt_eq_sum_chain [Fintype α] [DecidableEq α] (f : Finset α → ℝ) (x : α → ℝ)
    {π : Fin (Fintype.card α) ≃ α} (hπ : Antitone (x ∘ π)) :
    lovaszExt f x =
      f ∅ + ∑ k : Fin (Fintype.card α),
        x (π k) * (f (chainPrefix π (k.val + 1)) - f (chainPrefix π k.val)) := by
  classical
  unfold lovaszExt
  congr 1
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image x) (g := fun k => x (π k))
    (fun k _ => Finset.mem_image.mpr ⟨π k, Finset.mem_univ _, rfl⟩)]
  refine Finset.sum_congr rfl fun v hv => ?_
  set Fv : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun k => x (π k) = v
  have hFv_ne : Fv.Nonempty := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨π.symm a, by simp [Fv]⟩
  let loFin := Fv.min' hFv_ne
  let hiFin := Fv.max' hFv_ne
  have hlo_mem : loFin ∈ Fv := Finset.min'_mem Fv hFv_ne
  have hhi_mem : hiFin ∈ Fv := Finset.max'_mem Fv hFv_ne
  have hlo_eq : x (π loFin) = v := (Finset.mem_filter.mp hlo_mem).2
  have hhi_eq : x (π hiFin) = v := (Finset.mem_filter.mp hhi_mem).2
  have hle_lohi : loFin.val ≤ hiFin.val := Finset.min'_le Fv hiFin hhi_mem
  have hFv_iff :
      ∀ k : Fin (Fintype.card α), k ∈ Fv ↔ loFin.val ≤ k.val ∧ k.val < hiFin.val + 1 := by
    intro k
    constructor
    · intro hk
      exact ⟨Finset.min'_le Fv k hk, Nat.lt_succ_of_le (Finset.le_max' Fv k hk)⟩
    · rintro ⟨h1, h2⟩
      have h2' : k ≤ hiFin := Nat.le_of_lt_succ h2
      have hle1 : x (π k) ≤ v := hlo_eq ▸ hπ h1
      have hle2 : v ≤ x (π k) := hhi_eq ▸ hπ h2'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_antisymm hle1 hle2⟩
  have hsum_eq :
      ∑ k ∈ Fv, x (π k) * (f (chainPrefix π (k.val + 1)) - f (chainPrefix π k.val)) =
        v * ∑ i ∈ Finset.Ico loFin.val (hiFin.val + 1),
          (f (chainPrefix π (i + 1)) - f (chainPrefix π i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr ((hFv_iff k).mp hk)
    · intro k₁ _ k₂ _ hval
      exact Fin.ext hval
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      have hi_lt : i < Fintype.card α := lt_of_lt_of_le h2 (Nat.succ_le_of_lt hiFin.isLt)
      exact ⟨⟨i, hi_lt⟩, (hFv_iff ⟨i, hi_lt⟩).mpr ⟨h1, h2⟩, rfl⟩
    · intro k hk
      rw [(Finset.mem_filter.mp hk).2]
  rw [hsum_eq, sum_Ico_sub_succ (fun i => f (chainPrefix π i)) (Nat.le_succ_of_le hle_lohi)]
  have hSlo : chainPrefix π loFin.val = Finset.univ.filter fun a => v < x a := by
    ext a
    simp only [chainPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have hle : v ≤ x a := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hlo_eq] using
          hπ (le_of_lt (show π.symm a < loFin from hlt))
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hmem : π.symm a ∈ Fv := by
        simp [Fv, heq.symm]
      have hge : loFin ≤ π.symm a := Finset.min'_le Fv (π.symm a) hmem
      exact not_lt.mpr hge hlt
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : x a ≤ v := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hlo_eq] using
          hπ (show loFin ≤ π.symm a from hge)
      exact not_lt.mpr hle hlt
  have hShi : chainPrefix π (hiFin.val + 1) = Finset.univ.filter fun a => v ≤ x a := by
    ext a
    simp only [chainPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have hle : π.symm a ≤ hiFin := Nat.le_of_lt_succ hlt
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, hhi_eq] using hπ hle
    · intro hle
      by_contra hgt
      push Not at hgt
      have hlt : hiFin < π.symm a := hgt
      have hle' : x a ≤ v := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hhi_eq] using hπ (le_of_lt hlt)
      have hmem : π.symm a ∈ Fv := by
        simp [Fv, le_antisymm hle' hle]
      exact not_lt.mpr (Finset.le_max' Fv (π.symm a) hmem) hlt
  rw [hSlo, hShi]

/-- On the unit hypercube `[0, 1]^α`, `lovaszExt f x` is bounded below by the discrete minimum
of `f` over `Finset α`. -/
theorem inf'_le_lovaszExt_of_mem_unitCube [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    {x : α → ℝ} (hx : x ∈ unitCube α) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ lovaszExt f x := by
  obtain ⟨π, hπ⟩ := exists_antitone_equiv x
  rw [lovaszExt_eq_sum_chain f x hπ]
  simpa only [chainPrefix_zero] using
    le_add_sum_chain_of_antitone_unit (fun k => x (π k)) (fun k => f (chainPrefix π k))
      (Finset.univ.inf' Finset.univ_nonempty f) hπ (fun k => hx (π k))
      (fun k _ => Finset.inf'_le f (Finset.mem_univ (chainPrefix π k)))

/-- On the unit hypercube `[0, 1]^α`, `lovaszExt f x` is bounded above by the discrete maximum
of `f` over `Finset α`. -/
theorem lovaszExt_le_sup'_of_mem_unitCube [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    {x : α → ℝ} (hx : x ∈ unitCube α) :
    lovaszExt f x ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  have h := inf'_le_lovaszExt_of_mem_unitCube (fun S => -f S) hx
  rw [lovaszExt_neg] at h
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun S => -f S) =
      -(Finset.univ.sup' Finset.univ_nonempty f) := by
    apply le_antisymm
    · obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [hS]
      exact Finset.inf'_le (fun S => -f S) (Finset.mem_univ S)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun S _ => ?_
      exact neg_le_neg (Finset.le_sup' f (Finset.mem_univ S))
  linarith

/-- The **base polyhedron** `B(f)` associated with a set function `f : Finset α → ℝ`. -/
@[expose] def basePolyhedron [Fintype α] (f : Finset α → ℝ) : Set (α → ℝ) :=
  {y | (∀ S : Finset α, ∑ a ∈ S, y a ≤ f S - f ∅) ∧ ∑ a : α, y a = f Finset.univ - f ∅}

/-- **Edmonds' greedy vertex** associated with an ordering `π : Fin (Fintype.card α) ≃ α`. -/
@[expose] def edmondsGreedy [Fintype α] (f : Finset α → ℝ)
    (π : Fin (Fintype.card α) ≃ α) : α → ℝ :=
  fun a => f (chainPrefix π ((π.symm a).val + 1)) - f (chainPrefix π (π.symm a).val)

/-- **Edmonds' greedy theorem**: when `f` is submodular, every greedy vertex belongs to the
base polyhedron `basePolyhedron f`. -/
theorem edmondsGreedy_mem_basePolyhedron [Fintype α] [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsLatticeSubmodular f) (π : Fin (Fintype.card α) ≃ α) :
    edmondsGreedy f π ∈ basePolyhedron f := by
  constructor
  · intro S
    let g : ℕ → ℝ := fun k => f (S ∩ chainPrefix π k)
    have htele :
        ∑ k : Fin (Fintype.card α), (g (k.val + 1) - g k.val) = f S - f ∅ := by
      have hico :
          ∑ k : Fin (Fintype.card α), (g (k.val + 1) - g k.val) =
          ∑ i ∈ Finset.Ico 0 (Fintype.card α), (g (i + 1) - g i) := by
        refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro i hi
          exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hico, sum_Ico_sub_succ g (Nat.zero_le _)]
      simp [g]
    rw [← htele]
    have hsumS :
        ∑ a ∈ S, edmondsGreedy f π a =
          ∑ k : Fin (Fintype.card α), if π k ∈ S then edmondsGreedy f π (π k) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun a => π.symm a) ?_ ?_ ?_ ?_
      · intro a ha
        simp [ha]
      · intro a₁ _ a₂ _ h
        exact π.symm.injective h
      · intro k hk
        exact ⟨π k, (Finset.mem_filter.mp hk).2, Equiv.symm_apply_apply π k⟩
      · intro a _
        simp
    rw [hsumS]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : π k ∈ S
    · simp only [hk, ↓reduceIte, edmondsGreedy, Equiv.symm_apply_apply, g]
      have hstep := hf (chainPrefix π k.val) (S ∩ chainPrefix π (k.val + 1))
      have hunion : chainPrefix π k.val ∪ (S ∩ chainPrefix π (k.val + 1)) =
          chainPrefix π (k.val + 1) := by
        rw [chainPrefix_succ π k]
        ext a
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro (ha | ⟨_, rfl | ha⟩)
          · exact Or.inr ha
          · exact Or.inl rfl
          · exact Or.inr ha
        · rintro (rfl | ha)
          · exact Or.inr ⟨hk, Or.inl rfl⟩
          · exact Or.inl ha
      have hinter : chainPrefix π k.val ∩ (S ∩ chainPrefix π (k.val + 1)) =
          S ∩ chainPrefix π k.val := by
        rw [chainPrefix_succ π k]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hS, _⟩
          exact ⟨hS, ha⟩
        · rintro ⟨hS, ha⟩
          exact ⟨ha, hS, Or.inr ha⟩
      change f (chainPrefix π k.val ∪ (S ∩ chainPrefix π (k.val + 1))) +
          f (chainPrefix π k.val ∩ (S ∩ chainPrefix π (k.val + 1))) ≤
          f (chainPrefix π k.val) + f (S ∩ chainPrefix π (k.val + 1)) at hstep
      rw [hunion, hinter] at hstep
      linarith
    · simp only [hk, ↓reduceIte, g]
      have heq : S ∩ chainPrefix π (k.val + 1) = S ∩ chainPrefix π k.val := by
        rw [chainPrefix_succ π k]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hS, rfl | ha⟩
          · exact absurd hS hk
          · exact ⟨hS, ha⟩
        · rintro ⟨hS, ha⟩
          exact ⟨hS, Or.inr ha⟩
      rw [heq, sub_self]
  · have hrew :
        ∑ a : α, edmondsGreedy f π a =
          ∑ k : Fin (Fintype.card α),
            (f (chainPrefix π (k.val + 1)) - f (chainPrefix π k.val)) := by
      refine Fintype.sum_equiv π.symm _ _ fun a => ?_
      rfl
    rw [hrew]
    have hico :
        ∑ k : Fin (Fintype.card α),
          (f (chainPrefix π (k.val + 1)) - f (chainPrefix π k.val)) =
        ∑ i ∈ Finset.Ico 0 (Fintype.card α),
          (f (chainPrefix π (i + 1)) - f (chainPrefix π i)) := by
      refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro i hi
        exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hico, sum_Ico_sub_succ (fun i => f (chainPrefix π i)) (Nat.zero_le _),
      chainPrefix_card, chainPrefix_zero]

/-- For every `y` in the base polyhedron `basePolyhedron f` and every `x : α → ℝ`, the linear
pairing `∑ a, x a * y a` is bounded above by `lovaszExt f x - f ∅`. -/
theorem sum_mul_le_lovaszExt_sub_empty [Fintype α] [DecidableEq α] {f : Finset α → ℝ}
    {y : α → ℝ} (hy : y ∈ basePolyhedron f) (x : α → ℝ) :
    ∑ a : α, x a * y a ≤ lovaszExt f x - f ∅ := by
  obtain ⟨π, hπ⟩ := exists_antitone_equiv x
  rw [lovaszExt_eq_sum_chain f x hπ, add_sub_cancel_left]
  by_cases hn : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hn
    simp
  · have hpos : 0 < Fintype.card α := Nat.pos_of_ne_zero hn
    let Y : ℕ → ℝ := fun k => ∑ a ∈ chainPrefix π k, y a
    let F : ℕ → ℝ := fun k => f (chainPrefix π k) - f ∅
    have hY0 : Y 0 = 0 := by simp [Y]
    have hF0 : F 0 = 0 := by simp [F]
    have hYstep : ∀ k : Fin (Fintype.card α), Y (k.val + 1) - Y k.val = y (π k) := fun k => by
      dsimp only [Y]
      rw [chainPrefix_succ π k, Finset.sum_insert (notMem_chainPrefix π k)]
      ring
    have hLHS :
        ∑ a : α, x a * y a =
          ∑ k : Fin (Fintype.card α), x (π k) * (Y (k.val + 1) - Y k.val) := by
      rw [← Equiv.sum_comp π (fun a => x a * y a)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hYstep k]
    have hRHS :
        ∑ k : Fin (Fintype.card α),
          x (π k) * (f (chainPrefix π (k.val + 1)) - f (chainPrefix π k.val)) =
        ∑ k : Fin (Fintype.card α), x (π k) * (F (k.val + 1) - F k.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      ring
    rw [hLHS, hRHS, sum_fin_mul_sub_eq_abel hpos (fun k => x (π k)) Y hY0,
      sum_fin_mul_sub_eq_abel hpos (fun k => x (π k)) F hF0]
    have htop : Y (Fintype.card α) = F (Fintype.card α) := by
      dsimp only [Y, F]
      rw [chainPrefix_card]
      exact hy.2
    rw [htop]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have hdiff : 0 ≤ x (π ⟨k.val, by omega⟩) - x (π ⟨k.val + 1, by omega⟩) :=
      sub_nonneg.mpr (hπ (show (⟨k.val, by omega⟩ : Fin (Fintype.card α)) ≤
        ⟨k.val + 1, by omega⟩ by exact Nat.le_succ k.val))
    exact mul_le_mul_of_nonneg_left (hy.1 (chainPrefix π (k.val + 1))) hdiff

/-- Along any ordering `π` sorting `x` in non-increasing order, the linear pairing with
`edmondsGreedy f π` attains `lovaszExt f x - f ∅` exactly. -/
theorem sum_mul_edmondsGreedy_eq_lovaszExt_sub_empty [Fintype α] [DecidableEq α]
    (f : Finset α → ℝ) (x : α → ℝ) {π : Fin (Fintype.card α) ≃ α} (hπ : Antitone (x ∘ π)) :
    ∑ a : α, x a * edmondsGreedy f π a = lovaszExt f x - f ∅ := by
  rw [lovaszExt_eq_sum_chain f x hπ, add_sub_cancel_left, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [edmondsGreedy]

/-- **Lovász's Theorem (forward direction)**: if `f : Finset α → ℝ` is submodular, then its
Lovász extension `lovaszExt f` is convex on all of `α → ℝ`. -/
theorem lovaszExt_convexOn_univ [Fintype α] [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsLatticeSubmodular f) :
    ConvexOn ℝ Set.univ (lovaszExt f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨π, hπ⟩ := exists_antitone_equiv (a • x + b • y)
  have hmem : edmondsGreedy f π ∈ basePolyhedron f := edmondsGreedy_mem_basePolyhedron hf π
  have hxy := sum_mul_edmondsGreedy_eq_lovaszExt_sub_empty f (a • x + b • y) hπ
  have hx := sum_mul_le_lovaszExt_sub_empty hmem x
  have hy := sum_mul_le_lovaszExt_sub_empty hmem y
  have hlin :
      ∑ i : α, (a • x + b • y) i * edmondsGreedy f π i =
        a * (∑ i : α, x i * edmondsGreedy f π i) +
        b * (∑ i : α, y i * edmondsGreedy f π i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomb :
      a * (∑ i : α, x i * edmondsGreedy f π i) + b * (∑ i : α, y i * edmondsGreedy f π i) ≤
        a * (lovaszExt f x - f ∅) + b * (lovaszExt f y - f ∅) :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have h1 : a * lovaszExt f x + b * lovaszExt f y - f ∅ =
      a * (lovaszExt f x - f ∅) + b * (lovaszExt f y - f ∅) := by
    calc
      a * lovaszExt f x + b * lovaszExt f y - f ∅
          = a * lovaszExt f x + b * lovaszExt f y - (a + b) * f ∅ := by rw [hab, one_mul]
      _ = a * (lovaszExt f x - f ∅) + b * (lovaszExt f y - f ∅) := by ring
  change lovaszExt f (a • x + b • y) ≤ a * lovaszExt f x + b * lovaszExt f y
  linarith

/-- **Lovász's Theorem (unit-cube equivalence)**: a set function `f : Finset α → ℝ` is submodular
iff its Lovász extension is convex on the unit hypercube `[0, 1]^α`. -/
theorem isLatticeSubmodular_iff_convexOn_lovaszExt_unitCube [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} :
    IsLatticeSubmodular f ↔ ConvexOn ℝ (unitCube α) (lovaszExt f) := by
  constructor
  · intro hf
    exact (lovaszExt_convexOn_univ hf).subset (Set.subset_univ _) (convex_unitCube α)
  · intro hconv A B
    have hmid := hconv.2 (indicator_mem_unitCube A) (indicator_mem_unitCube B)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [lovaszExt_midpoint_indicator, smul_eq_mul, smul_eq_mul,
      lovaszExt_indicator, lovaszExt_indicator] at hmid
    change f (A ∪ B) + f (A ∩ B) ≤ f A + f B
    linarith

/-- **Lovász's Theorem (global equivalence)**: a set function `f : Finset α → ℝ` is submodular
iff its Lovász extension is convex on all of `α → ℝ`. -/
theorem isLatticeSubmodular_iff_convexOn_lovaszExt [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} :
    IsLatticeSubmodular f ↔ ConvexOn ℝ Set.univ (lovaszExt f) :=
  ⟨lovaszExt_convexOn_univ, fun h =>
    isLatticeSubmodular_iff_convexOn_lovaszExt_unitCube.mpr
      (h.subset (Set.subset_univ _) (convex_unitCube α))⟩

/-- **Dual Lovász Theorem (unit-cube concavity)**: a set function `f : Finset α → ℝ` is
supermodular iff its Lovász extension is concave on `[0, 1]^α`. -/
theorem isLatticeSupermodular_iff_concaveOn_lovaszExt_unitCube [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} :
    IsLatticeSupermodular f ↔ ConcaveOn ℝ (unitCube α) (lovaszExt f) := by
  rw [← isLatticeSubmodular_neg_iff, isLatticeSubmodular_iff_convexOn_lovaszExt_unitCube]
  constructor
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [lovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [lovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith

/-- **Dual Lovász Theorem (global concavity)**: a set function `f : Finset α → ℝ` is supermodular
iff its Lovász extension is concave on all of `α → ℝ`. -/
theorem isLatticeSupermodular_iff_concaveOn_lovaszExt [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} :
    IsLatticeSupermodular f ↔ ConcaveOn ℝ Set.univ (lovaszExt f) := by
  rw [← isLatticeSubmodular_neg_iff, isLatticeSubmodular_iff_convexOn_lovaszExt]
  constructor
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [lovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [lovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith

end BooleanLovasz

/-! ### Finite distributive lattice Lovász extension via Birkhoff order polytopes -/

section DistributiveLatticeLovasz

/-- The **antitone cone** `{x : P → ℝ | Antitone x}` of a preorder `P`. -/
@[expose] def antitoneCone (P : Type*) [Preorder P] : Set (P → ℝ) :=
  {x | Antitone x}

/-- The **order polytope** `{x : P → ℝ | Antitone x ∧ ∀ p, 0 ≤ x p ≤ 1}` of a preorder `P`. -/
@[expose] def orderPolytope (P : Type*) [Preorder P] : Set (P → ℝ) :=
  {x | Antitone x ∧ ∀ p, 0 ≤ x p ∧ x p ≤ 1}

theorem convex_antitoneCone (P : Type*) [Preorder P] : Convex ℝ (antitoneCone P) := by
  intro x hx y hy a b ha hb _ p q hpq
  change a * x q + b * y q ≤ a * x p + b * y p
  exact add_le_add (mul_le_mul_of_nonneg_left (hx hpq) ha) (mul_le_mul_of_nonneg_left (hy hpq) hb)

theorem convex_orderPolytope (P : Type*) [Preorder P] : Convex ℝ (orderPolytope P) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_antitoneCone P hx.1 hy.1 ha hb hab, convex_unitCube P hx.2 hy.2 ha hb hab⟩

/-- Indicator vector `1_I : P → ℝ` of a lower set `I : LowerSet P`. -/
noncomputable def lowerSetIndicator {P : Type*} [Preorder P] (I : LowerSet P) : P → ℝ :=
  open scoped Classical in fun p => if p ∈ I then 1 else 0

theorem lowerSetIndicator_mem_orderPolytope {P : Type*} [Preorder P] (I : LowerSet P) :
    lowerSetIndicator I ∈ orderPolytope P := by
  classical
  refine ⟨fun p q hpq => ?_, fun p => ?_⟩
  · dsimp only [lowerSetIndicator]
    by_cases hq : q ∈ I
    · have hp : p ∈ I := I.lower hpq hq
      simp [hp, hq]
    · split_ifs <;> norm_num
  · dsimp only [lowerSetIndicator]
    split_ifs <;> constructor <;> norm_num

/-- Downward-closed superlevel lower set `{p | ∃ q, p ≤ q ∧ v ≤ x q}`. -/
@[expose] def superlevelLowerSetGe {P : Type*} [Preorder P] (x : P → ℝ) (v : ℝ) : LowerSet P :=
  ⟨{p | ∃ q, p ≤ q ∧ v ≤ x q}, fun _ _ hle ⟨q, hq, hv⟩ => ⟨q, hle.trans hq, hv⟩⟩

/-- Downward-closed strict superlevel lower set `{p | ∃ q, p ≤ q ∧ v < x q}`. -/
@[expose] def superlevelLowerSetGt {P : Type*} [Preorder P] (x : P → ℝ) (v : ℝ) : LowerSet P :=
  ⟨{p | ∃ q, p ≤ q ∧ v < x q}, fun _ _ hle ⟨q, hq, hv⟩ => ⟨q, hle.trans hq, hv⟩⟩

private theorem mem_superlevelLowerSetGe_of_antitone {P : Type*} [Preorder P] {x : P → ℝ}
    (hx : Antitone x) {v : ℝ} {p : P} :
    p ∈ superlevelLowerSetGe x v ↔ v ≤ x p :=
  ⟨fun ⟨_, hpq, hv⟩ => hv.trans (hx hpq), fun hv => ⟨p, le_rfl, hv⟩⟩

private theorem mem_superlevelLowerSetGt_of_antitone {P : Type*} [Preorder P] {x : P → ℝ}
    (hx : Antitone x) {v : ℝ} {p : P} :
    p ∈ superlevelLowerSetGt x v ↔ v < x p :=
  ⟨fun ⟨_, hpq, hv⟩ => lt_of_lt_of_le hv (hx hpq), fun hv => ⟨p, le_rfl, hv⟩⟩

/-- Lovász extension of a function `f : LowerSet P → ℝ` on the ring family of lower sets of a
finite partial order `P`. -/
noncomputable def lowerSetLovaszExt {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) (x : P → ℝ) : ℝ :=
  open scoped Classical in
  f ⊥ + ∑ v ∈ Finset.univ.image x,
    v * (f (superlevelLowerSetGe x v) - f (superlevelLowerSetGt x v))

private theorem lowerSetLovaszExt_eq_sum_of_image_subset {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) {x : P → ℝ} (hx : Antitone x) {T : Finset ℝ}
    (hT : Finset.univ.image x ⊆ T) :
    lowerSetLovaszExt f x =
      open scoped Classical in
      f ⊥ + ∑ v ∈ T, v * (f (superlevelLowerSetGe x v) - f (superlevelLowerSetGt x v)) := by
  classical
  unfold lowerSetLovaszExt
  congr 1
  refine Finset.sum_subset hT fun v _ hv => ?_
  have hne : ∀ p : P, x p ≠ v := fun p hpx => hv (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hpx⟩)
  have heq : superlevelLowerSetGe x v = superlevelLowerSetGt x v := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGe_of_antitone hx,
      mem_superlevelLowerSetGt_of_antitone hx]
    exact ⟨fun h => lt_of_le_of_ne h (hne p).symm, le_of_lt⟩
  rw [heq, sub_self, mul_zero]

theorem lowerSetLovaszExt_indicator {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) (I : LowerSet P) :
    lowerSetLovaszExt f (lowerSetIndicator I) = f I := by
  classical
  have hx : Antitone (lowerSetIndicator I) := (lowerSetIndicator_mem_orderPolytope I).1
  have hsub : Finset.univ.image (lowerSetIndicator I) ⊆ ({0, 1} : Finset ℝ) := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    dsimp only [lowerSetIndicator]
    split_ifs <;> simp
  rw [lowerSetLovaszExt_eq_sum_of_image_subset f hx hsub, Finset.sum_pair zero_ne_one]
  have hge1 : superlevelLowerSetGe (lowerSetIndicator I) 1 = I := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGe_of_antitone hx]
    dsimp only [lowerSetIndicator]
    by_cases hp : p ∈ I <;> simp [hp]
  have hgt1 : superlevelLowerSetGt (lowerSetIndicator I) 1 = ⊥ := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGt_of_antitone hx, LowerSet.notMem_bot,
      iff_false]
    dsimp only [lowerSetIndicator]
    by_cases hp : p ∈ I <;> simp [hp]
  rw [hge1, hgt1]
  ring

private theorem lowerSetLovaszExt_midpoint_indicator {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) (I J : LowerSet P) :
    lowerSetLovaszExt f ((1 / 2 : ℝ) • lowerSetIndicator I + (1 / 2 : ℝ) • lowerSetIndicator J) =
      (f (I ⊔ J) + f (I ⊓ J)) / 2 := by
  classical
  set z : P → ℝ := (1 / 2 : ℝ) • lowerSetIndicator I + (1 / 2 : ℝ) • lowerSetIndicator J
  have hz : Antitone z :=
    convex_antitoneCone P (lowerSetIndicator_mem_orderPolytope I).1
      (lowerSetIndicator_mem_orderPolytope J).1 (by norm_num) (by norm_num) (by norm_num)
  have hsub : Finset.univ.image z ⊆ ({0, 1 / 2, 1} : Finset ℝ) := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    change (1 / 2 : ℝ) * lowerSetIndicator I p + (1 / 2 : ℝ) * lowerSetIndicator J p ∈
      ({0, 1 / 2, 1} : Finset ℝ)
    dsimp only [lowerSetIndicator]
    by_cases hI : p ∈ I <;> by_cases hJ : p ∈ J <;> simp [hI, hJ]
    norm_num
  rw [lowerSetLovaszExt_eq_sum_of_image_subset f hz hsub]
  have h01 : (0 : ℝ) ∉ ({1 / 2, 1} : Finset ℝ) := by simp
  have h12 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [Finset.sum_insert h01, Finset.sum_pair h12]
  have hgeHalf : superlevelLowerSetGe z (1 / 2) = I ⊔ J := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGe_of_antitone hz]
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * lowerSetIndicator I p +
      (1 / 2 : ℝ) * lowerSetIndicator J p ↔ p ∈ I ∨ p ∈ J
    dsimp only [lowerSetIndicator]
    by_cases hI : p ∈ I <;> by_cases hJ : p ∈ J <;> simp [hI, hJ]
  have hgtHalf : superlevelLowerSetGt z (1 / 2) = I ⊓ J := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGt_of_antitone hz]
    change (1 / 2 : ℝ) < (1 / 2 : ℝ) * lowerSetIndicator I p +
      (1 / 2 : ℝ) * lowerSetIndicator J p ↔ p ∈ I ∧ p ∈ J
    dsimp only [lowerSetIndicator]
    by_cases hI : p ∈ I <;> by_cases hJ : p ∈ J <;> simp [hI, hJ]
  have hgeOne : superlevelLowerSetGe z 1 = I ⊓ J := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGe_of_antitone hz]
    change (1 : ℝ) ≤ (1 / 2 : ℝ) * lowerSetIndicator I p +
      (1 / 2 : ℝ) * lowerSetIndicator J p ↔ p ∈ I ∧ p ∈ J
    dsimp only [lowerSetIndicator]
    by_cases hI : p ∈ I <;> by_cases hJ : p ∈ J <;> simp [hI, hJ] <;> norm_num
  have hgtOne : superlevelLowerSetGt z 1 = ⊥ := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGt_of_antitone hz, LowerSet.notMem_bot,
      iff_false]
    change ¬ ((1 : ℝ) < (1 / 2 : ℝ) * lowerSetIndicator I p + (1 / 2 : ℝ) * lowerSetIndicator J p)
    dsimp only [lowerSetIndicator]
    by_cases hI : p ∈ I <;> by_cases hJ : p ∈ J <;> simp [hI, hJ] <;> norm_num
  rw [hgeHalf, hgtHalf, hgeOne, hgtOne]
  ring

private def chainLowerSet {P : Type*} [Fintype P] [PartialOrder P]
    {π : Fin (Fintype.card P) ≃ P} (hord : ∀ p q : P, p < q → π.symm p < π.symm q)
    (k : ℕ) : LowerSet P :=
  ⟨{p | (π.symm p).val < k}, fun a b hba ha => by
    have ha' : (π.symm a).val < k := ha
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact ha'
    · exact lt_trans (Fin.lt_def.mp (hord b a hlt)) ha'⟩

private theorem chainLowerSet_zero {P : Type*} [Fintype P] [PartialOrder P]
    {π : Fin (Fintype.card P) ≃ P} (hord : ∀ p q : P, p < q → π.symm p < π.symm q) :
    chainLowerSet hord 0 = ⊥ := by
  ext p
  simp [chainLowerSet]

private theorem chainLowerSet_card {P : Type*} [Fintype P] [PartialOrder P]
    {π : Fin (Fintype.card P) ≃ P} (hord : ∀ p q : P, p < q → π.symm p < π.symm q) :
    chainLowerSet hord (Fintype.card P) = ⊤ := by
  ext p
  simp [chainLowerSet]

private theorem lowerSetLovaszExt_eq_sum_chain {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) {x : P → ℝ} (hx : Antitone x)
    {π : Fin (Fintype.card P) ≃ P} (hπ : Antitone (x ∘ π))
    (hord : ∀ p q : P, p < q → π.symm p < π.symm q) :
    lowerSetLovaszExt f x =
      f ⊥ + ∑ k : Fin (Fintype.card P),
        x (π k) * (f (chainLowerSet hord (k.val + 1)) - f (chainLowerSet hord k.val)) := by
  classical
  unfold lowerSetLovaszExt
  congr 1
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image x) (g := fun k => x (π k))
    (fun k _ => Finset.mem_image.mpr ⟨π k, Finset.mem_univ _, rfl⟩)]
  refine Finset.sum_congr rfl fun v hv => ?_
  set Fv : Finset (Fin (Fintype.card P)) := Finset.univ.filter fun k => x (π k) = v
  have hFv_ne : Fv.Nonempty := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨π.symm p, by simp [Fv]⟩
  let loFin := Fv.min' hFv_ne
  let hiFin := Fv.max' hFv_ne
  have hlo_mem : loFin ∈ Fv := Finset.min'_mem Fv hFv_ne
  have hhi_mem : hiFin ∈ Fv := Finset.max'_mem Fv hFv_ne
  have hlo_eq : x (π loFin) = v := (Finset.mem_filter.mp hlo_mem).2
  have hhi_eq : x (π hiFin) = v := (Finset.mem_filter.mp hhi_mem).2
  have hle_lohi : loFin.val ≤ hiFin.val := Finset.min'_le Fv hiFin hhi_mem
  have hFv_iff :
      ∀ k : Fin (Fintype.card P), k ∈ Fv ↔ loFin.val ≤ k.val ∧ k.val < hiFin.val + 1 := by
    intro k
    constructor
    · intro hk
      exact ⟨Finset.min'_le Fv k hk, Nat.lt_succ_of_le (Finset.le_max' Fv k hk)⟩
    · rintro ⟨h1, h2⟩
      have h2' : k ≤ hiFin := Nat.le_of_lt_succ h2
      have hle1 : x (π k) ≤ v := hlo_eq ▸ hπ h1
      have hle2 : v ≤ x (π k) := hhi_eq ▸ hπ h2'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_antisymm hle1 hle2⟩
  have hsum_eq :
      ∑ k ∈ Fv, x (π k) * (f (chainLowerSet hord (k.val + 1)) - f (chainLowerSet hord k.val)) =
        v * ∑ i ∈ Finset.Ico loFin.val (hiFin.val + 1),
          (f (chainLowerSet hord (i + 1)) - f (chainLowerSet hord i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Ico.mpr ((hFv_iff k).mp hk)
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      have hilt : i < Fintype.card P := lt_of_lt_of_le h2 (Nat.succ_le_of_lt hiFin.isLt)
      exact ⟨⟨i, hilt⟩, (hFv_iff ⟨i, hilt⟩).mpr ⟨h1, h2⟩, rfl⟩
    · intro k hk
      rw [(Finset.mem_filter.mp hk).2]
  rw [hsum_eq, sum_Ico_sub_succ (fun i => f (chainLowerSet hord i)) (Nat.le_succ_of_le hle_lohi)]
  have hSlo : chainLowerSet hord loFin.val = superlevelLowerSetGt x v := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGt_of_antitone hx]
    change (π.symm p).val < loFin.val ↔ v < x p
    constructor
    · intro hlt
      have hle : v ≤ x p := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hlo_eq] using
          hπ (le_of_lt (show π.symm p < loFin from hlt))
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hmem : π.symm p ∈ Fv := by simp [Fv, heq.symm]
      exact not_lt.mpr (Finset.min'_le Fv (π.symm p) hmem) hlt
    · intro hlt
      by_contra hge
      push Not at hge
      have hle : x p ≤ v := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hlo_eq] using
          hπ (show loFin ≤ π.symm p from hge)
      exact not_lt.mpr hle hlt
  have hShi : chainLowerSet hord (hiFin.val + 1) = superlevelLowerSetGe x v := by
    ext p
    simp only [SetLike.mem_coe, mem_superlevelLowerSetGe_of_antitone hx]
    change (π.symm p).val < hiFin.val + 1 ↔ v ≤ x p
    constructor
    · intro hlt
      have hle : π.symm p ≤ hiFin := Nat.le_of_lt_succ hlt
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, hhi_eq] using hπ hle
    · intro hle
      by_contra hgt
      push Not at hgt
      have hle' : x p ≤ v := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, hhi_eq] using
          hπ (le_of_lt (show hiFin < π.symm p from hgt))
      have hmem : π.symm p ∈ Fv := by simp [Fv, le_antisymm hle' hle]
      exact not_lt.mpr (Finset.le_max' Fv (π.symm p) hmem) hgt
  rw [hSlo, hShi]

private theorem lowerSetLovaszExt_convexOn_antitoneCone {P : Type*} [Fintype P] [PartialOrder P]
    {f : LowerSet P → ℝ} (hf : IsLatticeSubmodular f) :
    ConvexOn ℝ (antitoneCone P) (lowerSetLovaszExt f) := by
  classical
  refine ⟨convex_antitoneCone P, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy_anti : Antitone (a • x + b • y) := convex_antitoneCone P hx hy ha hb hab
  obtain ⟨π, hπ, hord⟩ := exists_linearExtension_antitone hxy_anti
  let g : P → ℝ := fun p =>
    f (chainLowerSet hord ((π.symm p).val + 1)) - f (chainLowerSet hord (π.symm p).val)
  have hg_mem : ∀ I : LowerSet P, ∑ p ∈ Finset.univ.filter (fun p => p ∈ I), g p ≤ f I - f ⊥ := by
    intro I
    let G : ℕ → ℝ := fun k => f (I ⊓ chainLowerSet hord k)
    have htele :
        ∑ k : Fin (Fintype.card P), (G (k.val + 1) - G k.val) = f I - f ⊥ := by
      have hico :
          ∑ k : Fin (Fintype.card P), (G (k.val + 1) - G k.val) =
          ∑ i ∈ Finset.Ico 0 (Fintype.card P), (G (i + 1) - G i) := by
        refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
        · intro k₁ _ k₂ _ h; exact Fin.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hico, sum_Ico_sub_succ G (Nat.zero_le _)]
      simp [G, chainLowerSet_card, chainLowerSet_zero]
    rw [← htele]
    have hsumI :
        ∑ p ∈ Finset.univ.filter (fun p => p ∈ I), g p =
          ∑ k : Fin (Fintype.card P), if π k ∈ I then g (π k) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun p => π.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp [(Finset.mem_filter.mp hp).2]
      · intro p₁ _ p₂ _ h
        exact π.symm.injective h
      · intro k hk
        exact ⟨π k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩,
          Equiv.symm_apply_apply π k⟩
      · intro p _
        simp
    rw [hsumI]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : π k ∈ I
    · simp only [hk, ↓reduceIte, g, Equiv.symm_apply_apply, G]
      have hstep := hf (chainLowerSet hord k.val) (I ⊓ chainLowerSet hord (k.val + 1))
      have hsup : chainLowerSet hord k.val ⊔ (I ⊓ chainLowerSet hord (k.val + 1)) =
          chainLowerSet hord (k.val + 1) := by
        ext p
        change ((π.symm p).val < k.val ∨ (p ∈ I ∧ (π.symm p).val < k.val + 1)) ↔
          (π.symm p).val < k.val + 1
        constructor
        · rintro (h | ⟨_, h⟩)
          · omega
          · exact h
        · intro h
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inl hlt
          · right
            have hpk : p = π k := by
              have hsymm : π.symm p = k := Fin.ext heq
              rw [← hsymm, Equiv.apply_symm_apply]
            exact ⟨hpk ▸ hk, h⟩
      have hinf : chainLowerSet hord k.val ⊓ (I ⊓ chainLowerSet hord (k.val + 1)) =
          I ⊓ chainLowerSet hord k.val := by
        ext p
        change ((π.symm p).val < k.val ∧ (p ∈ I ∧ (π.symm p).val < k.val + 1)) ↔
          (p ∈ I ∧ (π.symm p).val < k.val)
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, h2, Nat.lt_succ_of_lt h1⟩
      rw [hsup, hinf] at hstep
      linarith
    · simp only [hk, ↓reduceIte, G]
      have heq : I ⊓ chainLowerSet hord (k.val + 1) = I ⊓ chainLowerSet hord k.val := by
        ext p
        change (p ∈ I ∧ (π.symm p).val < k.val + 1) ↔ (p ∈ I ∧ (π.symm p).val < k.val)
        constructor
        · rintro ⟨hpI, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
          · exact ⟨hpI, hlt'⟩
          · have hpk : p = π k := by
              have hsymm : π.symm p = k := Fin.ext heq
              rw [← hsymm, Equiv.apply_symm_apply]
            exact absurd (hpk ▸ hpI) hk
        · rintro ⟨hpI, hlt⟩; exact ⟨hpI, Nat.lt_succ_of_lt hlt⟩
      rw [heq, sub_self]
  have hg_sum : ∑ p : P, g p = f ⊤ - f ⊥ := by
    have hrew : ∑ p : P, g p =
        ∑ k : Fin (Fintype.card P),
          (f (chainLowerSet hord (k.val + 1)) - f (chainLowerSet hord k.val)) :=
      Fintype.sum_equiv π.symm _ _ fun _ => rfl
    rw [hrew]
    have hico :
        ∑ k : Fin (Fintype.card P),
          (f (chainLowerSet hord (k.val + 1)) - f (chainLowerSet hord k.val)) =
        ∑ i ∈ Finset.Ico 0 (Fintype.card P),
          (f (chainLowerSet hord (i + 1)) - f (chainLowerSet hord i)) := by
      refine Finset.sum_nbij (fun k => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hico, sum_Ico_sub_succ (fun i => f (chainLowerSet hord i)) (Nat.zero_le _),
      chainLowerSet_card, chainLowerSet_zero]
  have hbound : ∀ z : P → ℝ, Antitone z → ∑ p : P, z p * g p ≤ lowerSetLovaszExt f z - f ⊥ := by
    intro z hz
    obtain ⟨σ, hσ, hσord⟩ := exists_linearExtension_antitone hz
    rw [lowerSetLovaszExt_eq_sum_chain f hz hσ hσord, add_sub_cancel_left]
    by_cases hn : Fintype.card P = 0
    · have : IsEmpty P := Fintype.card_eq_zero_iff.mp hn
      simp
    · have hpos : 0 < Fintype.card P := Nat.pos_of_ne_zero hn
      let Y : ℕ → ℝ := fun k => ∑ p ∈ Finset.univ.filter (fun p => p ∈ chainLowerSet hσord k), g p
      let F : ℕ → ℝ := fun k => f (chainLowerSet hσord k) - f ⊥
      have hY0 : Y 0 = 0 := by simp [Y, chainLowerSet_zero]
      have hF0 : F 0 = 0 := by simp [F, chainLowerSet_zero]
      have hYstep : ∀ k : Fin (Fintype.card P), Y (k.val + 1) - Y k.val = g (σ k) := fun k => by
        dsimp only [Y]
        have hfilt :
            Finset.univ.filter (fun p => p ∈ chainLowerSet hσord (k.val + 1)) =
              insert (σ k) (Finset.univ.filter fun p => p ∈ chainLowerSet hσord k.val) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          change (σ.symm p).val < k.val + 1 ↔ p = σ k ∨ (σ.symm p).val < k.val
          constructor
          · intro h
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
            · exact Or.inr hlt
            · left
              have hsymm : σ.symm p = k := Fin.ext heq
              rw [← hsymm, Equiv.apply_symm_apply]
          · rintro (rfl | hlt)
            · simp
            · omega
        have hnotmem : σ k ∉ Finset.univ.filter (fun p => p ∈ chainLowerSet hσord k.val) := by
          simp [chainLowerSet]
        rw [hfilt, Finset.sum_insert hnotmem]
        ring
      have hLHS :
          ∑ p : P, z p * g p =
            ∑ k : Fin (Fintype.card P), z (σ k) * (Y (k.val + 1) - Y k.val) := by
        rw [← Equiv.sum_comp σ (fun p => z p * g p)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hYstep k]
      have hRHS :
          ∑ k : Fin (Fintype.card P),
            z (σ k) * (f (chainLowerSet hσord (k.val + 1)) - f (chainLowerSet hσord k.val)) =
          ∑ k : Fin (Fintype.card P), z (σ k) * (F (k.val + 1) - F k.val) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [F]
        ring
      rw [hLHS, hRHS, sum_fin_mul_sub_eq_abel hpos (fun k => z (σ k)) Y hY0,
        sum_fin_mul_sub_eq_abel hpos (fun k => z (σ k)) F hF0]
      have htop : Y (Fintype.card P) = F (Fintype.card P) := by
        dsimp only [Y, F]
        rw [chainLowerSet_card]
        simpa only [LowerSet.mem_top, Finset.filter_true] using hg_sum
      rw [htop]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
      have hdiff : 0 ≤ z (σ ⟨k.val, by omega⟩) - z (σ ⟨k.val + 1, by omega⟩) :=
        sub_nonneg.mpr (hσ (show (⟨k.val, by omega⟩ : Fin (Fintype.card P)) ≤
          ⟨k.val + 1, by omega⟩ by exact Nat.le_succ k.val))
      exact mul_le_mul_of_nonneg_left (hg_mem (chainLowerSet hσord (k.val + 1))) hdiff
  have hxy_eq :
      ∑ p : P, (a • x + b • y) p * g p = lowerSetLovaszExt f (a • x + b • y) - f ⊥ := by
    rw [lowerSetLovaszExt_eq_sum_chain f hxy_anti hπ hord, add_sub_cancel_left, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g]
  have hlin :
      ∑ p : P, (a • x + b • y) p * g p =
        a * (∑ p : P, x p * g p) + b * (∑ p : P, y p * g p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx' := hbound x hx
  have hy' := hbound y hy
  have hcomb :
      a * (∑ p : P, x p * g p) + b * (∑ p : P, y p * g p) ≤
        a * (lowerSetLovaszExt f x - f ⊥) + b * (lowerSetLovaszExt f y - f ⊥) :=
    add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  have h1 : a * lowerSetLovaszExt f x + b * lowerSetLovaszExt f y - f ⊥ =
      a * (lowerSetLovaszExt f x - f ⊥) + b * (lowerSetLovaszExt f y - f ⊥) := by
    calc
      a * lowerSetLovaszExt f x + b * lowerSetLovaszExt f y - f ⊥
          = a * lowerSetLovaszExt f x + b * lowerSetLovaszExt f y - (a + b) * f ⊥ := by
              rw [hab, one_mul]
      _ = a * (lowerSetLovaszExt f x - f ⊥) + b * (lowerSetLovaszExt f y - f ⊥) := by ring
  change lowerSetLovaszExt f (a • x + b • y) ≤
    a * lowerSetLovaszExt f x + b * lowerSetLovaszExt f y
  linarith

private theorem lowerSetLovaszExt_neg {P : Type*} [Fintype P] [PartialOrder P]
    (f : LowerSet P → ℝ) (x : P → ℝ) :
    lowerSetLovaszExt (fun s => -f s) x = -lowerSetLovaszExt f x := by
  classical
  unfold lowerSetLovaszExt
  have hterm :
      ∑ v ∈ Finset.univ.image x,
        v * (-f (superlevelLowerSetGe x v) - -f (superlevelLowerSetGt x v)) =
      -(∑ v ∈ Finset.univ.image x,
        v * (f (superlevelLowerSetGe x v) - f (superlevelLowerSetGt x v))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hterm]
  ring

/-- The **Birkhoff indicator** of a lattice element `a : L` on the poset of join-irreducibles. -/
noncomputable def birkhoffIndicator {L : Type*} [DistribLattice L] [Fintype L] [OrderBot L]
    [DecidablePred (SupIrred (α := L))] (a : L) : {p : L // SupIrred p} → ℝ :=
  lowerSetIndicator (OrderIso.lowerSetSupIrred a)

theorem birkhoffIndicator_mem_orderPolytope {L : Type*} [DistribLattice L] [Fintype L]
    [OrderBot L] [DecidablePred (SupIrred (α := L))] (a : L) :
    birkhoffIndicator a ∈ orderPolytope {p : L // SupIrred p} :=
  lowerSetIndicator_mem_orderPolytope _

/-- The **Lovász extension on a finite distributive lattice** `L`, defined on real vectors over
the join-irreducible poset `{p : L // SupIrred p}` via Birkhoff's representation theorem. -/
noncomputable def latticeLovaszExt {L : Type*} [DistribLattice L] [Fintype L] [OrderBot L]
    [DecidablePred (SupIrred (α := L))] (f : L → ℝ) :
    ({p : L // SupIrred p} → ℝ) → ℝ :=
  lowerSetLovaszExt (fun s => f (OrderIso.lowerSetSupIrred.symm s))

/-- `latticeLovaszExt f` recovers `f a` at every Birkhoff indicator vertex `birkhoffIndicator a`. -/
theorem latticeLovaszExt_birkhoffIndicator {L : Type*} [DistribLattice L] [Fintype L]
    [OrderBot L] [DecidablePred (SupIrred (α := L))] (f : L → ℝ) (a : L) :
    latticeLovaszExt f (birkhoffIndicator a) = f a := by
  unfold latticeLovaszExt birkhoffIndicator
  rw [lowerSetLovaszExt_indicator, OrderIso.symm_apply_apply]

/-- **Lovász Convexity Equivalence on Finite Distributive Lattices (order polytope)**:
a function `f : L → ℝ` on a nonempty finite distributive lattice is lattice submodular iff its
Birkhoff Lovász extension is convex on the order polytope of join-irreducibles. -/
theorem isLatticeSubmodular_iff_convexOn_latticeLovaszExt_orderPolytope {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    {f : L → ℝ} :
    IsLatticeSubmodular f ↔
      ConvexOn ℝ (orderPolytope {p : L // SupIrred p}) (latticeLovaszExt f) := by
  rw [isLatticeSubmodular_iff_lowerSetSupIrred]
  let g : LowerSet {p : L // SupIrred p} → ℝ := fun s => f (OrderIso.lowerSetSupIrred.symm s)
  change IsLatticeSubmodular g ↔
    ConvexOn ℝ (orderPolytope {p : L // SupIrred p}) (lowerSetLovaszExt g)
  constructor
  · intro hg
    exact (lowerSetLovaszExt_convexOn_antitoneCone hg).subset
      (fun _ hx => hx.1) (convex_orderPolytope _)
  · intro hconv I J
    have hmid := hconv.2 (lowerSetIndicator_mem_orderPolytope I)
      (lowerSetIndicator_mem_orderPolytope J) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [lowerSetLovaszExt_midpoint_indicator, smul_eq_mul, smul_eq_mul,
      lowerSetLovaszExt_indicator, lowerSetLovaszExt_indicator] at hmid
    linarith

/-- **Lovász Convexity Equivalence on Finite Distributive Lattices (antitone cone)**:
a function `f : L → ℝ` on a nonempty finite distributive lattice is lattice submodular iff its
Birkhoff Lovász extension is convex on the entire antitone cone of join-irreducibles. -/
theorem isLatticeSubmodular_iff_convexOn_latticeLovaszExt {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    {f : L → ℝ} :
    IsLatticeSubmodular f ↔
      ConvexOn ℝ (antitoneCone {p : L // SupIrred p}) (latticeLovaszExt f) := by
  constructor
  · intro hf
    exact lowerSetLovaszExt_convexOn_antitoneCone (isLatticeSubmodular_iff_lowerSetSupIrred.mp hf)
  · intro hconv
    exact isLatticeSubmodular_iff_convexOn_latticeLovaszExt_orderPolytope.mpr
      (hconv.subset (fun _ hx => hx.1) (convex_orderPolytope _))

/-- **Dual Lovász Concavity Equivalence on Finite Distributive Lattices (order polytope)**:
`f : L → ℝ` is lattice supermodular iff its Birkhoff Lovász extension is concave on the order
polytope of join-irreducibles. -/
theorem isLatticeSupermodular_iff_concaveOn_latticeLovaszExt_orderPolytope {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    {f : L → ℝ} :
    IsLatticeSupermodular f ↔
      ConcaveOn ℝ (orderPolytope {p : L // SupIrred p}) (latticeLovaszExt f) := by
  rw [← isLatticeSubmodular_neg_iff,
    isLatticeSubmodular_iff_convexOn_latticeLovaszExt_orderPolytope]
  constructor
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [latticeLovaszExt, lowerSetLovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [latticeLovaszExt, lowerSetLovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith

/-- **Dual Lovász Concavity Equivalence on Finite Distributive Lattices (antitone cone)**:
`f : L → ℝ` is lattice supermodular iff its Birkhoff Lovász extension is concave on the antitone
cone of join-irreducibles. -/
theorem isLatticeSupermodular_iff_concaveOn_latticeLovaszExt {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    {f : L → ℝ} :
    IsLatticeSupermodular f ↔
      ConcaveOn ℝ (antitoneCone {p : L // SupIrred p}) (latticeLovaszExt f) := by
  rw [← isLatticeSubmodular_neg_iff, isLatticeSubmodular_iff_convexOn_latticeLovaszExt]
  constructor
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [latticeLovaszExt, lowerSetLovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy := h.2 hx hy ha hb hab
    simp only [latticeLovaszExt, lowerSetLovaszExt_neg, smul_eq_mul] at hxy ⊢
    linarith

/-- Exact continuous-to-discrete minimization on the Birkhoff order polytope: every point in the
order polytope evaluates to at least the discrete lattice minimum of `f`. -/
theorem inf'_le_latticeLovaszExt_of_mem_orderPolytope {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    (f : L → ℝ) {x : {p : L // SupIrred p} → ℝ}
    (hx : x ∈ orderPolytope {p : L // SupIrred p}) :
    Finset.univ.inf' Finset.univ_nonempty f ≤ latticeLovaszExt f x := by
  let g : LowerSet {p : L // SupIrred p} → ℝ := fun s => f (OrderIso.lowerSetSupIrred.symm s)
  obtain ⟨π, hπ, hord⟩ := exists_linearExtension_antitone hx.1
  change Finset.univ.inf' Finset.univ_nonempty f ≤ lowerSetLovaszExt g x
  rw [lowerSetLovaszExt_eq_sum_chain g hx.1 hπ hord]
  simpa only [chainLowerSet_zero] using
    le_add_sum_chain_of_antitone_unit (fun k => x (π k)) (fun k => g (chainLowerSet hord k))
      (Finset.univ.inf' Finset.univ_nonempty f) hπ (fun k => hx.2 (π k))
      (fun k _ => Finset.inf'_le f (Finset.mem_univ (OrderIso.lowerSetSupIrred.symm _)))

/-- Exact continuous-to-discrete maximization on the Birkhoff order polytope: every point in the
order polytope evaluates to at most the discrete lattice maximum of `f`. -/
theorem latticeLovaszExt_le_sup'_of_mem_orderPolytope {L : Type*}
    [DistribLattice L] [Fintype L] [OrderBot L] [DecidablePred (SupIrred (α := L))]
    (f : L → ℝ) {x : {p : L // SupIrred p} → ℝ}
    (hx : x ∈ orderPolytope {p : L // SupIrred p}) :
    latticeLovaszExt f x ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  have h := inf'_le_latticeLovaszExt_of_mem_orderPolytope (fun a => -f a) hx
  simp only [latticeLovaszExt, lowerSetLovaszExt_neg] at h
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun a => -f a) =
      -(Finset.univ.sup' Finset.univ_nonempty f) := by
    apply le_antisymm
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [ha]
      exact Finset.inf'_le (fun a => -f a) (Finset.mem_univ a)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ => ?_
      exact neg_le_neg (Finset.le_sup' f (Finset.mem_univ a))
  unfold latticeLovaszExt
  linarith

end DistributiveLatticeLovasz

end LovaszExtension

/-! ## : Valued CSPs (`VCSP`), fractional polymorphisms, and multimorphisms -/

section ValuedCSP

/-! ### Valued constraint satisfaction instances -/

/-- A single weighted valued constraint over a fixed-arity relation alphabet `Rel`. -/
structure ValuedConstraint {Rel : Type*} (arity : Rel → ℕ) (V W : Type*) where
  /-- Relation symbol of the constraint. -/
  rel : Rel
  /-- Variable scope matching `arity rel`. -/
  scope : Fin (arity rel) → V
  /-- Multiplicative weight of the constraint. -/
  weight : W

/-- A Valued CSP (`VCSP`) instance over relation alphabet `Rel`, variable type `V`, and weight
type `W`. -/
structure VCSPInstance {Rel : Type*} (arity : Rel → ℕ) (V W : Type*) where
  /-- Weighted constraints of the instance. -/
  constraints : List (ValuedConstraint arity V W)

namespace VCSPInstance

variable {Rel V W D : Type*} {arity : Rel → ℕ}

/-- Every constraint in the instance carries a nonnegative weight. -/
@[expose] def NonnegWeights [LE W] [Zero W] (I : VCSPInstance arity V W) : Prop :=
  ∀ c ∈ I.constraints, (0 : W) ≤ c.weight

/-- Evaluate the total weighted objective of a VCSP instance on an assignment `x : V → D`. -/
@[expose] def eval [Semiring W] (sem : ∀ r : Rel, (Fin (arity r) → D) → W)
    (I : VCSPInstance arity V W) (x : V → D) : W :=
  (I.constraints.map fun c => c.weight * sem c.rel (x ∘ c.scope)).sum

/-- `{0, 1}` real payoff function associated with a Boolean-valued CSP relation semantics. -/
@[expose] def boolPayoff (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (r : Rel) (t : Fin (arity r) → D) : ℝ :=
  if sem r (List.ofFn t) then 1 else 0

/-- Convert a well-formed `Cslib.Logic.PL.WeightedMaxCSP` over `ℝ` into a `VCSPInstance`. -/
def ofWeightedMaxCSP (arity : Rel → ℕ) (F : Cslib.Logic.PL.WeightedMaxCSP Rel V ℝ)
    (hwf : ∀ c ∈ F.constraints, c.scope.length = arity c.rel) :
    VCSPInstance arity V ℝ where
  constraints := F.constraints.attach.map fun ⟨c, hc⟩ =>
    { rel := c.rel
      scope := fun i => c.scope[i.val]'(by have := hwf c hc; omega)
      weight := c.weight }

/-- `ofWeightedMaxCSP` preserves the weighted evaluation score identically. -/
theorem eval_ofWeightedMaxCSP (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (F : Cslib.Logic.PL.WeightedMaxCSP Rel V ℝ)
    (hwf : ∀ c ∈ F.constraints, c.scope.length = arity c.rel) (x : V → D) :
    (ofWeightedMaxCSP arity F hwf).eval (boolPayoff arity sem) x = F.evalScore sem x := by
  unfold eval ofWeightedMaxCSP Cslib.Logic.PL.WeightedMaxCSP.evalScore
  rw [List.map_map]
  have hcongr :
      (F.constraints.attach.map
        ((fun c => c.weight * boolPayoff arity sem c.rel (x ∘ c.scope)) ∘
          fun p : {c // c ∈ F.constraints} =>
            ({ rel := p.1.rel
               scope := fun i => p.1.scope[i.val]'(by have := hwf p.1 p.2; omega)
               weight := p.1.weight } : ValuedConstraint arity V ℝ))) =
      F.constraints.map (Cslib.Logic.PL.WeightedConstraint.evalWeight sem x) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < F.constraints.length := by simpa only [List.length_map] using h2
    simp only [List.getElem_map, Function.comp_apply, List.getElem_attach, boolPayoff,
      Cslib.Logic.PL.WeightedConstraint.evalWeight]
    have hc : F.constraints[i]'hi ∈ F.constraints := List.getElem_mem hi
    have hofFn :
        List.ofFn (x ∘ fun j : Fin (arity (F.constraints[i]'hi).rel) =>
          (F.constraints[i]'hi).scope[j.val]'(by have := hwf _ hc; omega)) =
          (F.constraints[i]'hi).scope.map x := by
      refine List.ext_getElem (by simp [(hwf _ hc).symm]) fun j hj1 hj2 => ?_
      simp
    rw [hofFn]
    split_ifs <;> ring
  rw [hcongr]

end VCSPInstance

/-! ### Fractional operations, fractional polymorphisms, and multimorphisms -/

/-- Apply an `m`-ary operation `f : (Fin m → D) → D` coordinatewise to an `m`-tuple of
`k`-tuples `xs : Fin m → Fin k → D`. -/
@[expose] def applyOp {D : Type*} {m k : ℕ} (f : (Fin m → D) → D)
    (xs : Fin m → Fin k → D) : Fin k → D :=
  fun j => f (fun i => xs i j)

/-- A finite probability distribution over `m`-ary operations on domain `D` (a **fractional
operation** of arity `m`). -/
structure FractionalOp (D : Type*) (m : ℕ) where
  /-- Finite list of `(weight, operation)` pairs. -/
  terms : List (ℝ × ((Fin m → D) → D))
  /-- All probability weights are nonnegative. -/
  nonneg : ∀ p ∈ terms, 0 ≤ p.1
  /-- The weights sum to `1`. -/
  sum_eq_one : (terms.map Prod.fst).sum = 1

namespace FractionalOp

variable {D : Type*} {m k : ℕ}

/-- Expected value of `φ` over the fractional operation `ω` applied coordinatewise to `xs`. -/
@[expose] def expectedValue (ω : FractionalOp D m) (φ : (Fin k → D) → ℝ)
    (xs : Fin m → Fin k → D) : ℝ :=
  (ω.terms.map fun p => p.1 * φ (applyOp p.2 xs)).sum

/-- Uniform fractional operation induced by an `m`-ary multimorphism `F : Fin m → (Fin m → D) → D`
for `0 < m`. -/
noncomputable def ofMultimorphism (F : Fin m → (Fin m → D) → D) (hm : 0 < m) :
    FractionalOp D m where
  terms := (List.finRange m).map fun r => ((1 : ℝ) / (m : ℝ), F r)
  nonneg := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    positivity
  sum_eq_one := by
    rw [List.map_map]
    have hconst :
        ((List.finRange m).map (Prod.fst ∘ fun r => ((1 : ℝ) / (m : ℝ), F r))) =
          List.replicate m ((1 : ℝ) / (m : ℝ)) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [hconst, List.sum_replicate, nsmul_eq_mul]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm']

theorem expectedValue_ofMultimorphism (F : Fin m → (Fin m → D) → D) (hm : 0 < m)
    (φ : (Fin k → D) → ℝ) (xs : Fin m → Fin k → D) :
    (ofMultimorphism F hm).expectedValue φ xs =
      ((1 : ℝ) / (m : ℝ)) * ∑ r : Fin m, φ (applyOp (F r) xs) := by
  unfold expectedValue ofMultimorphism
  rw [List.map_map]
  have hsum :
      ((List.finRange m).map
        ((fun p : ℝ × ((Fin m → D) → D) => p.1 * φ (applyOp p.2 xs)) ∘
          fun r => ((1 : ℝ) / (m : ℝ), F r))).sum =
      ∑ r : Fin m, ((1 : ℝ) / (m : ℝ)) * φ (applyOp (F r) xs) := by
    rw [← Fin.sum_univ_def]
    rfl
  rw [hsum, ← Finset.mul_sum]

/-- Convex combination `t • ω₁ + (1 - t) • ω₂` of two fractional operations of arity `m`. -/
def convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ω₁ ω₂ : FractionalOp D m) :
    FractionalOp D m where
  terms :=
    (ω₁.terms.map fun p => (t * p.1, p.2)) ++ (ω₂.terms.map fun p => ((1 - t) * p.1, p.2))
  nonneg := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      exact mul_nonneg ht0 (ω₁.nonneg q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
      exact mul_nonneg (sub_nonneg.mpr ht1) (ω₂.nonneg q hq)
  sum_eq_one := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (ω₁.terms.map (Prod.fst ∘ fun p => (t * p.1, p.2))).sum =
        t * (ω₁.terms.map Prod.fst).sum := by
      have : (ω₁.terms.map (Prod.fst ∘ fun p => (t * p.1, p.2))) =
          (ω₁.terms.map Prod.fst).map (t * ·) := by
        rw [List.map_map]; rfl
      rw [this, List.sum_map_mul_left, List.map_id']
    have h2 : (ω₂.terms.map (Prod.fst ∘ fun p => ((1 - t) * p.1, p.2))).sum =
        (1 - t) * (ω₂.terms.map Prod.fst).sum := by
      have : (ω₂.terms.map (Prod.fst ∘ fun p => ((1 - t) * p.1, p.2))) =
          (ω₂.terms.map Prod.fst).map ((1 - t) * ·) := by
        rw [List.map_map]; rfl
      rw [this, List.sum_map_mul_left, List.map_id']
    rw [h1, h2, ω₁.sum_eq_one, ω₂.sum_eq_one]
    ring

theorem expectedValue_convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ω₁ ω₂ : FractionalOp D m) (φ : (Fin k → D) → ℝ) (xs : Fin m → Fin k → D) :
    (convexComb t ht0 ht1 ω₁ ω₂).expectedValue φ xs =
      t * ω₁.expectedValue φ xs + (1 - t) * ω₂.expectedValue φ xs := by
  unfold expectedValue convexComb
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 :
      (ω₁.terms.map ((fun p : ℝ × ((Fin m → D) → D) => p.1 * φ (applyOp p.2 xs)) ∘
        fun p => (t * p.1, p.2))).sum =
      t * (ω₁.terms.map fun p => p.1 * φ (applyOp p.2 xs)).sum := by
    have : (ω₁.terms.map ((fun p : ℝ × ((Fin m → D) → D) => p.1 * φ (applyOp p.2 xs)) ∘
        fun p => (t * p.1, p.2))) =
        (ω₁.terms.map fun p => p.1 * φ (applyOp p.2 xs)).map (t * ·) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_apply]
      ring
    rw [this, List.sum_map_mul_left, List.map_id']
  have h2 :
      (ω₂.terms.map ((fun p : ℝ × ((Fin m → D) → D) => p.1 * φ (applyOp p.2 xs)) ∘
        fun p => ((1 - t) * p.1, p.2))).sum =
      (1 - t) * (ω₂.terms.map fun p => p.1 * φ (applyOp p.2 xs)).sum := by
    have : (ω₂.terms.map ((fun p : ℝ × ((Fin m → D) → D) => p.1 * φ (applyOp p.2 xs)) ∘
        fun p => ((1 - t) * p.1, p.2))) =
        (ω₂.terms.map fun p => p.1 * φ (applyOp p.2 xs)).map ((1 - t) * ·) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_apply]
      ring
    rw [this, List.sum_map_mul_left, List.map_id']
  rw [h1, h2]

theorem expectedValue_const (ω : FractionalOp D m) (c : ℝ) (xs : Fin m → Fin k → D) :
    ω.expectedValue (fun _ => c) xs = c := by
  unfold expectedValue
  have h : (ω.terms.map fun p => p.1 * c) = (ω.terms.map Prod.fst).map (· * c) := by
    rw [List.map_map]; rfl
  rw [h, List.sum_map_mul_right, List.map_id', ω.sum_eq_one, one_mul]

theorem expectedValue_add (ω : FractionalOp D m) (φ ψ : (Fin k → D) → ℝ)
    (xs : Fin m → Fin k → D) :
    ω.expectedValue (fun x => φ x + ψ x) xs = ω.expectedValue φ xs + ω.expectedValue ψ xs := by
  unfold expectedValue
  induction ω.terms with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem expectedValue_neg (ω : FractionalOp D m) (φ : (Fin k → D) → ℝ)
    (xs : Fin m → Fin k → D) :
    ω.expectedValue (fun x => -φ x) xs = -ω.expectedValue φ xs := by
  unfold expectedValue
  induction ω.terms with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem expectedValue_mul_const (ω : FractionalOp D m) (c : ℝ) (φ : (Fin k → D) → ℝ)
    (xs : Fin m → Fin k → D) :
    ω.expectedValue (fun x => c * φ x) xs = c * ω.expectedValue φ xs := by
  unfold expectedValue
  have h : (ω.terms.map fun p => p.1 * (c * φ (applyOp p.2 xs))) =
      (ω.terms.map fun p => p.1 * φ (applyOp p.2 xs)).map (c * ·) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_apply]
    ring
  rw [h, List.sum_map_mul_left, List.map_id']

end FractionalOp

/-- A fractional operation `ω` of arity `m` is a **minimization fractional polymorphism**
(cost-improving) of `φ : (Fin k → D) → ℝ` if `m * E_ω[φ(f(xs))] ≤ ∑ i, φ(xs i)` for all
`m`-tuples `xs`. -/
@[expose] def IsMinFractionalPolymorphism {D : Type*} {m k : ℕ} (ω : FractionalOp D m)
    (φ : (Fin k → D) → ℝ) : Prop :=
  ∀ xs : Fin m → Fin k → D, (m : ℝ) * ω.expectedValue φ xs ≤ ∑ i : Fin m, φ (xs i)

/-- A fractional operation `ω` of arity `m` is a **maximization fractional polymorphism**
(payoff-improving) of `φ : (Fin k → D) → ℝ` if `∑ i, φ(xs i) ≤ m * E_ω[φ(f(xs))]` for all
`m`-tuples `xs`. -/
@[expose] def IsMaxFractionalPolymorphism {D : Type*} {m k : ℕ} (ω : FractionalOp D m)
    (φ : (Fin k → D) → ℝ) : Prop :=
  ∀ xs : Fin m → Fin k → D, ∑ i : Fin m, φ (xs i) ≤ (m : ℝ) * ω.expectedValue φ xs

/-- An `m`-tuple of `m`-ary operations `F` is a **minimization multimorphism** of `φ` if
`∑ r, φ(F r (xs)) ≤ ∑ i, φ(xs i)` for all `m`-tuples `xs`. -/
@[expose] def IsMinMultimorphism {D : Type*} {m k : ℕ} (F : Fin m → (Fin m → D) → D)
    (φ : (Fin k → D) → ℝ) : Prop :=
  ∀ xs : Fin m → Fin k → D, ∑ r : Fin m, φ (applyOp (F r) xs) ≤ ∑ i : Fin m, φ (xs i)

/-- An `m`-tuple of `m`-ary operations `F` is a **maximization multimorphism** of `φ` if
`∑ i, φ(xs i) ≤ ∑ r, φ(F r (xs))` for all `m`-tuples `xs`. -/
@[expose] def IsMaxMultimorphism {D : Type*} {m k : ℕ} (F : Fin m → (Fin m → D) → D)
    (φ : (Fin k → D) → ℝ) : Prop :=
  ∀ xs : Fin m → Fin k → D, ∑ i : Fin m, φ (xs i) ≤ ∑ r : Fin m, φ (applyOp (F r) xs)

/-- Common minimization fractional polymorphism of a valued constraint language. -/
@[expose] def HasMinFractionalPolymorphism {Rel D : Type*} {m : ℕ} (ω : FractionalOp D m)
    (arity : Rel → ℕ) (sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ) : Prop :=
  ∀ r : Rel, IsMinFractionalPolymorphism ω (sem r)

/-- Common maximization fractional polymorphism of a valued constraint language. -/
@[expose] def HasMaxFractionalPolymorphism {Rel D : Type*} {m : ℕ} (ω : FractionalOp D m)
    (arity : Rel → ℕ) (sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ) : Prop :=
  ∀ r : Rel, IsMaxFractionalPolymorphism ω (sem r)

/-- Common minimization multimorphism of a valued constraint language. -/
@[expose] def HasMinMultimorphism {Rel D : Type*} {m : ℕ} (F : Fin m → (Fin m → D) → D)
    (arity : Rel → ℕ) (sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ) : Prop :=
  ∀ r : Rel, IsMinMultimorphism F (sem r)

/-- Common maximization multimorphism of a valued constraint language. -/
@[expose] def HasMaxMultimorphism {Rel D : Type*} {m : ℕ} (F : Fin m → (Fin m → D) → D)
    (arity : Rel → ℕ) (sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ) : Prop :=
  ∀ r : Rel, IsMaxMultimorphism F (sem r)

section FractionalPolyTheorems

variable {D : Type*} {m k : ℕ}

/-- Average-form characterization of `IsMinFractionalPolymorphism` for positive arity `m > 0`. -/
theorem isMinFractionalPolymorphism_iff_div {ω : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (hm : 0 < m) :
    IsMinFractionalPolymorphism ω φ ↔
      ∀ xs : Fin m → Fin k → D, ω.expectedValue φ xs ≤ (∑ i : Fin m, φ (xs i)) / (m : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine forall_congr' fun xs => ?_
  rw [le_div_iff₀ hm', mul_comm]

/-- Average-form characterization of `IsMaxFractionalPolymorphism` for positive arity `m > 0`. -/
theorem isMaxFractionalPolymorphism_iff_div {ω : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (hm : 0 < m) :
    IsMaxFractionalPolymorphism ω φ ↔
      ∀ xs : Fin m → Fin k → D, (∑ i : Fin m, φ (xs i)) / (m : ℝ) ≤ ω.expectedValue φ xs := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine forall_congr' fun xs => ?_
  rw [div_le_iff₀ hm', mul_comm]

/-- Negating the objective exchanges minimization and maximization fractional polymorphisms. -/
theorem isMinFractionalPolymorphism_neg_iff {ω : FractionalOp D m} {φ : (Fin k → D) → ℝ} :
    IsMinFractionalPolymorphism ω (fun x => -φ x) ↔ IsMaxFractionalPolymorphism ω φ := by
  constructor <;> intro h xs
  · have hxs := h xs
    rw [FractionalOp.expectedValue_neg, Finset.sum_neg_distrib] at hxs
    linarith
  · have hxs := h xs
    rw [FractionalOp.expectedValue_neg, Finset.sum_neg_distrib]
    linarith

/-- Negating the objective exchanges minimization and maximization multimorphisms. -/
theorem isMinMultimorphism_neg_iff {F : Fin m → (Fin m → D) → D} {φ : (Fin k → D) → ℝ} :
    IsMinMultimorphism F (fun x => -φ x) ↔ IsMaxMultimorphism F φ := by
  constructor <;> intro h xs
  · have hxs := h xs
    simp only [Finset.sum_neg_distrib] at hxs
    linarith
  · have hxs := h xs
    simp only [Finset.sum_neg_distrib]
    linarith

/-- A multimorphism is equivalent to its uniform fractional polymorphism. -/
theorem isMinMultimorphism_iff_ofMultimorphism {F : Fin m → (Fin m → D) → D} (hm : 0 < m)
    {φ : (Fin k → D) → ℝ} :
    IsMinMultimorphism F φ ↔ IsMinFractionalPolymorphism (FractionalOp.ofMultimorphism F hm) φ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine forall_congr' fun xs => ?_
  rw [FractionalOp.expectedValue_ofMultimorphism]
  have hcancel : (m : ℝ) * (((1 : ℝ) / (m : ℝ)) * ∑ r : Fin m, φ (applyOp (F r) xs)) =
      ∑ r : Fin m, φ (applyOp (F r) xs) := by
    field_simp [hm']
  rw [hcancel]

/-- A maximization multimorphism is equivalent to its uniform maximization fractional
polymorphism. -/
theorem isMaxMultimorphism_iff_ofMultimorphism {F : Fin m → (Fin m → D) → D} (hm : 0 < m)
    {φ : (Fin k → D) → ℝ} :
    IsMaxMultimorphism F φ ↔ IsMaxFractionalPolymorphism (FractionalOp.ofMultimorphism F hm) φ := by
  rw [← isMinMultimorphism_neg_iff, ← isMinFractionalPolymorphism_neg_iff]
  exact isMinMultimorphism_iff_ofMultimorphism hm

/-- The canonical binary lattice multimorphism `⟨⊔, ⊓⟩` on a lattice `D`. -/
@[expose] def supInfMultimorphism (D : Type*) [Lattice D] : Fin 2 → (Fin 2 → D) → D :=
  ![fun a => a 0 ⊔ a 1, fun a => a 0 ⊓ a 1]

/-- The uniform binary lattice fractional operation `½ ⊔ + ½ ⊓` on a lattice `D`. -/
noncomputable def supInfFractionalOp (D : Type*) [Lattice D] : FractionalOp D 2 :=
  FractionalOp.ofMultimorphism (supInfMultimorphism D) Nat.two_pos

/-- **Lattice submodularity = `⟨⊔, ⊓⟩`-min-multimorphism**: a function `φ : (Fin k → D) → ℝ` on
a product lattice is lattice submodular iff `⟨⊔, ⊓⟩` is a minimization multimorphism of `φ`. -/
theorem isLatticeSubmodular_iff_isMinMultimorphism_supInf [Lattice D] {φ : (Fin k → D) → ℝ} :
    IsLatticeSubmodular φ ↔ IsMinMultimorphism (supInfMultimorphism D) φ := by
  constructor
  · intro hφ xs
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hsup : applyOp (supInfMultimorphism D 0) xs = xs 0 ⊔ xs 1 := by
      funext j; rfl
    have hinf : applyOp (supInfMultimorphism D 1) xs = xs 0 ⊓ xs 1 := by
      funext j; rfl
    rw [hsup, hinf]
    exact hφ (xs 0) (xs 1)
  · intro h x y
    have hxy := h ![x, y]
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hxy
    have hsup : applyOp (supInfMultimorphism D 0) ![x, y] = x ⊔ y := by
      funext j; rfl
    have hinf : applyOp (supInfMultimorphism D 1) ![x, y] = x ⊓ y := by
      funext j; rfl
    simpa only [hsup, hinf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy

/-- **Lattice supermodularity = `⟨⊔, ⊓⟩`-max-multimorphism**: a function `φ : (Fin k → D) → ℝ`
on a product lattice is lattice supermodular iff `⟨⊔, ⊓⟩` is a maximization multimorphism of `φ`. -/
theorem isLatticeSupermodular_iff_isMaxMultimorphism_supInf [Lattice D] {φ : (Fin k → D) → ℝ} :
    IsLatticeSupermodular φ ↔ IsMaxMultimorphism (supInfMultimorphism D) φ := by
  rw [← isLatticeSubmodular_neg_iff, ← isMinMultimorphism_neg_iff]
  exact isLatticeSubmodular_iff_isMinMultimorphism_supInf

theorem isLatticeSubmodular_iff_isMinFractionalPolymorphism_supInf [Lattice D]
    {φ : (Fin k → D) → ℝ} :
    IsLatticeSubmodular φ ↔ IsMinFractionalPolymorphism (supInfFractionalOp D) φ := by
  rw [isLatticeSubmodular_iff_isMinMultimorphism_supInf]
  exact isMinMultimorphism_iff_ofMultimorphism Nat.two_pos

theorem isLatticeSupermodular_iff_isMaxFractionalPolymorphism_supInf [Lattice D]
    {φ : (Fin k → D) → ℝ} :
    IsLatticeSupermodular φ ↔ IsMaxFractionalPolymorphism (supInfFractionalOp D) φ := by
  rw [isLatticeSupermodular_iff_isMaxMultimorphism_supInf]
  exact isMaxMultimorphism_iff_ofMultimorphism Nat.two_pos

/-! ### Closure properties of fractional polymorphisms and multimorphisms -/

theorem isMinFractionalPolymorphism_const (ω : FractionalOp D m) (c : ℝ) :
    IsMinFractionalPolymorphism ω (fun _ : Fin k → D => c) := fun xs => by
  rw [FractionalOp.expectedValue_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem isMaxFractionalPolymorphism_const (ω : FractionalOp D m) (c : ℝ) :
    IsMaxFractionalPolymorphism ω (fun _ : Fin k → D => c) := fun xs => by
  rw [FractionalOp.expectedValue_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem IsMinFractionalPolymorphism.add {ω : FractionalOp D m} {φ ψ : (Fin k → D) → ℝ}
    (hφ : IsMinFractionalPolymorphism ω φ) (hψ : IsMinFractionalPolymorphism ω ψ) :
    IsMinFractionalPolymorphism ω (fun x => φ x + ψ x) := fun xs => by
  rw [FractionalOp.expectedValue_add, mul_add, Finset.sum_add_distrib]
  exact add_le_add (hφ xs) (hψ xs)

theorem IsMaxFractionalPolymorphism.add {ω : FractionalOp D m} {φ ψ : (Fin k → D) → ℝ}
    (hφ : IsMaxFractionalPolymorphism ω φ) (hψ : IsMaxFractionalPolymorphism ω ψ) :
    IsMaxFractionalPolymorphism ω (fun x => φ x + ψ x) := fun xs => by
  rw [FractionalOp.expectedValue_add, mul_add, Finset.sum_add_distrib]
  exact add_le_add (hφ xs) (hψ xs)

theorem IsMinFractionalPolymorphism.mul_nonneg {ω : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (hφ : IsMinFractionalPolymorphism ω φ) {c : ℝ} (hc : 0 ≤ c) :
    IsMinFractionalPolymorphism ω (fun x => c * φ x) := fun xs => by
  rw [FractionalOp.expectedValue_mul_const, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (hφ xs) hc
  linarith

theorem IsMaxFractionalPolymorphism.mul_nonneg {ω : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (hφ : IsMaxFractionalPolymorphism ω φ) {c : ℝ} (hc : 0 ≤ c) :
    IsMaxFractionalPolymorphism ω (fun x => c * φ x) := fun xs => by
  rw [FractionalOp.expectedValue_mul_const, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (hφ xs) hc
  linarith

/-- Variable substitution (including repeated variables in a scope) preserves minimization
fractional polymorphisms. -/
theorem IsMinFractionalPolymorphism.substitute {n : ℕ} {ω : FractionalOp D m}
    {φ : (Fin k → D) → ℝ} (hφ : IsMinFractionalPolymorphism ω φ) (scope : Fin k → Fin n) :
    IsMinFractionalPolymorphism ω (fun x : Fin n → D => φ (x ∘ scope)) := fun xs => by
  exact hφ (fun i => xs i ∘ scope)

/-- Variable substitution preserves maximization fractional polymorphisms. -/
theorem IsMaxFractionalPolymorphism.substitute {n : ℕ} {ω : FractionalOp D m}
    {φ : (Fin k → D) → ℝ} (hφ : IsMaxFractionalPolymorphism ω φ) (scope : Fin k → Fin n) :
    IsMaxFractionalPolymorphism ω (fun x : Fin n → D => φ (x ∘ scope)) := fun xs => by
  exact hφ (fun i => xs i ∘ scope)

/-- Convex combinations of minimization fractional polymorphisms remain minimization fractional
polymorphisms. -/
theorem IsMinFractionalPolymorphism.convexComb {ω₁ ω₂ : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (h₁ : IsMinFractionalPolymorphism ω₁ φ) (h₂ : IsMinFractionalPolymorphism ω₂ φ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsMinFractionalPolymorphism (FractionalOp.convexComb t ht0 ht1 ω₁ ω₂) φ := fun xs => by
  rw [FractionalOp.expectedValue_convexComb]
  have hb1 := mul_le_mul_of_nonneg_left (h₁ xs) ht0
  have hb2 := mul_le_mul_of_nonneg_left (h₂ xs) (sub_nonneg.mpr ht1)
  nlinarith

/-- Convex combinations of maximization fractional polymorphisms remain maximization fractional
polymorphisms. -/
theorem IsMaxFractionalPolymorphism.convexComb {ω₁ ω₂ : FractionalOp D m} {φ : (Fin k → D) → ℝ}
    (h₁ : IsMaxFractionalPolymorphism ω₁ φ) (h₂ : IsMaxFractionalPolymorphism ω₂ φ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsMaxFractionalPolymorphism (FractionalOp.convexComb t ht0 ht1 ω₁ ω₂) φ := fun xs => by
  rw [FractionalOp.expectedValue_convexComb]
  have hb1 := mul_le_mul_of_nonneg_left (h₁ xs) ht0
  have hb2 := mul_le_mul_of_nonneg_left (h₂ xs) (sub_nonneg.mpr ht1)
  nlinarith

/-- Any common minimization fractional polymorphism of a valued constraint language is also a
minimization fractional polymorphism of every nonnegative-weighted VCSP instance objective. -/
theorem HasMinFractionalPolymorphism.eval_instance {Rel : Type*} {n : ℕ} {arity : Rel → ℕ}
    {sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ} {ω : FractionalOp D m}
    (hlang : HasMinFractionalPolymorphism ω arity sem)
    (I : VCSPInstance arity (Fin n) ℝ) (hw : I.NonnegWeights) :
    IsMinFractionalPolymorphism ω (I.eval sem) := by
  unfold VCSPInstance.eval
  rcases I with ⟨cs⟩
  induction cs with
  | nil =>
    simpa only [List.map_nil, List.sum_nil] using isMinFractionalPolymorphism_const ω (0 : ℝ)
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hw c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, 0 ≤ d.weight := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    have hhead :
        IsMinFractionalPolymorphism ω (fun x : Fin n → D => c.weight * sem c.rel (x ∘ c.scope)) :=
      ((hlang c.rel).substitute c.scope).mul_nonneg hc
    have htail := ih hcs
    intro xs
    simpa only [List.map_cons, List.sum_cons] using (hhead.add htail) xs

/-- Any common maximization fractional polymorphism of a valued constraint language is also a
maximization fractional polymorphism of every nonnegative-weighted VCSP instance objective. -/
theorem HasMaxFractionalPolymorphism.eval_instance {Rel : Type*} {n : ℕ} {arity : Rel → ℕ}
    {sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ} {ω : FractionalOp D m}
    (hlang : HasMaxFractionalPolymorphism ω arity sem)
    (I : VCSPInstance arity (Fin n) ℝ) (hw : I.NonnegWeights) :
    IsMaxFractionalPolymorphism ω (I.eval sem) := by
  unfold VCSPInstance.eval
  rcases I with ⟨cs⟩
  induction cs with
  | nil =>
    simpa only [List.map_nil, List.sum_nil] using isMaxFractionalPolymorphism_const ω (0 : ℝ)
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hw c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, 0 ≤ d.weight := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    have hhead :
        IsMaxFractionalPolymorphism ω (fun x : Fin n → D => c.weight * sem c.rel (x ∘ c.scope)) :=
      ((hlang c.rel).substitute c.scope).mul_nonneg hc
    have htail := ih hcs
    intro xs
    simpa only [List.map_cons, List.sum_cons] using (hhead.add htail) xs

/-- Every nonnegative-weighted VCSP instance over a lattice-submodular language defines a
lattice-submodular objective function on `Fin n → D`. -/
theorem isLatticeSubmodular_eval_instance {Rel : Type*} {n : ℕ} [Lattice D] {arity : Rel → ℕ}
    {sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ}
    (hlang : ∀ r, IsLatticeSubmodular (sem r))
    (I : VCSPInstance arity (Fin n) ℝ) (hw : I.NonnegWeights) :
    IsLatticeSubmodular (I.eval sem) := by
  rw [isLatticeSubmodular_iff_isMinFractionalPolymorphism_supInf]
  exact HasMinFractionalPolymorphism.eval_instance
    (fun r => isLatticeSubmodular_iff_isMinFractionalPolymorphism_supInf.mp (hlang r)) I hw

/-- Every nonnegative-weighted VCSP instance over a lattice-supermodular language defines a
lattice-supermodular objective function on `Fin n → D`. -/
theorem isLatticeSupermodular_eval_instance {Rel : Type*} {n : ℕ} [Lattice D] {arity : Rel → ℕ}
    {sem : ∀ r : Rel, (Fin (arity r) → D) → ℝ}
    (hlang : ∀ r, IsLatticeSupermodular (sem r))
    (I : VCSPInstance arity (Fin n) ℝ) (hw : I.NonnegWeights) :
    IsLatticeSupermodular (I.eval sem) := by
  rw [isLatticeSupermodular_iff_isMaxFractionalPolymorphism_supInf]
  exact HasMaxFractionalPolymorphism.eval_instance
    (fun r => isLatticeSupermodular_iff_isMaxFractionalPolymorphism_supInf.mp (hlang r)) I hw

private theorem applyOp_append {n a : ℕ} (f : (Fin m → D) → D)
    (xs : Fin m → Fin n → D) (ys : Fin m → Fin a → D) :
    applyOp f (fun i => Fin.append (xs i) (ys i)) =
      Fin.append (applyOp f xs) (applyOp f ys) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro j₁
    simp [applyOp, Fin.append_left]
  · intro j₂
    simp [applyOp, Fin.append_right]

/-- **Expressibility / auxiliary-variable elimination (minimization)**: minimizing a cost function
over auxiliary variables `Fin a → D` preserves every minimization fractional polymorphism. -/
theorem IsMinFractionalPolymorphism.min_aux [Fintype D] [Nonempty D] {n a : ℕ}
    {ω : FractionalOp D m} {φ : (Fin (n + a) → D) → ℝ}
    (hφ : IsMinFractionalPolymorphism ω φ) :
    IsMinFractionalPolymorphism ω
      (fun x : Fin n → D => Finset.univ.inf' Finset.univ_nonempty fun y : Fin a → D =>
        φ (Fin.append x y)) := by
  classical
  intro xs
  let ψ : (Fin n → D) → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun y : Fin a → D => φ (Fin.append x y)
  have hex : ∀ i : Fin m, ∃ y : Fin a → D, φ (Fin.append (xs i) y) = ψ (xs i) := fun i => by
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun y : Fin a → D => φ (Fin.append (xs i) y))
    exact ⟨y, hy.symm⟩
  choose ys hys using hex
  have hexp : ω.expectedValue ψ xs ≤ ω.expectedValue φ (fun i => Fin.append (xs i) (ys i)) := by
    unfold FractionalOp.expectedValue
    have hle : ∀ l : List (ℝ × ((Fin m → D) → D)), (∀ p ∈ l, 0 ≤ p.1) →
        (l.map fun p => p.1 * ψ (applyOp p.2 xs)).sum ≤
        (l.map fun p => p.1 * φ (applyOp p.2 (fun i => Fin.append (xs i) (ys i)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hp : 0 ≤ p.1 := hl p (List.mem_cons_self ..)
        have hstep : ψ (applyOp p.2 xs) ≤ φ (applyOp p.2 (fun i => Fin.append (xs i) (ys i))) := by
          rw [applyOp_append]
          exact Finset.inf'_le (fun y => φ (Fin.append (applyOp p.2 xs) y))
            (Finset.mem_univ (applyOp p.2 ys))
        exact add_le_add (mul_le_mul_of_nonneg_left hstep hp)
          (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    exact hle ω.terms ω.nonneg
  calc
    (m : ℝ) * ω.expectedValue ψ xs
        ≤ (m : ℝ) * ω.expectedValue φ (fun i => Fin.append (xs i) (ys i)) :=
          mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m)
    _ ≤ ∑ i : Fin m, φ (Fin.append (xs i) (ys i)) := hφ (fun i => Fin.append (xs i) (ys i))
    _ = ∑ i : Fin m, ψ (xs i) := Finset.sum_congr rfl fun i _ => hys i

/-- **Expressibility / auxiliary-variable elimination (maximization)**: maximizing a payoff
function over auxiliary variables `Fin a → D` preserves every maximization fractional
polymorphism. -/
theorem IsMaxFractionalPolymorphism.max_aux [Fintype D] [Nonempty D] {n a : ℕ}
    {ω : FractionalOp D m} {φ : (Fin (n + a) → D) → ℝ}
    (hφ : IsMaxFractionalPolymorphism ω φ) :
    IsMaxFractionalPolymorphism ω
      (fun x : Fin n → D => Finset.univ.sup' Finset.univ_nonempty fun y : Fin a → D =>
        φ (Fin.append x y)) := by
  have hneg := (isMinFractionalPolymorphism_neg_iff.mpr hφ).min_aux
  have hrew :
      (fun x : Fin n → D => Finset.univ.inf' Finset.univ_nonempty fun y : Fin a → D =>
        -φ (Fin.append x y)) =
      (fun x : Fin n → D => -(Finset.univ.sup' Finset.univ_nonempty fun y : Fin a → D =>
        φ (Fin.append x y))) := by
    funext x
    apply le_antisymm
    · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun y : Fin a → D => φ (Fin.append x y))
      rw [hy]
      exact Finset.inf'_le (fun y => -φ (Fin.append x y)) (Finset.mem_univ y)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun y _ => ?_
      exact neg_le_neg (Finset.le_sup' (fun y => φ (Fin.append x y)) (Finset.mem_univ y))
  rw [hrew] at hneg
  exact isMinFractionalPolymorphism_neg_iff.mp hneg

/-- The projection tuple `r ↦ (a ↦ a r)` is a minimization multimorphism of every function. -/
theorem isMinMultimorphism_proj (φ : (Fin k → D) → ℝ) :
    IsMinMultimorphism (fun r : Fin m => fun a : Fin m → D => a r) φ :=
  fun _ => le_rfl

/-- The projection tuple is a maximization multimorphism of every function. -/
theorem isMaxMultimorphism_proj (φ : (Fin k → D) → ℝ) :
    IsMaxMultimorphism (fun r : Fin m => fun a : Fin m → D => a r) φ :=
  fun _ => le_rfl

/-- Composing two `m`-ary minimization multimorphisms yields an `m`-ary minimization
multimorphism. -/
theorem IsMinMultimorphism.comp {F G : Fin m → (Fin m → D) → D} {φ : (Fin k → D) → ℝ}
    (hF : IsMinMultimorphism F φ) (hG : IsMinMultimorphism G φ) :
    IsMinMultimorphism (fun r a => F r (fun i => G i a)) φ := fun xs =>
  (hF (fun i => applyOp (G i) xs)).trans (hG xs)

/-- Composing two `m`-ary maximization multimorphisms yields an `m`-ary maximization
multimorphism. -/
theorem IsMaxMultimorphism.comp {F G : Fin m → (Fin m → D) → D} {φ : (Fin k → D) → ℝ}
    (hF : IsMaxMultimorphism F φ) (hG : IsMaxMultimorphism G φ) :
    IsMaxMultimorphism (fun r a => F r (fun i => G i a)) φ := fun xs =>
  (hG xs).trans (hF (fun i => applyOp (G i) xs))

/-! ### Support theorem linking fractional polymorphisms to crisp polymorphisms -/

/-- The crisp relation of global minimizers of `φ : (Fin k → D) → ℝ`. -/
@[expose] def minimizers (φ : (Fin k → D) → ℝ) : Set (Fin k → D) :=
  {x | ∀ y, φ x ≤ φ y}

/-- The crisp relation of global maximizers of `φ : (Fin k → D) → ℝ`. -/
@[expose] def maximizers (φ : (Fin k → D) → ℝ) : Set (Fin k → D) :=
  {x | ∀ y, φ y ≤ φ x}

private theorem eq_zero_of_mem_list_sum_le_zero {α : Type*} {l : List α} {g : α → ℝ}
    (hnonneg : ∀ a ∈ l, 0 ≤ g a) (hsum : (l.map g).sum ≤ 0) {a : α} (ha : a ∈ l) :
    g a = 0 := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hb : 0 ≤ g b := hnonneg b (List.mem_cons_self ..)
    have hbs_nonneg : 0 ≤ (bs.map g).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        exact hnonneg c (List.mem_cons_of_mem _ hc))
    rcases List.mem_cons.mp ha with rfl | habs
    · linarith
    · exact ih (fun c hc => hnonneg c (List.mem_cons_of_mem _ hc)) (by linarith) habs

/-- **Support Theorem (minimization)**: every operation `f` occurring with strictly positive weight
in a minimization fractional polymorphism `ω` of `φ` is a crisp polymorphism
(`Cslib.Logic.IsPolymorphism`) of the minimizer relation `minimizers φ`. -/
theorem IsMinFractionalPolymorphism.isPolymorphism_minimizers {ω : FractionalOp D m}
    {φ : (Fin k → D) → ℝ} (hω : IsMinFractionalPolymorphism ω φ) (hm : 0 < m)
    {w : ℝ} {f : (Fin m → D) → D} (hmem : (w, f) ∈ ω.terms) (hw : 0 < w) :
    Cslib.Logic.IsPolymorphism f (minimizers φ) := by
  intro xs hxs
  let i0 : Fin m := ⟨0, hm⟩
  let mOpt : ℝ := φ (xs i0)
  have hmOpt_le : ∀ y, mOpt ≤ φ y := hxs i0
  have hxs_eq : ∀ i : Fin m, φ (xs i) = mOpt := fun i =>
    le_antisymm (hxs i (xs i0)) (hmOpt_le (xs i))
  have hexp_le : ω.expectedValue φ xs ≤ mOpt := by
    have hdiv := (isMinFractionalPolymorphism_iff_div hm).mp hω xs
    have hsum : (∑ i : Fin m, φ (xs i)) = (m : ℝ) * mOpt := by
      simp [hxs_eq]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [hsum] at hdiv
    have hsimp : (m : ℝ) * mOpt / (m : ℝ) = mOpt := by field_simp [hm']
    rwa [hsimp] at hdiv
  have hdiff_sum :
      (ω.terms.map fun p => p.1 * (φ (applyOp p.2 xs) - mOpt)).sum ≤ 0 := by
    have heq :
        (ω.terms.map fun p => p.1 * (φ (applyOp p.2 xs) - mOpt)).sum =
          ω.expectedValue φ xs - mOpt := by
      have hsub := ω.expectedValue_add φ (fun _ => -mOpt) xs
      rw [ω.expectedValue_const] at hsub
      have hmap :
          (ω.terms.map fun p => p.1 * (φ (applyOp p.2 xs) - mOpt)) =
            (ω.terms.map fun p => p.1 * (φ (applyOp p.2 xs) + -mOpt)) := by
        refine List.map_congr_left fun p _ => ?_
        ring
      rw [hmap]
      change ω.expectedValue (fun x => φ x + -mOpt) xs = ω.expectedValue φ xs - mOpt
      linarith
    linarith
  have hzero := eq_zero_of_mem_list_sum_le_zero
    (g := fun p : ℝ × ((Fin m → D) → D) => p.1 * (φ (applyOp p.2 xs) - mOpt))
    (fun p hp => _root_.mul_nonneg (ω.nonneg p hp) (sub_nonneg.mpr (hmOpt_le _)))
    hdiff_sum hmem
  have hφeq : φ (applyOp f xs) = mOpt := by
    rcases mul_eq_zero.mp hzero with hw0 | hdiff0
    · exact absurd hw0 hw.ne'
    · linarith
  intro y
  change φ (applyOp f xs) ≤ φ y
  rw [hφeq]
  exact hmOpt_le y

/-- **Support Theorem (maximization)**: every operation `f` occurring with strictly positive weight
in a maximization fractional polymorphism `ω` of `φ` is a crisp polymorphism
(`Cslib.Logic.IsPolymorphism`) of the maximizer relation `maximizers φ`. -/
theorem IsMaxFractionalPolymorphism.isPolymorphism_maximizers {ω : FractionalOp D m}
    {φ : (Fin k → D) → ℝ} (hω : IsMaxFractionalPolymorphism ω φ) (hm : 0 < m)
    {w : ℝ} {f : (Fin m → D) → D} (hmem : (w, f) ∈ ω.terms) (hw : 0 < w) :
    Cslib.Logic.IsPolymorphism f (maximizers φ) := by
  have hmin := (isMinFractionalPolymorphism_neg_iff.mpr hω).isPolymorphism_minimizers hm hmem hw
  intro xs hxs y
  have hxs' : ∀ i, xs i ∈ minimizers (fun x => -φ x) := fun i z => neg_le_neg (hxs i z)
  exact neg_le_neg_iff.mp (hmin xs hxs' y)

end FractionalPolyTheorems

/-! ### Concrete Boolean and non-Boolean finite distributive lattice examples -/

section ConcreteExamples

/-- Boolean binary equality payoff (`1` if `x 0 = x 1`, `0` otherwise). -/
@[expose] def eqPayoff (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 1 else 0

/-- Boolean binary disequality (Max-Cut) payoff (`1` if `x 0 ≠ x 1`, `0` otherwise). -/
@[expose] def neqPayoff (x : Fin 2 → Bool) : ℝ :=
  if x 0 ≠ x 1 then 1 else 0

/-- Boolean binary implication (`x 0 → x 1`) payoff. -/
@[expose] def impPayoff (x : Fin 2 → Bool) : ℝ :=
  if (!x 0 || x 1) then 1 else 0

/-- Boolean binary conjunction (`x 0 ∧ x 1`) payoff. -/
@[expose] def andPayoff (x : Fin 2 → Bool) : ℝ :=
  if (x 0 && x 1) then 1 else 0

/-- Boolean binary disjunction (`x 0 ∨ x 1`) payoff. -/
@[expose] def orPayoff (x : Fin 2 → Bool) : ℝ :=
  if (x 0 || x 1) then 1 else 0

/-- Linear distance `|(x 0 : ℝ) - (x 1 : ℝ)|` on pairs from the 3-element chain `Fin 3` (a
non-Boolean finite distributive lattice). -/
@[expose] def linearDistFin3 (x : Fin 2 → Fin 3) : ℝ :=
  |(x 0 : ℝ) - (x 1 : ℝ)|

theorem isLatticeSupermodular_eqPayoff : IsLatticeSupermodular eqPayoff := by
  intro x y
  dsimp only [eqPayoff, Pi.sup_apply, Pi.inf_apply]
  rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1]

theorem isLatticeSubmodular_neqPayoff : IsLatticeSubmodular neqPayoff := by
  intro x y
  dsimp only [neqPayoff, Pi.sup_apply, Pi.inf_apply]
  rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1]

theorem isLatticeSupermodular_impPayoff : IsLatticeSupermodular impPayoff := by
  intro x y
  dsimp only [impPayoff, Pi.sup_apply, Pi.inf_apply]
  rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1]

theorem isLatticeSupermodular_andPayoff : IsLatticeSupermodular andPayoff := by
  intro x y
  dsimp only [andPayoff, Pi.sup_apply, Pi.inf_apply]
  rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1]

theorem isLatticeSubmodular_orPayoff : IsLatticeSubmodular orPayoff := by
  intro x y
  dsimp only [orPayoff, Pi.sup_apply, Pi.inf_apply]
  rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;>
    rcases Bool.eq_false_or_eq_true (x 1) with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;>
    rcases Bool.eq_false_or_eq_true (y 1) with hy1 | hy1 <;>
    simp [hx0, hx1, hy0, hy1]

/-- `neqPayoff` (Max-Cut) is not supermodular. -/
theorem not_isLatticeSupermodular_neqPayoff : ¬ IsLatticeSupermodular neqPayoff := by
  intro h
  have hxy := h ![false, true] ![true, false]
  dsimp only [neqPayoff, Pi.sup_apply, Pi.inf_apply] at hxy
  norm_num at hxy

/-- `eqPayoff` is not submodular. -/
theorem not_isLatticeSubmodular_eqPayoff : ¬ IsLatticeSubmodular eqPayoff := by
  intro h
  have hxy := h ![false, true] ![true, false]
  dsimp only [eqPayoff, Pi.sup_apply, Pi.inf_apply] at hxy
  norm_num at hxy

private theorem abs_sub_add_abs_sub_le_of_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    |c - b| + |a - d| ≤ |a - b| + |c - d| := by
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : -(a - b) ≤ |a - b| := neg_le_abs _
  have h3 : c - d ≤ |c - d| := le_abs_self _
  have h4 : -(c - d) ≤ |c - d| := neg_le_abs _
  rcases le_or_gt b c with hbc | hcb <;> rcases le_or_gt d a with hda | had
  · rw [abs_of_nonneg (sub_nonneg.mpr hbc), abs_of_nonneg (sub_nonneg.mpr hda)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hbc), abs_of_neg (sub_neg.mpr had)]; linarith
  · rw [abs_of_neg (sub_neg.mpr hcb), abs_of_nonneg (sub_nonneg.mpr hda)]; linarith
  · rw [abs_of_neg (sub_neg.mpr hcb), abs_of_neg (sub_neg.mpr had)]; linarith

/-- Linear distance on the non-Boolean distributive lattice `Fin 2 → Fin 3` is submodular. -/
theorem isLatticeSubmodular_linearDistFin3 : IsLatticeSubmodular linearDistFin3 := by
  intro x y
  dsimp only [linearDistFin3, Pi.sup_apply, Pi.inf_apply]
  change |(((max (x 0) (y 0) : Fin 3) : ℕ) : ℝ) - (((max (x 1) (y 1) : Fin 3) : ℕ) : ℝ)| +
      |(((min (x 0) (y 0) : Fin 3) : ℕ) : ℝ) - (((min (x 1) (y 1) : Fin 3) : ℕ) : ℝ)| ≤
    |((x 0 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ)| + |((y 0 : ℕ) : ℝ) - ((y 1 : ℕ) : ℝ)|
  rcases le_total (x 0) (y 0) with h0 | h0 <;> rcases le_total (x 1) (y 1) with h1 | h1
  · rw [max_eq_right h0, min_eq_left h0, max_eq_right h1, min_eq_left h1, add_comm]
  · rw [max_eq_right h0, min_eq_left h0, max_eq_left h1, min_eq_right h1]
    exact abs_sub_add_abs_sub_le_of_le (Nat.cast_le.mpr h0) (Nat.cast_le.mpr h1)
  · rw [max_eq_left h0, min_eq_right h0, max_eq_right h1, min_eq_left h1]
    have h := abs_sub_add_abs_sub_le_of_le (Nat.cast_le.mpr h0) (Nat.cast_le.mpr h1)
    linarith
  · rw [max_eq_left h0, min_eq_right h0, max_eq_left h1, min_eq_right h1]

/-- Complemented linear similarity `2 - |x 0 - x 1|` on `Fin 2 → Fin 3` is supermodular. -/
theorem isLatticeSupermodular_linearSimFin3 :
    IsLatticeSupermodular (fun x : Fin 2 → Fin 3 => 2 - linearDistFin3 x) := by
  have hneg : IsLatticeSupermodular (fun x : Fin 2 → Fin 3 => -linearDistFin3 x) :=
    isLatticeSupermodular_neg_iff.mpr isLatticeSubmodular_linearDistFin3
  have hadd := (isLatticeSupermodular_const (L := Fin 2 → Fin 3) (2 : ℝ)).add hneg
  intro x y
  simpa only [sub_eq_add_neg] using hadd x y

end ConcreteExamples

end ValuedCSP

end Cslib.Complexity.CSP

/-! ## : Optimization approximation classes and AP-reductions -/

namespace Cslib.Complexity

open Turing.MultiTapeTM

section ApproxClasses

variable {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}

namespace NPOptimizationProblem

variable (problem : NPOptimizationProblem encI encS)

/-- A feasible solution `b` achieves multiplicative performance ratio `r` on instance `a`:
`value(a, b) ≤ r * optimum(a)` for minimization and `optimum(a) ≤ r * value(a, b)` for
maximization. Stated without division so zero optima are handled uniformly. -/
@[expose] def HasApproxRatio (r : ℝ) (a : α) (b : β) : Prop :=
  problem.Feasible a b ∧
    match problem.goal with
    | .minimize => (problem.value (a, b) : ℝ) ≤ r * (problem.optimum a : ℝ)
    | .maximize => (problem.optimum a : ℝ) ≤ r * (problem.value (a, b) : ℝ)

theorem HasApproxRatio.mono {problem : NPOptimizationProblem encI encS} {r₁ r₂ : ℝ} {a : α}
    {b : β} (hr : r₁ ≤ r₂) (h : problem.HasApproxRatio r₁ a b) :
    problem.HasApproxRatio r₂ a b := by
  refine ⟨h.1, ?_⟩
  cases hgoal : problem.goal with
  | minimize =>
    have h1 := h.2
    rw [hgoal] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  | maximize =>
    have h1 := h.2
    rw [hgoal] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))

/-- Performance ratio `1` characterizes exact optimal feasible solutions. -/
theorem hasApproxRatio_one_iff {a : α} {b : β} :
    problem.HasApproxRatio 1 a b ↔
      problem.Feasible a b ∧ problem.value (a, b) = problem.optimum a := by
  refine and_congr_right fun hb => ?_
  cases hgoal : problem.goal with
  | minimize =>
    have hle : problem.optimum a ≤ problem.value (a, b) := problem.optimum_le_value hgoal hb
    simp only [one_mul, Nat.cast_le]
    exact ⟨fun h => le_antisymm h hle, fun h => h.le⟩
  | maximize =>
    have hle : problem.value (a, b) ≤ problem.optimum a := problem.value_le_optimum hgoal hb
    simp only [one_mul, Nat.cast_le]
    exact ⟨fun h => le_antisymm hle h, fun h => h.ge⟩

/-- An `IsApproximate (k + 1)` solution achieves multiplicative performance ratio `1 + 1 / k`. -/
theorem hasApproxRatio_of_isApproximate_succ {k : ℕ} (hk : 0 < k) {a : α} {b : β}
    (h : problem.IsApproximate (k + 1) a b) :
    problem.HasApproxRatio (1 + 1 / (k : ℝ)) a b := by
  obtain ⟨hb, herr⟩ := problem.isApproximate_iff_error.mp h
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨hb, ?_⟩
  cases hgoal : problem.goal with
  | minimize =>
    have hle := problem.optimum_le_value hgoal hb
    rw [Nat.dist_eq_sub_of_le_right hle] at herr
    have hnat : (k + 1) * problem.value (a, b) ≤ (k + 2) * problem.optimum a := by
      have hsub : (k + 1) * problem.value (a, b) - (k + 1) * problem.optimum a ≤
          problem.optimum a := by
        rwa [← Nat.mul_sub_left_distrib]
      calc
        (k + 1) * problem.value (a, b)
            ≤ problem.optimum a + (k + 1) * problem.optimum a := Nat.sub_le_iff_le_add.mp hsub
        _ = (k + 2) * problem.optimum a := by ring
    have hk_nat : k * problem.value (a, b) ≤ (k + 1) * problem.optimum a := by
      have hsq : k * (k + 2) ≤ (k + 1) * (k + 1) := by nlinarith
      have hmul : (k + 1) * (k * problem.value (a, b)) ≤
          (k + 1) * ((k + 1) * problem.optimum a) := calc
        (k + 1) * (k * problem.value (a, b))
            = k * ((k + 1) * problem.value (a, b)) := by ring
        _ ≤ k * ((k + 2) * problem.optimum a) := Nat.mul_le_mul_left k hnat
        _ = (k * (k + 2)) * problem.optimum a := by ring
        _ ≤ ((k + 1) * (k + 1)) * problem.optimum a := Nat.mul_le_mul_right _ hsq
        _ = (k + 1) * ((k + 1) * problem.optimum a) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    have hreal : (k : ℝ) * (problem.value (a, b) : ℝ) ≤
        ((k : ℝ) + 1) * (problem.optimum a : ℝ) := by
      exact_mod_cast hk_nat
    have hcoeff : (1 + 1 / (k : ℝ)) * (problem.optimum a : ℝ) =
        (((k : ℝ) + 1) * (problem.optimum a : ℝ)) / (k : ℝ) := by
      field_simp [hkpos.ne']
    rw [hcoeff, le_div_iff₀ hkpos]
    linarith
  | maximize =>
    have hle := problem.value_le_optimum hgoal hb
    rw [Nat.dist_eq_sub_of_le hle] at herr
    have hnat : k * problem.optimum a ≤ (k + 1) * problem.value (a, b) := by
      have hsub : (k + 1) * problem.optimum a - (k + 1) * problem.value (a, b) ≤
          problem.optimum a := by
        rwa [← Nat.mul_sub_left_distrib]
      have hadd := Nat.sub_le_iff_le_add.mp hsub
      have hsplit : (k + 1) * problem.optimum a = problem.optimum a + k * problem.optimum a := by
        ring
      rw [hsplit] at hadd
      exact Nat.le_of_add_le_add_left hadd
    have hreal : (k : ℝ) * (problem.optimum a : ℝ) ≤
        ((k : ℝ) + 1) * (problem.value (a, b) : ℝ) := by
      exact_mod_cast hnat
    have hcoeff : (1 + 1 / (k : ℝ)) * (problem.value (a, b) : ℝ) =
        (((k : ℝ) + 1) * (problem.value (a, b) : ℝ)) / (k : ℝ) := by
      field_simp [hkpos.ne']
    rw [hcoeff, le_div_iff₀ hkpos]
    linarith

/-- A solution with multiplicative performance ratio `1 + 1 / k` satisfies `IsApproximate k`. -/
theorem isApproximate_of_hasApproxRatio {k : ℕ} (hk : 0 < k) {a : α} {b : β}
    (h : problem.HasApproxRatio (1 + 1 / (k : ℝ)) a b) :
    problem.IsApproximate k a b := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine problem.isApproximate_iff_error.mpr ⟨h.1, ?_⟩
  cases hgoal : problem.goal with
  | minimize =>
    have hle := problem.optimum_le_value hgoal h.1
    have hrat := h.2
    rw [hgoal] at hrat
    have hreal : (k : ℝ) * (problem.value (a, b) : ℝ) ≤
        ((k : ℝ) + 1) * (problem.optimum a : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hrat hkpos.le
      have hsimp : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (problem.optimum a : ℝ)) =
          ((k : ℝ) + 1) * (problem.optimum a : ℝ) := by
        field_simp [hkpos.ne']
      linarith
    have hnat : k * problem.value (a, b) ≤ (k + 1) * problem.optimum a := by
      exact_mod_cast hreal
    rw [Nat.dist_eq_sub_of_le_right hle, Nat.mul_sub_left_distrib]
    have hmul := Nat.mul_le_mul_left k hle
    rw [Nat.add_mul, Nat.one_mul] at hnat
    omega
  | maximize =>
    have hle := problem.value_le_optimum hgoal h.1
    have hrat := h.2
    rw [hgoal] at hrat
    have hreal : (k : ℝ) * (problem.optimum a : ℝ) ≤
        ((k : ℝ) + 1) * (problem.value (a, b) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hrat hkpos.le
      have hsimp : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (problem.value (a, b) : ℝ)) =
          ((k : ℝ) + 1) * (problem.value (a, b) : ℝ) := by
        field_simp [hkpos.ne']
      linarith
    have hnat : k * problem.optimum a ≤ (k + 1) * problem.value (a, b) := by
      exact_mod_cast hreal
    have hnat' : (k - 1) * problem.optimum a ≤ k * problem.value (a, b) := by
      have hmul : (k + 1) * ((k - 1) * problem.optimum a) ≤
          (k + 1) * (k * problem.value (a, b)) := by
        have hsq : (k + 1) * (k - 1) ≤ k * k := by
          cases k with
          | zero => omega
          | succ m =>
            have : (m + 1 + 1) * m ≤ (m + 1) * (m + 1) := by nlinarith
            simpa only [Nat.add_sub_cancel] using this
        calc
          (k + 1) * ((k - 1) * problem.optimum a)
              = ((k + 1) * (k - 1)) * problem.optimum a := by ring
          _ ≤ (k * k) * problem.optimum a := Nat.mul_le_mul_right _ hsq
          _ = k * (k * problem.optimum a) := by ring
          _ ≤ k * ((k + 1) * problem.value (a, b)) := Nat.mul_le_mul_left k hnat
          _ = (k + 1) * (k * problem.value (a, b)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    rw [Nat.dist_eq_sub_of_le hle, Nat.mul_sub_left_distrib]
    have hmul := Nat.mul_le_mul_left k hle
    rw [Nat.sub_mul, Nat.one_mul] at hnat'
    omega

/-- `PTAS` is equivalent to having a polynomial-time `r`-approximation algorithm for every real
factor `r > 1`. -/
theorem ptas_iff_hasApproxRatio :
    problem.PTAS ↔
      ∀ r : ℝ, 1 < r → ∃ solve : α → β, ComputableInPolyTime solve encI encS ∧
        ∀ a, problem.HasApproxRatio r a (solve a) := by
  constructor
  · intro hptas r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
    obtain ⟨solve, hpoly, hgood⟩ := hptas (m + 2) (Nat.succ_pos _)
    refine ⟨solve, hpoly, fun a => ?_⟩
    have hratio := problem.hasApproxRatio_of_isApproximate_succ (Nat.succ_pos m) (hgood a)
    have hle : 1 + 1 / ((m + 1 : ℕ) : ℝ) ≤ r := by
      have : (1 : ℝ) / ((m : ℝ) + 1) < r - 1 := hm
      push_cast
      linarith
    exact hratio.mono hle
  · intro h k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hr : (1 : ℝ) < 1 + 1 / (k : ℝ) := by
      have : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr hkpos
      linarith
    obtain ⟨solve, hpoly, hgood⟩ := h (1 + 1 / (k : ℝ)) hr
    exact ⟨solve, hpoly, fun a => problem.isApproximate_of_hasApproxRatio hk (hgood a)⟩

/-- The optimization class `PO`: problems solvable exactly in polynomial time. -/
@[expose] def PO : Prop :=
  ∃ solve : α → β, ComputableInPolyTime solve encI encS ∧
    ∀ a, problem.HasApproxRatio 1 a (solve a)

/-- The optimization class `APX`: problems admitting a constant-factor polynomial-time
approximation algorithm. -/
@[expose] def APX : Prop :=
  ∃ r : ℝ, 1 ≤ r ∧ ∃ solve : α → β, ComputableInPolyTime solve encI encS ∧
    ∀ a, problem.HasApproxRatio r a (solve a)

/-- Every problem in `PO` admits an `FPTAS`. -/
theorem PO.toFPTAS (h : problem.PO) : problem.FPTAS := by
  obtain ⟨solve, hpoly, hopt⟩ := h
  refine ⟨fun p => solve p.2, hpoly.comp (ComputableInPolyTime.snd encUnary encI),
    fun k _ a => ?_⟩
  obtain ⟨hf, hval⟩ := problem.hasApproxRatio_one_iff.mp (hopt a)
  exact problem.isApproximate_iff_error.mpr ⟨hf, by simp [hval]⟩

/-- Every problem in `PTAS` lies in `APX`. -/
theorem PTAS.toAPX (h : problem.PTAS) : problem.APX := by
  obtain ⟨solve, hpoly, hgood⟩ := (problem.ptas_iff_hasApproxRatio.mp h) 2 (by norm_num)
  exact ⟨2, by norm_num, solve, hpoly, hgood⟩

theorem PO.toPTAS (h : problem.PO) : problem.PTAS := h.toFPTAS.toPTAS

theorem PO.toAPX (h : problem.PO) : problem.APX := h.toPTAS.toAPX

end NPOptimizationProblem

end ApproxClasses

/-! ### AP-reductions and strict reductions -/

section APReductions

variable {α₁ β₁ α₂ β₂ α₃ β₃ : Type}
  {encI₁ : α₁ ↪ List Bool} {encS₁ : β₁ ↪ List Bool}
  {encI₂ : α₂ ↪ List Bool} {encS₂ : β₂ ↪ List Bool}
  {encI₃ : α₃ ↪ List Bool} {encS₃ : β₃ ↪ List Bool}

/-- A polynomial-time **AP-reduction** (`A ≤_AP B`) between NP optimization problems: for each
fixed rational performance ratio `r > 1`, polynomial-time maps transform instances and recover
feasible solutions while expanding excess ratio `r - 1` by at most a constant factor `α ≥ 1`. -/
structure APReduction
    (A : NPOptimizationProblem encI₁ encS₁) (B : NPOptimizationProblem encI₂ encS₂) where
  /-- Instance map parameterized by target rational ratio `r > 1`. -/
  mapInstance : ℚ → α₁ → α₂
  /-- Solution recovery map parameterized by target rational ratio `r > 1`. -/
  recover : ℚ → α₁ × β₂ → β₁
  /-- For each fixed rational `r > 1`, `mapInstance r` runs in polynomial time. -/
  computableInPolyTime_mapInstance : ∀ r : ℚ, 1 < r →
    ComputableInPolyTime (mapInstance r) encI₁ encI₂
  /-- For each fixed rational `r > 1`, `recover r` runs in polynomial time. -/
  computableInPolyTime_recover : ∀ r : ℚ, 1 < r →
    ComputableInPolyTime (recover r) (encPair encI₁ encS₂) encS₁
  /-- Constant expansion factor `α ≥ 1`. -/
  factor : ℚ
  /-- The expansion factor satisfies `1 ≤ factor`. -/
  one_le_factor : 1 ≤ factor
  /-- Recovering a feasible target solution yields a feasible source solution. -/
  feasible_recover : ∀ r : ℚ, 1 < r → ∀ a b,
    B.Feasible (mapInstance r a) b → A.Feasible a (recover r (a, b))
  /-- Performance-ratio transfer: target ratio `r` yields source ratio `1 + factor * (r - 1)`. -/
  ratio_bound : ∀ r : ℚ, 1 < r → ∀ a b,
    B.HasApproxRatio (r : ℝ) (mapInstance r a) b →
    A.HasApproxRatio (1 + (factor : ℝ) * ((r : ℝ) - 1)) a (recover r (a, b))

namespace APReduction

variable {A : NPOptimizationProblem encI₁ encS₁} {B : NPOptimizationProblem encI₂ encS₂}
  {C : NPOptimizationProblem encI₃ encS₃}

/-- The identity AP-reduction. -/
def refl (A : NPOptimizationProblem encI₁ encS₁) : APReduction A A where
  mapInstance _ := id
  recover _ := Prod.snd
  computableInPolyTime_mapInstance _ _ := ComputableInPolyTime.id'
  computableInPolyTime_recover _ _ := ComputableInPolyTime.snd _ _
  factor := 1
  one_le_factor := le_rfl
  feasible_recover _ _ _ _ h := h
  ratio_bound r _ a b h := by
    have heq : (1 : ℝ) + ((1 : ℚ) : ℝ) * ((r : ℝ) - 1) = (r : ℝ) := by
      push_cast; ring
    rwa [heq]

/-- AP-reductions compose, multiplying their constant expansion factors. -/
def trans (rAB : APReduction A B) (rBC : APReduction B C) : APReduction A C where
  mapInstance r a := rBC.mapInstance r (rAB.mapInstance (1 + rBC.factor * (r - 1)) a)
  recover r p :=
    rAB.recover (1 + rBC.factor * (r - 1))
      (p.1, rBC.recover r (rAB.mapInstance (1 + rBC.factor * (r - 1)) p.1, p.2))
  computableInPolyTime_mapInstance r hr := by
    have hr' : (1 : ℚ) < 1 + rBC.factor * (r - 1) := by
      have h1 : (0 : ℚ) < r - 1 := sub_pos.mpr hr
      have h2 : (0 : ℚ) < rBC.factor := lt_of_lt_of_le zero_lt_one rBC.one_le_factor
      have h3 : (0 : ℚ) < rBC.factor * (r - 1) := mul_pos h2 h1
      linarith
    exact (rBC.computableInPolyTime_mapInstance r hr).comp
      (rAB.computableInPolyTime_mapInstance _ hr')
  computableInPolyTime_recover r hr := by
    have hr' : (1 : ℚ) < 1 + rBC.factor * (r - 1) := by
      have h1 : (0 : ℚ) < r - 1 := sub_pos.mpr hr
      have h2 : (0 : ℚ) < rBC.factor := lt_of_lt_of_le zero_lt_one rBC.one_le_factor
      have h3 : (0 : ℚ) < rBC.factor * (r - 1) := mul_pos h2 h1
      linarith
    have hsource := ComputableInPolyTime.fst encI₁ encS₃
    have htarget := ComputableInPolyTime.snd encI₁ encS₃
    exact (rAB.computableInPolyTime_recover _ hr').comp
      (hsource.prod ((rBC.computableInPolyTime_recover r hr).comp
        (((rAB.computableInPolyTime_mapInstance _ hr').comp hsource).prod htarget)))
  factor := rAB.factor * rBC.factor
  one_le_factor := by
    nlinarith [rAB.one_le_factor, rBC.one_le_factor]
  feasible_recover r hr a c hc := by
    have hr' : (1 : ℚ) < 1 + rBC.factor * (r - 1) := by
      have h1 : (0 : ℚ) < r - 1 := sub_pos.mpr hr
      have h2 : (0 : ℚ) < rBC.factor := lt_of_lt_of_le zero_lt_one rBC.one_le_factor
      have h3 : (0 : ℚ) < rBC.factor * (r - 1) := mul_pos h2 h1
      linarith
    exact rAB.feasible_recover _ hr' a _ (rBC.feasible_recover r hr _ c hc)
  ratio_bound r hr a c hc := by
    have hr' : (1 : ℚ) < 1 + rBC.factor * (r - 1) := by
      have h1 : (0 : ℚ) < r - 1 := sub_pos.mpr hr
      have h2 : (0 : ℚ) < rBC.factor := lt_of_lt_of_le zero_lt_one rBC.one_le_factor
      have h3 : (0 : ℚ) < rBC.factor * (r - 1) := mul_pos h2 h1
      linarith
    have hB := rBC.ratio_bound r hr _ c hc
    have hB' : B.HasApproxRatio (((1 + rBC.factor * (r - 1) : ℚ) : ℝ))
        (rAB.mapInstance (1 + rBC.factor * (r - 1)) a)
        (rBC.recover r (rAB.mapInstance (1 + rBC.factor * (r - 1)) a, c)) := by
      simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_sub] using hB
    have hA := rAB.ratio_bound _ hr' a _ hB'
    have hcast :
        (1 : ℝ) + (rAB.factor : ℝ) * (((1 + rBC.factor * (r - 1) : ℚ) : ℝ) - 1) =
          1 + ((rAB.factor * rBC.factor : ℚ) : ℝ) * ((r : ℝ) - 1) := by
      push_cast
      ring
    rwa [hcast] at hA

/-- Explicit ratio transfer along an AP-reduction: a polynomial-time `r`-approximation for `B`
(`1 < r`) induces a polynomial-time `(1 + factor * (r - 1))`-approximation for `A`. -/
theorem ratio_transfer (red : APReduction A B) {r : ℚ} (hr : 1 < r)
    {solve : α₂ → β₂} (hpoly : ComputableInPolyTime solve encI₂ encS₂)
    (hgood : ∀ b, B.HasApproxRatio (r : ℝ) b (solve b)) :
    ∃ solveA : α₁ → β₁, ComputableInPolyTime solveA encI₁ encS₁ ∧
      ∀ a, A.HasApproxRatio (1 + (red.factor : ℝ) * ((r : ℝ) - 1)) a (solveA a) :=
  ⟨fun a => red.recover r (a, solve (red.mapInstance r a)),
    (red.computableInPolyTime_recover r hr).comp
      (ComputableInPolyTime.id'.prod (hpoly.comp (red.computableInPolyTime_mapInstance r hr))),
    fun a => red.ratio_bound r hr a _ (hgood (red.mapInstance r a))⟩

/-- **PTAS closure under AP-reduction**: if `A ≤_AP B` and `B ∈ PTAS`, then `A ∈ PTAS`. -/
theorem ptas (red : APReduction A B) (hB : B.PTAS) : A.PTAS := by
  rw [A.ptas_iff_hasApproxRatio]
  intro rA hrA
  have hfac_pos : (0 : ℝ) < (red.factor : ℝ) := by
    have : (1 : ℝ) ≤ (red.factor : ℝ) := by exact_mod_cast red.one_le_factor
    linarith
  have hgap : (0 : ℝ) < (rA - 1) / (red.factor : ℝ) := div_pos (sub_pos.mpr hrA) hfac_pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgap
  let rB : ℚ := 1 + 1 / ((m + 1 : ℕ) : ℚ)
  have hrB : (1 : ℚ) < rB := by
    have hpos : (0 : ℚ) < 1 / ((m + 1 : ℕ) : ℚ) := by positivity
    linarith
  have hrB_real : (1 : ℝ) < (rB : ℝ) := by exact_mod_cast hrB
  obtain ⟨solveB, hpolyB, hgoodB⟩ := (B.ptas_iff_hasApproxRatio.mp hB) (rB : ℝ) hrB_real
  obtain ⟨solveA, hpolyA, hgoodA⟩ := red.ratio_transfer hrB hpolyB hgoodB
  refine ⟨solveA, hpolyA, fun a => (hgoodA a).mono ?_⟩
  have hle : (red.factor : ℝ) * ((rB : ℝ) - 1) ≤ rA - 1 := by
    have hsub : (rB : ℝ) - 1 = 1 / ((m : ℝ) + 1) := by
      simp only [rB, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
      push_cast
      ring
    rw [hsub]
    have hmul := (lt_div_iff₀ hfac_pos).mp hm
    linarith
  linarith

/-- **APX closure under AP-reduction**: if `A ≤_AP B` and `B ∈ APX`, then `A ∈ APX`. -/
theorem apx (red : APReduction A B) (hB : B.APX) : A.APX := by
  obtain ⟨r₀, _, solveB, hpolyB, hgoodB⟩ := hB
  obtain ⟨n, hn⟩ := exists_nat_gt r₀
  let rB : ℚ := (n + 2 : ℕ)
  have hrB : (1 : ℚ) < rB := by
    simp only [rB]
    exact_mod_cast (show 1 < n + 2 by omega)
  have hr₀_le : r₀ ≤ (rB : ℝ) := by
    have hcast : (rB : ℝ) = (n : ℝ) + 2 := by
      simp only [rB]
      push_cast
      rfl
    linarith
  obtain ⟨solveA, hpolyA, hgoodA⟩ :=
    red.ratio_transfer hrB hpolyB (fun b => (hgoodB b).mono hr₀_le)
  have hone_le : (1 : ℝ) ≤ 1 + (red.factor : ℝ) * ((rB : ℝ) - 1) := by
    have hf : (0 : ℝ) ≤ (red.factor : ℝ) := by
      have : (1 : ℝ) ≤ (red.factor : ℝ) := by exact_mod_cast red.one_le_factor
      linarith
    have hr : (0 : ℝ) ≤ (rB : ℝ) - 1 := by
      have : (1 : ℝ) < (rB : ℝ) := by exact_mod_cast hrB
      linarith
    nlinarith
  exact ⟨1 + (red.factor : ℝ) * ((rB : ℝ) - 1), hone_le, solveA, hpolyA, hgoodA⟩

/-- If `A ≤_AP B` and `B ∈ PO`, then `A ∈ PTAS`. -/
theorem po_to_ptas (red : APReduction A B) (hB : B.PO) : A.PTAS :=
  red.ptas hB.toPTAS

end APReduction

/-- Every `LReduction` into any target whose source problem is a minimization problem induces an
`APReduction` with expansion factor `optimumFactor * errorFactor`. -/
def LReduction.toAPReduction_of_minimize {A : NPOptimizationProblem encI₁ encS₁}
    {B : NPOptimizationProblem encI₂ encS₂} (hgoalA : A.goal = .minimize)
    (L : LReduction A B) : APReduction A B where
  mapInstance _ := L.mapInstance
  recover _ := L.recover
  computableInPolyTime_mapInstance _ _ := L.computableInPolyTime_mapInstance
  computableInPolyTime_recover _ _ := L.computableInPolyTime_recover
  factor := (L.optimumFactor * L.errorFactor : ℕ)
  one_le_factor := by
    have hpos : 1 ≤ L.optimumFactor * L.errorFactor :=
      Nat.mul_pos L.optimumFactor_pos L.errorFactor_pos
    exact_mod_cast hpos
  feasible_recover _ _ a b h := L.feasible_recover a b h
  ratio_bound r hr a b hb := by
    have hfeasA := L.feasible_recover a b hb.1
    refine ⟨hfeasA, ?_⟩
    rw [hgoalA]
    have herr_nat := L.error_bound a b hb.1
    have hopt_nat := L.optimum_bound a
    have hleA := A.optimum_le_value hgoalA hfeasA
    rw [Nat.dist_eq_sub_of_le_right hleA] at herr_nat
    have hdistB : (Nat.dist (B.value (L.mapInstance a, b)) (B.optimum (L.mapInstance a)) : ℝ) ≤
        ((r : ℝ) - 1) * (B.optimum (L.mapInstance a) : ℝ) := by
      cases hgoalB : B.goal with
      | minimize =>
        have hleB := B.optimum_le_value hgoalB hb.1
        have hrat := hb.2
        rw [hgoalB] at hrat
        rw [Nat.dist_eq_sub_of_le_right hleB, Nat.cast_sub hleB]
        linarith
      | maximize =>
        have hleB := B.value_le_optimum hgoalB hb.1
        have hrat := hb.2
        rw [hgoalB] at hrat
        rw [Nat.dist_eq_sub_of_le hleB, Nat.cast_sub hleB]
        have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hdiff_nonneg : 0 ≤ (B.optimum (L.mapInstance a) : ℝ) -
            (B.value (L.mapInstance a, b) : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hleB)
        nlinarith
    have herr_real : (A.value (a, L.recover (a, b)) : ℝ) - (A.optimum a : ℝ) ≤
        (L.errorFactor : ℝ) *
          (Nat.dist (B.value (L.mapInstance a, b)) (B.optimum (L.mapInstance a)) : ℝ) := by
      rw [← Nat.cast_sub hleA]
      exact_mod_cast herr_nat
    have hopt_real : (B.optimum (L.mapInstance a) : ℝ) ≤
        (L.optimumFactor : ℝ) * (A.optimum a : ℝ) := by
      exact_mod_cast hopt_nat
    have hfac_cast : (((L.optimumFactor * L.errorFactor : ℕ) : ℚ) : ℝ) =
        (L.optimumFactor : ℝ) * (L.errorFactor : ℝ) := by
      push_cast; rfl
    rw [hfac_cast]
    have herr_nonneg : (0 : ℝ) ≤ (L.errorFactor : ℝ) := Nat.cast_nonneg _
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      linarith
    have hstep1 :
        (L.errorFactor : ℝ) *
            (Nat.dist (B.value (L.mapInstance a, b)) (B.optimum (L.mapInstance a)) : ℝ) ≤
          (L.errorFactor : ℝ) * (((r : ℝ) - 1) * (B.optimum (L.mapInstance a) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdistB herr_nonneg
    have hstep2 :
        (L.errorFactor : ℝ) * (((r : ℝ) - 1) * (B.optimum (L.mapInstance a) : ℝ)) ≤
          (L.errorFactor : ℝ) *
            (((r : ℝ) - 1) * ((L.optimumFactor : ℝ) * (A.optimum a : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hopt_real hr_nonneg) herr_nonneg
    linarith

/-- A **strict reduction** between NP optimization problems preserves every performance ratio
`r ≥ 1` identically, independent of the accuracy parameter. -/
structure StrictReduction
    (A : NPOptimizationProblem encI₁ encS₁) (B : NPOptimizationProblem encI₂ encS₂) where
  /-- Polynomial-time instance map. -/
  mapInstance : α₁ → α₂
  /-- Polynomial-time solution recovery map. -/
  recover : α₁ × β₂ → β₁
  computableInPolyTime_mapInstance : ComputableInPolyTime mapInstance encI₁ encI₂
  computableInPolyTime_recover : ComputableInPolyTime recover (encPair encI₁ encS₂) encS₁
  feasible_recover : ∀ a b, B.Feasible (mapInstance a) b → A.Feasible a (recover (a, b))
  ratio_preserve : ∀ r : ℝ, 1 ≤ r → ∀ a b,
    B.HasApproxRatio r (mapInstance a) b → A.HasApproxRatio r a (recover (a, b))

namespace StrictReduction

variable {A : NPOptimizationProblem encI₁ encS₁} {B : NPOptimizationProblem encI₂ encS₂}
  {C : NPOptimizationProblem encI₃ encS₃}

def refl (A : NPOptimizationProblem encI₁ encS₁) : StrictReduction A A where
  mapInstance := id
  recover := Prod.snd
  computableInPolyTime_mapInstance := ComputableInPolyTime.id'
  computableInPolyTime_recover := ComputableInPolyTime.snd _ _
  feasible_recover _ _ h := h
  ratio_preserve _ _ _ _ h := h

def trans (r : StrictReduction A B) (s : StrictReduction B C) : StrictReduction A C where
  mapInstance := s.mapInstance ∘ r.mapInstance
  recover p := r.recover (p.1, s.recover (r.mapInstance p.1, p.2))
  computableInPolyTime_mapInstance :=
    s.computableInPolyTime_mapInstance.comp r.computableInPolyTime_mapInstance
  computableInPolyTime_recover := by
    have hsource := ComputableInPolyTime.fst encI₁ encS₃
    have htarget := ComputableInPolyTime.snd encI₁ encS₃
    exact r.computableInPolyTime_recover.comp (hsource.prod
      (s.computableInPolyTime_recover.comp
        ((r.computableInPolyTime_mapInstance.comp hsource).prod htarget)))
  feasible_recover a c hc := r.feasible_recover a _ (s.feasible_recover (r.mapInstance a) c hc)
  ratio_preserve t ht a c hc :=
    r.ratio_preserve t ht a _ (s.ratio_preserve t ht (r.mapInstance a) c hc)

/-- Every strict reduction induces an `APReduction` with expansion factor `1`. -/
def toAPReduction (r : StrictReduction A B) : APReduction A B where
  mapInstance _ := r.mapInstance
  recover _ := r.recover
  computableInPolyTime_mapInstance _ _ := r.computableInPolyTime_mapInstance
  computableInPolyTime_recover _ _ := r.computableInPolyTime_recover
  factor := 1
  one_le_factor := le_rfl
  feasible_recover _ _ := r.feasible_recover
  ratio_bound t ht a b hb := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.le
    have heq : (1 : ℝ) + ((1 : ℚ) : ℝ) * ((t : ℝ) - 1) = (t : ℝ) := by push_cast; ring
    rw [heq]
    exact r.ratio_preserve (t : ℝ) ht1 a b hb

/-- Strict reductions preserve `PO`. -/
theorem po (r : StrictReduction A B) (hB : B.PO) : A.PO := by
  obtain ⟨solve, hpoly, hgood⟩ := hB
  exact ⟨fun a => r.recover (a, solve (r.mapInstance a)),
    r.computableInPolyTime_recover.comp
      (ComputableInPolyTime.id'.prod (hpoly.comp r.computableInPolyTime_mapInstance)),
    fun a => r.ratio_preserve 1 le_rfl a _ (hgood (r.mapInstance a))⟩

/-- Strict reductions preserve `FPTAS`. -/
theorem fptas (r : StrictReduction A B) (hB : B.FPTAS) : A.FPTAS := by
  obtain ⟨solve, hpoly, hgood⟩ := hB
  have hpair : ComputableInPolyTime (fun p : ℕ × α₁ => (p.1 + 1, r.mapInstance p.2))
      (encPair encUnary encI₁) (encPair encUnary encI₂) := by
    have hf := ComputableInPolyTime.fst encUnary encI₁
    have hs := ComputableInPolyTime.snd encUnary encI₁
    exact (ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)).prod
      (r.computableInPolyTime_mapInstance.comp hs)
  refine ⟨fun p => r.recover (p.2, solve (p.1 + 1, r.mapInstance p.2)), ?_, fun k hk a => ?_⟩
  · exact r.computableInPolyTime_recover.comp
      ((ComputableInPolyTime.snd encUnary encI₁).prod (hpoly.comp hpair))
  · have hBapprox := hgood (k + 1) (Nat.succ_pos k) (r.mapInstance a)
    have hBratio := B.hasApproxRatio_of_isApproximate_succ hk hBapprox
    have hr1 : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith
    exact A.isApproximate_of_hasApproxRatio hk (r.ratio_preserve _ hr1 a _ hBratio)

theorem ptas (r : StrictReduction A B) (hB : B.PTAS) : A.PTAS := r.toAPReduction.ptas hB

theorem apx (r : StrictReduction A B) (hB : B.APX) : A.APX := r.toAPReduction.apx hB

end StrictReduction

/-- Mutual AP-reducibility (`APEquiv A B`). -/
@[expose] def APEquiv
    (A : NPOptimizationProblem encI₁ encS₁) (B : NPOptimizationProblem encI₂ encS₂) : Prop :=
  Nonempty (APReduction A B) ∧ Nonempty (APReduction B A)

namespace APEquiv

variable {A : NPOptimizationProblem encI₁ encS₁} {B : NPOptimizationProblem encI₂ encS₂}
  {C : NPOptimizationProblem encI₃ encS₃}

theorem refl (A : NPOptimizationProblem encI₁ encS₁) : APEquiv A A :=
  ⟨⟨APReduction.refl A⟩, ⟨APReduction.refl A⟩⟩

theorem symm (h : APEquiv A B) : APEquiv B A := ⟨h.2, h.1⟩

theorem trans (h1 : APEquiv A B) (h2 : APEquiv B C) : APEquiv A C :=
  ⟨let ⟨r1⟩ := h1.1; let ⟨r2⟩ := h2.1; ⟨r1.trans r2⟩,
   let ⟨s1⟩ := h2.2; let ⟨s2⟩ := h1.2; ⟨s1.trans s2⟩⟩

theorem ptas_iff (h : APEquiv A B) : A.PTAS ↔ B.PTAS :=
  ⟨let ⟨s⟩ := h.2; s.ptas, let ⟨r⟩ := h.1; r.ptas⟩

theorem apx_iff (h : APEquiv A B) : A.APX ↔ B.APX :=
  ⟨let ⟨s⟩ := h.2; s.apx, let ⟨r⟩ := h.1; r.apx⟩

end APEquiv

/-- An optimization problem `B` is **APX-hard** (under AP-reductions) if every problem in `APX`
AP-reduces to `B`. -/
@[expose] def IsAPXHard (B : NPOptimizationProblem encI₂ encS₂) : Prop :=
  ∀ {α₁ β₁ : Type} {encI₁ : α₁ ↪ List Bool} {encS₁ : β₁ ↪ List Bool}
    (A : NPOptimizationProblem encI₁ encS₁), A.APX → Nonempty (APReduction A B)

/-- An optimization problem `B` is **APX-complete** if `B ∈ APX` and `B` is APX-hard. -/
@[expose] def IsAPXComplete (B : NPOptimizationProblem encI₂ encS₂) : Prop :=
  B.APX ∧ IsAPXHard B

/-- APX-hardness is upward-closed under AP-reductions. -/
theorem IsAPXHard.of_apReduction {A : NPOptimizationProblem encI₁ encS₁}
    {B : NPOptimizationProblem encI₂ encS₂} (hA : IsAPXHard A) (red : APReduction A B) :
    IsAPXHard B := fun C hC =>
  let ⟨rCA⟩ := hA C hC
  ⟨rCA.trans red⟩

/-- If an APX-hard problem admits a `PTAS`, then every problem in `APX` admits a `PTAS`. -/
theorem IsAPXHard.apx_subset_ptas {B : NPOptimizationProblem encI₂ encS₂}
    (hB : IsAPXHard B) (hptas : B.PTAS) :
    ∀ {α₁ β₁ : Type} {encI₁ : α₁ ↪ List Bool} {encS₁ : β₁ ↪ List Bool}
      (A : NPOptimizationProblem encI₁ encS₁), A.APX → A.PTAS := fun A hA =>
  let ⟨rAB⟩ := hB A hA
  rAB.ptas hptas

/-! ### Concrete non-vacuity constructions for optimization problems and AP-reductions -/

/-- Scaling the objective of an `NPOptimizationProblem` by a positive natural constant `c > 0`. -/
def NPOptimizationProblem.scale {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    (problem : NPOptimizationProblem encI encS) (c : ℕ) : NPOptimizationProblem encI encS where
  Feasible := problem.Feasible
  exists_feasible := problem.exists_feasible
  feasible_mem_P := problem.feasible_mem_P
  solution_length_bound := problem.solution_length_bound
  value p := c * problem.value p
  computableInPolyTime_value :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const c).prod problem.computableInPolyTime_value)
  goal := problem.goal

theorem NPOptimizationProblem.optimum_scale {α β : Type} {encI : α ↪ List Bool}
    {encS : β ↪ List Bool} (problem : NPOptimizationProblem encI encS) (c : ℕ) (a : α) :
    (problem.scale c).optimum a = c * problem.optimum a := by
  obtain ⟨bopt, hbopt, hvalopt⟩ := problem.exists_optimum a
  obtain ⟨bsopt, hbsopt, hsvalopt⟩ := (problem.scale c).exists_optimum a
  cases hgoal : problem.goal with
  | minimize =>
    have h1 : (problem.scale c).optimum a ≤ c * problem.optimum a := by
      rw [← hvalopt]
      exact (problem.scale c).optimum_le_value hgoal hbopt
    have h2 : c * problem.optimum a ≤ (problem.scale c).optimum a := by
      rw [← hsvalopt]
      exact Nat.mul_le_mul_left c (problem.optimum_le_value hgoal hbsopt)
    exact le_antisymm h1 h2
  | maximize =>
    have h1 : c * problem.optimum a ≤ (problem.scale c).optimum a := by
      rw [← hvalopt]
      exact (problem.scale c).value_le_optimum hgoal hbopt
    have h2 : (problem.scale c).optimum a ≤ c * problem.optimum a := by
      rw [← hsvalopt]
      exact Nat.mul_le_mul_left c (problem.value_le_optimum hgoal hbsopt)
    exact le_antisymm h2 h1

/-- Scaling by `c > 0` yields a `StrictReduction` from `problem` to `problem.scale c`. -/
def NPOptimizationProblem.strictReduction_scale {α β : Type} {encI : α ↪ List Bool}
    {encS : β ↪ List Bool} (problem : NPOptimizationProblem encI encS) {c : ℕ} (hc : 0 < c) :
    StrictReduction problem (problem.scale c) where
  mapInstance := id
  recover := Prod.snd
  computableInPolyTime_mapInstance := ComputableInPolyTime.id'
  computableInPolyTime_recover := ComputableInPolyTime.snd _ _
  feasible_recover _ _ h := h
  ratio_preserve r _ a b hb := by
    have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    refine ⟨hb.1, ?_⟩
    cases hgoal : problem.goal with
    | minimize =>
      have hrat := hb.2
      change (match problem.goal with
        | .minimize => ((c * problem.value (a, b) : ℕ) : ℝ) ≤ r * ((problem.scale c).optimum a : ℝ)
        | .maximize => ((problem.scale c).optimum a : ℝ) ≤ r * ((c * problem.value (a, b) : ℕ) : ℝ))
        at hrat
      rw [hgoal, problem.optimum_scale c a] at hrat
      dsimp only at hrat ⊢
      push_cast at hrat
      nlinarith
    | maximize =>
      have hrat := hb.2
      change (match problem.goal with
        | .minimize => ((c * problem.value (a, b) : ℕ) : ℝ) ≤ r * ((problem.scale c).optimum a : ℝ)
        | .maximize => ((problem.scale c).optimum a : ℝ) ≤ r * ((c * problem.value (a, b) : ℕ) : ℝ))
        at hrat
      rw [hgoal, problem.optimum_scale c a] at hrat
      dsimp only at hrat ⊢
      push_cast at hrat
      nlinarith

/-- Reverse `StrictReduction` from `problem.scale c` back to `problem`. -/
def NPOptimizationProblem.strictReduction_scale_symm {α β : Type} {encI : α ↪ List Bool}
    {encS : β ↪ List Bool} (problem : NPOptimizationProblem encI encS) (c : ℕ) :
    StrictReduction (problem.scale c) problem where
  mapInstance := id
  recover := Prod.snd
  computableInPolyTime_mapInstance := ComputableInPolyTime.id'
  computableInPolyTime_recover := ComputableInPolyTime.snd _ _
  feasible_recover _ _ h := h
  ratio_preserve r _ a b hb := by
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    refine ⟨hb.1, ?_⟩
    cases hgoal : problem.goal with
    | minimize =>
      have hrat := hb.2
      rw [hgoal] at hrat
      dsimp only [id_eq] at hrat
      change (match problem.goal with
        | .minimize => ((c * problem.value (a, b) : ℕ) : ℝ) ≤ r * ((problem.scale c).optimum a : ℝ)
        | .maximize => ((problem.scale c).optimum a : ℝ) ≤ r * ((c * problem.value (a, b) : ℕ) : ℝ))
      rw [hgoal, problem.optimum_scale c a]
      dsimp only
      push_cast
      nlinarith
    | maximize =>
      have hrat := hb.2
      rw [hgoal] at hrat
      dsimp only [id_eq] at hrat
      change (match problem.goal with
        | .minimize => ((c * problem.value (a, b) : ℕ) : ℝ) ≤ r * ((problem.scale c).optimum a : ℝ)
        | .maximize => ((problem.scale c).optimum a : ℝ) ≤ r * ((c * problem.value (a, b) : ℕ) : ℝ))
      rw [hgoal, problem.optimum_scale c a]
      dsimp only
      push_cast
      nlinarith

/-- Any optimization problem is AP-equivalent to its positive constant scaling `problem.scale c`. -/
theorem NPOptimizationProblem.apEquiv_scale {α β : Type} {encI : α ↪ List Bool}
    {encS : β ↪ List Bool} (problem : NPOptimizationProblem encI encS) {c : ℕ} (hc : 0 < c) :
    APEquiv problem (problem.scale c) :=
  ⟨⟨(problem.strictReduction_scale hc).toAPReduction⟩,
   ⟨(problem.strictReduction_scale_symm c).toAPReduction⟩⟩

/-- Concrete unary-bias Boolean maximization problem (`PO` witness): given weights `ws : List ℕ`,
choose a bit assignment `bs : List Bool` of length `ws.length` maximizing the total selected
weight `∑_{i : bs[i] = true} ws[i]`. -/
def unaryWeightMaxProblem : NPOptimizationProblem (encList encNat) encBits where
  Feasible ws bs := bs.length = ws.length
  exists_feasible ws := ⟨List.replicate ws.length true, List.length_replicate⟩
  feasible_mem_P := by
    let check : List ℕ × List Bool → Bool := fun p => decide (p.2.length = p.1.length)
    refine mem_P.mpr ⟨check, ?_, fun p => by simp [check]⟩
    have hws := (ComputableInPolyTime.length_list encNat).comp
      (ComputableInPolyTime.fst (encList encNat) encBits)
    have hbs := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.snd (encList encNat) encBits)
    exact ComputableInPolyTime.unary_eq' hbs hws
  solution_length_bound := ⟨Polynomial.X, fun ws bs hlen => by
    rw [Polynomial.eval_X]
    have hbits : (encBits bs).length = bs.length := by simp [encBits]
    have hlist_len : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := fun l => by
      rw [length_encList]
      induction l with
      | nil => simp
      | cons w l' ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    rw [hbits, hlen]
    exact hlist_len ws⟩
  value p := ((p.1.zip p.2).map fun q => if q.2 then q.1 else 0).sum
  computableInPolyTime_value := by
    have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.zip p.2)
        (encPair (encList encNat) encBits) (encList (encPair encNat encBool)) :=
      (ComputableInPolyTime.zip encNat encBool).comp
        ((ComputableInPolyTime.fst (encList encNat) encBits).prod
          (ComputableInPolyTime.bitsToList.comp
            (ComputableInPolyTime.snd (encList encNat) encBits)))
    have hsel : ComputableInPolyTime (fun q : ℕ × Bool => if q.2 then q.1 else 0)
        (encPair encNat encBool) encNat :=
      (ComputableInPolyTime.snd encNat encBool).ite
        (ComputableInPolyTime.fst encNat encBool) (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hsel).comp hzip)
  goal := .maximize

/-- Selecting all `true` solves `unaryWeightMaxProblem` exactly in polynomial time (`PO`). -/
theorem unaryWeightMaxProblem_po : unaryWeightMaxProblem.PO := by
  let solve : List ℕ → List Bool := fun ws => List.replicate ws.length true
  have hpoly : ComputableInPolyTime solve (encList encNat) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.length_list encNat)
  refine ⟨solve, hpoly, fun ws => ?_⟩
  rw [unaryWeightMaxProblem.hasApproxRatio_one_iff]
  have hfeas : unaryWeightMaxProblem.Feasible ws (solve ws) := List.length_replicate
  have hval_le : ∀ (l : List ℕ) (bs : List Bool),
      ((l.zip bs).map fun q => if q.2 then q.1 else 0).sum ≤ l.sum := fun l => by
    induction l with
    | nil => intro bs; simp
    | cons w l' ih =>
      intro bs
      cases bs with
      | nil => simp
      | cons b bs' =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        have htail := ih bs'
        cases b <;> simp <;> omega
  have hval_all : ∀ l : List ℕ,
      ((l.zip (solve l)).map fun q => if q.2 then q.1 else 0).sum = l.sum := fun l => by
    induction l with
    | nil => simp [solve]
    | cons w l' ih =>
      simpa [solve, List.replicate_succ] using ih
  refine ⟨hfeas, le_antisymm (unaryWeightMaxProblem.value_le_optimum rfl hfeas) ?_⟩
  obtain ⟨bopt, hbopt, hopt⟩ := unaryWeightMaxProblem.exists_optimum ws
  rw [← hopt]
  change ((ws.zip bopt).map fun q => if q.2 then q.1 else 0).sum ≤
    ((ws.zip (solve ws)).map fun q => if q.2 then q.1 else 0).sum
  rw [hval_all ws]
  exact hval_le ws bopt

/-- Non-vacuity witness: `unaryWeightMaxProblem` belongs to `PO`, `FPTAS`, `PTAS`, and `APX`,
and admits an explicit AP-equivalence with its doubled scaling. -/
theorem unaryWeightMaxProblem_apx_and_scale_equiv :
    unaryWeightMaxProblem.APX ∧
      APEquiv unaryWeightMaxProblem (unaryWeightMaxProblem.scale 2) :=
  ⟨unaryWeightMaxProblem_po.toAPX, unaryWeightMaxProblem.apEquiv_scale Nat.two_pos⟩

end APReductions

end Cslib.Complexity
