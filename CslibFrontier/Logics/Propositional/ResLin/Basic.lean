/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Resolution (`Res(⊕)`), Affine DAGs, Lifted CNFs, and Parity Decision Trees

This module defines the foundational proof-complexity and Boolean-lifting objects over `𝔽₂`:

- **Bit–`ZMod 2` conversions and affine spaces** (`affineEquations`, `affineCodim`,
  `affineHyperplane`, `blockCylinder`, `restrictBlocks`, `restrictOutside`,
  `combineBlocks`).
- **Linear clauses, `Res(⊕)` refutations, and affine semantic DAGs** (`LinearLiteral`,
  `LinearClause`, `ResLinRefutation`, `AffineDAG`, `AffineDAG.size`, `AffineDAG.depth`, and the
  soundness simulation `ResLinRefutation.toAffineDAG`).
- **Blockwise gadget lifting of CNFs and distributions** (`liftMap`, `liftPartial`,
  `IsExtendable`, `restrictAffine`, `liftCNF`, `preimageFiber`, `liftedDist`, `condProb`,
  `uniformProb`).
- **Parity decision trees** (`ParityDecisionTree`, `ParityDecisionTree.depth`,
  `ParityDecisionTree.eval`, `ParityDecisionTree.pathAffine`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResLin

open Finset
open scoped Matrix

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. `Bool` / `ZMod 2` Conversions and Affine Spaces over `ZMod 2` -/

section BoolZMod2

/-- Convert a Boolean value to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide

@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Canonical equivalence between `Bool` and `ZMod 2`. -/
@[expose] def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun := zmod2ToBool
  left_inv := zmod2ToBool_boolToZMod2
  right_inv := boolToZMod2_zmod2ToBool

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = (zmod2ToBool x ^^ zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem zmod2ToBool_mul (x y : ZMod 2) :
    zmod2ToBool (x * y) = (zmod2ToBool x && zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

theorem boolToZMod2_not (a : Bool) : boolToZMod2 (!a) = 1 - boolToZMod2 a := by
  cases a <;> rfl

theorem zmod2ToBool_one_sub (x : ZMod 2) : zmod2ToBool (1 - x) = !zmod2ToBool x := by
  fin_cases x <;> rfl

/-- Lift a Boolean assignment `ι → Bool` to a `ZMod 2` vector `ι → ZMod 2`. -/
@[expose] def vecOfBool {ι : Type*} (x : ι → Bool) : ι → ZMod 2 :=
  fun i ↦ boolToZMod2 (x i)

/-- Convert a `ZMod 2` vector `ι → ZMod 2` to a Boolean assignment `ι → Bool`. -/
@[expose] def boolOfVec {ι : Type*} (x : ι → ZMod 2) : ι → Bool :=
  fun i ↦ zmod2ToBool (x i)

@[simp] theorem vecOfBool_apply {ι : Type*} (x : ι → Bool) (i : ι) :
    vecOfBool x i = boolToZMod2 (x i) := rfl

@[simp] theorem boolOfVec_apply {ι : Type*} (x : ι → ZMod 2) (i : ι) :
    boolOfVec x i = zmod2ToBool (x i) := rfl

@[simp] theorem boolOfVec_vecOfBool {ι : Type*} (x : ι → Bool) :
    boolOfVec (vecOfBool x) = x := by
  ext i; simp

@[simp] theorem vecOfBool_boolOfVec {ι : Type*} (x : ι → ZMod 2) :
    vecOfBool (boolOfVec x) = x := by
  ext i; simp

/-- Equivalence `(ι → Bool) ≃ (ι → ZMod 2)` induced coordinatewise by `boolEquivZMod2`. -/
@[expose] def piBoolEquivPiZMod2 (ι : Type*) : (ι → Bool) ≃ (ι → ZMod 2) where
  toFun := vecOfBool
  invFun := boolOfVec
  left_inv := boolOfVec_vecOfBool
  right_inv := vecOfBool_boolOfVec

@[simp] theorem piBoolEquivPiZMod2_apply {ι : Type*} (x : ι → Bool) :
    piBoolEquivPiZMod2 ι x = vecOfBool x := rfl

@[simp] theorem piBoolEquivPiZMod2_symm_apply {ι : Type*} (x : ι → ZMod 2) :
    (piBoolEquivPiZMod2 ι).symm x = boolOfVec x := rfl

/-- Linear functional `x ↦ ℓ ⬝ᵥ x` on `ι → ZMod 2`. -/
@[expose] def dotLinearMap {ι : Type*} [Fintype ι] (ℓ : ι → ZMod 2) :
    (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ℓ ⬝ᵥ x
  map_add' x y := dotProduct_add ℓ x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp] theorem dotLinearMap_apply {ι : Type*} [Fintype ι] (ℓ x : ι → ZMod 2) :
    dotLinearMap ℓ x = ℓ ⬝ᵥ x := rfl

/-- The linear equivalence between `ι → ZMod 2` and its dual `(ι → ZMod 2) →ₗ[ZMod 2] ZMod 2`
given by the standard dot product. -/
noncomputable def dotDualEquiv (ι : Type*) [Fintype ι] :
    (ι → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → ZMod 2) :=
  LinearEquiv.ofBijective
    { toFun := dotLinearMap
      map_add' := fun u v ↦ by ext x; simp
      map_smul' := fun c u ↦ by ext x; simp }
    ⟨fun u v huv ↦ by
      classical
      ext i
      have h := LinearMap.congr_fun huv (Pi.single i (1 : ZMod 2))
      simpa [dotProduct_single] using h,
     fun f ↦ by
      classical
      refine ⟨fun i ↦ f (Pi.single i 1), ?_⟩
      apply LinearMap.ext
      intro x
      have hx : x = ∑ i : ι, x i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      simp [dotProduct, map_sum, mul_comm]⟩

theorem dotDualEquiv_apply {ι : Type*} [Fintype ι] (w u : ι → ZMod 2) :
    dotDualEquiv ι w u = w ⬝ᵥ u := by
  rw [dotDualEquiv]; rfl

/-- The affine hyperplane `{x: ι → ZMod 2 | ℓ ⬝ᵥ x = b}`. -/
def affineHyperplane {ι : Type*} [Fintype ι] (ℓ : ι → ZMod 2) (b : ZMod 2) :
    AffineSubspace (ZMod 2) (ι → ZMod 2) where
  carrier := {x | ℓ ⬝ᵥ x = b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change ℓ ⬝ᵥ (c • (p₁ - p₂) + p₃) = b
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub]
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
    rw [hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

@[simp] theorem mem_affineHyperplane {ι : Type*} [Fintype ι]
    {ℓ : ι → ZMod 2} {b : ZMod 2} {x : ι → ZMod 2} :
    x ∈ affineHyperplane ℓ b ↔ ℓ ⬝ᵥ x = b := Iff.rfl

/-- The orthogonal complement of a subspace `U ≤ (ι → ZMod 2)` with respect to the standard
dot product. -/
def dotOrth {ι : Type*} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {w | ∀ u ∈ U, w ⬝ᵥ u = 0}
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by rw [add_dotProduct, hw₁ u hu, hw₂ u hu, add_zero]
  zero_mem' u _ := zero_dotProduct u
  smul_mem' c {w} hw u hu := by rw [smul_dotProduct, hw u hu, smul_zero]

@[simp] theorem mem_dotOrth {ι : Type*} [Fintype ι]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {w : ι → ZMod 2} :
    w ∈ dotOrth U ↔ ∀ u ∈ U, w ⬝ᵥ u = 0 := Iff.rfl

theorem dotOrth_antitone {ι : Type*} [Fintype ι]
    {U V : Submodule (ZMod 2) (ι → ZMod 2)} (h : U ≤ V) :
    dotOrth V ≤ dotOrth U :=
  fun _ hw u hu ↦ hw u (h hu)

theorem finrank_add_finrank_dotOrth {ι : Type*} [Fintype ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (dotOrth U) = Fintype.card ι := by
  have heq : dotOrth U = U.dualAnnihilator.comap (dotDualEquiv ι).toLinearMap := by
    ext w
    simp [Submodule.mem_dualAnnihilator, dotDualEquiv_apply]
  have hdim : Module.finrank (ZMod 2) (dotOrth U) = Module.finrank (ZMod 2) U.dualAnnihilator := by
    rw [heq]
    exact LinearEquiv.finrank_eq
      ((dotDualEquiv ι).submoduleMap (U.dualAnnihilator.comap (dotDualEquiv ι).toLinearMap) |>.trans
        (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by
          rw [LinearEquiv.range]; exact le_top))))
  rw [hdim]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  simpa [Module.finrank_pi] using h

theorem dotOrth_dotOrth {ι : Type*} [Fintype ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    dotOrth (dotOrth U) = U := by
  have hle : U ≤ dotOrth (dotOrth U) := fun u hu w hw ↦ by
    rw [dotProduct_comm]; exact hw u hu
  have hdim : Module.finrank (ZMod 2) (dotOrth (dotOrth U)) = Module.finrank (ZMod 2) U := by
    have h1 := finrank_add_finrank_dotOrth U
    have h2 := finrank_add_finrank_dotOrth (dotOrth U)
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

theorem dotOrth_sup {ι : Type*} [Fintype ι]
    (U V : Submodule (ZMod 2) (ι → ZMod 2)) :
    dotOrth (U ⊔ V) = dotOrth U ⊓ dotOrth V := by
  ext w
  simp only [mem_dotOrth, Submodule.mem_inf]
  constructor
  · intro hw
    exact ⟨fun u hu ↦ hw u (Submodule.mem_sup_left hu),
      fun v hv ↦ hw v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hu, hv⟩ x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [dotProduct_add, hu a ha, hv b hb, add_zero]

theorem dotOrth_inf {ι : Type*} [Fintype ι]
    (U V : Submodule (ZMod 2) (ι → ZMod 2)) :
    dotOrth (U ⊓ V) = dotOrth U ⊔ dotOrth V := by
  have h := dotOrth_sup (dotOrth U) (dotOrth V)
  rw [dotOrth_dotOrth, dotOrth_dotOrth] at h
  rw [← h, dotOrth_dotOrth]

/-- The subspace of defining linear equations of an affine subspace `A ⊆ (ι → ZMod 2)`:
the orthogonal complement of `A.direction`. -/
def affineEquations {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  dotOrth A.direction

theorem affineEquations_eq_dotOrth {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    affineEquations A = dotOrth A.direction := by
  rw [affineEquations]

/-- The codimension of an affine subspace `A ⊆ (ι → ZMod 2)`: the dimension of its defining
equations subspace `affineEquations A`. -/
noncomputable def affineCodim {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (affineEquations A)

theorem affineCodim_eq_finrank {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    affineCodim A = Module.finrank (ZMod 2) (affineEquations A) := by
  rw [affineCodim]

theorem affineEquations_antitone {ι : Type*} [Fintype ι]
    {A B : AffineSubspace (ZMod 2) (ι → ZMod 2)} (h : B ≤ A) :
    affineEquations A ≤ affineEquations B :=
  dotOrth_antitone (AffineSubspace.direction_le h)

theorem affineCodim_antitone {ι : Type*} [Fintype ι]
    {A B : AffineSubspace (ZMod 2) (ι → ZMod 2)} (h : B ≤ A) :
    affineCodim A ≤ affineCodim B :=
  Submodule.finrank_mono (affineEquations_antitone h)

theorem affineCodim_add_finrank_direction {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    affineCodim A + Module.finrank (ZMod 2) A.direction = Fintype.card ι := by
  rw [add_comm]
  exact finrank_add_finrank_dotOrth A.direction

@[simp] theorem affineEquations_top {ι : Type*} [Fintype ι] :
    affineEquations (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)) = ⊥ := by
  ext w
  simp only [affineEquations, mem_dotOrth, AffineSubspace.direction_top,
    Submodule.mem_top, forall_const, Submodule.mem_bot]
  constructor
  · intro hw
    ext i
    classical
    simpa [dotProduct_single] using hw (Pi.single i 1)
  · rintro rfl u
    exact zero_dotProduct u

@[simp] theorem affineCodim_top {ι : Type*} [Fintype ι] :
    affineCodim (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)) = 0 := by
  simp [affineCodim]

theorem mem_affine_iff_dotProduct_eq {ι : Type*} [Fintype ι]
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} {x₀ x : ι → ZMod 2} (hx₀ : x₀ ∈ A) :
    x ∈ A ↔ ∀ w ∈ affineEquations A, w ⬝ᵥ x = w ⬝ᵥ x₀ := by
  have hmk : A = AffineSubspace.mk' x₀ A.direction := (AffineSubspace.mk'_eq hx₀).symm
  conv_lhs => rw [hmk]
  rw [AffineSubspace.mem_mk', vsub_eq_sub, ← dotOrth_dotOrth A.direction, mem_dotOrth]
  constructor
  · intro h w hw
    have h0 := h w hw
    rw [dotProduct_comm, dotProduct_sub] at h0
    exact sub_eq_zero.mp h0
  · intro h w hw
    rw [dotProduct_comm, dotProduct_sub, h w hw, sub_self]

theorem affineEquations_inf {ι : Type*} [Fintype ι]
    {A B : AffineSubspace (ZMod 2) (ι → ZMod 2)}
    (hne : ((A ⊓ B : AffineSubspace _ _) : Set (ι → ZMod 2)).Nonempty) :
    affineEquations (A ⊓ B) = affineEquations A ⊔ affineEquations B := by
  obtain ⟨x₀, hxA, hxB⟩ := hne
  have hdir : (A ⊓ B).direction = A.direction ⊓ B.direction := by
    ext v
    have hA := AffineSubspace.mk'_eq hxA
    have hB := AffineSubspace.mk'_eq hxB
    have hAB := AffineSubspace.mk'_eq (s := A ⊓ B) ⟨hxA, hxB⟩
    simp only [Submodule.mem_inf]
    constructor
    · intro hv
      have hmem : v + x₀ ∈ A ⊓ B := by
        rw [← hAB]; exact AffineSubspace.vadd_mem_mk' x₀ hv
      exact ⟨by
        have h := hmem.1
        rw [SetLike.mem_coe, ← hA, AffineSubspace.mem_mk'] at h
        simpa using h,
        by
        have h := hmem.2
        rw [SetLike.mem_coe, ← hB, AffineSubspace.mem_mk'] at h
        simpa using h⟩
    · rintro ⟨hvA, hvB⟩
      have hmemA : v + x₀ ∈ A := by rw [← hA]; exact AffineSubspace.vadd_mem_mk' x₀ hvA
      have hmemB : v + x₀ ∈ B := by rw [← hB]; exact AffineSubspace.vadd_mem_mk' x₀ hvB
      have hmem : v + x₀ ∈ A ⊓ B := ⟨hmemA, hmemB⟩
      rw [← hAB, AffineSubspace.mem_mk'] at hmem
      simpa using hmem
  rw [affineEquations, hdir, dotOrth_inf]
  rfl

theorem affineEquations_affineHyperplane {ι : Type*} [Fintype ι]
    (ℓ : ι → ZMod 2) (b : ZMod 2) (hne : (affineHyperplane ℓ b : Set (ι → ZMod 2)).Nonempty) :
    affineEquations (affineHyperplane ℓ b) = Submodule.span (ZMod 2) {ℓ} := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hdir : (affineHyperplane ℓ b).direction = dotOrth (Submodule.span (ZMod 2) {ℓ}) := by
    ext v
    rw [mem_dotOrth]
    constructor
    · intro hv w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      have hv' : v + x₀ ∈ affineHyperplane ℓ b := by
        rw [← AffineSubspace.mk'_eq hx₀]
        exact AffineSubspace.vadd_mem_mk' x₀ hv
      simp only [mem_affineHyperplane] at hx₀ hv'
      rw [dotProduct_add] at hv'
      have h0 : ℓ ⬝ᵥ v = 0 := by
        rw [hx₀] at hv'
        exact add_right_cancel (hv'.trans (zero_add b).symm)
      rw [dotProduct_comm, smul_dotProduct, h0, smul_zero]
    · intro hv
      have h0 : ℓ ⬝ᵥ v = 0 := by
        rw [dotProduct_comm]
        exact hv ℓ (Submodule.subset_span (Set.mem_singleton ℓ))
      have hv' : v + x₀ ∈ affineHyperplane ℓ b := by
        simp only [mem_affineHyperplane] at hx₀ ⊢
        rw [dotProduct_add, h0, hx₀, zero_add]
      have hmk := AffineSubspace.mk'_eq hx₀
      rw [← hmk, AffineSubspace.mem_mk'] at hv'
      simpa using hv'
  rw [affineEquations, hdir, dotOrth_dotOrth]

theorem affineHyperplane_inter_nonempty_of_notMem {ι : Type*} [Fintype ι]
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} (hne : (A : Set (ι → ZMod 2)).Nonempty)
    {ℓ : ι → ZMod 2} (hℓ : ℓ ∉ affineEquations A) (b : ZMod 2) :
    ((A ⊓ affineHyperplane ℓ b : AffineSubspace _ _) : Set (ι → ZMod 2)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases h0 : ℓ ⬝ᵥ x₀ = b
  · exact ⟨x₀, hx₀, h0⟩
  · rw [affineEquations, mem_dotOrth] at hℓ
    push Not at hℓ
    obtain ⟨v, hv, hv0⟩ := hℓ
    have hv1 : ℓ ⬝ᵥ v = 1 := by
      generalize ℓ ⬝ᵥ v = a at hv0 ⊢
      fin_cases a
      · exact absurd rfl hv0
      · rfl
    refine ⟨v + x₀, ?_, ?_⟩
    · rw [← AffineSubspace.mk'_eq hx₀]
      exact AffineSubspace.vadd_mem_mk' x₀ hv
    · simp only [SetLike.mem_coe, mem_affineHyperplane, dotProduct_add, hv1]
      generalize ℓ ⬝ᵥ x₀ = y at h0 ⊢
      fin_cases y <;> fin_cases b <;> (try exact absurd rfl h0) <;> rfl

theorem card_affineSubspace {ι : Type*} [Fintype ι]
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (hne : (A : Set (ι → ZMod 2)).Nonempty) :
    Nat.card A = 2 ^ (Fintype.card ι - affineCodim A) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hmk : AffineSubspace.mk' x₀ A.direction = A := AffineSubspace.mk'_eq hx₀
  have heq : A ≃ A.direction :=
    { toFun := fun x ↦ ⟨x.1 - x₀, by
        have h : x.1 ∈ AffineSubspace.mk' x₀ A.direction := by rw [hmk]; exact x.2
        exact AffineSubspace.mem_mk'.mp h⟩
      invFun := fun v ↦ ⟨v.1 + x₀, by
        have h := AffineSubspace.vadd_mem_mk' x₀ v.2
        rwa [hmk] at h⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun v ↦ Subtype.ext (add_sub_cancel_right v.1 x₀) }
  rw [Nat.card_congr heq]
  have hcard : Nat.card A.direction = 2 ^ Module.finrank (ZMod 2) A.direction := by
    let b := Module.finBasis (ZMod 2) A.direction
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]
  have hdim := affineCodim_add_finrank_direction A
  rw [hcard]
  congr 1
  omega

theorem exists_affine_chain {ι : Type*} [Fintype ι]
    {A B : AffineSubspace (ZMod 2) (ι → ZMod 2)} (hBA : B ≤ A)
    (hne : (B : Set (ι → ZMod 2)).Nonempty) :
    ∃ (l : ℕ) (W : Fin (l + 1) → AffineSubspace (ZMod 2) (ι → ZMod 2)),
      W 0 = B ∧ W ⟨l, Nat.lt_succ_self l⟩ = A ∧
      (∀ j : Fin l, W j.castSucc ≤ W j.succ) ∧
      (∀ j : Fin l, affineCodim (W j.castSucc) = affineCodim (W j.succ) + 1) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hle : affineEquations A ≤ affineEquations B := affineEquations_antitone hBA
  have hdim_le : affineCodim A ≤ affineCodim B := affineCodim_antitone hBA
  generalize hk : affineCodim B - affineCodim A = k
  induction k generalizing A B with
  | zero =>
    have hcodim : affineCodim A = affineCodim B := by omega
    have heq_eqs : affineEquations A = affineEquations B :=
      Submodule.eq_of_le_of_finrank_eq hle hcodim
    have hdir : B.direction = A.direction := by
      have := congrArg dotOrth heq_eqs
      simpa [affineEquations, dotOrth_dotOrth] using this.symm
    have hBA_eq : B = A := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir ⟨x₀, hx₀⟩ hBA
    exact ⟨0, fun _ ↦ A, hBA_eq.symm, rfl, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    have hlt : affineEquations A < affineEquations B := lt_of_le_of_ne hle fun heq ↦ by
      have : affineCodim A = affineCodim B := by rw [affineCodim, affineCodim, heq]
      omega
    obtain ⟨w, hwB, hwA⟩ := IsConcreteLE.exists_of_lt hlt
    let A' : AffineSubspace (ZMod 2) (ι → ZMod 2) :=
      A ⊓ affineHyperplane w (w ⬝ᵥ x₀)
    have hxA' : x₀ ∈ A' := ⟨hBA hx₀, rfl⟩
    have hBA' : B ≤ A' := fun x hx ↦ ⟨hBA hx, by
      exact (mem_affine_iff_dotProduct_eq hx₀).mp hx w hwB⟩
    have hA'A : A' ≤ A := inf_le_left
    have hEqA' : affineEquations A' = affineEquations A ⊔ Submodule.span (ZMod 2) {w} := by
      rw [affineEquations_inf ⟨x₀, hxA'⟩,
        affineEquations_affineHyperplane w (w ⬝ᵥ x₀) ⟨x₀, rfl⟩]
    have hcodimA' : affineCodim A' = affineCodim A + 1 := by
      change Module.finrank (ZMod 2) (affineEquations A') =
        Module.finrank (ZMod 2) (affineEquations A) + 1
      rw [hEqA']
      have hinf : affineEquations A ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
        rw [eq_bot_iff]
        intro u ⟨huA, huw⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at huw
        obtain ⟨c, rfl⟩ := huw
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · exfalso
          apply hwA
          have hmem := (affineEquations A).smul_mem c⁻¹ huA
          rwa [inv_smul_smul₀ hc] at hmem
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq
        (affineEquations A) (Submodule.span (ZMod 2) {w})
      have hw0 : w ≠ 0 := fun h ↦ hwA (h ▸ Submodule.zero_mem _)
      have hspan1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {w}) = 1 :=
        finrank_span_singleton hw0
      rw [hinf, finrank_bot, add_zero, hspan1] at hgr
      exact hgr
    have hle' : affineEquations A' ≤ affineEquations B := affineEquations_antitone hBA'
    have hdim_le' : affineCodim A' ≤ affineCodim B := affineCodim_antitone hBA'
    obtain ⟨l, W, hW0, hWl, hWmono, hWcodim⟩ :=
      ih hBA' hx₀ hle' hdim_le' (by omega)
    have hWl' : W (Fin.last l) = A' := hWl
    refine ⟨l + 1, Fin.snoc W A, ?_, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hW0]
    · exact Fin.snoc_last (α := fun _ ↦ AffineSubspace (ZMod 2) (ι → ZMod 2)) A W
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hWl']
        exact hA'A
      · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hWmono i
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hWl']
        exact hcodimA'
      · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hWcodim i

end BoolZMod2

/-! ### 2. Linear Clauses, `Res(⊕)` Refutations, and Affine DAGs -/

section ResLinAndAffineDAG

/-- A linear literal `[⟨coeff, x⟩ = rhs]` over `ZMod 2`. -/
@[ext] structure LinearLiteral (ι : Type*) where
  /-- Coefficient vector `ℓ ∈ 𝔽₂^ι`. -/
  coeff : ι → ZMod 2
  /-- Target bit `b ∈ 𝔽₂`. -/
  rhs : ZMod 2

/-- Evaluate a linear literal on `x: ι → ZMod 2`. -/
def LinearLiteral.eval {ι : Type*} [Fintype ι] (l : LinearLiteral ι) (x : ι → ZMod 2) : Bool :=
  decide (l.coeff ⬝ᵥ x = l.rhs)

/-- Negation of a linear literal: `[⟨ℓ, x⟩ = 1 - b]`. -/
def LinearLiteral.negate {ι : Type*} (l : LinearLiteral ι) : LinearLiteral ι :=
  ⟨l.coeff, 1 - l.rhs⟩

@[simp] theorem LinearLiteral.eval_eq_true_iff {ι : Type*} [Fintype ι]
    (l : LinearLiteral ι) (x : ι → ZMod 2) :
    l.eval x = true ↔ l.coeff ⬝ᵥ x = l.rhs := by
  simp [LinearLiteral.eval]

@[simp] theorem LinearLiteral.eval_eq_false_iff {ι : Type*} [Fintype ι]
    (l : LinearLiteral ι) (x : ι → ZMod 2) :
    l.eval x = false ↔ l.coeff ⬝ᵥ x = 1 - l.rhs := by
  simp only [LinearLiteral.eval, decide_eq_false_iff_not]
  have h : ∀ a b : ZMod 2, ¬a = b ↔ a = 1 - b := by decide
  exact h (l.coeff ⬝ᵥ x) l.rhs

/-- A linear clause is a disjunction of linear literals. -/
abbrev LinearClause (ι : Type*) : Type _ := List (LinearLiteral ι)

/-- Evaluate a linear clause on `x: ι → ZMod 2`. -/
def LinearClause.eval {ι : Type*} [Fintype ι] (c : LinearClause ι) (x : ι → ZMod 2) : Bool :=
  c.any fun l ↦ l.eval x

theorem LinearClause.eval_eq_true_iff {ι : Type*} [Fintype ι]
    (c : LinearClause ι) (x : ι → ZMod 2) :
    c.eval x = true ↔ ∃ l ∈ c, l.coeff ⬝ᵥ x = l.rhs := by
  simp [LinearClause.eval]

theorem LinearClause.eval_eq_false_iff {ι : Type*} [Fintype ι]
    (c : LinearClause ι) (x : ι → ZMod 2) :
    c.eval x = false ↔ ∀ l ∈ c, l.coeff ⬝ᵥ x = 1 - l.rhs := by
  simp only [LinearClause.eval, List.any_eq_false, Bool.not_eq_true,
    LinearLiteral.eval_eq_false_iff]

/-- The affine subspace `¬ ℓ_C = {x | ∀ l ∈ c, ⟨l.coeff, x⟩ = 1 - l.rhs}` of inputs falsifying
a linear clause `c`. -/
def LinearClause.negAffine {ι : Type*} [Fintype ι] (c : LinearClause ι) :
    AffineSubspace (ZMod 2) (ι → ZMod 2) where
  carrier := {x | c.eval x = false}
  smul_vsub_vadd_mem' k p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, LinearClause.eval_eq_false_iff] at hp₁ hp₂ hp₃ ⊢
    intro l hl
    change l.coeff ⬝ᵥ (k • (p₁ - p₂) + p₃) = 1 - l.rhs
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hp₁ l hl, hp₂ l hl, hp₃ l hl,
      sub_self, smul_zero, zero_add]

@[simp] theorem LinearClause.mem_negAffine {ι : Type*} [Fintype ι]
    (c : LinearClause ι) (x : ι → ZMod 2) :
    x ∈ c.negAffine ↔ c.eval x = false := Iff.rfl

@[simp] theorem LinearClause.negAffine_nil {ι : Type*} [Fintype ι] :
    LinearClause.negAffine ([] : LinearClause ι) = ⊤ := by
  ext x; simp [LinearClause.eval]

/-- Embed an ordinary propositional literal `(v, b)` as the linear literal `[x_v = b]`. -/
def literalToLinearLiteral {ι : Type*} [DecidableEq ι] (l : Cslib.Logic.PL.Literal ι) :
    LinearLiteral ι :=
  ⟨Pi.single l.1 1, boolToZMod2 l.2⟩

/-- Embed an ordinary propositional clause as a linear clause. -/
def clauseToLinearClause {ι : Type*} [DecidableEq ι] (c : Cslib.Logic.PL.Clause ι) :
    LinearClause ι :=
  c.map literalToLinearLiteral

theorem eval_clauseToLinearClause {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Cslib.Logic.PL.Clause ι) (x : ι → ZMod 2) :
    (clauseToLinearClause c).eval x = c.eval (boolOfVec x) := by
  apply Bool.eq_iff_iff.mpr
  rw [LinearClause.eval_eq_true_iff, Cslib.Logic.PL.Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, heq⟩
    rw [clauseToLinearClause, List.mem_map] at hl
    obtain ⟨lit, hlit, rfl⟩ := hl
    refine ⟨lit, hlit, ?_⟩
    simp only [literalToLinearLiteral, single_dotProduct, one_mul] at heq
    simp [boolOfVec, heq]
  · rintro ⟨lit, hlit, heq⟩
    refine ⟨literalToLinearLiteral lit, List.mem_map_of_mem hlit, ?_⟩
    simp only [literalToLinearLiteral, single_dotProduct, one_mul]
    have := congrArg boolToZMod2 heq
    simpa [boolOfVec] using this

/-- Outgoing step of a node in an affine DAG for `Search(φ)`. -/
inductive AffineDAGNodeKind (ι Node : Type*)
  /-- Outdegree 0: leaf labeled by a clause of `φ`. -/
  | leaf (clause : Cslib.Logic.PL.Clause ι)
  /-- Outdegree 1: weakening node with a single child `child`. -/
  | weaken (child : Node)
  /-- Outdegree 2: query node querying linear form `query` with threshold `bit`;
 branch `child0` corresponds to `⟨query, x⟩ = bit` and `child1` to `⟨query, x⟩ = 1 - bit`. -/
  | query (query : ι → ZMod 2) (bit : ZMod 2) (child0 child1 : Node)

/-- An affine DAG solving `Search(φ)`. Acyclicity is witnessed
explicitly by a topological ordering `topoRank: Node → ℕ` strictly decreasing toward leaves. -/
structure AffineDAG {ι : Type*} [Fintype ι] (φ : Cslib.Logic.PL.CNF ι) where
  /-- Finite type of vertices in the DAG. -/
  Node : Type
  /-- Finiteness of the vertex set. -/
  [fintypeNode : Fintype Node]
  /-- Decidable equality on vertices. -/
  [decEqNode : DecidableEq Node]
  /-- Distinguished root vertex `r`. -/
  root : Node
  /-- Affine space `A_v ⊆ 𝔽₂^ι` attached to each vertex `v`. -/
  space : Node → AffineSubspace (ZMod 2) (ι → ZMod 2)
  /-- Classification and outgoing edges of each vertex. -/
  kind : Node → AffineDAGNodeKind ι Node
  /-- Topological rank strictly decreasing along every directed edge (ensuring acyclicity). -/
  topoRank : Node → ℕ
  /-- The root is labeled by the full space `𝔽₂^ι`. -/
  root_space : space root = ⊤
  /-- Leaf soundness: every `x ∈ A_v` falsifies `C_v ∈ φ`. -/
  leaf_sound : ∀ v c, kind v = .leaf c →
    c ∈ φ ∧ ∀ x ∈ space v, c.eval (boolOfVec x) = false
  /-- Weakening soundness: `A_v ⊆ A_w` and `topoRank w < topoRank v`. -/
  weaken_sound : ∀ v w, kind v = .weaken w →
    space v ≤ space w ∧ topoRank w < topoRank v
  /-- Query soundness: `A_{v_1} = A_v ∩ {⟨ℓ, x⟩ = b}`, `A_{v_2} = A_v ∩ {⟨ℓ, x⟩ = 1 - b}`,
 and `topoRank` decreases along both edges. -/
  query_sound : ∀ v ℓ b w₀ w₁, kind v = .query ℓ b w₀ w₁ →
    space w₀ = space v ⊓ affineHyperplane ℓ b ∧
    space w₁ = space v ⊓ affineHyperplane ℓ (1 - b) ∧
    topoRank w₀ < topoRank v ∧ topoRank w₁ < topoRank v

instance AffineDAG.instFintypeNode {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : Fintype dag.Node := dag.fintypeNode

instance AffineDAG.instDecidableEqNode {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : DecidableEq dag.Node := dag.decEqNode

/-- Size of an affine DAG: number of vertices. -/
def AffineDAG.size {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : ℕ :=
  Fintype.card dag.Node

theorem AffineDAG.size_eq_card {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : dag.size = Fintype.card dag.Node := by
  rw [AffineDAG.size]

/-- Direct edge relation in an affine DAG, annotated with whether the edge is a query edge
(`1`) or a weakening edge (`0`). -/
def AffineDAG.IsEdge {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) (u v : dag.Node) (isQuery : Bool) : Prop :=
  match dag.kind u with
  | .leaf _ => False
  | .weaken w => isQuery = false ∧ v = w
  | .query _ _ w₀ w₁ => isQuery = true ∧ (v = w₀ ∨ v = w₁)

/-- Existence of a directed path from `u` to `v` in `dag` containing exactly `len` query
transitions. -/
inductive AffineDAG.HasPathOfLength {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : dag.Node → dag.Node → ℕ → Prop
  | refl (u : dag.Node) : dag.HasPathOfLength u u 0
  | weaken {u w v : dag.Node} {k : ℕ} (h : dag.kind u = .weaken w)
      (hp : dag.HasPathOfLength w v k) : dag.HasPathOfLength u v k
  | query0 {u w₀ w₁ v : dag.Node} {ℓ b} {k : ℕ} (h : dag.kind u = .query ℓ b w₀ w₁)
      (hp : dag.HasPathOfLength w₀ v k) : dag.HasPathOfLength u v (k + 1)
  | query1 {u w₀ w₁ v : dag.Node} {ℓ b} {k : ℕ} (h : dag.kind u = .query ℓ b w₀ w₁)
      (hp : dag.HasPathOfLength w₁ v k) : dag.HasPathOfLength u v (k + 1)

theorem AffineDAG.HasPathOfLength.trans {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    {dag : AffineDAG φ} {u v w : dag.Node} {k₁ k₂ : ℕ}
    (h₁ : dag.HasPathOfLength u v k₁) (h₂ : dag.HasPathOfLength v w k₂) :
    dag.HasPathOfLength u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | weaken h _ ih => exact .weaken h (ih h₂)
  | query0 h _ ih =>
    rw [Nat.add_right_comm]
    exact .query0 h (ih h₂)
  | query1 h _ ih =>
    rw [Nat.add_right_comm]
    exact .query1 h (ih h₂)

theorem AffineDAG.HasPathOfLength.le_topoRank {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    {dag : AffineDAG φ} {u v : dag.Node} {k : ℕ} (hp : dag.HasPathOfLength u v k) :
    k ≤ dag.topoRank u := by
  induction hp with
  | refl _ => exact Nat.zero_le _
  | weaken h _ ih =>
    have hlt := (dag.weaken_sound _ _ h).2
    omega
  | query0 h _ ih =>
    have hlt := (dag.query_sound _ _ _ _ _ h).2.2.1
    omega
  | query1 h _ ih =>
    have hlt := (dag.query_sound _ _ _ _ _ h).2.2.2
    omega

/-- Depth of a node `v` in `dag`: the maximum number of query transitions along a path from
the root to `v`. -/
noncomputable def AffineDAG.nodeDepth {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) (v : dag.Node) : ℕ :=
  sSup {k : ℕ | dag.HasPathOfLength dag.root v k}

/-- Depth of an affine DAG `dag`: maximum depth over all vertices. -/
noncomputable def AffineDAG.depth {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) : ℕ :=
  (Finset.univ : Finset dag.Node).sup dag.nodeDepth

theorem AffineDAG.le_nodeDepth_of_hasPath {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) {v : dag.Node} {k : ℕ} (hp : dag.HasPathOfLength dag.root v k) :
    k ≤ dag.nodeDepth v := by
  refine le_csSup ⟨dag.topoRank dag.root, fun m hm ↦ hm.le_topoRank⟩ hp

theorem AffineDAG.nodeDepth_le_depth {ι : Type*} [Fintype ι] {φ : Cslib.Logic.PL.CNF ι}
    (dag : AffineDAG φ) (v : dag.Node) :
    dag.nodeDepth v ≤ dag.depth :=
  Finset.le_sup (f := dag.nodeDepth) (Finset.mem_univ v)

/-- Derivation rule justifying a line in a `Res(⊕)` refutation. -/
inductive ResLinRule (ι Node : Type*)
  /-- Axiom: an ordinary clause of `φ` embedded as a linear clause. -/
  | axiomClause (clause : Cslib.Logic.PL.Clause ι)
  /-- Weakening from a previously derived line `premise`. -/
  | weaken (premise : Node)
  /-- Resolution on linear form `query` and bit `bit` from two previously derived lines. -/
  | resolve (query : ι → ZMod 2) (bit : ZMod 2) (premise0 premise1 : Node)

/-- A `Res(⊕)` refutation of a CNF `φ` represented as a derivation DAG of linear clauses
ending in the empty linear clause at `root`. -/
structure ResLinRefutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Cslib.Logic.PL.CNF ι) where
  /-- Finite type of proof lines (nodes in the derivation DAG). -/
  Node : Type
  /-- Finiteness of the set of proof lines. -/
  [fintypeNode : Fintype Node]
  /-- Decidable equality on proof lines. -/
  [decEqNode : DecidableEq Node]
  /-- Final derived empty linear clause (root of the corresponding affine DAG). -/
  root : Node
  /-- Linear clause derived at each proof line. -/
  clause : Node → LinearClause ι
  /-- Inference rule justifying each proof line. -/
  rule : Node → ResLinRule ι Node
  /-- Topological ordering strictly decreasing from conclusion to premises. -/
  topoRank : Node → ℕ
  /-- The root derives the empty linear clause `∅`. -/
  root_empty : clause root = []
  /-- Axiom soundness: an axiom line equals a clause of `φ`. -/
  axiom_sound : ∀ v c, rule v = .axiomClause c →
    c ∈ φ ∧ clause v = clauseToLinearClause c
  /-- Weakening soundness: `premise` implies `v` (includes literal weakening
 `ℓ_C ⊢ ℓ_C ∨ [⟨ℓ, x⟩ = b]`). -/
  weaken_sound : ∀ v w, rule v = .weaken w →
    (∀ x, (clause w).eval x = true → (clause v).eval x = true) ∧ topoRank w < topoRank v
  /-- Resolution soundness: resolving `ℓ_C ∨ [⟨ℓ, x⟩ = 1 - b]` and `ℓ_C ∨ [⟨ℓ, x⟩ = b]`
 yields `ℓ_C`, so `¬ℓ_C` splits into complementary hyperplanes. -/
  resolve_sound : ∀ v ℓ b w₀ w₁, rule v = .resolve ℓ b w₀ w₁ →
    (clause w₀).negAffine = (clause v).negAffine ⊓ affineHyperplane ℓ b ∧
    (clause w₁).negAffine = (clause v).negAffine ⊓ affineHyperplane ℓ (1 - b) ∧
    topoRank w₀ < topoRank v ∧ topoRank w₁ < topoRank v

instance ResLinRefutation.instFintypeNode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) : Fintype ref.Node := ref.fintypeNode

instance ResLinRefutation.instDecidableEqNode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) : DecidableEq ref.Node := ref.decEqNode

/-- Canonical conversion of a `Res(⊕)` refutation into an affine DAG for `Search(φ)`. -/
def ResLinRefutation.toAffineDAG {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) : AffineDAG φ where
  Node := ref.Node
  root := ref.root
  space v := (ref.clause v).negAffine
  kind v := match ref.rule v with
    | .axiomClause c => .leaf c
    | .weaken w => .weaken w
    | .resolve ℓ b w₀ w₁ => .query ℓ b w₀ w₁
  topoRank := ref.topoRank
  root_space := by rw [ref.root_empty, LinearClause.negAffine_nil]
  leaf_sound v c h := by
    cases hrule : ref.rule v with
    | axiomClause c' =>
      simp only [hrule, AffineDAGNodeKind.leaf.injEq] at h
      subst h
      obtain ⟨hmem, hcl⟩ := ref.axiom_sound v c' hrule
      refine ⟨hmem, fun x hx ↦ ?_⟩
      rw [LinearClause.mem_negAffine, hcl, eval_clauseToLinearClause] at hx
      exact hx
    | weaken _ => simp [hrule] at h
    | resolve _ _ _ _ => simp [hrule] at h
  weaken_sound v w h := by
    cases hrule : ref.rule v with
    | axiomClause _ => simp [hrule] at h
    | weaken w' =>
      simp only [hrule, AffineDAGNodeKind.weaken.injEq] at h
      subst h
      obtain ⟨himp, hrk⟩ := ref.weaken_sound v w' hrule
      refine ⟨fun x hx ↦ ?_, hrk⟩
      rw [LinearClause.mem_negAffine] at hx ⊢
      by_contra hne
      have ht : (ref.clause w').eval x = true := Bool.eq_true_of_not_eq_false hne
      have hv := himp x ht
      rw [hx] at hv
      exact Bool.false_ne_true hv
    | resolve _ _ _ _ => simp [hrule] at h
  query_sound v ℓ b w₀ w₁ h := by
    cases hrule : ref.rule v with
    | axiomClause _ => simp [hrule] at h
    | weaken _ => simp [hrule] at h
    | resolve ℓ' b' w₀' w₁' =>
      simp only [hrule, AffineDAGNodeKind.query.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ref.resolve_sound v ℓ' b' w₀' w₁' hrule

/-- Size of a `Res(⊕)` refutation: number of derived lines. -/
def ResLinRefutation.size {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) : ℕ :=
  ref.toAffineDAG.size

theorem ResLinRefutation.size_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) :
    ref.size = ref.toAffineDAG.size := by
  rw [ResLinRefutation.size]

/-- Depth of a `Res(⊕)` refutation: depth of its associated affine DAG. -/
noncomputable def ResLinRefutation.depth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) : ℕ :=
  ref.toAffineDAG.depth

theorem ResLinRefutation.depth_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Cslib.Logic.PL.CNF ι} (ref : ResLinRefutation φ) :
    ref.depth = ref.toAffineDAG.depth := by
  rw [ResLinRefutation.depth]

/-- Literal weakening `ℓ_C ⊢ ℓ_C ∨ [⟨ℓ, x⟩ = b]` satisfies the weakening soundness condition. -/
theorem literal_weakening_sound {ι : Type*} [Fintype ι]
    (c : LinearClause ι) (l : LinearLiteral ι) (x : ι → ZMod 2)
    (h : c.eval x = true) : LinearClause.eval (l :: c) x = true := by
  rw [LinearClause.eval_eq_true_iff] at h ⊢
  obtain ⟨l', hl', heq⟩ := h
  exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩

/-- Standard resolution of `l:: c` and `l.negate:: c` satisfies the resolution soundness
condition. -/
theorem literal_resolution_sound {ι : Type*} [Fintype ι]
    (c : LinearClause ι) (l : LinearLiteral ι) :
    LinearClause.negAffine (l :: c) = c.negAffine ⊓ affineHyperplane l.coeff (1 - l.rhs) ∧
    LinearClause.negAffine (l.negate :: c) = c.negAffine ⊓ affineHyperplane l.coeff l.rhs := by
  constructor <;> ext x
  · simp only [LinearClause.mem_negAffine, AffineSubspace.mem_inf_iff, mem_affineHyperplane,
      LinearClause.eval_eq_false_iff, List.mem_cons, forall_eq_or_imp, and_comm]
  · simp only [LinearClause.mem_negAffine, AffineSubspace.mem_inf_iff, mem_affineHyperplane,
      LinearClause.eval_eq_false_iff, List.mem_cons, forall_eq_or_imp, LinearLiteral.negate,
      sub_sub_cancel, and_comm]

end ResLinAndAffineDAG

/-! ### 3. Lifted CNFs and Lifted-Space Notation -/

section Lifting

/-- Restriction of a lifted vector `x: ι × κ → ZMod 2` to block `i: ι`
(`def: x(i)`, ). -/
@[expose] def blockVec {ι κ : Type*} (x : ι × κ → ZMod 2) (i : ι) : κ → ZMod 2 :=
  fun j ↦ x (i, j)

@[simp] theorem blockVec_apply {ι κ : Type*} (x : ι × κ → ZMod 2) (i : ι) (j : κ) :
    blockVec x i j = x (i, j) := rfl

/-- Boolean block vector `x(i): κ → Bool` of a lifted assignment `x: ι × κ → ZMod 2`. -/
@[expose] def blockBits {ι κ : Type*} (x : ι × κ → ZMod 2) (i : ι) : κ → Bool :=
  fun j ↦ zmod2ToBool (x (i, j))

@[simp] theorem blockBits_apply {ι κ : Type*} (x : ι × κ → ZMod 2) (i : ι) (j : κ) :
    blockBits x i j = zmod2ToBool (x (i, j)) := rfl

/-- Blockwise gadget map `G = g^n: (ι × κ → ZMod 2) → (ι → Bool)`. -/
@[expose] def liftMap {ι κ : Type*} (g : (κ → Bool) → Bool) (x : ι × κ → ZMod 2) : ι → Bool :=
  fun i ↦ g (blockBits x i)

@[simp] theorem liftMap_apply {ι κ : Type*} (g : (κ → Bool) → Bool) (x : ι × κ → ZMod 2) (i : ι) :
    liftMap g x i = g (blockBits x i) := rfl

/-- Partial assignment `G(y) ∈ {0, 1, *}^ι` induced by a block assignment `y: S → κ → ZMod 2`
(`def: G(beta)`, ). -/
def liftPartial {ι κ : Type*} [DecidableEq ι] (g : (κ → Bool) → Bool) (S : Finset ι)
    (y : S → κ → ZMod 2) : Cslib.BitString.PartialAssignment ι :=
  fun i ↦ if h : i ∈ S then some (g (fun j ↦ zmod2ToBool (y ⟨i, h⟩ j))) else none

@[simp] theorem liftPartial_of_mem {ι κ : Type*} [DecidableEq ι] (g : (κ → Bool) → Bool)
    {S : Finset ι} (y : S → κ → ZMod 2) {i : ι} (hi : i ∈ S) :
    liftPartial g S y i = some (g (fun j ↦ zmod2ToBool (y ⟨i, hi⟩ j))) := by
  simp [liftPartial, hi]

@[simp] theorem liftPartial_of_notMem {ι κ : Type*} [DecidableEq ι] (g : (κ → Bool) → Bool)
    {S : Finset ι} (y : S → κ → ZMod 2) {i : ι} (hi : i ∉ S) :
    liftPartial g S y i = none := by
  simp [liftPartial, hi]

/-- Restriction `x|_{VARS(S)}` of `x: ι × κ → ZMod 2` to the blocks in `S: Finset ι`. -/
@[expose] def restrictBlocks {ι κ : Type*} (S : Finset ι) (x : ι × κ → ZMod 2) :
    S → κ → ZMod 2 :=
  fun i j ↦ x (i.1, j)

@[simp] theorem restrictBlocks_apply {ι κ : Type*} (S : Finset ι) (x : ι × κ → ZMod 2)
    (i : S) (j : κ) : restrictBlocks S x i j = x (i.1, j) := rfl

@[simp] theorem liftPartial_restrictBlocks_agrees {ι κ : Type*} [DecidableEq ι]
    (g : (κ → Bool) → Bool) (S : Finset ι) (x : ι × κ → ZMod 2) :
    (liftPartial g S (restrictBlocks S x)).Agrees (liftMap g x) := by
  intro i b hb
  by_cases hi : i ∈ S
  · rw [liftPartial_of_mem _ _ hi, Option.some.injEq] at hb
    rw [← hb]; rfl
  · rw [liftPartial_of_notMem _ _ hi] at hb
    cases hb

/-- Cylinder `C_y = {x | x|_{VARS(S)} = y}` as an affine subspace of `ι × κ → ZMod 2`. -/
def blockCylinder {ι κ : Type*} (S : Finset ι) (y : S → κ → ZMod 2) :
    AffineSubspace (ZMod 2) (ι × κ → ZMod 2) where
  carrier := {x | ∀ (i : S) (j : κ), x (i.1, j) = y i j}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ i j := by
    change (c • (p₁ - p₂) + p₃) (i.1, j) = y i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hp₁ i j, hp₂ i j, hp₃ i j,
      sub_self, smul_zero, zero_add]

@[simp] theorem mem_blockCylinder {ι κ : Type*} {S : Finset ι} {y : S → κ → ZMod 2}
    {x : ι × κ → ZMod 2} :
    x ∈ blockCylinder S y ↔ ∀ (i : S) (j : κ), x (i.1, j) = y i j := Iff.rfl

theorem mem_blockCylinder_iff_restrictBlocks {ι κ : Type*} {S : Finset ι} {y : S → κ → ZMod 2}
    {x : ι × κ → ZMod 2} :
    x ∈ blockCylinder S y ↔ restrictBlocks S x = y := by
  simp [mem_blockCylinder, funext_iff]

/-- Combine a block assignment `y` on `S` and an assignment `x'` on `Sᶜ` into a full vector
in `ι × κ → ZMod 2`. -/
def combineBlocks {ι κ : Type*} [DecidableEq ι] (S : Finset ι)
    (y : S → κ → ZMod 2) (x' : {i : ι // i ∉ S} × κ → ZMod 2) : ι × κ → ZMod 2 :=
  fun p ↦ if h : p.1 ∈ S then y ⟨p.1, h⟩ p.2 else x' (⟨p.1, h⟩, p.2)

@[simp] theorem combineBlocks_mem {ι κ : Type*} [DecidableEq ι] {S : Finset ι}
    (y : S → κ → ZMod 2) (x' : {i : ι // i ∉ S} × κ → ZMod 2) {i : ι} (hi : i ∈ S) (j : κ) :
    combineBlocks S y x' (i, j) = y ⟨i, hi⟩ j := by
  simp [combineBlocks, hi]

@[simp] theorem combineBlocks_notMem {ι κ : Type*} [DecidableEq ι] {S : Finset ι}
    (y : S → κ → ZMod 2) (x' : {i : ι // i ∉ S} × κ → ZMod 2) {i : ι} (hi : i ∉ S) (j : κ) :
    combineBlocks S y x' (i, j) = x' (⟨i, hi⟩, j) := by
  simp [combineBlocks, hi]

theorem combineBlocks_mem_blockCylinder {ι κ : Type*} [DecidableEq ι] {S : Finset ι}
    (y : S → κ → ZMod 2) (x' : {i : ι // i ∉ S} × κ → ZMod 2) :
    combineBlocks S y x' ∈ blockCylinder S y :=
  fun i j ↦ combineBlocks_mem y x' i.2 j

/-- Restriction `x|_{[n] \ S}` of a lifted vector to blocks outside `S`. -/
def restrictOutside {ι κ : Type*} (S : Finset ι) (x : ι × κ → ZMod 2) :
    {i : ι // i ∉ S} × κ → ZMod 2 :=
  fun p ↦ x (p.1.1, p.2)

@[simp] theorem restrictOutside_apply {ι κ : Type*} (S : Finset ι) (x : ι × κ → ZMod 2)
    (p : {i : ι // i ∉ S} × κ) : restrictOutside S x p = x (p.1.1, p.2) := by
  rw [restrictOutside]

@[simp] theorem restrictOutside_combineBlocks {ι κ : Type*} [DecidableEq ι] {S : Finset ι}
    (y : S → κ → ZMod 2) (x' : {i : ι // i ∉ S} × κ → ZMod 2) :
    restrictOutside S (combineBlocks S y x') = x' := by
  ext ⟨⟨i, hi⟩, j⟩
  exact combineBlocks_notMem y x' hi j

theorem combineBlocks_restrictOutside {ι κ : Type*} [DecidableEq ι] {S : Finset ι}
    {y : S → κ → ZMod 2} {x : ι × κ → ZMod 2} (hx : x ∈ blockCylinder S y) :
    combineBlocks S y (restrictOutside S x) = x := by
  ext ⟨i, j⟩
  by_cases hi : i ∈ S
  · rw [combineBlocks_mem y _ hi j, hx ⟨i, hi⟩ j]
  · rw [combineBlocks_notMem y _ hi j]; rfl

/-- `y: S → κ → ZMod 2` is extendable for `A` if there exists `x ∈ A` agreeing with `y` on `S`. -/
def IsExtendable {ι κ : Type*} (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2))
    (S : Finset ι) (y : S → κ → ZMod 2) : Prop :=
  ((A ⊓ blockCylinder S y : AffineSubspace _ _) : Set (ι × κ → ZMod 2)).Nonempty

/-- The restricted affine space `A_y = {x' ∈ 𝔽₂^{([n] \ S) × [b]} | (x', y) ∈ A}`. -/
def restrictAffine {ι κ : Type*} [DecidableEq ι]
    (A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2))
    (S : Finset ι) (y : S → κ → ZMod 2) :
    AffineSubspace (ZMod 2) ({i : ι // i ∉ S} × κ → ZMod 2) where
  carrier := {x' | combineBlocks S y x' ∈ A}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    have hcomb : combineBlocks S y (c • (p₁ - p₂) + p₃) =
        c • (combineBlocks S y p₁ - combineBlocks S y p₂) + combineBlocks S y p₃ := by
      ext ⟨i, j⟩
      by_cases hi : i ∈ S
      · simp [combineBlocks_mem, hi]
      · simp [combineBlocks_notMem, hi]
    change combineBlocks S y (c • (p₁ - p₂) + p₃) ∈ A
    rw [hcomb]
    exact A.smul_vsub_vadd_mem c hp₁ hp₂ hp₃

@[simp] theorem mem_restrictAffine {ι κ : Type*} [DecidableEq ι]
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} {S : Finset ι} {y : S → κ → ZMod 2}
    {x' : {i : ι // i ∉ S} × κ → ZMod 2} :
    x' ∈ restrictAffine A S y ↔ combineBlocks S y x' ∈ A := Iff.rfl

theorem isExtendable_iff_restrictAffine_nonempty {ι κ : Type*} [DecidableEq ι]
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} {S : Finset ι} {y : S → κ → ZMod 2} :
    IsExtendable A S y ↔
      (restrictAffine A S y : Set ({i : ι // i ∉ S} × κ → ZMod 2)).Nonempty := by
  constructor
  · rintro ⟨x, hxA, hxy⟩
    refine ⟨restrictOutside S x, ?_⟩
    rw [SetLike.mem_coe, mem_restrictAffine, combineBlocks_restrictOutside hxy]
    exact hxA
  · rintro ⟨x', hx'⟩
    exact ⟨combineBlocks S y x', hx', combineBlocks_mem_blockCylinder y x'⟩

/-- Lift a propositional clause `C` on `ι` by a gadget `g: (κ → Bool) → Bool`. -/
noncomputable def liftClause {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (c : Cslib.Logic.PL.Clause ι) : Cslib.Logic.PL.CNF (ι × κ) :=
  let vars : Finset ι := c.toFinset.image Prod.fst
  let badAsgns : Finset (vars → κ → Bool) :=
    Finset.univ.filter fun a ↦
      ∀ l, ∀ hl : l ∈ c,
        g (a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩) = !l.2
  badAsgns.toList.map fun a ↦
    (vars.attach ×ˢ (Finset.univ : Finset κ)).toList.map fun p ↦
      ((p.1.1, p.2), !a p.1 p.2)

/-- Lift a CNF formula `Φ` on `ι` by a gadget `g: (κ → Bool) → Bool`, producing `Φ ∘ g`
on `ι × κ`. -/
noncomputable def liftCNF {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (φ : Cslib.Logic.PL.CNF ι) : Cslib.Logic.PL.CNF (ι × κ) :=
  φ.flatMap (liftClause g)

theorem mem_liftCNF_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (φ : Cslib.Logic.PL.CNF ι) (c' : Cslib.Logic.PL.Clause (ι × κ)) :
    c' ∈ liftCNF g φ ↔ ∃ c ∈ φ, c' ∈ liftClause g c := by
  simp [liftCNF]

theorem mem_liftClause_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (c : Cslib.Logic.PL.Clause ι) (c' : Cslib.Logic.PL.Clause (ι × κ)) :
    let vars : Finset ι := c.toFinset.image Prod.fst
    c' ∈ liftClause g c ↔
      ∃ a : vars → κ → Bool,
        (∀ l, ∀ hl : l ∈ c,
          g (a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩) = !l.2) ∧
        c' = (vars.attach ×ˢ (Finset.univ : Finset κ)).toList.map fun p ↦
          ((p.1.1, p.2), !a p.1 p.2) := by
  simp only [liftClause, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem eval_liftClause_eq_true_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (c : Cslib.Logic.PL.Clause ι) (x : ι × κ → Bool) :
    (liftClause g c).eval x = true ↔ c.eval (fun i ↦ g (fun j ↦ x (i, j))) = true := by
  rw [liftClause, Cslib.Logic.PL.CNF.eval_map_eq_true_iff,
    Cslib.Logic.PL.Clause.eval_eq_true_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    let vars : Finset ι := c.toFinset.image Prod.fst
    let a : vars → κ → Bool := fun i j ↦ x (i.1, j)
    have ha : a ∈ (Finset.univ.filter fun a : vars → κ → Bool ↦
        ∀ l, ∀ hl : l ∈ c,
          g (a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩) = !l.2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro l hl
      have hne := hnot l hl
      cases hl2 : l.2 <;> cases hga : g (a ⟨l.1, _⟩) <;> simp_all [a]
    have hcl := h a (Finset.mem_toList.mpr ha)
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff] at hcl
    obtain ⟨lit, hlit, heq⟩ := hcl
    rw [List.mem_map] at hlit
    obtain ⟨p, -, rfl⟩ := hlit
    simp [a] at heq
  · rintro ⟨l, hl, hgx⟩ a ha
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    have hbad := ha.2 l hl
    rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
    have hneq : (fun j ↦ x (l.1, j)) ≠
        a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩ := by
      intro heq
      rw [← heq, hgx] at hbad
      cases l.2 <;> simp at hbad
    obtain ⟨j, hj⟩ : ∃ j : κ, x (l.1, j) ≠
        a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩ j := by
      by_contra hall; push Not at hall; exact hneq (funext hall)
    refine ⟨((l.1, j), !a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩ j),
      List.mem_map.mpr ⟨(⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩, j),
        Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ j⟩),
        rfl⟩, ?_⟩
    cases hx : x (l.1, j) <;>
      cases ha' : a ⟨l.1, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩ j <;>
      simp_all

/-- Semantic interpretation of `Φ ∘ g`: `(Φ ∘ g)(x) = Φ(G(x))`. -/
theorem eval_liftCNF_eq_true_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (φ : Cslib.Logic.PL.CNF ι) (x : ι × κ → Bool) :
    (liftCNF g φ).eval x = true ↔ φ.eval (fun i ↦ g (fun j ↦ x (i, j))) = true := by
  rw [liftCNF, Cslib.Logic.PL.CNF.eval_flatMap_eq_true_iff,
    Cslib.Logic.PL.CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    exact (eval_liftClause_eq_true_iff g c x).mp (h c hc)
  · intro h c hc
    exact (eval_liftClause_eq_true_iff g c x).mpr (h c hc)

theorem eval_liftCNF_boolOfVec_eq_true_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (φ : Cslib.Logic.PL.CNF ι) (x : ι × κ → ZMod 2) :
    (liftCNF g φ).eval (boolOfVec x) = true ↔ φ.eval (liftMap g x) = true :=
  eval_liftCNF_eq_true_iff g φ (boolOfVec x)

/-- Preimage fiber `G⁻¹(z) = {x ∈ 𝔽₂^{ι × κ} | G(x) = z}` as a `Finset`. -/
def preimageFiber {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (z : ι → Bool) : Finset (ι × κ → ZMod 2) :=
  Finset.univ.filter fun x ↦ liftMap g x = z

@[simp] theorem mem_preimageFiber {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {z : ι → Bool} {x : ι × κ → ZMod 2} :
    x ∈ preimageFiber g z ↔ liftMap g x = z := by
  simp [preimageFiber]

theorem preimageFiber_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (hg : ∀ b : Bool, ∃ v : κ → Bool, g v = b) (z : ι → Bool) :
    (preimageFiber g z).Nonempty := by
  choose v hv using hg
  refine ⟨fun p ↦ boolToZMod2 (v (z p.1) p.2), ?_⟩
  rw [mem_preimageFiber]
  ext i
  have hbb : blockBits (fun p ↦ boolToZMod2 (v (z p.1) p.2)) i = v (z i) := by
    ext j; simp [blockBits]
  rw [liftMap_apply, hbb]
  exact hv (z i)

/-- Lifted distribution `G⁻¹(μ)` on `ι × κ → ZMod 2`: sample `z ← μ`, then sample `x` uniformly from
-- `G⁻¹(z)`. -/
noncomputable def liftedDist {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (hg : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    (μ : PMF (ι → Bool)) : PMF (ι × κ → ZMod 2) :=
  μ.bind fun z ↦
    Cslib.Probability.PMF.uniformOfFinset (preimageFiber g z) (preimageFiber_nonempty g hg z)

theorem liftedDist_apply_toReal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (g : (κ → Bool) → Bool) (hg : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    (μ : PMF (ι → Bool)) (x : ι × κ → ZMod 2) :
    (liftedDist g hg μ x).toReal =
      (μ (liftMap g x)).toReal / (#(preimageFiber g (liftMap g x)) : ℝ) := by
  classical
  unfold liftedDist
  rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_eq_single (liftMap g x)]
  · rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [mem_preimageFiber, div_eq_mul_inv]
  · intro z _ hne
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [mem_preimageFiber, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditional probability `Pr_{x ← ν}[P x | x ∈ E]` for a `PMF ν` and predicate `E` on a
finite type (returning `0` if `Pr[E] = 0`). -/
noncomputable def condProb {α : Type*} [Fintype α]
    (ν : PMF α) (E P : α → Prop) : ℝ :=
  (∑ x ∈ @Finset.filter α (fun x ↦ E x ∧ P x) (Classical.decPred _) Finset.univ, (ν x).toReal) /
    (∑ x ∈ @Finset.filter α E (Classical.decPred _) Finset.univ, (ν x).toReal)

theorem condProb_eq_div {α : Type*} [Fintype α]
    (ν : PMF α) (E P : α → Prop) [DecidablePred E] [DecidablePred P] :
    condProb ν E P =
      (∑ x ∈ Finset.univ.filter fun x ↦ E x ∧ P x, (ν x).toReal) /
        (∑ x ∈ Finset.univ.filter E, (ν x).toReal) := by
  rw [condProb]
  congr 1 <;> refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Uniform probability `Pr_{x ~ S}[P x]` on a finite set `S: Finset α`. -/
noncomputable def uniformProb {α : Type*} (S : Finset α) (P : α → Prop) : ℝ :=
  (#(@Finset.filter α P (Classical.decPred P) S) : ℝ) / (#S : ℝ)

theorem uniformProb_eq_div {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    uniformProb S P = (#(S.filter P) : ℝ) / (#S : ℝ) := by
  rw [uniformProb]
  congr 3; ext x; simp

theorem uniformProb_nonneg {α : Type*} (S : Finset α) (P : α → Prop) :
    0 ≤ uniformProb S P := by
  classical
  rw [uniformProb_eq_div]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem condProb_nonneg {α : Type*} [Fintype α]
    (ν : PMF α) (E P : α → Prop) :
    0 ≤ condProb ν E P := by
  classical
  rw [condProb_eq_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

theorem condProb_le_one {α : Type*} [Fintype α]
    (ν : PMF α) (E P : α → Prop) :
    condProb ν E P ≤ 1 := by
  classical
  rw [condProb_eq_div]
  by_cases hden : (∑ x ∈ Finset.univ.filter E, (ν x).toReal) = 0
  · simp [hden]
  · have hpos : 0 < ∑ x ∈ Finset.univ.filter E, (ν x).toReal :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Ne.symm hden)
    rw [div_le_one hpos]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)

end Lifting

/-! ### 4. Parity Decision Trees -/

section ParityDecisionTree

/-- A parity decision tree querying `𝔽₂`-linear forms on `V → ZMod 2` and outputting `β`. -/
inductive ParityDecisionTree (V : Type*) (β : Type*)
  /-- Leaf returning output `b`. -/
  | leaf (b : β)
  /-- Internal node querying `⟨ℓ, x⟩` and branching to `t₀` (`0`) or `t₁` (`1`). -/
  | node (ℓ : V → ZMod 2) (t₀ t₁ : ParityDecisionTree V β)

/-- Depth (maximum number of linear queries on any path) of a parity decision tree. -/
def ParityDecisionTree.depth {V β : Type*} : ParityDecisionTree V β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

@[simp] theorem ParityDecisionTree.depth_leaf {V β : Type*} (b : β) :
    (ParityDecisionTree.leaf (V := V) b).depth = 0 := by
  rw [ParityDecisionTree.depth]

@[simp] theorem ParityDecisionTree.depth_node {V β : Type*}
    (ℓ : V → ZMod 2) (t₀ t₁ : ParityDecisionTree V β) :
    (ParityDecisionTree.node ℓ t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rw [ParityDecisionTree.depth]

/-- Evaluate a parity decision tree on `x: V → ZMod 2`. -/
def ParityDecisionTree.eval {V β : Type*} [Fintype V] :
    ParityDecisionTree V β → (V → ZMod 2) → β
  | .leaf b, _ => b
  | .node ℓ t₀ t₁, x => if ℓ ⬝ᵥ x = 0 then t₀.eval x else t₁.eval x

@[simp] theorem ParityDecisionTree.eval_leaf {V β : Type*} [Fintype V]
    (b : β) (x : V → ZMod 2) :
    (ParityDecisionTree.leaf b).eval x = b := by
  rw [ParityDecisionTree.eval]

@[simp] theorem ParityDecisionTree.eval_node {V β : Type*} [Fintype V]
    (ℓ : V → ZMod 2) (t₀ t₁ : ParityDecisionTree V β) (x : V → ZMod 2) :
    (ParityDecisionTree.node ℓ t₀ t₁).eval x = if ℓ ⬝ᵥ x = 0 then t₀.eval x else t₁.eval x := by
  rw [ParityDecisionTree.eval]

/-- The affine subspace `A_T(x)` of inputs traversing the same path in `T` as `x`. -/
def ParityDecisionTree.pathAffine {V β : Type*} [Fintype V] :
    ParityDecisionTree V β → (V → ZMod 2) → AffineSubspace (ZMod 2) (V → ZMod 2)
  | .leaf _, _ => ⊤
  | .node ℓ t₀ t₁, x =>
    if ℓ ⬝ᵥ x = 0 then
      affineHyperplane ℓ 0 ⊓ t₀.pathAffine x
    else
      affineHyperplane ℓ 1 ⊓ t₁.pathAffine x

@[simp] theorem ParityDecisionTree.pathAffine_leaf {V β : Type*} [Fintype V]
    (b : β) (x : V → ZMod 2) :
    (ParityDecisionTree.leaf b).pathAffine x = ⊤ := by
  rw [ParityDecisionTree.pathAffine]

@[simp] theorem ParityDecisionTree.pathAffine_node {V β : Type*} [Fintype V]
    (ℓ : V → ZMod 2) (t₀ t₁ : ParityDecisionTree V β) (x : V → ZMod 2) :
    (ParityDecisionTree.node ℓ t₀ t₁).pathAffine x =
      if ℓ ⬝ᵥ x = 0 then affineHyperplane ℓ 0 ⊓ t₀.pathAffine x
      else affineHyperplane ℓ 1 ⊓ t₁.pathAffine x := by
  rw [ParityDecisionTree.pathAffine]

theorem ParityDecisionTree.mem_pathAffine {V β : Type*} [Fintype V]
    (T : ParityDecisionTree V β) (x : V → ZMod 2) :
    x ∈ T.pathAffine x := by
  induction T with
  | leaf _ => trivial
  | node ℓ t₀ t₁ ih₀ ih₁ =>
    rw [ParityDecisionTree.pathAffine_node]
    split_ifs with h
    · exact ⟨h, ih₀⟩
    · refine ⟨?_, ih₁⟩
      change ℓ ⬝ᵥ x = 1
      generalize ℓ ⬝ᵥ x = a at h ⊢
      fin_cases a
      · exact absurd rfl h
      · rfl

/-- The affine subspace `T_j(x)` corresponding to the first `j` linear queries made by `T`
on `x`. -/
def ParityDecisionTree.pathAffineUpTo {V β : Type*} [Fintype V] :
    ParityDecisionTree V β → (V → ZMod 2) → ℕ → AffineSubspace (ZMod 2) (V → ZMod 2)
  | _, _, 0 => ⊤
  | .leaf _, _, _ + 1 => ⊤
  | .node ℓ t₀ t₁, x, j + 1 =>
    if ℓ ⬝ᵥ x = 0 then
      affineHyperplane ℓ 0 ⊓ t₀.pathAffineUpTo x j
    else
      affineHyperplane ℓ 1 ⊓ t₁.pathAffineUpTo x j

theorem ParityDecisionTree.pathAffineUpTo_eq_pathAffine {V β : Type*} [Fintype V]
    (T : ParityDecisionTree V β) (x : V → ZMod 2) {j : ℕ} (hj : T.depth ≤ j) :
    T.pathAffineUpTo x j = T.pathAffine x := by
  induction T generalizing j with
  | leaf _ =>
    cases j <;> rfl
  | node ℓ t₀ t₁ ih₀ ih₁ =>
    cases j with
    | zero => simp [ParityDecisionTree.depth] at hj
    | succ j =>
      simp only [ParityDecisionTree.depth] at hj
      unfold ParityDecisionTree.pathAffineUpTo ParityDecisionTree.pathAffine
      split_ifs
      · rw [ih₀ (by omega)]
      · rw [ih₁ (by omega)]

end ParityDecisionTree

end CslibFrontier.Logics.Propositional.ResLin
