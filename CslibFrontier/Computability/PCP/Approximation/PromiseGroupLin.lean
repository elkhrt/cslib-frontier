/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Promise Linear Equations over Finite Groups: Folding, Averaging, and Tractability

Formalizes 3-variable promise linear equations (`3-LIN`) parameterized by a subgroup homomorphism
`φ : H₁ →* G₂` that extends to a homomorphism `G₁ →* G₂`, together with right-coset folding over
`φ`, cubic / cube-closed template conditions, a uniform-averaging bound over `Im(φ)` valid in
arbitrary (possibly non-abelian) finite groups, and polynomial-time (`PromiseP`) decision
procedures below the random-assignment threshold `1 / |Im(φ)|`.

## Main definitions

* `Cslib.Complexity.PromiseGroupLin.ExtendsToHom`: subgroup homomorphism extension property.
* `Cslib.Complexity.PromiseGroupLin.LinEq3`, `.ThreeLIN`: weighted 3-variable group equations and
  the gap promise problem `3-LIN(G₁, G₂, φ, c, s)`.
* `Cslib.Complexity.PromiseGroupLin.IsFolded`, `.foldMap`: coset-representative folding over `φ`.
* `Cslib.Complexity.PromiseGroupLin.IsCubicTemplate`, `.IsImageCubic`, `.IsCubeClosed`: cube-root
  closure conditions on `Im(φ)`.
* `Cslib.Complexity.PromiseGroupLin.unsatWeight`: total weight of equations without cube roots in
  `G₂`.

## Main results

* `Cslib.Complexity.PromiseGroupLin.foldMap_isFolded`, `.foldMap_proj`: folding preserves
  projections on `G₁` and enforces `φ`-equivariance.
* `Cslib.Complexity.PromiseGroupLin.uniformAvg_ge_of_nonUnsatisfiable`: every normalized
  non-unsatisfiable system admits an assignment in `Im(φ)` satisfying weight at least `1 / |Im(φ)|`
  when `IsCubeClosed φ` holds.
* `Cslib.Complexity.PromiseGroupLin.computableInPolyTime_unsatWeight`: polynomial-time computation
  of `unsatWeight` under the binary rational encoding `encRat`.
* `Cslib.Complexity.PromiseGroupLin.threeLIN_in_PromiseP_of_isImageCubic`: `PromiseP` membership
  for image-cubic templates when `s ≤ 1 / |Im(φ)|`.
* `Cslib.Complexity.PromiseGroupLin.threeLIN_in_PromiseP_of_isCubeClosed`: `PromiseP` membership
  for cube-closed templates when `s / c ≤ 1 / |Im(φ)|`.
-/

public section

namespace Cslib.Complexity.PromiseGroupLin

open Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

section Template

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- A subgroup homomorphism `φ : H₁ →* G₂` extends to a full homomorphism `G₁ →* G₂` when it is
the restriction of some group homomorphism `ψ : G₁ →* G₂`. -/
@[expose] def ExtendsToHom {H₁ : Subgroup G₁} (φ : H₁ →* G₂) : Prop :=
  ∃ ψ : G₁ →* G₂, ∀ h : H₁, ψ h = φ h

/-- Every homomorphism from the full group extends trivially. -/
theorem extendsToHom_of_top (φ : (⊤ : Subgroup G₁) →* G₂) : ExtendsToHom φ :=
  ⟨φ.comp
    { toFun := fun g => ⟨g, Subgroup.mem_top g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl },
    fun ⟨_, _⟩ => rfl⟩

/-- The image subgroup `Im(φ) ≤ G₂` of `φ : H₁ →* G₂`. -/
abbrev imSubgroup {H₁ : Subgroup G₁} (φ : H₁ →* G₂) : Subgroup G₂ :=
  φ.range

end Template

section Equations

/-- A weighted 3-variable linear equation `x^i y^j z^k = g` over variables indexed by `ℕ`, with
signs encoded as `Bool` (`true` for `+1`, `false` for `-1`), constant `rhs ∈ H₁`, and rational
`weight`. -/
@[ext]
structure LinEq3 {G₁ : Type*} [Group G₁] (H₁ : Subgroup G₁) where
  /-- First variable index. -/
  v₁ : ℕ
  /-- Second variable index. -/
  v₂ : ℕ
  /-- Third variable index. -/
  v₃ : ℕ
  /-- Sign of the first variable (`true` = `+1`, `false` = `-1`). -/
  s₁ : Bool
  /-- Sign of the second variable (`true` = `+1`, `false` = `-1`). -/
  s₂ : Bool
  /-- Sign of the third variable (`true` = `+1`, `false` = `-1`). -/
  s₃ : Bool
  /-- Constant right-hand side in `Dom(φ)`. -/
  rhs : H₁
  /-- Rational weight of the equation. -/
  weight : ℚ
  deriving DecidableEq

/-- Interpret a sign `Bool` on a group element (`true` = `g`, `false` = `g⁻¹`). -/
@[expose] def evalSign {G : Type*} [Group G] (s : Bool) (g : G) : G :=
  if s then g else g⁻¹

@[simp]
theorem evalSign_true {G : Type*} [Group G] (g : G) : evalSign true g = g := rfl

@[simp]
theorem evalSign_false {G : Type*} [Group G] (g : G) : evalSign false g = g⁻¹ := rfl

@[simp]
theorem map_evalSign {G₁ G₂ : Type*} [Group G₁] [Group G₂] (ψ : G₁ →* G₂) (s : Bool) (g : G₁) :
    ψ (evalSign s g) = evalSign s (ψ g) := by
  cases s <;> simp

namespace LinEq3

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H₁ : Subgroup G₁}

/-- Satisfaction of a 3-LIN equation in `G₁`. -/
@[expose] def Satisfies₁ (e : LinEq3 H₁) (f : ℕ → G₁) : Prop :=
  evalSign e.s₁ (f e.v₁) * evalSign e.s₂ (f e.v₂) * evalSign e.s₃ (f e.v₃) = (e.rhs : G₁)

/-- Satisfaction of a 3-LIN equation in `G₂`, interpreting the constant via `φ`. -/
@[expose] def Satisfies₂ (φ : H₁ →* G₂) (e : LinEq3 H₁) (f : ℕ → G₂) : Prop :=
  evalSign e.s₁ (f e.v₁) * evalSign e.s₂ (f e.v₂) * evalSign e.s₃ (f e.v₃) = φ e.rhs

instance instDecidableSatisfies₁ [DecidableEq G₁] (e : LinEq3 H₁) (f : ℕ → G₁) :
    Decidable (e.Satisfies₁ f) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableSatisfies₂ [DecidableEq G₂] (φ : H₁ →* G₂) (e : LinEq3 H₁) (f : ℕ → G₂) :
    Decidable (e.Satisfies₂ φ f) :=
  inferInstanceAs (Decidable (_ = _))

/-- An assignment `f` satisfying `e` in `G₁` pushes forward along any extension `ψ` of `φ`. -/
theorem satisfies₂_comp_of_satisfies₁ {φ : H₁ →* G₂} {ψ : G₁ →* G₂}
    (hψ : ∀ h : H₁, ψ h = φ h) {e : LinEq3 H₁} {f : ℕ → G₁} (hf : e.Satisfies₁ f) :
    e.Satisfies₂ φ (ψ ∘ f) := by
  simp only [Satisfies₂, Function.comp_apply, ← map_evalSign, ← map_mul, ← hψ e.rhs]
  exact congrArg ψ hf

end LinEq3

end Equations

section System

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H₁ : Subgroup G₁}

/-- Total rational weight of a system of 3-LIN equations. -/
@[expose] def totalWeight (sys : List (LinEq3 H₁)) : ℚ :=
  (sys.map LinEq3.weight).sum

/-- A system is normalized when weights are nonnegative and sum to `1`. -/
@[expose] def IsNormalized (sys : List (LinEq3 H₁)) : Prop :=
  (∀ e ∈ sys, 0 ≤ e.weight) ∧ totalWeight sys = 1

/-- Total weight of equations satisfied in `G₁` by assignment `f`. -/
@[expose] def satWeight₁ [DecidableEq G₁] (sys : List (LinEq3 H₁)) (f : ℕ → G₁) : ℚ :=
  (sys.map fun e => if e.Satisfies₁ f then e.weight else 0).sum

/-- Total weight of equations satisfied in `G₂` (with constants mapped by `φ`) by `f`. -/
@[expose] def satWeight₂ [DecidableEq G₂] (φ : H₁ →* G₂) (sys : List (LinEq3 H₁))
    (f : ℕ → G₂) : ℚ :=
  (sys.map fun e => if e.Satisfies₂ φ f then e.weight else 0).sum

theorem satWeight₁_le_satWeight₂_comp [DecidableEq G₁] [DecidableEq G₂] {φ : H₁ →* G₂}
    {ψ : G₁ →* G₂} (hψ : ∀ h : H₁, ψ h = φ h) {sys : List (LinEq3 H₁)}
    (hnn : ∀ e ∈ sys, 0 ≤ e.weight) (f : ℕ → G₁) :
    satWeight₁ sys f ≤ satWeight₂ φ sys (ψ ∘ f) := by
  unfold satWeight₁ satWeight₂
  induction sys with
  | nil => simp
  | cons e sys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hrest := ih (fun e' he' => hnn e' (List.mem_cons_of_mem _ he'))
    split_ifs with h1 h2 h2
    · linarith
    · exact False.elim (h2 (LinEq3.satisfies₂_comp_of_satisfies₁ hψ h1))
    · have := hnn e List.mem_cons_self; linarith
    · linarith

end System

section PromiseProblem

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [DecidableEq G₁] [DecidableEq G₂]

/-- Binary encoding of a single 3-LIN equation `LinEq3 H₁`. -/
@[expose] noncomputable def encLinEq3 [Finite G₁] (H₁ : Subgroup G₁) : LinEq3 H₁ ↪ List Bool where
  toFun e := encPair (encPair encNat (encPair encNat encNat))
    (encPair (encPair encBool (encPair encBool encBool))
      (encPair (encFinite H₁) encRat))
    ((e.v₁, e.v₂, e.v₃), (e.s₁, e.s₂, e.s₃), (e.rhs, e.weight))
  inj' a b h := by
    have h1 := (encPair (encPair encNat (encPair encNat encNat))
      (encPair (encPair encBool (encPair encBool encBool))
        (encPair (encFinite H₁) encRat))).injective h
    rcases Prod.mk.inj h1 with ⟨hv, hrest⟩
    rcases Prod.mk.inj hv with ⟨hv1, hv23⟩
    rcases Prod.mk.inj hv23 with ⟨hv2, hv3⟩
    rcases Prod.mk.inj hrest with ⟨hs, hrw⟩
    rcases Prod.mk.inj hs with ⟨hs1, hs23⟩
    rcases Prod.mk.inj hs23 with ⟨hs2, hs3⟩
    rcases Prod.mk.inj hrw with ⟨hrhs, hw⟩
    exact LinEq3.ext hv1 hv2 hv3 hs1 hs2 hs3 hrhs hw

/-- Framed list encoding of a weighted 3-LIN system over `H₁`. -/
@[expose] noncomputable def encThreeLIN [Finite G₁] (H₁ : Subgroup G₁) :
    List (LinEq3 H₁) ↪ List Bool :=
  encList (encLinEq3 H₁)

/-- The promise problem `3-LIN(G₁, G₂, φ, c, s)`: accept normalized systems `c`-satisfiable in
`G₁`, and reject normalized systems strictly less than `s`-satisfiable in `G₂`. -/
@[expose] def ThreeLIN (H₁ : Subgroup G₁) (φ : H₁ →* G₂) (hExt : ExtendsToHom φ)
    (c s : ℝ) (hs : s ≤ c) : PromiseProblem (List (LinEq3 H₁)) where
  yes := {sys | IsNormalized sys ∧ ∃ f : ℕ → G₁, c ≤ (satWeight₁ sys f : ℝ)}
  no := {sys | IsNormalized sys ∧ ∀ f : ℕ → G₂, (satWeight₂ φ sys f : ℝ) < s}
  disjoint := Set.disjoint_left.2 fun sys ⟨hnorm, f, hf⟩ ⟨_, hno⟩ => by
    obtain ⟨ψ, hψ⟩ := hExt
    have hle : (satWeight₁ sys f : ℝ) ≤ (satWeight₂ φ sys (ψ ∘ f) : ℝ) := by
      exact_mod_cast satWeight₁_le_satWeight₂_comp hψ hnorm.1 f
    linarith [hno (ψ ∘ f)]

end PromiseProblem

section Folding

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Left diagonal multiplication of `h ∈ H₁` on `g : N → G₁`: `(h • g)(n) = h * g(n)`. -/
@[expose] def constMul {N : Type*} (H₁ : Subgroup G₁) (h : H₁) (g : N → G₁) : N → G₁ :=
  fun n => (h : G₁) * g n

/-- Right coset relation on `N → G₁` under `constMul H₁`. -/
@[expose] def cosetRel (N : Type*) (H₁ : Subgroup G₁) (a b : N → G₁) : Prop :=
  ∃ h : H₁, a = constMul H₁ h b

/-- A function `f : (N → G₁) → G₂` is folded over `φ : H₁ →* G₂` when
`f (h • g) = φ h * f g` for all `h ∈ H₁` and `g : N → G₁`. -/
@[expose] def IsFolded {N : Type*} {H₁ : Subgroup G₁} (φ : H₁ →* G₂) (f : (N → G₁) → G₂) : Prop :=
  ∀ (h : H₁) (g : N → G₁), f (constMul H₁ h g) = φ h * f g

theorem cosetRel_refl (N : Type*) (H₁ : Subgroup G₁) (a : N → G₁) : cosetRel N H₁ a a :=
  ⟨1, by ext n; simp [constMul]⟩

theorem cosetRel_symm {N : Type*} {H₁ : Subgroup G₁} {a b : N → G₁}
    (hab : cosetRel N H₁ a b) : cosetRel N H₁ b a := by
  obtain ⟨h, rfl⟩ := hab
  exact ⟨h⁻¹, by ext n; simp [constMul]⟩

theorem cosetRel_trans {N : Type*} {H₁ : Subgroup G₁} {a b c : N → G₁}
    (hab : cosetRel N H₁ a b) (hbc : cosetRel N H₁ b c) : cosetRel N H₁ a c := by
  obtain ⟨h₁, rfl⟩ := hab
  obtain ⟨h₂, rfl⟩ := hbc
  exact ⟨h₁ * h₂, by ext n; simp [constMul, mul_assoc]⟩

/-- Right coset setoid on `N → G₁` for the diagonal action of `H₁`. -/
@[expose] def cosetSetoid (N : Type*) (H₁ : Subgroup G₁) : Setoid (N → G₁) where
  r := cosetRel N H₁
  iseqv := ⟨cosetRel_refl N H₁, cosetRel_symm, cosetRel_trans⟩

/-- Chosen representative of the right coset `H₁ g` in `N → G₁`. -/
noncomputable def cosetRep {N : Type*} (H₁ : Subgroup G₁) (g : N → G₁) : N → G₁ :=
  Quotient.out (Quotient.mk (cosetSetoid N H₁) g)

private theorem cosetRep_rel {N : Type*} (H₁ : Subgroup G₁) (g : N → G₁) :
    cosetRel N H₁ (cosetRep H₁ g) g :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (cosetSetoid N H₁) g))

private theorem cosetRep_constMul {N : Type*} (H₁ : Subgroup G₁) (h : H₁) (g : N → G₁) :
    cosetRep H₁ (constMul H₁ h g) = cosetRep H₁ g := by
  unfold cosetRep
  have hmk : Quotient.mk (cosetSetoid N H₁) (constMul H₁ h g) =
      Quotient.mk (cosetSetoid N H₁) g :=
    Quotient.sound ⟨h, rfl⟩
  rw [hmk]

/-- The element `h_g ∈ H₁` satisfying `g† = h_g • g`. -/
noncomputable def cosetFactor {N : Type*} (H₁ : Subgroup G₁) (g : N → G₁) : H₁ :=
  (cosetRep_rel H₁ g).choose

private theorem cosetRep_eq_constMul {N : Type*} (H₁ : Subgroup G₁) (g : N → G₁) :
    cosetRep H₁ g = constMul H₁ (cosetFactor H₁ g) g :=
  (cosetRep_rel H₁ g).choose_spec

private theorem cosetFactor_constMul {N : Type*} [Nonempty N] (H₁ : Subgroup G₁)
    (h : H₁) (g : N → G₁) :
    cosetFactor H₁ (constMul H₁ h g) * h = cosetFactor H₁ g := by
  obtain ⟨n₀⟩ := ‹Nonempty N›
  have h1 := congrFun (cosetRep_eq_constMul H₁ (constMul H₁ h g)) n₀
  have h2 := congrFun (cosetRep_eq_constMul H₁ g) n₀
  rw [cosetRep_constMul] at h1
  simp only [constMul] at h1 h2
  have heq : ((cosetFactor H₁ (constMul H₁ h g) * h : H₁) : G₁) * g n₀ =
      (cosetFactor H₁ g : G₁) * g n₀ := by
    simpa [Subgroup.coe_mul, mul_assoc] using h1.symm.trans h2
  exact Subtype.ext (mul_right_cancel heq)

/-- Folding of `f : (N → G₁) → G₂` over `φ : H₁ →* G₂`. -/
noncomputable def foldMap {N : Type*} {H₁ : Subgroup G₁} (φ : H₁ →* G₂) (f : (N → G₁) → G₂)
    (g : N → G₁) : G₂ :=
  (φ (cosetFactor H₁ g))⁻¹ * f (cosetRep H₁ g)

theorem foldMap_isFolded {N : Type*} [Nonempty N] {H₁ : Subgroup G₁} (φ : H₁ →* G₂)
    (f : (N → G₁) → G₂) : IsFolded φ (foldMap φ f) := by
  intro h g
  unfold foldMap
  rw [cosetRep_constMul]
  have hfac : cosetFactor H₁ (constMul H₁ h g) = cosetFactor H₁ g * h⁻¹ := by
    rw [← cosetFactor_constMul H₁ h g, mul_inv_cancel_right]
  rw [hfac, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]

theorem foldMap_proj {N : Type*} (H₁ : Subgroup G₁) (n₀ : N) (g : N → G₁) :
    foldMap (Subgroup.subtype H₁) (fun x : N → G₁ => x n₀) g = g n₀ := by
  unfold foldMap
  have h := congrFun (cosetRep_eq_constMul H₁ g) n₀
  simp only [constMul, Subgroup.coe_subtype] at h ⊢
  rw [h, inv_mul_cancel_left]

end Folding

section Cubic

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Every element `h ∈ Im(φ)` has a cube root in the ambient group `G₂`. -/
@[expose] def IsCubicTemplate {H₁ : Subgroup G₁} (φ : H₁ →* G₂) : Prop :=
  ∀ h ∈ φ.range, ∃ g : G₂, g ^ 3 = h

/-- Every element `h ∈ Im(φ)` has a cube root inside `Im(φ)` itself. -/
@[expose] def IsImageCubic {H₁ : Subgroup G₁} (φ : H₁ →* G₂) : Prop :=
  ∀ h ∈ φ.range, ∃ g ∈ φ.range, g ^ 3 = h

/-- Every element of `Im(φ)` that possesses a cube root in `G₂` already possesses one in
`Im(φ)`. -/
@[expose] def IsCubeClosed {H₁ : Subgroup G₁} (φ : H₁ →* G₂) : Prop :=
  ∀ h ∈ φ.range, (∃ g : G₂, g ^ 3 = h) → ∃ g ∈ φ.range, g ^ 3 = h

theorem isImageCubic_iff_isCubic_and_isCubeClosed {H₁ : Subgroup G₁} (φ : H₁ →* G₂) :
    IsImageCubic φ ↔ IsCubicTemplate φ ∧ IsCubeClosed φ :=
  ⟨fun h => ⟨fun y hy => let ⟨g, _, hg⟩ := h y hy; ⟨g, hg⟩, fun y hy _ => h y hy⟩,
    fun ⟨hc, hcl⟩ y hy => hcl y hy (hc y hy)⟩

/-- An equation is unsatisfiable over `G₂` when it is of the form `x^3 = h` or `x^{-3} = h` and
`φ h` has no cube root in `G₂`. -/
@[expose] def LinEq3.IsUnsatisfiable {H₁ : Subgroup G₁} (φ : H₁ →* G₂) (e : LinEq3 H₁) : Prop :=
  e.v₁ = e.v₂ ∧ e.v₂ = e.v₃ ∧ e.s₁ = e.s₂ ∧ e.s₂ = e.s₃ ∧ ∀ g : G₂, g ^ 3 ≠ φ e.rhs

/-- Executable check for `LinEq3.IsUnsatisfiable` when `G₂` is finite. -/
@[expose] def LinEq3.isUnsatisfiable [Fintype G₂] [DecidableEq G₂] {H₁ : Subgroup G₁}
    (φ : H₁ →* G₂) (e : LinEq3 H₁) : Bool :=
  decide (e.v₁ = e.v₂ ∧ e.v₂ = e.v₃ ∧ e.s₁ = e.s₂ ∧ e.s₂ = e.s₃ ∧
    ∀ g : G₂, g ^ 3 ≠ φ e.rhs)

@[simp]
theorem LinEq3.isUnsatisfiable_eq_true [Fintype G₂] [DecidableEq G₂] {H₁ : Subgroup G₁}
    (φ : H₁ →* G₂) (e : LinEq3 H₁) :
    e.isUnsatisfiable φ = true ↔ e.IsUnsatisfiable φ := by
  simp [LinEq3.isUnsatisfiable, LinEq3.IsUnsatisfiable]

theorem LinEq3.not_satisfies₂_of_isUnsatisfiable {H₁ : Subgroup G₁} {φ : H₁ →* G₂}
    {e : LinEq3 H₁} (he : e.IsUnsatisfiable φ) (f : ℕ → G₂) : ¬ e.Satisfies₂ φ f := by
  intro hsat
  rcases he with ⟨hv12, hv23, hs12, hs23, hno⟩
  simp only [LinEq3.Satisfies₂, ← hv12, ← hv23, ← hs12, ← hs23] at hsat
  cases hs : e.s₁
  · simp only [hs, evalSign_false] at hsat
    have hcube : (f e.v₁)⁻¹ ^ 3 = φ e.rhs := by
      simpa [pow_three, mul_assoc] using hsat
    exact hno _ hcube
  · simp only [hs, evalSign_true] at hsat
    have hcube : (f e.v₁) ^ 3 = φ e.rhs := by
      simpa [pow_three, mul_assoc] using hsat
    exact hno _ hcube

end Cubic

section UniformAveraging

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H₁ : Subgroup G₁} (φ : H₁ →* G₂)

private def splitAt {N : ℕ} {H : Type*} (i₀ : Fin N) :
    (Fin N → H) ≃ H × ({j : Fin N // j ≠ i₀} → H) where
  toFun f := (f i₀, fun j => f j.1)
  invFun p j := if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
  left_inv f := by ext j; dsimp only; split_ifs with h <;> simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j; simp [j.2]

private def extAssign {N : ℕ} (f : Fin N → imSubgroup φ) (n : ℕ) : G₂ :=
  if h : n < N then (f ⟨n, h⟩ : G₂) else 1

private theorem extAssign_mem_im {N : ℕ} (f : Fin N → imSubgroup φ) (n : ℕ) :
    extAssign φ f n ∈ imSubgroup φ := by
  unfold extAssign
  split_ifs
  · exact (f _).2
  · exact Subgroup.one_mem _

private theorem extAssign_splitAt_ne {N : ℕ} {i₀ : Fin N}
    (x : imSubgroup φ) (rest : {j : Fin N // j ≠ i₀} → imSubgroup φ)
    {n : ℕ} (hn : n < N) (hne : n ≠ i₀.1) :
    extAssign φ ((splitAt i₀).symm (x, rest)) n =
      extAssign φ ((splitAt i₀).symm (1, rest)) n := by
  have hfi : (⟨n, hn⟩ : Fin N) ≠ i₀ := fun h => hne (congrArg Fin.val h)
  simp only [extAssign, hn, ↓reduceDIte, splitAt, Equiv.coe_fn_symm_mk]
  congr 1
  simp only [hfi, ↓reduceDIte]

private theorem exists_solve_at_var {N : ℕ} (hcl : IsCubeClosed φ) (e : LinEq3 H₁)
    (hv1 : e.v₁ < N) (hv2 : e.v₂ < N) (hv3 : e.v₃ < N) (hnu : ¬ e.IsUnsatisfiable φ) :
    ∃ i₀ : Fin N, ∀ rest : {j : Fin N // j ≠ i₀} → imSubgroup φ,
      ∃ x : imSubgroup φ, e.Satisfies₂ φ (extAssign φ ((splitAt i₀).symm (x, rest))) := by
  by_cases h1 : e.v₁ ≠ e.v₂ ∧ e.v₁ ≠ e.v₃
  · refine ⟨⟨e.v₁, hv1⟩, fun rest => ?_⟩
    let f0 := (splitAt (⟨e.v₁, hv1⟩ : Fin N)).symm (1, rest)
    let c₂ : imSubgroup φ := ⟨evalSign e.s₂ (extAssign φ f0 e.v₂), by
      cases e.s₂
      · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₂)
      · exact extAssign_mem_im φ f0 e.v₂⟩
    let c₃ : imSubgroup φ := ⟨evalSign e.s₃ (extAssign φ f0 e.v₃), by
      cases e.s₃
      · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₃)
      · exact extAssign_mem_im φ f0 e.v₃⟩
    let rhsH : imSubgroup φ := ⟨φ e.rhs, e.rhs, rfl⟩
    let x₀ : imSubgroup φ :=
      if e.s₁ then rhsH * (c₂ * c₃)⁻¹ else (rhsH * (c₂ * c₃)⁻¹)⁻¹
    refine ⟨x₀, ?_⟩
    have h2 : extAssign φ ((splitAt (⟨e.v₁, hv1⟩ : Fin N)).symm (x₀, rest)) e.v₂ =
        extAssign φ f0 e.v₂ :=
      extAssign_splitAt_ne φ x₀ rest hv2 h1.1.symm
    have h3 : extAssign φ ((splitAt (⟨e.v₁, hv1⟩ : Fin N)).symm (x₀, rest)) e.v₃ =
        extAssign φ f0 e.v₃ :=
      extAssign_splitAt_ne φ x₀ rest hv3 h1.2.symm
    have h1v : extAssign φ ((splitAt (⟨e.v₁, hv1⟩ : Fin N)).symm (x₀, rest)) e.v₁ = x₀ := by
      simp [extAssign, hv1, splitAt]
    simp only [LinEq3.Satisfies₂, h1v, h2, h3]
    cases hs : e.s₁ <;> cases hs2 : e.s₂ <;> cases hs3 : e.s₃ <;>
      simp [x₀, hs, hs2, hs3, c₂, c₃, rhsH, mul_assoc]
  · by_cases h2 : e.v₂ ≠ e.v₁ ∧ e.v₂ ≠ e.v₃
    · refine ⟨⟨e.v₂, hv2⟩, fun rest => ?_⟩
      let f0 := (splitAt (⟨e.v₂, hv2⟩ : Fin N)).symm (1, rest)
      let c₁ : imSubgroup φ := ⟨evalSign e.s₁ (extAssign φ f0 e.v₁), by
        cases e.s₁
        · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₁)
        · exact extAssign_mem_im φ f0 e.v₁⟩
      let c₃ : imSubgroup φ := ⟨evalSign e.s₃ (extAssign φ f0 e.v₃), by
        cases e.s₃
        · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₃)
        · exact extAssign_mem_im φ f0 e.v₃⟩
      let rhsH : imSubgroup φ := ⟨φ e.rhs, e.rhs, rfl⟩
      let tgt : imSubgroup φ := c₁⁻¹ * rhsH * c₃⁻¹
      let x₀ : imSubgroup φ := if e.s₂ then tgt else tgt⁻¹
      refine ⟨x₀, ?_⟩
      have h1' : extAssign φ ((splitAt (⟨e.v₂, hv2⟩ : Fin N)).symm (x₀, rest)) e.v₁ =
          extAssign φ f0 e.v₁ :=
        extAssign_splitAt_ne φ x₀ rest hv1 h2.1.symm
      have h3' : extAssign φ ((splitAt (⟨e.v₂, hv2⟩ : Fin N)).symm (x₀, rest)) e.v₃ =
          extAssign φ f0 e.v₃ :=
        extAssign_splitAt_ne φ x₀ rest hv3 h2.2.symm
      have h2v : extAssign φ ((splitAt (⟨e.v₂, hv2⟩ : Fin N)).symm (x₀, rest)) e.v₂ = x₀ := by
        simp [extAssign, hv2, splitAt]
      simp only [LinEq3.Satisfies₂, h1', h2v, h3']
      cases hs : e.s₂ <;> cases hs1 : e.s₁ <;> cases hs3 : e.s₃ <;>
        simp [x₀, hs, hs1, hs3, tgt, c₁, c₃, rhsH, mul_assoc]
    · by_cases h3 : e.v₃ ≠ e.v₁ ∧ e.v₃ ≠ e.v₂
      · refine ⟨⟨e.v₃, hv3⟩, fun rest => ?_⟩
        let f0 := (splitAt (⟨e.v₃, hv3⟩ : Fin N)).symm (1, rest)
        let c₁ : imSubgroup φ := ⟨evalSign e.s₁ (extAssign φ f0 e.v₁), by
          cases e.s₁
          · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₁)
          · exact extAssign_mem_im φ f0 e.v₁⟩
        let c₂ : imSubgroup φ := ⟨evalSign e.s₂ (extAssign φ f0 e.v₂), by
          cases e.s₂
          · exact Subgroup.inv_mem _ (extAssign_mem_im φ f0 e.v₂)
          · exact extAssign_mem_im φ f0 e.v₂⟩
        let rhsH : imSubgroup φ := ⟨φ e.rhs, e.rhs, rfl⟩
        let tgt : imSubgroup φ := (c₁ * c₂)⁻¹ * rhsH
        let x₀ : imSubgroup φ := if e.s₃ then tgt else tgt⁻¹
        refine ⟨x₀, ?_⟩
        have h1' : extAssign φ ((splitAt (⟨e.v₃, hv3⟩ : Fin N)).symm (x₀, rest)) e.v₁ =
            extAssign φ f0 e.v₁ :=
          extAssign_splitAt_ne φ x₀ rest hv1 h3.1.symm
        have h2' : extAssign φ ((splitAt (⟨e.v₃, hv3⟩ : Fin N)).symm (x₀, rest)) e.v₂ =
            extAssign φ f0 e.v₂ :=
          extAssign_splitAt_ne φ x₀ rest hv2 h3.2.symm
        have h3v : extAssign φ ((splitAt (⟨e.v₃, hv3⟩ : Fin N)).symm (x₀, rest)) e.v₃ = x₀ := by
          simp [extAssign, hv3, splitAt]
        simp only [LinEq3.Satisfies₂, h1', h2', h3v]
        cases hs : e.s₃ <;> cases hs1 : e.s₁ <;> cases hs2 : e.s₂ <;>
          simp [x₀, hs, hs1, hs2, tgt, c₁, c₂, rhsH, mul_assoc]
      · have hv12 : e.v₁ = e.v₂ := by omega
        have hv23 : e.v₂ = e.v₃ := by omega
        refine ⟨⟨e.v₁, hv1⟩, fun _ => ?_⟩
        let rhsH : imSubgroup φ := ⟨φ e.rhs, e.rhs, rfl⟩
        cases hs1 : e.s₁ <;> cases hs2 : e.s₂ <;> cases hs3 : e.s₃
        · have hcube : ∃ g : G₂, g ^ 3 = φ e.rhs := by
            by_contra hnone
            push Not at hnone
            exact hnu ⟨hv12, hv23, by simp [hs1, hs2], by simp [hs2, hs3], hnone⟩
          obtain ⟨g, hg, hg3⟩ := hcl (φ e.rhs) ⟨e.rhs, rfl⟩ hcube
          refine ⟨⟨g, hg⟩⁻¹, ?_⟩
          simp only [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, ↓reduceDIte, splitAt,
            Equiv.coe_fn_symm_mk, hs1, hs2, hs3, evalSign_false, Subgroup.coe_inv, inv_inv]
          simpa [pow_three, mul_assoc] using hg3
        · refine ⟨rhsH⁻¹, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · refine ⟨rhsH⁻¹, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · refine ⟨rhsH, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · refine ⟨rhsH⁻¹, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · refine ⟨rhsH, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · refine ⟨rhsH, ?_⟩
          simp [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, splitAt, hs1, hs2, hs3, rhsH]
        · have hcube : ∃ g : G₂, g ^ 3 = φ e.rhs := by
            by_contra hnone
            push Not at hnone
            exact hnu ⟨hv12, hv23, by simp [hs1, hs2], by simp [hs2, hs3], hnone⟩
          obtain ⟨g, hg, hg3⟩ := hcl (φ e.rhs) ⟨e.rhs, rfl⟩ hcube
          refine ⟨⟨g, hg⟩, ?_⟩
          simp only [LinEq3.Satisfies₂, ← hv23, ← hv12, extAssign, hv1, ↓reduceDIte, splitAt,
            Equiv.coe_fn_symm_mk, hs1, hs2, hs3, evalSign_true]
          simpa [pow_three, mul_assoc] using hg3

private theorem le_foldr_max {l : List ℕ} {m : ℕ} (hm : m ∈ l) : m ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hm
  | cons a xs ih =>
    rcases List.mem_cons.1 hm with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem single_le_sum_ite_one {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] {x₀ : α} (hx₀ : P x₀) :
    (1 : ℚ) ≤ ∑ x : α, if P x then (1 : ℚ) else 0 := by
  have h0 : ∀ x ∈ (Finset.univ : Finset α), (0 : ℚ) ≤ if P x then 1 else 0 := fun x _ => by
    by_cases h : P x <;> simp [h]
  have h1 := Finset.single_le_sum h0 (Finset.mem_univ x₀)
  simpa only [hx₀, ↓reduceIte] using h1

private theorem sum_const_le_sum {β : Type*} [Fintype β] {f : β → ℚ}
    (h : ∀ b : β, 1 ≤ f b) : (Fintype.card β : ℚ) ≤ ∑ b : β, f b := by
  have hcard : (Fintype.card β : ℚ) = ∑ _ : β, (1 : ℚ) := by simp
  rw [hcard]
  exact Finset.sum_le_sum fun b _ => h b

private theorem card_fin_fun_splitAt {α : Type*} [Fintype α] {N : ℕ} (i₀ : Fin N)
    [DecidablePred (fun j : Fin N => j ≠ i₀)] :
    Fintype.card (Fin N → α) = Fintype.card α * Fintype.card ({j : Fin N // j ≠ i₀} → α) := by
  classical
  rw [Fintype.card_congr (splitAt (H := α) i₀), Fintype.card_prod]

private theorem uniformAvg_single [DecidableEq G₂] [Fintype (imSubgroup φ)]
    (hcl : IsCubeClosed φ) (N : ℕ)
    (e : LinEq3 H₁) (hv1 : e.v₁ < N) (hv2 : e.v₂ < N) (hv3 : e.v₃ < N)
    (hnu : ¬ e.IsUnsatisfiable φ) :
    (Fintype.card (Fin N → imSubgroup φ) : ℚ) / (Fintype.card (imSubgroup φ) : ℚ) ≤
      ∑ f : Fin N → imSubgroup φ, if e.Satisfies₂ φ (extAssign φ f) then (1 : ℚ) else 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_solve_at_var φ hcl e hv1 hv2 hv3 hnu
  have hbij : (∑ f : Fin N → imSubgroup φ, if e.Satisfies₂ φ (extAssign φ f) then (1 : ℚ) else 0) =
      ∑ rest : {j : Fin N // j ≠ i₀} → imSubgroup φ, ∑ x : imSubgroup φ,
        if e.Satisfies₂ φ (extAssign φ ((splitAt i₀).symm (x, rest))) then (1 : ℚ) else 0 := by
    rw [← Equiv.sum_comp (splitAt i₀).symm, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hbij]
  have hinner (rest : {j : Fin N // j ≠ i₀} → imSubgroup φ) :
      (1 : ℚ) ≤ ∑ x : imSubgroup φ,
        if e.Satisfies₂ φ (extAssign φ ((splitAt i₀).symm (x, rest))) then (1 : ℚ) else 0 := by
    obtain ⟨x₀, hx₀⟩ := hi₀ rest
    exact single_le_sum_ite_one _ hx₀
  have hsum1 : (Fintype.card ({j : Fin N // j ≠ i₀} → imSubgroup φ) : ℚ) ≤
      ∑ rest : {j : Fin N // j ≠ i₀} → imSubgroup φ, ∑ x : imSubgroup φ,
        if e.Satisfies₂ φ (extAssign φ ((splitAt i₀).symm (x, rest))) then (1 : ℚ) else 0 :=
    sum_const_le_sum hinner
  have hcard : Fintype.card (Fin N → imSubgroup φ) =
      Fintype.card (imSubgroup φ) * Fintype.card ({j : Fin N // j ≠ i₀} → imSubgroup φ) :=
    card_fin_fun_splitAt i₀
  have hpos : (Fintype.card (imSubgroup φ) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := imSubgroup φ)).ne'
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum1 (Nat.cast_nonneg _))
  rw [hcard]
  push_cast
  ring_nf
  exact le_rfl

private theorem uniformAvg_fin [Finite G₂] [DecidableEq G₂] (hcl : IsCubeClosed φ)
    (N : ℕ) (sys : List (LinEq3 H₁)) (hltN : ∀ e ∈ sys, e.v₁ < N ∧ e.v₂ < N ∧ e.v₃ < N)
    (hnn : ∀ e ∈ sys, 0 ≤ e.weight) (hnu : ∀ e ∈ sys, ¬ e.IsUnsatisfiable φ) :
    ∃ f : ℕ → imSubgroup φ,
      (totalWeight sys : ℝ) / (Nat.card (imSubgroup φ) : ℝ) ≤
        (satWeight₂ φ sys (fun n => (f n : G₂)) : ℝ) := by
  classical
  have _ : Fintype (imSubgroup φ) := Fintype.ofFinite _
  have hsum_all : (Fintype.card (Fin N → imSubgroup φ) : ℚ) *
        (totalWeight sys / Fintype.card (imSubgroup φ)) ≤
      ∑ f : Fin N → imSubgroup φ, satWeight₂ φ sys (extAssign φ f) := by
    have hswap : (∑ f : Fin N → imSubgroup φ, satWeight₂ φ sys (extAssign φ f)) =
        (sys.map fun e => e.weight *
          ∑ f : Fin N → imSubgroup φ,
            if e.Satisfies₂ φ (extAssign φ f) then (1 : ℚ) else 0).sum := by
      clear hltN hnu hnn
      induction sys with
      | nil => simp [satWeight₂]
      | cons e rest ih =>
        simp only [satWeight₂, List.map_cons, List.sum_cons] at ih ⊢
        rw [Finset.sum_add_distrib, ih, add_left_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    rw [hswap]
    have hterm : (totalWeight sys / Fintype.card (imSubgroup φ)) *
          (Fintype.card (Fin N → imSubgroup φ) : ℚ) =
        (sys.map fun e => e.weight *
          ((Fintype.card (Fin N → imSubgroup φ) : ℚ) / Fintype.card (imSubgroup φ))).sum := by
      unfold totalWeight
      clear hswap hltN hnu hnn
      induction sys with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [← ih]
        ring
    rw [mul_comm, hterm]
    clear hswap hterm
    induction sys with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have ⟨hv1, hv2, hv3⟩ := hltN e List.mem_cons_self
      have hsing := uniformAvg_single φ hcl N e hv1 hv2 hv3 (hnu e List.mem_cons_self)
      have h1 := mul_le_mul_of_nonneg_left hsing (hnn e List.mem_cons_self)
      have h2 := ih (fun e' he' => hltN e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hnn e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => hnu e' (List.mem_cons_of_mem _ he'))
      exact add_le_add h1 h2
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin N → imSubgroup φ,
      totalWeight sys / Fintype.card (imSubgroup φ) ≤ satWeight₂ φ sys (extAssign φ f₀) := by
    by_contra hno
    push Not at hno
    have hlt : (∑ f : Fin N → imSubgroup φ, satWeight₂ φ sys (extAssign φ f)) <
        ∑ _f : Fin N → imSubgroup φ, (totalWeight sys / Fintype.card (imSubgroup φ)) :=
      Finset.sum_lt_sum (fun f _ => (hno f).le)
        ⟨fun _ => 1, Finset.mem_univ _, hno _⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  refine ⟨fun n => if h : n < N then f₀ ⟨n, h⟩ else 1, ?_⟩
  have heq : (fun n => ((if h : n < N then f₀ ⟨n, h⟩ else (1 : imSubgroup φ) : imSubgroup φ) :
      G₂)) = extAssign φ f₀ := by
    funext n
    unfold extAssign
    split_ifs <;> rfl
  rw [heq, Nat.card_eq_fintype_card]
  exact_mod_cast hf₀

/-- Every nonnegative system without unsatisfiable equations satisfies at least a `1 / |Im(φ)|`
fraction of its total weight on some `Im(φ)`-valued assignment when `φ` is cube-closed. -/
theorem uniformAvg_ge_of_nonUnsatisfiable [Finite G₂] [DecidableEq G₂] (hcl : IsCubeClosed φ)
    (sys : List (LinEq3 H₁)) (hnn : ∀ e ∈ sys, 0 ≤ e.weight)
    (hnu : ∀ e ∈ sys, ¬ e.IsUnsatisfiable φ) :
    ∃ f : ℕ → imSubgroup φ,
      (totalWeight sys : ℝ) / (Nat.card (imSubgroup φ) : ℝ) ≤
        (satWeight₂ φ sys (fun n => (f n : G₂)) : ℝ) := by
  let N : ℕ := (sys.map fun e => max e.v₁ (max e.v₂ e.v₃)).foldr max 0 + 1
  have hltN : ∀ e ∈ sys, e.v₁ < N ∧ e.v₂ < N ∧ e.v₃ < N := fun e he => by
    have hm : max e.v₁ (max e.v₂ e.v₃) ≤
        (sys.map fun e => max e.v₁ (max e.v₂ e.v₃)).foldr max 0 :=
      le_foldr_max (List.mem_map.2 ⟨e, he, rfl⟩)
    dsimp only [N]
    omega
  exact uniformAvg_fin φ hcl N sys hltN hnn hnu

end UniformAveraging

section Tractability

variable {G₁ G₂ : Type} [Group G₁] [Finite G₁] [DecidableEq G₁]
  [Group G₂] [Finite G₂] [DecidableEq G₂]

/-- Total weight of equations in `sys` that are unsatisfiable over `G₂`. -/
@[expose] noncomputable def unsatWeight {H₁ : Subgroup G₁} (φ : H₁ →* G₂)
    (sys : List (LinEq3 H₁)) : ℚ :=
  let _ : Fintype G₂ := Fintype.ofFinite _
  sys.foldl (fun acc e => if e.isUnsatisfiable φ then acc + e.weight else acc) 0

omit [Finite G₁] [DecidableEq G₁] in
private theorem unsatWeight_eq_sum {H₁ : Subgroup G₁} (φ : H₁ →* G₂)
    (sys : List (LinEq3 H₁)) [DecidablePred (LinEq3.IsUnsatisfiable φ)] :
    unsatWeight φ sys =
      (sys.map fun e => if e.IsUnsatisfiable φ then e.weight else 0).sum := by
  have _ : Fintype G₂ := Fintype.ofFinite _
  let instF := Fintype.ofFinite G₂
  have hgen (init : ℚ) :
      sys.foldl (fun acc e =>
        if @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e then acc + e.weight else acc) init =
        init + (sys.map fun e => if e.IsUnsatisfiable φ then e.weight else 0).sum := by
    induction sys generalizing init with
    | nil => simp
    | cons e rest ih =>
      rw [List.foldl_cons, ih]
      have hd : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e = true ↔ e.IsUnsatisfiable φ :=
        @LinEq3.isUnsatisfiable_eq_true G₁ G₂ _ _ instF _ _ φ e
      cases h1 : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
      · have h2 : ¬ e.IsUnsatisfiable φ := fun h => by simp [hd.2 h] at h1
        simp [h2]
      · have h2 : e.IsUnsatisfiable φ := hd.1 h1
        simp only [h2, ↓reduceIte, List.map_cons, List.sum_cons]
        ring
  simpa [unsatWeight] using hgen 0

private theorem sum_den_num_bound (l : List ℚ) :
    ∃ (z : ℤ) (D : ℕ), 0 < D ∧ l.sum = (z : ℚ) / (D : ℚ) ∧
      D ≤ (l.map fun q : ℚ => q.den).prod ∧
      z.natAbs ≤ (l.map fun q : ℚ => q.num.natAbs).sum * (l.map fun q : ℚ => q.den).prod := by
  induction l with
  | nil => exact ⟨0, 1, Nat.one_pos, by simp, le_rfl, le_rfl⟩
  | cons q l ih =>
    obtain ⟨z, D, hD0, hsum, hDle, hzle⟩ := ih
    refine ⟨q.num * (D : ℤ) + z * (q.den : ℤ), q.den * D, Nat.mul_pos q.pos hD0, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      have hDd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD0.ne'
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast
      field_simp [hqd, hDd]
    · simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul_left q.den hDle
    · simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have h1 : (q.num * (D : ℤ) + z * (q.den : ℤ)).natAbs ≤
          q.num.natAbs * D + z.natAbs * q.den := by
        simpa [Int.natAbs_mul] using Int.natAbs_add_le (q.num * (D : ℤ)) (z * (q.den : ℤ))
      have h2 : q.num.natAbs * D ≤ q.num.natAbs * (q.den * (l.map Rat.den).prod) :=
        Nat.mul_le_mul_left _ (hDle.trans (Nat.le_mul_of_pos_left _ q.pos))
      have h3 : z.natAbs * q.den ≤
          (l.map fun q => q.num.natAbs).sum * (q.den * (l.map Rat.den).prod) := by
        have := Nat.mul_le_mul_right q.den hzle
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
      calc (q.num * (D : ℤ) + z * (q.den : ℤ)).natAbs
          ≤ q.num.natAbs * D + z.natAbs * q.den := h1
        _ ≤ q.num.natAbs * (q.den * (l.map Rat.den).prod) +
            (l.map fun q => q.num.natAbs).sum * (q.den * (l.map Rat.den).prod) :=
          Nat.add_le_add h2 h3
        _ = (q.num.natAbs + (l.map fun q => q.num.natAbs).sum) *
            (q.den * (l.map Rat.den).prod) := by ring

private theorem rat_sum_den_num_le_div (q : ℚ) (z : ℤ) (D : ℕ) (hD0 : 0 < D)
    (hq : q = (z : ℚ) / (D : ℚ)) : q.num.natAbs ≤ z.natAbs ∧ q.den ≤ D := by
  have hDd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD0.ne'
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hmul : q.num * (D : ℤ) = z * (q.den : ℤ) := by
    have hr : ((q.num * (D : ℤ) : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.num_div_den q] at hq
      field_simp [hqd, hDd] at hq
      linarith
    exact Int.cast_injective hr
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have habs : q.num.natAbs * D = z.natAbs * q.den := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hdiv_den : q.den ∣ D := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨z.natAbs, by linarith⟩
  have hdiv_num : q.num.natAbs ∣ z.natAbs := by
    refine hcop.dvd_of_dvd_mul_right ?_
    exact ⟨D, by linarith⟩
  refine ⟨?_, Nat.le_of_dvd hD0 hdiv_den⟩
  by_cases hz : z = 0
  · subst hz
    have hq0 : q = 0 := by simpa using hq
    simp [hq0]
  · exact Nat.le_of_dvd (Int.natAbs_pos.2 hz) hdiv_num

private theorem length_encRat_le_encLinEq3 {G₁ : Type} [Group G₁] [Finite G₁]
    (H₁ : Subgroup G₁) (e : LinEq3 H₁) :
    (encRat e.weight).length ≤ (encLinEq3 H₁ e).length := by
  dsimp only [encLinEq3]
  have h1 := length_le_encPair_right (encFinite H₁) encRat (e.rhs, e.weight)
  have h2 := length_le_encPair_right (encPair encBool (encPair encBool encBool))
    (encPair (encFinite H₁) encRat) ((e.s₁, e.s₂, e.s₃), (e.rhs, e.weight))
  have h3 := length_le_encPair_right (encPair encNat (encPair encNat encNat))
    (encPair (encPair encBool (encPair encBool encBool)) (encPair (encFinite H₁) encRat))
    ((e.v₁, e.v₂, e.v₃), (e.s₁, e.s₂, e.s₃), (e.rhs, e.weight))
  exact h1.trans (h2.trans h3)

private theorem sum_length_encRat_le {G₁ : Type} [Group G₁] [Finite G₁]
    (H₁ : Subgroup G₁) (xs : List (LinEq3 H₁)) :
    (xs.map fun e => (encRat e.weight).length).sum ≤ (encThreeLIN H₁ xs).length := by
  induction xs with
  | nil => simp [encThreeLIN]
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, encThreeLIN, encList_cons, List.length_append,
      length_frame] at ih ⊢
    have h1 := length_encRat_le_encLinEq3 H₁ e
    omega

private theorem encRat_sum_filter_le {G₁ : Type} [Group G₁] [Finite G₁]
    (H₁ : Subgroup G₁) (sys : List (LinEq3 H₁))
    (p : LinEq3 H₁ → Bool) (i : ℕ) :
    (encRat (((sys.take i).filter p).map LinEq3.weight).sum).length ≤
      7 * (encThreeLIN H₁ sys).length + 6 := by
  let filt := (sys.take i).filter p
  let L := (encThreeLIN H₁ sys).length
  have hsub : List.Sublist filt sys := (List.filter_sublist).trans (List.take_sublist i sys)
  have hfilt_len : (encThreeLIN H₁ filt).length ≤ L :=
    length_encList_sublist (encLinEq3 H₁) hsub
  let qs := filt.map LinEq3.weight
  have hqs_len : qs.length ≤ L := by
    have h1 : filt.length ≤ (encList (encLinEq3 H₁) filt).length :=
      (inferInstance : SizedListEncoding (encLinEq3 H₁) (encList (encLinEq3 H₁))).length_le filt
    have h1' : qs.length ≤ (encThreeLIN H₁ filt).length := by
      simpa [qs, encThreeLIN] using h1
    exact h1'.trans hfilt_len
  have hqs_enc : (qs.map fun q => (encRat q).length).sum ≤ L := by
    have : (qs.map fun q => (encRat q).length).sum =
        (filt.map fun e => (encRat e.weight).length).sum := by
      simp [qs, Function.comp_def]
    rw [this]
    exact (sum_length_encRat_le H₁ filt).trans hfilt_len
  obtain ⟨z, D, hD0, hsum, hDle, hzle⟩ := sum_den_num_bound qs
  obtain ⟨hnum_le, hden_le⟩ := rat_sum_den_num_le_div qs.sum z D hD0 hsum
  have hprod_le : (qs.map Rat.den).prod ≤ 2 ^ (qs.map fun q => (encRat q).length).sum := by
    clear hsub hfilt_len hqs_len hqs_enc hDle hzle hsum hD0 hnum_le hden_le
    induction qs with
    | nil => simp
    | cons q rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
      exact Nat.mul_le_mul (den_lt_two_pow_length_encRat q).le ih
  have hD_pow : D ≤ 2 ^ L := hDle.trans (hprod_le.trans (Nat.pow_le_pow_right (by omega) hqs_enc))
  have hnum_each : ∀ q ∈ qs, q.num.natAbs ≤ 2 ^ L := by
    intro q hq
    have hq_len : (encRat q).length ≤ (qs.map fun q => (encRat q).length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    exact (natAbs_num_lt_two_pow_length_encRat q).le.trans
      (Nat.pow_le_pow_right (by omega) (hq_len.trans hqs_enc))
  have hsum_num : (qs.map fun q => q.num.natAbs).sum ≤ 2 ^ (2 * L) := by
    have h1 : (qs.map fun q => q.num.natAbs).sum ≤ qs.length * 2 ^ L := by
      simpa using List.sum_le_length_nsmul (qs.map fun q => q.num.natAbs) (2 ^ L) fun m hm => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
        exact hnum_each q hq
    have hL : qs.length ≤ 2 ^ L := hqs_len.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    calc (qs.map fun q => q.num.natAbs).sum
        ≤ qs.length * 2 ^ L := h1
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hL
      _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, two_mul]
  have hprod_le' : (qs.map Rat.den).prod ≤ 2 ^ L :=
    hprod_le.trans (Nat.pow_le_pow_right (by omega) hqs_enc)
  have hz_pow : z.natAbs ≤ 2 ^ (3 * L) := by
    calc z.natAbs ≤ (qs.map fun q => q.num.natAbs).sum * (qs.map Rat.den).prod := hzle
      _ ≤ 2 ^ (2 * L) * 2 ^ L := Nat.mul_le_mul hsum_num hprod_le'
      _ = 2 ^ (3 * L) := by rw [← Nat.pow_add]; ring_nf
  have hr : (encRat qs.sum).length ≤ 2 * (2 ^ (3 * L)).size + (2 ^ L).size + 3 :=
    length_encRat_le qs.sum (hnum_le.trans hz_pow) (hden_le.trans hD_pow)
  have hs3 : (2 ^ (3 * L)).size = 3 * L + 1 := Nat.size_pow
  have hs1 : (2 ^ L).size = L + 1 := Nat.size_pow
  rw [hs3, hs1] at hr
  exact hr.trans (by omega)

private theorem polyTime_eqNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool := by
  have h1 := ComputableInPolyTime.binary_le' (.fst encNat encNat) (.snd encNat encNat)
  have h2 := ComputableInPolyTime.binary_le' (.snd encNat encNat) (.fst encNat encNat)
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := .of_finite _
  refine (hand.comp (h1.prod h2)).of_enc_eq fun p => ?_
  congr 1
  simp [le_antisymm_iff]

omit [DecidableEq G₁] [Finite G₂] in
private theorem polyTime_isUnsat [instF : Fintype G₂] {H₁ : Subgroup G₁} (φ : H₁ →* G₂) :
    ComputableInPolyTime (fun e : LinEq3 H₁ => e.isUnsatisfiable φ)
      (encLinEq3 H₁) encBool := by
  have _ : Fintype H₁ := Fintype.ofFinite _
  let encTuple := encPair (encPair encNat (encPair encNat encNat))
    (encPair (encPair encBool (encPair encBool encBool)) (encPair (encFinite H₁) encRat))
  have hTuple : ComputableInPolyTime
      (fun e : LinEq3 H₁ => ((e.v₁, e.v₂, e.v₃), (e.s₁, e.s₂, e.s₃), (e.rhs, e.weight)))
      (encLinEq3 H₁) encTuple := ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hv12 : ComputableInPolyTime (fun e : LinEq3 H₁ => decide (e.v₁ = e.v₂))
      (encLinEq3 H₁) encBool :=
    polyTime_eqNat.comp (hTuple.fst'.fst'.prod hTuple.fst'.snd'.fst')
  have hv23 : ComputableInPolyTime (fun e : LinEq3 H₁ => decide (e.v₂ = e.v₃))
      (encLinEq3 H₁) encBool :=
    polyTime_eqNat.comp (hTuple.fst'.snd'.fst'.prod hTuple.fst'.snd'.snd')
  have hfin : ComputableInPolyTime
      (fun e : LinEq3 H₁ =>
        decide (e.s₁ = e.s₂ ∧ e.s₂ = e.s₃ ∧ ∀ g : G₂, g ^ 3 ≠ φ e.rhs))
      (encLinEq3 H₁) encBool := by
    have his : ComputableInPolyTime
        (fun p : (Bool × Bool × Bool) × H₁ =>
          decide (p.1.1 = p.1.2.1 ∧ p.1.2.1 = p.1.2.2 ∧ ∀ g : G₂, g ^ 3 ≠ φ p.2))
        (encPair (encPair encBool (encPair encBool encBool)) (encFinite H₁)) encBool :=
      .of_finite _
    exact his.comp (hTuple.snd'.fst'.prod hTuple.snd'.snd'.fst')
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := .of_finite _
  refine (hand.comp (hv12.prod (hand.comp (hv23.prod hfin)))).of_enc_eq fun e => ?_
  simp [LinEq3.isUnsatisfiable]

omit [DecidableEq G₁] in
/-- Computing `unsatWeight φ sys` is polynomial-time under `encThreeLIN H₁`. -/
theorem computableInPolyTime_unsatWeight {H₁ : Subgroup G₁} (φ : H₁ →* G₂) :
    ComputableInPolyTime (unsatWeight φ) (encThreeLIN H₁) encRat := by
  have _ : Fintype G₂ := Fintype.ofFinite _
  let instF := Fintype.ofFinite G₂
  let encTuple := encPair (encPair encNat (encPair encNat encNat))
    (encPair (encPair encBool (encPair encBool encBool)) (encPair (encFinite H₁) encRat))
  have hTuple : ComputableInPolyTime
      (fun e : LinEq3 H₁ => ((e.v₁, e.v₂, e.v₃), (e.s₁, e.s₂, e.s₃), (e.rhs, e.weight)))
      (encLinEq3 H₁) encTuple := ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hw : ComputableInPolyTime (fun e : LinEq3 H₁ => e.weight) (encLinEq3 H₁) encRat :=
    hTuple.snd'.snd'.snd'
  have huns : ComputableInPolyTime
      (fun e : LinEq3 H₁ => @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e)
      (encLinEq3 H₁) encBool := polyTime_isUnsat (instF := instF) φ
  have hstep : ComputableInPolyTime
      (fun p : ℚ × LinEq3 H₁ =>
        if @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ p.2 then p.1 + p.2.weight else p.1)
      (encPair encRat (encLinEq3 H₁)) encRat :=
    ComputableInPolyTime.ite (huns.comp (.snd encRat (encLinEq3 H₁)))
      (ComputableInPolyTime.rat_add' (.fst encRat (encLinEq3 H₁))
        (hw.comp (.snd encRat (encLinEq3 H₁))))
      (.fst encRat (encLinEq3 H₁))
  have hB : PolyBounded (fun sys : List (LinEq3 H₁) => (encList (encLinEq3 H₁) sys).length)
      (fun sys : List (LinEq3 H₁) => 7 * (encList (encLinEq3 H₁) sys).length + 6) :=
    PolyBounded.of_forall_le 7 1 fun sys => by simp; omega
  have hfoldList : ComputableInPolyTime
      (fun sys : List (LinEq3 H₁) => sys.foldl
        (fun acc e => if @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
          then acc + e.weight else acc) 0)
      (encList (encLinEq3 H₁)) encRat := by
    refine ComputableInPolyTime.foldl' (encL := encList (encLinEq3 H₁)) .id' (.const 0) hstep hB
      fun sys i _ => ?_
    have hfold : ((sys.take i).foldl
          (fun acc e => if @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
            then acc + e.weight else acc) 0) =
        (((sys.take i).filter (@LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ)).map
          LinEq3.weight).sum := by
      have hgen (l : List (LinEq3 H₁)) (init : ℚ) :
          l.foldl (fun acc e => if @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
            then acc + e.weight else acc) init =
            init + ((l.filter (@LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ)).map
              LinEq3.weight).sum := by
        induction l generalizing init with
        | nil => simp
        | cons e rest ih =>
          rw [List.foldl_cons, ih]
          cases h : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
          · simp [h]
          · simp [h]; ring
      simpa using hgen (sys.take i) 0
    rw [hfold]
    exact encRat_sum_filter_le H₁ sys _ i
  exact hfoldList.of_enc_eq fun _ => rfl

/-- Under `IsImageCubic φ`, `3-LIN(G₁, G₂, φ, c, s)` lies in `PromiseP` when
`s ≤ 1 / |Im(φ)|`. -/
theorem threeLIN_in_PromiseP_of_isImageCubic {H₁ : Subgroup G₁} (φ : H₁ →* G₂)
    (hExt : ExtendsToHom φ) (hic : IsImageCubic φ) {c s : ℝ} (hs : s ≤ c)
    (hsle : s ≤ 1 / (Nat.card (imSubgroup φ) : ℝ)) :
    ThreeLIN H₁ φ hExt c s hs ∈ PromiseP (encThreeLIN H₁) := by
  rw [mem_PromiseP_iff]
  refine ⟨fun _ => true, ComputableInPolyTime.const true, fun _ _ => rfl, ?_⟩
  intro sys ⟨hnorm, hno⟩
  exfalso
  obtain ⟨hcubic, hclosed⟩ := (isImageCubic_iff_isCubic_and_isCubeClosed φ).1 hic
  have hnu : ∀ e ∈ sys, ¬ e.IsUnsatisfiable φ := by
    intro e _ ⟨_, _, _, _, hnone⟩
    obtain ⟨g, hg⟩ := hcubic (φ e.rhs) ⟨e.rhs, rfl⟩
    exact hnone g hg
  obtain ⟨f, hf⟩ := uniformAvg_ge_of_nonUnsatisfiable φ hclosed sys hnorm.1 hnu
  rw [hnorm.2, Rat.cast_one] at hf
  have hs_le : s ≤ (satWeight₂ φ sys (fun n => (f n : G₂)) : ℝ) := hsle.trans hf
  exact absurd (hno (fun n => (f n : G₂))) (not_lt.2 hs_le)

/-- Under `IsCubeClosed φ`, `3-LIN(G₁, G₂, φ, c, s)` lies in `PromiseP` when
`s / c ≤ 1 / |Im(φ)|` (`c : ℚ`). -/
theorem threeLIN_in_PromiseP_of_isCubeClosed {H₁ : Subgroup G₁} (φ : H₁ →* G₂)
    (hExt : ExtendsToHom φ) (hcl : IsCubeClosed φ) {c : ℚ} {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ (c : ℝ)) (hsc : s / (c : ℝ) ≤ 1 / (Nat.card (imSubgroup φ) : ℝ)) :
    ThreeLIN H₁ φ hExt (c : ℝ) s hs ∈ PromiseP (encThreeLIN H₁) := by
  have _ : Fintype G₂ := Fintype.ofFinite _
  let instF := Fintype.ofFinite G₂
  rw [mem_PromiseP_iff]
  let decider : List (LinEq3 H₁) → Bool := fun sys => decide (unsatWeight φ sys ≤ 1 - c)
  have hpoly : ComputableInPolyTime decider (encThreeLIN H₁) encBool :=
    ComputableInPolyTime.rat_le' (computableInPolyTime_unsatWeight φ) (.const (1 - c))
  refine ⟨decider, hpoly, ?_, ?_⟩
  · intro sys ⟨hnorm, f, hf⟩
    classical
    obtain ⟨ψ, hψ⟩ := hExt
    have hsat_le : (satWeight₂ φ sys (ψ ∘ f) : ℝ) ≤ 1 - (unsatWeight φ sys : ℝ) := by
      have hsum_fn : ∀ (l : List (LinEq3 H₁)), (∀ e ∈ l, 0 ≤ e.weight) →
          satWeight₂ φ l (ψ ∘ f) + unsatWeight φ l ≤ totalWeight l := by
        intro l hl
        rw [unsatWeight_eq_sum]
        unfold satWeight₂ totalWeight
        induction l with
        | nil => simp
        | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hw0 : 0 ≤ e.weight := hl e List.mem_cons_self
          have ihr := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
          by_cases huns : e.IsUnsatisfiable φ
          · have hns : ¬ e.Satisfies₂ φ (ψ ∘ f) := e.not_satisfies₂_of_isUnsatisfiable huns _
            simp only [huns, hns, ↓reduceIte, zero_add]
            linarith
          · simp only [huns, ↓reduceIte]
            split_ifs <;> linarith
      have hsum := hsum_fn sys hnorm.1
      rw [hnorm.2] at hsum
      have hsumR : (satWeight₂ φ sys (ψ ∘ f) : ℝ) + (unsatWeight φ sys : ℝ) ≤ 1 := by
        exact_mod_cast hsum
      linarith
    have h12 : (c : ℝ) ≤ (satWeight₂ φ sys (ψ ∘ f) : ℝ) :=
      hf.trans (by exact_mod_cast satWeight₁_le_satWeight₂_comp hψ hnorm.1 f)
    have hle : unsatWeight φ sys ≤ 1 - c := by
      exact_mod_cast (by linarith : (unsatWeight φ sys : ℝ) ≤ 1 - (c : ℝ))
    simp [decider, hle]
  · intro sys ⟨hnorm, hno⟩
    classical
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    have hle : unsatWeight φ sys ≤ 1 - c := by simpa [decider] using htrue
    let sys' := sys.filter fun e => !(@LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e)
    have hnn' : ∀ e ∈ sys', 0 ≤ e.weight := fun e he => hnorm.1 e (List.mem_filter.1 he).1
    have hnu' : ∀ e ∈ sys', ¬ e.IsUnsatisfiable φ := by
      intro e he
      have hnb : !(@LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e) = true :=
        (List.mem_filter.1 he).2
      rw [Bool.not_eq_true'] at hnb
      intro hbad
      have htrue' := (@LinEq3.isUnsatisfiable_eq_true G₁ G₂ _ _ instF _ _ φ e).2 hbad
      simp [htrue'] at hnb
    have htot' : totalWeight sys' = 1 - unsatWeight φ sys := by
      rw [← hnorm.2, unsatWeight_eq_sum]
      unfold totalWeight sys'
      clear hno hnorm hle htrue hnn' hnu'
      induction sys with
      | nil => simp
      | cons e rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hd : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e = true ↔ e.IsUnsatisfiable φ :=
          @LinEq3.isUnsatisfiable_eq_true G₁ G₂ _ _ instF _ _ φ e
        cases hb : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
        · have hn : ¬ e.IsUnsatisfiable φ := fun h => by simp [hd.2 h] at hb
          simp only [Bool.not_false, ↓reduceIte, hn, List.map_cons, List.sum_cons]
          rw [ih]; ring
        · have hy : e.IsUnsatisfiable φ := hd.1 hb
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hy]
          rw [ih]; ring
    obtain ⟨f, hf⟩ := uniformAvg_ge_of_nonUnsatisfiable φ hcl sys' hnn' hnu'
    have hsub : satWeight₂ φ sys' (fun n => (f n : G₂)) ≤
        satWeight₂ φ sys (fun n => (f n : G₂)) := by
      unfold satWeight₂ sys'
      clear hf htot' hnu' hnn' hle hnorm hno htrue
      induction sys with
      | nil => simp
      | cons e rest ih =>
        simp only [List.filter_cons]
        cases h : @LinEq3.isUnsatisfiable G₁ G₂ _ _ instF _ _ φ e
        · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
          exact add_le_add le_rfl ih
        · have huns : e.IsUnsatisfiable φ :=
            (@LinEq3.isUnsatisfiable_eq_true G₁ G₂ _ _ instF _ _ φ e).1 h
          have hns : ¬ e.Satisfies₂ φ (fun n => (f n : G₂)) :=
            e.not_satisfies₂_of_isUnsatisfiable huns _
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            hns, zero_add]
          exact ih
    have hc_pos : (0 : ℝ) < c := hs0.trans_le hs
    have hcard_pos : (0 : ℝ) < Nat.card (imSubgroup φ) := by
      have _ : Fintype (imSubgroup φ) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.2 Fintype.card_pos
    have h1c : (c : ℝ) ≤ (totalWeight sys' : ℝ) := by
      rw [htot']; push_cast; exact_mod_cast (by linarith : c ≤ 1 - unsatWeight φ sys)
    have hge_s : s ≤ (satWeight₂ φ sys (fun n => (f n : G₂)) : ℝ) := by
      calc s = (c : ℝ) * (s / (c : ℝ)) := by field_simp [hc_pos.ne']
        _ ≤ (c : ℝ) * (1 / (Nat.card (imSubgroup φ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsc hc_pos.le
        _ = (c : ℝ) / (Nat.card (imSubgroup φ) : ℝ) := by ring
        _ ≤ (totalWeight sys' : ℝ) / (Nat.card (imSubgroup φ) : ℝ) :=
          div_le_div_of_nonneg_right h1c hcard_pos.le
        _ ≤ (satWeight₂ φ sys' (fun n => (f n : G₂)) : ℝ) := hf
        _ ≤ (satWeight₂ φ sys (fun n => (f n : G₂)) : ℝ) := by exact_mod_cast hsub
    exact absurd (hno (fun n => (f n : G₂))) (not_lt.2 hge_s)

end Tractability

end Cslib.Complexity.PromiseGroupLin
