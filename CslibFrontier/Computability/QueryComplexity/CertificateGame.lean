module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate Games for Partial Boolean Functions

This module formalizes two-player certificate games for (possibly partial) Boolean functions
under private-coin, public-coin, shared-entanglement quantum, and non-signaling strategies.

## Main definitions

* `PartialBoolFn`, `ofTotal`, `IsNonconstant`, `Dom0`, `Dom1`, `Dom`: partial Boolean functions
  and their domains.
* `DetStrategy`, `IsNonSignaling`, `IsNonSignalingAffine`, `affineBehavior`: two-player
  deterministic strategies and non-signaling behaviors.
* `certGamePriv`, `certGamePub`, `certGameQuantum`, `certGameNS`: private-coin, public-coin,
  entangled-quantum, and non-signaling certificate game complexities.
* `weightCertGamePriv`: the rescaled private-coin weight formulation of `certGamePriv`.

## Main results

* `isNonSignaling_iff_exists_affine`: affine-combination characterization of non-signaling
  behaviors.
* `certGame_hierarchy`: `certGameNS f ≤ certGameQuantum f ≤ certGamePub f ≤ certGamePriv f`.
* `certGamePriv_eq_weightCertGamePriv`: equivalence between private-coin strategies and the
  rescaled weight formulation.
* `certGamePub_le_of_mixed_public`, `certGamePub_le_of_det_public`, `certGamePriv_le_of_weight`:
  upper-bound constructors for public-coin and private-coin certificate games.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Cslib Finset Matrix
open scoped BigOperators Kronecker ComplexOrder

/-! ### Partial Boolean functions -/

/-- A (possibly partial) Boolean function on `n` bits, returning `some false` (`0`), `some true`
(`1`), or `none` (`*`, outside the domain). -/
abbrev PartialBoolFn (n : ℕ) : Type :=
  BitString n → Option Bool

/-- Embed a total Boolean function into partial Boolean functions. -/
@[expose] def ofTotal {n : ℕ} (f : BooleanFunction n) : PartialBoolFn n :=
  fun x ↦ some (f x)

theorem ofTotal_apply {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ofTotal f x = some (f x) :=
  rfl

/-- A partial Boolean function is nonconstant when both `f⁻¹(0)` and `f⁻¹(1)` are nonempty. -/
@[expose] def IsNonconstant {n : ℕ} (f : PartialBoolFn n) : Prop :=
  (∃ x, f x = some false) ∧ (∃ y, f y = some true)

instance instDecidableIsNonconstant {n : ℕ} (f : PartialBoolFn n) : Decidable (IsNonconstant f) :=
  inferInstanceAs (Decidable ((∃ x, f x = some false) ∧ (∃ y, f y = some true)))

/-- The `0`-inputs `f⁻¹(0)` of a partial Boolean function `f`. -/
abbrev Dom0 {n : ℕ} (f : PartialBoolFn n) : Type :=
  {x : BitString n // f x = some false}

/-- The `1`-inputs `f⁻¹(1)` of a partial Boolean function `f`. -/
abbrev Dom1 {n : ℕ} (f : PartialBoolFn n) : Type :=
  {y : BitString n // f y = some true}

/-- The domain `f⁻¹(0) ∪ f⁻¹(1)` of a partial Boolean function `f`. -/
abbrev Dom {n : ℕ} (f : PartialBoolFn n) : Type :=
  {z : BitString n // (f z).isSome}

/-- A nonconstant partial Boolean function has at least one input coordinate. -/
theorem pos_of_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) : 0 < n := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hf
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have hxy : x = y := funext fun i ↦ Fin.elim0 i
  rw [← hxy, hx] at hy
  exact Option.some.inj hy |> Bool.false_ne_true

/-- A nonconstant partial Boolean function has nonempty `Dom0`. -/
theorem nonempty_dom0_of_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) :
    Nonempty (Dom0 f) :=
  let ⟨⟨x, hx⟩, _⟩ := hf; ⟨⟨x, hx⟩⟩

/-- A nonconstant partial Boolean function has nonempty `Dom1`. -/
theorem nonempty_dom1_of_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) :
    Nonempty (Dom1 f) :=
  let ⟨_, ⟨y, hy⟩⟩ := hf; ⟨⟨y, hy⟩⟩

/-- Any `0`-input and `1`-input of `f` differ on at least one coordinate. -/
theorem exists_ne_of_dom0_dom1 {n : ℕ} {f : PartialBoolFn n} {x y : BitString n}
    (hx : f x = some false) (hy : f y = some true) : ∃ i : Fin n, x i ≠ y i := by
  by_contra h
  push Not at h
  have hxy : x = y := funext h
  rw [← hxy, hx] at hy
  exact Option.some.inj hy |> Bool.false_ne_true

/-- A total Boolean function `f` is nonconstant iff `ofTotal f` is nonconstant. -/
theorem isNonconstant_ofTotal_iff {n : ℕ} {f : BooleanFunction n} :
    IsNonconstant (ofTotal f) ↔ ∃ x y, f x ≠ f y := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨x, y, by simp [ofTotal] at hx hy; simp [hx, hy]⟩
  · rintro ⟨x, y, hxy⟩
    cases hfx : f x <;> cases hfy : f y
    · exact (hxy (hfx.trans hfy.symm)).elim
    · exact ⟨⟨x, by simp [ofTotal, hfx]⟩, ⟨y, by simp [ofTotal, hfy]⟩⟩
    · exact ⟨⟨y, by simp [ofTotal, hfy]⟩, ⟨x, by simp [ofTotal, hfx]⟩⟩
    · exact (hxy (hfx.trans hfy.symm)).elim

/-! ### Two-player games and non-signaling strategies -/

/-- A deterministic strategy `(A, B)` in a two-player game with inputs `X, Y` and outputs `A, B`. -/
@[ext]
structure DetStrategy (X Y A B : Type*) where
  /-- Alice's deterministic response function `A : X → A_out`. -/
  alice : X → A
  /-- Bob's deterministic response function `B : Y → B_out`. -/
  bob : Y → B

/-- Equivalence between `DetStrategy X Y A B` and the product `(X → A) × (Y → B)`. -/
def detStrategyEquiv (X Y A B : Type*) : DetStrategy X Y A B ≃ (X → A) × (Y → B) where
  toFun s := (s.alice, s.bob)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqDetStrategy {X Y A B : Type*} [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] : DecidableEq (DetStrategy X Y A B) :=
  Equiv.decidableEq (detStrategyEquiv X Y A B)

instance instFintypeDetStrategy {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] :
    Fintype (DetStrategy X Y A B) :=
  Fintype.ofEquiv _ (detStrategyEquiv X Y A B).symm

/-- A two-player behavior `p(a, b | x, y)` is a family of probability distributions over outputs
indexed by input pairs `(x, y)`. -/
@[expose] def IsBehavior {X Y A B : Type*} [Fintype A] [Fintype B] (p : X → Y → A → B → ℝ) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a : A, ∑ b : B, p x y a b = 1

/-- Non-signaling condition for two-player behaviors: a behavior `p(a, b | x, y)` whose marginals
for each player do not depend on the other player's input. -/
@[expose] def IsNonSignaling {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : X → Y → A → B → ℝ) : Prop :=
  IsBehavior p ∧
    (∀ x y y' a, ∑ b : B, p x y a b = ∑ b : B, p x y' a b) ∧
    (∀ x x' y b, ∑ a : A, p x y a b = ∑ a : A, p x' y a b)

/-- The behavior induced by a real-valued (possibly signed) weight assignment `lam` on
deterministic strategies: `p(a, b | x, y) = ∑_{A(x)=a, B(y)=b} lam(A, B)`. -/
@[expose] def affineBehavior {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : DetStrategy X Y A B → ℝ) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  ∑ s : DetStrategy X Y A B, if s.alice x = a ∧ s.bob y = b then lam s else 0

/-- An affine combination of deterministic strategies whose induced behavior is everywhere
nonnegative (affine characterization). -/
@[expose] def IsNonSignalingAffine {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : DetStrategy X Y A B → ℝ) : Prop :=
  (∑ s : DetStrategy X Y A B, lam s = 1) ∧
    ∀ x y a b, 0 ≤ affineBehavior lam x y a b

/-- Every affine combination in the positive orthant defines a non-signaling behavior. -/
theorem isNonSignaling_affineBehavior {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {lam : DetStrategy X Y A B → ℝ} (hlam : IsNonSignalingAffine lam) :
    IsNonSignaling (affineBehavior lam) := by
  have hsumB (x : X) (y : Y) (a : A) :
      ∑ b : B, affineBehavior lam x y a b =
        ∑ s : DetStrategy X Y A B, if s.alice x = a then lam s else 0 := by
    simp only [affineBehavior]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.alice x = a
    · simp [h]
    · simp [h]
  have hsumA (x : X) (y : Y) (b : B) :
      ∑ a : A, affineBehavior lam x y a b =
        ∑ s : DetStrategy X Y A B, if s.bob y = b then lam s else 0 := by
    simp only [affineBehavior]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.bob y = b
    · simp [h]
    · simp [h]
  refine ⟨⟨hlam.2, fun x y ↦ ?_⟩, fun x y y' a ↦ ?_, fun x x' y b ↦ ?_⟩
  · simp_rw [hsumB]
    rw [Finset.sum_comm]
    simpa using hlam.1
  · rw [hsumB, hsumB]
  · rw [hsumA, hsumA]

/-- Helper: indicator of a deterministic strategy pair evaluated at `(x, y, a, b)`. -/
private def detEval {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : DetStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  if s.alice x = a ∧ s.bob y = b then 1 else 0

/-- Helper: linearity of `affineBehavior` in `lam`, expressed via `Finsupp` singletons. -/
private theorem affineBehavior_eq_sum_mul {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (lam : DetStrategy X Y A B → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    affineBehavior lam x y a b = ∑ s, lam s * detEval s x y a b := by
  simp only [affineBehavior, detEval]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> ring

/-- Affine characterization of non-signaling strategies: a behavior `p` is
non-signaling if and only if it is an affine combination of deterministic strategies in the
positive orthant. -/
theorem isNonSignaling_iff_exists_affine {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] (p : X → Y → A → B → ℝ) :
    IsNonSignaling p ↔ ∃ lam, IsNonSignalingAffine lam ∧ p = affineBehavior lam := by
  constructor
  · intro hp
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let pA : X → A → ℝ := fun x a ↦ ∑ b : B, p x y₀ a b
    let pB : Y → B → ℝ := fun y b ↦ ∑ a : A, p x₀ y a b
    have hpA_eq (x : X) (y : Y) (a : A) : ∑ b : B, p x y a b = pA x a := hp.2.1 x y y₀ a
    have hpB_eq (x : X) (y : Y) (b : B) : ∑ a : A, p x y a b = pB y b := hp.2.2 x x₀ y b
    have hpA_sum (x : X) : ∑ a : A, pA x a = 1 := hp.1.2 x y₀
    have hpB_sum (y : Y) : ∑ b : B, pB y b = 1 := by
      simp only [pB]
      rw [Finset.sum_comm]
      exact hp.1.2 x₀ y
    let A0 : X → A := fun _ ↦ a₀
    let B0 : Y → B := fun _ ↦ b₀
    let A1 : X → A → (X → A) := fun x a ↦ Function.update A0 x a
    let B1 : Y → B → (Y → B) := fun y b ↦ Function.update B0 y b
    let δ : DetStrategy X Y A B → DetStrategy X Y A B → ℝ := fun t s ↦ if s = t then 1 else 0
    -- Explicit affine combination `lam` built from the 1-point perturbation basis
    let lam : DetStrategy X Y A B → ℝ := fun s ↦
      δ ⟨A0, B0⟩ s +
      (∑ x : X, ∑ a ∈ univ.erase a₀, pA x a * (δ ⟨A1 x a, B0⟩ s - δ ⟨A0, B0⟩ s)) +
      (∑ y : Y, ∑ b ∈ univ.erase b₀, pB y b * (δ ⟨A0, B1 y b⟩ s - δ ⟨A0, B0⟩ s)) +
      (∑ x : X, ∑ y : Y, ∑ a ∈ univ.erase a₀, ∑ b ∈ univ.erase b₀,
        p x y a b * (δ ⟨A1 x a, B1 y b⟩ s - δ ⟨A1 x a, B0⟩ s -
          δ ⟨A0, B1 y b⟩ s + δ ⟨A0, B0⟩ s))
    have hsum_δ (t : DetStrategy X Y A B) : ∑ s, δ t s = 1 := by simp [δ]
    have hsum_lam : ∑ s, lam s = 1 := by
      simp only [lam, Finset.sum_add_distrib]
      have h2 : ∑ s, ∑ x : X, ∑ a ∈ univ.erase a₀,
          pA x a * (δ ⟨A1 x a, B0⟩ s - δ ⟨A0, B0⟩ s) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_δ, hsum_δ, sub_self, mul_zero]
      have h3 : ∑ s, ∑ y : Y, ∑ b ∈ univ.erase b₀,
          pB y b * (δ ⟨A0, B1 y b⟩ s - δ ⟨A0, B0⟩ s) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_δ, hsum_δ, sub_self, mul_zero]
      have h4 : ∑ s, ∑ x : X, ∑ y : Y, ∑ a ∈ univ.erase a₀, ∑ b ∈ univ.erase b₀,
          p x y a b * (δ ⟨A1 x a, B1 y b⟩ s - δ ⟨A1 x a, B0⟩ s -
            δ ⟨A0, B1 y b⟩ s + δ ⟨A0, B0⟩ s) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, hsum_δ, hsum_δ, hsum_δ, hsum_δ]
        ring
      rw [hsum_δ, h2, h3, h4]
      ring
    have heval_δ (t : DetStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) :
        ∑ s, δ t s * detEval s x y a b = detEval t x y a b := by
      simp [δ]
    have hbeh (x : X) (y : Y) (a : A) (b : B) : affineBehavior lam x y a b = p x y a b := by
      rw [affineBehavior_eq_sum_mul]
      -- Define single-player indicator differences
      let eA : (X → A) → ℝ := fun f ↦ if f x = a then 1 else 0
      let eB : (Y → B) → ℝ := fun g ↦ if g y = b then 1 else 0
      have hdet (t : DetStrategy X Y A B) : detEval t x y a b = eA t.alice * eB t.bob := by
        simp only [detEval, eA, eB]
        by_cases h1 : t.alice x = a <;> by_cases h2 : t.bob y = b <;> simp [h1, h2]
      have h1 : ∑ s, δ ⟨A0, B0⟩ s * detEval s x y a b = eA A0 * eB B0 := by
        rw [heval_δ, hdet]
      have h2 : ∑ s, (∑ x' : X, ∑ a' ∈ univ.erase a₀,
          pA x' a' * (δ ⟨A1 x' a', B0⟩ s - δ ⟨A0, B0⟩ s)) * detEval s x y a b =
          (∑ x' : X, ∑ a' ∈ univ.erase a₀, pA x' a' * (eA (A1 x' a') - eA A0)) * eB B0 := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [← Finset.mul_sum]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, heval_δ, heval_δ, hdet, hdet]
      have h3 : ∑ s, (∑ y' : Y, ∑ b' ∈ univ.erase b₀,
          pB y' b' * (δ ⟨A0, B1 y' b'⟩ s - δ ⟨A0, B0⟩ s)) * detEval s x y a b =
          eA A0 * (∑ y' : Y, ∑ b' ∈ univ.erase b₀, pB y' b' * (eB (B1 y' b') - eB B0)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [← Finset.mul_sum]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, heval_δ, heval_δ, hdet, hdet]
        ring
      have h4 : ∑ s, (∑ x' : X, ∑ y' : Y, ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
          p x' y' a' b' * (δ ⟨A1 x' a', B1 y' b'⟩ s - δ ⟨A1 x' a', B0⟩ s -
            δ ⟨A0, B1 y' b'⟩ s + δ ⟨A0, B0⟩ s)) * detEval s x y a b =
          ∑ x' : X, ∑ y' : Y, ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
            p x' y' a' b' * ((eA (A1 x' a') - eA A0) * (eB (B1 y' b') - eB B0)) := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [← Finset.mul_sum]
        simp_rw [add_mul, sub_mul]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          heval_δ, heval_δ, heval_δ, heval_δ, hdet, hdet, hdet, hdet]
        ring
      have hsplit : ∑ s, lam s * detEval s x y a b =
          (∑ s, δ ⟨A0, B0⟩ s * detEval s x y a b) +
          (∑ s, (∑ x' : X, ∑ a' ∈ univ.erase a₀,
            pA x' a' * (δ ⟨A1 x' a', B0⟩ s - δ ⟨A0, B0⟩ s)) * detEval s x y a b) +
          (∑ s, (∑ y' : Y, ∑ b' ∈ univ.erase b₀,
            pB y' b' * (δ ⟨A0, B1 y' b'⟩ s - δ ⟨A0, B0⟩ s)) * detEval s x y a b) +
          (∑ s, (∑ x' : X, ∑ y' : Y, ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
            p x' y' a' b' * (δ ⟨A1 x' a', B1 y' b'⟩ s - δ ⟨A1 x' a', B0⟩ s -
              δ ⟨A0, B1 y' b'⟩ s + δ ⟨A0, B0⟩ s)) * detEval s x y a b) := by
        simp only [lam, add_mul, Finset.sum_add_distrib]
      rw [hsplit, h1, h2, h3, h4]
      have hdA (x' : X) (a' : A) (ha' : a' ≠ a₀) :
          eA (A1 x' a') - eA A0 =
            if x' = x then (if a' = a then 1 else 0) - (if a₀ = a then 1 else 0) else 0 := by
        simp only [eA, A1, A0]
        by_cases hx' : x' = x
        · subst hx'; simp
        · simp [hx', Function.update_of_ne (Ne.symm hx')]
      have hdB (y' : Y) (b' : B) (hb' : b' ≠ b₀) :
          eB (B1 y' b') - eB B0 =
            if y' = y then (if b' = b then 1 else 0) - (if b₀ = b then 1 else 0) else 0 := by
        simp only [eB, B1, B0]
        by_cases hy' : y' = y
        · subst hy'; simp
        · simp [hy', Function.update_of_ne (Ne.symm hy')]
      have hSA : ∑ x' : X, ∑ a' ∈ univ.erase a₀, pA x' a' * (eA (A1 x' a') - eA A0) =
          pA x a - eA A0 := by
        have hstep : ∀ x' : X, ∑ a' ∈ univ.erase a₀, pA x' a' * (eA (A1 x' a') - eA A0) =
            if x' = x then
              ∑ a' ∈ univ.erase a₀, pA x' a' *
                ((if a' = a then 1 else 0) - (if a₀ = a then 1 else 0))
            else 0 := fun x' ↦ by
          by_cases hx' : x' = x
          · simp only [hx', ↓reduceIte]
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            rw [hdA x a' (mem_erase.mp ha').1]; simp
          · simp only [hx', ↓reduceIte]
            refine Finset.sum_eq_zero fun a' ha' ↦ ?_
            rw [hdA x' a' (mem_erase.mp ha').1]; simp [hx']
        simp only [hstep, Finset.sum_ite_eq', mem_univ, ite_true]
        by_cases ha : a = a₀
        · subst ha
          have hsub : ∑ a' ∈ univ.erase a, pA x a' = 1 - pA x a := by
            have := Finset.add_sum_erase univ (pA x) (mem_univ a)
            linarith [hpA_sum x]
          have hzero : ∑ a' ∈ univ.erase a, pA x a' *
              ((if a' = a then (1 : ℝ) else 0) - (if a = a then 1 else 0)) =
              -(∑ a' ∈ univ.erase a, pA x a') := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            simp [(mem_erase.mp ha').1]
          rw [hzero, hsub]
          simp [eA, A0]
        · have hne : a₀ ≠ a := Ne.symm ha
          have hmem : a ∈ univ.erase a₀ := mem_erase.mpr ⟨ha, mem_univ a⟩
          have hval : ∑ a' ∈ univ.erase a₀, pA x a' *
              ((if a' = a then (1 : ℝ) else 0) - (if a₀ = a then 1 else 0)) = pA x a := by
            simp [hne, hmem]
          rw [hval]
          simp [eA, A0, hne]
      have hSB : ∑ y' : Y, ∑ b' ∈ univ.erase b₀, pB y' b' * (eB (B1 y' b') - eB B0) =
          pB y b - eB B0 := by
        have hstep : ∀ y' : Y, ∑ b' ∈ univ.erase b₀, pB y' b' * (eB (B1 y' b') - eB B0) =
            if y' = y then
              ∑ b' ∈ univ.erase b₀, pB y' b' *
                ((if b' = b then 1 else 0) - (if b₀ = b then 1 else 0))
            else 0 := fun y' ↦ by
          by_cases hy' : y' = y
          · simp only [hy', ↓reduceIte]
            refine Finset.sum_congr rfl fun b' hb' ↦ ?_
            rw [hdB y b' (mem_erase.mp hb').1]; simp
          · simp only [hy', ↓reduceIte]
            refine Finset.sum_eq_zero fun b' hb' ↦ ?_
            rw [hdB y' b' (mem_erase.mp hb').1]; simp [hy']
        simp only [hstep, Finset.sum_ite_eq', mem_univ, ite_true]
        by_cases hb : b = b₀
        · subst hb
          have hsub : ∑ b' ∈ univ.erase b, pB y b' = 1 - pB y b := by
            have := Finset.add_sum_erase univ (pB y) (mem_univ b)
            linarith [hpB_sum y]
          have hzero : ∑ b' ∈ univ.erase b, pB y b' *
              ((if b' = b then (1 : ℝ) else 0) - (if b = b then 1 else 0)) =
              -(∑ b' ∈ univ.erase b, pB y b') := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b' hb' ↦ ?_
            simp [(mem_erase.mp hb').1]
          rw [hzero, hsub]
          simp [eB, B0]
        · have hne : b₀ ≠ b := Ne.symm hb
          have hmem : b ∈ univ.erase b₀ := mem_erase.mpr ⟨hb, mem_univ b⟩
          have hval : ∑ b' ∈ univ.erase b₀, pB y b' *
              ((if b' = b then (1 : ℝ) else 0) - (if b₀ = b then 1 else 0)) = pB y b := by
            simp [hne, hmem]
          rw [hval]
          simp [eB, B0, hne]
      have hS4 : ∑ x' : X, ∑ y' : Y, ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
          p x' y' a' b' * ((eA (A1 x' a') - eA A0) * (eB (B1 y' b') - eB B0)) =
          p x y a b - pA x a * eB B0 - eA A0 * pB y b + eA A0 * eB B0 := by
        have hstep1 : ∀ x' : X, ∑ y' : Y, ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
            p x' y' a' b' * ((eA (A1 x' a') - eA A0) * (eB (B1 y' b') - eB B0)) =
            if x' = x then
              ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
                p x y a' b' * (((if a' = a then (1 : ℝ) else 0) - (if a₀ = a then 1 else 0)) *
                  ((if b' = b then 1 else 0) - (if b₀ = b then 1 else 0)))
            else 0 := fun x' ↦ by
          by_cases hx' : x' = x
          · subst x'
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun a' ha' ↦ Finset.sum_congr rfl fun b' hb' ↦ ?_
              rw [hdA x a' (mem_erase.mp ha').1, hdB y b' (mem_erase.mp hb').1]
              simp
            · intro y' _ hy'
              refine Finset.sum_eq_zero fun a' ha' ↦ Finset.sum_eq_zero fun b' hb' ↦ ?_
              rw [hdB y' b' (mem_erase.mp hb').1]; simp [hy']
            · intro h; exact (h (mem_univ y)).elim
          · simp only [hx', ↓reduceIte]
            refine Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun a' ha' ↦
              Finset.sum_eq_zero fun b' _ ↦ ?_
            rw [hdA x' a' (mem_erase.mp ha').1]; simp [hx']
        simp only [hstep1, Finset.sum_ite_eq', mem_univ, ite_true]
        by_cases ha : a = a₀ <;> by_cases hb : b = b₀
        · subst ha; subst hb
          have hsimp : ∑ a' ∈ univ.erase a, ∑ b' ∈ univ.erase b,
              p x y a' b' * (((if a' = a then (1 : ℝ) else 0) - (if a = a then 1 else 0)) *
                ((if b' = b then 1 else 0) - (if b = b then 1 else 0))) =
              ∑ a' ∈ univ.erase a, ∑ b' ∈ univ.erase b, p x y a' b' := by
            refine Finset.sum_congr rfl fun a' ha' ↦ Finset.sum_congr rfl fun b' hb' ↦ ?_
            simp [(mem_erase.mp ha').1, (mem_erase.mp hb').1]
          rw [hsimp]
          have hinner (a' : A) : ∑ b' ∈ univ.erase b, p x y a' b' = pA x a' - p x y a' b := by
            have := Finset.add_sum_erase univ (fun b' ↦ p x y a' b') (mem_univ b)
            linarith [hpA_eq x y a']
          simp_rw [hinner, Finset.sum_sub_distrib]
          have hsum1 : ∑ a' ∈ univ.erase a, pA x a' = 1 - pA x a := by
            have := Finset.add_sum_erase univ (pA x) (mem_univ a)
            linarith [hpA_sum x]
          have hsum2 : ∑ a' ∈ univ.erase a, p x y a' b = pB y b - p x y a b := by
            have := Finset.add_sum_erase univ (fun a' ↦ p x y a' b) (mem_univ a)
            linarith [hpB_eq x y b]
          rw [hsum1, hsum2]
          simp [eA, eB, A0, B0]
          ring
        · subst ha
          have hne : b₀ ≠ b := Ne.symm hb
          have hmem : b ∈ univ.erase b₀ := mem_erase.mpr ⟨hb, mem_univ b⟩
          have hsimp : ∑ a' ∈ univ.erase a, ∑ b' ∈ univ.erase b₀,
              p x y a' b' * (((if a' = a then (1 : ℝ) else 0) - (if a = a then 1 else 0)) *
                ((if b' = b then 1 else 0) - (if b₀ = b then 1 else 0))) =
              -(∑ a' ∈ univ.erase a, p x y a' b) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            have ha'ne : a' ≠ a := (mem_erase.mp ha').1
            simp [ha'ne, hne, hmem]
          have hsum2 : ∑ a' ∈ univ.erase a, p x y a' b = pB y b - p x y a b := by
            have := Finset.add_sum_erase univ (fun a' ↦ p x y a' b) (mem_univ a)
            linarith [hpB_eq x y b]
          rw [hsimp, hsum2]
          simp [eA, eB, A0, B0, hne]
        · subst hb
          have hne : a₀ ≠ a := Ne.symm ha
          have hmem : a ∈ univ.erase a₀ := mem_erase.mpr ⟨ha, mem_univ a⟩
          have hsimp : ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b,
              p x y a' b' * (((if a' = a then (1 : ℝ) else 0) - (if a₀ = a then 1 else 0)) *
                ((if b' = b then 1 else 0) - (if b = b then 1 else 0))) =
              -(∑ b' ∈ univ.erase b, p x y a b') := by
            rw [Finset.sum_eq_single a]
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b' hb' ↦ ?_
              simp [(mem_erase.mp hb').1, hne]
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ ↦ ?_
              simp [ha', hne]
            · intro h; exact (h hmem).elim
          have hsum1 : ∑ b' ∈ univ.erase b, p x y a b' = pA x a - p x y a b := by
            have := Finset.add_sum_erase univ (fun b' ↦ p x y a b') (mem_univ b)
            linarith [hpA_eq x y a]
          rw [hsimp, hsum1]
          simp [eA, eB, A0, B0, hne]
        · have hneA : a₀ ≠ a := Ne.symm ha
          have hneB : b₀ ≠ b := Ne.symm hb
          have hmemA : a ∈ univ.erase a₀ := mem_erase.mpr ⟨ha, mem_univ a⟩
          have hmemB : b ∈ univ.erase b₀ := mem_erase.mpr ⟨hb, mem_univ b⟩
          have hsimp : ∑ a' ∈ univ.erase a₀, ∑ b' ∈ univ.erase b₀,
              p x y a' b' * (((if a' = a then (1 : ℝ) else 0) - (if a₀ = a then 1 else 0)) *
                ((if b' = b then 1 else 0) - (if b₀ = b then 1 else 0))) = p x y a b := by
            simp [hneA, hneB, hmemA, hmemB]
          rw [hsimp]
          simp [eA, eB, A0, B0, hneA, hneB]
      rw [hSA, hSB, hS4]
      ring
    refine ⟨lam, ⟨hsum_lam, fun x y a b ↦ ?_⟩, ?_⟩
    · rw [hbeh]; exact hp.1.1 x y a b
    · funext x y a b; exact (hbeh x y a b).symm
  · rintro ⟨lam, hlam, rfl⟩
    exact isNonSignaling_affineBehavior hlam

/-! ### Four certificate game models (`CG`, `CGpub`, `CG*`, `CGns`) -/

/-- Predicate asserting that a deterministic strategy pair `(A, B)` wins the certificate game for
`f` on input pair `(x, y) ∈ f⁻¹(0) × f⁻¹(1)`. -/
@[expose] def IsCorrect {n : ℕ} {f : PartialBoolFn n}
    (s : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n)) (x : Dom0 f) (y : Dom1 f) : Prop :=
  s.alice x = s.bob y ∧ x.val (s.alice x) ≠ y.val (s.alice x)

instance instDecidableIsCorrect {n : ℕ} {f : PartialBoolFn n}
    (s : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n)) (x : Dom0 f) (y : Dom1 f) :
    Decidable (IsCorrect s x y) :=
  inferInstanceAs (Decidable (s.alice x = s.bob y ∧ x.val (s.alice x) ≠ y.val (s.alice x)))

/-- A private-coin strategy for `f`: for every input `z` in the domain of `f`, a probability
distribution `p z` over `Fin n`. -/
@[expose] def IsPrivateStrategy {n : ℕ} (f : PartialBoolFn n) (p : BitString n → Fin n → ℝ) :
    Prop :=
  ∀ z, (f z).isSome → (∀ i, 0 ≤ p z i) ∧ ∑ i : Fin n, p z i = 1

/-- Winning probability `ω(p; x, y)` of a private-coin strategy `p` on `(x, y)`. -/
@[expose] def privateWinProb {n : ℕ} (p : BitString n → Fin n → ℝ) (x y : BitString n) : ℝ :=
  ∑ i : Fin n, if x i ≠ y i then p x i * p y i else 0

/-- Private-coin certificate game complexity `CG(f)`. -/
noncomputable def certGamePriv {n : ℕ} (f : PartialBoolFn n) : ℝ :=
  if IsNonconstant f then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ p, IsPrivateStrategy f p ∧
      ∀ x y, f x = some false → f y = some true → 1 ≤ c * privateWinProb p x y}
  else 0

/-- A public-coin strategy for `f`: a probability distribution over pairs of deterministic
strategies `(A, B)`. -/
@[expose] def IsPublicStrategy {n : ℕ} (f : PartialBoolFn n)
    (p : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1

/-- Winning probability `ω^pub(p; x, y)` (also used for affine non-signaling weights `lam`) on
`(x, y) ∈ f⁻¹(0) × f⁻¹(1)`. -/
@[expose] def publicWinProb {n : ℕ} (f : PartialBoolFn n)
    (p : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ) (x : Dom0 f) (y : Dom1 f) : ℝ :=
  ∑ s, if IsCorrect s x y then p s else 0

/-- Public-coin certificate game complexity `CGpub(f)`. -/
noncomputable def certGamePub {n : ℕ} (f : PartialBoolFn n) : ℝ :=
  if IsNonconstant f then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ p, IsPublicStrategy f p ∧
      ∀ x y, 1 ≤ c * publicWinProb f p x y}
  else 0

/-- A shared-entanglement projective quantum strategy for the certificate game of `f` on finite
Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}`. -/
structure QuantumStrategy {n : ℕ} (f : PartialBoolFn n) (dA dB : ℕ) where
  /-- Shared bipartite unit state `|Ψ_{AB}⟩ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
  state : EuclideanSpace ℂ (Fin dA × Fin dB)
  /-- Normalization `‖Ψ_{AB}‖ = 1`. -/
  norm_state : ‖state‖ = 1
  /-- Alice's measurement family `{M_A(x)}_{x ∈ f⁻¹(0)}`. -/
  measA : Dom0 f → Quantum.POVM (Fin n) (Fin dA)
  /-- Idempotency `P_{A;x,i}² = P_{A;x,i}` (projective measurement). -/
  projA : ∀ x i, (measA x).effect i * (measA x).effect i = (measA x).effect i
  /-- Mutual orthogonality `P_{A;x,i} P_{A;x,j} = 0` for `i ≠ j`. -/
  orthA : ∀ x i j, i ≠ j → (measA x).effect i * (measA x).effect j = 0
  /-- Bob's measurement family `{M_B(y)}_{y ∈ f⁻¹(1)}`. -/
  measB : Dom1 f → Quantum.POVM (Fin n) (Fin dB)
  /-- Idempotency `P_{B;y,i}² = P_{B;y,i}` (projective measurement). -/
  projB : ∀ y i, (measB y).effect i * (measB y).effect i = (measB y).effect i
  /-- Mutual orthogonality `P_{B;y,i} P_{B;y,j} = 0` for `i ≠ j`. -/
  orthB : ∀ y i j, i ≠ j → (measB y).effect i * (measB y).effect j = 0

/-- Winning probability `ω^*(S; x, y)` of a shared-entanglement quantum strategy `S` on `(x, y)`. -/
noncomputable def quantumWinProb {n dA dB : ℕ} {f : PartialBoolFn n}
    (S : QuantumStrategy f dA dB) (x : Dom0 f) (y : Dom1 f) : ℝ :=
  ∑ i : Fin n, if x.val i ≠ y.val i then
    ((S.measA x).kronecker (S.measB y)).prob S.state (i, i) else 0

/-- Shared-entanglement quantum certificate game complexity `CG*(f)`. -/
noncomputable def certGameQuantum {n : ℕ} (f : PartialBoolFn n) : ℝ :=
  if IsNonconstant f then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ (dA dB : ℕ) (S : QuantumStrategy f dA dB),
      ∀ x y, 1 ≤ c * quantumWinProb S x y}
  else 0

/-- Non-signaling certificate game complexity `CGns(f)`, stated via the affine-combination
formulation. -/
noncomputable def certGameNS {n : ℕ} (f : PartialBoolFn n) : ℝ :=
  if IsNonconstant f then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ lam, IsNonSignalingAffine lam ∧
      ∀ x y, 1 ≤ c * publicWinProb f lam x y}
  else 0

/-- Winning probability of a general behavior `p(i, j | x, y)` on `(x, y)`. -/
@[expose] def behaviorWinProb {n : ℕ} {f : PartialBoolFn n}
    (p : Dom0 f → Dom1 f → Fin n → Fin n → ℝ) (x : Dom0 f) (y : Dom1 f) : ℝ :=
  ∑ i : Fin n, if x.val i ≠ y.val i then p x y i i else 0

/-- On any `lam`, `publicWinProb f lam x y` equals `behaviorWinProb (affineBehavior lam) x y`. -/
theorem publicWinProb_eq_behaviorWinProb_affineBehavior {n : ℕ} (f : PartialBoolFn n)
    (lam : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ) (x : Dom0 f) (y : Dom1 f) :
    publicWinProb f lam x y = behaviorWinProb (affineBehavior lam) x y := by
  have hrhs : behaviorWinProb (affineBehavior lam) x y =
      ∑ i : Fin n, ∑ s : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n),
        if x.val i ≠ y.val i ∧ s.alice x = i ∧ s.bob y = i then lam s else 0 := by
    simp only [behaviorWinProb, affineBehavior]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x.val i ≠ y.val i
    · simp [h]
    · simp [h]
  rw [hrhs, Finset.sum_comm, publicWinProb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : s.alice x = s.bob y
  · rw [Finset.sum_eq_single (s.alice x)]
    · by_cases h2 : x.val (s.alice x) ≠ y.val (s.alice x)
      · simp [IsCorrect, h1]
      · simp [IsCorrect, h1]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h; exact (h (mem_univ _)).elim
  · have hnc : ¬IsCorrect s x y := fun hc ↦ h1 hc.1
    rw [ite_eq_right hnc]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h3
    · exact (h1 (h3.2.1.trans h3.2.2.symm)).elim
    · rfl

/-- Behavior-level characterization of `CGns(f)`: minimizing over non-signaling affine combinations
is equivalent to minimizing over non-signaling behaviors `p(i, j | x, y)`. -/
theorem certGameNS_eq_sInf_behavior {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) :
    certGameNS f = sInf {c : ℝ | 0 ≤ c ∧ ∃ p : Dom0 f → Dom1 f → Fin n → Fin n → ℝ,
      IsNonSignaling p ∧ ∀ x y, 1 ≤ c * behaviorWinProb p x y} := by
  have : Nonempty (Dom0 f) := nonempty_dom0_of_isNonconstant hf
  have : Nonempty (Dom1 f) := nonempty_dom1_of_isNonconstant hf
  have : Nonempty (Fin n) := ⟨⟨0, pos_of_isNonconstant hf⟩⟩
  rw [certGameNS, ite_eq_left hf]
  congr 1
  ext c
  constructor
  · rintro ⟨hc, lam, hlam, hwin⟩
    refine ⟨hc, affineBehavior lam, isNonSignaling_affineBehavior hlam, fun x y ↦ ?_⟩
    rw [← publicWinProb_eq_behaviorWinProb_affineBehavior]
    exact hwin x y
  · rintro ⟨hc, p, hp, hwin⟩
    obtain ⟨lam, hlam, rfl⟩ := (isNonSignaling_iff_exists_affine p).mp hp
    refine ⟨hc, lam, hlam, fun x y ↦ ?_⟩
    rw [publicWinProb_eq_behaviorWinProb_affineBehavior]
    exact hwin x y

/-! ### Basic feasibility, nonnegativity, and upper-bound rules -/

/-- Every public-coin strategy is a valid non-signaling affine combination. -/
theorem isNonSignalingAffine_of_public {n : ℕ} {f : PartialBoolFn n}
    {q : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ} (hq : IsPublicStrategy f q) :
    IsNonSignalingAffine q :=
  ⟨hq.2, fun _ _ _ _ ↦ Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact hq.1 s; exact le_rfl]⟩

/-- Uniform private-coin strategy achieves winning probability `≥ 1 / n²` on every valid pair. -/
theorem exists_privateStrategy_feasible {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) :
    ∃ p, IsPrivateStrategy f p ∧
      ∀ x y, f x = some false → f y = some true → 1 ≤ ((n : ℝ) ^ 2) * privateWinProb p x y := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun _ _ ↦ (n : ℝ)⁻¹, fun _ _ ↦ ⟨fun _ ↦ by positivity, ?_⟩, fun x y hx hy ↦ ?_⟩
  · simp [Finset.sum_const, hnR.ne']
  · obtain ⟨i₀, hi₀⟩ := exists_ne_of_dom0_dom1 hx hy
    have hge : (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ privateWinProb (fun _ _ ↦ (n : ℝ)⁻¹) x y := by
      have hmem : i₀ ∈ (univ : Finset (Fin n)) := mem_univ i₀
      have hterm := Finset.single_le_sum (s := (univ : Finset (Fin n)))
        (f := fun i : Fin n ↦ if x i ≠ y i then (n : ℝ)⁻¹ * (n : ℝ)⁻¹ else 0)
        (fun i _ ↦ by split_ifs <;> positivity) hmem
      simpa [hi₀, privateWinProb] using hterm
    calc (1 : ℝ) = (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by field_simp
      _ ≤ (n : ℝ) ^ 2 * privateWinProb (fun _ _ ↦ (n : ℝ)⁻¹) x y :=
          mul_le_mul_of_nonneg_left hge (by positivity)

/-- Every private-coin strategy lifts to a public-coin strategy with identical winning
probabilities. -/
theorem exists_publicStrategy_of_private {n : ℕ} {f : PartialBoolFn n}
    {p : BitString n → Fin n → ℝ} (hp : IsPrivateStrategy f p) :
    ∃ q, IsPublicStrategy f q ∧
      ∀ x y, publicWinProb f q x y = privateWinProb p x.val y.val := by
  let q : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ := fun s ↦
    (∏ x : Dom0 f, p x.val (s.alice x)) * (∏ y : Dom1 f, p y.val (s.bob y))
  have hp0 (x : Dom0 f) : (∀ i, 0 ≤ p x.val i) ∧ ∑ i : Fin n, p x.val i = 1 :=
    hp x.val (by simp [x.property])
  have hp1 (y : Dom1 f) : (∀ i, 0 ≤ p y.val i) ∧ ∑ i : Fin n, p y.val i = 1 :=
    hp y.val (by simp [y.property])
  have hq_nonneg (s : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n)) : 0 ≤ q s :=
    mul_nonneg (Finset.prod_nonneg fun x _ ↦ (hp0 x).1 _)
      (Finset.prod_nonneg fun y _ ↦ (hp1 y).1 _)
  have hsumA : ∑ A : Dom0 f → Fin n, ∏ x : Dom0 f, p x.val (A x) = 1 := by
    rw [← Fintype.prod_sum (fun (x : Dom0 f) (i : Fin n) ↦ p x.val i)]
    exact Finset.prod_eq_one fun x _ ↦ (hp0 x).2
  have hsumB : ∑ B : Dom1 f → Fin n, ∏ y : Dom1 f, p y.val (B y) = 1 := by
    rw [← Fintype.prod_sum (fun (y : Dom1 f) (i : Fin n) ↦ p y.val i)]
    exact Finset.prod_eq_one fun y _ ↦ (hp1 y).2
  have hq_sum : ∑ s, q s = 1 := by
    rw [← Equiv.sum_comp (detStrategyEquiv (Dom0 f) (Dom1 f) (Fin n) (Fin n)).symm]
    simp only [q, detStrategyEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsumB, mul_one]
    exact hsumA
  have hmargA (x₀ : Dom0 f) (i : Fin n) :
      ∑ A : Dom0 f → Fin n, (if A x₀ = i then ∏ x : Dom0 f, p x.val (A x) else 0) =
        p x₀.val i := by
    have hrew : ∀ A : Dom0 f → Fin n,
        (if A x₀ = i then ∏ x : Dom0 f, p x.val (A x) else 0) =
          ∏ x : Dom0 f, (if x = x₀ then (if A x = i then p x.val (A x) else 0)
            else p x.val (A x)) := fun A ↦ by
      by_cases hA : A x₀ = i
      · simp only [hA, ↓reduceIte]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        by_cases hx : x = x₀
        · subst hx; simp [hA]
        · simp [hx]
      · simp only [hA, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (mem_univ x₀) (by simp [hA])
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (x : Dom0 f) (k : Fin n) ↦
      if x = x₀ then (if k = i then p x.val k else 0) else p x.val k)]
    rw [Finset.prod_eq_single x₀]
    · simp
    · intro x _ hx
      simp [hx, (hp0 x).2]
    · intro h; exact (h (mem_univ x₀)).elim
  have hmargB (y₀ : Dom1 f) (j : Fin n) :
      ∑ B : Dom1 f → Fin n, (if B y₀ = j then ∏ y : Dom1 f, p y.val (B y) else 0) =
        p y₀.val j := by
    have hrew : ∀ B : Dom1 f → Fin n,
        (if B y₀ = j then ∏ y : Dom1 f, p y.val (B y) else 0) =
          ∏ y : Dom1 f, (if y = y₀ then (if B y = j then p y.val (B y) else 0)
            else p y.val (B y)) := fun B ↦ by
      by_cases hB : B y₀ = j
      · simp only [hB, ↓reduceIte]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        by_cases hy : y = y₀
        · subst hy; simp [hB]
        · simp [hy]
      · simp only [hB, ↓reduceIte]
        symm
        exact Finset.prod_eq_zero (mem_univ y₀) (by simp [hB])
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (y : Dom1 f) (k : Fin n) ↦
      if y = y₀ then (if k = j then p y.val k else 0) else p y.val k)]
    rw [Finset.prod_eq_single y₀]
    · simp
    · intro y _ hy
      simp [hy, (hp1 y).2]
    · intro h; exact (h (mem_univ y₀)).elim
  refine ⟨q, ⟨hq_nonneg, hq_sum⟩, fun x y ↦ ?_⟩
  rw [publicWinProb_eq_behaviorWinProb_affineBehavior]
  simp only [behaviorWinProb, privateWinProb, affineBehavior]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : x.val i ≠ y.val i
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    rw [← Equiv.sum_comp (detStrategyEquiv (Dom0 f) (Dom1 f) (Fin n) (Fin n)).symm]
    simp only [q, detStrategyEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    have hsplit : ∀ A : Dom0 f → Fin n, ∀ B : Dom1 f → Fin n,
        (if A x = i ∧ B y = i then
            (∏ u : Dom0 f, p u.val (A u)) * (∏ v : Dom1 f, p v.val (B v))
          else 0) =
          (if A x = i then ∏ u : Dom0 f, p u.val (A u) else 0) *
            (if B y = i then ∏ v : Dom1 f, p v.val (B v) else 0) := fun A B ↦ by
      by_cases hA : A x = i <;> by_cases hB : B y = i <;> simp [hA, hB]
    simp_rw [hsplit, ← Finset.mul_sum, hmargB y i, ← Finset.sum_mul, hmargA x i]
  · simp [hxy]

/-- Every public-coin strategy can be simulated exactly by a projective shared-entanglement quantum
strategy. -/
theorem exists_quantumStrategy_of_public {n : ℕ} {f : PartialBoolFn n}
    {p : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ} (hp : IsPublicStrategy f p) :
    ∃ (d : ℕ) (S : QuantumStrategy f d d), ∀ x y, quantumWinProb S x y = publicWinProb f p x y := by
  let D := Fintype.card (DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n))
  let e : Fin D ≃ DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) := (Fintype.equivFin _).symm
  let ψ : EuclideanSpace ℂ (Fin D × Fin D) :=
    WithLp.toLp 2 fun k ↦ if k.1 = k.2 then (Real.sqrt (p (e k.1)) : ℂ) else 0
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    have hrow (a : Fin D) : ∑ b : Fin D, ‖ψ.ofLp (a, b)‖ ^ 2 = p (e a) := by
      rw [Finset.sum_eq_single a]
      · simp only [ψ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hp.1 (e a))]
      · intro b _ hba; simp [ψ, Ne.symm hba]
      · intro h; exact (h (mem_univ a)).elim
    simp_rw [hrow]
    rw [Equiv.sum_comp e p]
    exact hp.2
  -- Diagonal 0-1 projective measurements for Alice and Bob
  let diagProj (P : Fin D → Prop) [DecidablePred P] : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.diagonal fun a ↦ if P a then 1 else 0
  have hdiag_mul (P Q : Fin D → Prop) [DecidablePred P] [DecidablePred Q] :
      diagProj P * diagProj Q = diagProj (fun a ↦ P a ∧ Q a) := by
    simp only [diagProj, Matrix.diagonal_mul_diagonal]
    congr 1; funext a
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]
  have hdiag_psd (P : Fin D → Prop) [DecidablePred P] : (diagProj P).PosSemidef := by
    have hsq : diagProj P = (diagProj P)ᴴ * diagProj P := by
      have hH : (diagProj P)ᴴ = diagProj P := by
        simp only [diagProj, Matrix.diagonal_conjTranspose]
        congr 1; funext a; by_cases h : P a <;> simp [h]
      rw [hH, hdiag_mul]
      congr 1; funext a; simp
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  let mA (x : Dom0 f) : Quantum.POVM (Fin n) (Fin D) :=
    { effect := fun i ↦ diagProj (fun a ↦ (e a).alice x = i)
      posSemidef := fun i ↦ hdiag_psd _
      sum_effect := by
        ext a b
        simp only [Matrix.sum_apply, diagProj, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab] }
  let mB (y : Dom1 f) : Quantum.POVM (Fin n) (Fin D) :=
    { effect := fun i ↦ diagProj (fun a ↦ (e a).bob y = i)
      posSemidef := fun i ↦ hdiag_psd _
      sum_effect := by
        ext a b
        simp only [Matrix.sum_apply, diagProj, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab] }
  let S : QuantumStrategy f D D :=
    { state := ψ
      norm_state := hψ_norm
      measA := mA
      projA := fun x i ↦ by
        simp only [mA, hdiag_mul]
        congr 1; funext a; simp
      orthA := fun x i j hij ↦ by
        simp only [mA, hdiag_mul, diagProj]
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs with h1 h2
        · exact (hij (h2.1.symm.trans h2.2)).elim
        · rfl
        · rfl
      measB := mB
      projB := fun y i ↦ by
        simp only [mB, hdiag_mul]
        congr 1; funext a; simp
      orthB := fun y i j hij ↦ by
        simp only [mB, hdiag_mul, diagProj]
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs with h1 h2
        · exact (hij (h2.1.symm.trans h2.2)).elim
        · rfl
        · rfl }
  refine ⟨D, S, fun x y ↦ ?_⟩
  rw [publicWinProb_eq_behaviorWinProb_affineBehavior]
  simp only [quantumWinProb, behaviorWinProb, affineBehavior]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxy : x.val i ≠ y.val i
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    have hprob : ((S.measA x).kronecker (S.measB y)).prob S.state (i, i) =
        ∑ a : Fin D, if (e a).alice x = i ∧ (e a).bob y = i then p (e a) else 0 := by
      change (∑ k : Fin D × Fin D, star (ψ.ofLp k) *
          ∑ l : Fin D × Fin D,
            ((mA x).effect i ⊗ₖ (mB y).effect i) k l * ψ.ofLp l).re = _
      rw [Fintype.sum_prod_type]
      have hterm (a : Fin D) :
          ∑ b : Fin D, star (ψ.ofLp (a, b)) *
            ∑ l : Fin D × Fin D, ((mA x).effect i ⊗ₖ (mB y).effect i) (a, b) l * ψ.ofLp l =
            if (e a).alice x = i ∧ (e a).bob y = i then (p (e a) : ℂ) else 0 := by
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp only [ψ, mA, mB, diagProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
                ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              by_cases hA : (e a).alice x = i <;> by_cases hB : (e a).bob y = i
              · simp only [hA, hB, and_self, ↓reduceIte, mul_one, one_mul]
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp.1 (e a))]
              · simp [hA, hB]
              · simp [hA, hB]
              · simp [hA, hB]
            · intro d _ hda
              simp [mB, diagProj, Matrix.kroneckerMap_apply, Ne.symm hda]
            · intro h; exact (h (mem_univ a)).elim
          · intro c _ hca
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            simp [mA, diagProj, Matrix.kroneckerMap_apply, Ne.symm hca]
          · intro h; exact (h (mem_univ a)).elim
        · intro b _ hba
          simp [ψ, Ne.symm hba]
        · intro h; exact (h (mem_univ a)).elim
      simp_rw [hterm]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    rw [hprob]
    exact Equiv.sum_comp e (fun s ↦ if s.alice x = i ∧ s.bob y = i then p s else 0)
  · simp [hxy]

/-- Every shared-entanglement quantum strategy induces a non-signaling behavior. -/
theorem isNonSignaling_quantumBehavior {n dA dB : ℕ} {f : PartialBoolFn n}
    (S : QuantumStrategy f dA dB) :
    IsNonSignaling (fun (x : Dom0 f) (y : Dom1 f) (i j : Fin n) ↦
      ((S.measA x).kronecker (S.measB y)).prob S.state (i, j)) := by
  refine ⟨⟨fun x y i j ↦ Quantum.POVM.prob_nonneg _ _ _, fun x y ↦ ?_⟩,
    fun x y y' i ↦ ?_, fun x x' y j ↦ ?_⟩
  · have h := Quantum.POVM.sum_prob ((S.measA x).kronecker (S.measB y)) S.state
    rw [S.norm_state, one_pow, Fintype.sum_prod_type] at h
    exact h
  · -- Alice's marginal equals `Re ⟨Ψ | (P_{A;x,i} ⊗ I) | Ψ⟩`, independent of Bob's input
    have hmarg (z : Dom1 f) :
        ∑ j : Fin n, ((S.measA x).kronecker (S.measB z)).prob S.state (i, j) =
          (star S.state.ofLp ⬝ᵥ
            ((((S.measA x).effect i) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *ᵥ S.state.ofLp)).re := by
      simp only [Quantum.POVM.prob, Quantum.POVM.kronecker, ← Complex.re_sum]
      have hsum : ∑ j : Fin n, star S.state.ofLp ⬝ᵥ
            (((S.measA x).effect i ⊗ₖ (S.measB z).effect j) *ᵥ S.state.ofLp) =
          star S.state.ofLp ⬝ᵥ
            ((∑ j : Fin n, (S.measA x).effect i ⊗ₖ (S.measB z).effect j) *ᵥ S.state.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hkron : ∑ j : Fin n, (S.measA x).effect i ⊗ₖ (S.measB z).effect j =
          (S.measA x).effect i ⊗ₖ ∑ j : Fin n, (S.measB z).effect j := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.sum_apply, Finset.mul_sum]
      rw [hsum, hkron, (S.measB z).sum_effect]
    rw [hmarg y, hmarg y']
  · -- Bob's marginal equals `Re ⟨Ψ | (I ⊗ P_{B;y,j}) | Ψ⟩`, independent of Alice's input
    have hmarg (z : Dom0 f) :
        ∑ i : Fin n, ((S.measA z).kronecker (S.measB y)).prob S.state (i, j) =
          (star S.state.ofLp ⬝ᵥ
            (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ ((S.measB y).effect j)) *ᵥ S.state.ofLp)).re := by
      simp only [Quantum.POVM.prob, Quantum.POVM.kronecker, ← Complex.re_sum]
      have hsum : ∑ i : Fin n, star S.state.ofLp ⬝ᵥ
            (((S.measA z).effect i ⊗ₖ (S.measB y).effect j) *ᵥ S.state.ofLp) =
          star S.state.ofLp ⬝ᵥ
            ((∑ i : Fin n, (S.measA z).effect i ⊗ₖ (S.measB y).effect j) *ᵥ S.state.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have hkron : ∑ i : Fin n, (S.measA z).effect i ⊗ₖ (S.measB y).effect j =
          (∑ i : Fin n, (S.measA z).effect i) ⊗ₖ (S.measB y).effect j := by
        ext ⟨a, b⟩ ⟨c, d⟩
        simp [Matrix.sum_apply, Finset.sum_mul]
      rw [hsum, hkron, (S.measA z).sum_effect]
    rw [hmarg x, hmarg x']

/-- Nonnegativity of `CGns(f)`. -/
theorem certGameNS_nonneg {n : ℕ} (f : PartialBoolFn n) : 0 ≤ certGameNS f := by
  unfold certGameNS
  split_ifs
  · exact Real.sInf_nonneg fun c hc ↦ hc.1
  · exact le_rfl

/-- Nonnegativity of `CG*(f)`. -/
theorem certGameQuantum_nonneg {n : ℕ} (f : PartialBoolFn n) : 0 ≤ certGameQuantum f := by
  unfold certGameQuantum
  split_ifs
  · exact Real.sInf_nonneg fun c hc ↦ hc.1
  · exact le_rfl

/-- Nonnegativity of `CGpub(f)`. -/
theorem certGamePub_nonneg {n : ℕ} (f : PartialBoolFn n) : 0 ≤ certGamePub f := by
  unfold certGamePub
  split_ifs
  · exact Real.sInf_nonneg fun c hc ↦ hc.1
  · exact le_rfl

/-- Nonnegativity of `CG(f)`. -/
theorem certGamePriv_nonneg {n : ℕ} (f : PartialBoolFn n) : 0 ≤ certGamePriv f := by
  unfold certGamePriv
  split_ifs
  · exact Real.sInf_nonneg fun c hc ↦ hc.1
  · exact le_rfl

/-- Non-signaling versus quantum hierarchy: `CGns(f) ≤ CG*(f)` for any (possibly partial)
Boolean function `f`. -/
theorem certGameNS_le_certGameQuantum {n : ℕ} (f : PartialBoolFn n) :
    certGameNS f ≤ certGameQuantum f := by
  by_cases hf : IsNonconstant f
  · rw [certGameNS_eq_sInf_behavior hf, certGameQuantum, ite_eq_left hf]
    obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
    obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
    obtain ⟨d₀, S₀, hS₀⟩ := exists_quantumStrategy_of_public hq₀
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩
      ⟨(n : ℝ) ^ 2, by positivity, d₀, d₀, S₀, fun x y ↦ by
        rw [hS₀, hqwin₀]; exact hwin₀ x.val y.val x.property y.property⟩ ?_
    rintro c ⟨hc, dA, dB, S, hS⟩
    exact ⟨hc, fun x y i j ↦ ((S.measA x).kronecker (S.measB y)).prob S.state (i, j),
      isNonSignaling_quantumBehavior S, hS⟩
  · simp [certGameNS, certGameQuantum, hf]

/-- Quantum versus public-coin hierarchy: `CG*(f) ≤ CGpub(f)` for any (possibly partial)
Boolean function `f`. -/
theorem certGameQuantum_le_certGamePub {n : ℕ} (f : PartialBoolFn n) :
    certGameQuantum f ≤ certGamePub f := by
  by_cases hf : IsNonconstant f
  · rw [certGameQuantum, ite_eq_left hf,
      certGamePub, ite_eq_left hf]
    obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
    obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩
      ⟨(n : ℝ) ^ 2, by positivity, q₀, hq₀, fun x y ↦ by
        rw [hqwin₀]; exact hwin₀ x.val y.val x.property y.property⟩ ?_
    rintro c ⟨hc, q, hq, hwin⟩
    obtain ⟨d, S, hS⟩ := exists_quantumStrategy_of_public hq
    exact ⟨hc, d, d, S, fun x y ↦ by rw [hS]; exact hwin x y⟩
  · simp [certGameQuantum, certGamePub, hf]

/-- Public-coin versus private-coin hierarchy: `CGpub(f) ≤ CG(f)` for any (possibly partial)
Boolean function `f`. -/
theorem certGamePub_le_certGamePriv {n : ℕ} (f : PartialBoolFn n) :
    certGamePub f ≤ certGamePriv f := by
  by_cases hf : IsNonconstant f
  · rw [certGamePub, ite_eq_left hf,
      certGamePriv, ite_eq_left hf]
    obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩
      ⟨(n : ℝ) ^ 2, by positivity, p₀, hp₀, hwin₀⟩ ?_
    rintro c ⟨hc, p, hp, hwin⟩
    obtain ⟨q, hq, hqwin⟩ := exists_publicStrategy_of_private hp
    exact ⟨hc, q, hq, fun x y ↦ by rw [hqwin]; exact hwin x.val y.val x.property y.property⟩
  · simp [certGamePub, certGamePriv, hf]

/-- Certificate game hierarchy: `CGns(f) ≤ CG*(f) ≤ CGpub(f) ≤ CG(f)`. -/
theorem certGame_hierarchy {n : ℕ} (f : PartialBoolFn n) :
    certGameNS f ≤ certGameQuantum f ∧
      certGameQuantum f ≤ certGamePub f ∧
      certGamePub f ≤ certGamePriv f :=
  ⟨certGameNS_le_certGameQuantum f, certGameQuantum_le_certGamePub f,
    certGamePub_le_certGamePriv f⟩

/-- For any nonconstant `f`, every feasible non-signaling complexity bound is at least `1`, so
`1 ≤ CGns(f)`. -/
theorem one_le_certGameNS {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) :
    1 ≤ certGameNS f := by
  rw [certGameNS_eq_sInf_behavior hf]
  obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
  obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hf
  have hne : {c : ℝ | 0 ≤ c ∧ ∃ p : Dom0 f → Dom1 f → Fin n → Fin n → ℝ,
      IsNonSignaling p ∧ ∀ x y, 1 ≤ c * behaviorWinProb p x y}.Nonempty :=
    ⟨(n : ℝ) ^ 2, by positivity, affineBehavior q₀,
      isNonSignaling_affineBehavior (isNonSignalingAffine_of_public hq₀),
      fun x y ↦ by
        rw [← publicWinProb_eq_behaviorWinProb_affineBehavior, hqwin₀]
        exact hwin₀ x.val y.val x.property y.property⟩
  refine le_csInf hne ?_
  rintro c ⟨hc, p, hp, hwin⟩
  have hle : behaviorWinProb p ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ ≤ 1 := by
    calc behaviorWinProb p ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
        ≤ ∑ i : Fin n, p ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ i i :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hp.1.1 _ _ _ _]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, p ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ i j :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (f := fun j : Fin n ↦ p ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ i j)
              (fun j _ ↦ hp.1.1 _ _ _ _) (mem_univ i)
      _ = 1 := hp.1.2 _ _
  have h1 := hwin ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
  nlinarith

/-- Upper bound rule for `CG(f)` from a private-coin strategy. -/
theorem certGamePriv_le {n : ℕ} {f : PartialBoolFn n} {c : ℝ} (hc : 0 ≤ c)
    {p : BitString n → Fin n → ℝ} (hp : IsPrivateStrategy f p)
    (hwin : ∀ x y, f x = some false → f y = some true → 1 ≤ c * privateWinProb p x y) :
    certGamePriv f ≤ c := by
  by_cases hf : IsNonconstant f
  · rw [certGamePriv, ite_eq_left hf]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, p, hp, hwin⟩
  · simpa [certGamePriv, hf] using hc

/-- Upper bound rule for `CGpub(f)` from a public-coin strategy. -/
theorem certGamePub_le {n : ℕ} {f : PartialBoolFn n} {c : ℝ} (hc : 0 ≤ c)
    {p : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ} (hp : IsPublicStrategy f p)
    (hwin : ∀ x y, 1 ≤ c * publicWinProb f p x y) :
    certGamePub f ≤ c := by
  by_cases hf : IsNonconstant f
  · rw [certGamePub, ite_eq_left hf]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, p, hp, hwin⟩
  · simpa [certGamePub, hf] using hc

/-- Upper bound rule for `CGpub(f)` from a distribution over mixed strategies (shared randomness
followed by independent private randomness for Alice and Bob). -/
theorem certGamePub_le_of_mixed_public {n : ℕ} {f : PartialBoolFn n} {R : Type*} [Fintype R]
    {c : ℝ} (hc : 0 ≤ c) (w : R → ℝ) (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (pA : R → Dom0 f → Fin n → ℝ) (pB : R → Dom1 f → Fin n → ℝ)
    (hA_nonneg : ∀ r x i, 0 ≤ pA r x i) (hA_sum : ∀ r x, ∑ i, pA r x i = 1)
    (hB_nonneg : ∀ r y i, 0 ≤ pB r y i) (hB_sum : ∀ r y, ∑ i, pB r y i = 1)
    (hwin : ∀ x y, 1 ≤ c * ∑ r, w r * ∑ i, if x.val i ≠ y.val i then pA r x i * pB r y i else 0) :
    certGamePub f ≤ c := by
  classical
  -- Lift each round `r` to a public-coin strategy `q r` and take the `w`-weighted mixture
  have hround (r : R) : ∃ q, IsPublicStrategy f q ∧
      ∀ x y, publicWinProb f q x y =
        ∑ i, if x.val i ≠ y.val i then pA r x i * pB r y i else 0 := by
    let pr : BitString n → Fin n → ℝ := fun z i ↦
      if hx : f z = some false then pA r ⟨z, hx⟩ i
      else if hy : f z = some true then pB r ⟨z, hy⟩ i
      else 0
    have hpr : IsPrivateStrategy f pr := by
      intro z hz
      cases hfz : f z with
      | none => simp [hfz] at hz
      | some b =>
        cases b
        · simp [pr, hfz, hA_nonneg, hA_sum]
        · simp [pr, hfz, hB_nonneg, hB_sum]
    obtain ⟨q, hq, hqwin⟩ := exists_publicStrategy_of_private hpr
    refine ⟨q, hq, fun x y ↦ ?_⟩
    rw [hqwin]
    simp only [privateWinProb, pr, x.property, y.property, ↓reduceDIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  choose q hq hqwin using hround
  let Q : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ := fun s ↦ ∑ r, w r * q r s
  refine certGamePub_le hc (p := Q) ⟨fun s ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hw_nonneg r) ((hq r).1 s), ?_⟩ fun x y ↦ ?_
  · simp only [Q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun r ↦ (hq r).2, mul_one]
    exact hw_sum
  · have hQwin : publicWinProb f Q x y =
        ∑ r, w r * ∑ i, if x.val i ≠ y.val i then pA r x i * pB r y i else 0 := by
      simp only [publicWinProb, Q]
      have hite (s : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n)) :
          (if IsCorrect s x y then ∑ r, w r * q r s else 0) =
            ∑ r, w r * (if IsCorrect s x y then q r s else 0) := by
        split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum, ← hqwin r x y]
      rfl
    rw [hQwin]
    exact hwin x y

/-- Upper bound rule for `CGpub(f)` from a distribution over deterministic strategies indexed by a
finite randomness space `R`. -/
theorem certGamePub_le_of_det_public {n : ℕ} {f : PartialBoolFn n} {R : Type*} [Fintype R]
    {c : ℝ} (hc : 0 ≤ c) (w : R → ℝ) (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (A : R → Dom0 f → Fin n) (B : R → Dom1 f → Fin n)
    (hwin : ∀ x y,
      1 ≤ c * ∑ r, if A r x = B r y ∧ x.val (A r x) ≠ y.val (A r x) then w r else 0) :
    certGamePub f ≤ c := by
  classical
  refine certGamePub_le_of_mixed_public hc w hw_nonneg hw_sum
    (fun r x i ↦ if A r x = i then 1 else 0) (fun r y i ↦ if B r y = i then 1 else 0)
    (fun _ _ _ ↦ by split_ifs <;> norm_num) (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ by split_ifs <;> norm_num) (fun _ _ ↦ by simp) fun x y ↦ ?_
  refine (hwin x y).trans_eq (congrArg (c * ·) (Finset.sum_congr rfl fun r _ ↦ ?_))
  rw [Finset.sum_eq_single (A r x)]
  · by_cases h1 : A r x = B r y <;> by_cases h2 : x.val (A r x) ≠ y.val (A r x) <;>
      simp [h1, h2, eq_comm]
  · intro i _ hi
    by_cases h2 : x.val i ≠ y.val i <;> simp [h2, Ne.symm hi]
  · intro h; exact (h (mem_univ _)).elim

/-- Lower bound rule for `CGns(f)` via non-signaling behaviors. -/
theorem le_certGameNS_of_behavior {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) {b : ℝ}
    (h : ∀ p : Dom0 f → Dom1 f → Fin n → Fin n → ℝ, IsNonSignaling p →
      ∀ c, 0 ≤ c → (∀ x y, 1 ≤ c * behaviorWinProb p x y) → b ≤ c) :
    b ≤ certGameNS f := by
  rw [certGameNS_eq_sInf_behavior hf]
  obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
  obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
  have hne : {c : ℝ | 0 ≤ c ∧ ∃ p : Dom0 f → Dom1 f → Fin n → Fin n → ℝ,
      IsNonSignaling p ∧ ∀ x y, 1 ≤ c * behaviorWinProb p x y}.Nonempty :=
    ⟨(n : ℝ) ^ 2, by positivity, affineBehavior q₀,
      isNonSignaling_affineBehavior (isNonSignalingAffine_of_public hq₀),
      fun x y ↦ by
        rw [← publicWinProb_eq_behaviorWinProb_affineBehavior, hqwin₀]
        exact hwin₀ x.val y.val x.property y.property⟩
  refine le_csInf hne ?_
  rintro c ⟨hc, p, hp, hwin⟩
  exact h p hp c hc hwin

/-- Lower bound rule for `CGpub(f)` via public-coin strategies. -/
theorem le_certGamePub {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) {b : ℝ}
    (h : ∀ p, IsPublicStrategy f p → ∀ c, 0 ≤ c →
      (∀ x y, 1 ≤ c * publicWinProb f p x y) → b ≤ c) :
    b ≤ certGamePub f := by
  rw [certGamePub, ite_eq_left hf]
  obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
  obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
  refine le_csInf ⟨(n : ℝ) ^ 2, by positivity, q₀, hq₀, fun x y ↦ by
      rw [hqwin₀]; exact hwin₀ x.val y.val x.property y.property⟩ ?_
  rintro c ⟨hc, p, hp, hwin⟩
  exact h p hp c hc hwin

/-- Lower bound rule for `CG(f)` via private-coin strategies. -/
theorem le_certGamePriv {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) {b : ℝ}
    (h : ∀ p, IsPrivateStrategy f p → ∀ c, 0 ≤ c →
      (∀ x y, f x = some false → f y = some true → 1 ≤ c * privateWinProb p x y) → b ≤ c) :
    b ≤ certGamePriv f := by
  rw [certGamePriv, ite_eq_left hf]
  obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
  refine le_csInf ⟨(n : ℝ) ^ 2, by positivity, p₀, hp₀, hwin₀⟩ ?_
  rintro c ⟨hc, p, hp, hwin⟩
  exact h p hp c hc hwin

/-! ### Rescaled weight formulation of private-coin certificate games -/

/-- Feasibility of nonnegative weights `{w_{z, i}}` for the rescaled private-coin formulation
of private-coin certificate games. -/
@[expose] def IsPrivateWeight {n : ℕ} (f : PartialBoolFn n) (w : BitString n → Fin n → ℝ) : Prop :=
  (∀ z i, (f z).isSome → 0 ≤ w z i) ∧
    ∀ x y, f x = some false → f y = some true →
      1 ≤ ∑ i : Fin n, if x i ≠ y i then w x i * w y i else 0

/-- Rescaled weight formulation of `CG(f)`:
`min_{w} max_{z ∈ dom(f)} (∑_i w_{z, i})²` subject to `∑_{i : x_i ≠ y_i} w_{x, i} w_{y, i} ≥ 1`. -/
noncomputable def weightCertGamePriv {n : ℕ} (f : PartialBoolFn n) : ℝ :=
  if IsNonconstant f then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ w, IsPrivateWeight f w ∧
      ∀ z, (f z).isSome → (∑ i : Fin n, w z i) ^ 2 ≤ c}
  else 0

theorem certGamePriv_of_not_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : ¬IsNonconstant f) :
    certGamePriv f = 0 := by
  rw [certGamePriv, ite_eq_right hf]

theorem certGamePub_of_not_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : ¬IsNonconstant f) :
    certGamePub f = 0 := by
  rw [certGamePub, ite_eq_right hf]

theorem certGameQuantum_of_not_isNonconstant {n : ℕ} {f : PartialBoolFn n}
    (hf : ¬IsNonconstant f) : certGameQuantum f = 0 := by
  rw [certGameQuantum, ite_eq_right hf]

theorem certGameNS_of_not_isNonconstant {n : ℕ} {f : PartialBoolFn n} (hf : ¬IsNonconstant f) :
    certGameNS f = 0 := by
  rw [certGameNS, ite_eq_right hf]

theorem certGameNS_le_of_affine {n : ℕ} {f : PartialBoolFn n} {c : ℝ} (hc : 0 ≤ c)
    {lam : DetStrategy (Dom0 f) (Dom1 f) (Fin n) (Fin n) → ℝ} (hlam : IsNonSignalingAffine lam)
    (hwin : ∀ x y, 1 ≤ c * publicWinProb f lam x y) :
    certGameNS f ≤ c := by
  by_cases hf : IsNonconstant f
  · rw [certGameNS, ite_eq_left hf]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, lam, hlam, hwin⟩
  · simpa [certGameNS_of_not_isNonconstant hf] using hc

theorem le_certGameNS_of_affine {n : ℕ} {f : PartialBoolFn n} (hf : IsNonconstant f) {b : ℝ}
    (h : ∀ lam, IsNonSignalingAffine lam → ∀ c, 0 ≤ c →
      (∀ x y, 1 ≤ c * publicWinProb f lam x y) → b ≤ c) :
    b ≤ certGameNS f := by
  rw [certGameNS, ite_eq_left hf]
  obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
  obtain ⟨q₀, hq₀, hqwin₀⟩ := exists_publicStrategy_of_private hp₀
  refine le_csInf ⟨(n : ℝ) ^ 2, by positivity, q₀, isNonSignalingAffine_of_public hq₀,
      fun x y ↦ by rw [hqwin₀]; exact hwin₀ x.val y.val x.property y.property⟩ ?_
  rintro c ⟨hc, lam, hlam, hwin⟩
  exact h lam hlam c hc hwin

/-- Equivalence between private-coin certificate game complexity and its rescaled weight
formulation: for any (possibly partial)
Boolean function `f`, `CG(f)` equals its rescaled weight formulation `weightCertGamePriv f`. -/
theorem certGamePriv_eq_weightCertGamePriv {n : ℕ} (f : PartialBoolFn n) :
    certGamePriv f = weightCertGamePriv f := by
  by_cases hf : IsNonconstant f
  · refine le_antisymm ?_ ?_
    · rw [weightCertGamePriv, ite_eq_left hf]
      -- Feasible set of `weightCertGamePriv` is nonempty via uniform private strategy
      obtain ⟨p₀, hp₀, hwin₀⟩ := exists_privateStrategy_feasible hf
      have hne : {c : ℝ | 0 ≤ c ∧ ∃ w, IsPrivateWeight f w ∧
          ∀ z, (f z).isSome → (∑ i : Fin n, w z i) ^ 2 ≤ c}.Nonempty := by
        refine ⟨(n : ℝ) ^ 2, by positivity, fun z i ↦ (n : ℝ) * p₀ z i,
          ⟨fun z i hz ↦ mul_nonneg (Nat.cast_nonneg n) ((hp₀ z hz).1 i), fun x y hx hy ↦ ?_⟩,
          fun z hz ↦ ?_⟩
        · have hrew : ∑ i : Fin n, (if x i ≠ y i then (n : ℝ) * p₀ x i * ((n : ℝ) * p₀ y i)
              else 0) = (n : ℝ) ^ 2 * privateWinProb p₀ x y := by
            rw [privateWinProb, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
          rw [hrew]; exact hwin₀ x y hx hy
        · rw [← Finset.mul_sum, (hp₀ z hz).2, mul_one]
      refine le_csInf hne ?_
      rintro c ⟨hc, w, hw, hbound⟩
      -- Normalize `p_{z, i} = w_{z, i} / ∑_j w_{z, j}`
      have hsum_pos (z : BitString n) (hz : (f z).isSome) : 0 < ∑ i : Fin n, w z i := by
        cases hfz : f z with
        | none => simp [hfz] at hz
        | some b =>
          cases b
          · obtain ⟨_, ⟨y, hy⟩⟩ := hf
            by_contra hle
            push Not at hle
            have hzero : ∀ i, w z i = 0 := fun i ↦
              le_antisymm ((Finset.single_le_sum (fun j _ ↦ hw.1 z j hz) (mem_univ i)).trans hle)
                (hw.1 z i hz)
            have h1 := hw.2 z y hfz hy
            simp [hzero] at h1
            linarith
          · obtain ⟨⟨x, hx⟩, _⟩ := hf
            by_contra hle
            push Not at hle
            have hzero : ∀ i, w z i = 0 := fun i ↦
              le_antisymm ((Finset.single_le_sum (fun j _ ↦ hw.1 z j hz) (mem_univ i)).trans hle)
                (hw.1 z i hz)
            have h1 := hw.2 x z hx hfz
            simp [hzero] at h1
            linarith
      let p : BitString n → Fin n → ℝ := fun z i ↦ w z i / ∑ j : Fin n, w z j
      refine certGamePriv_le hc (p := p) (fun z hz ↦ ⟨fun i ↦
          div_nonneg (hw.1 z i hz) (hsum_pos z hz).le, ?_⟩) fun x y hx hy ↦ ?_
      · rw [← Finset.sum_div, div_self (hsum_pos z hz).ne']
      · have hSx := hsum_pos x (by simp [hx])
        have hSy := hsum_pos y (by simp [hy])
        have hbx : (∑ i : Fin n, w x i) ^ 2 ≤ c := hbound x (by simp [hx])
        have hby : (∑ i : Fin n, w y i) ^ 2 ≤ c := hbound y (by simp [hy])
        have hprod_le : (∑ i : Fin n, w x i) * (∑ i : Fin n, w y i) ≤ c := by
          have hsq : ((∑ i : Fin n, w x i) * (∑ i : Fin n, w y i)) ^ 2 ≤ c ^ 2 := by
            rw [mul_pow, sq c]
            exact mul_le_mul hbx hby (sq_nonneg _) hc
          nlinarith [mul_pos hSx hSy]
        have hrew : privateWinProb p x y =
            (∑ i : Fin n, if x i ≠ y i then w x i * w y i else 0) /
              ((∑ j : Fin n, w x j) * (∑ j : Fin n, w y j)) := by
          simp only [privateWinProb, p, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · rw [div_mul_div_comm]
          · simp
        rw [hrew, mul_div_assoc', one_le_div (mul_pos hSx hSy)]
        calc (∑ j : Fin n, w x j) * (∑ j : Fin n, w y j)
            ≤ c * 1 := by linarith
          _ ≤ c * ∑ i : Fin n, if x i ≠ y i then w x i * w y i else 0 :=
              mul_le_mul_of_nonneg_left (hw.2 x y hx hy) hc
    · refine le_certGamePriv hf fun p hp c hc hwin ↦ ?_
      rw [weightCertGamePriv, ite_eq_left hf]
      let w : BitString n → Fin n → ℝ := fun z i ↦ Real.sqrt c * p z i
      refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, w, ⟨fun z i hz ↦
          mul_nonneg (Real.sqrt_nonneg c) ((hp z hz).1 i), fun x y hx hy ↦ ?_⟩, fun z hz ↦ ?_⟩
      · have hrew : ∑ i : Fin n, (if x i ≠ y i then w x i * w y i else 0) =
            c * privateWinProb p x y := by
          rw [privateWinProb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · simp only [w]
            calc Real.sqrt c * p x i * (Real.sqrt c * p y i)
                = (Real.sqrt c * Real.sqrt c) * (p x i * p y i) := by ring
              _ = c * (p x i * p y i) := by rw [Real.mul_self_sqrt hc]
          · simp
        rw [hrew]
        exact hwin x y hx hy
      · simp only [w, ← Finset.mul_sum, (hp z hz).2, mul_one, Real.sq_sqrt hc, le_refl]
  · simp [certGamePriv, weightCertGamePriv, hf]

/-- Upper bound rule for `CG(f)` from a feasible weight scheme. -/
theorem certGamePriv_le_of_weight {n : ℕ} {f : PartialBoolFn n} {c : ℝ} (hc : 0 ≤ c)
    {w : BitString n → Fin n → ℝ} (hw : IsPrivateWeight f w)
    (hbound : ∀ z, (f z).isSome → (∑ i : Fin n, w z i) ^ 2 ≤ c) :
    certGamePriv f ≤ c := by
  rw [certGamePriv_eq_weightCertGamePriv]
  by_cases hf : IsNonconstant f
  · rw [weightCertGamePriv, ite_eq_left hf]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, w, hw, hbound⟩
  · simpa [weightCertGamePriv, hf] using hc

end CslibFrontier.Computability.QueryComplexity
