/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.ConstraintGraph
public import CslibFrontier.Computability.PCP.GrassmannAgreement.GrassmannGraph
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# `d`-to-`d'` Label Cover games and linear subspace constraints

A binary relation `R : α → β → Prop` is **`d`-to-`d'`** (`IsDToD' d d' R`) when it is a disjoint
union of complete bipartite blocks `K_{d, d'}`: equivalently, it is difunctional and every left
label has `d'` right neighbors while every right label has `d` left neighbors. Special cases
include unique (`1`-to-`1`) constraints, `d`-to-`1` projection constraints (including `2`-to-`1`
and `4`-to-`1`), and `2`-to-`2` constraints.

Over a finite field `F` of size `q`, restricting linear functionals from a `k`-dimensional subspace
`L` to an `r`-dimensional subspace `U ≤ L` is a surjective `q^(k - r)`-to-`1` linear projection.
Consequently:

* the Grassmann agreement constraint between adjacent `k`-subspaces is `q`-to-`q` (hence `2`-to-`2`
  over `F_2`);
* the subspace-containment constraint between a `k`-subspace and an `r`-subspace is
  `q^(k - r)`-to-`1` (hence `4`-to-`1` for `k - r = 2` over `F_2`).

Using canonical basis coordinates `(L →ₗ[F] F) ≃ₗ[F] (Fin k → F)`, these linear constraints define
uniform-alphabet instances of `Cslib.PCP.ConstraintGraph` and `Cslib.PCP.TwoProverGame`.

## Main definitions

* `Cslib.PCP.IsDToD'`, `Cslib.PCP.IsUniqueConstraint`, `Cslib.PCP.IsDToOne`,
  `Cslib.PCP.IsTwoToTwo`, `Cslib.PCP.IsTwoToOne`, `Cslib.PCP.IsFourToOne`: `d`-to-`d'` constraint
  predicates.
* `Cslib.PCP.TwoProverGame.IsDToD'`, `Cslib.PCP.ConstraintGraph.IsDToD'`: game-level predicates.
* `Cslib.PCP.linearRestrict`: restriction of linear functionals from `L` to `U ≤ L`.
* `Cslib.PCP.grassmannRel`, `Cslib.PCP.containmentRel`: coordinate-free agreement relations.
* `Cslib.PCP.GrassmannEdge`, `Cslib.PCP.grassmannConstraintGraph`,
  `Cslib.PCP.grassmannTwoProverGame`: uniform-alphabet Grassmann `q`-to-`q` games.
* `Cslib.PCP.SubspaceFlag`, `Cslib.PCP.subspaceContainmentGame`: uniform-alphabet `q^(k - r)`-to-`1`
  projection games.

## Main results

* `Cslib.PCP.isDToD'_iff_exists_projections`: characterization via a pair of uniform-fiber
  projections `π₁ a = π₂ b`.
* `Cslib.PCP.isDToOne_iff_exists_projection`, `Cslib.PCP.isUniqueConstraint_iff_exists_equiv`:
  characterizations of `d`-to-`1` projections and `1`-to-`1` bijections.
* `Cslib.PCP.TwoProverGame.IsDToD'.pow`: `m`-fold parallel repetition sends `d`-to-`d'` games to
  `d^m`-to-`(d')^m` games.
* `Cslib.PCP.TwoProverGame.IsDToD'.le_value_of_right`: random-strategy lower bound
  `d' / |B| ≤ G.value`.
* `Cslib.PCP.card_fiber_linearRestrict`: exact fiber size `|F|^(finrank L - finrank U)`.
* `Cslib.PCP.isDToD'_grassmannRel`, `Cslib.PCP.isTwoToTwo_grassmannRel`: Grassmann edges carry
  `q`-to-`q` (and `2`-to-`2` over `F_2`) constraints.
* `Cslib.PCP.isDToOne_containmentRel`, `Cslib.PCP.isFourToOne_containmentRel`: subspace flags
  carry `q^(k - r)`-to-`1` (and `4`-to-`1` for codimension `2` over `F_2`) projection constraints.
* `Cslib.PCP.grassmannTwoProverGame_isDToD'`, `Cslib.PCP.subspaceContainmentGame_isDToD'`:
  uniform-alphabet `TwoProverGame` realizations with exact value `1`.
-/

public section

namespace Cslib.PCP

open Finset Module SimpleGraph
open scoped BigOperators

/-! ### `d`-to-`d'` relations -/

section DToD'

universe u v

variable {α : Type u} {β : Type v} {γ : Type*}

/-- A binary constraint `R : α → β → Prop` is **`d`-to-`d'`** when it is difunctional (its
bipartite graph is a disjoint union of complete bipartite blocks) and every left label relates to
`d'` right labels while every right label relates to `d` left labels. -/
@[expose] def IsDToD' (d d' : ℕ) (R : α → β → Prop) : Prop :=
  (∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₂ b₂ → R a₁ b₂) ∧
  (∀ a : α, Nat.card {b : β // R a b} = d') ∧
  (∀ b : β, Nat.card {a : α // R a b} = d)

/-- A unique (`1`-to-`1`) constraint. -/
abbrev IsUniqueConstraint (R : α → β → Prop) : Prop := IsDToD' 1 1 R

/-- A `d`-to-`1` projection constraint. -/
abbrev IsDToOne (d : ℕ) (R : α → β → Prop) : Prop := IsDToD' d 1 R

/-- A `2`-to-`2` constraint. -/
abbrev IsTwoToTwo (R : α → β → Prop) : Prop := IsDToD' 2 2 R

/-- A `2`-to-`1` projection constraint. -/
abbrev IsTwoToOne (R : α → β → Prop) : Prop := IsDToD' 2 1 R

/-- A `4`-to-`1` projection constraint. -/
abbrev IsFourToOne (R : α → β → Prop) : Prop := IsDToD' 4 1 R

/-- Transposing a `d`-to-`d'` constraint yields a `d'`-to-`d` constraint. -/
theorem isDToD'_flip {d d' : ℕ} {R : α → β → Prop} :
    IsDToD' d' d (fun b a => R a b) ↔ IsDToD' d d' R := by
  constructor
  · rintro ⟨hdif, hright, hleft⟩
    exact ⟨fun a₁ a₂ b₁ b₂ h1 h2 h3 => hdif b₂ b₁ a₂ a₁ h3 h2 h1, hleft, hright⟩
  · rintro ⟨hdif, hright, hleft⟩
    exact ⟨fun b₁ b₂ a₁ a₂ h1 h2 h3 => hdif a₂ a₁ b₂ b₁ h3 h2 h1, hleft, hright⟩

/-- Transporting a `d`-to-`d'` constraint along equivalences preserves the parameters. -/
theorem IsDToD'.congr {α' β' : Type*} {d d' : ℕ} {R : α → β → Prop} {R' : α' → β' → Prop}
    (hR : IsDToD' d d' R) (e₁ : α ≃ α') (e₂ : β ≃ β')
    (hiff : ∀ a b, R' (e₁ a) (e₂ b) ↔ R a b) :
    IsDToD' d d' R' := by
  have hiff' (a' : α') (b' : β') : R' a' b' ↔ R (e₁.symm a') (e₂.symm b') := by
    have := hiff (e₁.symm a') (e₂.symm b')
    simpa only [Equiv.apply_symm_apply] using this
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b₁ b₂ h1 h2 h3
    rw [hiff'] at h1 h2 h3 ⊢
    exact hR.1 _ _ _ _ h1 h2 h3
  · intro a'
    let eb : {b' : β' // R' a' b'} ≃ {b : β // R (e₁.symm a') b} :=
      { toFun := fun b' => ⟨e₂.symm b'.1, (hiff' a' b'.1).mp b'.2⟩
        invFun := fun b => ⟨e₂ b.1, (hiff' a' (e₂ b.1)).mpr (by simpa using b.2)⟩
        left_inv := fun b' => by ext; simp
        right_inv := fun b => by ext; simp }
    rw [Nat.card_congr eb]
    exact hR.2.1 (e₁.symm a')
  · intro b'
    let ea : {a' : α' // R' a' b'} ≃ {a : α // R a (e₂.symm b')} :=
      { toFun := fun a' => ⟨e₁.symm a'.1, (hiff' a'.1 b').mp a'.2⟩
        invFun := fun a => ⟨e₁ a.1, (hiff' (e₁ a.1) b').mpr (by simpa using a.2)⟩
        left_inv := fun a' => by ext; simp
        right_inv := fun a => by ext; simp }
    rw [Nat.card_congr ea]
    exact hR.2.2 (e₂.symm b')

/-- Equality of two uniform-fiber projections `π₁ a = π₂ b` is a `d`-to-`d'` constraint. -/
theorem isDToD'_of_projections {d d' : ℕ} (π₁ : α → γ) (π₂ : β → γ)
    (h₁ : ∀ b : β, Nat.card {a : α // π₁ a = π₂ b} = d)
    (h₂ : ∀ a : α, Nat.card {b : β // π₁ a = π₂ b} = d') :
    IsDToD' d d' (fun a b => π₁ a = π₂ b) := by
  refine ⟨?_, h₂, h₁⟩
  intro a₁ a₂ b₁ b₂ h1 h2 h3
  exact h1.trans (h2.symm.trans h3)

/-- Double-counting identity: if `R : α → β → Prop` is `d`-to-`d'` on finite alphabets, then
`|α| * d' = |β| * d`. -/
theorem IsDToD'.card_mul_eq [Fintype α] [Fintype β] {d d' : ℕ} {R : α → β → Prop}
    (hR : IsDToD' d d' R) :
    Fintype.card α * d' = Fintype.card β * d := by
  classical
  let eL : {p : α × β // R p.1 p.2} ≃ Σ a : α, {b : β // R a b} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {p : α × β // R p.1 p.2} ≃ Σ b : β, {a : α // R a b} :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hL : Fintype.card {p : α × β // R p.1 p.2} = Fintype.card α * d' := by
    rw [Fintype.card_congr eL, Fintype.card_sigma]
    have hfib (a : α) : Fintype.card {b : β // R a b} = d' := by
      rw [← Nat.card_eq_fintype_card]
      exact hR.2.1 a
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hR' : Fintype.card {p : α × β // R p.1 p.2} = Fintype.card β * d := by
    rw [Fintype.card_congr eR, Fintype.card_sigma]
    have hfib (b : β) : Fintype.card {a : α // R a b} = d := by
      rw [← Nat.card_eq_fintype_card]
      exact hR.2.2 b
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hL.symm.trans hR'

/-- **Factorization theorem for `d`-to-`d'` constraints**: for `0 < d` and `0 < d'`, a relation
`R : α → β → Prop` is `d`-to-`d'` iff it is realized by `π₁ a = π₂ b` for two maps into a common
alphabet whose fibers have exact cardinalities `d` and `d'`. -/
theorem isDToD'_iff_exists_projections [Finite α] [Finite β] {d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') {R : α → β → Prop} :
    IsDToD' d d' R ↔
      ∃ (Γ : Type v) (π₁ : α → Γ) (π₂ : β → Γ),
        (∀ a b, R a b ↔ π₁ a = π₂ b) ∧
        (∀ c : Γ, Nat.card {a : α // π₁ a = c} = d) ∧
        (∀ c : Γ, Nat.card {b : β // π₂ b = c} = d') := by
  constructor
  · intro ⟨hdif, hright, hleft⟩
    let Γ : Type v := {S : Set β // ∃ a : α, S = {b : β | R a b}}
    let π₁ : α → Γ := fun a => ⟨{b : β | R a b}, ⟨a, rfl⟩⟩
    have hexA (b : β) : ∃ a : α, R a b := by
      have hpos : 0 < Nat.card {a : α // R a b} := by rw [hleft b]; exact hd
      obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨a, ha⟩
    let π₂ : β → Γ := fun b => π₁ (Classical.choose (hexA b))
    have hπ₂_spec (a : α) (b : β) (hab : R a b) : π₁ a = π₂ b := by
      apply Subtype.ext
      ext b'
      have ha₀ : R (Classical.choose (hexA b)) b := Classical.choose_spec (hexA b)
      exact ⟨fun hab' => hdif _ _ _ _ ha₀ hab hab', fun ha₀b' => hdif _ _ _ _ hab ha₀ ha₀b'⟩
    have hiff (a : α) (b : β) : R a b ↔ π₁ a = π₂ b := by
      refine ⟨hπ₂_spec a b, fun heq => ?_⟩
      have ha₀ : R (Classical.choose (hexA b)) b := Classical.choose_spec (hexA b)
      have hset : {b' : β | R a b'} = {b' : β | R (Classical.choose (hexA b)) b'} :=
        congrArg Subtype.val heq
      have hmem : b ∈ {b' : β | R (Classical.choose (hexA b)) b'} := ha₀
      rw [← hset] at hmem
      exact hmem
    refine ⟨Γ, π₁, π₂, hiff, ?_, ?_⟩
    · rintro ⟨S, a₀, rfl⟩
      have hpos : 0 < Nat.card {b : β // R a₀ b} := by rw [hright a₀]; exact hd'
      obtain ⟨⟨b₀, hb₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      have hc : (⟨{b : β | R a₀ b}, ⟨a₀, rfl⟩⟩ : Γ) = π₂ b₀ := hπ₂_spec a₀ b₀ hb₀
      rw [hc]
      have heqSub : {a : α // π₁ a = π₂ b₀} ≃ {a : α // R a b₀} :=
        Equiv.subtypeEquivRight fun a => (hiff a b₀).symm
      rw [Nat.card_congr heqSub]
      exact hleft b₀
    · rintro ⟨S, a₀, rfl⟩
      have heqSub : {b : β // π₂ b = π₁ a₀} ≃ {b : β // R a₀ b} :=
        Equiv.subtypeEquivRight fun b => by rw [eq_comm, ← hiff a₀ b]
      rw [Nat.card_congr heqSub]
      exact hright a₀
  · rintro ⟨Γ, π₁, π₂, hiff, h₁, h₂⟩
    have hproj := isDToD'_of_projections π₁ π₂ (fun b => h₁ (π₂ b)) fun a => by
      have heq : {b : β // π₁ a = π₂ b} ≃ {b : β // π₂ b = π₁ a} :=
        Equiv.subtypeEquivRight fun _ => eq_comm
      rw [Nat.card_congr heq]
      exact h₂ (π₁ a)
    exact hproj.congr (Equiv.refl α) (Equiv.refl β) hiff

/-- A `d`-to-`1` constraint (`IsDToOne d R`) is equivalent to a projection function `π : α → β`
whose every fiber has cardinality `d`. -/
theorem isDToOne_iff_exists_projection [Finite α] [Finite β] {d : ℕ} {R : α → β → Prop} :
    IsDToOne d R ↔
      ∃ π : α → β, (∀ b : β, Nat.card {a : α // π a = b} = d) ∧ ∀ a b, R a b ↔ π a = b := by
  constructor
  · intro ⟨_, hright, hleft⟩
    have hex (a : α) : ∃! b : β, R a b := by
      have h1 : Nat.card {b : β // R a b} = 1 := hright a
      obtain ⟨⟨b, hb⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp h1
      exact ⟨b, hb, fun b' hb' => congrArg Subtype.val (huniq ⟨b', hb'⟩)⟩
    let π : α → β := fun a => Classical.choose (hex a)
    have hiff (a : α) (b : β) : R a b ↔ π a = b := by
      have hspec := Classical.choose_spec (hex a)
      exact ⟨fun hab => (hspec.2 b hab).symm, fun heq => heq ▸ hspec.1⟩
    refine ⟨π, fun b => ?_, hiff⟩
    have heqSub : {a : α // π a = b} ≃ {a : α // R a b} :=
      Equiv.subtypeEquivRight fun a => (hiff a b).symm
    rw [Nat.card_congr heqSub]
    exact hleft b
  · rintro ⟨π, hfib, hiff⟩
    have hproj := isDToD'_of_projections π id hfib fun a => by
      have : Unique {b : β // π a = id b} :=
        ⟨⟨⟨π a, rfl⟩⟩, fun ⟨b, hb⟩ => Subtype.ext hb.symm⟩
      exact Nat.card_unique
    exact hproj.congr (Equiv.refl α) (Equiv.refl β) hiff

/-- A `1`-to-`1` (`IsUniqueConstraint`) constraint is equivalent to a bijection `α ≃ β`. -/
theorem isUniqueConstraint_iff_exists_equiv [Finite α] [Finite β] {R : α → β → Prop} :
    IsUniqueConstraint R ↔ ∃ e : α ≃ β, ∀ a b, R a b ↔ e a = b := by
  change IsDToOne 1 R ↔ _
  rw [isDToOne_iff_exists_projection]
  constructor
  · rintro ⟨π, hfib, hiff⟩
    have hbij : Function.Bijective π := by
      refine ⟨fun a₁ a₂ heq => ?_, fun b => ?_⟩
      · obtain ⟨⟨a₀, _⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp (hfib (π a₂))
        have h1 : (⟨a₁, heq⟩ : {a : α // π a = π a₂}) = ⟨a₀, _⟩ := huniq ⟨a₁, heq⟩
        have h2 : (⟨a₂, rfl⟩ : {a : α // π a = π a₂}) = ⟨a₀, _⟩ := huniq ⟨a₂, rfl⟩
        exact congrArg Subtype.val (h1.trans h2.symm)
      · obtain ⟨⟨a, ha⟩, _⟩ := Nat.card_eq_one_iff_exists.mp (hfib b)
        exact ⟨a, ha⟩
    exact ⟨Equiv.ofBijective π hbij, hiff⟩
  · rintro ⟨e, hiff⟩
    refine ⟨e, fun b => ?_, hiff⟩
    have : Unique {a : α // e a = b} :=
      ⟨⟨⟨e.symm b, e.apply_symm_apply b⟩⟩,
       fun ⟨a, ha⟩ => Subtype.ext (e.injective (ha.trans (e.apply_symm_apply b).symm))⟩
    exact Nat.card_unique

/-- Pointwise products (parallel repetitions) of `d`-to-`d'` constraints are
`d^|ι|`-to-`(d')^|ι|` constraints. -/
theorem IsDToD'.pi {ι : Type*} [Fintype ι] [Finite α] [Finite β] {d d' : ℕ}
    {R : ι → α → β → Prop} (hR : ∀ i, IsDToD' d d' (R i)) :
    IsDToD' (d ^ Fintype.card ι) (d' ^ Fintype.card ι)
      (fun (a : ι → α) (b : ι → β) => ∀ i, R i (a i) (b i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b₁ b₂ h1 h2 h3 i
    exact (hR i).1 (a₁ i) (a₂ i) (b₁ i) (b₂ i) (h1 i) (h2 i) (h3 i)
  · intro a
    let e : {b : ι → β // ∀ i, R i (a i) (b i)} ≃ ∀ i, {b : β // R i (a i) b} :=
      { toFun := fun b i => ⟨b.1 i, b.2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi]
    simp_rw [fun i => (hR i).2.1 (a i), Finset.prod_const, Finset.card_univ]
  · intro b
    let e : {a : ι → α // ∀ i, R i (a i) (b i)} ≃ ∀ i, {a : α // R i a (b i)} :=
      { toFun := fun a i => ⟨a.1 i, a.2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi]
    simp_rw [fun i => (hR i).2.2 (b i), Finset.prod_const, Finset.card_univ]

end DToD'

/-! ### `d`-to-`d'` two-prover games and constraint graphs -/

namespace TwoProverGame

variable {X Y A B : Type*}

/-- A two-prover game is **`d`-to-`d'`** when every question pair in the support of its question
distribution carries a `d`-to-`d'` acceptance relation. -/
@[expose] def IsDToD' (G : TwoProverGame X Y A B) (d d' : ℕ) : Prop :=
  ∀ x y, (x, y) ∈ G.questions.support → Cslib.PCP.IsDToD' d d' (G.accepts x y)

/-- Parallel repetition sends `d`-to-`d'` two-prover games to `d^m`-to-`(d')^m` games. -/
theorem IsDToD'.pow [Finite X] [Finite Y] [Finite A] [Finite B]
    {G : TwoProverGame X Y A B} {d d' : ℕ} (hG : G.IsDToD' d d') (m : ℕ) :
    (G.pow m).IsDToD' (d ^ m) (d' ^ m) := by
  intro x y hsupp
  rw [TwoProverGame.pow, PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨q, hq, hqxy⟩
  have hq' (i : Fin m) : (x i, y i) ∈ G.questions.support := by
    have hpi : q i ∈ G.questions.support := by
      rw [PMF.mem_support_iff] at hq ⊢
      intro h0
      apply hq
      have hprod : (Probability.PMF.pi fun _ : Fin m => G.questions) q =
          ∏ j : Fin m, G.questions (q j) := by
        simp [Probability.PMF.pi]
      rw [hprod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hxi : (q i).1 = x i := congrFun (congrArg Prod.fst hqxy) i
    have hyi : (q i).2 = y i := congrFun (congrArg Prod.snd hqxy) i
    rwa [← hxi, ← hyi]
  have hpi := Cslib.PCP.IsDToD'.pi (R := fun i : Fin m => G.accepts (x i) (y i))
    (fun i => hG (x i) (y i) (hq' i))
  change Cslib.PCP.IsDToD' (d ^ m) (d' ^ m)
    (fun (a : Fin m → A) (b : Fin m → B) => ∀ i : Fin m, G.accepts (x i) (y i) (a i) (b i))
  simpa only [Fintype.card_fin] using hpi

/-- **Random-strategy lower bound** for `d`-to-`d'` two-prover games: any fixed Alice strategy
paired with a uniformly random constant Bob answer achieves winning probability `d' / |B|`, so
`d' / |B| ≤ G.value`. -/
theorem IsDToD'.le_value_of_right [Finite X] [Finite Y] [Finite A] [Fintype B]
    [Nonempty A] [Nonempty B] {G : TwoProverGame X Y A B} {d d' : ℕ}
    (hG : G.IsDToD' d d') :
    (d' : ℝ) / Fintype.card B ≤ G.value := by
  classical
  have : Fintype X := Fintype.ofFinite _
  have : Fintype Y := Fintype.ofFinite _
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let ha : X → B → A := fun _ _ => a₀
  let hb : Y → B → B := fun _ b => b
  have hshared := G.winProb_shared_le_value (Probability.PMF.uniformOfFintype B) ha hb
  have hcalc :
      (((Probability.PMF.uniformOfFintype B).bind fun r =>
          G.questions.map fun q => (q, ha q.1 r, hb q.2 r)).toOuterMeasure
        {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal =
        (d' : ℝ) / Fintype.card B := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hterm (b : B) :
        (Probability.PMF.uniformOfFintype B) b *
          (G.questions.map fun q => (q, ha q.1 b, hb q.2 b)).toOuterMeasure
            {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2} =
        (Fintype.card B : ENNReal)⁻¹ *
          ∑' q : X × Y, if G.accepts q.1 q.2 a₀ b then G.questions q else 0 := by
      rw [Probability.PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply]
      congr 1
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, tsum_fintype]
    simp_rw [tsum_fintype]
    rw [Finset.sum_comm]
    have hinner (q : X × Y) :
        ∑ b : B, (if G.accepts q.1 q.2 a₀ b then G.questions q else 0) =
          (d' : ENNReal) * G.questions q := by
      by_cases hq : q ∈ G.questions.support
      · have hcard : #{b : B | G.accepts q.1 q.2 a₀ b} = d' := by
          have h := (hG q.1 q.2 hq).2.1 a₀
          rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hcard]
      · have hq0 : G.questions q = 0 := by
          rwa [PMF.mem_support_iff, not_not] at hq
        simp [hq0]
    simp_rw [hinner]
    have hsum1 : ∑ q : X × Y, G.questions q = 1 := by
      simpa only [tsum_fintype] using G.questions.tsum_coe
    rw [← Finset.mul_sum, hsum1, mul_one,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      inv_mul_eq_div]
  exact hcalc ▸ hshared

/-- Symmetric form of the random-strategy lower bound: `d / |A| ≤ G.value`. -/
theorem IsDToD'.le_value_of_left [Finite X] [Finite Y] [Fintype A] [Finite B]
    [Nonempty A] [Nonempty B] {G : TwoProverGame X Y A B} {d d' : ℕ}
    (hG : G.IsDToD' d d') :
    (d : ℝ) / Fintype.card A ≤ G.value := by
  have : Fintype B := Fintype.ofFinite _
  obtain ⟨⟨x₀, y₀⟩, hsupp⟩ := G.questions.support_nonempty
  have hmul : (Fintype.card A : ℝ) * d' = Fintype.card B * d := by
    exact_mod_cast (hG x₀ y₀ hsupp).card_mul_eq
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq : (d : ℝ) / Fintype.card A = (d' : ℝ) / Fintype.card B := by
    rw [div_eq_div_iff hA hB]
    linarith
  exact heq ▸ hG.le_value_of_right

end TwoProverGame

namespace ConstraintGraph

/-- A constraint graph is **`d`-to-`d'`** when every edge carries a `d`-to-`d'` constraint. -/
@[expose] def IsDToD' {V E α : Type*} (G : ConstraintGraph V E α) (d d' : ℕ) : Prop :=
  ∀ e : E, Cslib.PCP.IsDToD' d d' (G.rel e)

end ConstraintGraph

/-! ### Linear restriction maps and their exact fiber sizes -/

section LinearRestriction

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Restriction of an `F`-linear functional on `L` to a submodule `U ≤ L`. -/
@[expose] def linearRestrict {U L : Submodule F V} (hUL : U ≤ L) :
    (L →ₗ[F] F) →ₗ[F] (U →ₗ[F] F) where
  toFun f := f.comp (Submodule.inclusion hUL)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp]
theorem linearRestrict_apply {U L : Submodule F V} (hUL : U ≤ L) (f : L →ₗ[F] F) (x : U) :
    linearRestrict hUL f x = f ⟨x.1, hUL x.2⟩ :=
  rfl

/-- Every linear functional on `U ≤ L` extends to a linear functional on `L`. -/
theorem linearRestrict_surjective {U L : Submodule F V} (hUL : U ≤ L) :
    Function.Surjective (linearRestrict hUL) := by
  intro g
  let U' : Submodule F L := U.comap L.subtype
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U'
  let eU : U' →ₗ[F] U :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : L →ₗ[F] U' :=
    (LinearMap.fst F U' C).comp (Submodule.prodEquivOfIsCompl U' C hC).symm.toLinearMap
  refine ⟨g.comp (eU.comp proj), ?_⟩
  ext x
  have hxU' : (⟨x.1, hUL x.2⟩ : L) ∈ U' := x.2
  have hproj : proj ⟨x.1, hUL x.2⟩ = ⟨⟨x.1, hUL x.2⟩, hxU'⟩ := by
    change ((Submodule.prodEquivOfIsCompl U' C hC).symm ⟨x.1, hUL x.2⟩).1 = _
    rw [U'.prodEquivOfIsCompl_symm_apply_left C hC ⟨⟨x.1, hUL x.2⟩, hxU'⟩]
  change g (eU (proj ⟨x.1, hUL x.2⟩)) = g x
  rw [hproj]
  rfl

/-- Exact cardinality of every fiber of `linearRestrict hUL`: over `F_q`, every linear functional
on `U` has `q^(finrank L - finrank U)` extensions to `L`. -/
theorem card_fiber_linearRestrict [Fintype F] [Finite V] {U L : Submodule F V}
    (hUL : U ≤ L) (g : U →ₗ[F] F) :
    Nat.card {f : L →ₗ[F] F // linearRestrict hUL f = g} =
      (Fintype.card F) ^ (Module.finrank F L - Module.finrank F U) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : Finite (L →ₗ[F] F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨f₀, hf₀⟩ := linearRestrict_surjective hUL g
  let e : LinearMap.ker (linearRestrict hUL) ≃ {f : L →ₗ[F] F // linearRestrict hUL f = g} :=
    { toFun := fun k => ⟨f₀ + k.1, by simp [map_add, hf₀, LinearMap.mem_ker.mp k.2]⟩
      invFun := fun f => ⟨f.1 - f₀, by rw [LinearMap.mem_ker, map_sub, f.2, hf₀, sub_self]⟩
      left_inv := fun k => by ext x; simp
      right_inv := fun f => by ext x; simp }
  rw [← Nat.card_congr e]
  have hfin : Fintype (LinearMap.ker (linearRestrict hUL)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker (linearRestrict hUL)
  rw [LinearMap.range_eq_top.mpr (linearRestrict_surjective hUL), finrank_top,
    Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrn
  omega

/-- Coordinate-free **Grassmann edge agreement relation**: two linear functionals on `L₁` and `L₂`
agree on `L₁ ⊓ L₂`. -/
@[expose] def grassmannRel {k : ℕ} (L₁ L₂ : GrassmannVertex F V k)
    (f₁ : L₁.subspace →ₗ[F] F) (f₂ : L₂.subspace →ₗ[F] F) : Prop :=
  linearRestrict (inf_le_left : L₁.subspace ⊓ L₂.subspace ≤ L₁.subspace) f₁ =
    linearRestrict (inf_le_right : L₁.subspace ⊓ L₂.subspace ≤ L₂.subspace) f₂

/-- Coordinate-free **subspace containment relation**: `f` on `L` restricts to `g` on `U ≤ L`. -/
@[expose] def containmentRel {k r : ℕ} {L : GrassmannVertex F V k} {U : GrassmannVertex F V r}
    (hUL : U.subspace ≤ L.subspace) (f : L.subspace →ₗ[F] F) (g : U.subspace →ₗ[F] F) : Prop :=
  linearRestrict hUL f = g

/-- **Grassmann edges carry `q`-to-`q` constraints**: for any adjacent pair `(L₁, L₂)` in
`grassmannGraph F V k`, `grassmannRel L₁ L₂` is `|F|`-to-`|F|`. -/
theorem isDToD'_grassmannRel [Fintype F] [Finite V] {k : ℕ}
    {L₁ L₂ : GrassmannVertex F V k} (hAdj : (grassmannGraph F V k).Adj L₁ L₂) :
    IsDToD' (Fintype.card F) (Fintype.card F) (grassmannRel L₁ L₂) := by
  change Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) + 1 = k at hAdj
  have hdiff₁ :
      Module.finrank F L₁.subspace - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) = 1 := by
    rw [L₁.finrank_eq]; omega
  have hdiff₂ :
      Module.finrank F L₂.subspace - Module.finrank F ↥(L₁.subspace ⊓ L₂.subspace) = 1 := by
    rw [L₂.finrank_eq]; omega
  refine isDToD'_of_projections
    (linearRestrict (inf_le_left : L₁.subspace ⊓ L₂.subspace ≤ L₁.subspace))
    (linearRestrict (inf_le_right : L₁.subspace ⊓ L₂.subspace ≤ L₂.subspace)) ?_ ?_
  · intro f₂
    rw [card_fiber_linearRestrict, hdiff₁, pow_one]
  · intro f₁
    have heq :
        {f₂ : L₂.subspace →ₗ[F] F //
          linearRestrict (inf_le_left : L₁.subspace ⊓ L₂.subspace ≤ L₁.subspace) f₁ =
            linearRestrict (inf_le_right : L₁.subspace ⊓ L₂.subspace ≤ L₂.subspace) f₂} ≃
        {f₂ : L₂.subspace →ₗ[F] F //
          linearRestrict (inf_le_right : L₁.subspace ⊓ L₂.subspace ≤ L₂.subspace) f₂ =
            linearRestrict (inf_le_left : L₁.subspace ⊓ L₂.subspace ≤ L₁.subspace) f₁} :=
      Equiv.subtypeEquivRight fun _ => eq_comm
    rw [Nat.card_congr heq, card_fiber_linearRestrict, hdiff₂, pow_one]

/-- Over a binary field (`|F| = 2`), every Grassmann edge carries a **`2`-to-`2`** constraint. -/
theorem isTwoToTwo_grassmannRel [Fintype F] [Finite V] {k : ℕ}
    (hq : Fintype.card F = 2) {L₁ L₂ : GrassmannVertex F V k}
    (hAdj : (grassmannGraph F V k).Adj L₁ L₂) :
    IsTwoToTwo (grassmannRel L₁ L₂) := by
  simpa only [IsTwoToTwo, hq] using isDToD'_grassmannRel hAdj

/-- **Subspace containment carries `q^(k - r)`-to-`1` projection constraints**. -/
theorem isDToOne_containmentRel [Fintype F] [Finite V] {k r : ℕ}
    {L : GrassmannVertex F V k} {U : GrassmannVertex F V r} (hUL : U.subspace ≤ L.subspace) :
    IsDToOne ((Fintype.card F) ^ (k - r)) (containmentRel hUL) := by
  have : Finite (L.subspace →ₗ[F] F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (U.subspace →ₗ[F] F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [isDToOne_iff_exists_projection]
  refine ⟨linearRestrict hUL, fun g => ?_, fun _ _ => Iff.rfl⟩
  rw [card_fiber_linearRestrict, L.finrank_eq, U.finrank_eq]

/-- Over a binary field (`|F| = 2`), codimension-`2` containment (`k - r = 2`) carries a
**`4`-to-`1`** projection constraint. -/
theorem isFourToOne_containmentRel [Fintype F] [Finite V] {k r : ℕ}
    (hq : Fintype.card F = 2) (hkr : k - r = 2)
    {L : GrassmannVertex F V k} {U : GrassmannVertex F V r} (hUL : U.subspace ≤ L.subspace) :
    IsFourToOne (containmentRel hUL) := by
  have h := isDToOne_containmentRel hUL
  rw [hq, hkr] at h
  exact h

end LinearRestriction

/-! ### Uniform-alphabet Grassmann and subspace-containment games -/

section UniformGames

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Canonical linear equivalence identifying linear functionals on a `k`-dimensional subspace `L`
with coordinate vectors in `Fin k → F`, via a chosen basis of `L`. -/
noncomputable def dualCoordEquiv [FiniteDimensional F V] {k : ℕ}
    (L : GrassmannVertex F V k) : (L.subspace →ₗ[F] F) ≃ₗ[F] (Fin k → F) :=
  let b : Basis (Fin k) F L.subspace := Module.finBasisOfFinrankEq F L.subspace L.finrank_eq
  { toFun := fun f i => f (b i)
    invFun := fun v => b.constr F v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun f => b.ext fun i => by simp
    right_inv := fun v => funext fun i => by simp }

/-- Directed edges of the Grassmann graph `grassmannGraph F V k`. -/
abbrev GrassmannEdge (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k : ℕ) :=
  {p : GrassmannVertex F V k × GrassmannVertex F V k // (grassmannGraph F V k).Adj p.1 p.2}

/-- Subspace inclusion flags `(L, U)` with `U ≤ L`. -/
abbrev SubspaceFlag (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k r : ℕ) :=
  {p : GrassmannVertex F V k × GrassmannVertex F V r // p.2.subspace ≤ p.1.subspace}

/-- The **Grassmann `q`-to-`q` constraint graph** on `GrassmannVertex F V k`, over the uniform
alphabet `Fin k → F`. -/
@[expose] noncomputable def grassmannConstraintGraph (F V : Type*)
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    ConstraintGraph (GrassmannVertex F V k) (GrassmannEdge F V k) (Fin k → F) where
  src e := e.val.1
  dst e := e.val.2
  rel e a b :=
    grassmannRel e.val.1 e.val.2
      ((dualCoordEquiv e.val.1).symm a) ((dualCoordEquiv e.val.2).symm b)

/-- Every edge of `grassmannConstraintGraph F V k` carries a `|F|`-to-`|F|` constraint. -/
theorem grassmannConstraintGraph_isDToD' [Fintype F] [Finite V] (k : ℕ) :
    letI : FiniteDimensional F V := Module.Finite.of_finite
    (grassmannConstraintGraph F V k).IsDToD' (Fintype.card F) (Fintype.card F) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  intro e
  exact (isDToD'_grassmannRel e.2).congr
    (dualCoordEquiv e.1.1).toEquiv (dualCoordEquiv e.1.2).toEquiv fun f₁ f₂ => by
      simp [grassmannConstraintGraph]

/-- The **Grassmann `q`-to-`q` two-prover game** on `GrassmannVertex F V k` with uniform question
distribution over directed Grassmann edges. -/
@[expose] noncomputable def grassmannTwoProverGame [Fintype F] [Finite V] (k : ℕ)
    [Nonempty (GrassmannEdge F V k)] :
    TwoProverGame (GrassmannVertex F V k) (GrassmannVertex F V k) (Fin k → F) (Fin k → F) where
  questions :=
    letI : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
    (Probability.PMF.uniformOfFintype (GrassmannEdge F V k)).map Subtype.val
  accepts L₁ L₂ a b :=
    letI : FiniteDimensional F V := Module.Finite.of_finite
    grassmannRel L₁ L₂ ((dualCoordEquiv L₁).symm a) ((dualCoordEquiv L₂).symm b)

/-- The Grassmann two-prover game is `|F|`-to-`|F|` (and `2`-to-`2` over `F_2`). -/
theorem grassmannTwoProverGame_isDToD' [Fintype F] [Finite V] (k : ℕ)
    [Nonempty (GrassmannEdge F V k)] :
    (grassmannTwoProverGame (F := F) (V := V) k).IsDToD' (Fintype.card F) (Fintype.card F) := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  intro L₁ L₂ hsupp
  rw [grassmannTwoProverGame, PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨⟨⟨M₁, M₂⟩, hAdj⟩, _, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact (isDToD'_grassmannRel hAdj).congr
    (dualCoordEquiv M₁).toEquiv (dualCoordEquiv M₂).toEquiv fun f₁ f₂ => by
      simp [grassmannTwoProverGame]

/-- Global linear functionals achieve winning probability `1` in `grassmannTwoProverGame`, so its
value is `1`. -/
theorem grassmannTwoProverGame_value_eq_one [Fintype F] [Finite V] (k : ℕ)
    [Nonempty (GrassmannEdge F V k)] :
    (grassmannTwoProverGame (F := F) (V := V) k).value = 1 := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  apply le_antisymm (TwoProverGame.value_le_one _)
  let ha : GrassmannVertex F V k → Fin k → F := fun _ _ => 0
  have hwin : (grassmannTwoProverGame (F := F) (V := V) k).winProb ha ha = 1 := by
    rw [TwoProverGame.winProb]
    have hsub : (grassmannTwoProverGame (F := F) (V := V) k).questions.support ⊆
        {q | (grassmannTwoProverGame (F := F) (V := V) k).accepts q.1 q.2 (ha q.1) (ha q.2)} := by
      intro q _
      change grassmannRel q.1 q.2 ((dualCoordEquiv q.1).symm 0) ((dualCoordEquiv q.2).symm 0)
      ext x
      simp [linearRestrict]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub, ENNReal.toReal_one]
  exact hwin ▸ TwoProverGame.winProb_le_value _ ha ha

/-- The **subspace-containment `q^(k - r)`-to-`1` projection two-prover game** on `(L, U)` flags
with `U ≤ L`. -/
@[expose] noncomputable def subspaceContainmentGame [Fintype F] [Finite V] (k r : ℕ)
    [Nonempty (SubspaceFlag F V k r)] :
    TwoProverGame (GrassmannVertex F V k) (GrassmannVertex F V r) (Fin k → F) (Fin r → F) where
  questions :=
    letI : Fintype (SubspaceFlag F V k r) := Fintype.ofFinite _
    (Probability.PMF.uniformOfFintype (SubspaceFlag F V k r)).map Subtype.val
  accepts L U a b :=
    letI : FiniteDimensional F V := Module.Finite.of_finite
    ∃ hUL : U.subspace ≤ L.subspace,
      containmentRel hUL ((dualCoordEquiv L).symm a) ((dualCoordEquiv U).symm b)

/-- The subspace-containment game is `|F|^(k - r)`-to-`1` (and `4`-to-`1` when `|F| = 2` and
`k - r = 2`). -/
theorem subspaceContainmentGame_isDToD' [Fintype F] [Finite V] (k r : ℕ)
    [Nonempty (SubspaceFlag F V k r)] :
    (subspaceContainmentGame (F := F) (V := V) k r).IsDToD' ((Fintype.card F) ^ (k - r)) 1 := by
  have : FiniteDimensional F V := Module.Finite.of_finite
  intro L U hsupp
  rw [subspaceContainmentGame, PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨⟨⟨M, W⟩, hWM⟩, _, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact (isDToOne_containmentRel hWM).congr
    (dualCoordEquiv M).toEquiv (dualCoordEquiv W).toEquiv fun f g => by
      simp [subspaceContainmentGame, hWM]

end UniformGames

end Cslib.PCP
