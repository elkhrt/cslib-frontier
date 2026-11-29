/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

/-!
# Projection dimension and affine dimension of Boolean families

This module develops two combinatorial-algebraic complexity measures for families of subsets of
`Fin n` (equivalently, Boolean functions on `{0, 1} ^ n` viewed over `ZMod 2`):

* **Projection dimension** (`prDim`): the maximum dimension `d` of a *Boolean projection* — a
  collection of `d` pairwise disjoint nonempty variable blocks whose bits move together (either
  all equal or negated according to a fixed orientation), with remaining variables fixed to
  constants — whose entire `2 ^ d`-point image is contained in the family.
* **Affine dimension** (`afDim`): the maximum dimension `Module.finrank (ZMod 2) A.direction` of
  a nonempty affine subspace `A` of `Fin n → ZMod 2` whose points (identified with subsets of
  `Fin n`) all lie in the family.

Every `d`-dimensional Boolean projection defines a `d`-dimensional affine subspace over `ZMod 2`,
giving the fundamental inequality `prDim F ≤ afDim F` (`prDim_le_afDim`).

As a canonical application in circuit and communication complexity, we prove the symplectic
polarization bound for the mod-2 inner product function on `2k` bits: every nonempty affine
subspace on which `IP_k(x, y) = ∑ i, x_i y_i (mod 2)` is constant is isotropic for the
nondegenerate standard symplectic form on `(ZMod 2) ^ (2k)`, hence has dimension at most `k`
(`afDim_innerProductLevel_le` and `prDim_innerProductLevel_le`), and this bound is tight via the
`k`-dimensional subspace `y = 0` (`afDim_innerProductLevel_zero`, `prDim_innerProductLevel_zero`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.BooleanProjection`: a `d`-dimensional Boolean
  projection into `{0, 1} ^ n` (identified with `Finset (Fin n)`).
* `CslibFrontier.Computability.Circuit.Boolean.prDim`: projection dimension of a family
  `F : Finset (Finset (Fin n))`.
* `CslibFrontier.Computability.Circuit.Boolean.afDim`: affine dimension over `ZMod 2` of a
  family `F : Finset (Finset (Fin n))`.
* `CslibFrontier.Computability.Circuit.Boolean.innerProductLevel`: the level set of Boolean
  vectors on `2k` variables with `∑ i, x_i y_i = c (mod 2)`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.prDim_mono`,
  `CslibFrontier.Computability.Circuit.Boolean.afDim_mono`: monotonicity under family inclusion.
* `CslibFrontier.Computability.Circuit.Boolean.prDim_le_afDim`: projection dimension is bounded
  above by affine dimension over `ZMod 2`.
* `CslibFrontier.Computability.Circuit.Boolean.afDim_innerProductLevel_le`,
  `CslibFrontier.Computability.Circuit.Boolean.prDim_innerProductLevel_le`: symplectic
  polarization upper bound `k` for any level set of the mod-2 inner product on `2k` bits.
* `CslibFrontier.Computability.Circuit.Boolean.afDim_innerProductLevel_zero`,
  `CslibFrontier.Computability.Circuit.Boolean.prDim_innerProductLevel_zero`: exact value `k` for
  the zero level set of the mod-2 inner product on `2k` bits.
-/

open Finset

public section

namespace CslibFrontier.Computability.Circuit.Boolean

/-! ### Boolean projections and projection dimension -/

/-- A Boolean projection on `n` variables of dimension `d`: a map from `{0, 1} ^ d` into
`Finset (Fin n)` where each variable `i : Fin n` is either fixed to a constant (`Sum.inl b`), or
linked to one of the `d` free variables `j : Fin d` with positive (`true`) or negative (`false`)
polarity, and every free variable `j : Fin d` appears on at least one coordinate. -/
structure BooleanProjection (n d : ℕ) where
  /-- Assignment of each coordinate `i : Fin n` to a constant `Sum.inl b` or a literal
  `Sum.inr (j, pol)` over `Fin d`. -/
  coord : Fin n → Bool ⊕ (Fin d × Bool)
  /-- Every free variable `j : Fin d` controls at least one coordinate in `Fin n`. -/
  active : ∀ j : Fin d, ∃ i : Fin n, ∃ pol : Bool, coord i = Sum.inr (j, pol)

/-- Evaluate a `BooleanProjection n d` at a bit assignment `y : Fin d → Bool`, returning the
resulting subset of `Fin n`. -/
@[expose] def BooleanProjection.eval {n d : ℕ} (P : BooleanProjection n d)
    (y : Fin d → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (match P.coord i with
    | Sum.inl b => b
    | Sum.inr (j, pol) => y j == pol) = true

/-- The `2 ^ d`-element image of a `BooleanProjection n d` inside `Finset (Fin n)`. -/
@[expose] def BooleanProjection.image {n d : ℕ} (P : BooleanProjection n d) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image P.eval

/-- `BooleanProjection.eval` is injective because every free variable is active on some
coordinate. -/
theorem BooleanProjection.eval_injective {n d : ℕ} (P : BooleanProjection n d) :
    Function.Injective P.eval := by
  intro y₁ y₂ h
  funext j
  obtain ⟨i, pol, hi⟩ := P.active j
  have hmem : i ∈ P.eval y₁ ↔ i ∈ P.eval y₂ := by rw [h]
  simp only [BooleanProjection.eval, mem_filter, mem_univ, true_and, hi] at hmem
  cases h1 : y₁ j <;> cases h2 : y₂ j <;> cases pol <;> simp_all

/-- Every `d`-dimensional Boolean projection has exactly `2 ^ d` distinct points in its image. -/
theorem BooleanProjection.card_image {n d : ℕ} (P : BooleanProjection n d) :
    P.image.card = 2 ^ d := by
  rw [BooleanProjection.image, card_image_of_injective _ P.eval_injective, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The dimension `d` of a `BooleanProjection n d` never exceeds `n`. -/
theorem BooleanProjection.dim_le {n d : ℕ} (P : BooleanProjection n d) : d ≤ n := by
  let f : Fin d → Fin n := fun j => (P.active j).choose
  have hf : Function.Injective f := by
    intro j₁ j₂ heq
    obtain ⟨p₁, h₁⟩ := (P.active j₁).choose_spec
    obtain ⟨p₂, h₂⟩ := (P.active j₂).choose_spec
    have hEq : P.coord (f j₁) = P.coord (f j₂) := congrArg P.coord heq
    rw [h₁, h₂] at hEq
    exact (Prod.mk.inj (Sum.inr.inj hEq)).1
  have := Fintype.card_le_of_injective f hf
  simpa using this

/-- Projection dimension of a family `F : Finset (Finset (Fin n))`: the maximum `d` such that
some `d`-dimensional Boolean projection has its image contained in `F` (or `0` if `F` is empty). -/
noncomputable def prDim {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {d : ℕ | ∃ P : BooleanProjection n d, P.image ⊆ F}

private theorem prDim_set_bddAbove {n : ℕ} (F : Finset (Finset (Fin n))) :
    BddAbove {d : ℕ | ∃ P : BooleanProjection n d, P.image ⊆ F} :=
  ⟨n, fun _ ⟨P, _⟩ => P.dim_le⟩

/-- Upper bound criterion for `prDim`. -/
theorem prDim_le_of_forall {n k : ℕ} {F : Finset (Finset (Fin n))}
    (h : ∀ d, (∃ P : BooleanProjection n d, P.image ⊆ F) → d ≤ k) :
    prDim F ≤ k := by
  unfold prDim
  by_cases hne : ({d : ℕ | ∃ P : BooleanProjection n d, P.image ⊆ F}).Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le k

/-- Lower bound criterion for `prDim` from a witnessing `BooleanProjection`. -/
theorem le_prDim_of_projection {n d : ℕ} {F : Finset (Finset (Fin n))}
    (P : BooleanProjection n d) (hsub : P.image ⊆ F) : d ≤ prDim F :=
  le_csSup (prDim_set_bddAbove F) ⟨P, hsub⟩

/-- Monotonicity of `prDim` under family inclusion. -/
theorem prDim_mono {n : ℕ} {F G : Finset (Finset (Fin n))} (hsub : F ⊆ G) :
    prDim F ≤ prDim G :=
  prDim_le_of_forall fun _ ⟨P, hP⟩ => le_prDim_of_projection P (hP.trans hsub)

/-! ### Affine dimension over `ZMod 2` -/

/-- Convert a vector `v : Fin n → ZMod 2` to its support `Finset (Fin n)`. -/
@[expose] def zmodToFinset {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = 1

/-- Convert a subset `S : Finset (Fin n)` to its indicator vector in `Fin n → ZMod 2`. -/
@[expose] def finsetToZMod {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem zmod2_self_add (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmodToFinset_finsetToZMod {n : ℕ} (S : Finset (Fin n)) :
    zmodToFinset (finsetToZMod S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [zmodToFinset, finsetToZMod, hi]

theorem finsetToZMod_zmodToFinset {n : ℕ} (v : Fin n → ZMod 2) :
    finsetToZMod (zmodToFinset v) = v := by
  funext i
  rcases zmod2_cases (v i) with h | h <;> simp [zmodToFinset, finsetToZMod, h]

/-- Affine dimension of a family `F : Finset (Finset (Fin n))`: the maximum `ZMod 2`-dimension
of a nonempty affine subspace `A` of `Fin n → ZMod 2` whose image under `zmodToFinset` is
contained in `F`. -/
noncomputable def afDim {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {d : ℕ | ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    (A : Set (Fin n → ZMod 2)).Nonempty ∧
    Module.finrank (ZMod 2) A.direction = d ∧
    ∀ v ∈ A, zmodToFinset v ∈ F}

private theorem afDim_set_bddAbove {n : ℕ} (F : Finset (Finset (Fin n))) :
    BddAbove {d : ℕ | ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (A : Set (Fin n → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) A.direction = d ∧
      ∀ v ∈ A, zmodToFinset v ∈ F} := by
  refine ⟨n, ?_⟩
  rintro d ⟨A, _, rfl, _⟩
  calc Module.finrank (ZMod 2) A.direction
      ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le A.direction
    _ = n := by rw [Module.finrank_pi, Fintype.card_fin]

/-- Upper bound criterion for `afDim`. -/
theorem afDim_le_of_forall {n k : ℕ} {F : Finset (Finset (Fin n))}
    (h : ∀ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (A : Set (Fin n → ZMod 2)).Nonempty →
      (∀ v ∈ A, zmodToFinset v ∈ F) →
      Module.finrank (ZMod 2) A.direction ≤ k) :
    afDim F ≤ k := by
  unfold afDim
  by_cases hne : ({d : ℕ | ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (A : Set (Fin n → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) A.direction = d ∧
      ∀ v ∈ A, zmodToFinset v ∈ F}).Nonempty
  · exact csSup_le hne fun _ ⟨A, hAne, hd, hsub⟩ => hd ▸ h A hAne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le k

/-- Lower bound criterion for `afDim` from a witnessing affine subspace. -/
theorem le_afDim_of_subspace {n : ℕ} {F : Finset (Finset (Fin n))}
    (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hAne : (A : Set (Fin n → ZMod 2)).Nonempty)
    (hsub : ∀ v ∈ A, zmodToFinset v ∈ F) :
    Module.finrank (ZMod 2) A.direction ≤ afDim F :=
  le_csSup (afDim_set_bddAbove F) ⟨A, hAne, rfl, hsub⟩

/-- Monotonicity of `afDim` under family inclusion. -/
theorem afDim_mono {n : ℕ} {F G : Finset (Finset (Fin n))} (hsub : F ⊆ G) :
    afDim F ≤ afDim G :=
  afDim_le_of_forall fun A hAne hA =>
    le_afDim_of_subspace A hAne fun v hv => hsub (hA v hv)

/-- Every `d`-dimensional Boolean projection realizes a `d`-dimensional affine subspace over
`ZMod 2`, hence `prDim F ≤ afDim F`. -/
theorem prDim_le_afDim {n : ℕ} (F : Finset (Finset (Fin n))) : prDim F ≤ afDim F := by
  refine prDim_le_of_forall fun d ⟨P, hP⟩ => ?_
  -- Base point `p₀ = finsetToZMod (P.eval (fun _ => false))` and linear map `L`.
  let p₀ : Fin n → ZMod 2 := finsetToZMod (P.eval (fun _ => false))
  let L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun u i =>
        match P.coord i with
        | Sum.inl _ => 0
        | Sum.inr (j, _) => u j
      map_add' := fun u₁ u₂ => by
        funext i; cases hc : P.coord i with
        | inl _ => simp [hc]
        | inr jp => simp [hc]
      map_smul' := fun c u => by
        funext i; cases hc : P.coord i with
        | inl _ => simp [hc]
        | inr jp => simp [hc] }
  have hL_inj : Function.Injective L := by
    intro u₁ u₂ h
    funext j
    obtain ⟨i, pol, hi⟩ := P.active j
    have hval := congrFun h i
    simpa [L, hi] using hval
  let A : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    AffineSubspace.mk' p₀ (LinearMap.range L)
  have hAne : (A : Set (Fin n → ZMod 2)).Nonempty :=
    ⟨p₀, AffineSubspace.self_mem_mk' p₀ _⟩
  have hdim : Module.finrank (ZMod 2) A.direction = d := by
    rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj hL_inj,
      Module.finrank_pi, Fintype.card_fin]
  have hsub : ∀ v ∈ A, zmodToFinset v ∈ F := by
    intro v hv
    rw [AffineSubspace.mem_mk'] at hv
    obtain ⟨u, hu⟩ := hv
    have hv_eq : v = L u + p₀ := by
      have : v - p₀ = L u := hu.symm
      calc v = (v - p₀) + p₀ := by abel
        _ = L u + p₀ := by rw [this]
    let y : Fin d → Bool := fun j => decide (u j = 1)
    have hveval : zmodToFinset v = P.eval y := by
      ext i
      simp only [zmodToFinset, BooleanProjection.eval, mem_filter, mem_univ, true_and, hv_eq,
        Pi.add_apply, p₀, finsetToZMod, L]
      cases hc : P.coord i with
      | inl b =>
        cases b <;> simp [hc]
      | inr jp =>
        rcases jp with ⟨j, pol⟩
        rcases zmod2_cases (u j) with hu | hu <;> cases pol <;>
          simp [hc, y, hu, zmod2_self_add]
    rw [hveval]
    exact hP (mem_image.mpr ⟨y, mem_univ y, rfl⟩)
  rw [← hdim]
  exact le_afDim_of_subspace A hAne hsub

/-! ### Symplectic polarization bound for the mod-2 inner product function -/

/-- Left coordinate `x_i` inside `Fin (k + k)`. -/
@[expose] def ipLeft {k : ℕ} (i : Fin k) : Fin (k + k) := Fin.castAdd k i

/-- Right coordinate `y_i` inside `Fin (k + k)`. -/
@[expose] def ipRight {k : ℕ} (i : Fin k) : Fin (k + k) := Fin.natAdd k i

/-- The mod-2 inner product quadratic form `Q(v) = ∑ i, v(x_i) * v(y_i)` on
`Fin (k + k) → ZMod 2`. -/
@[expose] def innerProductForm (k : ℕ) (v : Fin (k + k) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, v (ipLeft i) * v (ipRight i)

/-- The family of subsets `S ⊆ Fin (k + k)` on which `innerProductForm k` takes value `c`. -/
@[expose] def innerProductLevel (k : ℕ) (c : ZMod 2) : Finset (Finset (Fin (k + k))) :=
  Finset.univ.filter fun S => innerProductForm k (finsetToZMod S) = c

/-- Symplectic polarization upper bound: every nonempty affine subspace of `(ZMod 2) ^ (2k)` on
which the mod-2 inner product function is constant has dimension at most `k`. -/
theorem afDim_innerProductLevel_le (k : ℕ) (c : ZMod 2) :
    afDim (innerProductLevel k c) ≤ k := by
  refine afDim_le_of_forall fun A hAne hsub => ?_
  obtain ⟨p, hp⟩ := hAne
  -- Symplectic swap automorphism `swapXY` exchanging `ipLeft i` and `ipRight i`.
  let swapXY : (Fin (k + k) → ZMod 2) →ₗ[ZMod 2] (Fin (k + k) → ZMod 2) :=
    { toFun := fun v idx =>
        if h : idx.val < k then v (ipRight ⟨idx.val, h⟩)
        else v (ipLeft ⟨idx.val - k, by omega⟩)
      map_add' := fun v₁ v₂ => by
        funext idx; by_cases h : idx.val < k <;> simp [h]
      map_smul' := fun r v => by
        funext idx; by_cases h : idx.val < k <;> simp [h] }
  have hswap_inj : Function.Injective swapXY := by
    intro v₁ v₂ h
    funext idx
    by_cases hlt : idx.val < k
    · have hval := congrFun h (ipRight ⟨idx.val, hlt⟩)
      have hnot : ¬ (ipRight ⟨idx.val, hlt⟩).val < k := by simp [ipRight]
      simp only [swapXY, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte] at hval
      have hidx : ipLeft ⟨(ipRight ⟨idx.val, hlt⟩).val - k, by omega⟩ = idx := by
        apply Fin.ext; simp [ipLeft, ipRight]
      rwa [hidx] at hval
    · have hval := congrFun h (ipLeft (⟨idx.val - k, by omega⟩ : Fin k))
      have hyes : (ipLeft (⟨idx.val - k, by omega⟩ : Fin k)).val < k := by
        have := idx.isLt; simp [ipLeft]; omega
      simp only [swapXY, LinearMap.coe_mk, AddHom.coe_mk, hyes, ↓reduceDIte] at hval
      have hidx : ipRight ⟨(ipLeft (⟨idx.val - k, by omega⟩ : Fin k)).val, hyes⟩ = idx := by
        apply Fin.ext; simp [ipLeft, ipRight]; omega
      rwa [hidx] at hval
  have hQ_const : ∀ v ∈ A.direction, innerProductForm k (v + p) = innerProductForm k p := by
    intro v hv
    have hp_val : innerProductForm k p = c := by
      have hm := (mem_filter.mp (hsub p hp)).2
      rwa [finsetToZMod_zmodToFinset] at hm
    have hvp_val : innerProductForm k (v + p) = c := by
      have hm := (mem_filter.mp (hsub (v + p) (AffineSubspace.vadd_mem_of_mem_direction hv hp))).2
      rwa [finsetToZMod_zmodToFinset] at hm
    exact hvp_val.trans hp_val.symm
  -- Polarization shows `A.direction` is isotropic for the standard symplectic form.
  have horth : ∀ u ∈ A.direction, ∀ v ∈ A.direction,
      ∑ idx : Fin (k + k), u idx * swapXY v idx = 0 := by
    intro u hu v hv
    have hsum_split : ∑ idx : Fin (k + k), u idx * swapXY v idx =
        ∑ i : Fin k, (u (ipLeft i) * v (ipRight i) + u (ipRight i) * v (ipLeft i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idx : Fin (k + k) => idx.val < k)]
      have hs1 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k + k) => idx.val < k),
            u idx * swapXY v idx =
          ∑ i : Fin k, u (ipLeft i) * v (ipRight i) := by
        refine Finset.sum_bij (fun idx h => ⟨idx.val, (mem_filter.mp h).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
          (fun i _ => ⟨ipLeft i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩) ?_
        intro idx h
        have hlt : idx.val < k := (mem_filter.mp h).2
        simp only [swapXY, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte]
        have heqx : ipLeft (⟨idx.val, hlt⟩ : Fin k) = idx := Fin.ext rfl
        rw [heqx]
      have hs2 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k + k) => ¬ idx.val < k),
            u idx * swapXY v idx =
          ∑ i : Fin k, u (ipRight i) * v (ipLeft i) := by
        refine Finset.sum_bij (fun idx h => ⟨idx.val - k, by have := (mem_filter.mp h).2; omega⟩)
          (fun _ _ => mem_univ _) (fun a ha b hb h => by
            have ha' := (mem_filter.mp ha).2
            have hb' := (mem_filter.mp hb).2
            have hv' : a.val - k = b.val - k := by
              have := congrArg Fin.val h; simpa using this
            exact Fin.ext (by omega))
          (fun i _ => ⟨ipRight i, mem_filter.mpr ⟨mem_univ _, by simp [ipRight]⟩,
            Fin.ext (by simp [ipRight])⟩) ?_
        intro idx h
        have hnot : ¬ idx.val < k := (mem_filter.mp h).2
        simp only [swapXY, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]
        have heqy : ipRight (⟨idx.val - k, by omega⟩ : Fin k) = idx := by
          apply Fin.ext; simp [ipRight]; omega
        rw [heqy]
      change (∑ idx ∈ Finset.univ.filter (fun idx : Fin (k + k) => idx.val < k),
          u idx * swapXY v idx) +
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin (k + k) => ¬ idx.val < k),
          u idx * swapXY v idx) = _
      rw [hs1, hs2, ← Finset.sum_add_distrib]
    have hpolar : innerProductForm k ((u + v) + p) + innerProductForm k (u + p) +
        innerProductForm k (v + p) + innerProductForm k p =
        ∑ i : Fin k, (u (ipLeft i) * v (ipRight i) + u (ipRight i) * v (ipLeft i)) := by
      simp only [innerProductForm, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      set ux := u (ipLeft i); set uy := u (ipRight i)
      set vx := v (ipLeft i); set vy := v (ipRight i)
      set px := p (ipLeft i); set py := p (ipRight i)
      have hterm : (ux + vx + px) * (uy + vy + py) + (ux + px) * (uy + py) +
          (vx + px) * (vy + py) + px * py =
          (ux * uy + ux * uy) + (vx * vy + vx * vy) + (ux * py + ux * py) +
          (vx * py + vx * py) + (px * uy + px * uy) + (px * vy + px * vy) +
          ((px * py + px * py) + (px * py + px * py)) + (ux * vy + uy * vx) := by ring
      simp only [hterm, zmod2_self_add, add_zero, zero_add]
    rw [hsum_split, ← hpolar, hQ_const (u + v) (A.direction.add_mem hu hv), hQ_const u hu,
      hQ_const v hv]
    have h1 := zmod2_self_add (innerProductForm k p)
    have : innerProductForm k p + innerProductForm k p +
        innerProductForm k p + innerProductForm k p =
        (innerProductForm k p + innerProductForm k p) +
        (innerProductForm k p + innerProductForm k p) := by ring
    rw [this, h1, add_zero]
  -- Rank-nullity on the pairing map `Φ : (ZMod 2)^(2k) →ₗ (A.direction →ₗ ZMod 2)`.
  let Φ : (Fin (k + k) → ZMod 2) →ₗ[ZMod 2] (A.direction →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun w =>
        { toFun := fun u => ∑ idx : Fin (k + k), u.1 idx * w idx
          map_add' := fun u₁ u₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              Finset.mul_sum] }
      map_add' := fun w₁ w₂ => by
        ext u; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring }
  have hsub_ker : LinearMap.range (swapXY.comp A.direction.subtype) ≤ LinearMap.ker Φ := by
    rintro w ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    exact horth v.1 v.2 u.1 u.2
  have hdim_img : Module.finrank (ZMod 2) (LinearMap.range (swapXY.comp A.direction.subtype)) =
      Module.finrank (ZMod 2) A.direction :=
    LinearMap.finrank_range_of_inj (hswap_inj.comp Subtype.val_injective)
  have hle_ker : Module.finrank (ZMod 2) A.direction ≤
      Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    rw [← hdim_img]
    exact Submodule.finrank_mono hsub_ker
  have hrk := (LinearMap.ker Φ).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq Φ.quotKerEquivRange, Module.finrank_pi, Fintype.card_fin] at hrk
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl A.direction
    let proj : (Fin (k + k) → ZMod 2) →ₗ[ZMod 2] A.direction :=
      Submodule.projectionOnto A.direction W hW
    let F : (Fin (k + k) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp proj
    let w : Fin (k + k) → ZMod 2 := fun idx => F (Pi.single idx 1)
    refine ⟨w, ?_⟩
    ext u
    change ∑ idx : Fin (k + k), u.1 idx * F (Pi.single idx 1) = f u
    have hdecomp : u.1 = ∑ idx : Fin (k + k), u.1 idx • Pi.single idx (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hFu : F u.1 = f u := by
      simp [F, proj, Submodule.projectionOnto_apply_left hW u]
    rw [← hFu]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => by rw [map_smul, smul_eq_mul]
  have hrange_top : Module.finrank (ZMod 2) (LinearMap.range Φ) =
      Module.finrank (ZMod 2) A.direction := by
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_linearMap_self]
  omega

/-- Corollary: the projection dimension of any level set of the mod-2 inner product function on
`2k` variables is at most `k`. -/
theorem prDim_innerProductLevel_le (k : ℕ) (c : ZMod 2) :
    prDim (innerProductLevel k c) ≤ k :=
  (prDim_le_afDim _).trans (afDim_innerProductLevel_le k c)

/-- Tightness for the zero level set `IP_k = 0`: fixing `y = 0` gives a `k`-dimensional Boolean
projection inside `innerProductLevel k 0`, so `prDim` and `afDim` are both exactly `k`. -/
theorem prDim_innerProductLevel_zero (k : ℕ) :
    prDim (innerProductLevel k 0) = k := by
  refine le_antisymm (prDim_innerProductLevel_le k 0) ?_
  let P : BooleanProjection (k + k) k :=
    { coord := fun idx =>
        if h : idx.val < k then Sum.inr (⟨idx.val, h⟩, true) else Sum.inl false
      active := fun j => ⟨ipLeft j, true, by
        have hj : (ipLeft j).val < k := by simp [ipLeft]
        simp only [hj, ↓reduceDIte]
        have hf : (⟨(ipLeft j).val, hj⟩ : Fin k) = j := Fin.ext rfl
        rw [hf]⟩ }
  refine le_prDim_of_projection P ?_
  intro S hS
  rcases mem_image.mp hS with ⟨y, _, rfl⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [innerProductForm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnot : ipRight i ∉ P.eval y := by
    simp only [BooleanProjection.eval, P, mem_filter, mem_univ, true_and]
    have hge : ¬ (ipRight i).val < k := by simp [ipRight]
    simp [hge]
  simp [finsetToZMod, hnot]

/-- The affine dimension of the zero level set `IP_k = 0` is exactly `k`. -/
theorem afDim_innerProductLevel_zero (k : ℕ) :
    afDim (innerProductLevel k 0) = k := by
  refine le_antisymm (afDim_innerProductLevel_le k 0) ?_
  calc k = prDim (innerProductLevel k 0) := (prDim_innerProductLevel_zero k).symm
    _ ≤ afDim (innerProductLevel k 0) := prDim_le_afDim _

end CslibFrontier.Computability.Circuit.Boolean
