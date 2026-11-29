/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.GrassmannAgreement.DToDLabelCover
public import CslibFrontier.Computability.PCP.GrassmannAgreement.GrassmannGraph
public import CslibFrontier.Computability.PCP.GrassmannAgreement.LinearitySoundness
public import CslibFrontier.Computability.PCP.LocalTest
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Grassmann subspace agreement testing and soundness bounds

This module formalizes subspace agreement tests over finite-field vector spaces `V` of dimension
`n` over `F` (`|F| = q`) and proves completeness, quantitative soundness, and zero-error rigidity
bounds connecting agreement probability to global linear functionals `g : V →ₗ[F] F`.

A **subspace assignment** `T : SubspaceAssignment F V k` assigns a local `F`-linear functional
`T L : L.subspace →ₗ[F] F` to every `k`-dimensional subspace `L : GrassmannVertex F V k`. A global
linear functional `g : V →ₗ[F] F` induces the global restriction table `globalTable k g`.

We analyze three canonical agreement tests:

1. **Subspace-vs-Point agreement test** (`subspacePointAgreeProb`, also packaged as a
   `Cslib.PCP.LocalTest` via `subspacePointLocalTest`): pick a uniform `k`-subspace `L` and a
   uniform vector `v ∈ L`, and check `T L v = f v` against a point table `f : V → F`. For `k = 2`
   this is the projective line-vs-point agreement test.
2. **Subspace-vs-Subspace `(k, r)` containment test** (`subspaceContainmentAgreeProb`): pick a
   uniform flag `(L, U)` with `U ≤ L` and check `linearRestrict hUL (T L) = S U`. This coincides
   with the winning probability of the `q^(k - r)`-to-`1` projection game
   `subspaceContainmentGame` (a `4`-to-`1` projection game when `|F| = 2` and `k - r = 2`).
3. **Grassmann edge agreement test** (`grassmannAgreementProb`): pick a uniform adjacent pair
   `(L₁, L₂)` in `grassmannGraph F V k` (`dim(L₁ ∩ L₂) = k - 1`) and check `grassmannRel L₁ L₂
   (T L₁) (T L₂)`. This coincides with the winning probability of the `q`-to-`q` game
   `grassmannTwoProverGame` (a `2`-to-`2` game when `|F| = 2`).

## Main definitions

* `Cslib.PCP.SubspaceAssignment`, `Cslib.PCP.globalTable`: local subspace assignments and global
  linear restriction tables.
* `Cslib.PCP.toCoordStrategy`, `Cslib.PCP.ofCoordStrategy`: bijection with uniform-alphabet
  strategies on `Fin k → F`.
* `Cslib.PCP.subspacePointAgreeProb`, `Cslib.PCP.subspacePointLocalTest`: subspace-vs-point
  agreement probability and its `Cslib.PCP.LocalTest` formulation.
* `Cslib.PCP.subspaceContainmentAgreeProb`: `(k, r)`-flag containment agreement probability.
* `Cslib.PCP.grassmannAgreementProb`: Grassmann edge agreement probability.
* `Cslib.PCP.pointOfLineTable`, `Cslib.PCP.pluralityPoint`: induced point tables from line tables
  and Grassmann plurality voting.

## Main results

* `Cslib.PCP.subspacePointAgreeProb_globalTable`,
  `Cslib.PCP.subspaceContainmentAgreeProb_globalTable`,
  `Cslib.PCP.grassmannAgreementProb_globalTable`: perfect completeness of all three agreement tests.
* `Cslib.PCP.winProb_grassmannTwoProverGame_toCoordStrategy`,
  `Cslib.PCP.winProb_subspaceContainmentGame_toCoordStrategy`: exact correspondence with
  `TwoProverGame.winProb`.
* `Cslib.PCP.exists_globalLinear_of_subspacePointAgreeProb`,
  `Cslib.PCP.exists_globalLinear_of_subspacePointAgreeProb_universal`: quantitative
  subspace-vs-point soundness recovering a global linear functional `g : V →ₗ[F] F` agreeing with
  both `f` and `T`.
* `Cslib.PCP.exists_globalLinear_of_subspaceLineContainment`: quantitative soundness for
  `q^(k - 1)`-to-`1` subspace-vs-line containment (including `4`-to-`1` at `|F| = 2, k = 3`).
* `Cslib.PCP.one_sub_subspacePointAgreeProb_plurality_le`: link-diameter Poincaré reduction from
  Grassmann edge agreement to subspace-vs-point agreement.
* `Cslib.PCP.exists_globalLinear_of_grassmannAgreementProb`: quantitative soundness for the
  Grassmann `q`-to-`q` (and `2`-to-`2` over `F_2`) edge agreement test.
* `Cslib.PCP.grassmannAgreementProb_eq_one_iff_exists_unique_globalLinear`: zero-error Grassmann
  rigidity for `2 ≤ k < n`.
* Concrete non-vacuity and sharpness witnesses over `ZMod 2`: `card_grassmann_zmod2_3_2`,
  `regular_grassmann_zmod2_3_2`, `grassmann_zmod2_3_2_isTwoToTwo`,
  `containment_zmod2_3_3_1_isFourToOne`, `exists_nonGlobal_grassmannAgreement_eq_one_dim_one`, and
  `exists_grassmannAgreement_lt_one_zmod2_3_2`.
-/

public section

namespace Cslib.PCP

open Finset Module SimpleGraph
open scoped BigOperators

/-! ### Subspace assignments and coordinate strategies -/

/-- A local linear assignment on `k`-dimensional subspaces of `V`: each `L` receives an
`F`-linear functional `L.subspace →ₗ[F] F`. -/
abbrev SubspaceAssignment (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k : ℕ) :=
  (L : GrassmannVertex F V k) → (L.subspace →ₗ[F] F)

section Assignments

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The global subspace assignment obtained by restricting `g : V →ₗ[F] F` to every `k`-subspace. -/
@[expose] def globalTable (k : ℕ) (g : V →ₗ[F] F) : SubspaceAssignment F V k :=
  fun L => g.comp L.subspace.subtype

@[simp]
theorem globalTable_apply {k : ℕ} (g : V →ₗ[F] F) (L : GrassmannVertex F V k) (v : L.subspace) :
    globalTable k g L v = g v.1 :=
  rfl

/-- Convert a coordinate-free subspace assignment to a uniform-alphabet strategy on `Fin k → F`. -/
noncomputable def toCoordStrategy [FiniteDimensional F V] {k : ℕ}
    (T : SubspaceAssignment F V k) : GrassmannVertex F V k → (Fin k → F) :=
  fun L => dualCoordEquiv L (T L)

/-- Convert a uniform-alphabet strategy on `Fin k → F` back to a subspace assignment. -/
noncomputable def ofCoordStrategy [FiniteDimensional F V] {k : ℕ}
    (σ : GrassmannVertex F V k → (Fin k → F)) : SubspaceAssignment F V k :=
  fun L => (dualCoordEquiv L).symm (σ L)

@[simp]
theorem ofCoordStrategy_toCoordStrategy [FiniteDimensional F V] {k : ℕ}
    (T : SubspaceAssignment F V k) : ofCoordStrategy (toCoordStrategy T) = T := by
  funext L
  simp [ofCoordStrategy, toCoordStrategy]

@[simp]
theorem toCoordStrategy_ofCoordStrategy [FiniteDimensional F V] {k : ℕ}
    (σ : GrassmannVertex F V k → (Fin k → F)) : toCoordStrategy (ofCoordStrategy σ) = σ := by
  funext L
  simp [ofCoordStrategy, toCoordStrategy]

end Assignments

/-! ### Agreement test probabilities, `LocalTest` and `TwoProverGame` bridges, and completeness -/

section AgreementTests

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The **subspace-vs-point agreement probability**: pick a uniformly random `k`-subspace `L` and
a uniformly random vector `v ∈ L`, and accept when `T L v = f v`. -/
@[expose] noncomputable def subspacePointAgreeProb [Finite V] {k : ℕ}
    (T : SubspaceAssignment F V k) (f : V → F) : ℝ :=
  open scoped Classical in
  𝔼 L : GrassmannVertex F V k,
    (letI : Fintype L.subspace := Fintype.ofFinite _;
     𝔼 v : L.subspace, if T L v = f v.1 then (1 : ℝ) else 0)

/-- The subspace-vs-point test packaged as a `Cslib.PCP.LocalTest`: positions are `GrassmannVertex
F V k ⊕ V` with uniform alphabet `(Fin k → F) ⊕ F`, and each random string `(L, c)` queries the
subspace `L` and the point `∑ i, c i • b_L i ∈ L`. -/
noncomputable def subspacePointLocalTest (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k : ℕ) :
    LocalTest (GrassmannVertex F V k ⊕ V) (GrassmannVertex F V k × (Fin k → F)) (Fin 2)
      ((Fin k → F) ⊕ F) where
  query r i :=
    let b := Module.finBasisOfFinrankEq F r.1.subspace r.1.finrank_eq
    if i = 0 then Sum.inl r.1 else Sum.inr (b.equivFun.symm r.2).1
  Accepts r a :=
    match a 0, a 1 with
    | Sum.inl coords, Sum.inr val =>
        let b := Module.finBasisOfFinrankEq F r.1.subspace r.1.finrank_eq
        ((dualCoordEquiv r.1).symm coords) (b.equivFun.symm r.2) = val
    | _, _ => False

/-- Encoding a pair `(T, f)` as a proof word for `subspacePointLocalTest`. -/
noncomputable def subspacePointProof [FiniteDimensional F V] {k : ℕ}
    (T : SubspaceAssignment F V k) (f : V → F) :
    (GrassmannVertex F V k ⊕ V) → ((Fin k → F) ⊕ F)
  | Sum.inl L => Sum.inl (toCoordStrategy T L)
  | Sum.inr v => Sum.inr (f v)

/-- The acceptance probability of `subspacePointLocalTest` on `(T, f)` equals
`subspacePointAgreeProb T f`. -/
theorem acceptProb_subspacePointLocalTest [Fintype F] [Finite V] {k : ℕ}
    (T : SubspaceAssignment F V k) (f : V → F) :
    letI : FiniteDimensional F V := Module.Finite.of_finite
    (subspacePointLocalTest F V k).acceptProb (subspacePointProof T f) =
      subspacePointAgreeProb T f := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  rw [LocalTest.acceptProb, subspacePointAgreeProb]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rw [mul_comm, ← div_div, Finset.sum_div]
  refine congrArg (fun x => x / (Fintype.card (GrassmannVertex F V k) : ℝ)) ?_
  refine Finset.sum_congr rfl fun L _ => ?_
  let _ : Fintype L.subspace := Fintype.ofFinite _
  let b := Module.finBasisOfFinrankEq F L.subspace L.finrank_eq
  have hcard : Fintype.card (Fin k → F) = Fintype.card L.subspace :=
    Fintype.card_congr b.equivFun.toEquiv.symm
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv b.equivFun.toEquiv.symm _ _ fun c => ?_
  have hpass :
      (subspacePointLocalTest F V k).Passes (subspacePointProof T f) (L, c) ↔
        T L (b.equivFun.symm c) = f (b.equivFun.symm c).1 := by
    simp [LocalTest.Passes, subspacePointLocalTest, subspacePointProof, toCoordStrategy, b]
  simp only [hpass]
  rfl

/-- **Completeness of the subspace-vs-point test**: every global linear functional passes with
probability `1`. -/
theorem subspacePointAgreeProb_globalTable [Finite V] {k : ℕ} (hkn : k ≤ Module.finrank F V)
    (g : V →ₗ[F] F) :
    subspacePointAgreeProb (globalTable k g) g = 1 := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : Nonempty (GrassmannVertex F V k) := nonempty_grassmannVertex_of_le hkn
  unfold subspacePointAgreeProb
  have hinner (L : GrassmannVertex F V k) :
      (letI : Fintype L.subspace := Fintype.ofFinite _;
       𝔼 v : L.subspace, if globalTable k g L v = g v.1 then (1 : ℝ) else 0) = 1 := by
    let _ : Fintype L.subspace := Fintype.ofFinite _
    have : Nonempty L.subspace := ⟨0⟩
    simp
  simp_rw [hinner]
  simp

/-- The **`(k, r)` subspace containment agreement probability**: pick a uniformly random flag
`(L, U)` with `U ≤ L`, and accept when `T L` restricts to `S U`. -/
@[expose] noncomputable def subspaceContainmentAgreeProb [Finite V] {k r : ℕ}
    (T : SubspaceAssignment F V k) (S : SubspaceAssignment F V r) : ℝ :=
  letI : Fintype (SubspaceFlag F V k r) := Fintype.ofFinite _
  open scoped Classical in
  𝔼 flag : SubspaceFlag F V k r,
    if containmentRel flag.2 (T flag.val.1) (S flag.val.2) then (1 : ℝ) else 0

/-- Exact bridge between `subspaceContainmentAgreeProb` and the `TwoProverGame.winProb` of the
uniform-alphabet `q^(k - r)`-to-`1` projection game `subspaceContainmentGame`. -/
theorem winProb_subspaceContainmentGame_toCoordStrategy [Fintype F] [Finite V] {k r : ℕ}
    [Nonempty (SubspaceFlag F V k r)]
    (T : SubspaceAssignment F V k) (S : SubspaceAssignment F V r) :
    letI : FiniteDimensional F V := Module.Finite.of_finite
    (subspaceContainmentGame (F := F) (V := V) k r).winProb
        (toCoordStrategy T) (toCoordStrategy S) =
      subspaceContainmentAgreeProb T S := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  let _ : Fintype (SubspaceFlag F V k r) := Fintype.ofFinite _
  rw [TwoProverGame.winProb, subspaceContainmentGame, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, subspaceContainmentAgreeProb,
    Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext flag
  simp [toCoordStrategy, flag.2]

/-- **Completeness of subspace containment agreement**: restricting a global linear functional to
both `k`- and `r`-subspaces passes with probability `1`. -/
theorem subspaceContainmentAgreeProb_globalTable [Finite V] {k r : ℕ}
    [Nonempty (SubspaceFlag F V k r)] (g : V →ₗ[F] F) :
    subspaceContainmentAgreeProb (globalTable k g) (globalTable r g) = 1 := by
  classical
  let _ : Fintype (SubspaceFlag F V k r) := Fintype.ofFinite _
  unfold subspaceContainmentAgreeProb
  have hrel (flag : SubspaceFlag F V k r) :
      containmentRel flag.2 (globalTable k g flag.1.1) (globalTable r g flag.1.2) := by
    ext x
    rfl
  simp [hrel]

/-- The **Grassmann edge agreement probability**: pick a uniformly random directed edge
`(L₁, L₂)` of `grassmannGraph F V k`, and accept when `T L₁` and `T L₂` agree on `L₁ ⊓ L₂`. -/
@[expose] noncomputable def grassmannAgreementProb [Finite V] {k : ℕ}
    (T : SubspaceAssignment F V k) : ℝ :=
  letI : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
  open scoped Classical in
  𝔼 e : GrassmannEdge F V k,
    if grassmannRel e.val.1 e.val.2 (T e.val.1) (T e.val.2) then (1 : ℝ) else 0

/-- Exact bridge between `grassmannAgreementProb` and `grassmannTwoProverGame.winProb`. -/
theorem winProb_grassmannTwoProverGame_toCoordStrategy [Fintype F] [Finite V] {k : ℕ}
    [Nonempty (GrassmannEdge F V k)] (T : SubspaceAssignment F V k) :
    letI : FiniteDimensional F V := Module.Finite.of_finite
    (grassmannTwoProverGame (F := F) (V := V) k).winProb
        (toCoordStrategy T) (toCoordStrategy T) =
      grassmannAgreementProb T := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  let _ : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
  rw [TwoProverGame.winProb, grassmannTwoProverGame, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, grassmannAgreementProb,
    Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp [toCoordStrategy]

/-- Exact bridge between `grassmannAgreementProb` and `grassmannConstraintGraph.unsatFrac`. -/
theorem one_sub_unsatFrac_grassmannConstraintGraph [Finite V] {k : ℕ}
    [Nonempty (GrassmannEdge F V k)] (T : SubspaceAssignment F V k) :
    letI : FiniteDimensional F V := Module.Finite.of_finite
    letI : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
    1 - (grassmannConstraintGraph F V k).unsatFrac (toCoordStrategy T) =
      grassmannAgreementProb T := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  let _ : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
  rw [← ConstraintGraph.expect_mem_unsatEdges, grassmannAgreementProb]
  have h1 : (1 : ℝ) = 𝔼 _e : GrassmannEdge F V k, (1 : ℝ) := by simp
  rw [h1, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun e _ => ?_
  have hsat :
      (grassmannConstraintGraph F V k).Satisfies (toCoordStrategy T) e ↔
        grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) := by
    unfold ConstraintGraph.Satisfies grassmannConstraintGraph toCoordStrategy
    dsimp only
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [ConstraintGraph.mem_unsatEdges, hsat]
  split_ifs <;> norm_num

/-- **Completeness of Grassmann edge agreement**: every global linear functional passes with
probability `1`. -/
theorem grassmannAgreementProb_globalTable [Finite V] {k : ℕ}
    [Nonempty (GrassmannEdge F V k)] (g : V →ₗ[F] F) :
    grassmannAgreementProb (globalTable k g) = 1 := by
  classical
  let _ : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
  unfold grassmannAgreementProb
  have hrel (e : GrassmannEdge F V k) :
      grassmannRel e.1.1 e.1.2 (globalTable k g e.1.1) (globalTable k g e.1.2) := by
    ext x
    rfl
  simp [hrel]

end AgreementTests

/-! ### Exact distance of distinct linear functionals -/

section LinearFunctionalDistance

variable {F L : Type*} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup L] [Module F L] [Fintype L]

/-- Two distinct `F`-linear functionals on a finite-dimensional space `L` over `F_q` disagree on
an exact `1 - 1 / q` fraction of `L`. -/
theorem expect_ne_of_linearMap_ne {h₁ h₂ : L →ₗ[F] F} (hne : h₁ ≠ h₂) :
    𝔼 v : L, (if h₁ v = h₂ v then (0 : ℝ) else 1) = 1 - (Fintype.card F : ℝ)⁻¹ := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_finite
  set d : L →ₗ[F] F := h₁ - h₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hrange : LinearMap.range d = ⊤ := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : L, d v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd_ne (LinearMap.ext hall)
    rw [eq_top_iff]
    intro c _
    refine ⟨(c * (d v₀)⁻¹) • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker d
  rw [hrange, finrank_top, Module.finrank_self] at hrn
  have hker_card : Fintype.card (LinearMap.ker d) =
      (Fintype.card F) ^ (Module.finrank F L - 1) := by
    rw [Module.card_eq_pow_finrank (K := F)]
    congr 1
    omega
  have hL_card : Fintype.card L = (Fintype.card F) ^ Module.finrank F L :=
    Module.card_eq_pow_finrank (K := F)
  have hdim_pos : 1 ≤ Module.finrank F L := by omega
  have hpow : (Fintype.card F) ^ Module.finrank F L =
      Fintype.card F * (Fintype.card F) ^ (Module.finrank F L - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, Module.finrank F L = m + 1 := ⟨Module.finrank F L - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ']
  have heq_prob :
      𝔼 v : L, (if h₁ v = h₂ v then (1 : ℝ) else 0) = (Fintype.card F : ℝ)⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    have hfilt : #{v : L | h₁ v = h₂ v} = Fintype.card (LinearMap.ker d) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
      simp [d, sub_eq_zero]
    rw [hfilt, hker_card, hL_card, hpow]
    push_cast
    have hq_ne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hp_ne : ((Fintype.card F : ℝ) ^ (Module.finrank F L - 1)) ≠ 0 := by positivity
    field_simp
  have hcomp :
      𝔼 v : L, (if h₁ v = h₂ v then (0 : ℝ) else 1) =
        1 - 𝔼 v : L, (if h₁ v = h₂ v then (1 : ℝ) else 0) := by
    have hpt (v : L) :
        (if h₁ v = h₂ v then (0 : ℝ) else 1) = 1 - (if h₁ v = h₂ v then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [hcomp, heq_prob]

end LinearFunctionalDistance

/-! ### Subspace-vs-Point and Subspace-vs-Line soundness theorems -/

section SubspacePointSoundness

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Subspace-vs-Point Agreement Soundness**: if `2 ≤ k ≤ n` and `(T, f)` passes the
subspace-vs-point agreement test with probability at least `1 - ε`, with
`δ := 3 * (indepPairDensity q n / indepPairDensity q k) * ε < 1 / 6`, then there exists a global
linear functional `g : V →ₗ[F] F` agreeing with `f` on at least `1 - δ / (1 - 2 * δ)` of `V` and
agreeing identically with `T` on at least
`1 - (q / (q - 1)) * (ε + δ / (1 - 2 * δ))` of all `k`-subspaces. -/
theorem exists_globalLinear_of_subspacePointAgreeProb [Fintype F] [DecidableEq F] [Fintype V]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V)
    (T : SubspaceAssignment F V k) (f : V → F) {ε : ℝ}
    (hagree : 1 - ε ≤ subspacePointAgreeProb T f)
    (hδlt : 3 * (indepPairDensity (Fintype.card F) (Module.finrank F V) /
      indepPairDensity (Fintype.card F) k) * ε < 1 / 6) :
    let q : ℝ := Fintype.card F
    let δ : ℝ := 3 * (indepPairDensity (Fintype.card F) (Module.finrank F V) /
      indepPairDensity (Fintype.card F) k) * ε
    ∃ g : V →ₗ[F] F,
      1 - δ / (1 - 2 * δ) ≤ 𝔼 v : V, (if f v = g v then (1 : ℝ) else 0) ∧
      1 - (q / (q - 1)) * (ε + δ / (1 - 2 * δ)) ≤
        open scoped Classical in
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (1 : ℝ) else 0) := by
  classical
  have : FiniteDimensional F V := Module.Finite.of_finite
  have : Nonempty (GrassmannVertex F V k) := nonempty_grassmannVertex_of_le hkn
  set qN := Fintype.card F
  set n := Module.finrank F V
  set q : ℝ := (qN : ℝ)
  set ρ : ℝ := indepPairDensity qN n / indepPairDensity qN k
  set δ : ℝ := 3 * ρ * ε
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hwk_pos : 0 < indepPairDensity qN k := indepPairDensity_pos hq2 hk2
  have hwn_pos : 0 < indepPairDensity qN n := indepPairDensity_pos hq2 (by omega)
  have hdis_le :
      𝔼 L : GrassmannVertex F V k,
        (letI : Fintype L.subspace := Fintype.ofFinite _;
         𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) ≤ ε := by
    have hcomp :
        𝔼 L : GrassmannVertex F V k,
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) =
          1 - subspacePointAgreeProb T f := by
      unfold subspacePointAgreeProb
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) =
            1 - (letI : Fintype L.subspace := Fintype.ofFinite _;
                 𝔼 v : L.subspace, if T L v = f v.1 then (1 : ℝ) else 0) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        have : Nonempty L.subspace := ⟨0⟩
        have hpt (v : L.subspace) :
            (if T L v = f v.1 then (0 : ℝ) else 1) =
              1 - (if T L v = f v.1 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
      simp_rw [hinner, Finset.expect_sub_distrib, Fintype.expect_const]
      congr 1
      refine Finset.expect_congr rfl fun L _ => ?_
      let _ : Fintype L.subspace := Fintype.ofFinite _
      refine Finset.expect_congr rfl fun v _ => ?_
      split_ifs <;> rfl
    linarith
  -- Step 1: Bound `linearTestDefect f c ≤ δ` for every scalar `c : F`.
  have hdefect (c : F) : linearTestDefect f c ≤ δ := by
    let φ : V × V → ℝ := fun p =>
      if f (c • p.1 + p.2) = c * f p.1 + f p.2 then 0 else 1
    have hφ_nn (p : V × V) : 0 ≤ φ p := by
      dsimp only [φ]; split_ifs <;> norm_num
    have horbit := expect_prod_le_of_subspace_expect hk2 hkn φ hφ_nn
    have hprod_eq : 𝔼 p : V × V, φ p = linearTestDefect f c := by
      simp only [linearTestDefect, φ, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
        Fintype.card_prod]
      push_cast
      rw [← div_div, Finset.sum_div]
    have hsub_le :
        𝔼 L : GrassmannVertex F V k,
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)) ≤ 3 * ε := by
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)) ≤
            3 * (letI : Fintype L.subspace := Fintype.ofFinite _;
                 𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        have : Nonempty L.subspace := ⟨0⟩
        have htri (u v : L.subspace) :
            φ (u.1, v.1) ≤
              (if T L u = f u.1 then (0 : ℝ) else 1) +
              (if T L v = f v.1 then (0 : ℝ) else 1) +
              (if T L (c • u + v) = f (c • u + v).1 then (0 : ℝ) else 1) := by
          dsimp only [φ]
          by_cases h1 : T L u = f u.1
          · by_cases h2 : T L v = f v.1
            · by_cases h3 : T L (c • u + v) = f (c • u + v).1
              · have hlin : T L (c • u + v) = c * T L u + T L v := by
                  rw [map_add, map_smul, smul_eq_mul]
                have hfeq : f (c • u.1 + v.1) = c * f u.1 + f v.1 := by
                  have hcoe : (c • u + v).1 = c • u.1 + v.1 := rfl
                  rw [← hcoe, ← h3, hlin, h1, h2]
                simp [h1, h2, h3, hfeq]
              · simp only [h1, h2, h3, ↓reduceIte, zero_add]
                split_ifs <;> norm_num
            · simp only [h1, h2, ↓reduceIte, zero_add]
              split_ifs <;> norm_num
          · simp only [h1, ↓reduceIte]
            split_ifs <;> norm_num
        have hshift (u : L.subspace) :
            𝔼 v : L.subspace, (if T L (c • u + v) = f (c • u + v).1 then (0 : ℝ) else 1) =
              𝔼 w : L.subspace, (if T L w = f w.1 then (0 : ℝ) else 1) := by
          simp only [Fintype.expect_eq_sum_div_card]
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft (c • u)) _ _ (fun _ => rfl)
        calc 𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1)
            ≤ 𝔼 u : L.subspace, 𝔼 v : L.subspace,
                ((if T L u = f u.1 then (0 : ℝ) else 1) +
                 (if T L v = f v.1 then (0 : ℝ) else 1) +
                 (if T L (c • u + v) = f (c • u + v).1 then (0 : ℝ) else 1)) :=
              Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => htri u v
          _ = (𝔼 u : L.subspace, 𝔼 _v : L.subspace, (if T L u = f u.1 then (0 : ℝ) else 1)) +
              (𝔼 _u : L.subspace, 𝔼 v : L.subspace, (if T L v = f v.1 then (0 : ℝ) else 1)) +
              (𝔼 u : L.subspace, 𝔼 v : L.subspace,
                (if T L (c • u + v) = f (c • u + v).1 then (0 : ℝ) else 1)) := by
              simp_rw [Finset.expect_add_distrib]
          _ = 3 * 𝔼 v : L.subspace, (if T L v = f v.1 then (0 : ℝ) else 1) := by
              simp_rw [hshift, Fintype.expect_const]
              ring
      calc 𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 u : L.subspace, 𝔼 v : L.subspace, φ (u.1, v.1))
          ≤ 𝔼 L : GrassmannVertex F V k,
              (3 * (letI : Fintype L.subspace := Fintype.ofFinite _;
                    𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1)) :=
            Finset.expect_le_expect fun L _ => hinner L
        _ = 3 * 𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) :=
            (Finset.mul_expect ..).symm
        _ ≤ 3 * ε := by linarith
    rw [hprod_eq] at horbit
    have hmul := le_trans horbit hsub_le
    have hρ_pos : 0 < indepPairDensity qN k / indepPairDensity qN n := div_pos hwk_pos hwn_pos
    have hinv : (indepPairDensity qN k / indepPairDensity qN n)⁻¹ = ρ := by
      simp [ρ, inv_div]
    calc linearTestDefect f c
        = ρ * ((indepPairDensity qN k / indepPairDensity qN n) * linearTestDefect f c) := by
          rw [← mul_assoc, ← hinv, inv_mul_cancel₀ (ne_of_gt hρ_pos), one_mul]
      _ ≤ ρ * (3 * ε) := mul_le_mul_of_nonneg_left hmul (div_pos hwn_pos hwk_pos).le
      _ = δ := by ring
  -- Step 2: Apply finite-field BLR soundness to extract `g : V →ₗ[F] F`.
  obtain ⟨g, hg⟩ := exists_linearMap_of_linearTest_defect f hdefect hδlt
  refine ⟨g, ?_, ?_⟩
  · have hcomp :
        𝔼 v : V, (if f v = g v then (1 : ℝ) else 0) =
          1 - 𝔼 v : V, (if f v = g v then (0 : ℝ) else 1) := by
      have hpt (v : V) :
          (if f v = g v then (1 : ℝ) else 0) = 1 - (if f v = g v then (0 : ℝ) else 1) := by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    linarith
  · -- Step 3: Lift point agreement to exact subspace agreement via `expect_ne_of_linearMap_ne`.
    let ψ : V → ℝ := fun v => if v = 0 then 0 else if f v = g v then 0 else 1
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψnn (v : V) : 0 ≤ ψ v := by dsimp only [ψ]; split_ifs <;> norm_num
    have hψ_le_fg (v : V) : ψ v ≤ if f v = g v then (0 : ℝ) else 1 := by
      dsimp only [ψ]; split_ifs <;> norm_num
    have hsub_fg :
        𝔼 L : GrassmannVertex F V k,
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, ψ v.1) ≤ δ / (1 - 2 * δ) := by
      calc 𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 v : L.subspace, ψ v.1)
          ≤ 𝔼 v : V, ψ v := expect_subspace_le_expect_of_zero (by omega) hkn ψ hψ0 hψnn
        _ ≤ 𝔼 v : V, (if f v = g v then (0 : ℝ) else 1) :=
            Finset.expect_le_expect fun v _ => hψ_le_fg v
        _ ≤ δ / (1 - 2 * δ) := hg
    -- On each `L`, `T L v ≠ g v` implies `v ≠ 0` (since both vanish at `0`), hence either
    -- `T L v ≠ f v` or `ψ v = 1`.
    have hTg_pt :
        𝔼 L : GrassmannVertex F V k,
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = g v.1 then (0 : ℝ) else 1) ≤
          ε + δ / (1 - 2 * δ) := by
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = g v.1 then (0 : ℝ) else 1) ≤
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) +
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, ψ v.1) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        rw [← Finset.expect_add_distrib]
        refine Finset.expect_le_expect fun v _ => ?_
        by_cases hv0 : v.1 = 0
        · have hv : v = 0 := Subtype.ext hv0
          simp only [hv, map_zero, ZeroMemClass.coe_zero, ψ, ↓reduceIte, add_zero]
          split_ifs <;> norm_num
        · dsimp only [ψ]
          simp only [hv0, ↓reduceIte]
          by_cases h1 : T L v = f v.1
          · by_cases h2 : f v.1 = g v.1
            · simp [h1, h2]
            · simp [h1, h2]
          · simp only [h1, ↓reduceIte]
            split_ifs <;> norm_num
      calc 𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 v : L.subspace, if T L v = g v.1 then (0 : ℝ) else 1)
          ≤ 𝔼 L : GrassmannVertex F V k,
              ((letI : Fintype L.subspace := Fintype.ofFinite _;
                𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1) +
               (letI : Fintype L.subspace := Fintype.ofFinite _;
                𝔼 v : L.subspace, ψ v.1)) :=
            Finset.expect_le_expect fun L _ => hinner L
        _ = (𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 v : L.subspace, if T L v = f v.1 then (0 : ℝ) else 1)) +
            (𝔼 L : GrassmannVertex F V k,
              (letI : Fintype L.subspace := Fintype.ofFinite _;
               𝔼 v : L.subspace, ψ v.1)) := Finset.expect_add_distrib ..
        _ ≤ ε + δ / (1 - 2 * δ) := by linarith
    -- Relate point disagreement `(T L v ≠ g v)` to exact functional disagreement
    -- `(T L ≠ globalTable k g L)`.
    have hfactor :
        (1 - q⁻¹) *
            (𝔼 L : GrassmannVertex F V k, if T L = globalTable k g L then (0 : ℝ) else 1) =
          𝔼 L : GrassmannVertex F V k,
            (letI : Fintype L.subspace := Fintype.ofFinite _;
             𝔼 v : L.subspace, if T L v = g v.1 then (0 : ℝ) else 1) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun L _ => ?_
      let _ : Fintype L.subspace := Fintype.ofFinite _
      by_cases hEq : T L = globalTable k g L
      · simp only [hEq, ↓reduceIte, mul_zero, globalTable_apply]
        simp
      · simp only [hEq, ↓reduceIte, mul_one]
        exact (expect_ne_of_linearMap_ne hEq).symm
    have hq_gt1 : (1 : ℝ) < q := by
      dsimp only [q]
      exact_mod_cast (show 1 < qN by omega)
    have hq_pos : (0 : ℝ) < q := by linarith
    have h1q_pos : (0 : ℝ) < 1 - q⁻¹ := by
      have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      linarith
    have hinv_eq : (1 - q⁻¹)⁻¹ = q / (q - 1) := by
      have hq1_ne : q - 1 ≠ 0 := by linarith
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      field_simp
    have hsub_dis :
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (0 : ℝ) else 1) ≤
          (q / (q - 1)) * (ε + δ / (1 - 2 * δ)) := by
      rw [← hinv_eq]
      calc 𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (0 : ℝ) else 1)
          = (1 - q⁻¹)⁻¹ * ((1 - q⁻¹) *
              𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (0 : ℝ) else 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1q_pos), one_mul]
        _ ≤ (1 - q⁻¹)⁻¹ * (ε + δ / (1 - 2 * δ)) := by
            rw [hfactor]
            exact mul_le_mul_of_nonneg_left hTg_pt (inv_nonneg.mpr h1q_pos.le)
    have hcompL :
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (1 : ℝ) else 0) =
          1 - 𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (0 : ℝ) else 1) := by
      have hpt (L : GrassmannVertex F V k) :
          (if T L = globalTable k g L then (1 : ℝ) else 0) =
            1 - (if T L = globalTable k g L then (0 : ℝ) else 1) := by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    linarith

/-- **Dimension- and field-independent Subspace-vs-Point Soundness**: for any finite field `F`,
any `2 ≤ k ≤ finrank F V`, and any `ε < 1 / 48`, if `1 - ε ≤ subspacePointAgreeProb T f` then
there exists a global linear functional `g : V →ₗ[F] F` agreeing with `f` on at least `1 - 12 * ε`
of `V` and agreeing identically with `T` on at least `1 - 26 * ε` of all `k`-subspaces. -/
theorem exists_globalLinear_of_subspacePointAgreeProb_universal [Finite F] [DecidableEq F]
    [Fintype V] {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V)
    (T : SubspaceAssignment F V k) (f : V → F) {ε : ℝ}
    (hagree : 1 - ε ≤ subspacePointAgreeProb T f) (hε : ε < 1 / 48) :
    ∃ g : V →ₗ[F] F,
      1 - 12 * ε ≤ 𝔼 v : V, (if f v = g v then (1 : ℝ) else 0) ∧
      1 - 26 * ε ≤
        open scoped Classical in
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (1 : ℝ) else 0) := by
  have : Fintype F := Fintype.ofFinite _
  have : FiniteDimensional F V := Module.Finite.of_finite
  set qN := Fintype.card F
  set n := Module.finrank F V
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hwk_ge : (3 : ℝ) / 8 ≤ indepPairDensity qN k := three_eighths_le_indepPairDensity hq2 hk2
  have hwn_le : indepPairDensity qN n ≤ 1 := indepPairDensity_le_one hq2 (by omega)
  have hρ_le : indepPairDensity qN n / indepPairDensity qN k ≤ 8 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hρ_nn : 0 ≤ indepPairDensity qN n / indepPairDensity qN k :=
    div_nonneg (indepPairDensity_pos hq2 (by omega)).le (by linarith)
  have hε_nn : 0 ≤ ε := by
    have hle1 : subspacePointAgreeProb T f ≤ 1 := by
      unfold subspacePointAgreeProb
      have : Nonempty (GrassmannVertex F V k) := nonempty_grassmannVertex_of_le hkn
      refine (Finset.expect_le_expect fun L _ => ?_).trans_eq (Fintype.expect_const (1 : ℝ))
      let _ : Fintype L.subspace := Fintype.ofFinite _
      have : Nonempty L.subspace := ⟨0⟩
      refine (Finset.expect_le_expect fun _ _ => ?_).trans_eq (Fintype.expect_const (1 : ℝ))
      split_ifs <;> norm_num
    linarith
  set δ : ℝ := 3 * (indepPairDensity qN n / indepPairDensity qN k) * ε
  have hδ_le : δ ≤ 8 * ε := by
    dsimp only [δ]
    nlinarith
  have hδlt : δ < 1 / 6 := by linarith
  obtain ⟨g, hgf, hgT⟩ := exists_globalLinear_of_subspacePointAgreeProb hk2 hkn T f hagree hδlt
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  have hfrac_le : δ / (1 - 2 * δ) ≤ 12 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hq_ratio : (qN : ℝ) / ((qN : ℝ) - 1) ≤ 2 := by
    have hqR : (2 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast hq2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum_nn : 0 ≤ ε + δ / (1 - 2 * δ) := by
    have : 0 ≤ δ / (1 - 2 * δ) := div_nonneg hδ_nn (by linarith)
    linarith
  refine ⟨g, ?_, ?_⟩
  · linarith
  · have hbound : ((qN : ℝ) / ((qN : ℝ) - 1)) * (ε + δ / (1 - 2 * δ)) ≤ 26 * ε := by
      calc ((qN : ℝ) / ((qN : ℝ) - 1)) * (ε + δ / (1 - 2 * δ))
          ≤ 2 * (ε + δ / (1 - 2 * δ)) := mul_le_mul_of_nonneg_right hq_ratio hsum_nn
        _ ≤ 2 * (ε + 12 * ε) := by linarith
        _ = 26 * ε := by ring
    linarith

/-! ### Subspace-vs-Line (`q^(k - 1)`-to-`1`, including `4`-to-`1`) containment soundness -/

/-- The homogeneous point table induced by a `1`-subspace (line) assignment `S`: maps `0` to `0`
and every nonzero `v` to `S (span F {v}) v`. -/
noncomputable def pointOfLineTable (S : SubspaceAssignment F V 1) (v : V) : F :=
  open scoped Classical in
  if hv : v = 0 then 0
  else S ⟨Submodule.span F {v}, finrank_span_singleton hv⟩ ⟨v, Submodule.mem_span_singleton_self v⟩

/-- Exact relation between `subspacePointAgreeProb T (pointOfLineTable S)` and the `(k, 1)`
containment agreement probability `subspaceContainmentAgreeProb T S`. -/
theorem one_sub_subspacePointAgreeProb_pointOfLineTable_le [Finite F] [Finite V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    (T : SubspaceAssignment F V k) (S : SubspaceAssignment F V 1) :
    1 - subspacePointAgreeProb T (pointOfLineTable S) ≤
      1 - subspaceContainmentAgreeProb T S := by
  classical
  have : Fintype F := Fintype.ofFinite _
  have : FiniteDimensional F V := Module.Finite.of_finite
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  have hNk_pos : 0 < Fintype.card (GrassmannVertex F V k) :=
    Fintype.card_pos_iff.mpr (nonempty_grassmannVertex_of_le hkn)
  let _ : Fintype (SubspaceFlag F V k 1) := Fintype.ofFinite _
  -- Helper: for a fixed `L`, every `1`-subspace `U ≤ L` contains `q - 1` nonzero vectors,
  -- and `T L` agrees with `S U` on `U` iff `T L v = pointOfLineTable S v` for any `v ∈ U \ {0}`.
  have hpt_iff (L : GrassmannVertex F V k) (U : GrassmannVertex F V 1)
      (hUL : U.subspace ≤ L.subspace) {v : V} (hvU : v ∈ U.subspace) (hv0 : v ≠ 0) :
      containmentRel hUL (T L) (S U) ↔ T L ⟨v, hUL hvU⟩ = pointOfLineTable S v := by
    have hUeq : Submodule.span F {v} = U.subspace := by
      apply Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
      rw [finrank_span_singleton hv0, U.finrank_eq]
    have hUvert :
        (⟨Submodule.span F {v}, finrank_span_singleton hv0⟩ : GrassmannVertex F V 1) = U :=
      GrassmannVertex.ext hUeq
    have hpoint_val : pointOfLineTable S v = S U ⟨v, hvU⟩ := by
      simp only [pointOfLineTable, hv0, ↓reduceDIte]
      cases hUvert
      rfl
    rw [hpoint_val]
    constructor
    · intro hrel
      exact congrArg (fun f : U.subspace →ₗ[F] F => f ⟨v, hvU⟩) hrel
    · intro hval
      ext x
      have hx : x.1 ∈ Submodule.span F {v} := hUeq.symm ▸ x.2
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, hcx⟩
      have hx_eq : x = c • (⟨v, hvU⟩ : U.subspace) := Subtype.ext hcx.symm
      have hinc_eq : (⟨x.1, hUL x.2⟩ : L.subspace) = c • (⟨v, hUL hvU⟩ : L.subspace) :=
        Subtype.ext hcx.symm
      rw [linearRestrict_apply, hinc_eq, hx_eq, map_smul, map_smul, hval]
  -- Count disagreements on each `k`-subspace `L`.
  have hL_card_lines (L : GrassmannVertex F V k) :
      Fintype.card {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace} = qNat q k := by
    let e : {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace} ≃
        GrassmannVertex F L.subspace 1 :=
      { toFun := fun ⟨U, hUL⟩ =>
          ⟨U.subspace.comap L.subspace.subtype, by
            have hmap :
                (U.subspace.comap L.subspace.subtype).map L.subspace.subtype = U.subspace := by
              rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hUL]
            have hsub := Submodule.finrank_map_subtype_eq L.subspace
              (U.subspace.comap L.subspace.subtype)
            rw [hmap, U.finrank_eq] at hsub
            exact hsub.symm⟩
        invFun := fun W =>
          ⟨⟨W.subspace.map L.subspace.subtype, by
              rw [Submodule.finrank_map_subtype_eq, W.finrank_eq]⟩,
           by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
        left_inv := fun ⟨U, hUL⟩ => by
          apply Subtype.ext
          apply GrassmannVertex.ext
          change (U.subspace.comap L.subspace.subtype).map L.subspace.subtype = U.subspace
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hUL]
        right_inv := fun W => by
          apply GrassmannVertex.ext
          exact Submodule.comap_map_eq_of_injective L.subspace.injective_subtype _ }
    rw [Fintype.card_congr e, card_grassmannVertex_one, L.finrank_eq]
  have hL_dis (L : GrassmannVertex F V k) :
      (letI : Fintype L.subspace := Fintype.ofFinite _;
       ∑ v : L.subspace, if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
        ((q - 1 : ℕ) : ℝ) *
          ∑ U : {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace},
            if containmentRel U.2 (T L) (S U.1) then (0 : ℝ) else 1 := by
    let _ : Fintype L.subspace := Fintype.ofFinite _
    -- Map each nonzero `v : L.subspace` to its line `span F {v.1} ≤ L.subspace`.
    have hzero : (if T L 0 = pointOfLineTable S (0 : L.subspace).1 then (0 : ℝ) else 1) = 0 := by
      simp only [ZeroMemClass.coe_zero, pointOfLineTable, map_zero, ↓reduceDIte, ↓reduceIte]
    have hsplit :
        ∑ v : L.subspace, (if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
          ∑ v ∈ Finset.univ.filter (fun v : L.subspace => v.1 ≠ 0),
            (if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
      have hv' : v = 0 := Subtype.ext hv
      rw [hv']
      exact hzero
    rw [hsplit]
    let toLine : L.subspace → Option {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace} :=
      fun v => if hv : v.1 = 0 then none
        else some ⟨⟨Submodule.span F {v.1}, finrank_span_singleton hv⟩,
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)⟩
    let lineOf (v : {v : L.subspace // v.1 ≠ 0}) :
        {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace} :=
      ⟨⟨Submodule.span F {v.1.1}, finrank_span_singleton v.2⟩,
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.1.2)⟩
    have hsub_sum :
        ∑ v ∈ Finset.univ.filter (fun v : L.subspace => v.1 ≠ 0),
          (if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
        ∑ v : {v : L.subspace // v.1 ≠ 0},
          (if T L v.1 = pointOfLineTable S v.1.1 then (0 : ℝ) else 1) := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub_sum, ← Finset.sum_fiberwise_of_maps_to (g := lineOf)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hval (v : {v : L.subspace // v.1 ≠ 0}) (hv : lineOf v = U) :
        (if T L v.1 = pointOfLineTable S v.1.1 then (0 : ℝ) else 1) =
          (if containmentRel U.2 (T L) (S U.1) then (0 : ℝ) else 1) := by
      have hvU : v.1.1 ∈ U.1.subspace := by
        have hsubEq : Submodule.span F {v.1.1} = U.1.subspace :=
          congrArg (fun x => x.1.subspace) hv
        rw [← hsubEq]
        exact Submodule.mem_span_singleton_self v.1.1
      have hiff := hpt_iff L U.1 U.2 hvU v.2
      simp only [hiff]
    have hcongr :
        ∑ v ∈ Finset.univ.filter (fun v : {v : L.subspace // v.1 ≠ 0} => lineOf v = U),
          (if T L v.1 = pointOfLineTable S v.1.1 then (0 : ℝ) else 1) =
        ∑ _v ∈ Finset.univ.filter (fun v : {v : L.subspace // v.1 ≠ 0} => lineOf v = U),
          (if containmentRel U.2 (T L) (S U.1) then (0 : ℝ) else 1) :=
      Finset.sum_congr rfl fun v hv => hval v (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- The fiber `{v : L \ {0} | span{v} = U}` has cardinality `q - 1` (the nonzero vectors of `U`).
    have hfib_card :
        #{v : {v : L.subspace // v.1 ≠ 0} | lineOf v = U} = q - 1 := by
      let _ : Fintype U.1.subspace := Fintype.ofFinite _
      have hU_card : Fintype.card U.1.subspace = q := by
        rw [← Nat.card_eq_fintype_card, U.1.card_subspace, pow_one]
      have hbij :
          #{v : {v : L.subspace // v.1 ≠ 0} | lineOf v = U} =
            Fintype.card {u : U.1.subspace // u ≠ 0} := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨v, hv0⟩, hvU⟩ =>
              ⟨⟨v.1, by
                have hsubEq : Submodule.span F {v.1} = U.1.subspace :=
                  congrArg (fun x => x.1.subspace) hvU
                rw [← hsubEq]
                exact Submodule.mem_span_singleton_self v.1⟩,
               fun h0 => hv0 (congrArg Subtype.val h0)⟩
            invFun := fun ⟨u, hu0⟩ =>
              ⟨⟨⟨u.1, U.2 u.2⟩, fun h0 => hu0 (Subtype.ext h0)⟩, by
                apply Subtype.ext
                apply GrassmannVertex.ext
                apply Submodule.eq_of_le_of_finrank_eq
                  (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.2))
                rw [finrank_span_singleton (fun h0 => hu0 (Subtype.ext h0)), U.1.finrank_eq]⟩
            left_inv := fun ⟨⟨v, _⟩, _⟩ => by ext; rfl
            right_inv := fun ⟨u, _⟩ => by ext; rfl }
      rw [hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hU_card]
    exact_mod_cast hfib_card
  -- Total number of `(k, 1)` flags is `N_k * qNat q k`.
  let hflag_equiv :
      SubspaceFlag F V k 1 ≃
        Σ L : GrassmannVertex F V k, {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace} :=
    { toFun := fun ⟨⟨L, U⟩, hUL⟩ => ⟨L, ⟨U, hUL⟩⟩
      invFun := fun ⟨L, ⟨U, hUL⟩⟩ => ⟨(L, U), hUL⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hflag_card :
      Fintype.card (SubspaceFlag F V k 1) = Fintype.card (GrassmannVertex F V k) * qNat q k := by
    rw [Fintype.card_congr hflag_equiv, Fintype.card_sigma]
    simp_rw [hL_card_lines, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hflag_pos : 0 < Fintype.card (SubspaceFlag F V k 1) := by
    rw [hflag_card]
    exact Nat.mul_pos hNk_pos (qNat_pos hk1)
  have : Nonempty (SubspaceFlag F V k 1) := Fintype.card_pos_iff.mp hflag_pos
  have : Nonempty (GrassmannVertex F V k) := Fintype.card_pos_iff.mp hNk_pos
  -- Rewrite both sides as disagreement expectations.
  have hlhs :
      1 - subspacePointAgreeProb T (pointOfLineTable S) =
        (((q - 1 : ℕ) : ℝ) *
          ∑ flag : SubspaceFlag F V k 1,
            if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) /
          ((q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k)) := by
    have hcomp :
        1 - subspacePointAgreeProb T (pointOfLineTable S) =
          𝔼 L : GrassmannVertex F V k,
            (letI : Fintype L.subspace := Fintype.ofFinite _;
             𝔼 v : L.subspace, if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) := by
      unfold subspacePointAgreeProb
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
            1 - (letI : Fintype L.subspace := Fintype.ofFinite _;
                 𝔼 v : L.subspace, if T L v = pointOfLineTable S v.1 then (1 : ℝ) else 0) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        have : Nonempty L.subspace := ⟨0⟩
        have hpt (v : L.subspace) :
            (if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
              1 - (if T L v = pointOfLineTable S v.1 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
      simp_rw [hinner, Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hcomp, Fintype.expect_eq_sum_div_card]
    have hinner2 (L : GrassmannVertex F V k) :
        (letI : Fintype L.subspace := Fintype.ofFinite _;
         𝔼 v : L.subspace, if T L v = pointOfLineTable S v.1 then (0 : ℝ) else 1) =
          (((q - 1 : ℕ) : ℝ) *
            ∑ U : {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace},
              if containmentRel U.2 (T L) (S U.1) then (0 : ℝ) else 1) / (q ^ k : ℝ) := by
      let _ : Fintype L.subspace := Fintype.ofFinite _
      rw [Fintype.expect_eq_sum_div_card]
      have hcardL : (Fintype.card L.subspace : ℝ) = (q ^ k : ℝ) := by
        rw [← Nat.card_eq_fintype_card, L.card_subspace]
        push_cast; rfl
      rw [hcardL, hL_dis L]
    simp_rw [hinner2, ← Finset.sum_div, div_div, ← Finset.mul_sum]
    congr 2
    rw [← Fintype.sum_sigma (f := fun p : (Σ L : GrassmannVertex F V k,
        {U : GrassmannVertex F V 1 // U.subspace ≤ L.subspace}) =>
      if containmentRel p.2.2 (T p.1) (S p.2.1) then (0 : ℝ) else 1)]
    exact (Fintype.sum_equiv hflag_equiv
      (fun flag => if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1)
      (fun p => if containmentRel p.2.2 (T p.1) (S p.2.1) then (0 : ℝ) else 1)
      fun ⟨⟨_, _⟩, _⟩ => rfl).symm
  have hrhs :
      1 - subspaceContainmentAgreeProb T S =
        (∑ flag : SubspaceFlag F V k 1,
          if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) /
          (Fintype.card (GrassmannVertex F V k) * qNat q k : ℝ) := by
    have hcomp :
        1 - subspaceContainmentAgreeProb T S =
          𝔼 flag : SubspaceFlag F V k 1,
            if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1 := by
      unfold subspaceContainmentAgreeProb
      have hpt (flag : SubspaceFlag F V k 1) :
          (if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) =
            1 - (if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hcomp, Fintype.expect_eq_sum_div_card, hflag_card]
    push_cast
    rfl
  rw [hlhs, hrhs]
  have hsum_nn :
      0 ≤ ∑ flag : SubspaceFlag F V k 1,
        if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hqnat_mul : ((q - 1 : ℕ) : ℝ) * (qNat q k : ℝ) = (q ^ k : ℝ) - 1 := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have h := congrArg (Nat.cast (R := ℝ)) (mul_qNat_eq_pow_sub_one (q := q) (by omega) k)
    push_cast [h1] at h
    exact h
  have hden1 : (0 : ℝ) < (q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k) := by positivity
  have hden2 : (0 : ℝ) < (Fintype.card (GrassmannVertex F V k) : ℝ) * qNat q k := by
    have : 0 < qNat q k := qNat_pos hk1
    positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hcoeff : ((q - 1 : ℕ) : ℝ) * ((Fintype.card (GrassmannVertex F V k) : ℝ) * qNat q k) ≤
      (q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k) := by
    have hNk_nn : (0 : ℝ) ≤ Fintype.card (GrassmannVertex F V k) := Nat.cast_nonneg _
    have hrewrite :
        ((q - 1 : ℕ) : ℝ) * ((Fintype.card (GrassmannVertex F V k) : ℝ) * qNat q k) =
          (((q - 1 : ℕ) : ℝ) * (qNat q k : ℝ)) * Fintype.card (GrassmannVertex F V k) := by ring
    rw [hrewrite, hqnat_mul]
    nlinarith
  calc (((q - 1 : ℕ) : ℝ) *
          ∑ flag : SubspaceFlag F V k 1,
            if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) *
          ((Fintype.card (GrassmannVertex F V k) : ℝ) * qNat q k)
      = (∑ flag : SubspaceFlag F V k 1,
          if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) *
          (((q - 1 : ℕ) : ℝ) * ((Fintype.card (GrassmannVertex F V k) : ℝ) * qNat q k)) := by ring
    _ ≤ (∑ flag : SubspaceFlag F V k 1,
          if containmentRel flag.2 (T flag.1.1) (S flag.1.2) then (0 : ℝ) else 1) *
          ((q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k)) :=
        mul_le_mul_of_nonneg_left hcoeff hsum_nn

/-- **Subspace-vs-Line (`q^(k - 1)`-to-`1`) Containment Soundness** (including the `4`-to-`1`
projection case `|F| = 2, k = 3`): if `2 ≤ k ≤ finrank F V` and
`1 - ε ≤ subspaceContainmentAgreeProb T S` with `ε < 1 / 48`, then there exists a global linear
functional `g : V →ₗ[F] F` agreeing identically with `T` on at least `1 - 26 * ε` of all
`k`-subspaces. -/
theorem exists_globalLinear_of_subspaceLineContainment [Finite F] [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Module.finrank F V)
    (T : SubspaceAssignment F V k) (S : SubspaceAssignment F V 1) {ε : ℝ}
    (hagree : 1 - ε ≤ subspaceContainmentAgreeProb T S) (hε : ε < 1 / 48) :
    ∃ g : V →ₗ[F] F,
      1 - 26 * ε ≤
        open scoped Classical in
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (1 : ℝ) else 0) := by
  classical
  have : Fintype V := Fintype.ofFinite _
  have hsp := one_sub_subspacePointAgreeProb_pointOfLineTable_le (by omega) hkn T S
  have hagree' : 1 - ε ≤ subspacePointAgreeProb T (pointOfLineTable S) := by linarith
  obtain ⟨g, _, hgT⟩ := exists_globalLinear_of_subspacePointAgreeProb_universal
    hk2 hkn T (pointOfLineTable S) hagree' hε
  refine ⟨g, ?_⟩
  convert hgT

end SubspacePointSoundness

/-! ### Grassmann edge (`q`-to-`q` / `2`-to-`2`) soundness and zero-error rigidity -/

section GrassmannSoundness

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The plurality point table extracted from a `k`-subspace assignment `T`: assigns `0` to `0`, and
for each nonzero `v` chooses the plurality value of `T L v` over all `k`-subspaces `L ∋ v`. -/
noncomputable def pluralityPoint [Finite F] [Finite V] {k : ℕ}
    (T : SubspaceAssignment F V k) (v : V) : F :=
  open scoped Classical in
  if v = 0 then 0
  else
    letI : Fintype F := Fintype.ofFinite _
    letI : Fintype {L : GrassmannVertex F V k // v ∈ L.subspace} := Fintype.ofFinite _
    plurality (fun L : {L : GrassmannVertex F V k // v ∈ L.subspace} => T L.1 ⟨v, L.2⟩)

/-- **Link-diameter Poincaré bound**: for `2 ≤ k < n`, the subspace-vs-point disagreement of `T`
with its plurality point table `pluralityPoint T` is at most
`min (k - 1) (n - k) * (1 - grassmannAgreementProb T)`. -/
theorem one_sub_subspacePointAgreeProb_plurality_le [Finite F] [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < Module.finrank F V) (T : SubspaceAssignment F V k) :
    1 - subspacePointAgreeProb T (pluralityPoint T) ≤
      ((min (k - 1) (Module.finrank F V - k) : ℕ) : ℝ) * (1 - grassmannAgreementProb T) := by
  classical
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  have : FiniteDimensional F V := Module.Finite.of_finite
  set q := Fintype.card F
  set n := Module.finrank F V
  set D : ℕ := min (k - 1) (n - k)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hNk_pos : 0 < Fintype.card (GrassmannVertex F V k) :=
    Fintype.card_pos_iff.mpr (nonempty_grassmannVertex_of_le (by omega))
  have : Nonempty (GrassmannVertex F V k) := Fintype.card_pos_iff.mp hNk_pos
  have hdeg_pos : 0 < q * qNat q k * qNat q (n - k) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNat_pos (by omega))) (qNat_pos (by omega))
  -- Prove `Nonempty (GrassmannEdge F V k)` via regularity of degree > 0.
  have hEdge_card :
      Nat.card (GrassmannEdge F V k) =
        Fintype.card (GrassmannVertex F V k) * (q * qNat q k * qNat q (n - k)) := by
    let _ : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    let eSig : GrassmannEdge F V k ≃
        Σ L : GrassmannVertex F V k, (grassmannGraph F V k).neighborSet L :=
      { toFun := fun ⟨⟨L₁, L₂⟩, hAdj⟩ => ⟨L₁, ⟨L₂, hAdj⟩⟩
        invFun := fun ⟨L₁, ⟨L₂, hAdj⟩⟩ => ⟨(L₁, L₂), hAdj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eSig, Fintype.card_sigma]
    have hreg := grassmannGraph_isRegularOfDegree (F := F) (V := V) (k := k) (by omega)
    have hdeg (L : GrassmannVertex F V k) :
        Fintype.card ((grassmannGraph F V k).neighborSet L) =
          q * qNat q k * qNat q (n - k) := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact hreg L
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let _ : Fintype (GrassmannEdge F V k) := Fintype.ofFinite _
  have hEdge_pos : 0 < Fintype.card (GrassmannEdge F V k) := by
    rw [← Nat.card_eq_fintype_card, hEdge_card]
    exact Nat.mul_pos hNk_pos hdeg_pos
  have : Nonempty (GrassmannEdge F V k) := Fintype.card_pos_iff.mp hEdge_pos
  -- Step 1: For each nonzero `v`, apply `expect_disagree_plurality_le_diam_mul_edgeDisagree`
  -- on the link graph `grassmannGraph F (V ⧸ span{v}) (k - 1)`.
  let Link (v : {v : V // v ≠ 0}) := {L : GrassmannVertex F V k // v.1 ∈ L.subspace}
  let LinkEdge (v : {v : V // v ≠ 0}) :=
    {e : GrassmannEdge F V k // v.1 ∈ e.1.1.subspace ∧ v.1 ∈ e.1.2.subspace}
  have hlink_bound (v : {v : V // v ≠ 0}) :
      (letI : Fintype (Link v) := Fintype.ofFinite _;
       𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) ≤
      (D : ℝ) *
        (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
         𝔼 e : LinkEdge v,
           if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1) := by
    let U : Submodule F V := Submodule.span F {v.1}
    have hU : Module.finrank F U = 1 := finrank_span_singleton v.2
    let W := V ⧸ U
    have : Finite W := Finite.of_surjective _ U.mkQ_surjective
    have : FiniteDimensional F W := Module.Finite.of_finite
    have hWdim : Module.finrank F W = n - 1 := by
      have h := Submodule.finrank_quotient_add_finrank U
      rw [hU] at h
      change Module.finrank F W + 1 = n at h
      omega
    let iso := grassmannLinkIso U hU (by omega : 1 ≤ k)
    let eMem : Link v ≃ {L : GrassmannVertex F V k // U ≤ L.subspace} :=
      Equiv.subtypeEquivRight fun L => (Submodule.span_le.trans Set.singleton_subset_iff).symm
    let eVert : Link v ≃ GrassmannVertex F W (k - 1) := eMem.trans iso.toEquiv
    have hWvert_ne : Nonempty (GrassmannVertex F W (k - 1)) :=
      nonempty_grassmannVertex_of_le (by omega)
    let _ : Fintype (GrassmannEdge F W (k - 1)) := Fintype.ofFinite _
    have hWedge_ne : Nonempty (GrassmannEdge F W (k - 1)) := by
      have hreg := grassmannGraph_isRegularOfDegree (F := F) (V := W) (k := k - 1) (by omega)
      obtain ⟨w₀⟩ := hWvert_ne
      have hdegW : 0 < (grassmannGraph F W (k - 1)).degree w₀ := by
        rw [hreg w₀, hWdim]
        have hsub : n - 1 - (k - 1) = n - k := by omega
        rw [hsub]
        exact Nat.mul_pos (Nat.mul_pos (by omega) (qNat_pos (by omega))) (qNat_pos (by omega))
      rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_pos_iff] at hdegW
      obtain ⟨⟨w₁, hAdj⟩⟩ := hdegW
      exact ⟨⟨(w₀, w₁), hAdj⟩⟩
    -- Coloring on `GrassmannVertex F W (k - 1)`.
    let c : GrassmannVertex F W (k - 1) → F :=
      fun w => T (eVert.symm w).1 ⟨v.1, (eVert.symm w).2⟩
    have : Finite (W ≃ₗ[F] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hpoinc := expect_disagree_plurality_le_diam_mul_edgeDisagree
      (G := grassmannGraph F W (k - 1)) (H := W ≃ₗ[F] W)
      (act := fun g => grassmannGraphIsoOfLinearEquiv g)
      (hmul := fun g₁ g₂ w => by
        apply GrassmannVertex.ext
        change w.subspace.map (g₁.toLinearMap.comp g₂.toLinearMap) =
          (w.subspace.map g₂.toLinearMap).map g₁.toLinearMap
        rw [Submodule.map_comp])
      (hone := fun w => GrassmannVertex.mapEquiv_refl w)
      (harc := fun _ _ _ _ h1 h2 => grassmannGraph_arcTransitive h1 h2)
      (D := D)
      (hdiam := fun w₁ w₂ => by
        obtain ⟨p, hp⟩ := (grassmannGraph_reachable w₁ w₂).exists_walk_length_eq_dist
        have hle := grassmannGraph_dist_le_min w₁ w₂
        rw [hWdim] at hle
        have hsub : n - 1 - (k - 1) = n - k := by omega
        rw [hsub] at hle
        exact ⟨p, hp.trans_le hle⟩)
      c
    -- Transport expectations back from `GrassmannVertex F W (k - 1)` to `Link v` / `LinkEdge v`.
    let _ : Fintype (Link v) := Fintype.ofFinite _
    let _ : Fintype (LinkEdge v) := Fintype.ofFinite _
    have hcVert (M : Link v) : c (eVert M) = T M.1 ⟨v.1, M.2⟩ := by
      dsimp only [c]
      have h := eVert.symm_apply_apply M
      generalize eVert.symm (eVert M) = M' at h ⊢
      subst h
      rfl
    have hplur :
        (𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) =
          𝔼 w : GrassmannVertex F W (k - 1), if c w = plurality c then (0 : ℝ) else 1 := by
      have hv_ne : v.1 ≠ 0 := v.2
      have hplur_max (a : F) :
          voteFrac (fun L : Link v => T L.1 ⟨v.1, L.2⟩) a ≤
            voteFrac (fun L : Link v => T L.1 ⟨v.1, L.2⟩) (pluralityPoint T v.1) := by
        simp only [pluralityPoint, hv_ne, ↓reduceIte]
        convert voteFrac_le_plurality
          (fun L : {L : GrassmannVertex F V k // v.1 ∈ L.subspace} => T L.1 ⟨v.1, L.2⟩) a
      -- Both pluralities maximize the same vote-fraction distribution (via `eVert`).
      have hvf (a : F) :
          voteFrac (fun L : Link v => T L.1 ⟨v.1, L.2⟩) a = voteFrac c a := by
        simp only [voteFrac, Fintype.expect_eq_sum_div_card, Fintype.card_congr eVert]
        congr 1
        refine Fintype.sum_equiv eVert _ _ fun L => ?_
        simp only [hcVert L]
      have hmax_eq :
          voteFrac (fun L : Link v => T L.1 ⟨v.1, L.2⟩) (pluralityPoint T v.1) =
            voteFrac c (plurality c) := by
        apply le_antisymm
        · rw [hvf]; exact voteFrac_le_plurality c _
        · rw [← hvf]; exact hplur_max _
      have hcomp1 :
          (𝔼 L : Link v,
              if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) =
            1 - voteFrac (fun L : Link v => T L.1 ⟨v.1, L.2⟩) (pluralityPoint T v.1) := by
        have : Nonempty (Link v) := ⟨eVert.symm (Classical.choice hWvert_ne)⟩
        have hpt (L : Link v) :
            (if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) =
            1 - (if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
        rfl
      have hcomp2 :
          (𝔼 w : GrassmannVertex F W (k - 1), if c w = plurality c then (0 : ℝ) else 1) =
            1 - voteFrac c (plurality c) := by
        have hpt (w : GrassmannVertex F W (k - 1)) :
            (if c w = plurality c then (0 : ℝ) else 1) =
              1 - (if c w = plurality c then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
        rfl
      rw [hcomp1, hcomp2, hmax_eq]
    -- Edge bijection `LinkEdge v ≃ GrassmannEdge F W (k - 1)`.
    let eEdge : LinkEdge v ≃ GrassmannEdge F W (k - 1) :=
      { toFun := fun ⟨⟨⟨L₁, L₂⟩, hAdj⟩, ⟨h1, h2⟩⟩ =>
          ⟨(eVert ⟨L₁, h1⟩, eVert ⟨L₂, h2⟩), iso.map_rel_iff.mpr hAdj⟩
        invFun := fun ⟨⟨w₁, w₂⟩, hAdj⟩ =>
          ⟨⟨((eVert.symm w₁).1, (eVert.symm w₂).1), iso.symm.map_rel_iff.mpr hAdj⟩,
           ⟨(eVert.symm w₁).2, (eVert.symm w₂).2⟩⟩
        left_inv := fun ⟨⟨⟨L₁, L₂⟩, _⟩, ⟨h1, h2⟩⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          apply Prod.ext <;> exact congrArg Subtype.val (eVert.symm_apply_apply _)
        right_inv := fun ⟨⟨w₁, w₂⟩, _⟩ => by
          apply Subtype.ext
          apply Prod.ext <;> exact eVert.apply_symm_apply _ }
    have hedge_eq :
        (𝔼 e : LinkEdge v,
          if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1) =
        𝔼 e : GrassmannEdge F W (k - 1), if c e.1.1 = c e.1.2 then (0 : ℝ) else 1 := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_congr eEdge]
      congr 1
      refine Fintype.sum_equiv eEdge _ _ fun e => ?_
      rcases e with ⟨⟨⟨L₁, L₂⟩, hAdj⟩, ⟨h1, h2⟩⟩
      have he1 : (eEdge ⟨⟨(L₁, L₂), hAdj⟩, ⟨h1, h2⟩⟩).1.1 = eVert ⟨L₁, h1⟩ := rfl
      have he2 : (eEdge ⟨⟨(L₁, L₂), hAdj⟩, ⟨h1, h2⟩⟩).1.2 = eVert ⟨L₂, h2⟩ := rfl
      simp only [he1, he2, hcVert]
    rw [hplur, hedge_eq]
    exact hpoinc
  -- Step 2: Uniform fiber sizes across all nonzero `v : {v : V // v ≠ 0}`.
  have hNonzero_pos : 0 < Fintype.card {v : V // v ≠ 0} := by
    have hV : Fintype.card V = q ^ n := Module.card_eq_pow_finrank (K := F)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV]
    have : 1 < q ^ n := one_lt_pow₀ (by omega) (by omega)
    omega
  have : Nonempty {v : V // v ≠ 0} := Fintype.card_pos_iff.mp hNonzero_pos
  have hNonzero_card : Fintype.card {v : V // v ≠ 0} = q ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Module.card_eq_pow_finrank (K := F)]
  -- Constant link vertex count `c₁` and link edge count `e₁` across all `v ≠ 0`.
  obtain ⟨v₀⟩ := ‹Nonempty {v : V // v ≠ 0}›
  have hLink_card_eq (v : {v : V // v ≠ 0}) :
      Nat.card (Link v) = Nat.card (Link v₀) := by
    have hdim (w : {v : V // v ≠ 0}) :
        Nat.card (Link w) =
          Fintype.card (GrassmannVertex F (V ⧸ Submodule.span F {w.1}) (k - 1)) := by
      let U := Submodule.span F {w.1}
      have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
      let eMem : Link w ≃ {L : GrassmannVertex F V k // U ≤ L.subspace} :=
        Equiv.subtypeEquivRight fun L => (Submodule.span_le.trans Set.singleton_subset_iff).symm
      rw [Nat.card_congr eMem,
        card_grassmannVertex_containing U (finrank_span_singleton w.2) (by omega),
        Nat.card_eq_fintype_card]
    rw [hdim v, hdim v₀]
    have : Finite (V ⧸ Submodule.span F {v.1}) :=
      Finite.of_surjective _ (Submodule.span F {v.1}).mkQ_surjective
    have : Finite (V ⧸ Submodule.span F {v₀.1}) :=
      Finite.of_surjective _ (Submodule.span F {v₀.1}).mkQ_surjective
    apply card_grassmannVertex_eq_of_finrank_eq
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span F {v.1})
    have h2 := Submodule.finrank_quotient_add_finrank (Submodule.span F {v₀.1})
    rw [finrank_span_singleton v.2] at h1
    rw [finrank_span_singleton v₀.2] at h2
    omega
  have hLinkEdge_card_eq (v : {v : V // v ≠ 0}) :
      Nat.card (LinkEdge v) = Nat.card (LinkEdge v₀) := by
    have hdim (w : {v : V // v ≠ 0}) :
        Nat.card (LinkEdge w) =
          Nat.card (Link w) * (q * qNat q (k - 1) * qNat q (n - k)) := by
      let U := Submodule.span F {w.1}
      have hU : Module.finrank F U = 1 := finrank_span_singleton w.2
      let W := V ⧸ U
      have : Finite W := Finite.of_surjective _ U.mkQ_surjective
      have : FiniteDimensional F W := Module.Finite.of_finite
      have hWdim : Module.finrank F W = n - 1 := by
        have h := Submodule.finrank_quotient_add_finrank U
        rw [hU] at h
        change Module.finrank F W + 1 = n at h
        omega
      let iso := grassmannLinkIso U hU (by omega : 1 ≤ k)
      let eMem : Link w ≃ {L : GrassmannVertex F V k // U ≤ L.subspace} :=
        Equiv.subtypeEquivRight fun L => (Submodule.span_le.trans Set.singleton_subset_iff).symm
      let eVert : Link w ≃ GrassmannVertex F W (k - 1) := eMem.trans iso.toEquiv
      let eEdge : LinkEdge w ≃ GrassmannEdge F W (k - 1) :=
        { toFun := fun ⟨⟨⟨L₁, L₂⟩, hAdj⟩, ⟨h1, h2⟩⟩ =>
            ⟨(eVert ⟨L₁, h1⟩, eVert ⟨L₂, h2⟩), iso.map_rel_iff.mpr hAdj⟩
          invFun := fun ⟨⟨w₁, w₂⟩, hAdj⟩ =>
            ⟨⟨((eVert.symm w₁).1, (eVert.symm w₂).1), iso.symm.map_rel_iff.mpr hAdj⟩,
             ⟨(eVert.symm w₁).2, (eVert.symm w₂).2⟩⟩
          left_inv := fun ⟨⟨⟨L₁, L₂⟩, _⟩, ⟨h1, h2⟩⟩ => by
            apply Subtype.ext; apply Subtype.ext
            apply Prod.ext <;> exact congrArg Subtype.val (eVert.symm_apply_apply _)
          right_inv := fun ⟨⟨w₁, w₂⟩, _⟩ => by
            apply Subtype.ext
            apply Prod.ext <;> exact eVert.apply_symm_apply _ }
      rw [Nat.card_congr eEdge, Nat.card_congr eVert, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      let eSig : GrassmannEdge F W (k - 1) ≃
          Σ x : GrassmannVertex F W (k - 1), (grassmannGraph F W (k - 1)).neighborSet x :=
        { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
          invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨(x, y), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eSig, Fintype.card_sigma]
      have hreg := grassmannGraph_isRegularOfDegree (F := F) (V := W) (k := k - 1) (by omega)
      have hdeg (x : GrassmannVertex F W (k - 1)) :
          Fintype.card ((grassmannGraph F W (k - 1)).neighborSet x) =
            q * qNat q (k - 1) * qNat q (n - k) := by
        rw [SimpleGraph.card_neighborSet_eq_degree, hreg x, hWdim]
        have hsub : n - 1 - (k - 1) = n - k := by omega
        rw [hsub]
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hdim v, hdim v₀, hLink_card_eq v]
  -- Step 3: Double-count vertex-subspace pairs and vertex-edge pairs across `v ≠ 0`.
  have hLink_card_mul :
      Fintype.card {v : V // v ≠ 0} * Nat.card (Link v₀) =
        Fintype.card (GrassmannVertex F V k) * (q ^ k - 1) := by
    rw [hNonzero_card]
    let eMem : Link v₀ ≃ {L : GrassmannVertex F V k // Submodule.span F {v₀.1} ≤ L.subspace} :=
      Equiv.subtypeEquivRight fun L => (Submodule.span_le.trans Set.singleton_subset_iff).symm
    rw [Nat.card_congr eMem, mul_comm]
    exact card_grassmannVertex_containing_one_mul (by omega) (by omega)
      (Submodule.span F {v₀.1}) (finrank_span_singleton v₀.2)
  have hLinkEdge_card_mul :
      Fintype.card {v : V // v ≠ 0} * Nat.card (LinkEdge v₀) =
        Fintype.card (GrassmannEdge F V k) * (q ^ (k - 1) - 1) := by
    let eDouble : (Σ v : {v : V // v ≠ 0}, LinkEdge v) ≃
        Σ e : GrassmannEdge F V k, {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} :=
      { toFun := fun ⟨⟨v, hv0⟩, ⟨e, ⟨h1, h2⟩⟩⟩ => ⟨e, ⟨⟨v, ⟨h1, h2⟩⟩, hv0⟩⟩
        invFun := fun ⟨e, ⟨⟨v, ⟨h1, h2⟩⟩, hv0⟩⟩ => ⟨⟨v, hv0⟩, ⟨e, ⟨h1, h2⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hL : Nat.card (Σ v : {v : V // v ≠ 0}, LinkEdge v) =
        Fintype.card {v : V // v ≠ 0} * Nat.card (LinkEdge v₀) := by
      let _ (v : {v : V // v ≠ 0}) : Fintype (LinkEdge v) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hterm (v : {v : V // v ≠ 0}) :
          Fintype.card (LinkEdge v) = Nat.card (LinkEdge v₀) := by
        rw [← Nat.card_eq_fintype_card, hLinkEdge_card_eq v]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hR : Nat.card (Σ e : GrassmannEdge F V k,
        {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0}) =
        Fintype.card (GrassmannEdge F V k) * (q ^ (k - 1) - 1) := by
      let _ (e : GrassmannEdge F V k) :
          Fintype {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hterm (e : GrassmannEdge F V k) :
          Fintype.card {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} = q ^ (k - 1) - 1 := by
        let _ : Fintype ↥(e.1.1.subspace ⊓ e.1.2.subspace) := Fintype.ofFinite _
        have hI : Module.finrank F ↥(e.1.1.subspace ⊓ e.1.2.subspace) = k - 1 := by
          have hAdj := e.2
          change Module.finrank F ↥(e.1.1.subspace ⊓ e.1.2.subspace) + 1 = k at hAdj
          omega
        have heq0 :
            {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} ≃
              {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v ≠ 0} :=
          Equiv.subtypeEquivRight fun v => by
            rw [ne_eq, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero]
        rw [Fintype.card_congr heq0, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Module.card_eq_pow_finrank (K := F), hI]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hL, ← hR]
    exact Nat.card_congr eDouble
  -- Compare LHS (`1 - subspacePointAgreeProb`) with the averaged link plurality disagreement.
  have hlhs_le :
      1 - subspacePointAgreeProb T (pluralityPoint T) ≤
        𝔼 v : {v : V // v ≠ 0},
          (letI : Fintype (Link v) := Fintype.ofFinite _;
           𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) := by
    have hcomp :
        1 - subspacePointAgreeProb T (pluralityPoint T) =
          𝔼 L : GrassmannVertex F V k,
            (letI : Fintype L.subspace := Fintype.ofFinite _;
             𝔼 v : L.subspace, if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) := by
      unfold subspacePointAgreeProb
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) =
            1 - (letI : Fintype L.subspace := Fintype.ofFinite _;
                 𝔼 v : L.subspace, if T L v = pluralityPoint T v.1 then (1 : ℝ) else 0) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        have : Nonempty L.subspace := ⟨0⟩
        have hpt (v : L.subspace) :
            (if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) =
              1 - (if T L v = pluralityPoint T v.1 then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
      simp_rw [hinner, Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hcomp]
    -- Double-sum identity: `∑_L ∑_{v ∈ L} err(L, v) = ∑_{v ≠ 0} ∑_{L ∈ Link v} err(L, v)`.
    let S_err : ℝ :=
      ∑ v : {v : V // v ≠ 0},
        (letI : Fintype (Link v) := Fintype.ofFinite _;
         ∑ L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1)
    have hS_nn : 0 ≤ S_err :=
      Finset.sum_nonneg fun v _ => by
        let _ : Fintype (Link v) := Fintype.ofFinite _
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hLHS_eq :
        𝔼 L : GrassmannVertex F V k,
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) =
          S_err / ((q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k)) := by
      rw [Fintype.expect_eq_sum_div_card]
      have hinner (L : GrassmannVertex F V k) :
          (letI : Fintype L.subspace := Fintype.ofFinite _;
           𝔼 v : L.subspace, if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) =
            (letI : Fintype {v : L.subspace // v.1 ≠ 0} := Fintype.ofFinite _;
             ∑ v : {v : L.subspace // v.1 ≠ 0},
               if T L v.1 = pluralityPoint T v.1.1 then (0 : ℝ) else 1) / (q ^ k : ℝ) := by
        let _ : Fintype L.subspace := Fintype.ofFinite _
        let _ : Fintype {v : L.subspace // v.1 ≠ 0} := Fintype.ofFinite _
        rw [Fintype.expect_eq_sum_div_card]
        have hcardL : (Fintype.card L.subspace : ℝ) = (q ^ k : ℝ) := by
          rw [← Nat.card_eq_fintype_card, L.card_subspace]; push_cast; rfl
        rw [hcardL]
        congr 1
        have h0 : (if T L 0 = pluralityPoint T (0 : L.subspace).1 then (0 : ℝ) else 1) = 0 := by
          simp only [ZeroMemClass.coe_zero, pluralityPoint, map_zero, ↓reduceIte]
        have hfilt :
            ∑ v : L.subspace, (if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) =
              ∑ v ∈ Finset.univ.filter (fun v : L.subspace => v.1 ≠ 0),
                (if T L v = pluralityPoint T v.1 then (0 : ℝ) else 1) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
          have hv' : v = 0 := Subtype.ext hv
          rw [hv']
          exact h0
        rw [hfilt]
        exact Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun v _ => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          (fun _ _ => rfl)
      simp_rw [hinner, ← Finset.sum_div, div_div]
      congr 1
      let _ (L : GrassmannVertex F V k) : Fintype {v : L.subspace // v.1 ≠ 0} := Fintype.ofFinite _
      let _ (v : {v : V // v ≠ 0}) : Fintype (Link v) := Fintype.ofFinite _
      let eSwap :
          (Σ L : GrassmannVertex F V k, {v : L.subspace // v.1 ≠ 0}) ≃
            Σ v : {v : V // v ≠ 0}, Link v :=
        { toFun := fun ⟨L, ⟨⟨v, hvL⟩, hv0⟩⟩ => ⟨⟨v, hv0⟩, ⟨L, hvL⟩⟩
          invFun := fun ⟨⟨v, hv0⟩, ⟨L, hvL⟩⟩ => ⟨L, ⟨⟨v, hvL⟩, hv0⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_sigma (f := fun p : (Σ L : GrassmannVertex F V k,
          {v : L.subspace // v.1 ≠ 0}) =>
        if T p.1 p.2.1 = pluralityPoint T p.2.1.1 then (0 : ℝ) else 1)]
      exact (Fintype.sum_equiv eSwap
        (fun p => if T p.1 p.2.1 = pluralityPoint T p.2.1.1 then (0 : ℝ) else 1)
        (fun p => if T p.2.1 ⟨p.1.1, p.2.2⟩ = pluralityPoint T p.1.1 then (0 : ℝ) else 1)
        fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl).trans (Fintype.sum_sigma _)
    have hRHS_eq :
        (𝔼 v : {v : V // v ≠ 0},
          (letI : Fintype (Link v) := Fintype.ofFinite _;
           𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1)) =
          S_err / ((Fintype.card {v : V // v ≠ 0} : ℝ) * Nat.card (Link v₀)) := by
      rw [Fintype.expect_eq_sum_div_card]
      have hinner (v : {v : V // v ≠ 0}) :
          (letI : Fintype (Link v) := Fintype.ofFinite _;
           𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) =
            (letI : Fintype (Link v) := Fintype.ofFinite _;
             ∑ L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) /
              (Nat.card (Link v₀) : ℝ) := by
        let _ : Fintype (Link v) := Fintype.ofFinite _
        rw [Fintype.expect_eq_sum_div_card, ← Nat.card_eq_fintype_card, hLink_card_eq v]
      simp_rw [hinner, ← Finset.sum_div, div_div, mul_comm (Nat.card (Link v₀) : ℝ)]
      rfl
    rw [hLHS_eq, hRHS_eq]
    have hLink_pos : 0 < Nat.card (Link v₀) := by
      have : 0 < Fintype.card (GrassmannVertex F V k) * (q ^ k - 1) := by
        have : 1 < q ^ k := one_lt_pow₀ (by omega) (by omega)
        exact Nat.mul_pos hNk_pos (by omega)
      rw [← hLink_card_mul] at this
      exact Nat.pos_of_mul_pos_left this
    have hden1 : (0 : ℝ) < (q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k) := by positivity
    have hden2 : (0 : ℝ) < (Fintype.card {v : V // v ≠ 0} : ℝ) * Nat.card (Link v₀) := by
      positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hden_le :
        (Fintype.card {v : V // v ≠ 0} : ℝ) * Nat.card (Link v₀) ≤
          (q ^ k : ℝ) * Fintype.card (GrassmannVertex F V k) := by
      have hcast :
          (Fintype.card {v : V // v ≠ 0} : ℝ) * Nat.card (Link v₀) =
            (Fintype.card (GrassmannVertex F V k) : ℝ) * ((q ^ k : ℝ) - 1) := by
        have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
        have h := congrArg (Nat.cast (R := ℝ)) hLink_card_mul
        push_cast [h1] at h
        exact h
      rw [hcast]
      have hNk_nn : (0 : ℝ) ≤ Fintype.card (GrassmannVertex F V k) := Nat.cast_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_left hden_le hS_nn
  -- Compare the averaged link edge disagreement with `1 - grassmannAgreementProb T`.
  have hrhs_le :
      (𝔼 v : {v : V // v ≠ 0},
        (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
         𝔼 e : LinkEdge v,
           if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1)) ≤
        1 - grassmannAgreementProb T := by
    have hcomp :
        1 - grassmannAgreementProb T =
          𝔼 e : GrassmannEdge F V k,
            if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1 := by
      unfold grassmannAgreementProb
      have hpt (e : GrassmannEdge F V k) :
          (if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1) =
            1 - (if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    rw [hcomp, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hinner (v : {v : V // v ≠ 0}) :
        (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
         𝔼 e : LinkEdge v,
           if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1) =
          (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
           ∑ e : LinkEdge v,
             if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1) /
            (Nat.card (LinkEdge v₀) : ℝ) := by
      let _ : Fintype (LinkEdge v) := Fintype.ofFinite _
      rw [Fintype.expect_eq_sum_div_card, ← Nat.card_eq_fintype_card, hLinkEdge_card_eq v]
    simp_rw [hinner, ← Finset.sum_div, div_div, mul_comm (Nat.card (LinkEdge v₀) : ℝ)]
    have hsum_le :
        (∑ v : {v : V // v ≠ 0},
          (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
           ∑ e : LinkEdge v,
             if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1)) ≤
          ((q ^ (k - 1) - 1 : ℕ) : ℝ) *
            ∑ e : GrassmannEdge F V k,
              if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1 := by
      let _ (v : {v : V // v ≠ 0}) : Fintype (LinkEdge v) := Fintype.ofFinite _
      let _ (e : GrassmannEdge F V k) :
          Fintype {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} := Fintype.ofFinite _
      let eDouble : (Σ v : {v : V // v ≠ 0}, LinkEdge v) ≃
          Σ e : GrassmannEdge F V k, {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} :=
        { toFun := fun ⟨⟨v, hv0⟩, ⟨e, ⟨h1, h2⟩⟩⟩ => ⟨e, ⟨⟨v, ⟨h1, h2⟩⟩, hv0⟩⟩
          invFun := fun ⟨e, ⟨⟨v, ⟨h1, h2⟩⟩, hv0⟩⟩ => ⟨⟨v, hv0⟩, ⟨e, ⟨h1, h2⟩⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_sigma (f := fun p : (Σ v : {v : V // v ≠ 0}, LinkEdge v) =>
          if T p.2.1.1.1 ⟨p.1.1, p.2.2.1⟩ = T p.2.1.1.2 ⟨p.1.1, p.2.2.2⟩ then (0 : ℝ) else 1),
        Fintype.sum_equiv eDouble
          (fun p =>
            if T p.2.1.1.1 ⟨p.1.1, p.2.2.1⟩ = T p.2.1.1.2 ⟨p.1.1, p.2.2.2⟩ then (0 : ℝ) else 1)
          (fun p =>
            if T p.1.1.1 ⟨p.2.1.1, p.2.1.2.1⟩ = T p.1.1.2 ⟨p.2.1.1, p.2.1.2.2⟩ then (0 : ℝ) else 1)
          (fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl),
        Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hcard_inf :
          Fintype.card {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} = q ^ (k - 1) - 1 := by
        let _ : Fintype ↥(e.1.1.subspace ⊓ e.1.2.subspace) := Fintype.ofFinite _
        have hI : Module.finrank F ↥(e.1.1.subspace ⊓ e.1.2.subspace) = k - 1 := by
          have hAdj := e.2
          change Module.finrank F ↥(e.1.1.subspace ⊓ e.1.2.subspace) + 1 = k at hAdj
          omega
        have heq0 :
            {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0} ≃
              {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v ≠ 0} :=
          Equiv.subtypeEquivRight fun v => by
            rw [ne_eq, ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero]
        rw [Fintype.card_congr heq0, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Module.card_eq_pow_finrank (K := F), hI]
      calc ∑ v : {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0},
              (if T e.1.1 ⟨v.1.1, v.1.2.1⟩ = T e.1.2 ⟨v.1.1, v.1.2.2⟩ then (0 : ℝ) else 1)
          ≤ ∑ _v : {v : ↥(e.1.1.subspace ⊓ e.1.2.subspace) // v.1 ≠ 0},
              (if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hrel : grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2)
            · have hvEq : T e.1.1 ⟨v.1.1, v.1.2.1⟩ = T e.1.2 ⟨v.1.1, v.1.2.2⟩ :=
                congrArg (fun f : ↥(e.1.1.subspace ⊓ e.1.2.subspace) →ₗ[F] F => f v.1) hrel
              simp [hrel, hvEq]
            · simp only [hrel, ↓reduceIte]
              split_ifs <;> norm_num
        _ = ((q ^ (k - 1) - 1 : ℕ) : ℝ) *
              (if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_inf]
    have hcard_mulR :
        (Fintype.card {v : V // v ≠ 0} : ℝ) * (Nat.card (LinkEdge v₀) : ℝ) =
          (Fintype.card (GrassmannEdge F V k) : ℝ) * ((q ^ (k - 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hLinkEdge_card_mul
    have hqkm1_pos : (0 : ℝ) < ((q ^ (k - 1) - 1 : ℕ) : ℝ) := by
      have : 1 < q ^ (k - 1) := one_lt_pow₀ (by omega) (by omega)
      exact_mod_cast (show 0 < q ^ (k - 1) - 1 by omega)
    have hEdge_posR : (0 : ℝ) < Fintype.card (GrassmannEdge F V k) := by
      exact_mod_cast hEdge_pos
    rw [hcard_mulR, div_le_div_iff₀ (mul_pos hEdge_posR hqkm1_pos) hEdge_posR]
    calc (∑ v : {v : V // v ≠ 0},
            (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
             ∑ e : LinkEdge v,
               if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1)) *
            (Fintype.card (GrassmannEdge F V k) : ℝ)
        ≤ (((q ^ (k - 1) - 1 : ℕ) : ℝ) *
            ∑ e : GrassmannEdge F V k,
              if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1) *
            (Fintype.card (GrassmannEdge F V k) : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le hEdge_posR.le
      _ = (∑ e : GrassmannEdge F V k,
            if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (0 : ℝ) else 1) *
            ((Fintype.card (GrassmannEdge F V k) : ℝ) * ((q ^ (k - 1) - 1 : ℕ) : ℝ)) := by ring
  -- Combine Step 1, Step 2, and Step 3.
  calc 1 - subspacePointAgreeProb T (pluralityPoint T)
      ≤ 𝔼 v : {v : V // v ≠ 0},
          (letI : Fintype (Link v) := Fintype.ofFinite _;
           𝔼 L : Link v, if T L.1 ⟨v.1, L.2⟩ = pluralityPoint T v.1 then (0 : ℝ) else 1) :=
        hlhs_le
    _ ≤ 𝔼 v : {v : V // v ≠ 0},
          ((D : ℝ) *
            (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
             𝔼 e : LinkEdge v,
               if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1)) :=
        Finset.expect_le_expect fun v _ => hlink_bound v
    _ = (D : ℝ) *
          𝔼 v : {v : V // v ≠ 0},
            (letI : Fintype (LinkEdge v) := Fintype.ofFinite _;
             𝔼 e : LinkEdge v,
               if T e.1.1.1 ⟨v.1, e.2.1⟩ = T e.1.1.2 ⟨v.1, e.2.2⟩ then (0 : ℝ) else 1) :=
        (Finset.mul_expect ..).symm
    _ ≤ (D : ℝ) * (1 - grassmannAgreementProb T) :=
        mul_le_mul_of_nonneg_left hrhs_le (Nat.cast_nonneg D)

/-- **Grassmann Edge (`q`-to-`q`, including `2`-to-`2` over `F_2`) Agreement Soundness**:
for `2 ≤ k < n`, let `D := min (k - 1) (n - k)` (so `D = 1` when `k = 2`). If
`1 - ε ≤ grassmannAgreementProb T` with `D * ε < 1 / 48`, then there exists a global linear
functional `g : V →ₗ[F] F` agreeing identically with `T` on at least `1 - 26 * D * ε` of all
`k`-dimensional subspaces. -/
theorem exists_globalLinear_of_grassmannAgreementProb [Finite F] [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < Module.finrank F V)
    (T : SubspaceAssignment F V k) {ε : ℝ}
    (hagree : 1 - ε ≤ grassmannAgreementProb T)
    (hε : ((min (k - 1) (Module.finrank F V - k) : ℕ) : ℝ) * ε < 1 / 48) :
    ∃ g : V →ₗ[F] F,
      1 - 26 * ((min (k - 1) (Module.finrank F V - k) : ℕ) : ℝ) * ε ≤
        open scoped Classical in
        𝔼 L : GrassmannVertex F V k, (if T L = globalTable k g L then (1 : ℝ) else 0) := by
  classical
  have : Fintype V := Fintype.ofFinite _
  set D : ℝ := ((min (k - 1) (Module.finrank F V - k) : ℕ) : ℝ)
  have hpoinc := one_sub_subspacePointAgreeProb_plurality_le hk2 hkn T
  have hagree_sp : 1 - D * ε ≤ subspacePointAgreeProb T (pluralityPoint T) := by
    have hD_nn : 0 ≤ D := Nat.cast_nonneg _
    have hmul : D * (1 - grassmannAgreementProb T) ≤ D * ε :=
      mul_le_mul_of_nonneg_left (by linarith) hD_nn
    linarith
  obtain ⟨g, _, hgT⟩ := exists_globalLinear_of_subspacePointAgreeProb_universal
    hk2 (by omega) T (pluralityPoint T) hagree_sp hε
  refine ⟨g, ?_⟩
  have hmul : 1 - 26 * D * ε = 1 - 26 * (D * ε) := by ring
  rw [hmul]
  convert hgT

/-- **Zero-Error Grassmann Rigidity**: for `2 ≤ k < finrank F V`, a `k`-subspace assignment
passes the Grassmann edge agreement test with probability `1` if and only if it is the restriction
table of a unique global linear functional `g : V →ₗ[F] F`. -/
theorem grassmannAgreementProb_eq_one_iff_exists_unique_globalLinear [Finite F] [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < Module.finrank F V)
    (T : SubspaceAssignment F V k) :
    grassmannAgreementProb T = 1 ↔ ∃! g : V →ₗ[F] F, T = globalTable k g := by
  classical
  have : Fintype F := Fintype.ofFinite _
  have : FiniteDimensional F V := Module.Finite.of_finite
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : Nonempty (GrassmannVertex F V k) := nonempty_grassmannVertex_of_le (by omega)
  have hEdge_ne : Nonempty (GrassmannEdge F V k) := by
    obtain ⟨L₀⟩ := ‹Nonempty (GrassmannVertex F V k)›
    have hreg := grassmannGraph_isRegularOfDegree (F := F) (V := V) (k := k) (by omega)
    have hdeg : 0 < (grassmannGraph F V k).degree L₀ := by
      rw [hreg L₀]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (qNat_pos (by omega))) (qNat_pos (by omega))
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_pos_iff] at hdeg
    obtain ⟨⟨L₁, hAdj⟩⟩ := hdeg
    exact ⟨⟨(L₀, L₁), hAdj⟩⟩
  constructor
  · intro h1
    obtain ⟨g, hg⟩ := exists_globalLinear_of_grassmannAgreementProb hk2 hkn T (ε := 0)
      (by linarith) (by norm_num)
    have hT_eq : T = globalTable k g := by
      funext L
      by_contra hne
      have hcard_pos : (0 : ℝ) < Fintype.card (GrassmannVertex F V k) := by
        exact_mod_cast Fintype.card_pos
      have hlt :
          𝔼 M : GrassmannVertex F V k, (if T M = globalTable k g M then (1 : ℝ) else 0) < 1 := by
        rw [Fintype.expect_eq_sum_div_card, div_lt_one hcard_pos]
        have hlt_sum :
            ∑ M : GrassmannVertex F V k, (if T M = globalTable k g M then (1 : ℝ) else 0) <
              ∑ _M : GrassmannVertex F V k, (1 : ℝ) :=
          Finset.sum_lt_sum (fun M _ => by split_ifs <;> norm_num)
            ⟨L, Finset.mem_univ L, by simp [hne]⟩
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hlt_sum
      linarith
    refine ⟨g, hT_eq, fun g' hg' => ?_⟩
    ext v
    obtain ⟨L, hvL⟩ := exists_grassmannVertex_mem (F := F) (V := V) (k := k)
      (by omega) (by omega) v
    have hL : globalTable k g L = globalTable k g' L := congrFun (hT_eq.symm.trans hg') L
    exact (congrArg (fun f : L.subspace →ₗ[F] F => f ⟨v, hvL⟩) hL).symm
  · rintro ⟨g, rfl, _⟩
    exact grassmannAgreementProb_globalTable g

end GrassmannSoundness

/-! ### Concrete non-vacuity and sharpness witnesses over `ZMod 2` -/

section ConcreteWitnesses

/-- Concrete count witness: `grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2` has exactly `7`
vertices. -/
theorem card_grassmann_zmod2_3_2 :
    Fintype.card (GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 2) = 7 := by
  have h := card_grassmannVertex_sub_one (F := ZMod 2) (V := Fin 3 → ZMod 2) (by
    rw [Module.finrank_fin_fun]; omega)
  rw [Module.finrank_fin_fun, ZMod.card] at h
  simpa [qNat, Finset.sum_range_succ] using h

/-- Concrete regularity witness: `grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2` is `6`-regular. -/
theorem regular_grassmann_zmod2_3_2 :
    letI := Classical.decRel (grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2).Adj
    (grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2).IsRegularOfDegree 6 := by
  have h := grassmannGraph_isRegularOfDegree (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2)
    (by rw [Module.finrank_fin_fun]; omega)
  rw [Module.finrank_fin_fun, ZMod.card] at h
  simpa [qNat, Finset.sum_range_succ] using h

/-- Non-vacuity witness for a **2-to-2** Grassmann game over `ZMod 2` on `Fin 3 → ZMod 2`. -/
theorem grassmann_zmod2_3_2_isTwoToTwo :
    ∃ (_h : Nonempty (GrassmannEdge (ZMod 2) (Fin 3 → ZMod 2) 2)),
      (grassmannTwoProverGame (F := ZMod 2) (V := Fin 3 → ZMod 2) 2).IsDToD' 2 2 ∧
      (grassmannTwoProverGame (F := ZMod 2) (V := Fin 3 → ZMod 2) 2).value = 1 := by
  classical
  obtain ⟨L₀⟩ := nonempty_grassmannVertex_of_le (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2)
    (by rw [Module.finrank_fin_fun]; omega)
  have hdeg : (grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2).degree L₀ = 6 :=
    regular_grassmann_zmod2_3_2 L₀
  have hpos : 0 < Fintype.card ((grassmannGraph (ZMod 2) (Fin 3 → ZMod 2) 2).neighborSet L₀) := by
    rw [SimpleGraph.card_neighborSet_eq_degree, hdeg]; omega
  obtain ⟨⟨L₁, hAdj⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hne : Nonempty (GrassmannEdge (ZMod 2) (Fin 3 → ZMod 2) 2) := ⟨⟨(L₀, L₁), hAdj⟩⟩
  refine ⟨hne, ?_, grassmannTwoProverGame_value_eq_one 2⟩
  simpa only [ZMod.card] using grassmannTwoProverGame_isDToD' (F := ZMod 2) (V := Fin 3 → ZMod 2) 2

/-- Non-vacuity witness for a **4-to-1** subspace-containment projection game over `ZMod 2`
(`3`-subspaces vs `1`-subspaces in `Fin 3 → ZMod 2`). -/
theorem containment_zmod2_3_3_1_isFourToOne :
    ∃ (_h : Nonempty (SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 3 1)),
      (subspaceContainmentGame (F := ZMod 2) (V := Fin 3 → ZMod 2) 3 1).IsDToD' 4 1 := by
  let Ltop : GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 3 :=
    ⟨⊤, by rw [finrank_top, Module.finrank_fin_fun]⟩
  obtain ⟨U⟩ := nonempty_grassmannVertex_of_le (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 1)
    (by rw [Module.finrank_fin_fun]; omega)
  have hne : Nonempty (SubspaceFlag (ZMod 2) (Fin 3 → ZMod 2) 3 1) :=
    ⟨⟨(Ltop, U), le_top⟩⟩
  refine ⟨hne, ?_⟩
  have h := subspaceContainmentGame_isDToD' (F := ZMod 2) (V := Fin 3 → ZMod 2) 3 1
  rw [ZMod.card] at h
  norm_num at h
  exact h

/-- **Boundary sharpness counterexample (`k = 1`)**: for `1`-dimensional subspaces of
`Fin 2 → ZMod 2`, any two distinct lines intersect trivially in `⊥`, so there exists a table `T`
with `grassmannAgreementProb T = 1` that does not arise from any global linear functional. This
demonstrates that `2 ≤ k` is strictly necessary for Grassmann rigidity. -/
theorem exists_nonGlobal_grassmannAgreement_eq_one_dim_one :
    ∃ T : SubspaceAssignment (ZMod 2) (Fin 2 → ZMod 2) 1,
      grassmannAgreementProb T = 1 ∧
      ¬ ∃ g : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2, T = globalTable 1 g := by
  classical
  -- On every `1`-dimensional subspace `L` of `Fin 2 → ZMod 2`, choose the unique nonzero functional
  -- (mapping the unique nonzero vector of `L` to `1` and `0` to `0`).
  let T : SubspaceAssignment (ZMod 2) (Fin 2 → ZMod 2) 1 := fun L =>
    (Module.finBasisOfFinrankEq (ZMod 2) L.subspace L.finrank_eq).constr (ZMod 2) (fun _ => 1)
  have hT_nonzero (L : GrassmannVertex (ZMod 2) (Fin 2 → ZMod 2) 1) (v : L.subspace)
      (hv : v ≠ 0) : T L v = 1 := by
    let b := Module.finBasisOfFinrankEq (ZMod 2) L.subspace L.finrank_eq
    have hv_eq : v = b 0 := by
      have hrep := (b.sum_repr v).symm
      rw [Fin.sum_univ_one] at hrep
      have hc : b.repr v 0 ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hrep
        exact hv hrep
      have hc1 : b.repr v 0 = 1 := by
        generalize hc_eq : b.repr v 0 = c at hc ⊢
        fin_cases c
        · exact absurd rfl hc
        · rfl
      rw [hc1, one_smul] at hrep
      exact hrep
    rw [hv_eq]
    simp [T, b]
  refine ⟨T, ?_, ?_⟩
  · let _ : Fintype (GrassmannEdge (ZMod 2) (Fin 2 → ZMod 2) 1) := Fintype.ofFinite _
    have hEdge_ne : Nonempty (GrassmannEdge (ZMod 2) (Fin 2 → ZMod 2) 1) := by
      let e0 : Fin 2 → ZMod 2 := ![1, 0]
      let e1 : Fin 2 → ZMod 2 := ![0, 1]
      have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
      have he1 : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
      let L0 : GrassmannVertex (ZMod 2) (Fin 2 → ZMod 2) 1 :=
        ⟨Submodule.span (ZMod 2) {e0}, finrank_span_singleton he0⟩
      let L1 : GrassmannVertex (ZMod 2) (Fin 2 → ZMod 2) 1 :=
        ⟨Submodule.span (ZMod 2) {e1}, finrank_span_singleton he1⟩
      have hne : L0 ≠ L1 := by
        intro hEq
        have hmem : e0 ∈ L1.subspace := by
          rw [← hEq]
          exact Submodule.mem_span_singleton_self e0
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have h0 := congrFun hc 0
        simp [e0, e1] at h0
      exact ⟨⟨(L0, L1), grassmannGraph_one_adj_iff.mpr hne⟩⟩
    unfold grassmannAgreementProb
    have hrel (e : GrassmannEdge (ZMod 2) (Fin 2 → ZMod 2) 1) :
        grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) := by
      have hdim0 : Module.finrank (ZMod 2) ↥(e.1.1.subspace ⊓ e.1.2.subspace) = 0 := by
        have hAdj := e.2
        change Module.finrank (ZMod 2) ↥(e.1.1.subspace ⊓ e.1.2.subspace) + 1 = 1 at hAdj
        omega
      have hbot : e.1.1.subspace ⊓ e.1.2.subspace = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      ext x
      have hx0 : x.1 = 0 := by
        have hx := x.2
        simpa only [hbot, Submodule.mem_bot] using hx
      have hx_zero : x = 0 := Subtype.ext hx0
      rw [hx_zero, map_zero, map_zero]
    simp [hrel]
  · rintro ⟨g, hg⟩
    let v0 : Fin 2 → ZMod 2 := ![1, 0]
    let v1 : Fin 2 → ZMod 2 := ![0, 1]
    let v2 : Fin 2 → ZMod 2 := ![1, 1]
    have hv0 : v0 ≠ 0 := fun h => by have := congrFun h 0; simp [v0] at this
    have hv1 : v1 ≠ 0 := fun h => by have := congrFun h 1; simp [v1] at this
    have hv2 : v2 ≠ 0 := fun h => by have := congrFun h 0; simp [v2] at this
    have hsum : v0 + v1 = v2 := by ext i; fin_cases i <;> simp [v0, v1, v2]
    have hval (v : Fin 2 → ZMod 2) (hv : v ≠ 0) : g v = 1 := by
      let L : GrassmannVertex (ZMod 2) (Fin 2 → ZMod 2) 1 :=
        ⟨Submodule.span (ZMod 2) {v}, finrank_span_singleton hv⟩
      have hL := congrArg (fun S : SubspaceAssignment (ZMod 2) (Fin 2 → ZMod 2) 1 =>
        S L ⟨v, Submodule.mem_span_singleton_self v⟩) hg
      rw [hT_nonzero L ⟨v, Submodule.mem_span_singleton_self v⟩
        (fun h => hv (congrArg Subtype.val h))] at hL
      exact hL.symm
    have hg0 : g v0 = 1 := hval v0 hv0
    have hg1 : g v1 = 1 := hval v1 hv1
    have hg2 : g v2 = 1 := hval v2 hv2
    have hadd : g v2 = g v0 + g v1 := by rw [← hsum, map_add]
    rw [hg0, hg1, hg2] at hadd
    exact absurd hadd (by decide)

/-- **Rejection witness (`k = 2`)**: on `Fin 3 → ZMod 2`, a `2`-subspace table that is nonzero on
a single plane `L₀` and zero on all other planes fails the Grassmann agreement test with strictly
positive probability (`grassmannAgreementProb T < 1`). -/
theorem exists_grassmannAgreement_lt_one_zmod2_3_2 :
    ∃ T : SubspaceAssignment (ZMod 2) (Fin 3 → ZMod 2) 2,
      grassmannAgreementProb T < 1 := by
  classical
  obtain ⟨L₀⟩ := nonempty_grassmannVertex_of_le (F := ZMod 2) (V := Fin 3 → ZMod 2) (k := 2)
    (by rw [Module.finrank_fin_fun]; omega)
  let f₀ : L₀.subspace →ₗ[ZMod 2] ZMod 2 :=
    (Module.finBasisOfFinrankEq (ZMod 2) L₀.subspace L₀.finrank_eq).constr (ZMod 2) (fun _ => 1)
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    let b := Module.finBasisOfFinrankEq (ZMod 2) L₀.subspace L₀.finrank_eq
    have hval := congrArg (fun f : L₀.subspace →ₗ[ZMod 2] ZMod 2 => f (b 0)) h0
    simp [f₀, b] at hval
  let T : SubspaceAssignment (ZMod 2) (Fin 3 → ZMod 2) 2 := fun L =>
    if h : L = L₀ then h ▸ f₀ else 0
  refine ⟨T, ?_⟩
  have hle : grassmannAgreementProb T ≤ 1 := by
    let _ : Fintype (GrassmannEdge (ZMod 2) (Fin 3 → ZMod 2) 2) := Fintype.ofFinite _
    obtain ⟨hEdge_ne, _, _⟩ := grassmann_zmod2_3_2_isTwoToTwo
    unfold grassmannAgreementProb
    calc 𝔼 e : GrassmannEdge (ZMod 2) (Fin 3 → ZMod 2) 2,
            (if grassmannRel e.1.1 e.1.2 (T e.1.1) (T e.1.2) then (1 : ℝ) else 0)
        ≤ 𝔼 _e : GrassmannEdge (ZMod 2) (Fin 3 → ZMod 2) 2, (1 : ℝ) :=
          Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
      _ = 1 := by simp
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [grassmannAgreementProb_eq_one_iff_exists_unique_globalLinear (by omega)
    (by rw [Module.finrank_fin_fun]; omega)] at heq
  obtain ⟨g, hg, _⟩ := heq
  -- Every nonzero vector `x ∈ L₀` spans a line lying in `3` planes, hence in some plane `L₁ ≠ L₀`
  -- where `T L₁ = 0`, forcing `f₀ x = g x = 0` for all `x ∈ L₀` and contradicting `f₀ ≠ 0`.
  apply hf₀_ne
  ext x
  by_cases hx0 : x.1 = 0
  · have hx : x = 0 := Subtype.ext hx0
    simp [hx]
  · let U : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {x.1}
    have hU : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hx0
    have hUle : U ≤ L₀.subspace := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2)
    have hcard_link :
        Fintype.card {L : GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 2 // U ≤ L.subspace} = 3 := by
      have : Finite ((Fin 3 → ZMod 2) ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
      rw [← Nat.card_eq_fintype_card, card_grassmannVertex_containing U hU (by omega),
        Nat.card_eq_fintype_card, card_grassmannVertex_one]
      have hqdim : Module.finrank (ZMod 2) ((Fin 3 → ZMod 2) ⧸ U) = 2 := by
        have h := Submodule.finrank_quotient_add_finrank U
        rw [hU, Module.finrank_fin_fun] at h
        omega
      rw [hqdim, ZMod.card]
      simp [qNat, Finset.sum_range_succ]
    have hne_exists :
        ∃ L₁ : GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 2, U ≤ L₁.subspace ∧ L₁ ≠ L₀ := by
      by_contra hall
      push Not at hall
      have hle1 :
          Fintype.card {L : GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 2 // U ≤ L.subspace} ≤ 1 := by
        have : Subsingleton {L : GrassmannVertex (ZMod 2) (Fin 3 → ZMod 2) 2 // U ≤ L.subspace} :=
          ⟨fun a b => Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    obtain ⟨L₁, hUL₁, hL₁ne⟩ := hne_exists
    have hxL₁ : x.1 ∈ L₁.subspace := hUL₁ (Submodule.mem_span_singleton_self x.1)
    have hTL₀ : T L₀ x = g x.1 :=
      congrArg (fun S : SubspaceAssignment (ZMod 2) (Fin 3 → ZMod 2) 2 => S L₀ x) hg
    have hTL₁ : T L₁ ⟨x.1, hxL₁⟩ = g x.1 :=
      congrArg (fun S : SubspaceAssignment (ZMod 2) (Fin 3 → ZMod 2) 2 => S L₁ ⟨x.1, hxL₁⟩) hg
    have h0_L₁ : T L₁ ⟨x.1, hxL₁⟩ = 0 := by simp [T, hL₁ne]
    have hf₀_x : T L₀ x = f₀ x := by simp [T]
    rw [← hf₀_x, hTL₀, ← hTL₁, h0_L₁]
    rfl

end ConcreteWitnesses

end Cslib.PCP
