module

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Robust Linear Sylvester–Gallai and Locally Correctable Code Configurations

Defines robust linear Sylvester–Gallai (`δ`-SG) vector configurations and `δ`-locally correctable
code (`δ`-LCC) vector configurations over an arbitrary field `K`, and proves monotonicity,
small-configuration and high-density dimension bounds, structural equivalences, and positive
characteristic sharpness constructions under standard Lean axioms.

Given `δ : ℝ` and a finite subset `F : Finset E` of a `K`-vector space `E`, `F` is a `δ`-linear
Sylvester–Gallai configuration (`CslibFrontier.Combinatorics.IsDeltaLinearSGConfig`) if every
vector in `F` is nonzero, distinct vectors in `F` are pairwise linearly independent over `K`, and
for every `u ∈ F` there exist at least `δ * (F.card - 1)` vectors `v ∈ F \ {u}` such that the
plane spanned by `u` and `v` contains a third vector `w ∈ F \ {u, v}`.

An indexed family `x : Fin m → E` of nonzero vectors is a `δ`-LCC configuration
(`CslibFrontier.Combinatorics.IsDeltaLCCConfig`) if for every index `i : Fin m` and every
punctured set `Γ : Finset (Fin m)` of cardinality at most `δ * m`, there exist indices `j, k ∉ Γ`
whose vectors span `x i`.

## Main definitions

* `CslibFrontier.Combinatorics.IsDeltaLinearSGConfig`: predicate for a finite set `F : Finset E`
  to form a `δ`-linear Sylvester–Gallai configuration over `K`.
* `CslibFrontier.Combinatorics.IsDeltaLCCConfig`: predicate for an indexed family `x : Fin m → E`
  to form a `δ`-locally correctable code configuration over `K`.

## Main results

* `CslibFrontier.Combinatorics.IsDeltaLinearSGConfig.mono`: monotonicity as `δ` decreases.
* `CslibFrontier.Combinatorics.IsDeltaLinearSGConfig.card_ne_two`: no `δ`-linear SG configuration
  with `0 < δ` has cardinality `2`.
* `CslibFrontier.Combinatorics.IsDeltaLinearSGConfig.finrank_span_le_two_of_card_le_three`: any
  `δ`-linear SG configuration of size at most `3` (`0 < δ`) spans a subspace of dimension `≤ 2`.
* `CslibFrontier.Combinatorics.isDeltaLCCConfig_iff_collinear_or_indep`: equivalence between the
  two-generator span formulation and the disjunction into collinear pairs and pairwise independent
  spanning triples.
* `CslibFrontier.Combinatorics.IsDeltaLCCConfig.finrank_span_le_one_of_sub_one_le`: when
  `m - 1 ≤ δ * m`, any `δ`-LCC configuration spans a subspace of dimension at most `1`.
* `CslibFrontier.Combinatorics.exists_isDeltaLinearSGConfig_zmod_three`: over `ZMod 3`, projective
  configurations achieve full dimension `d` for every `d : ℕ` with `δ = 1`.
* `CslibFrontier.Combinatorics.exists_isDeltaLCCConfig_zmod_three`: over `ZMod 3`, nonzero vectors
  form `(1 / 2)`-LCC configurations of exact dimension `d` for every `d : ℕ`.
-/

public section

universe u v

namespace CslibFrontier.Combinatorics

section LinearSG

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]

/-- Predicate for a finite set `F` of vectors in a `K`-module `E` to form a `δ`-linear
Sylvester–Gallai configuration: every vector in `F` is nonzero, distinct vectors in `F` are
pairwise non-collinear over `K`, and for every `u ∈ F` at least `δ * (F.card - 1)` vectors
`v ∈ F \ {u}` span a plane with `u` that contains a third vector `w ∈ F \ {u, v}`. -/
def IsDeltaLinearSGConfig (K : Type u) [Field K] {E : Type v} [AddCommGroup E] [Module K E]
    (δ : ℝ) (F : Finset E) : Prop :=
  (∀ u ∈ F, u ≠ 0) ∧
  (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : K, u ≠ c • v) ∧
  (∀ u ∈ F, ∃ S ⊆ F, u ∉ S ∧ δ * ((F.card : ℝ) - 1) ≤ (S.card : ℝ) ∧
    ∀ v ∈ S, ∃ w ∈ F, w ≠ u ∧ w ≠ v ∧ w ∈ Submodule.span K ({u, v} : Set E))

/-- Explicit characterization of `IsDeltaLinearSGConfig` in terms of its three defining clauses. -/
theorem isDeltaLinearSGConfig_iff {δ : ℝ} {F : Finset E} :
    IsDeltaLinearSGConfig K δ F ↔
      (∀ u ∈ F, u ≠ 0) ∧
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → ∀ c : K, u ≠ c • v) ∧
      (∀ u ∈ F, ∃ S ⊆ F, u ∉ S ∧ δ * ((F.card : ℝ) - 1) ≤ (S.card : ℝ) ∧
        ∀ v ∈ S, ∃ w ∈ F, w ≠ u ∧ w ≠ v ∧ w ∈ Submodule.span K ({u, v} : Set E)) :=
  Iff.rfl

/-- Every vector in a `δ`-linear Sylvester–Gallai configuration is nonzero. -/
theorem IsDeltaLinearSGConfig.ne_zero {δ : ℝ} {F : Finset E}
    (hF : IsDeltaLinearSGConfig K δ F) {u : E} (hu : u ∈ F) : u ≠ 0 :=
  hF.1 u hu

/-- Distinct vectors in a `δ`-linear Sylvester–Gallai configuration are not scalar multiples. -/
theorem IsDeltaLinearSGConfig.ne_smul {δ : ℝ} {F : Finset E}
    (hF : IsDeltaLinearSGConfig K δ F) {u v : E} (hu : u ∈ F) (hv : v ∈ F) (huv : u ≠ v) (c : K) :
    u ≠ c • v :=
  hF.2.1 u hu v hv huv c

/-- Every element `u` of a `δ`-linear Sylvester–Gallai configuration admits a subset `S ⊆ F`
avoiding `u` of size at least `δ * (F.card - 1)` of collinear-triple partners. -/
theorem IsDeltaLinearSGConfig.exists_subset {δ : ℝ} {F : Finset E}
    (hF : IsDeltaLinearSGConfig K δ F) {u : E} (hu : u ∈ F) :
    ∃ S ⊆ F, u ∉ S ∧ δ * ((F.card : ℝ) - 1) ≤ (S.card : ℝ) ∧
      ∀ v ∈ S, ∃ w ∈ F, w ≠ u ∧ w ≠ v ∧ w ∈ Submodule.span K ({u, v} : Set E) :=
  hF.2.2 u hu

/-- The empty configuration is trivially a `δ`-linear Sylvester–Gallai configuration. -/
@[simp]
theorem isDeltaLinearSGConfig_empty (K : Type u) [Field K] {E : Type v} [AddCommGroup E]
    [Module K E] (δ : ℝ) : IsDeltaLinearSGConfig K δ (∅ : Finset E) := by
  refine ⟨by simp, by simp, by simp⟩

/-- Decreasing the density parameter `δ` preserves `IsDeltaLinearSGConfig`. -/
theorem IsDeltaLinearSGConfig.mono {δ₁ δ₂ : ℝ} {F : Finset E}
    (hδ : δ₁ ≤ δ₂) (hF : IsDeltaLinearSGConfig K δ₂ F) :
    IsDeltaLinearSGConfig K δ₁ F := by
  refine ⟨hF.1, hF.2.1, fun u hu ↦ ?_⟩
  rcases hF.exists_subset hu with ⟨S, hSF, huS, hcard, hspan⟩
  have hu_pos : (1 : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨u, hu⟩
  have hsub_nonneg : 0 ≤ (F.card : ℝ) - 1 := by linarith
  refine ⟨S, hSF, huS, ?_, hspan⟩
  exact le_trans (mul_le_mul_of_nonneg_right hδ hsub_nonneg) hcard

/-- For `0 < δ`, no `δ`-linear Sylvester–Gallai configuration has cardinality exactly `2`. -/
theorem IsDeltaLinearSGConfig.card_ne_two {δ : ℝ} {F : Finset E}
    (hδ : 0 < δ) (hF : IsDeltaLinearSGConfig K δ F) : F.card ≠ 2 := by
  classical
  intro hcard2
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨u, hu⟩
  rcases hF.exists_subset hu with ⟨S, hSF, huS, hScard, hspan⟩
  have hSpos_real : (0 : ℝ) < (S.card : ℝ) := by
    rw [hcard2] at hScard
    norm_num at hScard
    linarith
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos_real)
  rcases hSne with ⟨v, hvS⟩
  have hvF : v ∈ F := hSF hvS
  have hvu : v ≠ u := fun h ↦ huS (h ▸ hvS)
  rcases hspan v hvS with ⟨w, hwF, hwu, hwv, -⟩
  have hsub : ({u, v, w} : Finset E) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({u, v, w} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hwv.symm]
    · simp [hvu.symm, hwu.symm]
  have hle := Finset.card_le_card hsub
  omega

/-- Unconditional small-configuration bound: every `δ`-linear Sylvester–Gallai configuration of
size at most `3` with `0 < δ` spans a subspace of dimension at most `2`. -/
theorem IsDeltaLinearSGConfig.finrank_span_le_two_of_card_le_three {δ : ℝ} {F : Finset E}
    (hδ : 0 < δ) (hF : IsDeltaLinearSGConfig K δ F) (hcard : F.card ≤ 3) :
    Module.finrank K (Submodule.span K (F : Set E)) ≤ 2 := by
  classical
  by_cases hle2 : F.card ≤ 2
  · calc
      Module.finrank K (Submodule.span K (F : Set E)) ≤ (F : Set E).toFinset.card :=
        finrank_span_le_card (F : Set E)
      _ = F.card := by simp
      _ ≤ 2 := hle2
  · have hcard3 : F.card = 3 := by omega
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨u, hu⟩
    rcases hF.exists_subset hu with ⟨S, hSF, huS, hScard, hspan⟩
    have hSpos_real : (0 : ℝ) < (S.card : ℝ) := by
      rw [hcard3] at hScard
      norm_num at hScard
      linarith
    rcases Finset.card_pos.mp (by exact_mod_cast hSpos_real) with ⟨v, hvS⟩
    have hvF : v ∈ F := hSF hvS
    have hvu : v ≠ u := fun h ↦ huS (h ▸ hvS)
    rcases hspan v hvS with ⟨w, hwF, hwu, hwv, hw_span⟩
    have hsub : ({u, v, w} : Finset E) ⊆ F := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3 : ({u, v, w} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwv.symm]
      · simp [hvu.symm, hwu.symm]
    have hFeq : ({u, v, w} : Finset E) = F :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hspan_le : Submodule.span K (F : Set E) ≤ Submodule.span K ({u, v} : Set E) := by
      rw [← hFeq]
      refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with hzu | hzv | hzw
      · rw [hzu]
        exact Submodule.subset_span (Set.mem_insert u {v})
      · rw [hzv]
        exact Submodule.subset_span (Set.mem_insert_of_mem u rfl)
      · rw [hzw]
        exact hw_span
    have hfg : Module.Finite K (Submodule.span K ({u, v} : Set E)) :=
      Module.Finite.span_of_finite K (Set.toFinite ({u, v} : Set E))
    calc
      Module.finrank K (Submodule.span K (F : Set E))
          ≤ Module.finrank K (Submodule.span K ({u, v} : Set E)) :=
        Submodule.finrank_mono hspan_le
      _ ≤ ({u, v} : Set E).toFinset.card := finrank_span_le_card ({u, v} : Set E)
      _ ≤ 2 := by
        simp only [Set.toFinset_insert, Set.toFinset_singleton]
        exact Finset.card_insert_le u {v}

end LinearSG

section LCC

variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]

/-- Predicate for an indexed family `x : Fin m → E` of vectors in a `K`-module `E` to form a
`δ`-locally correctable code (`δ`-LCC) configuration: every vector `x i` is nonzero, and for every
index `i : Fin m` and every punctured subset `Γ : Finset (Fin m)` of cardinality at most `δ * m`,
there exist indices `j, k ∉ Γ` whose vectors span `x i`. -/
def IsDeltaLCCConfig (K : Type u) [Field K] {E : Type v} [AddCommGroup E] [Module K E]
    {m : ℕ} (δ : ℝ) (x : Fin m → E) : Prop :=
  (∀ i : Fin m, x i ≠ 0) ∧
  ∀ (i : Fin m) (Γ : Finset (Fin m)), (Γ.card : ℝ) ≤ δ * (m : ℝ) →
    ∃ j ∉ Γ, ∃ k ∉ Γ, x i ∈ Submodule.span K ({x j, x k} : Set E)

/-- Explicit characterization of `IsDeltaLCCConfig`. -/
theorem isDeltaLCCConfig_iff {m : ℕ} {δ : ℝ} {x : Fin m → E} :
    IsDeltaLCCConfig K δ x ↔
      (∀ i : Fin m, x i ≠ 0) ∧
      ∀ (i : Fin m) (Γ : Finset (Fin m)), (Γ.card : ℝ) ≤ δ * (m : ℝ) →
        ∃ j ∉ Γ, ∃ k ∉ Γ, x i ∈ Submodule.span K ({x j, x k} : Set E) :=
  Iff.rfl

/-- Every vector in a `δ`-LCC configuration is nonzero. -/
theorem IsDeltaLCCConfig.ne_zero {m : ℕ} {δ : ℝ} {x : Fin m → E}
    (hx : IsDeltaLCCConfig K δ x) (i : Fin m) : x i ≠ 0 :=
  hx.1 i

/-- For any punctured index set `Γ` of size at most `δ * m`, a `δ`-LCC configuration spans `x i`
from two surviving indices outside `Γ`. -/
theorem IsDeltaLCCConfig.exists_mem_span {m : ℕ} {δ : ℝ} {x : Fin m → E}
    (hx : IsDeltaLCCConfig K δ x) (i : Fin m) {Γ : Finset (Fin m)}
    (hΓ : (Γ.card : ℝ) ≤ δ * (m : ℝ)) :
    ∃ j ∉ Γ, ∃ k ∉ Γ, x i ∈ Submodule.span K ({x j, x k} : Set E) :=
  hx.2 i Γ hΓ

/-- Decreasing the parameter `δ` preserves `IsDeltaLCCConfig`. -/
theorem IsDeltaLCCConfig.mono {m : ℕ} {δ₁ δ₂ : ℝ} {x : Fin m → E}
    (hδ : δ₁ ≤ δ₂) (hx : IsDeltaLCCConfig K δ₂ x) :
    IsDeltaLCCConfig K δ₁ x := by
  refine ⟨hx.1, fun i Γ hΓ ↦ hx.2 i Γ ?_⟩
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact le_trans hΓ (mul_le_mul_of_nonneg_right hδ hm)

/-- Equivalence between the two-generator span condition in `IsDeltaLCCConfig` and the explicit
disjunction into collinearity with one generator or pairwise linear independence of all three
vectors. -/
theorem isDeltaLCCConfig_iff_collinear_or_indep {m : ℕ} {δ : ℝ} {x : Fin m → E} :
    IsDeltaLCCConfig K δ x ↔
      (∀ i : Fin m, x i ≠ 0) ∧
      ∀ (i : Fin m) (Γ : Finset (Fin m)), (Γ.card : ℝ) ≤ δ * (m : ℝ) →
        ∃ j ∉ Γ, ∃ k ∉ Γ,
          x i ∈ Submodule.span K ({x j} : Set E) ∨
          x i ∈ Submodule.span K ({x k} : Set E) ∨
          ((∀ c : K, x i ≠ c • x j) ∧ (∀ c : K, x i ≠ c • x k) ∧ (∀ c : K, x j ≠ c • x k) ∧
            x i ∈ Submodule.span K ({x j, x k} : Set E)) := by
  constructor
  · rintro ⟨hne, hspan⟩
    refine ⟨hne, fun i Γ hΓ ↦ ?_⟩
    rcases hspan i Γ hΓ with ⟨j, hj, k, hk, hmem⟩
    refine ⟨j, hj, k, hk, ?_⟩
    by_cases hij : x i ∈ Submodule.span K ({x j} : Set E)
    · exact Or.inl hij
    by_cases hik : x i ∈ Submodule.span K ({x k} : Set E)
    · exact Or.inr (Or.inl hik)
    refine Or.inr (Or.inr ⟨?_, ?_, ?_, hmem⟩)
    · intro c hc
      exact hij (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton (x j))))
    · intro c hc
      exact hik (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton (x k))))
    · intro c hc
      rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
      apply hik
      rw [← hab, hc, smul_smul, ← add_smul]
      exact Submodule.smul_mem _ (a * c + b) (Submodule.subset_span (Set.mem_singleton (x k)))
  · rintro ⟨hne, hdisj⟩
    refine ⟨hne, fun i Γ hΓ ↦ ?_⟩
    rcases hdisj i Γ hΓ with ⟨j, hj, k, hk, h | h | ⟨-, -, -, h⟩⟩
    · exact ⟨j, hj, k, hk,
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert (x j) _)) h⟩
    · exact ⟨j, hj, k, hk, Submodule.span_mono (Set.subset_insert (x j) {x k}) h⟩
    · exact ⟨j, hj, k, hk, h⟩

/-- Unconditional high-density bound: if `(m : ℝ) - 1 ≤ δ * m`, any `δ`-LCC configuration `x`
spans a subspace of dimension at most `1`. -/
theorem IsDeltaLCCConfig.finrank_span_le_one_of_sub_one_le {m : ℕ} {δ : ℝ} {x : Fin m → E}
    (hx : IsDeltaLCCConfig K δ x) (hδ : (m : ℝ) - 1 ≤ δ * (m : ℝ)) :
    Module.finrank K (Submodule.span K (Set.range x)) ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : Set.range x = ∅ := Set.range_eq_empty x
    rw [hemp, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le 1
  · let i₀ : Fin m := ⟨0, hm⟩
    let Γ : Finset (Fin m) := Finset.univ.erase i₀
    have hΓcard : (Γ.card : ℝ) ≤ δ * (m : ℝ) := by
      have hc : Γ.card = m - 1 := by
        simp [Γ, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) hm)
      rw [hc, hm1]
      exact hδ
    have hsub : Submodule.span K (Set.range x) ≤ Submodule.span K ({x i₀} : Set E) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rcases hx.exists_mem_span i hΓcard with ⟨j, hj, k, hk, hmem⟩
      have hj0 : j = i₀ := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      have hk0 : k = i₀ := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      simpa [hj0, hk0] using hmem
    have hfg : Module.Finite K (Submodule.span K ({x i₀} : Set E)) :=
      Module.Finite.span_of_finite K (Set.finite_singleton (x i₀))
    calc
      Module.finrank K (Submodule.span K (Set.range x))
          ≤ Module.finrank K (Submodule.span K ({x i₀} : Set E)) :=
        Submodule.finrank_mono hsub
      _ ≤ ({x i₀} : Set E).toFinset.card := finrank_span_le_card ({x i₀} : Set E)
      _ = 1 := by simp

end LCC

section PositiveCharacteristicSharpness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private def isMonicZMod3 {d : ℕ} (v : Fin d → ZMod 3) : Prop :=
  ∃ i : Fin d, v i = 1 ∧ ∀ j : Fin d, j < i → v j = 0

private lemma zmod3_eq_one_or_neg_one {a : ZMod 3} (ha : a ≠ 0) : a = 1 ∨ a = -1 := by
  fin_cases a
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isMonicZMod3_ne_zero {d : ℕ} {v : Fin d → ZMod 3} (hv : isMonicZMod3 v) :
    v ≠ 0 := by
  rcases hv with ⟨i, hi, -⟩
  intro h0
  have h1 : (1 : ZMod 3) = 0 := by simpa [h0] using hi.symm
  exact one_ne_zero h1

private lemma isMonicZMod3_or_neg {d : ℕ} {v : Fin d → ZMod 3} (hv : v ≠ 0) :
    isMonicZMod3 v ∨ isMonicZMod3 (-v) := by
  classical
  have hne : (Finset.univ.filter fun j : Fin d ↦ v j ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv
    ext j
    by_contra hj
    have hmem : j ∈ Finset.univ.filter fun k : Fin d ↦ v k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  let i := (Finset.univ.filter fun j : Fin d ↦ v j ≠ 0).min' hne
  have hi_mem := Finset.min'_mem (Finset.univ.filter fun j : Fin d ↦ v j ≠ 0) hne
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hlt : ∀ j : Fin d, j < i → v j = 0 := by
    intro j hj
    by_contra hj0
    have hj_mem : j ∈ Finset.univ.filter fun k : Fin d ↦ v k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    exact not_le_of_gt hj (Finset.min'_le _ j hj_mem)
  rcases zmod3_eq_one_or_neg_one hvi with h1 | hm1
  · exact Or.inl ⟨i, h1, hlt⟩
  · refine Or.inr ⟨i, ?_, fun j hj ↦ by simp [hlt j hj]⟩
    simp [hm1]

private lemma isMonicZMod3_ne_smul {d : ℕ} {u v : Fin d → ZMod 3}
    (hu : isMonicZMod3 u) (hv : isMonicZMod3 v) (huv : u ≠ v) (c : ZMod 3) :
    u ≠ c • v := by
  intro h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact isMonicZMod3_ne_zero hu h
  rcases hu with ⟨iu, hiu1, hiu0⟩
  rcases hv with ⟨iv, hiv1, hiv0⟩
  rcases lt_trichotomy iu iv with hlt | heq | hgt
  · have h1 : (1 : ZMod 3) = 0 := by
      calc
        (1 : ZMod 3) = u iu := hiu1.symm
        _ = c * v iu := by simpa [Pi.smul_apply] using congr_fun h iu
        _ = 0 := by simp [hiv0 iu hlt]
    exact one_ne_zero h1
  · subst heq
    have hc1 : c = 1 := by
      calc
        c = c * 1 := (mul_one c).symm
        _ = c * v iu := by rw [hiv1]
        _ = u iu := by simpa [Pi.smul_apply] using (congr_fun h iu).symm
        _ = 1 := hiu1
    rw [hc1, one_smul] at h
    exact huv h
  · have h1 : (0 : ZMod 3) = c := by
      calc
        (0 : ZMod 3) = u iv := (hiu0 iv hgt).symm
        _ = c * v iv := by simpa [Pi.smul_apply] using congr_fun h iv
        _ = c := by rw [hiv1, mul_one]
    exact hc0 h1.symm

/-- Characteristic-zero sharpness for linear Sylvester–Gallai rank bounds: over `ZMod 3`, for
every `d : ℕ` there exists a `1`-linear Sylvester–Gallai configuration in `Fin d → ZMod 3` whose
span has full dimension `d`. -/
theorem exists_isDeltaLinearSGConfig_zmod_three (d : ℕ) :
    ∃ F : Finset (Fin d → ZMod 3),
      IsDeltaLinearSGConfig (ZMod 3) 1 F ∧
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (F : Set (Fin d → ZMod 3))) = d := by
  classical
  let F : Finset (Fin d → ZMod 3) := Finset.univ.filter isMonicZMod3
  refine ⟨F, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      exact isMonicZMod3_ne_zero (Finset.mem_filter.mp hu).2
    · intro u hu v hv huv c
      exact isMonicZMod3_ne_smul (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv c
    · intro u hu
      refine ⟨F.erase u, Finset.erase_subset u F, Finset.notMem_erase u F, ?_, ?_⟩
      · have hcard : (F.erase u).card = F.card - 1 := Finset.card_erase_of_mem hu
        have hu1 : 1 ≤ F.card := Finset.one_le_card.mpr ⟨u, hu⟩
        have hsub : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
          simpa using (Nat.cast_sub (R := ℝ) hu1)
        rw [one_mul, hcard, hsub]
      · intro v hv
        have hvF : v ∈ F := Finset.mem_of_mem_erase hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have huv_add : u + v ≠ 0 := by
          intro h0
          have heq : u = (-1 : ZMod 3) • v := by
            rw [neg_one_smul, eq_neg_iff_add_eq_zero]
            exact h0
          exact isMonicZMod3_ne_smul (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hvF).2
            hvu.symm (-1) heq
        have hu_mem : u ∈ Submodule.span (ZMod 3) ({u, v} : Set (Fin d → ZMod 3)) :=
          Submodule.subset_span (Set.mem_insert u {v})
        have hv_mem : v ∈ Submodule.span (ZMod 3) ({u, v} : Set (Fin d → ZMod 3)) :=
          Submodule.subset_span (Set.mem_insert_of_mem u rfl)
        rcases isMonicZMod3_or_neg huv_add with hpos | hneg
        · refine ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, ?_, ?_,
            Submodule.add_mem _ hu_mem hv_mem⟩
          · intro h
            exact isMonicZMod3_ne_zero (Finset.mem_filter.mp hvF).2 (by simpa using h)
          · intro h
            exact isMonicZMod3_ne_zero (Finset.mem_filter.mp hu).2 (by simpa using h)
        · refine ⟨-(u + v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, ?_, ?_,
            Submodule.neg_mem _ (Submodule.add_mem _ hu_mem hv_mem)⟩
          · intro h
            apply hvu
            ext i
            have hi := congr_fun h i
            simp only [Pi.neg_apply, Pi.add_apply] at hi
            have htwo : (2 : ZMod 3) = -1 := by decide
            calc
              v i = -(u i + v i) + (u i + 2 * v i) := by ring
              _ = u i + (u i + 2 * v i) := by rw [hi]
              _ = 2 * u i + 2 * v i := by ring
              _ = -1 * (u i + v i) := by rw [htwo]; ring
              _ = -(u i + v i) := by ring
              _ = u i := hi
          · intro h
            apply hvu
            ext i
            have hi := congr_fun h i
            simp only [Pi.neg_apply, Pi.add_apply] at hi
            have hsum : u i + v i = -v i := by
              calc
                u i + v i = -(-(u i + v i)) := (neg_neg _).symm
                _ = -v i := by rw [hi]
            have hm2 : (-2 : ZMod 3) = 1 := by decide
            calc
              v i = 1 * v i := (one_mul _).symm
              _ = (-2 : ZMod 3) * v i := by rw [hm2]
              _ = -v i - v i := by ring
              _ = (u i + v i) - v i := by rw [hsum]
              _ = u i := by ring
  · have htop : Submodule.span (ZMod 3) (F : Set (Fin d → ZMod 3)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      rw [← Finset.univ_sum_single w]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hsingle : Pi.single i (w i) = w i • Pi.single i (1 : ZMod 3) := by
        ext j
        simp [Pi.single_apply]
      rw [hsingle]
      refine Submodule.smul_mem _ (w i) (Submodule.subset_span ?_)
      change Pi.single i (1 : ZMod 3) ∈ F
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Pi.single_eq_same i 1, fun j hj ↦ ?_⟩⟩
      exact Pi.single_eq_of_ne hj.ne 1
    rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Characteristic-zero sharpness for locally correctable code rank bounds: over `ZMod 3`, for
every `d : ℕ` there exists a `(1 / 2)`-LCC configuration in `Fin d → ZMod 3` whose span has full
dimension `d`. -/
theorem exists_isDeltaLCCConfig_zmod_three (d : ℕ) :
    ∃ (m : ℕ) (x : Fin m → (Fin d → ZMod 3)),
      IsDeltaLCCConfig (ZMod 3) (1 / 2) x ∧
        Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range x)) = d := by
  classical
  let S : Finset (Fin d → ZMod 3) := Finset.univ.erase 0
  let e : Fin S.card ≃ {v // v ∈ S} := S.equivFin.symm
  let x : Fin S.card → (Fin d → ZMod 3) := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hx_ne : ∀ i : Fin S.card, x i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (e i).2).1
  refine ⟨S.card, x, ⟨hx_ne, ?_⟩, ?_⟩
  · intro i Γ hΓ
    by_contra! hno
    have hiΓ : i ∈ Γ := by
      by_contra hi
      exact hno i hi i hi (Submodule.subset_span (Set.mem_insert (x i) _))
    let g : {j : Fin S.card // j ∈ Finset.univ \ Γ} → {k : Fin S.card // k ∈ Γ.erase i} :=
      fun ⟨j, hj⟩ ↦ by
        have hj_notΓ : j ∉ Γ := (Finset.mem_sdiff.mp hj).2
        have hji : j ≠ i := fun h ↦ hj_notΓ (h ▸ hiΓ)
        have hsub_ne : x i - x j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hx_inj h.symm)
        let k : Fin S.card := e.symm ⟨x i - x j, Finset.mem_erase.mpr ⟨hsub_ne, Finset.mem_univ _⟩⟩
        have hxk : x k = x i - x j := by simp [x, k]
        have hkΓ : k ∈ Γ := by
          by_contra hk
          apply hno j hj_notΓ k hk
          have hsum : x i = x j + x k := by rw [hxk]; abel
          rw [hsum]
          exact Submodule.add_mem _
            (Submodule.subset_span (Set.mem_insert (x j) _))
            (Submodule.subset_span (Set.mem_insert_of_mem (x j) rfl))
        have hki : k ≠ i := by
          intro h
          have : x i - x j = x i := by simpa [h] using hxk.symm
          exact hx_ne j (sub_eq_self.mp this)
        exact ⟨k, Finset.mem_erase.mpr ⟨hki, hkΓ⟩⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hgeq
      have hk_eq : (g ⟨j₁, hj₁⟩).1 = (g ⟨j₂, hj₂⟩).1 := congr_arg Subtype.val hgeq
      have hsub_eq : x i - x j₁ = x i - x j₂ := by
        have h1 : x (g ⟨j₁, hj₁⟩).1 = x i - x j₁ := by simp [g, x]
        have h2 : x (g ⟨j₂, hj₂⟩).1 = x i - x j₂ := by simp [g, x]
        rw [← h1, ← h2, hk_eq]
      exact Subtype.ext (hx_inj (sub_right_inj.mp hsub_eq))
    have hcard_le := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_coe] at hcard_le
    have hsdiff : (Finset.univ \ Γ).card = S.card - Γ.card := by
      simp [Finset.card_sdiff]
    have herase : (Γ.erase i).card = Γ.card - 1 := Finset.card_erase_of_mem hiΓ
    rw [hsdiff, herase] at hcard_le
    have hΓle : Γ.card ≤ S.card := by
      simpa using Finset.card_le_univ Γ
    have hΓpos : 1 ≤ Γ.card := Finset.one_le_card.mpr ⟨i, hiΓ⟩
    have hnat : S.card + 1 ≤ 2 * Γ.card := by omega
    have hreal : (S.card : ℝ) + 1 ≤ 2 * (Γ.card : ℝ) := by exact_mod_cast hnat
    linarith
  · have hrange : Set.range x = (S : Set (Fin d → ZMod 3)) := by
      ext v
      simp only [Set.mem_range, Finset.mem_coe, x]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hv
        exact ⟨e.symm ⟨v, hv⟩, by simp⟩
    have htop : Submodule.span (ZMod 3) (Set.range x) = ⊤ := by
      rw [hrange, eq_top_iff]
      intro w _
      by_cases hw : w = 0
      · subst hw
        exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
    rw [htop, finrank_top, Module.finrank_fin_fun]

end PositiveCharacteristicSharpness

end CslibFrontier.Combinatorics
