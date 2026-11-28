module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier analysis of affine subspaces over `𝔽₂`

This module develops the Fourier expansion of indicator functions of affine subspaces in `𝔽₂^ι`
and the combinatorics of orthogonal complement coset intersections, extending the subcube Fourier
expansion in `CslibFrontier.Foundations.BooleanAnalysis.Subcube` to arbitrary linear and affine
subspaces over `ZMod 2`.

## Main definitions

* `CslibFrontier.BooleanAnalysis.AffineSubspace.chi`: Fourier characters `χ_α(x) = (-1)^⟨x, α⟩` on
  `ι → ZMod 2`, bridged directly to `Cslib.BitString.chi`.
* `CslibFrontier.BooleanAnalysis.AffineSubspace.submoduleFinset`: the `Finset` of elements of a
  linear subspace of `ι → ZMod 2`.

## Main results

* `CslibFrontier.BooleanAnalysis.AffineSubspace.orthogonal_sup`,
  `CslibFrontier.BooleanAnalysis.AffineSubspace.orthogonal_inf`: lattice duality for orthogonal
  complements over `𝔽₂`.
* `CslibFrontier.BooleanAnalysis.AffineSubspace.indicator_affineSubspace_eq_sum_fourier`:
  Fourier expansion of the indicator of an affine subspace `A = V + v ⊆ 𝔽₂^ι` of codimension `k`.
* `CslibFrontier.BooleanAnalysis.AffineSubspace.fourierCoeff_indicator_affineSubspace`: exact
  Fourier coefficients of `𝟙_{V + v}` in `Cslib.BitString.fourierCoeff`.
* `CslibFrontier.BooleanAnalysis.AffineSubspace.card_orthogonal_inter_translate`: for subspaces
  `W₁, W₂ ⊆ 𝔽₂^ι` with `W₁ ⊓ W₂ = ⊥` and any shift `x`,
  `|W₁^⊥ ∩ (W₂^⊥ + x)| = 2 ^ (|ι| - dim W₁ - dim W₂)`.
-/

public section

namespace CslibFrontier.BooleanAnalysis.AffineSubspace

open Finset Module Cslib.BitString
open scoped BigOperators

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem add_self_zmod2 {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

private theorem add_add_cancel_right_zmod2 {ι : Type*} (x y : ι → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_zmod2, add_zero]

private theorem sub_eq_add_zmod2 {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    rw [hx, hy] <;> decide

private theorem mem_affineSubspace_mk'_zmod2 {ι : Type*} (V : Submodule (ZMod 2) (ι → ZMod 2))
    (v x : ι → ZMod 2) :
    x ∈ AffineSubspace.mk' v V ↔ x + v ∈ V := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2]

section OrthogonalAlgebra

variable {ι : Type*} [Fintype ι]

/-- The support of a vector `α : ι → ZMod 2` as a `Finset ι`. -/
def vecSupport (α : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i => α i = 1

@[simp]
theorem mem_vecSupport {α : ι → ZMod 2} {i : ι} : i ∈ vecSupport α ↔ α i = 1 := by
  simp [vecSupport]

/-- The Fourier character `χ_α(x) = (-1) ^ ⟨x, α⟩` on `ι → ZMod 2`. -/
def chi (α x : ι → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (x ⬝ᵥ α).val

/-- Exact bridge between `chi` on `ι → ZMod 2` and `Cslib.BitString.chi` on `ι → Bool`. -/
theorem chi_eq_bitString_chi (α x : ι → ZMod 2) :
    chi α x = Cslib.BitString.chi ℝ (vecSupport α) ((toZModSpace ι).symm x) := by
  have hsupp : vecSupport α =
      Finset.univ.filter fun i => (toZModSpace ι).symm α i = true := by
    ext i
    simp only [mem_vecSupport, toZModSpace_symm_apply]
    rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, bitEquiv]
  rw [hsupp, Cslib.BitString.chi_eq_signVal_parityOn, ← dotProduct_eq_parityOn]
  have hdot : x ⬝ᵥ α =
      bitEquiv.symm ((toZModSpace ι).symm x ⬝ᵥ (toZModSpace ι).symm α) := by
    have h := toZModSpace_dotProduct ((toZModSpace ι).symm x) ((toZModSpace ι).symm α)
    simpa only [LinearEquiv.apply_symm_apply] using h
  rw [chi, hdot]
  cases ((toZModSpace ι).symm x ⬝ᵥ (toZModSpace ι).symm α)
  · simp [bitEquiv_symm_false, signVal]
  · simp [bitEquiv_symm_true, signVal, show (1 : ZMod 2).val = 1 from rfl]

private theorem chi_comm (α x : ι → ZMod 2) : chi α x = chi x α := by
  simp only [chi, dotProduct_comm]

private theorem chi_add_right (α x y : ι → ZMod 2) : chi α (x + y) = chi α x * chi α y := by
  rw [chi_eq_bitString_chi, map_add, Cslib.BitString.chi_add, ← chi_eq_bitString_chi,
    ← chi_eq_bitString_chi]

private theorem chi_add_left (α β x : ι → ZMod 2) : chi (α + β) x = chi α x * chi β x := by
  rw [chi_comm, chi_add_right, chi_comm α, chi_comm β]

/-- The orthogonal complement `V^⊥` has dimension `|ι| - dim V`. -/
theorem finrank_orthogonal (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    finrank (ZMod 2) (orthogonal V) = Fintype.card ι - finrank (ZMod 2) V := by
  have h := finrank_orthogonal_add_finrank V
  omega

/-- The orthogonal complement of the sum of two subspaces is the intersection of their orthogonal
complements. -/
theorem orthogonal_sup (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthogonal (W₁ ⊔ W₂) = orthogonal W₁ ⊓ orthogonal W₂ := by
  ext y
  simp only [mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro hy
    exact ⟨fun x hx => hy x (Submodule.mem_sup_left hx),
      fun x hx => hy x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hy₁, hy₂⟩ x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_dotProduct, hy₁ x₁ hx₁, hy₂ x₂ hx₂, add_zero]

/-- The orthogonal complement of the intersection of two subspaces is the sum of their orthogonal
complements. -/
theorem orthogonal_inf (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthogonal (W₁ ⊓ W₂) = orthogonal W₁ ⊔ orthogonal W₂ := by
  have h := orthogonal_sup (orthogonal W₁) (orthogonal W₂)
  rw [orthogonal_orthogonal, orthogonal_orthogonal] at h
  have h' := congrArg orthogonal h
  simpa only [orthogonal_orthogonal] using h'.symm

/-- The orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem orthogonal_bot : orthogonal (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊤ := by
  ext y
  simp [mem_orthogonal]

end OrthogonalAlgebra

section SubspaceFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `Finset` of elements of a linear subspace `V ⊆ 𝔽₂^ι`. -/
noncomputable def submoduleFinset (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Finset (ι → ZMod 2) :=
  @Finset.filter _ (fun x => x ∈ V) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_submoduleFinset {V : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ submoduleFinset V ↔ x ∈ V := by
  simp [submoduleFinset]

/-- A linear subspace `V ⊆ 𝔽₂^ι` has cardinality `2 ^ dim V`. -/
theorem card_submoduleFinset (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (submoduleFinset V).card = 2 ^ finrank (ZMod 2) V := by
  classical
  have h1 : (submoduleFinset V).card = Fintype.card V := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext x; simp)
  rw [h1, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod]

/-- The orthogonal complement `V^⊥` has cardinality `2 ^ (|ι| - dim V)`. -/
theorem card_orthogonal (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (submoduleFinset (orthogonal V)).card = 2 ^ (Fintype.card ι - finrank (ZMod 2) V) := by
  rw [card_submoduleFinset, finrank_orthogonal]

/-- Character sum over a linear subspace `U ⊆ 𝔽₂^ι`: equals `|U|` on `U^⊥` and `0` elsewhere. -/
theorem sum_chi_submodule (U : Submodule (ZMod 2) (ι → ZMod 2)) (x : ι → ZMod 2) :
    (∑ α ∈ submoduleFinset U, chi α x) =
      (orthogonal U : Set (ι → ZMod 2)).indicator
        (fun _ => (2 : ℝ) ^ finrank (ZMod 2) U) x := by
  classical
  by_cases hx : x ∈ orthogonal U
  · rw [Set.indicator_of_mem hx]
    have hterm : ∀ α ∈ submoduleFinset U, chi α x = 1 := fun α hα => by
      rw [mem_submoduleFinset] at hα
      have hdot : x ⬝ᵥ α = 0 := by rw [dotProduct_comm]; exact mem_orthogonal.mp hx α hα
      simp [chi, hdot]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, card_submoduleFinset]
    norm_cast
  · rw [Set.indicator_of_notMem hx]
    rw [mem_orthogonal] at hx
    push Not at hx
    obtain ⟨β, hβU, hβdot⟩ := hx
    have hβ1 : β ⬝ᵥ x = 1 := by
      rcases zmod2_eq_zero_or_one (β ⬝ᵥ x) with h | h
      · exact absurd h hβdot
      · exact h
    have hchiβ : chi β x = -1 := by
      rw [chi_comm]
      simp [chi, hβ1, show (1 : ZMod 2).val = 1 from rfl]
    have hshift :
        (∑ α ∈ submoduleFinset U, chi α x) = ∑ α ∈ submoduleFinset U, chi (α + β) x := by
      refine Finset.sum_bij (fun α _ => α + β) ?_ ?_ ?_ ?_
      · intro α hα
        rw [mem_submoduleFinset] at hα ⊢
        exact U.add_mem hα hβU
      · intro α₁ _ α₂ _ h
        have h' := congrArg (· + β) h
        simpa only [add_add_cancel_right_zmod2] using h'
      · intro γ hγ
        rw [mem_submoduleFinset] at hγ
        exact ⟨γ + β, mem_submoduleFinset.mpr (U.add_mem hγ hβU),
          add_add_cancel_right_zmod2 γ β⟩
      · intro α _; rw [add_add_cancel_right_zmod2]
    have hneg :
        (∑ α ∈ submoduleFinset U, chi (α + β) x) = -(∑ α ∈ submoduleFinset U, chi α x) := by
      simp only [chi_add_left, hchiβ, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Fourier expansion of the indicator of an affine subspace `A = V + v ⊆ 𝔽₂^ι` of codimension
`k = |ι| - dim V`: `𝟙_A(x) = ∑_{α ∈ V^⊥} 2^(-k) χ_α(v) χ_α(x)`. -/
theorem indicator_affineSubspace_eq_sum_fourier
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2)
    (k : ℕ) (hk : Fintype.card ι - finrank (ZMod 2) V = k)
    (x : ι → ZMod 2) :
    (AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ)) x =
      ∑ α ∈ submoduleFinset (orthogonal V), ((2 : ℝ) ^ k)⁻¹ * chi α v * chi α x := by
  have hsum :
      (∑ α ∈ submoduleFinset (orthogonal V), ((2 : ℝ) ^ k)⁻¹ * chi α v * chi α x) =
        ((2 : ℝ) ^ k)⁻¹ * ∑ α ∈ submoduleFinset (orthogonal V), chi α (x + v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [chi_add_right]
    ring
  rw [hsum, sum_chi_submodule (orthogonal V) (x + v), orthogonal_orthogonal,
    finrank_orthogonal, hk]
  by_cases hx : x ∈ AffineSubspace.mk' v V
  · have hxv : x + v ∈ V := (mem_affineSubspace_mk'_zmod2 V v x).mp hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxv, inv_mul_cancel₀ (by positivity)]
  · have hxv : x + v ∉ V := fun h => hx ((mem_affineSubspace_mk'_zmod2 V v x).mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxv, mul_zero]

/-- Exact Fourier coefficients of the indicator of an affine subspace `A = V + v ⊆ 𝔽₂^ι` in
`Cslib.BitString.fourierCoeff`. -/
theorem fourierCoeff_indicator_affineSubspace
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2) (S : Finset ι) :
    Cslib.BitString.fourierCoeff
      (fun b : ι → Bool =>
        (AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ))
          (toZModSpace ι b)) S =
      (orthogonal V : Set (ι → ZMod 2)).indicator
        (fun β => ((2 : ℝ) ^ (Fintype.card ι - finrank (ZMod 2) V))⁻¹ * chi β v)
        (fun i => if i ∈ S then 1 else 0) := by
  classical
  let α : ι → ZMod 2 := fun i => if i ∈ S then 1 else 0
  have hsupp_α : vecSupport α = S := by
    ext i; simp [α]
  have hfun : (fun b : ι → Bool =>
      (AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ))
        (toZModSpace ι b)) =
      fun b => ∑ T : Finset ι,
        (orthogonal V : Set (ι → ZMod 2)).indicator
          (fun γ => ((2 : ℝ) ^ (Fintype.card ι - finrank (ZMod 2) V))⁻¹ * chi γ v)
          (fun i => if i ∈ T then 1 else 0) * Cslib.BitString.chi ℝ T b := by
    funext b
    rw [indicator_affineSubspace_eq_sum_fourier V v _ rfl (toZModSpace ι b)]
    let e : (ι → ZMod 2) ≃ Finset ι :=
      { toFun := vecSupport
        invFun := fun T i => if i ∈ T then 1 else 0
        left_inv := fun x => funext fun i => by
          rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
        right_inv := fun T => by ext i; simp }
    have hfilt : submoduleFinset (orthogonal V) =
        Finset.univ.filter (fun β => β ∈ orthogonal V) := by
      ext β; simp
    rw [hfilt, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ fun β => ?_
    have hchi : chi β (toZModSpace ι b) = Cslib.BitString.chi ℝ (e β) b := by
      rw [chi_eq_bitString_chi, LinearEquiv.symm_apply_apply]; rfl
    have hinv : (fun i => if i ∈ e β then (1 : ZMod 2) else 0) = β := e.left_inv β
    rw [hchi, hinv]
    by_cases hβ : β ∈ orthogonal V <;> simp [hβ]
  rw [hfun, Cslib.BitString.fourierCoeff_sum_mul_chi]

/-- Cardinality of the intersection of an orthogonal complement with a translate of another:
if `W₁ ⊓ W₂ = ⊥` in `𝔽₂^ι`, then for every `x`,
`|W₁^⊥ ∩ (W₂^⊥ + x)| = 2 ^ (|ι| - dim W₁ - dim W₂)`. -/
theorem card_orthogonal_inter_translate
    (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) (hdisj : W₁ ⊓ W₂ = ⊥) (x : ι → ZMod 2) :
    (submoduleFinset (orthogonal W₁) ∩
      (submoduleFinset (orthogonal W₂)).image (· + x)).card =
      2 ^ (Fintype.card ι - finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂) := by
  have hsup : orthogonal W₁ ⊔ orthogonal W₂ = ⊤ := by
    rw [← orthogonal_inf, hdisj, orthogonal_bot]
  have hx : x ∈ orthogonal W₁ ⊔ orthogonal W₂ := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, hxuw⟩ := Submodule.mem_sup.mp hx
  have hmem_trans : ∀ y : ι → ZMod 2,
      y ∈ (submoduleFinset (orthogonal W₂)).image (· + x) ↔ y + x ∈ orthogonal W₂ := by
    intro y
    simp only [Finset.mem_image, mem_submoduleFinset]
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa only [add_add_cancel_right_zmod2] using hs
    · intro hy
      exact ⟨y + x, hy, add_add_cancel_right_zmod2 y x⟩
  have hcard_eq :
      (submoduleFinset (orthogonal W₁) ∩
          (submoduleFinset (orthogonal W₂)).image (· + x)).card =
        (submoduleFinset (orthogonal W₁ ⊓ orthogonal W₂)).card := by
    refine Finset.card_bij (fun y _ => y + u) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_inter, mem_submoduleFinset, hmem_trans, Submodule.mem_inf] at hy ⊢
      refine ⟨(orthogonal W₁).add_mem hy.1 hu, ?_⟩
      have hrew : y + u = (y + x) + w := by
        rw [← hxuw]
        calc y + u = y + u + (w + w) := by rw [add_self_zmod2, add_zero]
          _ = y + (u + w) + w := by abel
      rw [hrew]
      exact (orthogonal W₂).add_mem hy.2 hw
    · intro y₁ _ y₂ _ h
      have h' := congrArg (· + u) h
      simpa only [add_add_cancel_right_zmod2] using h'
    · intro z hz
      simp only [mem_submoduleFinset, Submodule.mem_inf] at hz
      refine ⟨z + u, ?_, add_add_cancel_right_zmod2 z u⟩
      simp only [Finset.mem_inter, mem_submoduleFinset, hmem_trans]
      refine ⟨(orthogonal W₁).add_mem hz.1 hu, ?_⟩
      have hrew : z + u + x = z + w := by
        rw [← hxuw]
        calc z + u + (u + w) = z + (u + u) + w := by abel
          _ = z + w := by rw [add_self_zmod2, add_zero]
      rw [hrew]
      exact (orthogonal W₂).add_mem hz.2 hw
  rw [hcard_eq, card_submoduleFinset]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (orthogonal W₁) (orthogonal W₂)
  rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hmod
  have h1 := finrank_orthogonal_add_finrank W₁
  have h2 := finrank_orthogonal_add_finrank W₂
  have hinf_dim : finrank (ZMod 2) ↥(orthogonal W₁ ⊓ orthogonal W₂) =
      Fintype.card ι - finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂ := by omega
  rw [hinf_dim]

end SubspaceFourier

end CslibFrontier.BooleanAnalysis.AffineSubspace
