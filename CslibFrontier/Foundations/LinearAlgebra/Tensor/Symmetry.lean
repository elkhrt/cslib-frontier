module

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Symmetry Groups, Lie Algebras, and Tightness of 3-Way Tensors

This module formalizes the `GL(A) × GL(B) × GL(C)` action on 3-way tensors
`T : Cslib.Tensor K X Y Z`, the kernel `(K*)^2`, the tensor symmetry group
`G_T ⊆ (GL(A) × GL(B) × GL(C)) / (K*)^2`, tensor isomorphism, permutation symmetries of
Kronecker powers (`S_N ↪ G_{T^{⊠ N}}`), the infinitesimal Lie algebra action of
`gl(A) ⊕ gl(B) ⊕ gl(C)`, the tensor Lie algebra `g_T = ker(dΦ_T) / K^2`, and tightness of
tensors and supports.

All results are proved under standard Lean axioms.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.glAction`: left action of `GL X K × GL Y K × GL Z
  K` on `Cslib.Tensor K X Y Z`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsTensorIso`: isomorphism of 3-way tensors under
  `GL X K × GL Y K × GL Z K`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.glActionKernel`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.PGLTriple`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.tensorSymmetryGroup`: the kernel of
  `Φ : GL(A) × GL(B) × GL(C) → GL(A ⊗ B ⊗ C)` and the symmetry group `G_T`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.lieActionLin`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.lieAnnihilator`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.lieScalarKernel`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.tensorLieAlgebra`: the infinitesimal action
  and symmetry Lie algebra `g_T`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsTightSupport`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsTight`: combinatorial support tightness
  and algebraic tightness of tensors.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.glAction_mul`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.glAction_one`: group action laws.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.permSymmetryHom`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.permSymmetryHom_injective`:
  canonical embedding `S_N ↪ G_{T^{⊠ N}}` of the symmetric group into the symmetry group of
  the `N`-th Kronecker power.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.finrank_tensorLieAlgebra_add_two`: `dim g_T + 2 =
  dim lieAnnihilator T`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.lieAnnihilatorGlActionEquiv`: `GL^3`-isomorphic
  tensors have isomorphic
  symmetry Lie algebras.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.isTight_of_support_tight`: any tensor supported on
  a tight support is tight.

-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

open Cslib.Tensor
open scoped Matrix

section GLAction

variable {K X Y Z : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Standard left action of `GL X K × GL Y K × GL Z K` on `Cslib.Tensor K X Y Z`:
`(gA, gB, gC) · T = restrict gAᵀ gBᵀ gC T`, matching `(gA u) ⊗ (gB v) ⊗ (gC w)` on rank-1
tensors. -/
def glAction (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K) (T : Cslib.Tensor K X Y Z) : Cslib.Tensor K X Y Z :=
  restrict (g.1 : Matrix X X K)ᵀ (g.2.1 : Matrix Y Y K)ᵀ (g.2.2 : Matrix Z Z K) T

/-- Coordinate formula for `glAction`. -/
theorem glAction_apply (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K) (T : Cslib.Tensor K X Y Z) (x : X) (y : Y) (z : Z) :
    glAction g T x y z = ∑ x', ∑ y', ∑ z',
      (g.1 : Matrix X X K) x x' * (g.2.1 : Matrix Y Y K) y y' * (g.2.2 : Matrix Z Z K) z z' *
        T x' y' z' := by
  unfold glAction restrict
  rfl

/-- The identity element acts trivially. -/
@[simp]
theorem glAction_one (T : Cslib.Tensor K X Y Z) : glAction 1 T = T := by
  simp only [glAction, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.transpose_one,
    restrict_one]

/-- `glAction` is a left group action. -/
@[simp]
theorem glAction_mul (g₁ g₂ : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K) (T : Cslib.Tensor K X Y Z) :
    glAction (g₁ * g₂) T = glAction g₁ (glAction g₂ T) := by
  simp only [glAction, Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.transpose_mul,
    restrict_restrict]

/-- `glAction` yields a tensor restriction. -/
theorem isRestriction_glAction (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K) (T : Cslib.Tensor K X Y Z) :
    IsRestriction (glAction g T) T :=
  ⟨_, _, _, rfl⟩

/-- Two 3-way tensors on `(X, Y, Z)` are isomorphic if they lie in the same
`GL(X) × GL(Y) × GL(Z)` orbit. -/
def IsTensorIso (T₁ T₂ : Cslib.Tensor K X Y Z) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K, glAction g T₁ = T₂

/-- Characterization of `IsTensorIso`. -/
theorem isTensorIso_iff {T₁ T₂ : Cslib.Tensor K X Y Z} :
    IsTensorIso T₁ T₂ ↔
      ∃ g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
        Matrix.GeneralLinearGroup Z K, glAction g T₁ = T₂ :=
  Iff.rfl

/-- Constructor for `IsTensorIso`. -/
theorem isTensorIso_of_glAction {T₁ T₂ : Cslib.Tensor K X Y Z}
    (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
      Matrix.GeneralLinearGroup Z K) (h : glAction g T₁ = T₂) : IsTensorIso T₁ T₂ :=
  ⟨g, h⟩

/-- Tensor isomorphism is reflexive. -/
@[simp]
theorem IsTensorIso.refl (T : Cslib.Tensor K X Y Z) : IsTensorIso T T :=
  ⟨1, glAction_one T⟩

/-- Tensor isomorphism is symmetric. -/
theorem IsTensorIso.symm {T₁ T₂ : Cslib.Tensor K X Y Z} (h : IsTensorIso T₁ T₂) :
    IsTensorIso T₂ T₁ := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← glAction_mul, inv_mul_cancel, glAction_one]

/-- Tensor isomorphism is transitive. -/
theorem IsTensorIso.trans {T₁ T₂ T₃ : Cslib.Tensor K X Y Z}
    (h₁₂ : IsTensorIso T₁ T₂) (h₂₃ : IsTensorIso T₂ T₃) : IsTensorIso T₁ T₃ := by
  obtain ⟨g₁, rfl⟩ := h₁₂
  obtain ⟨g₂, rfl⟩ := h₂₃
  exact ⟨g₂ * g₁, glAction_mul g₂ g₁ T₁⟩

/-- Tensor isomorphism implies mutual restriction. -/
theorem IsTensorIso.isRestriction {T₁ T₂ : Cslib.Tensor K X Y Z} (h : IsTensorIso T₁ T₂) :
    IsRestriction T₁ T₂ := by
  obtain ⟨g, rfl⟩ := h.symm
  exact isRestriction_glAction g T₂

/-- Tensor isomorphism implies mutual restriction in the reverse direction. -/
theorem IsTensorIso.isRestriction_symm {T₁ T₂ : Cslib.Tensor K X Y Z} (h : IsTensorIso T₁ T₂) :
    IsRestriction T₂ T₁ :=
  h.symm.isRestriction

end GLAction

section GLKernel

/-- The kernel of `Φ : GL(X) × GL(Y) × GL(Z) → GL(X ⊗ Y ⊗ Z)`: triples acting trivially on
every tensor. -/
def glActionKernel (K X Y Z : Type*) [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Subgroup (Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
      Matrix.GeneralLinearGroup Z K) where
  carrier := {g | ∀ T : Cslib.Tensor K X Y Z, glAction g T = T}
  one_mem' := fun T => glAction_one T
  mul_mem' := fun {a b} ha hb T => by rw [glAction_mul, hb T, ha T]
  inv_mem' := fun {a} ha T => by
    have := ha (glAction a⁻¹ T)
    rw [← glAction_mul, mul_inv_cancel, glAction_one] at this
    exact this.symm

/-- `glActionKernel` is normal in `GL(X) × GL(Y) × GL(Z)`. -/
instance glActionKernel_normal {K X Y Z : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] : (glActionKernel K X Y Z).Normal where
  conj_mem g hg h T := by
    change glAction (h * g * h⁻¹) T = T
    rw [glAction_mul, glAction_mul, hg, ← glAction_mul, mul_inv_cancel, glAction_one]

/-- The effective symmetry ambient group `(GL(X) × GL(Y) × GL(Z)) / ker Φ`. -/
abbrev PGLTriple (K X Y Z : Type*) [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :=
  (Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
    Matrix.GeneralLinearGroup Z K) ⧸ glActionKernel K X Y Z

end GLKernel

section PGLAction

variable {K X Y Z : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- The descended action of `PGLTriple` on tensors. -/
def pglAction (g : PGLTriple K X Y Z) (T : Cslib.Tensor K X Y Z) : Cslib.Tensor K X Y Z :=
  Quotient.liftOn' g (fun h => glAction h T) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have h1 := hab T
    have h2 : glAction a (glAction (a⁻¹ * b) T) = glAction a T := congrArg (glAction a) h1
    rw [← glAction_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h2
    exact h2.symm

/-- The symmetry group `G_T` of a tensor `T`: the stabilizer of `T` in `PGLTriple K X Y Z`. -/
def tensorSymmetryGroup (T : Cslib.Tensor K X Y Z) : Subgroup (PGLTriple K X Y Z) where
  carrier := {g | pglAction g T = T}
  one_mem' := glAction_one T
  mul_mem' := fun {a b} ha hb => by
    refine Quotient.inductionOn₂' a b (fun a' b' ha' hb' => ?_) ha hb
    change glAction a' T = T at ha'
    change glAction b' T = T at hb'
    change glAction (a' * b') T = T
    rw [glAction_mul, hb', ha']
  inv_mem' := fun {a} ha => by
    refine Quotient.inductionOn' a (fun a' ha' => ?_) ha
    change glAction a' T = T at ha'
    change glAction a'⁻¹ T = T
    have h1 := congrArg (glAction a'⁻¹) ha'
    rw [← glAction_mul, inv_mul_cancel, glAction_one] at h1
    exact h1.symm

/-- Explicit characterization of `glActionKernel` on nonempty index sets over a domain:
an element belongs to `glActionKernel` iff it is a triple of scalar matrices `(λI, μI, νI)`
with `λ μ ν = 1`. -/
theorem mem_glActionKernel_iff [Nonempty X] [Nonempty Y] [Nonempty Z]
    {g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
      Matrix.GeneralLinearGroup Z K} :
    g ∈ glActionKernel K X Y Z ↔
      ∃ lam μ ν : K, lam * μ * ν = 1 ∧
        (g.1 : Matrix X X K) = lam • 1 ∧
        (g.2.1 : Matrix Y Y K) = μ • 1 ∧
        (g.2.2 : Matrix Z Z K) = ν • 1 := by
  constructor
  · intro hg
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    let z₀ : Z := Classical.arbitrary Z
    -- Evaluating `glAction g` on every basis tensor `e_a ⊗ e_b ⊗ e_c` yields
    -- `gA x a * gB y b * gC z c = δ_{x,a} δ_{y,b} δ_{z,c}`.
    have hbasis : ∀ a x : X, ∀ b y : Y, ∀ c z : Z,
        (g.1 : Matrix X X K) x a * (g.2.1 : Matrix Y Y K) y b * (g.2.2 : Matrix Z Z K) z c =
          if x = a ∧ y = b ∧ z = c then 1 else 0 := by
      intro a x b y c z
      let E : Cslib.Tensor K X Y Z :=
        fun x' y' z' => if x' = a ∧ y' = b ∧ z' = c then 1 else 0
      have hE := congrFun (congrFun (congrFun (hg E) x) y) z
      rw [glAction_apply] at hE
      have hsum : (∑ x', ∑ y', ∑ z',
          (g.1 : Matrix X X K) x x' * (g.2.1 : Matrix Y Y K) y y' *
            (g.2.2 : Matrix Z Z K) z z' * E x' y' z') =
          (g.1 : Matrix X X K) x a * (g.2.1 : Matrix Y Y K) y b *
            (g.2.2 : Matrix Z Z K) z c := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c]
            · simp [E]
            · intro z' _ hne; simp [E, hne]
            · intro h; exact absurd (Finset.mem_univ c) h
          · intro y' _ hne
            refine Finset.sum_eq_zero fun z' _ => ?_
            simp [E, hne]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro x' _ hne
          refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z' _ => ?_
          simp [E, hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsum] at hE
      exact hE
    let lam : K := (g.1 : Matrix X X K) x₀ x₀
    let μ : K := (g.2.1 : Matrix Y Y K) y₀ y₀
    let ν : K := (g.2.2 : Matrix Z Z K) z₀ z₀
    have hprod : lam * μ * ν = 1 := by simpa [lam, μ, ν] using hbasis x₀ x₀ y₀ y₀ z₀ z₀
    have hμν : μ * ν * lam = 1 := by linear_combination hprod
    have hA : (g.1 : Matrix X X K) = lam • 1 := by
      ext x a
      have h1 := hbasis a x y₀ y₀ z₀ z₀
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, true_and] at h1 ⊢
        calc (g.1 : Matrix X X K) x x
            = (g.1 : Matrix X X K) x x * (μ * ν * lam) := by rw [hμν, mul_one]
          _ = ((g.1 : Matrix X X K) x x * μ * ν) * lam := by ring
          _ = 1 * lam := by rw [h1]
          _ = lam := one_mul lam
      · simp only [hxa, ↓reduceIte, false_and] at h1 ⊢
        calc (g.1 : Matrix X X K) x a
            = (g.1 : Matrix X X K) x a * (μ * ν * lam) := by rw [hμν, mul_one]
          _ = ((g.1 : Matrix X X K) x a * μ * ν) * lam := by ring
          _ = 0 * lam := by rw [h1]
          _ = 0 := zero_mul lam
    have hB : (g.2.1 : Matrix Y Y K) = μ • 1 := by
      ext y b
      have h1 := hbasis x₀ x₀ b y z₀ z₀
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hyb : y = b
      · subst hyb
        simp only [↓reduceIte, and_true] at h1 ⊢
        calc (g.2.1 : Matrix Y Y K) y y
            = (g.2.1 : Matrix Y Y K) y y * (lam * μ * ν) := by rw [hprod, mul_one]
          _ = (lam * (g.2.1 : Matrix Y Y K) y y * ν) * μ := by ring
          _ = 1 * μ := by rw [h1]
          _ = μ := one_mul μ
      · simp only [hyb, ↓reduceIte, false_and, and_false] at h1 ⊢
        calc (g.2.1 : Matrix Y Y K) y b
            = (g.2.1 : Matrix Y Y K) y b * (lam * μ * ν) := by rw [hprod, mul_one]
          _ = (lam * (g.2.1 : Matrix Y Y K) y b * ν) * μ := by ring
          _ = 0 * μ := by rw [h1]
          _ = 0 := zero_mul μ
    have hC : (g.2.2 : Matrix Z Z K) = ν • 1 := by
      ext z c
      have h1 := hbasis x₀ x₀ y₀ y₀ c z
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hzc : z = c
      · subst hzc
        simp only [↓reduceIte, and_true] at h1 ⊢
        calc (g.2.2 : Matrix Z Z K) z z
            = (g.2.2 : Matrix Z Z K) z z * (lam * μ * ν) := by rw [hprod, mul_one]
          _ = (lam * μ * (g.2.2 : Matrix Z Z K) z z) * ν := by ring
          _ = 1 * ν := by rw [h1]
          _ = ν := one_mul ν
      · simp only [hzc, ↓reduceIte, and_false] at h1 ⊢
        calc (g.2.2 : Matrix Z Z K) z c
            = (g.2.2 : Matrix Z Z K) z c * (lam * μ * ν) := by rw [hprod, mul_one]
          _ = (lam * μ * (g.2.2 : Matrix Z Z K) z c) * ν := by ring
          _ = 0 * ν := by rw [h1]
          _ = 0 := zero_mul ν
    exact ⟨lam, μ, ν, hprod, hA, hB, hC⟩
  · rintro ⟨lam, μ, ν, hprod, hA, hB, hC⟩ T
    funext x y z
    rw [glAction_apply, hA, hB, hC]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hprod, one_mul]

end PGLAction

section PermMatrix

/-- The permutation matrix on `Fin N → A` induced by `σ : Equiv.Perm (Fin N)` sending
`e_f ↦ e_{f ∘ σ⁻¹}`. -/
private def tensorPermGL {K A : Type*} [CommRing K] [Fintype A] [DecidableEq A] (N : ℕ)
    (σ : Equiv.Perm (Fin N)) : Matrix.GeneralLinearGroup (Fin N → A) K where
  val := Matrix.of fun f g => if f = g ∘ σ.symm then 1 else 0
  inv := Matrix.of fun f g => if f = g ∘ σ then 1 else 0
  val_inv := by
    ext f h
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f ∘ σ)]
    · have h1 : f = (f ∘ σ) ∘ σ.symm := by funext i; simp
      have h2 : (f ∘ σ = h ∘ σ) ↔ f = h :=
        ⟨fun heq => by funext i; simpa using congrFun heq (σ.symm i), fun heq => by rw [heq]⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), one_mul]
      exact if_congr h2 rfl rfl
    · intro g _ hne
      have : f ≠ g ∘ σ.symm := fun heq => hne (by funext i; simpa using (congrFun heq (σ i)).symm)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  inv_val := by
    ext f h
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f ∘ σ.symm)]
    · have h1 : f = (f ∘ σ.symm) ∘ σ := by funext i; simp
      have h2 : (f ∘ σ.symm = h ∘ σ.symm) ↔ f = h :=
        ⟨fun heq => by funext i; simpa using congrFun heq (σ i), fun heq => by rw [heq]⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), one_mul]
      exact if_congr h2 rfl rfl
    · intro g _ hne
      have : f ≠ g ∘ σ := fun heq => hne (by funext i; simpa using (congrFun heq (σ.symm i)).symm)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem tensorPermGL_one {K A : Type*} [CommRing K] [Fintype A] [DecidableEq A] (N : ℕ) :
    tensorPermGL (K := K) (A := A) N 1 = 1 := by
  apply Units.ext
  ext f g
  simp [tensorPermGL, Matrix.one_apply]
  rfl

private theorem tensorPermGL_mul {K A : Type*} [CommRing K] [Fintype A] [DecidableEq A] (N : ℕ)
    (σ τ : Equiv.Perm (Fin N)) :
    tensorPermGL (K := K) (A := A) N (σ * τ) =
      tensorPermGL (K := K) (A := A) N σ * tensorPermGL (K := K) (A := A) N τ := by
  apply Units.ext
  ext f h
  simp only [tensorPermGL, Units.val_mul, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (f ∘ σ)]
  · have h1 : f = (f ∘ σ) ∘ σ.symm := by funext i; simp
    have h2 : (f = h ∘ ⇑(σ * τ).symm) ↔ (f ∘ σ = h ∘ ⇑τ.symm) := by
      have hinv : ∀ i, (σ * τ).symm i = τ.symm (σ.symm i) := fun i => rfl
      constructor
      · intro heq; funext i
        have hi := congrFun heq (σ i)
        simpa only [Function.comp_apply, hinv, Equiv.symm_apply_apply] using hi
      · intro heq; funext i
        have hi := congrFun heq (σ.symm i)
        simpa only [Function.comp_apply, hinv, Equiv.apply_symm_apply] using hi
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), one_mul]
    exact if_congr h2 rfl rfl
  · intro g _ hne
    have : f ≠ g ∘ σ.symm := fun heq => hne (by funext i; simpa using (congrFun heq (σ i)).symm)
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem eq_one_of_tensorPermGL_eq_smul_one {K A : Type*} [CommRing K] [Nontrivial K]
    [Fintype A] [DecidableEq A] [Nontrivial A] (N : ℕ) (σ : Equiv.Perm (Fin N)) (c : K)
    (hc : (tensorPermGL (K := K) (A := A) N σ : Matrix (Fin N → A) (Fin N → A) K) = c • 1) :
    σ = 1 := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  ext i
  by_contra hi
  have hne_i : σ i ≠ i := fun h => hi (congrArg Fin.val h)
  let g : Fin N → A := fun j => if j = i then a₁ else a₀
  let f : Fin N → A := g ∘ σ.symm
  have hfg : f ≠ g := by
    intro heq
    have hval := congrFun heq (σ i)
    simp only [f, g, Function.comp_apply, Equiv.symm_apply_apply, ↓reduceIte, hne_i] at hval
    exact hne.symm hval
  have hentry := congrFun (congrFun hc f) g
  have hLHS : ((tensorPermGL (K := K) (A := A) N σ :
      Matrix (Fin N → A) (Fin N → A) K) f g) = 1 := by
    simp [tensorPermGL, f]
  rw [hLHS] at hentry
  simp only [Matrix.smul_apply, Matrix.one_apply, hfg, ↓reduceIte, smul_zero] at hentry
  exact one_ne_zero hentry

end PermMatrix

section PermSymmetry

variable {K X Y Z : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Coordinate permutation on `(Fin N → A)` acts as `σ · T^{⊠ N} = T^{⊠ N}`:
the canonical homomorphism `S_N →* tensorSymmetryGroup (tpow N T)`. -/
def permSymmetryHom (N : ℕ) (T : Cslib.Tensor K X Y Z) :
    Equiv.Perm (Fin N) →* tensorSymmetryGroup (tpow N T) where
  toFun σ :=
    ⟨QuotientGroup.mk
      (tensorPermGL (K := K) (A := X) N σ,
       tensorPermGL (K := K) (A := Y) N σ,
       tensorPermGL (K := K) (A := Z) N σ),
    by
      change glAction _ (tpow N T) = tpow N T
      funext x y z
      rw [glAction_apply]
      have hsum : (∑ x', ∑ y', ∑ z',
          (if x = x' ∘ ⇑σ.symm then (1 : K) else 0) *
            (if y = y' ∘ ⇑σ.symm then 1 else 0) *
            (if z = z' ∘ ⇑σ.symm then 1 else 0) * tpow N T x' y' z') =
          tpow N T (x ∘ σ) (y ∘ σ) (z ∘ σ) := by
        rw [Finset.sum_eq_single (x ∘ σ)]
        · rw [Finset.sum_eq_single (y ∘ σ)]
          · rw [Finset.sum_eq_single (z ∘ σ)]
            · have hx : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
              have hy : y = (y ∘ σ) ∘ σ.symm := by funext i; simp
              have hz : z = (z ∘ σ) ∘ σ.symm := by funext i; simp
              rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn),
                ite_eq_left_iff.mpr (fun hn => absurd hy hn),
                ite_eq_left_iff.mpr (fun hn => absurd hz hn), mul_one, mul_one, one_mul]
            · intro z' _ hne
              have : z ≠ z' ∘ σ.symm := fun heq =>
                hne (by funext i; simpa using (congrFun heq (σ i)).symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y' _ hne
            have : y ≠ y' ∘ σ.symm := fun heq =>
              hne (by funext i; simpa using (congrFun heq (σ i)).symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne
          have : x ≠ x' ∘ σ.symm := fun heq =>
            hne (by funext i; simpa using (congrFun heq (σ i)).symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (∑ x', ∑ y', ∑ z',
          (if x = x' ∘ ⇑σ.symm then (1 : K) else 0) *
            (if y = y' ∘ ⇑σ.symm then 1 else 0) *
            (if z = z' ∘ ⇑σ.symm then 1 else 0) * tpow N T x' y' z') = tpow N T x y z
      rw [hsum]
      simp only [tpow_apply, Function.comp_apply]
      exact Fintype.prod_equiv σ _ _ fun _ => rfl⟩
  map_one' := by
    apply Subtype.ext
    change QuotientGroup.mk (s := glActionKernel K (Fin N → X) (Fin N → Y) (Fin N → Z)) _ = 1
    rw [tensorPermGL_one, tensorPermGL_one, tensorPermGL_one]
    exact QuotientGroup.mk_one _
  map_mul' σ τ := by
    apply Subtype.ext
    change QuotientGroup.mk _ = QuotientGroup.mk _ * QuotientGroup.mk _
    rw [← QuotientGroup.mk_mul]
    congr 1
    exact Prod.ext (tensorPermGL_mul N σ τ)
      (Prod.ext (tensorPermGL_mul N σ τ) (tensorPermGL_mul N σ τ))

/-- **Proposition (Permutation symmetry of Kronecker powers)**: whenever `X`, `Y`, `Z` are
nonempty, `Nontrivial K`, and at least one factor has cardinality `≥ 2`, the canonical
homomorphism `S_N →* G_{T^{⊠ N}}` is injective. -/
theorem permSymmetryHom_injective [Nontrivial K] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (hdim : Nontrivial X ∨ Nontrivial Y ∨ Nontrivial Z) (N : ℕ) (T : Cslib.Tensor K X Y Z) :
    Function.Injective (permSymmetryHom N T) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmem : (tensorPermGL (K := K) (A := X) N σ,
      tensorPermGL (K := K) (A := Y) N σ,
      tensorPermGL (K := K) (A := Z) N σ) ∈
      glActionKernel K (Fin N → X) (Fin N → Y) (Fin N → Z) := by
    have hq : QuotientGroup.mk (s := glActionKernel K (Fin N → X) (Fin N → Y) (Fin N → Z))
        (tensorPermGL (K := K) (A := X) N σ,
         tensorPermGL (K := K) (A := Y) N σ,
         tensorPermGL (K := K) (A := Z) N σ) = 1 := congrArg Subtype.val hσ
    exact (QuotientGroup.eq_one_iff _).mp hq
  obtain ⟨lam, μ, ν, _, hA, hB, hC⟩ := mem_glActionKernel_iff.mp hmem
  rcases hdim with hX | hY | hZ
  · exact eq_one_of_tensorPermGL_eq_smul_one N σ lam hA
  · exact eq_one_of_tensorPermGL_eq_smul_one N σ μ hB
  · exact eq_one_of_tensorPermGL_eq_smul_one N σ ν hC

end PermSymmetry

section LieKernel

/-- The 2-dimensional trivial scalar kernel `ker(dΦ) = {(λI, μI, νI) | λ + μ + ν = 0}`. -/
def lieScalarKernel (K X Y Z : Type*) [Field K] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Submodule K (Matrix X X K × Matrix Y Y K × Matrix Z Z K) where
  carrier := {M | ∃ lam μ : K, M = (lam • 1, μ • 1, (-(lam + μ)) • 1)}
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;> ring
  smul_mem' := by
    rintro c _ ⟨a, b, rfl⟩
    refine ⟨c * a, c * b, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The dimension of `lieScalarKernel K X Y Z` is `2` whenever `X, Y` are nonempty. -/
theorem finrank_lieScalarKernel {K X Y Z : Type*} [Field K]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] :
    Module.finrank K (lieScalarKernel K X Y Z) = 2 := by
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  let e : (K × K) ≃ₗ[K] lieScalarKernel K X Y Z :=
    { toFun := fun p => ⟨(p.1 • 1, p.2 • 1, (-(p.1 + p.2)) • 1), ⟨p.1, p.2, rfl⟩⟩
      invFun := fun M => (M.1.1 x₀ x₀, M.1.2.1 y₀ y₀)
      map_add' := fun p q => by
        apply Subtype.ext
        ext <;> simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul] <;> ring
      map_smul' := fun c p => by
        apply Subtype.ext
        ext <;> simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply] <;> ring
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨M, ⟨a, b, hM⟩⟩ => by
        apply Subtype.ext
        subst hM
        simp }
  rw [← e.finrank_eq]
  simp [Module.finrank_prod]

end LieKernel

section LieAlgebra

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

/-- Infinitesimal action `dΦ_T : gl(X) ⊕ gl(Y) ⊕ gl(Z) → X ⊗ Y ⊗ Z` of the Lie algebra triple
`(M_A, M_B, M_C)` on a tensor `T`. -/
def lieActionLin (T : Cslib.Tensor K X Y Z) :
    (Matrix X X K × Matrix Y Y K × Matrix Z Z K) →ₗ[K] Cslib.Tensor K X Y Z where
  toFun M x y z :=
    (∑ x', M.1 x x' * T x' y z) + (∑ y', M.2.1 y y' * T x y' z) + (∑ z', M.2.2 z z' * T x y z')
  map_add' M N := by
    funext x y z
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Pi.add_apply]
    ring
  map_smul' c M := by
    funext x y z
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply, Pi.smul_apply]
    ring

/-- Evaluation formula for `lieActionLin`. -/
theorem lieActionLin_apply (T : Cslib.Tensor K X Y Z)
    (M : Matrix X X K × Matrix Y Y K × Matrix Z Z K) (x : X) (y : Y) (z : Z) :
    lieActionLin T M x y z =
      (∑ x', M.1 x x' * T x' y z) + (∑ y', M.2.1 y y' * T x y' z) +
        (∑ z', M.2.2 z z' * T x y z') := by
  rfl

/-- The annihilator subspace `ker(dΦ_T) ⊆ gl(X) ⊕ gl(Y) ⊕ gl(Z)`. -/
def lieAnnihilator (T : Cslib.Tensor K X Y Z) :
    Submodule K (Matrix X X K × Matrix Y Y K × Matrix Z Z K) :=
  LinearMap.ker (lieActionLin T)

/-- Membership criterion for `lieAnnihilator`. -/
theorem mem_lieAnnihilator_iff {T : Cslib.Tensor K X Y Z}
    {M : Matrix X X K × Matrix Y Y K × Matrix Z Z K} :
    M ∈ lieAnnihilator T ↔ lieActionLin T M = 0 :=
  Iff.rfl

/-- Every element of `lieScalarKernel` annihilates every tensor `T`. -/
theorem lieScalarKernel_le_lieAnnihilator [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Cslib.Tensor K X Y Z) :
    lieScalarKernel K X Y Z ≤ lieAnnihilator T := by
  rintro M ⟨lam, μ, rfl⟩
  rw [lieAnnihilator, LinearMap.mem_ker]
  funext x y z
  simp only [lieActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  ring

/-- The symmetry Lie algebra `g_T = ker(dΦ_T) / ker(dΦ)` of a tensor `T`. -/
abbrev tensorLieAlgebra [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Cslib.Tensor K X Y Z) :=
  (lieAnnihilator T) ⧸ (lieScalarKernel K X Y Z).comap (lieAnnihilator T).subtype

/-- `dim g_T + 2 = dim (lieAnnihilator T)` for nonempty `X, Y`. -/
theorem finrank_tensorLieAlgebra_add_two [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] (T : Cslib.Tensor K X Y Z) :
    Module.finrank K (tensorLieAlgebra T) + 2 = Module.finrank K (lieAnnihilator T) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((lieScalarKernel K X Y Z).comap (lieAnnihilator T).subtype)
  have h2 : Module.finrank K ((lieScalarKernel K X Y Z).comap (lieAnnihilator T).subtype) = 2 := by
    have heq : (lieScalarKernel K X Y Z).comap (lieAnnihilator T).subtype ≃ₗ[K]
        lieScalarKernel K X Y Z :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, lieScalarKernel_le_lieAnnihilator T x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [heq.finrank_eq, finrank_lieScalarKernel]
  rw [← h2]
  exact h1

/-- Conjugation equivalence showing `GL^3`-isomorphic tensors have isomorphic Lie annihilators. -/
noncomputable def lieAnnihilatorGlActionEquiv [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
      Matrix.GeneralLinearGroup Z K) (T : Cslib.Tensor K X Y Z) :
    lieAnnihilator T ≃ₗ[K] lieAnnihilator (glAction g T) := by
  let conj : (Matrix X X K × Matrix Y Y K × Matrix Z Z K) ≃ₗ[K]
      (Matrix X X K × Matrix Y Y K × Matrix Z Z K) :=
    { toFun := fun M =>
        ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K),
         (g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K),
         (g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K))
      invFun := fun M =>
        ((g.1⁻¹ : Matrix X X K) * M.1 * (g.1 : Matrix X X K),
         (g.2.1⁻¹ : Matrix Y Y K) * M.2.1 * (g.2.1 : Matrix Y Y K),
         (g.2.2⁻¹ : Matrix Z Z K) * M.2.2 * (g.2.2 : Matrix Z Z K))
      map_add' := fun M N => by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        simp
      left_inv := fun M => by
        ext <;> simp [Matrix.mul_assoc]
      right_inv := fun M => by
        ext <;> simp [Matrix.mul_assoc] }
  have hcomm : ∀ M, lieActionLin (glAction g T) (conj M) = glAction g (lieActionLin T M) := by
    intro M
    funext x y z
    simp only [lieActionLin, LinearMap.coe_mk, AddHom.coe_mk, conj, LinearEquiv.coe_mk,
      glAction_apply]
    have hA : ∑ x', ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K)) x x' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x' x'' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'' =
        ∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ x''', M.1 x'' x''' * T x''' y'' z'' := by
      -- Both sides equal `∑ x''' y'' z'', (g.1 * M.1) x x''' * ... * T x''' y'' z''`.
      have h1 : ∀ x'', ∑ x', ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K)) x x' *
          (g.1 : Matrix X X K) x' x'' = ((g.1 : Matrix X X K) * M.1) x x'' := by
        intro x''
        calc ∑ x', ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K)) x x' *
              (g.1 : Matrix X X K) x' x''
            = ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K) *
                (g.1 : Matrix X X K)) x x'' := rfl
          _ = ((g.1 : Matrix X X K) * M.1) x x'' := by simp [Matrix.mul_assoc]
      have hLHS : (∑ x', ((g.1 : Matrix X X K) * M.1 * (g.1⁻¹ : Matrix X X K)) x x' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x' x'' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'') =
          ∑ x'', ∑ y'', ∑ z'',
            ((g.1 : Matrix X X K) * M.1) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z'' _ => ?_
        rw [← h1 x'', Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x' _ => by ring
      have hRHS : (∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ x''', M.1 x'' x''' * T x''' y'' z'') =
          ∑ x''', ∑ y'', ∑ z'',
            ((g.1 : Matrix X X K) * M.1) x x''' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x''' y'' z'' := by
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext x''; arg 2; ext y''; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x''; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x'''; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x'''; arg 2; ext y''; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x''' _ => Finset.sum_congr rfl fun y'' _ =>
          Finset.sum_congr rfl fun z'' _ => ?_
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x'' _ => by ring
      rw [hLHS, hRHS]
    have hB : ∑ y', ((g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K)) y y' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y' y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'' =
        ∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ y''', M.2.1 y'' y''' * T x'' y''' z'' := by
      have h1 : ∀ y'', ∑ y', ((g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K)) y y' *
          (g.2.1 : Matrix Y Y K) y' y'' = ((g.2.1 : Matrix Y Y K) * M.2.1) y y'' := by
        intro y''
        calc ∑ y', ((g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K)) y y' *
              (g.2.1 : Matrix Y Y K) y' y''
            = ((g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K) *
                (g.2.1 : Matrix Y Y K)) y y'' := rfl
          _ = ((g.2.1 : Matrix Y Y K) * M.2.1) y y'' := by simp [Matrix.mul_assoc]
      have hLHS : (∑ y', ((g.2.1 : Matrix Y Y K) * M.2.1 * (g.2.1⁻¹ : Matrix Y Y K)) y y' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y' y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'') =
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * ((g.2.1 : Matrix Y Y K) * M.2.1) y y'' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y'' z'' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z'' _ => ?_
        rw [← h1 y'', Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y' _ => by ring
      have hRHS : (∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ y''', M.2.1 y'' y''' * T x'' y''' z'') =
          ∑ x'', ∑ y''', ∑ z'',
            (g.1 : Matrix X X K) x x'' * ((g.2.1 : Matrix Y Y K) * M.2.1) y y''' *
              (g.2.2 : Matrix Z Z K) z z'' * T x'' y''' z'' := by
        refine Finset.sum_congr rfl fun x'' _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext z''; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y''' _ => Finset.sum_congr rfl fun z'' _ => ?_
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y'' _ => by ring
      rw [hLHS, hRHS]
    have hC : ∑ z', ((g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K)) z z' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z' z'' * T x'' y'' z'' =
        ∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ z''', M.2.2 z'' z''' * T x'' y'' z''' := by
      have h1 : ∀ z'', ∑ z', ((g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K)) z z' *
          (g.2.2 : Matrix Z Z K) z' z'' = ((g.2.2 : Matrix Z Z K) * M.2.2) z z'' := by
        intro z''
        calc ∑ z', ((g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K)) z z' *
              (g.2.2 : Matrix Z Z K) z' z''
            = ((g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K) *
                (g.2.2 : Matrix Z Z K)) z z'' := rfl
          _ = ((g.2.2 : Matrix Z Z K) * M.2.2) z z'' := by simp [Matrix.mul_assoc]
      have hLHS : (∑ z', ((g.2.2 : Matrix Z Z K) * M.2.2 * (g.2.2⁻¹ : Matrix Z Z K)) z z' *
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
              (g.2.2 : Matrix Z Z K) z' z'' * T x'' y'' z'') =
          ∑ x'', ∑ y'', ∑ z'',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
              ((g.2.2 : Matrix Z Z K) * M.2.2) z z'' * T x'' y'' z'' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z'' _ => ?_
        rw [← h1 z'', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z' _ => by ring
      have hRHS : (∑ x'', ∑ y'', ∑ z'',
          (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
            (g.2.2 : Matrix Z Z K) z z'' * ∑ z''', M.2.2 z'' z''' * T x'' y'' z''') =
          ∑ x'', ∑ y'', ∑ z''',
            (g.1 : Matrix X X K) x x'' * (g.2.1 : Matrix Y Y K) y y'' *
              ((g.2.2 : Matrix Z Z K) * M.2.2) z z''' * T x'' y'' z''' := by
        refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun y'' _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z''' _ => ?_
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z'' _ => by ring
      rw [hLHS, hRHS]
    rw [hA, hB, hC]
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hmem : ∀ M, M ∈ lieAnnihilator T ↔ conj M ∈ lieAnnihilator (glAction g T) := by
    intro M
    simp only [lieAnnihilator, LinearMap.mem_ker, hcomm]
    constructor
    · intro hM
      rw [hM]
      funext x y z
      simp [glAction_apply]
    · intro hM
      have hinv := congrArg (glAction g⁻¹) hM
      rw [← glAction_mul, inv_mul_cancel, glAction_one] at hinv
      rw [hinv]
      funext x y z
      simp [glAction_apply]
  exact
    { toFun := fun M => ⟨conj M.1, (hmem M.1).mp M.2⟩
      invFun := fun N => ⟨conj.symm N.1, (hmem (conj.symm N.1)).mpr (by simp [N.2])⟩
      map_add' := fun _ _ => Subtype.ext (conj.map_add _ _)
      map_smul' := fun c _ => Subtype.ext (conj.map_smul c _)
      left_inv := fun M => Subtype.ext (conj.symm_apply_apply M.1)
      right_inv := fun N => Subtype.ext (conj.apply_symm_apply N.1) }

/-- `GL^3`-isomorphic tensors have the same Lie algebra dimension. -/
theorem finrank_tensorLieAlgebra_of_iso [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] {T₁ T₂ : Cslib.Tensor K X Y Z}
    (h : IsTensorIso T₁ T₂) :
    Module.finrank K (tensorLieAlgebra T₁) = Module.finrank K (tensorLieAlgebra T₂) := by
  obtain ⟨g, rfl⟩ := h
  have h1 := finrank_tensorLieAlgebra_add_two T₁
  have h2 := finrank_tensorLieAlgebra_add_two (glAction g T₁)
  have h3 := (lieAnnihilatorGlActionEquiv g T₁).finrank_eq
  omega

/-- A support `S ⊆ X × Y × Z` is combinatorially tight if there exist injective integer weights
`α, β, γ` whose sum vanishes on every triple `(x, y, z) ∈ S`. -/
def IsTightSupport (S : Finset (X × Y × Z)) : Prop :=
  ∃ (α : X → ℤ) (β : Y → ℤ) (γ : Z → ℤ),
    Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
    ∀ p ∈ S, α p.1 + β p.2.1 + γ p.2.2 = 0

omit [Fintype X] [Fintype Y] [Fintype Z] in
/-- Characterization of `IsTightSupport`. -/
theorem isTightSupport_iff {S : Finset (X × Y × Z)} :
    IsTightSupport S ↔
      ∃ (α : X → ℤ) (β : Y → ℤ) (γ : Z → ℤ),
        Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
        ∀ p ∈ S, α p.1 + β p.2.1 + γ p.2.2 = 0 :=
  Iff.rfl

/-- A tensor `T : Cslib.Tensor K X Y Z` is tight if after a `GL(X) × GL(Y) × GL(Z)` change of
basis, its Lie annihilator contains a regular diagonal element (distinct eigenvalues on each of
`X`, `Y`, `Z`). -/
def IsTight [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (T : Cslib.Tensor K X Y Z) : Prop :=
  ∃ (g : Matrix.GeneralLinearGroup X K × Matrix.GeneralLinearGroup Y K ×
      Matrix.GeneralLinearGroup Z K) (α : X → K) (β : Y → K) (γ : Z → K),
    Function.Injective α ∧ Function.Injective β ∧ Function.Injective γ ∧
    (Matrix.diagonal α, Matrix.diagonal β, Matrix.diagonal γ) ∈ lieAnnihilator (glAction g T)

/-- Every tensor over a characteristic-zero field whose support is contained in a tight support
is tight. -/
theorem isTight_of_support_tight [CharZero K] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {T : Cslib.Tensor K X Y Z} {S : Finset (X × Y × Z)}
    (hsupp : ∀ x y z, T x y z ≠ 0 → (x, y, z) ∈ S) (htight : IsTightSupport S) :
    IsTight T := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum⟩ := htight
  refine ⟨1, fun x => (α x : K), fun y => (β y : K), fun z => (γ z : K),
    Int.cast_injective.comp hα, Int.cast_injective.comp hβ, Int.cast_injective.comp hγ, ?_⟩
  rw [glAction_one, lieAnnihilator, LinearMap.mem_ker]
  funext x y z
  simp only [lieActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  by_cases h0 : T x y z = 0
  · simp [h0]
  · have hmem := hsum (x, y, z) (hsupp x y z h0)
    have hK : (α x : K) + (β y : K) + (γ z : K) = 0 := by exact_mod_cast hmem
    calc (α x : K) * T x y z + (β y : K) * T x y z + (γ z : K) * T x y z
        = ((α x : K) + (β y : K) + (γ z : K)) * T x y z := by ring
      _ = 0 := by rw [hK, zero_mul]

end LieAlgebra

end CslibFrontier.Foundations.LinearAlgebra.Tensor
