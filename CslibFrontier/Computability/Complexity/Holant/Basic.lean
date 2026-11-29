module
-- upstream: candidate

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite Holant Partition Functions and Holographic Transformations

This module develops the algebraic core of Boolean Holant problems over `ℂ`:

* `CslibFrontier.Complexity.Holant.Signature` and `BipartiteSignatureGrid`: Boolean constraint
  signatures on finite index sets and bipartite signature grids.
* `CslibFrontier.Complexity.Holant.bipartiteHolantVal`: the partition function of a bipartite
  signature grid.
* `CslibFrontier.Complexity.Holant.valiant_holant_invariance`: Valiant's holographic invariance
  theorem showing that replacing `(ℱ | 𝒢)` with `(ℱ T⁻¹ | T 𝒢)` for any `T ∈ GL₂(ℂ)` leaves
  the bipartite Holant value unchanged.
* `CslibFrontier.Complexity.Holant.matZ`, `matZInv`, and `isRealValued_iff_satisfiesARS_hatSig`:
  the canonical unitary holographic basis change sending binary equality to binary disequality
  and characterizing real-valued signatures via arrow reversal symmetry (ARS).
-/

public section

namespace CslibFrontier.Complexity.Holant

open scoped BigOperators

/-- A complex-valued Boolean signature indexed by `ι`. -/
abbrev Signature (ι : Type*) : Type _ := (ι → Bool) → ℂ

/-- A complex-valued Boolean signature of arity `n`. -/
abbrev FinSig (n : ℕ) : Type := Signature (Fin n)

/-- A signature is real-valued if every entry has zero imaginary part. -/
@[expose] def IsRealValued {ι : Type*} (f : Signature ι) : Prop :=
  ∀ x : ι → Bool, (f x).im = 0

/-- Equality signature `=ₙ` taking value `1` on all-`false` and all-`true` inputs and `0`
otherwise. -/
@[expose] def eqSig (n : ℕ) : FinSig n :=
  fun x ↦ if (∀ i : Fin n, x i = false) ∨ (∀ i : Fin n, x i = true) then 1 else 0

/-- Binary disequality signature `≠₂`. -/
@[expose] def diseqSig : FinSig 2 :=
  fun x ↦ if x 0 ≠ x 1 then 1 else 0

/-- Apply a family of local `2 × 2` linear operators `M i` to a signature `f`. -/
@[expose] def applyLocalMats {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Matrix Bool Bool ℂ)
    (f : Signature ι) : Signature ι :=
  fun x ↦ ∑ y : ι → Bool, (∏ i : ι, M i (x i) (y i)) * f y

/-- Column holographic transformation `T f = T^{⊗ι} f`. -/
@[expose] def colTransform {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix Bool Bool ℂ)
    (f : Signature ι) : Signature ι :=
  applyLocalMats (fun _ ↦ T) f

/-- Row holographic transformation `f T` on a signature `f`. -/
@[expose] def rowTransform {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix Bool Bool ℂ)
    (f : Signature ι) : Signature ι :=
  fun x ↦ ∑ y : ι → Bool, f y * ∏ i : ι, T (y i) (x i)

/-- A bipartite signature grid with left vertices `U`, right vertices `V`, and edges `E`. -/
structure BipartiteSignatureGrid (U V E : Type*) where
  /-- Arity of each left vertex. -/
  arityL : U → ℕ
  /-- Arity of each right vertex. -/
  arityR : V → ℕ
  /-- Constraint signature assigned to each left vertex. -/
  sigL : ∀ u : U, FinSig (arityL u)
  /-- Constraint signature assigned to each right vertex. -/
  sigR : ∀ v : V, FinSig (arityR v)
  /-- Incident edge map for left vertex half-edges. -/
  incL : ∀ u : U, Fin (arityL u) → E
  /-- Incident edge map for right vertex half-edges. -/
  incR : ∀ v : V, Fin (arityR v) → E
  /-- Bijection between left half-edges and edges. -/
  bijL : (Σ u : U, Fin (arityL u)) ≃ E
  /-- Bijection between right half-edges and edges. -/
  bijR : (Σ v : V, Fin (arityR v)) ≃ E
  /-- Coherence of `incL` with `bijL`. -/
  incL_eq : ∀ u k, incL u k = bijL ⟨u, k⟩
  /-- Coherence of `incR` with `bijR`. -/
  incR_eq : ∀ v k, incR v k = bijR ⟨v, k⟩

/-- Partition function of a bipartite signature grid. -/
@[expose] def bipartiteHolantVal {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq E] (Ω : BipartiteSignatureGrid U V E) : ℂ :=
  ∑ σ : E → Bool,
    (∏ u : U, Ω.sigL u (fun k ↦ σ (Ω.incL u k))) *
    (∏ v : V, Ω.sigR v (fun k ↦ σ (Ω.incR v k)))

/-- Holographic transformation `(ℱ T⁻¹, T 𝒢)` of a bipartite signature grid by `T ∈ GL₂(ℂ)`. -/
@[expose] def holoTransformGrid {U V E : Type*} (T : GL Bool ℂ)
    (Ω : BipartiteSignatureGrid U V E) : BipartiteSignatureGrid U V E where
  arityL := Ω.arityL
  arityR := Ω.arityR
  sigL u := rowTransform (↑T⁻¹ : Matrix Bool Bool ℂ) (Ω.sigL u)
  sigR v := colTransform (T : Matrix Bool Bool ℂ) (Ω.sigR v)
  incL := Ω.incL
  incR := Ω.incR
  bijL := Ω.bijL
  bijR := Ω.bijR
  incL_eq := Ω.incL_eq
  incR_eq := Ω.incR_eq

private def leftAssignEquiv {U V E : Type*} (Ω : BipartiteSignatureGrid U V E) :
    (∀ u : U, Fin (Ω.arityL u) → Bool) ≃ (E → Bool) where
  toFun X e := X (Ω.bijL.symm e).1 (Ω.bijL.symm e).2
  invFun α u k := α (Ω.incL u k)
  left_inv X := by
    ext u k
    dsimp only
    have h : Ω.bijL.symm (Ω.incL u k) = ⟨u, k⟩ := by
      rw [Ω.incL_eq u k, Equiv.symm_apply_apply]
    rw [h]
  right_inv α := by
    ext e
    dsimp only
    rw [Ω.incL_eq, Equiv.apply_symm_apply]

private def rightAssignEquiv {U V E : Type*} (Ω : BipartiteSignatureGrid U V E) :
    (∀ v : V, Fin (Ω.arityR v) → Bool) ≃ (E → Bool) where
  toFun Y e := Y (Ω.bijR.symm e).1 (Ω.bijR.symm e).2
  invFun β v k := β (Ω.incR v k)
  left_inv Y := by
    ext v k
    dsimp only
    have h : Ω.bijR.symm (Ω.incR v k) = ⟨v, k⟩ := by
      rw [Ω.incR_eq v k, Equiv.symm_apply_apply]
    rw [h]
  right_inv β := by
    ext e
    dsimp only
    rw [Ω.incR_eq, Equiv.apply_symm_apply]

/-- Valiant's Holant Theorem: an invertible holographic transformation `T ∈ GL₂(ℂ)` preserves
the bipartite partition function. -/
theorem valiant_holant_invariance {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq E] (T : GL Bool ℂ) (Ω : BipartiteSignatureGrid U V E) :
    bipartiteHolantVal (holoTransformGrid T Ω) = bipartiteHolantVal Ω := by
  classical
  let Tinv : Matrix Bool Bool ℂ := (↑T⁻¹ : Matrix Bool Bool ℂ)
  let Tmat : Matrix Bool Bool ℂ := (T : Matrix Bool Bool ℂ)
  have hInvMul : Tinv * Tmat = 1 := T.inv_val
  have hLHS : ∀ σ : E → Bool,
      (∏ u : U, (holoTransformGrid T Ω).sigL u
        (fun k ↦ σ ((holoTransformGrid T Ω).incL u k))) =
      ∑ α : E → Bool,
        (∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
          ∏ e : E, Tinv (α e) (σ e) := by
    intro σ
    simp only [holoTransformGrid, rowTransform]
    rw [Fintype.prod_sum (fun u x ↦
      Ω.sigL u x * ∏ k : Fin (Ω.arityL u), Tinv (x k) (σ (Ω.incL u k)))]
    refine Fintype.sum_equiv (leftAssignEquiv Ω) _ _ fun X ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun u _ ↦ congrArg (Ω.sigL u) ?_
      ext k
      simp only [leftAssignEquiv, Equiv.coe_fn_mk, Ω.incL_eq]
      rw [Equiv.symm_apply_apply]
    · have hsig :
          (∏ u : U, ∏ k : Fin (Ω.arityL u), Tinv (X u k) (σ (Ω.incL u k))) =
          ∏ p : Σ u : U, Fin (Ω.arityL u), Tinv (X p.1 p.2) (σ (Ω.incL p.1 p.2)) :=
        (Fintype.prod_sigma
          (fun p : Σ u : U, Fin (Ω.arityL u) ↦ Tinv (X p.1 p.2) (σ (Ω.incL p.1 p.2)))).symm
      rw [hsig]
      refine Fintype.prod_equiv Ω.bijL _ _ fun ⟨u, k⟩ ↦ ?_
      simp only [leftAssignEquiv, Equiv.coe_fn_mk, Ω.incL_eq]
      rw [Equiv.symm_apply_apply]
  have hRHS : ∀ σ : E → Bool,
      (∏ v : V, (holoTransformGrid T Ω).sigR v
        (fun k ↦ σ ((holoTransformGrid T Ω).incR v k))) =
      ∑ β : E → Bool,
        (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) *
          ∏ e : E, Tmat (σ e) (β e) := by
    intro σ
    simp only [holoTransformGrid, colTransform, applyLocalMats]
    rw [Fintype.prod_sum (fun v y ↦
      (∏ k : Fin (Ω.arityR v), Tmat (σ (Ω.incR v k)) (y k)) * Ω.sigR v y)]
    refine Fintype.sum_equiv (rightAssignEquiv Ω) _ _ fun Y ↦ ?_
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ congrArg (Ω.sigR v) ?_
      ext k
      simp only [rightAssignEquiv, Equiv.coe_fn_mk, Ω.incR_eq]
      rw [Equiv.symm_apply_apply]
    · have hsig :
          (∏ v : V, ∏ k : Fin (Ω.arityR v), Tmat (σ (Ω.incR v k)) (Y v k)) =
          ∏ p : Σ v : V, Fin (Ω.arityR v), Tmat (σ (Ω.incR p.1 p.2)) (Y p.1 p.2) :=
        (Fintype.prod_sigma
          (fun p : Σ v : V, Fin (Ω.arityR v) ↦ Tmat (σ (Ω.incR p.1 p.2)) (Y p.1 p.2))).symm
      rw [hsig]
      refine Fintype.prod_equiv Ω.bijR _ _ fun ⟨v, k⟩ ↦ ?_
      simp only [rightAssignEquiv, Equiv.coe_fn_mk, Ω.incR_eq]
      rw [Equiv.symm_apply_apply]
  calc
    bipartiteHolantVal (holoTransformGrid T Ω)
        = ∑ σ : E → Bool,
            (∑ α : E → Bool, (∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
              ∏ e : E, Tinv (α e) (σ e)) *
            (∑ β : E → Bool, (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) *
              ∏ e : E, Tmat (σ e) (β e)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [hLHS σ, hRHS σ]
    _ = ∑ σ : E → Bool, ∑ α : E → Bool, ∑ β : E → Bool,
          (∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
          (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) *
          (∏ e : E, Tinv (α e) (σ e) * Tmat (σ e) (β e)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          calc
            ((∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) * ∏ e : E, Tinv (α e) (σ e)) *
                ((∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) * ∏ e : E, Tmat (σ e) (β e))
              = ((∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
                  (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k)))) *
                  ((∏ e : E, Tinv (α e) (σ e)) * ∏ e : E, Tmat (σ e) (β e)) := by ring
            _ = _ := by rw [← Finset.prod_mul_distrib]
    _ = ∑ α : E → Bool, ∑ β : E → Bool,
          (∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
          (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) *
          (∑ σ : E → Bool, ∏ e : E, Tinv (α e) (σ e) * Tmat (σ e) (β e)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ α : E → Bool, ∑ β : E → Bool,
          (∏ u : U, Ω.sigL u (fun k ↦ α (Ω.incL u k))) *
          (∏ v : V, Ω.sigR v (fun k ↦ β (Ω.incR v k))) *
          (if α = β then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          congr 1
          rw [← Fintype.prod_sum (fun e s ↦ Tinv (α e) s * Tmat s (β e))]
          have hprod : (∏ e : E, ∑ s : Bool, Tinv (α e) s * Tmat s (β e)) =
              ∏ e : E, if α e = β e then (1 : ℂ) else 0 := by
            refine Finset.prod_congr rfl fun e _ ↦ ?_
            have hent := congrArg (fun M : Matrix Bool Bool ℂ ↦ M (α e) (β e)) hInvMul
            simpa [Matrix.mul_apply, Matrix.one_apply] using hent
          rw [hprod]
          by_cases hEq : α = β
          · subst hEq; simp
          · have hne : ∃ e : E, α e ≠ β e := by
              by_contra hall; push Not at hall; exact hEq (funext hall)
            obtain ⟨e₀, he₀⟩ := hne
            have hp0 : (∏ e : E, if α e = β e then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
            simp [hEq, hp0]
    _ = bipartiteHolantVal Ω := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rfl

/-- Canonical unitary basis-change matrix `Z = (1/√2) [[1, 1], [i, -i]]`. -/
@[expose] noncomputable def matZ : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    fun a b ↦ match a, b with
      | false, false => 1
      | false, true => 1
      | true, false => Complex.I
      | true, true => -Complex.I

/-- Inverse unitary matrix `Z⁻¹ = (1/√2) [[1, -i], [1, i]]`. -/
@[expose] noncomputable def matZInv : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    fun a b ↦ match a, b with
      | false, false => 1
      | false, true => -Complex.I
      | true, false => 1
      | true, true => Complex.I

/-- Holographic transform `f̂ = Z⁻¹ f` under `Z⁻¹`. -/
@[expose] noncomputable def hatSig {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Signature ι) :
    Signature ι :=
  colTransform matZInv f

/-- Arrow reversal symmetry (ARS): complex conjugation flips all input bits. -/
@[expose] def SatisfiesARS {ι : Type*} (g : Signature ι) : Prop :=
  ∀ x : ι → Bool, star (g x) = g (fun i ↦ !x i)

private lemma inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = (2 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [← sq, inv_pow, hsq]

private lemma matZ_apply (a b : Bool) :
    matZ a b = (Real.sqrt 2 : ℂ)⁻¹ *
      match a, b with
      | false, false => 1
      | false, true => 1
      | true, false => Complex.I
      | true, true => -Complex.I := by
  cases a <;> cases b <;> rfl

private lemma matZInv_apply (a b : Bool) :
    matZInv a b = (Real.sqrt 2 : ℂ)⁻¹ *
      match a, b with
      | false, false => 1
      | false, true => -Complex.I
      | true, false => 1
      | true, true => Complex.I := by
  cases a <;> cases b <;> rfl

/-- `Z * Z⁻¹ = 1`. -/
theorem matZ_mul_matZInv : matZ * matZInv = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases a <;> cases b
  · simp only [matZ_apply, matZInv_apply, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = 2 * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [inv_sqrt2_mul_self]; norm_num
  · simp only [matZ_apply, matZInv_apply, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [matZ_apply, matZInv_apply, Bool.true_eq_false, ↓reduceIte]; ring
  · simp only [matZ_apply, matZInv_apply, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I))
        = -(2 * (Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))) := by ring
      _ = 1 := by rw [Complex.I_sq, inv_sqrt2_mul_self]; norm_num

/-- `Z⁻¹ * Z = 1`. -/
theorem matZInv_mul_matZ : matZInv * matZ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases a <;> cases b
  · simp only [matZ_apply, matZInv_apply, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = (1 - Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [Complex.I_sq, inv_sqrt2_mul_self]; norm_num
  · simp only [matZ_apply, matZInv_apply, Bool.false_eq_true, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I)) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = (1 + Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · simp only [matZ_apply, matZInv_apply, Bool.true_eq_false, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = (1 + Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · simp only [matZ_apply, matZInv_apply, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I)) +
          (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = (1 - Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [Complex.I_sq, inv_sqrt2_mul_self]; norm_num

/-- `Z` packaged as an element of `GL₂(ℂ)`. -/
@[expose] noncomputable def matZUnit : GL Bool ℂ where
  val := matZ
  inv := matZInv
  val_inv := matZ_mul_matZInv
  inv_val := matZInv_mul_matZ

/-- Row transformation of binary equality by `Z` yields binary disequality. -/
theorem rowTransform_eqSig2_matZ : rowTransform matZ (eqSig 2) = diseqSig := by
  ext x
  simp only [rowTransform, diseqSig]
  have hsum : (∑ y : Fin 2 → Bool, eqSig 2 y * ∏ i : Fin 2, matZ (y i) (x i)) =
      matZ false (x 0) * matZ false (x 1) + matZ true (x 0) * matZ true (x 1) := by
    let f0 : Fin 2 → Bool := fun _ ↦ false
    let f1 : Fin 2 → Bool := fun _ ↦ true
    have hf01 : f0 ≠ f1 := fun h ↦ Bool.false_ne_true (congrFun h 0)
    rw [Finset.sum_eq_add f0 f1 hf01]
    · simp [eqSig, f0, f1, Fin.prod_univ_two]
    · intro z _ ⟨hz0, hz1⟩
      have h0 : ¬ ∀ i : Fin 2, z i = false := fun h ↦ hz0 (funext h)
      have h1 : ¬ ∀ i : Fin 2, z i = true := fun h ↦ hz1 (funext h)
      simp [eqSig, h0, h1]
    · intro h; exact absurd (Finset.mem_univ f0) h
    · intro h; exact absurd (Finset.mem_univ f1) h
  rw [hsum]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · simp only [matZ_apply, ne_eq, not_true_eq_false, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
        = (1 + Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · simp only [matZ_apply, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I))
        = (1 - Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [Complex.I_sq, inv_sqrt2_mul_self]; norm_num
  · simp only [matZ_apply, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
        = (1 - Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [Complex.I_sq, inv_sqrt2_mul_self]; norm_num
  · simp only [matZ_apply, ne_eq, not_true_eq_false, ↓reduceIte]
    calc (Real.sqrt 2 : ℂ)⁻¹ * 1 * ((Real.sqrt 2 : ℂ)⁻¹ * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I))
        = (1 + Complex.I ^ 2) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring

private lemma star_matZInv_entry (a b : Bool) : star (matZInv a b) = matZInv (!a) b := by
  cases a <;> cases b <;> simp [matZInv_apply]

private lemma star_matZ_entry (a b : Bool) : star (matZ a b) = matZ a (!b) := by
  cases a <;> cases b <;> simp [matZ_apply]

private lemma colTransform_matZ_hatSig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Signature ι) :
    colTransform matZ (hatSig f) = f := by
  ext x
  simp only [colTransform, hatSig, applyLocalMats]
  calc
    ∑ y : ι → Bool, (∏ i : ι, matZ (x i) (y i)) *
        ∑ z : ι → Bool, (∏ i : ι, matZInv (y i) (z i)) * f z
        = ∑ y : ι → Bool, ∑ z : ι → Bool,
            f z * ∏ i : ι, matZ (x i) (y i) * matZInv (y i) (z i) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          calc
            (∏ i : ι, matZ (x i) (y i)) * ((∏ i : ι, matZInv (y i) (z i)) * f z)
              = f z * ((∏ i : ι, matZ (x i) (y i)) * ∏ i : ι, matZInv (y i) (z i)) := by ring
            _ = _ := by rw [← Finset.prod_mul_distrib]
    _ = ∑ z : ι → Bool, f z *
            ∑ y : ι → Bool, ∏ i : ι, matZ (x i) (y i) * matZInv (y i) (z i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ z : ι → Bool, f z * if x = z then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          congr 1
          rw [← Fintype.prod_sum (fun i s ↦ matZ (x i) s * matZInv s (z i))]
          have hprod : (∏ i : ι, ∑ s : Bool, matZ (x i) s * matZInv s (z i)) =
              ∏ i : ι, if x i = z i then (1 : ℂ) else 0 := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hent := congrArg (fun M : Matrix Bool Bool ℂ ↦ M (x i) (z i)) matZ_mul_matZInv
            simpa [Matrix.mul_apply, Matrix.one_apply] using hent
          rw [hprod]
          by_cases hEq : x = z
          · subst hEq; simp
          · have hne : ∃ i : ι, x i ≠ z i := by
              by_contra hall; push Not at hall; exact hEq (funext hall)
            obtain ⟨i₀, hi₀⟩ := hne
            have hp0 : (∏ i : ι, if x i = z i then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
            simp [hEq, hp0]
    _ = f x := by simp

/-- A Boolean signature `f` is real-valued if and only if its `Z⁻¹`-transform satisfies arrow
reversal symmetry. -/
theorem isRealValued_iff_satisfiesARS_hatSig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Signature ι) :
    IsRealValued f ↔ SatisfiesARS (hatSig f) := by
  constructor
  · intro hf x
    simp only [hatSig, colTransform, applyLocalMats, Complex.star_def, map_sum, map_mul, map_prod]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hre : (starRingEnd ℂ) (f y) = f y := Complex.conj_eq_iff_im.mpr (hf y)
    rw [hre]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ star_matZInv_entry (x i) (y i)
  · intro hars x
    rw [← Complex.conj_eq_iff_im]
    have hx := congrFun (colTransform_matZ_hatSig f) x
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    simp only [colTransform, applyLocalMats, map_sum, map_mul, map_prod]
    let comp : (ι → Bool) ≃ (ι → Bool) :=
      { toFun y i := !y i
        invFun y i := !y i
        left_inv y := by ext i; simp
        right_inv y := by ext i; simp }
    refine Fintype.sum_equiv comp _ _ fun y ↦ ?_
    have hars' : (starRingEnd ℂ) (hatSig f y) = hatSig f (comp y) := hars y
    rw [hars']
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ star_matZ_entry (x i) (y i)

end CslibFrontier.Complexity.Holant
