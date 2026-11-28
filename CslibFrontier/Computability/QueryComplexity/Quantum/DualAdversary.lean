module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

/-!
# General Dual Adversary Upper Bound for Quantum Query Algorithms

This module proves the general dual adversary upper bound converting any feasible
finite-dimensional real dual adversary witness of cost `W` for a partial Boolean function
`f : D → Bool` (`D ⊆ {0, 1}^N`) into an explicit `Cslib.Quantum.run` quantum query algorithm
using at most `⌈6 max(W, 1)⌉ - 1` queries with two-sided error at most `1 / 6`.

## Main definitions

* `CslibFrontier.Quantum.DualAdversaryWitness`: a finite-dimensional real dual adversary witness
  of cost `W` for a partial Boolean function `(D, f)` on `BitString N`.

## Main results

* `CslibFrontier.Quantum.exists_quantum_algorithm_of_dualAdversaryWitness`: converts any dual
  adversary witness of cost `W` into a bounded-error quantum query algorithm using at most
  `Nat.ceil (6 * max W 1) - 1` queries.
-/

public section

namespace CslibFrontier.Quantum

open Cslib Cslib.BitString Cslib.Quantum Finset

/-- A finite-dimensional real **dual adversary witness** of cost `W` for a partial Boolean
function `f : BitString N → Bool` on promise domain `D ⊆ BitString N`. -/
structure DualAdversaryWitness {N : ℕ} (D : Set (BitString N)) (f : BitString N → Bool) where
  /-- Dimension of the witness Hilbert space `ℝ^{hdim}`. -/
  hdim : ℕ
  /-- Witness cost bound `W ≥ 0`. -/
  cost : ℝ
  /-- Nonnegativity of `cost`. -/
  cost_nonneg : 0 ≤ cost
  /-- Vectors `u_{x, j} ∈ ℝ^{hdim}` for `1`-inputs `x`. -/
  u : BitString N → Fin N → Fin hdim → ℝ
  /-- Vectors `v_{y, j} ∈ ℝ^{hdim}` for `0`-inputs `y`. -/
  v : BitString N → Fin N → Fin hdim → ℝ
  /-- Normalization on every `(1, 0)`-input pair in `D`. -/
  inner_eq_one : ∀ x ∈ D, f x = true → ∀ y ∈ D, f y = false →
    ∑ j : Fin N, (if x j ≠ y j then ∑ h : Fin hdim, u x j h * v y j h else 0) = 1
  /-- Squared-norm bound for `1`-inputs. -/
  u_norm_sq_le : ∀ x ∈ D, f x = true →
    ∑ j : Fin N, ∑ h : Fin hdim, u x j h ^ 2 ≤ cost
  /-- Squared-norm bound for `0`-inputs. -/
  v_norm_sq_le : ∀ y ∈ D, f y = false →
    ∑ j : Fin N, ∑ h : Fin hdim, v y j h ^ 2 ≤ cost

/-! ### Helper linear isometries and reflections on `EuclideanSpace ℂ ι` -/

private noncomputable def permIsometry {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun ψ => WithLp.toLp 2 fun p => ψ.ofLp (e.symm p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' ψ := by
    have h : ‖WithLp.toLp 2 (fun p => ψ.ofLp (e.symm p))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm (fun p => ‖ψ.ofLp p‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem permIsometry_apply {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (ψ : EuclideanSpace ℂ ι) (p : ι) :
    (permIsometry e ψ).ofLp p = ψ.ofLp (e.symm p) := by
  rfl

private theorem permIsometry_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
    (p : ι) : permIsometry e (ket p) = ket (e p) := by
  ext q
  simp only [permIsometry_apply, ket_apply]
  by_cases h : q = e p
  · subst h; simp
  · have h' : e.symm q ≠ p := fun hs => h ((e.symm_apply_eq).mp hs)
    simp [h, h']

private noncomputable def diagIsometry {ι : Type*} [Fintype ι] (d : ι → ℂ)
    (hd : ∀ p, ‖d p‖ = 1) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun ψ => WithLp.toLp 2 fun p => d p * ψ.ofLp p
      map_add' := fun ψ φ => by ext p; simp [mul_add]
      map_smul' := fun c ψ => by ext p; simp; ring }
  norm_map' ψ := by
    have h : ‖WithLp.toLp 2 (fun p => d p * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => by simp [hd p]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem diagIsometry_apply {ι : Type*} [Fintype ι] (d : ι → ℂ) (hd : ∀ p, ‖d p‖ = 1)
    (ψ : EuclideanSpace ℂ ι) (p : ι) :
    (diagIsometry d hd ψ).ofLp p = d p * ψ.ofLp p := by
  rfl

private theorem ofLp_add {ι : Type*} (x y : EuclideanSpace ℂ ι) (p : ι) :
    (x + y).ofLp p = x.ofLp p + y.ofLp p := rfl

private theorem ofLp_sub {ι : Type*} (x y : EuclideanSpace ℂ ι) (p : ι) :
    (x - y).ofLp p = x.ofLp p - y.ofLp p := rfl

private theorem ofLp_smul {ι : Type*} (a : ℂ) (x : EuclideanSpace ℂ ι) (p : ι) :
    (a • x).ofLp p = a * x.ofLp p := rfl

private theorem ofLp_sum {ι α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι) (p : ι) :
    (∑ a ∈ s, f a).ofLp p = ∑ a ∈ s, (f a).ofLp p := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ofLp_add, ih]

private theorem inner_reflection_selfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x y : E) :
    inner ℂ (K.reflection x) y = inner ℂ x (K.reflection y) := by
  have hproj : inner ℂ (K.starProjection x) y = inner ℂ x (K.starProjection y) := by
    have hx : x = K.starProjection x + (x - K.starProjection x) := by abel
    have hy : y = K.starProjection y + (y - K.starProjection y) := by abel
    have h1 : inner ℂ (K.starProjection x) (y - K.starProjection y) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem x)
        (Submodule.sub_starProjection_mem_orthogonal y)
    have h2 : inner ℂ (x - K.starProjection x) (K.starProjection y) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem y)
        (Submodule.sub_starProjection_mem_orthogonal x)
    calc inner ℂ (K.starProjection x) y
        = inner ℂ (K.starProjection x) (K.starProjection y + (y - K.starProjection y)) := by
            rw [← hy]
      _ = inner ℂ (K.starProjection x) (K.starProjection y) := by
            rw [inner_add_right, h1, add_zero]
      _ = inner ℂ (K.starProjection x + (x - K.starProjection x)) (K.starProjection y) := by
            rw [inner_add_left, h2, add_zero]
      _ = inner ℂ x (K.starProjection y) := by rw [← hx]
  rw [Submodule.reflection_apply, Submodule.reflection_apply, inner_sub_left, inner_sub_right]
  simp_rw [← Nat.cast_smul_eq_nsmul ℂ 2]
  rw [inner_smul_left, inner_smul_right, hproj]
  simp [map_ofNat]

private theorem reflection_orthogonal_map_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hreal : (inner ℂ u e).im = 0) :
    (ℂ ∙ (u - e))ᗮ.reflection e = u := by
  by_cases hue : u = e
  · subst hue
    simp [Submodule.reflection_mem_subspace_eq_self]
  have hv_ne : u - e ≠ 0 := sub_ne_zero.mpr hue
  have hre : inner ℂ (u - e) e = ((inner ℂ u e).re - 1 : ℂ) := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, he]
    apply Complex.ext
    · simp
    · simp [hreal]
  have hnorm_sqR : ‖u - e‖ ^ 2 = 2 * (1 - (inner ℂ u e).re) := by
    have h1 : ‖u - e‖ ^ 2 = ‖u‖ ^ 2 - 2 * (inner ℂ u e).re + ‖e‖ ^ 2 := by
      have := @norm_sub_sq ℂ E _ _ _ u e
      simpa only [RCLike.inner_apply, RCLike.re_to_complex] using this
    rw [hu, he] at h1
    linarith
  have hnorm_sq : ((‖u - e‖ : ℂ) ^ 2) = (2 * (1 - (inner ℂ u e).re) : ℂ) := by
    have := congrArg Complex.ofReal hnorm_sqR
    simpa using this
  have hden_ne : (1 - (inner ℂ u e).re : ℂ) ≠ 0 := by
    intro h0
    have hns : ((‖u - e‖ : ℂ) ^ 2) = 0 := by rw [hnorm_sq, h0, mul_zero]
    have hnsR : ‖u - e‖ ^ 2 = 0 := by exact_mod_cast hns
    have hn0 : ‖u - e‖ = 0 := sq_eq_zero_iff.mp hnsR
    exact hv_ne (norm_eq_zero.mp hn0)
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hre]
  change -(2 • (((inner ℂ u e).re - 1 : ℂ) / ((‖u - e‖ : ℂ) ^ 2)) • (u - e) - e) = u
  rw [hnorm_sq]
  have hcoeff : (2 : ℂ) * (((inner ℂ u e).re - 1 : ℂ) / (2 * (1 - (inner ℂ u e).re : ℂ))) = -1 := by
    field_simp [hden_ne]
    ring
  have hsmul : (2 : ℂ) • ((((inner ℂ u e).re - 1 : ℂ) / (2 * (1 - (inner ℂ u e).re : ℂ))) •
      (u - e)) = -(u - e) := by
    rw [smul_smul, hcoeff, neg_one_smul]
  rw [show (2 : ℕ) • ((((inner ℂ u e).re - 1 : ℂ) / (2 * (1 - (inner ℂ u e).re : ℂ))) •
      (u - e)) = (2 : ℂ) • ((((inner ℂ u e).re - 1 : ℂ) / (2 * (1 - (inner ℂ u e).re : ℂ))) •
      (u - e)) by rw [← Nat.cast_smul_eq_nsmul ℂ 2]; norm_num]
  rw [hsmul]
  abel

/-! ### Core walk space, Szegedy walk operators, and spectral bounds -/

private abbrev WalkIdx (N hdim : ℕ) := Option (Fin N × Bool × Fin hdim)

private abbrev WalkSpace (N hdim : ℕ) := EuclideanSpace ℂ (WalkIdx N hdim)

private noncomputable def walkRz {N : ℕ} (hdim : ℕ) (z : BitString N) :
    WalkSpace N hdim ≃ₗᵢ[ℂ] WalkSpace N hdim where
  toLinearEquiv :=
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        match p with
        | none => ψ.ofLp none
        | some (j, b, h) => (if b = z j then (1 : ℂ) else -1) * ψ.ofLp (some (j, b, h))
      invFun := fun ψ => WithLp.toLp 2 fun p =>
        match p with
        | none => ψ.ofLp none
        | some (j, b, h) => (if b = z j then (1 : ℂ) else -1) * ψ.ofLp (some (j, b, h))
      map_add' := fun ψ φ => by
        ext p; cases p with
        | none => rfl
        | some q =>
          rcases q with ⟨j, b, h⟩
          simp only [ofLp_add, mul_add]
      map_smul' := fun a ψ => by
        ext p; cases p with
        | none => rfl
        | some q =>
          rcases q with ⟨j, b, h⟩
          simp only [ofLp_smul, RingHom.id_apply]
          ring
      left_inv := fun ψ => by
        ext p; cases p with
        | none => rfl
        | some q => rcases q with ⟨j, b, h⟩; dsimp; split_ifs <;> simp
      right_inv := fun ψ => by
        ext p; cases p with
        | none => rfl
        | some q => rcases q with ⟨j, b, h⟩; dsimp; split_ifs <;> simp }
  norm_map' := fun ψ => by
    have h : ‖WithLp.toLp 2 (fun p : WalkIdx N hdim =>
        match p with
        | none => ψ.ofLp none
        | some (j, b, h) => (if b = z j then (1 : ℂ) else -1) * ψ.ofLp (some (j, b, h)))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun p _ => by
        cases p with
        | none => rfl
        | some q => rcases q with ⟨j, b, h⟩; dsimp; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private noncomputable def walkUz {N hdim : ℕ} (BSub : Submodule ℂ (WalkSpace N hdim))
    (z : BitString N) : WalkSpace N hdim ≃ₗᵢ[ℂ] WalkSpace N hdim :=
  BSubᗮ.reflection.trans (walkRz hdim z)

private noncomputable def walkSM {N hdim : ℕ} (BSub : Submodule ℂ (WalkSpace N hdim))
    (M : ℕ) (z : BitString N) (ψ : WalkSpace N hdim) : WalkSpace N hdim :=
  ((1 / (2 * (M : ℝ)) : ℝ) : ℂ) •
    ∑ m : Fin M, (((walkUz BSub z) ^ m.1) ψ + (((walkUz BSub z).symm) ^ m.1) ψ)

private theorem dualAdversary_walk_bounds {N : ℕ} {D : Set (BitString N)} {f : BitString N → Bool}
    (w : DualAdversaryWitness D f) :
    ∃ BSub : Submodule ℂ (WalkSpace N w.hdim),
      (∀ x ∈ D, f x = true →
        5 / 6 ≤ ‖walkSM BSub (Nat.ceil (6 * max w.cost 1)) x (ket none)‖ ^ 2) ∧
      (∀ y ∈ D, f y = false →
        ‖walkSM BSub (Nat.ceil (6 * max w.cost 1)) y (ket none)‖ ^ 2 ≤ 1 / 6) := by
  classical
  let W' : ℝ := max w.cost 1
  have hW'_ge1 : 1 ≤ W' := le_max_right _ _
  have hW'_pos : 0 < W' := by linarith
  have hw_le_W' : w.cost ≤ W' := le_max_left _ _
  let M : ℕ := Nat.ceil (6 * W')
  have hM_ge6 : 6 ≤ M := by
    have : (6 : ℝ) ≤ 6 * W' := by linarith
    have hle : 6 * W' ≤ (M : ℝ) := Nat.le_ceil (6 * W')
    have : (6 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : 0 < M := by omega
  let ket0 : WalkSpace N w.hdim := ket (none : WalkIdx N w.hdim)
  let c : ℝ := 5
  have hcW_pos : 0 < c * W' := by dsimp [c]; positivity
  let αVec : BitString N → WalkSpace N w.hdim := fun x =>
    ket0 + ((√(c * W'))⁻¹ : ℂ) •
      ∑ j : Fin N, ∑ h : Fin w.hdim, (w.u x j h : ℂ) • ket (some (j, x j, h))
  let βVec : BitString N → WalkSpace N w.hdim := fun y =>
    ket0 - (√(c * W') : ℂ) •
      ∑ j : Fin N, ∑ h : Fin w.hdim, (w.v y j h : ℂ) • ket (some (j, !y j, h))
  have hα_ofLp : ∀ (x : BitString N) (p : WalkIdx N w.hdim), (αVec x).ofLp p =
      match p with
      | none => 1
      | some (j, b, h) => if b = x j then ((√(c * W'))⁻¹ : ℂ) * (w.u x j h : ℂ) else 0 := by
    intro x p
    cases p with
    | none =>
      simp only [αVec, ket0, ofLp_add, ofLp_smul, ofLp_sum, ket_apply, ↓reduceIte, reduceCtorEq,
        mul_zero, sum_const_zero, add_zero]
    | some q =>
      rcases q with ⟨j, b, h⟩
      simp only [αVec, ket0, ofLp_add, ofLp_smul, ofLp_sum, ket_apply, reduceCtorEq, ↓reduceIte,
        zero_add]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single h]
        · by_cases hb : b = x j
          · subst hb; simp
          · simp [hb]
        · intro h' _ hne; simp [hne.symm]
        · intro hnot; exact (hnot (mem_univ h)).elim
      · intro j' _ hne
        refine sum_eq_zero fun h' _ => by simp [hne.symm]
      · intro hnot; exact (hnot (mem_univ j)).elim
  have hβ_ofLp : ∀ (y : BitString N) (p : WalkIdx N w.hdim), (βVec y).ofLp p =
      match p with
      | none => 1
      | some (j, b, h) => if b = !y j then -(√(c * W') : ℂ) * (w.v y j h : ℂ) else 0 := by
    intro y p
    cases p with
    | none =>
      simp only [βVec, ket0, ofLp_sub, ofLp_smul, ofLp_sum, ket_apply, ↓reduceIte, reduceCtorEq,
        mul_zero, sum_const_zero, sub_zero]
    | some q =>
      rcases q with ⟨j, b, h⟩
      simp only [βVec, ket0, ofLp_sub, ofLp_smul, ofLp_sum, ket_apply, reduceCtorEq, ↓reduceIte,
        zero_sub]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single h]
        · by_cases hb : b = !y j
          · subst hb; simp [neg_mul]
          · simp [hb]
        · intro h' _ hne; simp [hne.symm]
        · intro hnot; exact (hnot (mem_univ h)).elim
      · intro j' _ hne
        refine sum_eq_zero fun h' _ => by simp [hne.symm]
      · intro hnot; exact (hnot (mem_univ j)).elim
  have hα_ortho_β : ∀ x ∈ D, f x = true → ∀ y ∈ D, f y = false →
      inner ℂ (βVec y) (αVec x) = 0 := by
    intro x hxD hfx y hyD hfy
    rw [PiLp.inner_apply, Fintype.sum_option]
    simp only [RCLike.inner_apply, hα_ofLp, hβ_ofLp, map_one, mul_one]
    have hsum_some : ∑ q : Fin N × Bool × Fin w.hdim,
        (if q.2.1 = x q.1 then ((√(c * W'))⁻¹ : ℂ) * (w.u x q.1 q.2.2 : ℂ) else 0) *
        starRingEnd ℂ
          (if q.2.1 = !y q.1 then -(√(c * W') : ℂ) * (w.v y q.1 q.2.2 : ℂ) else 0) = -1 := by
      rw [Fintype.sum_prod_type]
      have hinner := w.inner_eq_one x hxD hfx y hyD hfy
      have hinnerC : (∑ j : Fin N,
          (if x j ≠ y j then ∑ h : Fin w.hdim, (w.u x j h : ℂ) * (w.v y j h : ℂ) else 0)) = 1 := by
        have hcast := congrArg Complex.ofReal hinner
        simpa [Complex.ofReal_sum, apply_ite Complex.ofReal] using hcast
      have hneg1 : -(∑ j : Fin N,
          (if x j ≠ y j then ∑ h : Fin w.hdim, (w.u x j h : ℂ) * (w.v y j h : ℂ) else 0)) = -1 := by
        rw [hinnerC]
      rw [← hneg1, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hsr : (√(c * W') : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hcW_pos).ne'
      by_cases hxy : x j = y j
      · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte, neg_zero]
        cases y j <;> simp
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, ← sum_neg_distrib]
        cases hxj : x j <;> cases hyj : y j
        · exact (hxy (hxj.trans hyj.symm)).elim
        · simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, zero_mul, sum_const_zero,
            zero_add, map_neg, map_mul, Complex.conj_ofReal]
          refine sum_congr rfl fun h _ => ?_
          have hinv : ((√(c * W'))⁻¹ : ℂ) * (√(c * W') : ℂ) = 1 := inv_mul_cancel₀ hsr
          linear_combination (-(w.u x j h : ℂ) * (w.v y j h : ℂ)) * hinv
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_mul, sum_const_zero,
            add_zero, map_neg, map_mul, Complex.conj_ofReal]
          refine sum_congr rfl fun h _ => ?_
          have hinv : ((√(c * W'))⁻¹ : ℂ) * (√(c * W') : ℂ) = 1 := inv_mul_cancel₀ hsr
          linear_combination (-(w.u x j h : ℂ) * (w.v y j h : ℂ)) * hinv
        · exact (hxy (hxj.trans hyj.symm)).elim
    rw [hsum_some, add_neg_cancel]
  have hα_norm_sq : ∀ x ∈ D, f x = true → ‖αVec x‖ ^ 2 ≤ 1 + 1 / c := by
    intro x hxD hfx
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    have h0 : ‖(αVec x).ofLp none‖ ^ 2 = 1 := by simp [hα_ofLp]
    rw [h0, Fintype.sum_prod_type]
    have hj : ∀ j : Fin N, ∑ q : Bool × Fin w.hdim, ‖(αVec x).ofLp (some (j, q))‖ ^ 2 =
        (c * W')⁻¹ * ∑ h : Fin w.hdim, w.u x j h ^ 2 := by
      intro j
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [hα_ofLp]
      cases x j
      · simp only [Bool.true_eq_false, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
          sum_const_zero, zero_add, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hcW_pos.le, ← mul_sum]
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
          sum_const_zero, add_zero, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hcW_pos.le, ← mul_sum]
    rw [sum_congr rfl fun j _ => hj j, ← mul_sum]
    have hu := (w.u_norm_sq_le x hxD hfx).trans hw_le_W'
    calc 1 + (c * W')⁻¹ * ∑ j : Fin N, ∑ h : Fin w.hdim, w.u x j h ^ 2
        ≤ 1 + (c * W')⁻¹ * W' := by gcongr
      _ = 1 + 1 / c := by
          have : (c * W')⁻¹ * W' = 1 / c := by
            field_simp [hW'_pos.ne', (by dsimp [c]; norm_num : c ≠ 0)]
          rw [this]
  have hβ_norm_sq : ∀ y ∈ D, f y = false → ‖βVec y‖ ^ 2 ≤ 1 + c * W' ^ 2 := by
    intro y hyD hfy
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    have h0 : ‖(βVec y).ofLp none‖ ^ 2 = 1 := by simp [hβ_ofLp]
    rw [h0, Fintype.sum_prod_type]
    have hj : ∀ j : Fin N, ∑ q : Bool × Fin w.hdim, ‖(βVec y).ofLp (some (j, q))‖ ^ 2 =
        (c * W') * ∑ h : Fin w.hdim, w.v y j h ^ 2 := by
      intro j
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [hβ_ofLp]
      cases y j
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, norm_zero,
          zero_pow two_ne_zero, sum_const_zero, add_zero, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hcW_pos.le, ← mul_sum]
      · simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, norm_zero,
          zero_pow two_ne_zero, sum_const_zero, zero_add, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hcW_pos.le, ← mul_sum]
    rw [sum_congr rfl fun j _ => hj j, ← mul_sum]
    have hv := (w.v_norm_sq_le y hyD hfy).trans hw_le_W'
    calc 1 + c * W' * ∑ j : Fin N, ∑ h : Fin w.hdim, w.v y j h ^ 2
        ≤ 1 + c * W' * W' := by gcongr
      _ = 1 + c * W' ^ 2 := by ring
  let BSub : Submodule ℂ (WalkSpace N w.hdim) :=
    Submodule.span ℂ {v | ∃ y ∈ D, f y = false ∧ v = βVec y}
  refine ⟨BSub, ?_, ?_⟩
  · intro x hxD hfx
    have hα_mem : αVec x ∈ BSubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction
        (p := fun v _ => inner ℂ v (αVec x) = 0) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨y, hyD, hfy, rfl⟩
        exact hα_ortho_β x hxD hfx y hyD hfy
      · simp
      · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
      · intro a u _ hu; rw [inner_smul_left, hu, mul_zero]
    have hRA_α : BSubᗮ.reflection (αVec x) = αVec x :=
      Submodule.reflection_mem_subspace_eq_self hα_mem
    have hRx_α : walkRz w.hdim x (αVec x) = αVec x := by
      ext p
      cases p with
      | none => rfl
      | some q =>
        rcases q with ⟨j, b, h⟩
        simp only [walkRz, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp]
        by_cases hb : b = x j
        · simp [hb]
        · have h0 : (αVec x).ofLp (some (j, b, h)) = 0 := by simp [hα_ofLp, hb]
          simp [h0]
    have hUx_α : walkUz BSub x (αVec x) = αVec x := by simp [walkUz, hRA_α, hRx_α]
    have hUx_symm_α : (walkUz BSub x).symm (αVec x) = αVec x := by
      have := congrArg (walkUz BSub x).symm hUx_α
      simpa using this.symm
    have hpow_α : ∀ m : ℕ, ((walkUz BSub x) ^ m) (αVec x) = αVec x := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        exact (congrArg (walkUz BSub x) ih).trans hUx_α
    have hpow_symm_α : ∀ m : ℕ, (((walkUz BSub x).symm) ^ m) (αVec x) = αVec x := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ']
        exact (congrArg (walkUz BSub x).symm ih).trans hUx_symm_α
    have hinner_pow : ∀ m : ℕ,
        inner ℂ (αVec x) (((walkUz BSub x) ^ m) ket0) = 1 ∧
        inner ℂ (αVec x) ((((walkUz BSub x).symm) ^ m) ket0) = 1 := by
      have hα0 : inner ℂ (αVec x) ket0 = 1 := by
        rw [PiLp.inner_apply, Fintype.sum_option]
        simp only [RCLike.inner_apply, ket0, ket_apply, ↓reduceIte, reduceCtorEq, zero_mul,
          sum_const_zero, add_zero, one_mul, hα_ofLp, map_one]
      intro m
      constructor
      · have h1 := ((walkUz BSub x) ^ m).inner_map_map (((walkUz BSub x).symm ^ m) (αVec x)) ket0
        have hinv : ((walkUz BSub x) ^ m) (((walkUz BSub x).symm ^ m) (αVec x)) = αVec x := by
          rw [hpow_symm_α, hpow_α]
        rw [hinv, hpow_symm_α] at h1
        exact h1.trans hα0
      · have h1 := (((walkUz BSub x).symm) ^ m).inner_map_map (((walkUz BSub x) ^ m) (αVec x)) ket0
        have hinv : (((walkUz BSub x).symm) ^ m) (((walkUz BSub x) ^ m) (αVec x)) = αVec x := by
          rw [hpow_α, hpow_symm_α]
        rw [hinv, hpow_α] at h1
        exact h1.trans hα0
    have hinner_SM : inner ℂ (αVec x) (walkSM BSub M x ket0) = 1 := by
      simp only [walkSM, inner_smul_right, inner_sum, inner_add_right]
      have hsum : ∑ m : Fin M, (inner ℂ (αVec x) (((walkUz BSub x) ^ m.1) ket0) +
          inner ℂ (αVec x) ((((walkUz BSub x).symm) ^ m.1) ket0)) = 2 * (M : ℂ) := by
        have hterm : ∀ m : Fin M,
            inner ℂ (αVec x) (((walkUz BSub x) ^ m.1) ket0) +
              inner ℂ (αVec x) ((((walkUz BSub x).symm) ^ m.1) ket0) = 2 := fun m => by
          rw [(hinner_pow m.1).1, (hinner_pow m.1).2]; norm_num
        rw [sum_congr rfl fun m _ => hterm m, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]
      rw [hsum]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      push_cast; field_simp [hM0]
    have hcs : 1 ≤ ‖αVec x‖ * ‖walkSM BSub M x ket0‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (αVec x) (walkSM BSub M x ket0)
      rwa [hinner_SM, norm_one] at this
    have hsq : 1 ≤ ‖αVec x‖ ^ 2 * ‖walkSM BSub M x ket0‖ ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hcs 2
      simpa [mul_pow] using this
    have hα_bd := hα_norm_sq x hxD hfx
    dsimp [c] at hα_bd
    nlinarith [sq_nonneg ‖walkSM BSub M x ket0‖]
  · intro y hyD hfy
    have hβ_mem : βVec y ∈ BSub := Submodule.subset_span ⟨y, hyD, hfy, rfl⟩
    have hRA_β : BSubᗮ.reflection (βVec y) = -βVec y :=
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hβ_mem
    have htwo_ket0 : βVec y - walkUz BSub y (βVec y) = (2 : ℂ) • ket0 := by
      have hUy_β : walkUz BSub y (βVec y) = -(walkRz w.hdim y (βVec y)) := by
        simp [walkUz, hRA_β, map_neg]
      rw [hUy_β, sub_neg_eq_add]
      ext p
      cases p with
      | none =>
        simp only [ofLp_add, ofLp_smul, walkRz, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, hβ_ofLp, ket0, ket_apply, ↓reduceIte, mul_one]
        norm_num
      | some q =>
        rcases q with ⟨j, b, h⟩
        simp only [ofLp_add, ofLp_smul, walkRz, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, ket0, ket_apply, reduceCtorEq, ↓reduceIte, mul_zero]
        by_cases hb : b = !y j
        · have hne : b ≠ y j := by rw [hb]; cases y j <;> decide
          simp [hne]
        · have h0 : (βVec y).ofLp (some (j, b, h)) = 0 := by simp [hβ_ofLp, hb]
          simp [h0]
    have htel1 : ∑ m : Fin M, ((walkUz BSub y) ^ m.1) ((2 : ℂ) • ket0) =
        βVec y - ((walkUz BSub y) ^ M) (βVec y) := by
      rw [← htwo_ket0, Fin.sum_univ_eq_sum_range (fun m =>
        ((walkUz BSub y) ^ m) (βVec y - walkUz BSub y (βVec y)))]
      have hstep : ∀ m : ℕ, ((walkUz BSub y) ^ m) (βVec y - walkUz BSub y (βVec y)) =
          ((walkUz BSub y) ^ m) (βVec y) - ((walkUz BSub y) ^ (m + 1)) (βVec y) := fun m => by
        rw [map_sub]
        congr 1
      rw [sum_congr rfl fun m _ => hstep m]
      have := Finset.sum_range_sub' (fun m => ((walkUz BSub y) ^ m) (βVec y)) M
      simpa using this
    have htel2 : ∑ m : Fin M, (((walkUz BSub y).symm) ^ m.1) ((2 : ℂ) • ket0) =
        (((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y) := by
      rw [← htwo_ket0, Fin.sum_univ_eq_sum_range (fun m =>
        (((walkUz BSub y).symm) ^ m) (βVec y - walkUz BSub y (βVec y)))]
      have hstep : ∀ m : ℕ, (((walkUz BSub y).symm) ^ m) (βVec y - walkUz BSub y (βVec y)) =
          (((walkUz BSub y).symm) ^ m) (βVec y) -
            (if m = 0 then walkUz BSub y (βVec y)
              else (((walkUz BSub y).symm) ^ (m - 1)) (βVec y)) := fun m => by
        rw [map_sub]
        congr 1
        cases m with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          change (((walkUz BSub y).symm) ^ (m + 1)) (walkUz BSub y (βVec y)) =
            (((walkUz BSub y).symm) ^ m) (βVec y)
          rw [pow_succ]
          change (((walkUz BSub y).symm) ^ m) ((walkUz BSub y).symm (walkUz BSub y (βVec y))) = _
          simp
      have hsum_rec : ∀ k : ℕ, 1 ≤ k →
          ∑ m ∈ range k, (((walkUz BSub y).symm) ^ m) (βVec y - walkUz BSub y (βVec y)) =
          (((walkUz BSub y).symm) ^ (k - 1)) (βVec y) - walkUz BSub y (βVec y) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [sum_range_succ, ih, hstep k]
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte, Nat.add_sub_cancel]
          abel
      exact hsum_rec M hM_pos
    have htwo_SM : (2 : ℂ) • walkSM BSub M y ket0 =
        ((1 / (2 * (M : ℝ)) : ℝ) : ℂ) •
          ((βVec y - ((walkUz BSub y) ^ M) (βVec y)) +
           ((((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y))) := by
      dsimp [walkSM]
      rw [smul_comm, smul_sum]
      congr 1
      simp_rw [smul_add, ← map_smul]
      rw [sum_add_distrib, htel1, htel2]
    have hnorm_le : ‖walkSM BSub M y ket0‖ ≤ ‖βVec y‖ / (M : ℝ) := by
      have h1 : 2 * ‖walkSM BSub M y ket0‖ =
          (1 / (2 * (M : ℝ))) * ‖(βVec y - ((walkUz BSub y) ^ M) (βVec y)) +
            ((((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y))‖ := by
        have h0 := congrArg norm htwo_SM
        calc 2 * ‖walkSM BSub M y ket0‖ = ‖(2 : ℂ) • walkSM BSub M y ket0‖ := by
              conv_rhs => rw [norm_smul, Complex.norm_ofNat]
          _ = ‖((1 / (2 * (M : ℝ)) : ℝ) : ℂ) •
                ((βVec y - ((walkUz BSub y) ^ M) (βVec y)) +
                  ((((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y)))‖ := h0
          _ = (1 / (2 * (M : ℝ))) * ‖(βVec y - ((walkUz BSub y) ^ M) (βVec y)) +
                ((((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y))‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖(βVec y - ((walkUz BSub y) ^ M) (βVec y)) +
          ((((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y))‖ ≤
          4 * ‖βVec y‖ := by
        calc _ ≤ ‖βVec y - ((walkUz BSub y) ^ M) (βVec y)‖ +
                ‖(((walkUz BSub y).symm) ^ (M - 1)) (βVec y) - walkUz BSub y (βVec y)‖ :=
              norm_add_le _ _
          _ ≤ (‖βVec y‖ + ‖((walkUz BSub y) ^ M) (βVec y)‖) +
                (‖(((walkUz BSub y).symm) ^ (M - 1)) (βVec y)‖ + ‖walkUz BSub y (βVec y)‖) :=
              add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
          _ = 4 * ‖βVec y‖ := by
              rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
                LinearIsometryEquiv.norm_map]; ring
      have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hle2 : 2 * ‖walkSM BSub M y ket0‖ ≤ (1 / (2 * (M : ℝ))) * (4 * ‖βVec y‖) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left htri (by positivity)
      have heq : (1 / (2 * (M : ℝ))) * (4 * ‖βVec y‖) = 2 * (‖βVec y‖ / (M : ℝ)) := by
        field_simp [hM_posR.ne']; ring
      linarith
    have hsq : ‖walkSM BSub M y ket0‖ ^ 2 ≤ ‖βVec y‖ ^ 2 / (M : ℝ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hβ_bd := hβ_norm_sq y hyD hfy
    have hM_sq : 6 * (1 + c * W' ^ 2) ≤ (M : ℝ) ^ 2 := by
      have h6W : 6 * W' ≤ (M : ℝ) := Nat.le_ceil (6 * W')
      have : (6 * W') ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h6W 2
      dsimp [c]; nlinarith
    have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    calc ‖walkSM BSub M y ket0‖ ^ 2 ≤ ‖βVec y‖ ^ 2 / (M : ℝ) ^ 2 := hsq
      _ ≤ (1 + c * W' ^ 2) / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right hβ_bd hM2_pos.le
      _ ≤ 1 / 6 := by rw [div_le_div_iff₀ hM2_pos (by norm_num)]; linarith

/-! ### Realizing the averaged Szegedy walk as a `Cslib.Quantum.run` algorithm -/

private theorem walk_to_quantum_algorithm {N hdim M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M)
    (BSub : Submodule ℂ (WalkSpace N hdim)) :
    ∃ (Wsp : Type) (_ : Fintype Wsp) (U : ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp)
      (ψ₀ : State N Wsp) (S_acc : Finset (Fin N × Bool × Wsp)),
      ‖ψ₀‖ = 1 ∧
      ∀ z : BitString N, measureProb (run U ψ₀ z (M - 1)) S_acc =
        ‖walkSM BSub M z (ket none)‖ ^ 2 := by
  classical
  have hM_pos : 0 < M := by omega
  let T : ℕ := M - 1
  have hT_pos : 1 ≤ T := by dsimp [T]; omega
  have hT_eq : T + 1 = M := by dsimp [T]; omega
  let j₀ : Fin N := ⟨0, hN⟩
  let ket0 : WalkSpace N hdim := ket (none : WalkIdx N hdim)
  let RA : WalkSpace N hdim ≃ₗᵢ[ℂ] WalkSpace N hdim := BSubᗮ.reflection
  let Ctrl := Bool × Fin M
  let ctrl₀ : Ctrl := (false, ⟨0, hM_pos⟩)
  let Wsp := Ctrl × (Unit ⊕ (Bool × Fin hdim))
  let embed : Ctrl × WalkIdx N hdim → Fin N × Bool × Wsp := fun ⟨ctrl, k⟩ =>
    match k with
    | none => (j₀, false, (ctrl, Sum.inl ()))
    | some (j, b, h) => (j, false, (ctrl, Sum.inr (b, h)))
  have hembed_inj : Function.Injective embed := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
    rcases k₁ with _ | ⟨j₁, b₁, h₁⟩ <;> rcases k₂ with _ | ⟨j₂, b₂, h₂⟩
    · simp only [embed, Prod.mk.injEq] at h
      exact Prod.ext (Prod.mk.inj h.2.2).1 rfl
    · simp only [embed, Prod.mk.injEq] at h
      cases (Prod.mk.inj h.2.2).2
    · simp only [embed, Prod.mk.injEq] at h
      cases (Prod.mk.inj h.2.2).2
    · simp only [embed, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -, h'⟩
      rcases Prod.mk.inj h' with ⟨rfl, h''⟩
      rcases Prod.mk.inj (Sum.inr.inj h'') with ⟨rfl, rfl⟩
      rfl
  let embedVec : Ctrl → WalkSpace N hdim →ₗᵢ[ℂ] State N Wsp := fun ctrl =>
    { toLinearMap :=
        { toFun := fun ψ => ∑ k : WalkIdx N hdim, ψ.ofLp k • ket (embed (ctrl, k))
          map_add' := fun ψ φ => by
            simp only [ofLp_add, add_smul, sum_add_distrib]
          map_smul' := fun a ψ => by
            simp only [ofLp_smul, mul_smul, smul_sum, RingHom.id_apply] }
      norm_map' := fun ψ => by
        have horth : Orthonormal ℂ (fun k : WalkIdx N hdim => ket (embed (ctrl, k))) := by
          rw [orthonormal_iff_ite]
          intro k₁ k₂
          by_cases hk : k₁ = k₂
          · subst hk; simp [inner_self_eq_norm_sq_to_K]
          · have hne : embed (ctrl, k₁) ≠ embed (ctrl, k₂) :=
              fun h => hk (Prod.mk.inj (hembed_inj h)).2
            simp only [hk, ↓reduceIte, PiLp.inner_apply, ket_apply]
            refine sum_eq_zero fun p _ => by
              by_cases h1 : p = embed (ctrl, k₁)
              · subst h1; simp [hne]
              · simp [h1]
        have hsq : ‖∑ k : WalkIdx N hdim, ψ.ofLp k • ket (embed (ctrl, k))‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [← @inner_self_eq_norm_sq ℂ, horth.inner_sum, EuclideanSpace.norm_sq_eq]
          simp only [map_sum, RCLike.conj_mul]
          refine sum_congr rfl fun k _ => by norm_cast
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hembedVec_ortho : ∀ {c₁ c₂ : Ctrl}, c₁ ≠ c₂ → ∀ ψ φ : WalkSpace N hdim,
      inner ℂ (embedVec c₁ ψ) (embedVec c₂ φ) = 0 := by
    intro c₁ c₂ hc ψ φ
    simp only [embedVec, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine sum_eq_zero fun k₂ _ => mul_eq_zero_of_right _ (sum_eq_zero fun k₁ _ => ?_)
    have hne : embed (c₁, k₁) ≠ embed (c₂, k₂) :=
      fun h => hc (Prod.mk.inj (hembed_inj h)).1
    have h0 : inner ℂ (ket (embed (c₁, k₁))) (ket (embed (c₂, k₂))) = 0 := by
      simp only [PiLp.inner_apply, ket_apply]
      refine sum_eq_zero fun p _ => by
        by_cases h1 : p = embed (c₁, k₁)
        · subst h1; simp [hne]
        · simp [h1]
    rw [h0, mul_zero]
  let togglePerm : ℕ → Equiv.Perm (Fin N × Bool × Wsp) := fun s =>
    { toFun := fun p => match p.2.2.2 with
        | Sum.inl () => p
        | Sum.inr _ => if s < p.2.2.1.2.1 then (p.1, !p.2.1, p.2.2) else p
      invFun := fun p => match p.2.2.2 with
        | Sum.inl () => p
        | Sum.inr _ => if s < p.2.2.1.2.1 then (p.1, !p.2.1, p.2.2) else p
      left_inv := fun ⟨j, b, ctrl, tag⟩ => by
        cases tag with
        | inl u => cases u; rfl
        | inr bh => dsimp; split_ifs <;> simp
      right_inv := fun ⟨j, b, ctrl, tag⟩ => by
        cases tag with
        | inl u => cases u; rfl
        | inr bh => dsimp; split_ifs <;> simp }
  let toggleIso : ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp := fun s => permIsometry (togglePerm s)
  let diagSign : ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp := fun s =>
    diagIsometry (fun p : Fin N × Bool × Wsp =>
      match p.2.2.2 with
      | Sum.inl () => 1
      | Sum.inr (bit, _) => if s < p.2.2.1.2.1 ∧ bit then -1 else 1)
      (fun p => by
        rcases p with ⟨j, b, ctrl, tag⟩
        cases tag with
        | inl u => cases u; simp
        | inr bh => dsimp; split_ifs <;> simp)
  have hstep_Rz : ∀ (s : ℕ) (z : BitString N) (ctrl : Ctrl) (ψ : WalkSpace N hdim),
      toggleIso s (diagSign s (phaseOracle z (toggleIso s (embedVec ctrl ψ)))) =
        embedVec ctrl (if s < ctrl.2.1 then walkRz hdim z ψ else ψ) := by
    intro s z ctrl ψ
    simp only [embedVec, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      map_smul]
    by_cases hsm : s < ctrl.2.1
    · simp only [hsm, ↓reduceIte]
      refine sum_congr rfl fun k _ => ?_
      cases k with
      | none =>
        have h1 : toggleIso s (ket (embed (ctrl, none))) = ket (embed (ctrl, none)) := by
          rw [permIsometry_ket]; rfl
        have h2 : phaseOracle z (ket (embed (ctrl, none))) = ket (embed (ctrl, none)) := by
          ext p
          by_cases hp : p = embed (ctrl, none)
          · subst hp; simp [phaseOracle_apply, embed, ket_apply]
          · simp [phaseOracle_apply, ket_apply, hp]
        have h3 : diagSign s (ket (embed (ctrl, none))) = ket (embed (ctrl, none)) := by
          ext p
          simp only [diagSign, diagIsometry_apply, ket_apply]
          by_cases hp : p = embed (ctrl, none)
          · subst hp; simp [embed]
          · simp [hp]
        rw [h1, h2, h3, h1]; rfl
      | some q =>
        rcases q with ⟨j, bit, h⟩
        let p0 : Fin N × Bool × Wsp := embed (ctrl, some (j, bit, h))
        let p1 : Fin N × Bool × Wsp := (j, true, (ctrl, Sum.inr (bit, h)))
        have htp0 : togglePerm s p0 = p1 := by simp [togglePerm, p0, p1, embed, hsm]
        have htp1 : togglePerm s p1 = p0 := by simp [togglePerm, p0, p1, embed, hsm]
        have h1 : toggleIso s (ket p0) = ket p1 := by rw [permIsometry_ket, htp0]
        have h2 : phaseOracle z (ket p1) = (if z j then (-1 : ℂ) else 1) • ket p1 := by
          ext p; simp only [phaseOracle_apply, ket_apply, ofLp_smul]
          by_cases hp : p = p1
          · subst hp; simp [p1]
          · simp [hp]
        have h3 : diagSign s (ket p1) = (if bit then (-1 : ℂ) else 1) • ket p1 := by
          ext p; simp only [diagSign, diagIsometry_apply, ket_apply, ofLp_smul]
          by_cases hp : p = p1
          · subst hp; simp [p1, hsm]
          · simp [hp]
        have h4 : toggleIso s (ket p1) = ket p0 := by rw [permIsometry_ket, htp1]
        rw [h1, h2, map_smul, h3, map_smul, map_smul, h4, smul_smul, smul_smul]
        congr 1
        simp only [walkRz, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp]
        cases bit <;> cases z j <;> norm_num
    · simp only [hsm, ↓reduceIte]
      refine sum_congr rfl fun k _ => ?_
      have h1 : toggleIso s (ket (embed (ctrl, k))) = ket (embed (ctrl, k)) := by
        rw [permIsometry_ket]
        cases k with
        | none => rfl
        | some q => rcases q with ⟨j, bit, h⟩; simp [togglePerm, embed, hsm]
      have h2 : phaseOracle z (ket (embed (ctrl, k))) = ket (embed (ctrl, k)) := by
        ext p; simp only [phaseOracle_apply, ket_apply]
        by_cases hp : p = embed (ctrl, k)
        · subst hp; cases k <;> simp [embed]
        · simp [hp]
      have h3 : diagSign s (ket (embed (ctrl, k))) = ket (embed (ctrl, k)) := by
        ext p; simp only [diagSign, diagIsometry_apply, ket_apply]
        by_cases hp : p = embed (ctrl, k)
        · subst hp; cases k <;> simp [embed, hsm]
        · simp [hp]
      rw [h1, h2, h3, h1]
  let BBig : Bool → ℕ → Submodule ℂ (State N Wsp) := fun dirFlag s =>
    Submodule.span ℂ {v | ∃ (m : Fin M) (b : WalkSpace N hdim),
      s < m.1 ∧ b ∈ BSub ∧ v = embedVec (dirFlag, m) b}
  let ctrlRA : Bool → ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp := fun dirFlag s =>
    (BBig dirFlag s)ᗮ.reflection.toLinearIsometry
  have hctrlRA_apply : ∀ (dirFlag : Bool) (s : ℕ) (ctrl : Ctrl) (ψ : WalkSpace N hdim),
      ctrlRA dirFlag s (embedVec ctrl ψ) =
        embedVec ctrl (if ctrl.1 = dirFlag ∧ s < ctrl.2.1 then RA ψ else ψ) := by
    intro dirFlag s ctrl ψ
    by_cases hact : ctrl.1 = dirFlag ∧ s < ctrl.2.1
    · simp only [hact, and_self, ↓reduceIte]
      have hdecomp : ψ = BSub.starProjection ψ + (ψ - BSub.starProjection ψ) := by abel
      have h1mem : embedVec ctrl (BSub.starProjection ψ) ∈ BBig dirFlag s := by
        refine Submodule.subset_span ⟨ctrl.2, BSub.starProjection ψ, hact.2,
          Submodule.starProjection_apply_mem _ _, ?_⟩
        rcases ctrl with ⟨d, m⟩; rcases hact with ⟨rfl, _⟩; rfl
      have h2mem : embedVec ctrl (ψ - BSub.starProjection ψ) ∈ (BBig dirFlag s)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction
          (p := fun v _ => inner ℂ v (embedVec ctrl (ψ - BSub.starProjection ψ)) = 0)
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨m, b, -, hb, rfl⟩
          by_cases hcm : (dirFlag, m) = ctrl
          · rw [hcm, LinearIsometry.inner_map_map]
            exact Submodule.inner_right_of_mem_orthogonal hb
              (Submodule.sub_starProjection_mem_orthogonal ψ)
          · exact hembedVec_ortho hcm _ _
        · simp
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro a u _ hu; rw [inner_smul_left, hu, mul_zero]
      have hRA_split : RA ψ = (ψ - BSub.starProjection ψ) - BSub.starProjection ψ := by
        have h1 : RA (BSub.starProjection ψ) = -BSub.starProjection ψ :=
          Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
            (Submodule.starProjection_apply_mem _ _)
        have h2 : RA (ψ - BSub.starProjection ψ) = ψ - BSub.starProjection ψ :=
          Submodule.reflection_mem_subspace_eq_self
            (Submodule.sub_starProjection_mem_orthogonal ψ)
        conv_lhs => rw [hdecomp, map_add, h1, h2]
        abel
      have hbig1 : ctrlRA dirFlag s (embedVec ctrl (BSub.starProjection ψ)) =
          -embedVec ctrl (BSub.starProjection ψ) :=
        Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg h1mem
      have hbig2 : ctrlRA dirFlag s (embedVec ctrl (ψ - BSub.starProjection ψ)) =
          embedVec ctrl (ψ - BSub.starProjection ψ) :=
        Submodule.reflection_mem_subspace_eq_self h2mem
      conv_lhs => rw [hdecomp, map_add, map_add, hbig1, hbig2]
      simp only [hRA_split, map_sub]
      abel
    · simp only [hact, ↓reduceIte]
      have horth : embedVec ctrl ψ ∈ (BBig dirFlag s)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction
          (p := fun v _ => inner ℂ v (embedVec ctrl ψ) = 0) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨m, b, hsm, -, rfl⟩
          have hne : (dirFlag, m) ≠ ctrl := by
            intro hEq
            apply hact
            rcases ctrl with ⟨d, m'⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨rfl, hsm⟩
          exact hembedVec_ortho hne _ _
        · simp
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro a u _ hu; rw [inner_smul_left, hu, mul_zero]
      exact Submodule.reflection_mem_subspace_eq_self horth
  let uMix : WalkIdx N hdim → State N Wsp := fun k =>
    ((1 / √(2 * (M : ℝ)) : ℝ) : ℂ) • ∑ ctrl : Ctrl, ket (embed (ctrl, k))
  let vMix : WalkIdx N hdim → State N Wsp := fun k => uMix k - ket (embed (ctrl₀, k))
  let MixSub : Submodule ℂ (State N Wsp) := Submodule.span ℂ (Set.range vMix)
  let mixCtrl : State N Wsp →ₗᵢ[ℂ] State N Wsp := MixSubᗮ.reflection.toLinearIsometry
  have hmix_ket : ∀ k : WalkIdx N hdim, mixCtrl (ket (embed (ctrl₀, k))) = uMix k := by
    intro k
    have hu_norm : ‖uMix k‖ = 1 := by
      have hsq : ‖uMix k‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have hsum_norm : ‖∑ ctrl : Ctrl, ket (embed (ctrl, k))‖ ^ 2 = 2 * (M : ℝ) := by
          have horth : Orthonormal ℂ (fun ctrl : Ctrl => ket (embed (ctrl, k))) := by
            rw [orthonormal_iff_ite]
            intro c₁ c₂
            by_cases hc : c₁ = c₂
            · subst hc; simp [inner_self_eq_norm_sq_to_K]
            · have hne : embed (c₁, k) ≠ embed (c₂, k) :=
                fun h => hc (Prod.mk.inj (hembed_inj h)).1
              simp only [hc, ↓reduceIte, PiLp.inner_apply, ket_apply]
              refine sum_eq_zero fun p _ => by
                by_cases h1 : p = embed (c₁, k)
                · subst h1; simp [hne]
                · simp [h1]
          rw [← @inner_self_eq_norm_sq ℂ]
          have h1 := horth.inner_sum (fun _ : Ctrl => (1 : ℂ)) (fun _ : Ctrl => (1 : ℂ)) Finset.univ
          simp only [Ctrl, one_smul, map_one, mul_one, sum_const, card_univ, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h1
          rw [h1]
          norm_num
        rw [hsum_norm]
        have h2M : (2 * (M : ℝ)) ≠ 0 := by positivity
        field_simp [h2M]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hreal_in : (inner ℂ (uMix k) (ket (embed (ctrl₀, k)))).im = 0 := by
      simp only [uMix, inner_smul_left, sum_inner]
      have hsum1 : ∑ ctrl : Ctrl, inner ℂ (ket (embed (ctrl, k))) (ket (embed (ctrl₀, k))) = 1 := by
        rw [Finset.sum_eq_single ctrl₀]
        · simp [inner_self_eq_norm_sq_to_K]
        · intro c _ hc
          have hne : embed (c, k) ≠ embed (ctrl₀, k) :=
            fun h => hc (Prod.mk.inj (hembed_inj h)).1
          simp only [PiLp.inner_apply, ket_apply]
          refine sum_eq_zero fun p _ => by
            by_cases h1 : p = embed (c, k)
            · subst h1; simp [hne]
            · simp [h1]
        · intro hnot; exact (hnot (mem_univ ctrl₀)).elim
      rw [hsum1, mul_one]
      simp
    have h1d := reflection_orthogonal_map_unit hu_norm (norm_ket _) hreal_in
    have hsame_proj : MixSub.starProjection (ket (embed (ctrl₀, k))) =
        (ℂ ∙ vMix k).starProjection (ket (embed (ctrl₀, k))) := by
      let w1 : State N Wsp := (ℂ ∙ vMix k).starProjection (ket (embed (ctrl₀, k)))
      have hw1_mem : w1 ∈ MixSub :=
        Submodule.span_mono (show ({vMix k} : Set (State N Wsp)) ⊆ Set.range vMix from
          Set.singleton_subset_iff.mpr ⟨k, rfl⟩)
          (Submodule.starProjection_apply_mem _ _)
      have hw1_orth : ket (embed (ctrl₀, k)) - w1 ∈ MixSubᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction
          (p := fun v _ => inner ℂ v (ket (embed (ctrl₀, k)) - w1) = 0) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨k', rfl⟩
          by_cases hk : k' = k
          · subst hk
            exact Submodule.inner_right_of_mem_orthogonal
              (Submodule.mem_span_singleton_self _)
              (Submodule.sub_starProjection_mem_orthogonal _)
          · have horth_k : ∀ c₁ c₂ : Ctrl,
                inner ℂ (ket (embed (c₁, k'))) (ket (embed (c₂, k))) = 0 := fun c₁ c₂ => by
              have hne : embed (c₁, k') ≠ embed (c₂, k) :=
                fun h => hk (Prod.mk.inj (hembed_inj h)).2
              simp only [PiLp.inner_apply, ket_apply]
              refine sum_eq_zero fun p _ => by
                by_cases h1 : p = embed (c₁, k')
                · subst h1; simp [hne]
                · simp [h1]
            have hv_orth_ket : ∀ c : Ctrl, inner ℂ (vMix k') (ket (embed (c, k))) = 0 := fun c => by
              simp only [vMix, uMix, inner_sub_left, inner_smul_left, sum_inner, horth_k,
                sum_const_zero, mul_zero, sub_zero]
            have hv_orth_w1 : inner ℂ (vMix k') w1 = 0 := by
              have hw1_span : w1 ∈ (ℂ ∙ vMix k) := Submodule.starProjection_apply_mem _ _
              obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw1_span
              rw [← ha, inner_smul_right]
              simp only [vMix, uMix, inner_sub_right, inner_smul_right, inner_sum, hv_orth_ket,
                sum_const_zero, mul_zero, sub_zero]
            rw [inner_sub_right, hv_orth_ket, hv_orth_w1, sub_self]
        · simp
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro a u _ hu; rw [inner_smul_left, hu, mul_zero]
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw1_mem
        (fun v hv => inner_eq_zero_symm.mp ((Submodule.mem_orthogonal MixSub _).mp hw1_orth v hv))
    dsimp [mixCtrl]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply, hsame_proj,
      ← Submodule.reflection_apply, ← Submodule.reflection_orthogonal_apply]
    exact h1d
  let ψ₀ : State N Wsp :=
    ((1 / √(2 * (M : ℝ)) : ℝ) : ℂ) • ∑ ctrl : Ctrl, embedVec ctrl ket0
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have horth : Orthonormal ℂ (fun ctrl : Ctrl => embedVec ctrl ket0) := by
        rw [orthonormal_iff_ite]
        intro c₁ c₂
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [↓reduceIte]
          rw [inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map]
          simp [ket0, norm_ket]
        · simp [hc, hembedVec_ortho hc]
      have hsum_norm : ‖∑ ctrl : Ctrl, embedVec ctrl ket0‖ ^ 2 = 2 * (M : ℝ) := by
        rw [← @inner_self_eq_norm_sq ℂ]
        have h1 := horth.inner_sum (fun _ : Ctrl => (1 : ℂ)) (fun _ : Ctrl => (1 : ℂ)) Finset.univ
        simp only [Ctrl, one_smul, map_one, mul_one, sum_const, card_univ, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h1
        rw [h1]
        norm_num
      rw [hsum_norm]
      have h2M : (2 * (M : ℝ)) ≠ 0 := by positivity
      field_simp [h2M]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  let U : ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp := fun t =>
    if t = 0 then (toggleIso 0).comp (ctrlRA false 0)
    else if t < T then
      (toggleIso t).comp ((ctrlRA false t).comp
        ((ctrlRA true (t - 1)).comp ((toggleIso (t - 1)).comp (diagSign (t - 1)))))
    else if t = T then
      mixCtrl.comp ((ctrlRA true (T - 1)).comp ((toggleIso (T - 1)).comp (diagSign (T - 1))))
    else LinearIsometry.id
  let S_acc : Finset (Fin N × Bool × Wsp) :=
    Finset.univ.image (fun k : WalkIdx N hdim => embed (ctrl₀, k))
  refine ⟨Wsp, inferInstance, U, ψ₀, S_acc, hψ₀_norm, ?_⟩
  let walkState (z : BitString N) (t : ℕ) : State N Wsp :=
    ((1 / √(2 * (M : ℝ)) : ℝ) : ℂ) •
      ∑ ctrl : Ctrl, embedVec ctrl
        ((if ctrl.1 then ((walkUz BSub z).symm) ^ (min t ctrl.2.1)
          else ((walkUz BSub z) ^ (min t ctrl.2.1))) ket0)
  have hinv : ∀ (z : BitString N) (t : ℕ), t < T →
      run U ψ₀ z t = toggleIso t (ctrlRA false t (walkState z t)) := by
    intro z t
    induction t with
    | zero =>
      intro _
      simp only [run, U, ↓reduceIte]
      change toggleIso 0 (ctrlRA false 0 ψ₀) = toggleIso 0 (ctrlRA false 0 (walkState z 0))
      congr 2
      dsimp only [walkState, ψ₀]
      congr 1; refine sum_congr rfl fun ctrl _ => by cases ctrl.1 <;> simp
    | succ t ih =>
      intro htT
      have ht_lt : t < T := by omega
      have ht1_ne : t + 1 ≠ 0 := Nat.succ_ne_zero t
      have hstep_walk :
          ctrlRA true t (toggleIso t (diagSign t (phaseOracle z
            (toggleIso t (ctrlRA false t (walkState z t)))))) = walkState z (t + 1) := by
        dsimp only [walkState]
        simp only [map_smul, map_sum, hctrlRA_apply, hstep_Rz]
        congr 1
        refine sum_congr rfl fun ⟨dir, m⟩ _ => ?_
        congr 1
        by_cases htm : t < m.1
        · have hmin1 : min t m.1 = t := Nat.min_eq_left htm.le
          have hmin2 : min (t + 1) m.1 = t + 1 := Nat.min_eq_left htm
          cases dir
          · simp only [Bool.false_eq_true, ↓reduceIte, htm, and_self, hmin1, hmin2]
            change walkRz hdim z (RA (((walkUz BSub z) ^ t) ket0)) =
              ((walkUz BSub z) ^ (t + 1)) ket0
            rw [pow_succ']
            rfl
          · simp only [Bool.true_eq_false, ↓reduceIte, htm, and_self, hmin1, hmin2]
            change RA (walkRz hdim z ((((walkUz BSub z).symm) ^ t) ket0)) =
              (((walkUz BSub z).symm) ^ (t + 1)) ket0
            have hsymm : (walkUz BSub z).symm = (walkRz hdim z).trans RA := by
              ext ψ; simp [walkUz, walkRz, RA, Submodule.reflection_symm]; rfl
            rw [pow_succ']
            change RA (walkRz hdim z _) = (walkUz BSub z).symm _
            rw [hsymm]; rfl
        · have hmin1 : min t m.1 = m.1 := Nat.min_eq_right (Nat.le_of_not_lt htm)
          have hmin2 : min (t + 1) m.1 = m.1 := Nat.min_eq_right (by omega)
          simp [htm, hmin1, hmin2]
      rw [run, ih ht_lt]
      simp only [U, ht1_ne, htT, ↓reduceIte, Nat.add_sub_cancel]
      change toggleIso (t + 1) (ctrlRA false (t + 1) (ctrlRA true t (toggleIso t (diagSign t
        (phaseOracle z (toggleIso t (ctrlRA false t (walkState z t)))))))) = _
      rw [hstep_walk]
  have hfinal : ∀ z : BitString N, run U ψ₀ z T = mixCtrl (walkState z T) := by
    intro z
    have hT_sub : T = (T - 1) + 1 := by omega
    have hT_ne : T ≠ 0 := by omega
    have hT_nlt : ¬ T < T := lt_irrefl T
    conv_lhs => rw [hT_sub, run, hinv z (T - 1) (by omega)]
    simp only [U, ← hT_sub, hT_ne, hT_nlt, ↓reduceIte]
    change mixCtrl (ctrlRA true (T - 1) (toggleIso (T - 1) (diagSign (T - 1)
      (phaseOracle z (toggleIso (T - 1) (ctrlRA false (T - 1) (walkState z (T - 1)))))))) =
      mixCtrl (walkState z T)
    congr 1
    dsimp only [walkState]
    simp only [map_smul, map_sum, hctrlRA_apply, hstep_Rz]
    congr 1
    refine sum_congr rfl fun ⟨dir, m⟩ _ => ?_
    congr 1
    by_cases htm : T - 1 < m.1
    · have hmin1 : min (T - 1) m.1 = T - 1 := Nat.min_eq_left htm.le
      have hmin2 : min T m.1 = T := Nat.min_eq_left (by omega)
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte, htm, and_self, hmin1, hmin2]
        change walkRz hdim z (RA (((walkUz BSub z) ^ (T - 1)) ket0)) =
          ((walkUz BSub z) ^ T) ket0
        rw [hT_sub, pow_succ']
        rfl
      · simp only [Bool.true_eq_false, ↓reduceIte, htm, and_self, hmin1, hmin2]
        have hsymm : (walkUz BSub z).symm = (walkRz hdim z).trans RA := by
          ext ψ; simp [walkUz, walkRz, RA, Submodule.reflection_symm]; rfl
        conv_rhs => rw [hT_sub, pow_succ']
        change RA (walkRz hdim z _) = (walkUz BSub z).symm _
        rw [hsymm]; rfl
    · have hmin1 : min (T - 1) m.1 = m.1 := Nat.min_eq_right (Nat.le_of_not_lt htm)
      have hmin2 : min T m.1 = m.1 := Nat.min_eq_right (by omega)
      simp [htm, hmin1, hmin2]
  intro z
  change measureProb (run U ψ₀ z T) S_acc = ‖walkSM BSub M z ket0‖ ^ 2
  rw [hfinal z, measureProb, Finset.sum_image (fun k₁ _ k₂ _ h =>
    (Prod.mk.inj (hembed_inj h)).2), EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  have h1 : (mixCtrl (walkState z T)).ofLp (embed (ctrl₀, k)) =
      inner ℂ (ket (embed (ctrl₀, k))) (mixCtrl (walkState z T)) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (embed (ctrl₀, k))]
    · simp [RCLike.inner_apply, ket_apply]
    · intro p _ hp; simp [RCLike.inner_apply, ket_apply, hp]
    · intro hnot; exact (hnot (mem_univ _)).elim
  rw [h1]
  have h2 : inner ℂ (ket (embed (ctrl₀, k))) (mixCtrl (walkState z T)) =
      inner ℂ (uMix k) (walkState z T) := by
    dsimp only [mixCtrl]
    rw [LinearIsometryEquiv.coe_toLinearIsometry, ← inner_reflection_selfAdjoint MixSubᗮ]
    exact congrArg (inner ℂ · (walkState z T)) (hmix_ket k)
  rw [h2]
  dsimp only [uMix, walkState]
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  have hcoeff : starRingEnd ℂ (((1 / √(2 * (M : ℝ)) : ℝ) : ℂ)) *
      (((1 / √(2 * (M : ℝ)) : ℝ) : ℂ)) = (((1 / (2 * (M : ℝ)) : ℝ) : ℂ)) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
  rw [← mul_assoc, hcoeff]
  have hsum_eq : ∑ ctrl₁ : Ctrl, ∑ ctrl₂ : Ctrl,
      inner ℂ (ket (embed (ctrl₁, k)))
        (embedVec ctrl₂ ((if ctrl₂.1 then ((walkUz BSub z).symm) ^ (min T ctrl₂.2.1)
          else ((walkUz BSub z) ^ (min T ctrl₂.2.1))) ket0)) =
      (∑ m : Fin M,
        (((walkUz BSub z) ^ m.1) ket0 + (((walkUz BSub z).symm) ^ m.1) ket0)).ofLp k := by
    have hdiag : ∀ ctrl₁ : Ctrl, ∑ ctrl₂ : Ctrl,
        inner ℂ (ket (embed (ctrl₁, k)))
          (embedVec ctrl₂ ((if ctrl₂.1 then ((walkUz BSub z).symm) ^ (min T ctrl₂.2.1)
            else ((walkUz BSub z) ^ (min T ctrl₂.2.1))) ket0)) =
        ((if ctrl₁.1 then ((walkUz BSub z).symm) ^ ctrl₁.2.1
          else ((walkUz BSub z) ^ ctrl₁.2.1)) ket0).ofLp k := by
      intro ctrl₁
      rw [Finset.sum_eq_single ctrl₁]
      · have hminT : min T ctrl₁.2.1 = ctrl₁.2.1 := Nat.min_eq_right (by omega)
        rw [hminT]
        simp only [embedVec, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          inner_sum, inner_smul_right]
        rw [Finset.sum_eq_single k]
        · simp [inner_self_eq_norm_sq_to_K]
        · intro k' _ hk'
          have hne : embed (ctrl₁, k) ≠ embed (ctrl₁, k') :=
            fun h => hk'.symm (Prod.mk.inj (hembed_inj h)).2
          have h0 : inner ℂ (ket (embed (ctrl₁, k))) (ket (embed (ctrl₁, k'))) = 0 := by
            simp only [PiLp.inner_apply, ket_apply]
            refine sum_eq_zero fun p _ => by
              by_cases h1 : p = embed (ctrl₁, k)
              · subst h1; simp [hne]
              · simp [h1]
          rw [h0, mul_zero]
        · intro hnot; exact (hnot (mem_univ k)).elim
      · intro ctrl₂ _ hc
        have hket_eq : ket (embed (ctrl₁, k)) = embedVec ctrl₁ (ket k) := by
          simp only [embedVec, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [ket_apply, hk']
          · intro hnot; exact (hnot (mem_univ k)).elim
        rw [hket_eq, hembedVec_ortho hc.symm]
      · intro hnot; exact (hnot (mem_univ ctrl₁)).elim
    rw [sum_congr rfl fun c₁ _ => hdiag c₁, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, ofLp_sum, ofLp_add, sum_add_distrib, add_comm]
  rw [hsum_eq]
  simp only [walkSM, ofLp_smul]

/-! ### Main Dual Adversary Upper Bound Theorem -/

/-- **General Dual Adversary Upper Bound (`Q(f) = O(W)`)**:
given a dual adversary witness `w` of cost `W` for a partial Boolean function `(D, f)` on
`BitString N` (`1 ≤ N`), there exists a finite workspace `Wsp`, a unit initial state `ψ₀`, an
outcome set `S_acc`, and a quantum query algorithm using `T = Nat.ceil (6 * max W 1) - 1` queries
that accepts every `1`-input in `D` with probability at least `5 / 6` and every `0`-input in `D`
with probability at most `1 / 6`. -/
theorem exists_quantum_algorithm_of_dualAdversaryWitness {N : ℕ} (hN : 1 ≤ N)
    {D : Set (BitString N)} {f : BitString N → Bool} (w : DualAdversaryWitness D f) :
    ∃ (Wsp : Type) (_ : Fintype Wsp) (U : ℕ → State N Wsp →ₗᵢ[ℂ] State N Wsp)
      (ψ₀ : State N Wsp) (S_acc : Finset (Fin N × Bool × Wsp)),
      ‖ψ₀‖ = 1 ∧
      ∀ x ∈ D,
        |measureProb (run U ψ₀ x (Nat.ceil (6 * max w.cost 1) - 1)) S_acc -
          bitVal ℝ (f x)| ≤ 1 / 6 := by
  have hM_ge2 : 2 ≤ Nat.ceil (6 * max w.cost 1) := by
    have h1 : (1 : ℝ) ≤ max w.cost 1 := le_max_right _ _
    have h2 : (2 : ℝ) ≤ (Nat.ceil (6 * max w.cost 1) : ℝ) :=
      (by linarith : (2 : ℝ) ≤ 6 * max w.cost 1).trans (Nat.le_ceil _)
    exact_mod_cast h2
  obtain ⟨BSub, hSM_yes, hSM_no⟩ := dualAdversary_walk_bounds w
  obtain ⟨Wsp, hFin, U, ψ₀, S_acc, hψ₀, hprob_eq⟩ := walk_to_quantum_algorithm hN hM_ge2 BSub
  refine ⟨Wsp, hFin, U, ψ₀, S_acc, hψ₀, fun x hxD => ?_⟩
  rw [hprob_eq x]
  have hle1 : ‖walkSM BSub (Nat.ceil (6 * max w.cost 1)) x (ket none)‖ ^ 2 ≤ 1 := by
    rw [← hprob_eq x]
    have h1 := measureProb_le_measureProb_univ
      (run U ψ₀ x (Nat.ceil (6 * max w.cost 1) - 1)) S_acc
    rw [measureProb_univ, norm_run, hψ₀, one_pow] at h1
    exact h1
  cases hfx : f x
  · have h0 := hSM_no x hxD hfx
    rw [bitVal_false, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact h0
  · have h1 := hSM_yes x hxD hfx
    rw [bitVal_true, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

end CslibFrontier.Quantum
