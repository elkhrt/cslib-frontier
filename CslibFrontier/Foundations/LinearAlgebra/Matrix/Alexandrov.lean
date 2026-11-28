module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Permanent Cofactors, Lorentz Signature Lemma, and Alexandrov's Permanent Inequality

Self-contained real-analytic and linear-algebraic toolkit for the matrix permanent, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Permanent Laplace cofactor expansion (`permanent_eq_sum_col`, `permanent_eq_sum_row`),
  column additivity (`permanent_updateCol_add`), continuity (`continuous_permanent`), and
  directional derivative (`hasDerivAt_permanent_add_smul`).
- Spectral inertia and Lorentz signature Cauchy–Schwarz inequality for invertible symmetric
  matrices with a single positive eigenvalue.
- Alexandrov's permanent inequality (`alexandrov_permanent_ineq`): for nonnegative columns
  `cols`, nonnegative `b`, and arbitrary `c`,
  `per(cols, b, b) * per(cols, c, c) ≤ per(cols, b, c) ^ 2`.
-/

public section

namespace CslibFrontier.Matrix

open Finset Filter _root_.Matrix
open scoped BigOperators

/-! ### Permanent Cofactors, Multilinearity, and Derivative -/

section PermanentAPI

/-- Equivalence splitting `Equiv.Perm (Fin (m + 1))` by the image of column `j` into
`Fin (m + 1) × Equiv.Perm (Fin m)` via order-preserving `succAbove`. -/
private noncomputable def permSuccEquiv {m : ℕ} (j : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) where
  toFun σ :=
    let i := σ j
    let f : Fin m → Fin m := fun k =>
      Classical.choose (Fin.exists_succAbove_eq
        (show σ (j.succAbove k) ≠ i from fun h =>
          Fin.succAbove_ne j k (σ.injective h)))
    have hf : ∀ k, i.succAbove (f k) = σ (j.succAbove k) := fun k =>
      Classical.choose_spec (Fin.exists_succAbove_eq
        (show σ (j.succAbove k) ≠ i from fun h =>
          Fin.succAbove_ne j k (σ.injective h)))
    have hinj : Function.Injective f := fun k₁ k₂ h => by
      have h1 : σ (j.succAbove k₁) = σ (j.succAbove k₂) := by rw [← hf k₁, ← hf k₂, h]
      exact Fin.succAbove_right_injective (σ.injective h1)
    (i, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj))
  invFun p :=
    { toFun := j.succAboveCases p.1 (fun k => p.1.succAbove (p.2 k))
      invFun := p.1.succAboveCases j (fun k => j.succAbove (p.2.symm k))
      left_inv := fun x => by
        refine j.succAboveCases ?_ ?_ x
        · simp
        · intro k; simp
      right_inv := fun y => by
        refine p.1.succAboveCases ?_ ?_ y
        · simp
        · intro k; simp }
  left_inv σ := by
    refine Equiv.ext fun x => ?_
    refine j.succAboveCases ?_ ?_ x
    · simp
    · intro k
      simpa [Equiv.ofBijective_apply] using Classical.choose_spec (Fin.exists_succAbove_eq
        (show σ (j.succAbove k) ≠ σ j from fun h => Fin.succAbove_ne j k (σ.injective h)))
  right_inv := fun ⟨i, τ⟩ => by
    refine Prod.ext (by simp) (Equiv.ext fun k => ?_)
    dsimp only [Equiv.ofBijective_apply, Equiv.coe_fn_mk]
    apply Fin.succAbove_right_injective (p := i)
    simp

private theorem permSuccEquiv_snd_apply {m : ℕ} (j : Fin (m + 1))
    (σ : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (σ j).succAbove ((permSuccEquiv j σ).2 k) = σ (j.succAbove k) :=
  Classical.choose_spec (Fin.exists_succAbove_eq
    (show σ (j.succAbove k) ≠ σ j from fun h => Fin.succAbove_ne j k (σ.injective h)))

private theorem permSuccEquiv_symm_apply_same {m : ℕ} (j i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) :
    (permSuccEquiv j).symm (i, τ) j = i := by
  simp [permSuccEquiv]

private theorem permSuccEquiv_symm_apply_succAbove {m : ℕ} (j i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    (permSuccEquiv j).symm (i, τ) (j.succAbove k) = i.succAbove (τ k) := by
  simp [permSuccEquiv]

/-- The `(i, j)` permanent minor of an `(m + 1) × (m + 1)` matrix. -/
def perMinor {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin (m + 1)) : R :=
  (A.submatrix i.succAbove j.succAbove).permanent

/-- Laplace expansion of `Matrix.permanent` along column `j`. -/
theorem permanent_eq_sum_col {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    A.permanent = ∑ i : Fin (m + 1), A i j * perMinor A i j := by
  rw [Matrix.permanent]
  rw [← (permSuccEquiv j).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [perMinor, Matrix.permanent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_succAbove _ j]
  simp [permSuccEquiv]

/-- Laplace expansion of `Matrix.permanent` along row `i`. -/
theorem permanent_eq_sum_row {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) :
    A.permanent = ∑ j : Fin (m + 1), A i j * perMinor A i j := by
  have h := permanent_eq_sum_col Aᵀ i
  rw [Matrix.permanent_transpose] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [perMinor, Matrix.transpose_apply]
  rw [← Matrix.permanent_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- Replacing column `j` does not change any minor `perMinor A i j` for column `j`. -/
theorem perMinor_updateCol_self {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin (m + 1)) (u : Fin (m + 1) → R) :
    perMinor (A.updateCol j u) i j = perMinor A i j := by
  simp only [perMinor]
  congr 1
  ext r c
  simp

/-- Additivity of `Matrix.permanent` in column `j`. -/
theorem permanent_updateCol_add {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) (u v : Fin (m + 1) → R) :
    (A.updateCol j (u + v)).permanent =
      (A.updateCol j u).permanent + (A.updateCol j v).permanent := by
  rw [permanent_eq_sum_col _ j, permanent_eq_sum_col _ j, permanent_eq_sum_col _ j,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.updateCol_self, Pi.add_apply, perMinor_updateCol_self, add_mul]

/-- Permanent of a matrix with nonneg entries is nonneg. -/
private theorem permanent_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ A.permanent :=
  Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA (σ i) i

/-- Permanent of a matrix with strictly positive entries is strictly positive. -/
private theorem permanent_pos_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) : 0 < A.permanent := by
  rw [Matrix.permanent]
  refine Finset.sum_pos (fun σ _ => Finset.prod_pos fun i _ => hA (σ i) i) ⟨1, mem_univ _⟩

/-- Continuity of `Matrix.permanent` on `Matrix n n ℝ`. -/
theorem continuous_permanent {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.permanent : Matrix n n ℝ → ℝ) := by
  unfold Matrix.permanent
  fun_prop

private theorem hasDerivAt_finset_prod_affine {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a d : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ j ∈ s, (a j + t * d j))
      (∑ j ∈ s, (∏ k ∈ s.erase j, a k) * d j) 0 := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert j s hj ih =>
    have hj_d : HasDerivAt (fun t : ℝ => a j + t * d j) (d j) 0 := by
      simpa using (hasDerivAt_const 0 (a j)).fun_add ((hasDerivAt_id 0).mul_const (d j))
    have hmul := hj_d.mul ih
    have hval : (∏ k ∈ s, (a k + 0 * d k)) = ∏ k ∈ s, a k := by simp
    rw [hval, zero_mul, add_zero] at hmul
    convert hmul using 1
    · funext t; exact Finset.prod_insert hj
    · rw [Finset.sum_insert hj, Finset.erase_insert hj, mul_comm (d j), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkj.symm, Finset.prod_insert (by simp [hj])]
      ring

/-- Directional derivative of `Matrix.permanent` at `A` in direction `D`:
`d/dt|_{t=0} per(A + t • D) = ∑ i, ∑ j, D i j * perMinor A i j`. -/
theorem hasDerivAt_permanent_add_smul {m : ℕ}
    (A D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • D).permanent)
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), D i j * perMinor A i j) 0 := by
  have hsum : HasDerivAt (fun t : ℝ => ∑ σ : Equiv.Perm (Fin (m + 1)),
      ∏ j : Fin (m + 1), (A (σ j) j + t * D (σ j) j))
      (∑ σ : Equiv.Perm (Fin (m + 1)), ∑ j : Fin (m + 1),
        (∏ k ∈ Finset.univ.erase j, A (σ k) k) * D (σ j) j) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      hasDerivAt_finset_prod_affine Finset.univ (fun j => A (σ j) j) (fun j => D (σ j) j)
  convert hsum using 1
  · funext t
    simp [Matrix.permanent]
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol := permanent_eq_sum_col (A.updateCol j (fun i => D i j)) j
    simp only [Matrix.updateCol_self, perMinor_updateCol_self] at hcol
    rw [← hcol, Matrix.permanent]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j), Matrix.updateCol_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

end PermanentAPI

/-! ### Lorentz Signature Lemma for Real Symmetric Matrices -/

section LorentzSignature

/-- Number of strictly positive eigenvalues of a real symmetric matrix. -/
private noncomputable def posEigCount {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : Fin n => 0 < hM.eigenvalues i).card

/-- Spectral expansion of the quadratic form `v ⬝ᵥ (M *ᵥ v)` of a real symmetric matrix. -/
private theorem dotProduct_mulVec_spectral {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (v : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) =
      ∑ i : Fin n, hM.eigenvalues i *
        (hM.eigenvectorBasis.repr (WithLp.toLp 2 v) i) ^ 2 := by
  let b := hM.eigenvectorBasis
  let c : Fin n → ℝ := fun i => b.repr (WithLp.toLp 2 v) i
  have hv_eq : v = ∑ i : Fin n, c i • ⇑(b i) := by
    have h := b.sum_repr (WithLp.toLp 2 v)
    funext k
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp k) h
    simpa [c, Finset.sum_apply] using hk.symm
  have hMv : M *ᵥ v = ∑ i : Fin n, (hM.eigenvalues i * c i) • ⇑(b i) := by
    conv_lhs => rw [hv_eq]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  have horth : ∀ i j : Fin n, (⇑(b i) : Fin n → ℝ) ⬝ᵥ (⇑(b j) : Fin n → ℝ) =
      if i = j then 1 else 0 := fun i j => by
    have h1 := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [star_trivial, dotProduct_comm] using h1
  calc v ⬝ᵥ (M *ᵥ v)
      = (∑ i : Fin n, c i • ⇑(b i)) ⬝ᵥ (∑ j : Fin n, (hM.eigenvalues j * c j) • ⇑(b j)) := by
          rw [← hv_eq, hMv]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          c i * (hM.eigenvalues j * c j) * ((⇑(b i) : Fin n → ℝ) ⬝ᵥ (⇑(b j) : Fin n → ℝ)) := by
          simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            mul_assoc]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin n, hM.eigenvalues i * (c i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [horth i i]; ring
          · intro j _ hji; simp [horth i j, Ne.symm hji]
          · intro h; exact absurd (mem_univ i) h

/-- Positive-eigenspace and negative-eigenspace subspaces of a real symmetric matrix. -/
private noncomputable def posSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin n // 0 < hM.eigenvalues i} =>
    (⇑(hM.eigenvectorBasis i.1) : Fin n → ℝ))

private noncomputable def negSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin n // hM.eigenvalues i < 0} =>
    (⇑(hM.eigenvectorBasis i.1) : Fin n → ℝ))

private theorem finrank_posSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    Module.finrank ℝ (posSubspace hM) = posEigCount hM := by
  let b := hM.eigenvectorBasis
  have hli : LinearIndependent ℝ (fun i : Fin n => (⇑(b i) : Fin n → ℝ)) := by
    have hli0 := b.toBasis.linearIndependent
    exact hli0.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (LinearEquiv.ker _)
  have hliSub : LinearIndependent ℝ (fun i : {i : Fin n // 0 < hM.eigenvalues i} =>
      (⇑(b i.1) : Fin n → ℝ)) := hli.comp Subtype.val Subtype.val_injective
  rw [posSubspace, finrank_span_eq_card hliSub, posEigCount, Fintype.card_subtype]

private theorem finrank_negSubspace_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    Module.finrank ℝ (negSubspace hM) + posEigCount hM = n := by
  let b := hM.eigenvectorBasis
  have hli : LinearIndependent ℝ (fun i : Fin n => (⇑(b i) : Fin n → ℝ)) :=
    b.toBasis.linearIndependent.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (LinearEquiv.ker _)
  have hliSub : LinearIndependent ℝ (fun i : {i : Fin n // hM.eigenvalues i < 0} =>
      (⇑(b i.1) : Fin n → ℝ)) := hli.comp Subtype.val Subtype.val_injective
  rw [negSubspace, finrank_span_eq_card hliSub, posEigCount, Fintype.card_subtype]
  have hne : ∀ i : Fin n, hM.eigenvalues i ≠ 0 := by
    rw [hM.det_eq_prod_eigenvalues] at hdet
    exact fun i hi => hdet (Finset.prod_eq_zero (mem_univ i) hi)
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => hM.eigenvalues i < 0)
      (Finset.univ.filter fun i : Fin n => 0 < hM.eigenvalues i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hunion : (Finset.univ.filter fun i : Fin n => hM.eigenvalues i < 0) ∪
      (Finset.univ.filter fun i : Fin n => 0 < hM.eigenvalues i) = Finset.univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_or_gt_of_ne (hne i) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private theorem posSubspace_quad_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {v : Fin n → ℝ} (hv : v ∈ posSubspace hM) (hv0 : v ≠ 0) :
    0 < v ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec_spectral hM]
  let b := hM.eigenvectorBasis
  have hzero : ∀ i : Fin n, ¬ (0 < hM.eigenvalues i) →
      b.repr (WithLp.toLp 2 v) i = 0 := by
    intro i hi
    have horth : ∀ w ∈ posSubspace hM, (⇑(b i) : Fin n → ℝ) ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => (⇑(b i) : Fin n → ℝ) ⬝ᵥ w = 0)
        ?_ (by simp) (fun x y _ _ hx hy => by simp [dotProduct_add, hx, hy])
        (fun a x _ hx => by simp [dotProduct_smul, hx]) hw
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      have h1 := orthonormal_iff_ite.mp b.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [star_trivial, dotProduct_comm, hij] using h1
    have hdot := horth v hv
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [star_trivial, dotProduct_comm] using hdot
  have hex : ∃ i : Fin n, b.repr (WithLp.toLp 2 v) i ≠ 0 := by
    by_contra hall; push Not at hall
    have hv_zero : WithLp.toLp 2 v = 0 := by
      apply b.repr.injective
      ext i
      simpa using hall i
    exact hv0 (congrArg WithLp.ofLp hv_zero)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_pos : 0 < hM.eigenvalues i₀ := by
    by_contra hnot; exact hi₀ (hzero i₀ hnot)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, mem_univ i₀, mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀)⟩
  by_cases hi : 0 < hM.eigenvalues i
  · exact mul_nonneg hi.le (sq_nonneg _)
  · rw [hzero i hi]; simp

private theorem negSubspace_quad_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {v : Fin n → ℝ} (hv : v ∈ negSubspace hM) (hv0 : v ≠ 0) :
    v ⬝ᵥ (M *ᵥ v) < 0 := by
  rw [dotProduct_mulVec_spectral hM]
  let b := hM.eigenvectorBasis
  have hzero : ∀ i : Fin n, ¬ (hM.eigenvalues i < 0) →
      b.repr (WithLp.toLp 2 v) i = 0 := by
    intro i hi
    have horth : ∀ w ∈ negSubspace hM, (⇑(b i) : Fin n → ℝ) ⬝ᵥ w = 0 := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => (⇑(b i) : Fin n → ℝ) ⬝ᵥ w = 0)
        ?_ (by simp) (fun x y _ _ hx hy => by simp [dotProduct_add, hx, hy])
        (fun a x _ hx => by simp [dotProduct_smul, hx]) hw
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      have h1 := orthonormal_iff_ite.mp b.orthonormal i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [star_trivial, dotProduct_comm, hij] using h1
    have hdot := horth v hv
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [star_trivial, dotProduct_comm] using hdot
  have hex : ∃ i : Fin n, b.repr (WithLp.toLp 2 v) i ≠ 0 := by
    by_contra hall; push Not at hall
    have hv_zero : WithLp.toLp 2 v = 0 := by
      apply b.repr.injective
      ext i
      simpa using hall i
    exact hv0 (congrArg WithLp.ofLp hv_zero)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_neg : hM.eigenvalues i₀ < 0 := by
    by_contra hnot; exact hi₀ (hzero i₀ hnot)
  have hneg : 0 < ∑ i : Fin n, -(hM.eigenvalues i * (b.repr (WithLp.toLp 2 v) i) ^ 2) := by
    refine Finset.sum_pos' (fun i _ => ?_)
      ⟨i₀, mem_univ i₀, neg_pos.mpr (mul_neg_of_neg_of_pos hi₀_neg (sq_pos_of_ne_zero hi₀))⟩
    by_cases hi : hM.eigenvalues i < 0
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _))
    · rw [hzero i hi]; simp
  rw [Finset.sum_neg_distrib] at hneg
  linarith

/-- Sylvester's inertia bounds: if `M` is strictly positive on `W` (resp. strictly negative on `W`),
then `finrank W ≤ posEigCount hM` (resp. `finrank W + posEigCount hM ≤ n`). -/
private theorem finrank_le_posEigCount_of_quad_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hdet : M.det ≠ 0) (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) :
    Module.finrank ℝ W ≤ posEigCount hM := by
  have hinf : W ⊓ negSubspace hM = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvW, hvN⟩
    by_contra hv0
    have h1 := hW v hvW hv0
    have h2 := negSubspace_quad_neg hM hvN hv0
    linarith
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (negSubspace hM)
  rw [hinf, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℝ ↥(W ⊔ negSubspace hM) ≤ n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ negSubspace hM)
  have hneg := finrank_negSubspace_of_det_ne_zero hM hdet
  omega

private theorem finrank_add_posEigCount_le_of_quad_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ v ∈ W, v ≠ 0 → v ⬝ᵥ (M *ᵥ v) < 0) :
    Module.finrank ℝ W + posEigCount hM ≤ n := by
  have hinf : W ⊓ posSubspace hM = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvW, hvP⟩
    by_contra hv0
    have h1 := hW v hvW hv0
    have h2 := posSubspace_quad_pos hM hvP hv0
    linarith
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (posSubspace hM)
  rw [hinf, finrank_bot, add_zero, finrank_posSubspace hM] at hsum
  have hle : Module.finrank ℝ ↥(W ⊔ posSubspace hM) ≤ n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ posSubspace hM)
  omega

/-- Openness of positive definiteness of a continuous family of matrices on a subspace `W`. -/
private theorem eventually_quad_pos_of_pos {n : ℕ} {α : Type*} [TopologicalSpace α]
    (γ : α → Matrix (Fin n) (Fin n) ℝ) (hcont : Continuous γ) (t₀ : α)
    (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ (γ t₀ *ᵥ v)) :
    ∀ᶠ t : α in nhds t₀, ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ (γ t *ᵥ v) := by
  let S : Set (Fin n → ℝ) := {v | v ∈ W ∧ v ⬝ᵥ v = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (W : Set (Fin n → ℝ)) := Submodule.isClosed_of_finiteDimensional W
    have h2 : IsClosed {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
      refine isClosed_eq ?_ continuous_const
      unfold dotProduct
      fun_prop
    exact h1.inter h2
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hle : (v i) ^ 2 ≤ v ⬝ᵥ v := by
      calc (v i) ^ 2 = v i * v i := sq (v i)
        _ ≤ ∑ j : Fin n, v j * v j :=
          Finset.single_le_sum (f := fun j => v j * v j)
            (fun j _ => mul_self_nonneg _) (mem_univ i)
    rw [hv.2] at hle
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v i)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hnorm_mem : ∀ v ∈ W, v ≠ 0 →
      0 < v ⬝ᵥ v ∧ (Real.sqrt (v ⬝ᵥ v))⁻¹ • v ∈ S := by
    intro v hv hv0
    have hdot_pos : 0 < v ⬝ᵥ v := by
      have hex : ∃ i, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ i, mul_self_pos.mpr hi⟩
    refine ⟨hdot_pos, W.smul_mem _ hv, ?_⟩
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hdot_pos.le, inv_mul_cancel₀ hdot_pos.ne']
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · exact Filter.Eventually.of_forall fun _ v hv hv0 =>
      absurd (hnorm_mem v hv hv0).2 (by rw [hSempty]; exact Set.notMem_empty _)
  · have hq_cont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (γ t₀ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_compact.exists_isMinOn hSne hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 => by have := hv₀S.2; simp [h0] at this
    have hδ : 0 < v₀ ⬝ᵥ (γ t₀ *ᵥ v₀) := hW v₀ hv₀S.1 hv₀_ne
    set δ := v₀ ⬝ᵥ (γ t₀ *ᵥ v₀)
    have hball : ∀ᶠ t : α in nhds t₀,
        ∀ i j : Fin n, |γ t i j - γ t₀ i j| < δ / (2 * ((n : ℝ) ^ 2 + 1)) := by
      have hpair : ∀ i j : Fin n, ∀ᶠ t : α in nhds t₀,
          |γ t i j - γ t₀ i j| < δ / (2 * ((n : ℝ) ^ 2 + 1)) := fun i j => by
        have hc : Continuous fun t : α => |γ t i j - γ t₀ i j| :=
          ((hcont.matrix_elem i j).sub continuous_const).abs
        have h0 : |γ t₀ i j - γ t₀ i j| < δ / (2 * ((n : ℝ) ^ 2 + 1)) := by
          simp only [sub_self, abs_zero]; positivity
        exact hc.continuousAt.eventually (gt_mem_nhds h0)
      exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hpair i j
    filter_upwards [hball] with t ht v hv hv0
    obtain ⟨hdot_pos, hwS⟩ := hnorm_mem v hv hv0
    let s := Real.sqrt (v ⬝ᵥ v)
    let w := s⁻¹ • v
    have hw_le1 : ∀ i : Fin n, |w i| ≤ 1 := fun i => by
      have hle : (w i) ^ 2 ≤ w ⬝ᵥ w := by
        calc (w i) ^ 2 = w i * w i := sq (w i)
          _ ≤ ∑ j : Fin n, w j * w j :=
            Finset.single_le_sum (f := fun j => w j * w j)
              (fun j _ => mul_self_nonneg _) (mem_univ i)
      rw [hwS.2] at hle
      nlinarith [sq_abs (w i)]
    have hdiff : |w ⬝ᵥ (γ t *ᵥ w) - w ⬝ᵥ (γ t₀ *ᵥ w)| ≤ δ / 2 := by
      have hexp : w ⬝ᵥ (γ t *ᵥ w) - w ⬝ᵥ (γ t₀ *ᵥ w) =
          ∑ i : Fin n, ∑ j : Fin n, w i * (γ t i j - γ t₀ i j) * w j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      calc |∑ i : Fin n, ∑ j : Fin n, w i * (γ t i j - γ t₀ i j) * w j|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |w i * (γ t i j - γ t₀ i j) * w j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ / (2 * ((n : ℝ) ^ 2 + 1)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h4 : |w i| * |γ t i j - γ t₀ i j| ≤ 1 * (δ / (2 * ((n : ℝ) ^ 2 + 1))) :=
              mul_le_mul (hw_le1 i) (ht i j).le (abs_nonneg _) (by norm_num)
            have h5 := mul_le_mul h4 (hw_le1 j) (abs_nonneg _) (by positivity)
            linarith
        _ = (n : ℝ) ^ 2 * (δ / (2 * ((n : ℝ) ^ 2 + 1))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ δ / 2 := by
            have hden : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
            have hdiv : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) ≤ 1 := by
              rw [div_le_one hden]; linarith
            have hrew : (n : ℝ) ^ 2 * (δ / (2 * ((n : ℝ) ^ 2 + 1))) =
                (δ / 2) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) := by
              field_simp [hden.ne']
            rw [hrew]; nlinarith
    have hw_pos : 0 < w ⬝ᵥ (γ t *ᵥ w) := by
      have hge : δ ≤ w ⬝ᵥ (γ t₀ *ᵥ w) := hv₀min hwS
      have hlb := (abs_le.mp hdiff).1
      linarith
    have hscale : w ⬝ᵥ (γ t *ᵥ w) = (s⁻¹) ^ 2 * (v ⬝ᵥ (γ t *ᵥ v)) := by
      simp only [w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hscale] at hw_pos
    exact pos_of_mul_pos_right hw_pos (sq_nonneg _)

/-- Local constancy of `posEigCount` along a continuous path of invertible symmetric matrices on
`[0, 1]`. -/
private theorem posEigCount_const_of_path {n : ℕ} (γ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : Continuous γ) (hsymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).IsHermitian)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det ≠ 0) :
    posEigCount (hsymm 1 ⟨zero_le_one, le_rfl⟩) =
      posEigCount (hsymm 0 ⟨le_rfl, zero_le_one⟩) := by
  let I := Set.Icc (0 : ℝ) 1
  let f : I → ℕ := fun t => posEigCount (hsymm t.1 t.2)
  have hγ_cont : Continuous fun t : I => γ t.1 := hcont.comp continuous_subtype_val
  have hloc : ∀ t₀ : I, ∀ᶠ t : I in nhds t₀, f t = f t₀ := by
    intro t₀
    have hM := hsymm t₀.1 t₀.2
    have hMdet := hdet t₀.1 t₀.2
    have hP := eventually_quad_pos_of_pos (fun t : I => γ t.1) hγ_cont t₀ (posSubspace hM)
      (fun v hv hv0 => posSubspace_quad_pos hM hv hv0)
    have hγ_neg_cont : Continuous fun t : I => -γ t.1 :=
      continuous_matrix fun i j => (hγ_cont.matrix_elem i j).neg
    have hN0 := eventually_quad_pos_of_pos (fun t : I => -γ t.1) hγ_neg_cont t₀ (negSubspace hM)
      (fun v hv hv0 => by
        have := negSubspace_quad_neg hM hv hv0
        simp only [Matrix.neg_mulVec, dotProduct_neg]; linarith)
    filter_upwards [hP, hN0] with t hPt hNt0
    have hNt : ∀ v ∈ negSubspace hM, v ≠ 0 → v ⬝ᵥ (γ t.1 *ᵥ v) < 0 := fun v hv hv0 => by
      have := hNt0 v hv hv0
      simp only [Matrix.neg_mulVec, dotProduct_neg] at this; linarith
    have h1 : posEigCount hM ≤ posEigCount (hsymm t.1 t.2) := by
      have := finrank_le_posEigCount_of_quad_pos (hsymm t.1 t.2) (hdet t.1 t.2) (posSubspace hM) hPt
      rwa [finrank_posSubspace hM] at this
    have h2 : Module.finrank ℝ (negSubspace hM) + posEigCount (hsymm t.1 t.2) ≤ n :=
      finrank_add_posEigCount_le_of_quad_neg (hsymm t.1 t.2) (negSubspace hM) hNt
    have h3 := finrank_negSubspace_of_det_ne_zero hM hMdet
    change posEigCount (hsymm t.1 t.2) = posEigCount hM
    omega
  have hlc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr hloc
  have hconn : ConnectedSpace I := Subtype.connectedSpace
    ⟨Set.nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hres := hlc.apply_eq_of_isPreconnected hconn.isPreconnected_univ
    (x := (⟨1, zero_le_one, le_rfl⟩ : I)) (y := (⟨0, le_rfl, zero_le_one⟩ : I))
    (Set.mem_univ _) (Set.mem_univ _)
  exact hres

/-- **Lorentz signature lemma**: If `M` is symmetric invertible with `posEigCount hM = 1`,
`b ⬝ᵥ (M *ᵥ b) > 0`, and `v ⬝ᵥ (M *ᵥ b) = 0`, then `v ⬝ᵥ (M *ᵥ v) ≤ 0`, with equality iff
`v = 0`. -/
private theorem lorentz_nonpos_of_orth {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hdet : M.det ≠ 0) (hpos1 : posEigCount hM = 1)
    {b v : Fin n → ℝ} (hb : 0 < b ⬝ᵥ (M *ᵥ b)) (horth : v ⬝ᵥ (M *ᵥ b) = 0) :
    v ⬝ᵥ (M *ᵥ v) ≤ 0 ∧ (v ⬝ᵥ (M *ᵥ v) = 0 → v = 0) := by
  have hMt : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    calc x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ x) ⬝ᵥ y := by rw [hMt]
      _ = y ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _
  have hneg_lt : ∀ w, w ≠ 0 → w ⬝ᵥ (M *ᵥ b) = 0 → w ⬝ᵥ (M *ᵥ w) < 0 := by
    intro w hw0 hwb
    by_contra hge
    push Not at hge
    let W := Submodule.span ℝ ({b, w} : Set (Fin n → ℝ))
    have hli : LinearIndependent ℝ ![b, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • b + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
      have hdot : (g 0 • b + g 1 • w) ⬝ᵥ (M *ᵥ b) = 0 := by rw [h0, zero_dotProduct]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hwb,
        mul_zero, add_zero] at hdot
      have hg0 : g 0 = 0 := (mul_eq_zero.mp hdot).resolve_right hb.ne'
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at h0
        exact (smul_eq_zero.mp h0).resolve_right hw0
      intro i; fin_cases i <;> assumption
    have hspan : W = Submodule.span ℝ (Set.range ![b, w]) := by
      dsimp only [W]
      congr 1; ext x
      simp
      tauto
    have hdimW : Module.finrank ℝ W = 2 := by
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hW_nonneg : ∀ u ∈ W, 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
      intro u hu
      rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨g, rfl⟩ := hu
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hexp : (g 0 • b + g 1 • w) ⬝ᵥ (M *ᵥ (g 0 • b + g 1 • w)) =
          (g 0) ^ 2 * (b ⬝ᵥ (M *ᵥ b)) + (g 1) ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym b w, hwb]
        ring
      rw [hexp]
      exact add_nonneg (mul_nonneg (sq_nonneg _) hb.le) (mul_nonneg (sq_nonneg _) hge)
    have hneg_dim := finrank_negSubspace_of_det_ne_zero hM hdet
    rw [hpos1] at hneg_dim
    have hinf_pos : 0 < Module.finrank ℝ ↥(W ⊓ negSubspace hM) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (negSubspace hM)
      have hle : Module.finrank ℝ ↥(W ⊔ negSubspace hM) ≤ n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ negSubspace hM)
      omega
    have hinf_ne : W ⊓ negSubspace hM ≠ ⊥ := fun h => by rw [h, finrank_bot] at hinf_pos; omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have h1 := hW_nonneg u hu.1
    have h2 := negSubspace_quad_neg hM hu.2 hu0
    linarith
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hlt := hneg_lt v hv0 horth
    exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

/-- **Lorentz Cauchy–Schwarz inequality**: for symmetric invertible `M` with `posEigCount hM = 1`
and `b ⬝ᵥ (M *ᵥ b) > 0`, `(b ⬝ᵥ (M *ᵥ b)) * (c ⬝ᵥ (M *ᵥ c)) ≤ (c ⬝ᵥ (M *ᵥ b)) ^ 2`. -/
private theorem lorentz_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hdet : M.det ≠ 0) (hpos1 : posEigCount hM = 1)
    {b : Fin n → ℝ} (hb : 0 < b ⬝ᵥ (M *ᵥ b)) (c : Fin n → ℝ) :
    (b ⬝ᵥ (M *ᵥ b)) * (c ⬝ᵥ (M *ᵥ c)) ≤ (c ⬝ᵥ (M *ᵥ b)) ^ 2 := by
  have hMt : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  have hsym : ∀ x y : Fin n → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    calc x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ x) ⬝ᵥ y := by rw [hMt]
      _ = y ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _
  let v := (b ⬝ᵥ (M *ᵥ b)) • c - (c ⬝ᵥ (M *ᵥ b)) • b
  have horth : v ⬝ᵥ (M *ᵥ b) = 0 := by
    simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have hnonpos := (lorentz_nonpos_of_orth hM hdet hpos1 hb horth).1
  have hexp : v ⬝ᵥ (M *ᵥ v) =
      (b ⬝ᵥ (M *ᵥ b)) * ((b ⬝ᵥ (M *ᵥ b)) * (c ⬝ᵥ (M *ᵥ c)) - (c ⬝ᵥ (M *ᵥ b)) ^ 2) := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym b c]
    ring
  rw [hexp] at hnonpos
  nlinarith

end LorentzSignature

/-! ### Alexandrov's Permanent Inequality -/

section Alexandrov

/-- The `(m + 2) × (m + 2)` matrix formed from `m` columns `cols : Fin m → Fin (m + 2) → ℝ`
together with two final columns `u, v : Fin (m + 2) → ℝ`. -/
@[expose] def appendTwoCols {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ) (u v : Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j =>
    if h : j.val < m then cols ⟨j.val, h⟩ i
    else if j.val = m then u i
    else v i

/-- The bilinear permanent matrix `Q_ij = per(cols, e_i, e_j)`. -/
private def alexMatrix {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j => (appendTwoCols cols (Pi.single i 1) (Pi.single j 1)).permanent

private theorem appendTwoCols_swap_last {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ)
    (u v : Fin (m + 2) → ℝ) :
    (appendTwoCols cols u v).permanent = (appendTwoCols cols v u).permanent := by
  let j₁ : Fin (m + 2) := ⟨m, by omega⟩
  let j₂ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hsub : appendTwoCols cols v u =
    (appendTwoCols cols u v).submatrix id (Equiv.swap j₁ j₂) := by
    ext i j
    have hjlt := j.isLt
    simp only [appendTwoCols, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    by_cases h : j.val < m
    · have hne1 : j ≠ j₁ := fun he => by
        have : j.val = m := congrArg Fin.val he; omega
      have hne2 : j ≠ j₂ := fun he => by
        have : j.val = m + 1 := congrArg Fin.val he; omega
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, h]
    · by_cases hm : j.val = m
      · have hj : j = j₁ := Fin.ext hm
        subst hj; simp [j₁, j₂]
      · have hj : j = j₂ := Fin.ext (by change j.val = m + 1; omega)
        subst hj; simp [j₁, j₂]
  rw [hsub, Matrix.permanent_permute_rows]

private theorem alexMatrix_isHermitian {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ) :
    (alexMatrix cols).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, alexMatrix, Matrix.of_apply]
  exact appendTwoCols_swap_last cols _ _

private theorem alexMatrix_mulVec_apply {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ)
    (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    ((alexMatrix cols) *ᵥ v) i = (appendTwoCols cols (Pi.single i 1) v).permanent := by
  let j₂ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hupd : ∀ w : Fin (m + 2) → ℝ,
      appendTwoCols cols (Pi.single i 1) w =
        (appendTwoCols cols (Pi.single i 1) 0).updateCol j₂ w := fun w => by
    ext r c
    have hclt := c.isLt
    by_cases hc : c = j₂
    · subst hc; simp [appendTwoCols, j₂]
    · have hne : c.val ≠ m + 1 := fun h => hc (Fin.ext h)
      simp only [Matrix.updateCol_ne hc, appendTwoCols, Matrix.of_apply]
      by_cases h1 : c.val < m
      · simp [h1]
      · by_cases h2 : c.val = m
        · simp [h2]
        · exact absurd (by omega : c.val = m + 1) hne
  rw [hupd v, permanent_eq_sum_col _ j₂]
  simp only [Matrix.mulVec, dotProduct, alexMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hupd (Pi.single k 1), permanent_eq_sum_col _ j₂]
  simp only [Matrix.updateCol_self, perMinor_updateCol_self, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  ring

private theorem alexMatrix_quad {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ)
    (u v : Fin (m + 2) → ℝ) :
    u ⬝ᵥ ((alexMatrix cols) *ᵥ v) = (appendTwoCols cols u v).permanent := by
  let j₁ : Fin (m + 2) := ⟨m, by omega⟩
  have hupd : ∀ w : Fin (m + 2) → ℝ,
      appendTwoCols cols w v = (appendTwoCols cols 0 v).updateCol j₁ w := fun w => by
    ext r c
    by_cases hc : c = j₁
    · subst hc; simp [appendTwoCols, j₁]
    · have hne : c.val ≠ m := fun h => hc (Fin.ext h)
      simp only [Matrix.updateCol_ne hc, appendTwoCols, Matrix.of_apply]
      by_cases h1 : c.val < m
      · simp [h1]
      · simp [h1, hne]
  rw [hupd u, permanent_eq_sum_col _ j₁]
  simp only [dotProduct, alexMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hupd (Pi.single i 1), permanent_eq_sum_col _ j₁]
  simp only [Matrix.updateCol_self, perMinor_updateCol_self, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]

/-- Key Laplace identity linking `alexMatrix` of size `m + 3` to the `(m + 2) × (m + 2)` minors
`alexMatrix (colsDel k)` obtained by dropping column `m` (`a_m`) and row `k`. -/
private theorem alexMatrix_succ_apply {m : ℕ} (cols : Fin (m + 1) → Fin (m + 3) → ℝ)
    (i j : Fin (m + 3)) :
    alexMatrix cols i j =
      ∑ k : Fin (m + 3), cols ⟨m, Nat.lt_succ_self m⟩ k *
        if hi : i = k then 0
        else if hj : j = k then 0
        else
          let colsK : Fin m → Fin (m + 2) → ℝ := fun r t => cols r.castSucc (k.succAbove t)
          let i' := Classical.choose (Fin.exists_succAbove_eq hi)
          let j' := Classical.choose (Fin.exists_succAbove_eq hj)
          alexMatrix colsK i' j' := by
  let jm : Fin (m + 3) := ⟨m, by omega⟩
  simp only [alexMatrix, Matrix.of_apply]
  rw [permanent_eq_sum_col _ jm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcolk : appendTwoCols cols (Pi.single i 1) (Pi.single j 1) k jm =
      cols ⟨m, Nat.lt_succ_self m⟩ k := by
    simp [appendTwoCols, jm]
  rw [hcolk]
  congr 1
  by_cases hi : i = k
  · simp only [hi, ↓reduceDIte]
    subst hi
    rw [perMinor, permanent_eq_sum_col _ ⟨m, by omega⟩]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : i.succAbove r ≠ i := Fin.succAbove_ne i r
    have hjm : (jm.succAbove ⟨m, by omega⟩ : Fin (m + 3)).val = m + 1 := by
      simp [Fin.succAbove, jm]
    simp [Matrix.submatrix_apply, appendTwoCols, hjm, hne]
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j = k
    · simp only [hj, ↓reduceDIte]
      subst hj
      rw [perMinor, permanent_eq_sum_col _ ⟨m + 1, by omega⟩]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : j.succAbove r ≠ j := Fin.succAbove_ne j r
      have hjm : (jm.succAbove ⟨m + 1, by omega⟩ : Fin (m + 3)).val = m + 2 := by
        simp [Fin.succAbove, jm]
      simp [Matrix.submatrix_apply, appendTwoCols, hjm, hne]
    · simp only [hj, ↓reduceDIte]
      set i' := Classical.choose (Fin.exists_succAbove_eq hi)
      set j' := Classical.choose (Fin.exists_succAbove_eq hj)
      have hi' : k.succAbove i' = i := Classical.choose_spec (Fin.exists_succAbove_eq hi)
      have hj' : k.succAbove j' = j := Classical.choose_spec (Fin.exists_succAbove_eq hj)
      simp only [perMinor]
      congr 1
      ext r c
      simp only [Matrix.submatrix_apply, appendTwoCols, Matrix.of_apply]
      by_cases hc : c.val < m
      · have h1 : (jm.succAbove c : Fin (m + 3)).val = c.val := by
          simp [Fin.succAbove, jm, Fin.lt_def, hc]
        have hlt : (jm.succAbove c : Fin (m + 3)).val < m + 1 := by omega
        simp only [hlt, dite_true, hc]
        congr 1; apply Fin.ext; simp [h1]
      · by_cases hcm : c.val = m
        · have h1 : (jm.succAbove c : Fin (m + 3)).val = m + 1 := by
            simp [Fin.succAbove, jm, Fin.lt_def, hcm]
          simp only [h1, lt_self_iff_false, dite_false, hcm, ite_true]
          simp [← hi', Pi.single_apply, (Fin.succAbove_right_injective (p := k)).eq_iff]
        · have hclt := c.isLt
          have hc1 : c.val = m + 1 := by omega
          have h1 : (jm.succAbove c : Fin (m + 3)).val = m + 2 := by
            simp [Fin.succAbove, jm, Fin.lt_def, hc1]
          have hnot1 : ¬ m + 2 < m + 1 := by omega
          have hnot2 : ¬ m + 2 = m + 1 := by omega
          simp only [h1, hnot1, dite_false, hnot2, ite_false, hc, hcm]
          simp [← hj', Pi.single_apply, (Fin.succAbove_right_injective (p := k)).eq_iff]

private theorem alexMatrix_det_ne_zero_step {m : ℕ}
    (ih : ∀ (cols : Fin m → Fin (m + 2) → ℝ),
      (∀ r i, 0 < cols r i) →
      (alexMatrix cols).det ≠ 0 ∧ posEigCount (alexMatrix_isHermitian cols) = 1)
    (cols : Fin (m + 1) → Fin (m + 3) → ℝ) (hpos : ∀ r i, 0 < cols r i) :
    (alexMatrix cols).det ≠ 0 := by
  by_contra hdet0
  obtain ⟨v, hv0, hQv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let aLast : Fin (m + 3) → ℝ := cols ⟨m, Nat.lt_succ_self m⟩
  let colsK (k : Fin (m + 3)) : Fin m → Fin (m + 2) → ℝ :=
    fun r t => cols r.castSucc (k.succAbove t)
  let vK (k : Fin (m + 3)) : Fin (m + 2) → ℝ := fun t => v (k.succAbove t)
  let aK (k : Fin (m + 3)) : Fin (m + 2) → ℝ := fun t => aLast (k.succAbove t)
  have horth : ∀ k : Fin (m + 3), vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (aK k)) = 0 := by
    intro k
    have h1 : vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (aK k)) =
        (appendTwoCols (colsK k) (vK k) (aK k)).permanent := alexMatrix_quad _ _ _
    have h2 : (appendTwoCols (colsK k) (vK k) (aK k)).permanent =
        (appendTwoCols (colsK k) (aK k) (vK k)).permanent := appendTwoCols_swap_last _ _ _
    have h3 : (alexMatrix cols *ᵥ v) k = (appendTwoCols cols (Pi.single k 1) v).permanent :=
      alexMatrix_mulVec_apply cols v k
    have h4 : (appendTwoCols cols (Pi.single k 1) v).permanent =
        (appendTwoCols (colsK k) (aK k) (vK k)).permanent := by
      let j₁ : Fin (m + 3) := ⟨m + 1, by omega⟩
      rw [permanent_eq_sum_col _ j₁]
      rw [Finset.sum_eq_single k]
      · have hcol1 : appendTwoCols cols (Pi.single k 1) v k j₁ = 1 := by
          simp [appendTwoCols, j₁]
        rw [hcol1, one_mul]
        simp only [perMinor]
        congr 1
        ext r c
        have hclt := c.isLt
        simp only [Matrix.submatrix_apply, appendTwoCols, Matrix.of_apply]
        by_cases hc : c.val < m
        · have hcv : (j₁.succAbove c : Fin (m + 3)).val = c.val := by
            simp [Fin.succAbove, j₁, Fin.lt_def, show c.val < m + 1 by omega]
          have hlt : (j₁.succAbove c : Fin (m + 3)).val < m + 1 := by omega
          simp only [hlt, dite_true, hc, colsK]
          congr 1; apply Fin.ext; exact hcv
        · by_cases hcm : c.val = m
          · have hcv : (j₁.succAbove c : Fin (m + 3)).val = m := by
              simp [Fin.succAbove, j₁, Fin.lt_def, hcm]
            have hlt : (j₁.succAbove c : Fin (m + 3)).val < m + 1 := by omega
            simp only [hlt, dite_true, hcm, lt_self_iff_false, dite_false, ite_true, aK, aLast]
            congr 1; apply Fin.ext; exact hcv
          · have hc1 : c.val = m + 1 := by omega
            have hcv : (j₁.succAbove c : Fin (m + 3)).val = m + 2 := by
              simp [Fin.succAbove, j₁, Fin.lt_def, hc1]
            have hnot1 : ¬ (j₁.succAbove c : Fin (m + 3)).val < m + 1 := by omega
            have hnot2 : ¬ (j₁.succAbove c : Fin (m + 3)).val = m + 1 := by omega
            simp only [hnot1, dite_false, hnot2, ite_false, hc, hcm, vK]
      · intro r _ hrk
        simp [appendTwoCols, j₁, Pi.single_eq_of_ne hrk]
      · intro h; exact absurd (mem_univ k) h
    rw [h1, h2, ← h4, ← h3, hQv, Pi.zero_apply]
  have hsum_zero : ∑ k : Fin (m + 3),
      aLast k * (vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (vK k))) = 0 := by
    have h0 : v ⬝ᵥ ((alexMatrix cols) *ᵥ v) = 0 := by rw [hQv, dotProduct_zero]
    rw [← h0]
    conv_rhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_rhs =>
      enter [2, i]
      rw [Finset.sum_congr rfl fun j _ => by
        rw [alexMatrix_succ_apply cols i j, Finset.sum_mul, Finset.mul_sum]]
    conv_rhs => enter [2, i]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succAbove _ k]
    simp only [dite_true, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hinner : ∀ r : Fin (m + 2),
        (∑ j : Fin (m + 3), v (k.succAbove r) *
          (aLast k * (if hi : k.succAbove r = k then 0
            else if hj : j = k then 0
            else alexMatrix (colsK k)
              (Classical.choose (Fin.exists_succAbove_eq hi))
              (Classical.choose (Fin.exists_succAbove_eq hj))) * v j)) =
        aLast k * (vK k r * ∑ s : Fin (m + 2), alexMatrix (colsK k) r s * vK k s) := by
      intro r
      rw [Fin.sum_univ_succAbove _ k]
      simp only [Fin.succAbove_ne k r, dite_false, dite_true, mul_zero, zero_mul, zero_add,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hr_eq : Classical.choose (Fin.exists_succAbove_eq (Fin.succAbove_ne k r)) = r :=
        Fin.succAbove_right_injective
          (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne k r)))
      have hs_eq : Classical.choose (Fin.exists_succAbove_eq (Fin.succAbove_ne k s)) = s :=
        Fin.succAbove_right_injective
          (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne k s)))
      simp only [Fin.succAbove_ne k s, dite_false, hr_eq, hs_eq, vK]
      ring
    conv_rhs => rw [Finset.sum_congr rfl fun r _ => hinner r]
    rw [← Finset.mul_sum]
    congr 1
  have hterm_nonpos : ∀ k : Fin (m + 3),
      aLast k * (vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (vK k))) ≤ 0 ∧
      (aLast k * (vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (vK k))) = 0 → vK k = 0) := by
    intro k
    have hIH := ih (colsK k) (fun r i => hpos r.castSucc (k.succAbove i))
    have hpos_a : 0 < aK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (aK k)) := by
      rw [alexMatrix_quad]
      refine permanent_pos_of_pos fun i j => ?_
      simp only [appendTwoCols, Matrix.of_apply]
      split_ifs <;> exact hpos _ _
    have hlor := lorentz_nonpos_of_orth (alexMatrix_isHermitian (colsK k)) hIH.1 hIH.2
      hpos_a (horth k)
    have haPos : 0 < aLast k := hpos ⟨m, Nat.lt_succ_self m⟩ k
    exact ⟨mul_nonpos_of_nonneg_of_nonpos haPos.le hlor.1,
      fun h0 => hlor.2 ((mul_eq_zero.mp h0).resolve_left haPos.ne')⟩
  have hall_zero : ∀ k : Fin (m + 3), vK k = 0 := by
    intro k
    have hneg_sum : ∑ i : Fin (m + 3),
        -(aLast i * (vK i ⬝ᵥ ((alexMatrix (colsK i)) *ᵥ (vK i)))) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have hk0 : -(aLast k * (vK k ⬝ᵥ ((alexMatrix (colsK k)) *ᵥ (vK k)))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        neg_nonneg.mpr (hterm_nonpos i).1).mp hneg_sum k (mem_univ k)
    exact (hterm_nonpos k).2 (neg_eq_zero.mp hk0)
  apply hv0
  funext i
  obtain ⟨k, hki⟩ : ∃ k : Fin (m + 3), i ≠ k :=
    if h : i = 0 then ⟨⟨1, by omega⟩, by rw [h]; simp⟩ else ⟨0, h⟩
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hki
  have := congrFun (hall_zero k) r
  simpa [vK, hr] using this

/-- Core inductive theorem for Alexandrov's inequality: for any `m` strictly positive columns
`cols : Fin m → Fin (m + 2) → ℝ`, `alexMatrix cols` is symmetric, invertible, and has
`posEigCount = 1`. -/
private theorem alexMatrix_signature :
    ∀ (m : ℕ) (cols : Fin m → Fin (m + 2) → ℝ),
      (∀ r i, 0 < cols r i) →
      (alexMatrix cols).det ≠ 0 ∧ posEigCount (alexMatrix_isHermitian cols) = 1 := by
  intro m
  induction m with
  | zero =>
    intro cols _
    have hQ : alexMatrix cols = !![(0 : ℝ), 1; 1, 0] := by
      ext i j
      simp only [alexMatrix, Matrix.of_apply]
      rw [permanent_eq_sum_col _ 0, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [perMinor, Matrix.permanent_unique, appendTwoCols, Fin.succAbove]
    have hdet : (alexMatrix cols).det ≠ 0 := by
      rw [hQ, Matrix.det_fin_two]; norm_num
    refine ⟨hdet, ?_⟩
    have hH := alexMatrix_isHermitian cols
    have h1 : 1 ≤ posEigCount hH := by
      let W := Submodule.span ℝ ({![(1 : ℝ), 1]} : Set (Fin 2 → ℝ))
      have hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ (alexMatrix cols *ᵥ v) := by
        intro v hv hv0
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨a, rfl⟩ := hv
        have ha : a ≠ 0 := fun h => hv0 (by simp [h])
        rw [hQ]
        have hcalc : (a • ![(1 : ℝ), 1]) ⬝ᵥ (!![(0 : ℝ), 1; 1, 0] *ᵥ (a • ![(1 : ℝ), 1])) =
            2 * a ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [hcalc]; positivity
      have hdim : Module.finrank ℝ W = 1 := by
        rw [finrank_span_singleton]
        intro h; have := congrFun h 0; norm_num at this
      exact hdim ▸ finrank_le_posEigCount_of_quad_pos hH hdet W hW
    have h2 : 1 + posEigCount hH ≤ 2 := by
      let W := Submodule.span ℝ ({![(1 : ℝ), -1]} : Set (Fin 2 → ℝ))
      have hW : ∀ v ∈ W, v ≠ 0 → v ⬝ᵥ (alexMatrix cols *ᵥ v) < 0 := by
        intro v hv hv0
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨a, rfl⟩ := hv
        have ha : a ≠ 0 := fun h => hv0 (by simp [h])
        rw [hQ]
        have hcalc : (a • ![(1 : ℝ), -1]) ⬝ᵥ (!![(0 : ℝ), 1; 1, 0] *ᵥ (a • ![(1 : ℝ), -1])) =
            -(2 * a ^ 2) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [hcalc]; nlinarith [sq_pos_of_ne_zero ha]
      have hdim : Module.finrank ℝ W = 1 := by
        rw [finrank_span_singleton]
        intro h; have := congrFun h 0; norm_num at this
      exact hdim ▸ finrank_add_posEigCount_le_of_quad_neg hH W hW
    omega
  | succ m ih =>
    intro cols hpos
    refine ⟨alexMatrix_det_ne_zero_step ih cols hpos, ?_⟩
    let γ : ℝ → Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := fun t =>
      alexMatrix (fun r i => (1 - t) * 1 + t * cols r i)
    have hγ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r i, 0 < (1 - t) * 1 + t * cols r i := by
      intro t ht r i
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ t := ht.1
      have h3 : 0 < cols r i := hpos r i
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have : 0 < t := lt_of_le_of_ne h2 (Ne.symm ht0)
        nlinarith
    have hγ_cont : Continuous γ := by
      refine continuous_matrix fun i j => ?_
      have hg : Continuous fun t : ℝ =>
          appendTwoCols (fun r k => (1 - t) * 1 + t * cols r k) (Pi.single i 1) (Pi.single j 1) :=
        continuous_matrix fun r c => by
          simp only [appendTwoCols, Matrix.of_apply]
          split_ifs
          · fun_prop
          · exact continuous_const
          · exact continuous_const
      exact (continuous_permanent (n := Fin (m + 3))).comp hg
    have hγ_symm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).IsHermitian := fun t _ =>
      alexMatrix_isHermitian _
    have hγ_det : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det ≠ 0 := fun t ht =>
      alexMatrix_det_ne_zero_step ih _ (hγ_pos t ht)
    have hconst := posEigCount_const_of_path γ hγ_cont hγ_symm hγ_det
    have hγ0_entry : ∀ i j : Fin (m + 3),
        γ 0 i j = if i = j then 0 else ((m + 1).factorial : ℝ) := by
      intro i j
      simp only [γ, sub_zero, one_mul, zero_mul, add_zero, alexMatrix, Matrix.of_apply]
      let j₁ : Fin (m + 3) := ⟨m + 1, by omega⟩
      let j₂ : Fin (m + 3) := ⟨m + 2, by omega⟩
      rw [Matrix.permanent]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hne : σ j₁ ≠ σ j₂ := σ.injective.ne (by simp [j₁, j₂, Fin.ext_iff])
        by_cases h1 : σ j₁ = i
        · have h2 : σ j₂ ≠ i := fun h => hne (h1.trans h.symm)
          refine Finset.prod_eq_zero (mem_univ j₂) ?_
          simp [appendTwoCols, j₂, Pi.single_eq_of_ne h2]
        · refine Finset.prod_eq_zero (mem_univ j₁) ?_
          simp [appendTwoCols, j₁, Pi.single_eq_of_ne h1]
      · simp only [hij, ↓reduceIte]
        have hfilter : ∀ σ : Equiv.Perm (Fin (m + 3)),
            (∏ c : Fin (m + 3), appendTwoCols (fun _ _ => (1 : ℝ)) (Pi.single i 1)
                (Pi.single j 1) (σ c) c) =
              if σ j₁ = i ∧ σ j₂ = j then 1 else 0 := fun σ => by
          by_cases h : σ j₁ = i ∧ σ j₂ = j
          · simp only [h, and_self, ↓reduceIte]
            refine Finset.prod_eq_one fun c _ => ?_
            have hclt := c.isLt
            simp only [appendTwoCols, Matrix.of_apply]
            split_ifs with hc1 hc2
            · rfl
            · have hc : c = j₁ := Fin.ext hc2
              subst hc; simp [h.1]
            · have hc : c = j₂ := Fin.ext (by change c.val = m + 2; omega)
              subst hc; simp [h.2]
          · simp only [h, ↓reduceIte]
            by_cases h1 : σ j₁ = i
            · have h2 : σ j₂ ≠ j := fun h2 => h ⟨h1, h2⟩
              exact Finset.prod_eq_zero (mem_univ j₂) (by simp [appendTwoCols, j₂, h2])
            · exact Finset.prod_eq_zero (mem_univ j₁) (by simp [appendTwoCols, j₁, h1])
        simp_rw [hfilter]
        rw [Finset.sum_boole]
        norm_cast
        have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 3)) =>
            σ j₁ = i ∧ σ j₂ = j).card = Fintype.card (Equiv.Perm (Fin (m + 1))) := by
          let j₂' : Fin (m + 2) := ⟨m + 1, by omega⟩
          have hj₂' : j₁.succAbove j₂' = j₂ := by
            apply Fin.ext; simp [Fin.succAbove, j₁, j₂, j₂']
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
          refine Finset.card_bij
            (fun σ _ => (permSuccEquiv j₂' (permSuccEquiv j₁ σ).2).2)
            (fun _ _ => mem_univ _) ?_ ?_
          · intro σ₁ hσ₁ σ₂ hσ₂ hEq
            rw [mem_filter] at hσ₁ hσ₂
            apply (permSuccEquiv j₁).injective
            apply Prod.ext
            · exact hσ₁.2.1.trans hσ₂.2.1.symm
            · apply (permSuccEquiv j₂').injective
              apply Prod.ext
              · apply Fin.succAbove_right_injective (p := i)
                have h1 : i.succAbove ((permSuccEquiv j₁ σ₁).2 j₂') = j := by
                  rw [← hσ₁.2.1, permSuccEquiv_snd_apply, hj₂', hσ₁.2.2]
                have h2 : i.succAbove ((permSuccEquiv j₁ σ₂).2 j₂') = j := by
                  rw [← hσ₂.2.1, permSuccEquiv_snd_apply, hj₂', hσ₂.2.2]
                exact h1.trans h2.symm
              · exact hEq
          · intro τ _
            let σ := (permSuccEquiv j₁).symm (i, (permSuccEquiv j₂').symm (j', τ))
            refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
            · exact permSuccEquiv_symm_apply_same j₁ i _
            · rw [← hj₂', permSuccEquiv_symm_apply_succAbove,
                permSuccEquiv_symm_apply_same, hj']
            · simp [σ]
        rw [hcard, Fintype.card_perm, Fintype.card_fin]
    have hpos0 : posEigCount (hγ_symm 0 ⟨le_rfl, zero_le_one⟩) = 1 := by
      have hH0 := hγ_symm 0 ⟨le_rfl, zero_le_one⟩
      have hdet0 := hγ_det 0 ⟨le_rfl, zero_le_one⟩
      have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
      have hge1 : 1 ≤ posEigCount hH0 := by
        let W := Submodule.span ℝ ({fun _ : Fin (m + 3) => (1 : ℝ)} : Set (Fin (m + 3) → ℝ))
        have hW : ∀ v ∈ W, v ≠ 0 → 0 < v ⬝ᵥ (γ 0 *ᵥ v) := by
          intro v hv hv0
          rw [Submodule.mem_span_singleton] at hv
          obtain ⟨a, rfl⟩ := hv
          have ha : a ≠ 0 := fun h => hv0 (by simp [h])
          have hmv : γ 0 *ᵥ (a • fun _ : Fin (m + 3) => (1 : ℝ)) =
              (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) * a) •
                (fun _ : Fin (m + 3) => (1 : ℝ)) := by
            ext i
            simp only [Matrix.mulVec, dotProduct, hγ0_entry, Pi.smul_apply, smul_eq_mul, mul_one,
              ite_mul, zero_mul]
            have hsum :
                ∑ j : Fin (m + 3), (if i = j then (0 : ℝ) else ((m + 1).factorial : ℝ) * a) =
                ((m + 2 : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * a) := by
              rw [← Finset.add_sum_erase _ _ (mem_univ i)]
              simp only [↓reduceIte, zero_add]
              have hcongr : ∑ j ∈ Finset.univ.erase i,
                  (if i = j then (0 : ℝ) else ((m + 1).factorial : ℝ) * a) =
                  ∑ _j ∈ Finset.univ.erase i, ((m + 1).factorial : ℝ) * a :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
                  simp [hne]
              have hcard_erase : (Finset.univ.erase i).card = m + 2 := by
                rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
                omega
              rw [hcongr, Finset.sum_const, hcard_erase, nsmul_eq_mul]
            rw [hsum]; ring
          rw [hmv]
          have hdot : (a • fun _ : Fin (m + 3) => (1 : ℝ)) ⬝ᵥ
              ((((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) * a) •
                fun _ : Fin (m + 3) => (1 : ℝ)) =
              ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) * a ^ 2 := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hdot]; positivity
        have hdim : Module.finrank ℝ W = 1 := by
          rw [finrank_span_singleton]
          intro h; have := congrFun h 0; norm_num at this
        exact hdim ▸ finrank_le_posEigCount_of_quad_pos hH0 hdet0 W hW
      have hle1 : m + 2 + posEigCount hH0 ≤ m + 3 := by
        let φ : (Fin (m + 3) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun v => ∑ i, v i
            map_add' := fun u v => Finset.sum_add_distrib
            map_smul' := fun a v => by simp [Finset.mul_sum] }
        let W := LinearMap.ker φ
        have hW : ∀ v ∈ W, v ≠ 0 → v ⬝ᵥ (γ 0 *ᵥ v) < 0 := by
          intro v hv hv0
          have hvsum : ∑ j : Fin (m + 3), v j = 0 := LinearMap.mem_ker.mp hv
          have hmv : γ 0 *ᵥ v = (-((m + 1).factorial : ℝ)) • v := by
            ext i
            simp only [Matrix.mulVec, dotProduct, hγ0_entry, Pi.smul_apply, smul_eq_mul,
              ite_mul, zero_mul]
            rw [← Finset.add_sum_erase _ _ (mem_univ i)]
            simp only [↓reduceIte, zero_add]
            have hcongr : ∑ j ∈ Finset.univ.erase i,
                (if i = j then (0 : ℝ) else ((m + 1).factorial : ℝ) * v j) =
                ∑ j ∈ Finset.univ.erase i, ((m + 1).factorial : ℝ) * v j :=
              Finset.sum_congr rfl fun j hj => by
                have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
                simp [hne]
            rw [hcongr, ← Finset.mul_sum]
            have herase : ∑ j ∈ Finset.univ.erase i, v j = -v i := by
              have h := Finset.add_sum_erase Finset.univ v (mem_univ i)
              linarith
            rw [herase]; ring
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hvv : 0 < v ⬝ᵥ v := by
            have hex : ∃ i, v i ≠ 0 := by
              by_contra hall; push Not at hall; exact hv0 (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ i,
              mul_self_pos.mpr hi⟩
          nlinarith
        have hdim : m + 2 ≤ Module.finrank ℝ W := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hdom : Module.finrank ℝ (Fin (m + 3) → ℝ) = m + 3 := by simp
          have hcod : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
            simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
          change m + 2 ≤ Module.finrank ℝ (LinearMap.ker φ)
          omega
        exact (Nat.add_le_add_right hdim _).trans
          (finrank_add_posEigCount_le_of_quad_neg hH0 W hW)
      omega
    have hpos1 : posEigCount (hγ_symm 1 ⟨zero_le_one, le_rfl⟩) = 1 := hconst.trans hpos0
    have hγ1 : γ 1 = alexMatrix cols := by simp [γ]
    have hheq : posEigCount (hγ_symm 1 ⟨zero_le_one, le_rfl⟩) =
        posEigCount (alexMatrix_isHermitian cols) := by
      congr! 1
    exact hheq.symm.trans hpos1

/-- **Alexandrov's permanent inequality** for nonnegative columns:
for any `m` nonnegative columns `cols : Fin m → Fin (m + 2) → ℝ`, any nonnegative `b`, and any
`c : Fin (m + 2) → ℝ`,
`per(cols, b, b) * per(cols, c, c) ≤ per(cols, b, c) ^ 2`. -/
theorem alexandrov_permanent_ineq {m : ℕ} (cols : Fin m → Fin (m + 2) → ℝ)
    (hcols : ∀ r i, 0 ≤ cols r i) (b : Fin (m + 2) → ℝ) (hb : ∀ i, 0 ≤ b i)
    (c : Fin (m + 2) → ℝ) :
    (appendTwoCols cols b b).permanent * (appendTwoCols cols c c).permanent ≤
      (appendTwoCols cols b c).permanent ^ 2 := by
  -- For every `ε > 0`, perturb `cols` and `b` by `+ ε` so they are strictly positive.
  have hpos_case : ∀ ε : ℝ, 0 < ε →
      (appendTwoCols (fun r i => cols r i + ε) (fun i => b i + ε) (fun i => b i + ε)).permanent *
        (appendTwoCols (fun r i => cols r i + ε) c c).permanent ≤
      (appendTwoCols (fun r i => cols r i + ε) (fun i => b i + ε) c).permanent ^ 2 := by
    intro ε hε
    let colsε : Fin m → Fin (m + 2) → ℝ := fun r i => cols r i + ε
    let bε : Fin (m + 2) → ℝ := fun i => b i + ε
    have hcolsε : ∀ r i, 0 < colsε r i := fun r i => by linarith [hcols r i]
    have hbε : ∀ i, 0 < bε i := fun i => by linarith [hb i]
    obtain ⟨hdet, hpos1⟩ := alexMatrix_signature m colsε hcolsε
    have hb_quad : 0 < bε ⬝ᵥ ((alexMatrix colsε) *ᵥ bε) := by
      rw [alexMatrix_quad]
      refine permanent_pos_of_pos fun i j => ?_
      simp only [appendTwoCols, Matrix.of_apply]
      split_ifs
      · exact hcolsε _ _
      · exact hbε _
      · exact hbε _
    have hcs := lorentz_cauchy_schwarz (alexMatrix_isHermitian colsε) hdet hpos1 hb_quad c
    rw [alexMatrix_quad, alexMatrix_quad, alexMatrix_quad,
      appendTwoCols_swap_last colsε c bε] at hcs
    exact hcs
  -- Pass to the limit `ε → 0⁺` via continuity of `Matrix.permanent`.
  let lhs (ε : ℝ) : ℝ :=
    (appendTwoCols (fun r i => cols r i + ε) (fun i => b i + ε) (fun i => b i + ε)).permanent *
      (appendTwoCols (fun r i => cols r i + ε) c c).permanent
  let rhs (ε : ℝ) : ℝ :=
    (appendTwoCols (fun r i => cols r i + ε) (fun i => b i + ε) c).permanent ^ 2
  have hcont_mat : ∀ (u v : ℝ → Fin (m + 2) → ℝ),
      (∀ i, Continuous fun ε => u ε i) → (∀ i, Continuous fun ε => v ε i) →
      Continuous fun ε => (appendTwoCols (fun r i => cols r i + ε) (u ε) (v ε)).permanent := by
    intro u v hu hv
    have hg : Continuous fun ε : ℝ => appendTwoCols (fun r i => cols r i + ε) (u ε) (v ε) :=
      continuous_matrix fun i j => by
        simp only [appendTwoCols, Matrix.of_apply]
        split_ifs
        · exact continuous_const.add continuous_id
        · exact hu i
        · exact hv i
    exact (continuous_permanent (n := Fin (m + 2))).comp hg
  have hL : Continuous lhs :=
    (hcont_mat (fun ε i => b i + ε) (fun ε i => b i + ε)
      (fun i => continuous_const.add continuous_id)
      (fun i => continuous_const.add continuous_id)).mul
    (hcont_mat (fun _ => c) (fun _ => c)
      (fun _ => continuous_const) (fun _ => continuous_const))
  have hR : Continuous rhs :=
    (hcont_mat (fun ε i => b i + ε) (fun _ => c)
      (fun i => continuous_const.add continuous_id)
      (fun _ => continuous_const)).pow 2
  have hlimL : Tendsto (fun k : ℕ => lhs (1 / (k + 1 : ℝ))) atTop (nhds (lhs 0)) :=
    hL.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimR : Tendsto (fun k : ℕ => rhs (1 / (k + 1 : ℝ))) atTop (nhds (rhs 0)) :=
    hR.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : lhs 0 ≤ rhs 0 := le_of_tendsto_of_tendsto hlimL hlimR
    (Eventually.of_forall fun k => hpos_case (1 / (k + 1 : ℝ)) (by positivity))
  simpa [lhs, rhs] using hle

end Alexandrov


end CslibFrontier.Matrix
