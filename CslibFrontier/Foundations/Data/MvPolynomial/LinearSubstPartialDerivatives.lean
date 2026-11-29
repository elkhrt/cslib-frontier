/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate (CslibFrontier, partial-derivative rank under linear substitutions)

public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Linear substitutions and partial-derivative rank

This module establishes algebraic properties of the `k`-th order partial-derivative operator
`MvPolynomial.partialDerivatives k` under additions, scalar multiplications, variable shifts, and
linear substitutions (`MvPolynomial.linearSubst`):

* `MvPolynomial.rank_partialDerivatives_le_of_map_le`: monotonicity under linear maps transporting
  all `k`-th order partial derivatives.
* `MvPolynomial.rank_partialDerivatives_zero`: vanishing on the zero polynomial.
* `MvPolynomial.rank_partialDerivatives_add_le`: subadditivity of partial-derivative rank.
* `MvPolynomial.rank_partialDerivatives_smul_le`: scalar-multiplication bound.
* `MvPolynomial.iteratedPDeriv_linearSubst_mem`: iterated chain rule placing every `k`-th order
  partial derivative of `linearSubst A p` inside the image of `partialDerivatives k p`.
* `MvPolynomial.rank_partialDerivatives_linearSubst_le`: general linear substitutions do not
  increase partial-derivative rank.
* `MvPolynomial.rank_partialDerivatives_linearSubst_eq_of_isUnit`: invertible linear substitutions
  preserve partial-derivative rank.
* `MvPolynomial.rank_partialDerivatives_shift_eq`: variable shifts preserve partial-derivative rank.
-/

@[expose] public section

namespace MvPolynomial

universe u v

variable {K : Type u} [Field K]

section Subadditive

variable {σ : Type v} [Fintype σ]

theorem rank_partialDerivatives_le_of_map_le {τ : Type v} [Fintype τ] {k : ℕ}
    {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (L : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (hL : ∀ β : Fin k → τ, iteratedPDeriv β g ∈
      Submodule.map L (LinearMap.range (partialDerivatives k f))) :
    (partialDerivatives k g).rank ≤ (partialDerivatives k f).rank := by
  have hle : LinearMap.range (partialDerivatives k g) ≤
      Submodule.map L (LinearMap.range (partialDerivatives k f)) := by
    rw [range_partialDerivatives, Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    exact hL β
  calc (partialDerivatives k g).rank
      ≤ Module.rank K (Submodule.map L (LinearMap.range (partialDerivatives k f))) :=
        Submodule.rank_mono hle
    _ ≤ (partialDerivatives k f).rank := _root_.rank_map_le L _

@[simp]
theorem rank_partialDerivatives_zero (k : ℕ) :
    (partialDerivatives (R := K) (σ := σ) k 0).rank = 0 := by
  simp [LinearMap.rank]

theorem rank_partialDerivatives_add_le (k : ℕ) (f g : MvPolynomial σ K) :
    (partialDerivatives k (f + g)).rank ≤
      (partialDerivatives k f).rank + (partialDerivatives k g).rank := by
  set Sf := LinearMap.range (partialDerivatives k f)
  set Sg := LinearMap.range (partialDerivatives k g)
  have hle : LinearMap.range (partialDerivatives k (f + g)) ≤ Sf ⊔ Sg := by
    rw [range_partialDerivatives, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [map_add]
    have hmf : iteratedPDeriv α f ∈ Sf := by
      rw [show Sf = Submodule.span K (Set.range fun β : Fin k → σ => iteratedPDeriv β f) from
        range_partialDerivatives k f]
      exact Submodule.subset_span ⟨α, rfl⟩
    have hmg : iteratedPDeriv α g ∈ Sg := by
      rw [show Sg = Submodule.span K (Set.range fun β : Fin k → σ => iteratedPDeriv β g) from
        range_partialDerivatives k g]
      exact Submodule.subset_span ⟨α, rfl⟩
    exact Submodule.add_mem_sup hmf hmg
  calc (partialDerivatives k (f + g)).rank
      ≤ Module.rank K (Sf ⊔ Sg : Submodule K (MvPolynomial σ K)) := Submodule.rank_mono hle
    _ ≤ Module.rank K (Sf ⊔ Sg : Submodule K (MvPolynomial σ K)) +
          Module.rank K (Sf ⊓ Sg : Submodule K (MvPolynomial σ K)) := le_self_add
    _ = (partialDerivatives k f).rank + (partialDerivatives k g).rank :=
        Submodule.rank_sup_add_rank_inf_eq Sf Sg

theorem rank_partialDerivatives_smul_le (k : ℕ) (c : K) (f : MvPolynomial σ K) :
    (partialDerivatives k (c • f)).rank ≤ (partialDerivatives k f).rank := by
  refine rank_partialDerivatives_le_of_map_le (c • LinearMap.id) fun β => ?_
  refine ⟨iteratedPDeriv β f, ?_, by simp⟩
  rw [range_partialDerivatives]
  exact Submodule.subset_span ⟨β, rfl⟩

end Subadditive

section LinearSubstInvariance

variable {σ τ : Type v} [Fintype σ] [Fintype τ]

theorem iteratedPDeriv_linearSubst_mem (A : Matrix σ τ K) {k : ℕ} (β : Fin k → τ)
    (p : MvPolynomial σ K) :
    iteratedPDeriv β (linearSubst A p) ∈
      Submodule.map (linearSubst A).toLinearMap (LinearMap.range (partialDerivatives k p)) := by
  induction k with
  | zero =>
    refine ⟨p, ?_, by simp [iteratedPDeriv_zero]⟩
    rw [range_partialDerivatives]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [iteratedPDeriv_zero]⟩
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply]
    obtain ⟨q, hq, hqe⟩ := ih (Fin.tail β)
    have hqe' : linearSubst A q = iteratedPDeriv (Fin.tail β) (linearSubst A p) := hqe
    rw [← hqe', pderiv_linearSubst]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine ⟨pderiv i q, ?_, rfl⟩
    rw [range_partialDerivatives] at hq ⊢
    have hmap : pderiv i q ∈ Submodule.map (pderiv i).toLinearMap
        (Submodule.span K (Set.range fun α : Fin k → σ => iteratedPDeriv α p)) :=
      Submodule.mem_map_of_mem hq
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons i α, by simp [iteratedPDeriv_succ_apply]⟩

theorem rank_partialDerivatives_linearSubst_le (A : Matrix σ τ K) (k : ℕ)
    (p : MvPolynomial σ K) :
    (partialDerivatives k (linearSubst A p)).rank ≤ (partialDerivatives k p).rank :=
  rank_partialDerivatives_le_of_map_le (linearSubst A).toLinearMap fun β =>
    iteratedPDeriv_linearSubst_mem A β p

theorem rank_partialDerivatives_linearSubst_eq_of_isUnit [DecidableEq σ]
    (A : Matrix σ σ K) (hA : IsUnit A.det) (k : ℕ) (p : MvPolynomial σ K) :
    (partialDerivatives k (linearSubst A p)).rank = (partialDerivatives k p).rank := by
  apply le_antisymm
  · exact rank_partialDerivatives_linearSubst_le A k p
  · have hinv : linearSubst A⁻¹ (linearSubst A p) = p := by
      rw [linearSubst_linearSubst, Matrix.mul_nonsing_inv _ hA, linearSubst_one]
    calc (partialDerivatives k p).rank
        = (partialDerivatives k (linearSubst A⁻¹ (linearSubst A p))).rank := by rw [hinv]
      _ ≤ (partialDerivatives k (linearSubst A p)).rank :=
          rank_partialDerivatives_linearSubst_le A⁻¹ k _

theorem rank_partialDerivatives_shift_eq (γ : σ → K) (k : ℕ) (p : MvPolynomial σ K) :
    (partialDerivatives k (shift γ p)).rank = (partialDerivatives k p).rank := by
  have hle : ∀ (c : σ → K) (f : MvPolynomial σ K),
      (partialDerivatives k (shift c f)).rank ≤ (partialDerivatives k f).rank := fun c f => by
    refine rank_partialDerivatives_le_of_map_le (shift c).toLinearMap fun β => ?_
    refine ⟨iteratedPDeriv β f, ?_, (iteratedPDeriv_shift c β f).symm⟩
    rw [range_partialDerivatives]
    exact Submodule.subset_span ⟨β, rfl⟩
  apply le_antisymm (hle γ p)
  have hinv : shift (-γ) (shift γ p) = p := by
    have hcomp : (shift (-γ)).comp (shift γ) = AlgHom.id K (MvPolynomial σ K) := by
      apply algHom_ext
      intro i
      simp [shift_X]
    exact AlgHom.congr_fun hcomp p
  calc (partialDerivatives k p).rank
      = (partialDerivatives k (shift (-γ) (shift γ p))).rank := by rw [hinv]
    _ ≤ (partialDerivatives k (shift γ p)).rank := hle (-γ) _

end LinearSubstInvariance

end MvPolynomial
