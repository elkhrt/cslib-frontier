/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BranchingProgramDeterminant
import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Layered Algebraic Branching Programs, Homogenization, and Determinant Representation

This module formalizes layered algebraic branching programs (ABPs) whose edges are labeled by
affine (degree at most `1`) multivariate polynomials, together with two fundamental structural
transformations:
* Homogenization of a layered ABP without increasing vertex count (`homogenize`,
  `homogenize_exists`).
* Representation of `1 + g(ȳ)` as the determinant of an `r × r` affine matrix whose proper
  leading principal minors are all `1` (`exists_affineMatrix_det_one_add`), reducing ABP path
  evaluation to determinant identities via strict upper-triangular adjugate formulas.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredABP`: layered ABP structure with
  affine edge labels and unique source and sink.
* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredABP.computePoly`: formal polynomial
  computed by a layered ABP.
* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredABP.homogenize`: homogeneous ABP in an
  extra homogenizing variable.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredABP.homogenize_exists`: every layered
  ABP admits a homogeneous layered ABP on no more vertices specializing to the original polynomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.LayeredABP.exists_affineMatrix_det_one_add`:
  an `r`-vertex layered ABP computing `g` yields an `r × r` affine matrix `A` with `det A = 1 + g`
  and unit proper leading principal minors.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Matrix Finset

universe u

/-- A layered algebraic branching program (ABP) over `F` in `ℓ` variables with `depth` edge layers
and affine (degree `≤ 1`) edge labels. Layer `0` has a single source vertex and layer `depth` has
a single sink vertex. -/
structure LayeredABP (F : Type u) (ℓ : ℕ) where
  /-- Number of edge layers (paths from source to sink have length `depth`). -/
  depth : ℕ
  /-- Number of vertices in each layer `0, ..., depth`. -/
  width : Fin (depth + 1) → ℕ
  /-- Single source in layer `0`. -/
  width_zero : width 0 = 1
  /-- Single sink in layer `depth`. -/
  width_last : width (Fin.last depth) = 1
  /-- Linear coefficients of the affine label on edge `(u, v)` from layer `k` to layer `k + 1`. -/
  linWeight : (k : Fin depth) → Fin (width k.castSucc) → Fin (width k.succ) → Fin ℓ → F
  /-- Constant term of the affine label on edge `(u, v)` from layer `k` to layer `k + 1`. -/
  constWeight : (k : Fin depth) → Fin (width k.castSucc) → Fin (width k.succ) → F

namespace LayeredABP

variable {F : Type u} {ℓ : ℕ}

/-- Total number of vertices of a layered ABP. -/
@[expose] def numVertices (P : LayeredABP F ℓ) : ℕ :=
  ∑ k : Fin (P.depth + 1), P.width k

/-- The affine polynomial labeling edge `(u, v)` from layer `k` to layer `k + 1`. -/
@[expose] noncomputable def edgePoly [CommSemiring F] (P : LayeredABP F ℓ) (k : Fin P.depth)
    (u : Fin (P.width k.castSucc)) (v : Fin (P.width k.succ)) : MvPolynomial (Fin ℓ) F :=
  C (P.constWeight k u v) + ∑ i : Fin ℓ, C (P.linWeight k u v i) * X i

/-- Total polynomial weight of all paths from the source to vertex `v` in layer `k`. -/
noncomputable def pathPoly [CommSemiring F] (P : LayeredABP F ℓ) :
    (k : Fin (P.depth + 1)) → Fin (P.width k) → MvPolynomial (Fin ℓ) F :=
  Fin.induction
    (fun _ ↦ 1)
    (fun k prev v ↦ ∑ u : Fin (P.width k.castSucc), prev u * P.edgePoly k u v)

@[simp] theorem pathPoly_zero [CommSemiring F] (P : LayeredABP F ℓ) (u : Fin (P.width 0)) :
    P.pathPoly 0 u = 1 := by
  rfl

@[simp] theorem pathPoly_succ [CommSemiring F] (P : LayeredABP F ℓ) (k : Fin P.depth)
    (v : Fin (P.width k.succ)) :
    P.pathPoly k.succ v =
      ∑ u : Fin (P.width k.castSucc), P.pathPoly k.castSucc u * P.edgePoly k u v := by
  unfold pathPoly
  rw [Fin.induction_succ]

/-- The polynomial computed by the layered ABP (path-sum at the unique sink). -/
@[expose] noncomputable def computePoly [CommSemiring F] (P : LayeredABP F ℓ) :
    MvPolynomial (Fin ℓ) F :=
  P.pathPoly (Fin.last P.depth) ⟨0, by rw [P.width_last]; exact Nat.zero_lt_one⟩

/-- Predicate that a polynomial `p ∈ F[x₁, ..., x_ℓ]` is affine (degree at most `1`), witnessed by
explicit linear and constant coefficients. -/
@[expose] def IsAffinePoly [CommSemiring F] (p : MvPolynomial (Fin ℓ) F) : Prop :=
  ∃ (c : F) (a : Fin ℓ → F), p = C c + ∑ i : Fin ℓ, C (a i) * X i

theorem isAffinePoly_zero [CommSemiring F] : IsAffinePoly (0 : MvPolynomial (Fin ℓ) F) :=
  ⟨0, 0, by simp⟩

theorem isAffinePoly_C [CommSemiring F] (c : F) : IsAffinePoly (C c : MvPolynomial (Fin ℓ) F) :=
  ⟨c, 0, by simp⟩

theorem isAffinePoly_one [CommSemiring F] : IsAffinePoly (1 : MvPolynomial (Fin ℓ) F) :=
  ⟨1, 0, by simp⟩

theorem isAffinePoly_edgePoly [CommSemiring F] (P : LayeredABP F ℓ) (k : Fin P.depth)
    (u : Fin (P.width k.castSucc)) (v : Fin (P.width k.succ)) :
    IsAffinePoly (P.edgePoly k u v) :=
  ⟨P.constWeight k u v, P.linWeight k u v, rfl⟩

theorem isAffinePoly_neg [CommRing F] {p : MvPolynomial (Fin ℓ) F} (hp : IsAffinePoly p) :
    IsAffinePoly (-p) := by
  obtain ⟨c, a, rfl⟩ := hp
  refine ⟨-c, fun i ↦ -a i, ?_⟩
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

theorem isAffinePoly_add [CommSemiring F] {p q : MvPolynomial (Fin ℓ) F}
    (hp : IsAffinePoly p) (hq : IsAffinePoly q) : IsAffinePoly (p + q) := by
  obtain ⟨c₁, a₁, rfl⟩ := hp
  obtain ⟨c₂, a₂, rfl⟩ := hq
  refine ⟨c₁ + c₂, fun i ↦ a₁ i + a₂ i, ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ac_rfl

theorem isAffinePoly_sub [CommRing F] {p q : MvPolynomial (Fin ℓ) F}
    (hp : IsAffinePoly p) (hq : IsAffinePoly q) : IsAffinePoly (p - q) := by
  rw [sub_eq_add_neg]
  exact isAffinePoly_add hp (isAffinePoly_neg hq)

/-! ### Homogenization of a layered ABP without increasing vertex count -/

/-- **Homogenization of a layered ABP**: homogenize a layered ABP `P` in `ℓ` variables by
multiplying every constant term in every edge label by a new variable `z = Fin.last ℓ`,
preserving `depth` and `numVertices`. -/
abbrev homogenize [Zero F] (P : LayeredABP F ℓ) : LayeredABP F (ℓ + 1) where
  depth := P.depth
  width := P.width
  width_zero := P.width_zero
  width_last := P.width_last
  linWeight k u v := Fin.snoc (P.linWeight k u v) (P.constWeight k u v)
  constWeight _ _ _ := 0

@[simp] theorem numVertices_homogenize [Zero F] (P : LayeredABP F ℓ) :
    P.homogenize.numVertices = P.numVertices := by
  rfl

@[simp] theorem depth_homogenize [Zero F] (P : LayeredABP F ℓ) :
    P.homogenize.depth = P.depth := by
  rfl

theorem isHomogeneous_edgePoly_homogenize [CommSemiring F] (P : LayeredABP F ℓ) (k : Fin P.depth)
    (u : Fin (P.width k.castSucc)) (v : Fin (P.width k.succ)) :
    (P.homogenize.edgePoly k u v).IsHomogeneous 1 := by
  simp only [edgePoly, map_zero, zero_add]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin (ℓ + 1)) _).mul (MvPolynomial.isHomogeneous_X F i)

theorem isHomogeneous_pathPoly_homogenize [CommSemiring F] (P : LayeredABP F ℓ)
    (k : Fin (P.depth + 1)) (v : Fin (P.width k)) :
    (P.homogenize.pathPoly k v).IsHomogeneous k.val := by
  induction k using Fin.induction with
  | zero =>
    rw [P.homogenize.pathPoly_zero]
    exact MvPolynomial.isHomogeneous_one (Fin (ℓ + 1)) F
  | succ k ih =>
    rw [P.homogenize.pathPoly_succ k v]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
    simpa [Fin.val_succ] using (ih u).mul (P.isHomogeneous_edgePoly_homogenize k u v)

/-- **Homogeneity of the homogenized ABP**: `P.homogenize.computePoly` is homogeneous of degree
`P.depth`. -/
theorem isHomogeneous_computePoly_homogenize [CommSemiring F] (P : LayeredABP F ℓ) :
    P.homogenize.computePoly.IsHomogeneous P.depth := by
  simpa [computePoly, homogenize] using
    P.isHomogeneous_pathPoly_homogenize (Fin.last P.depth)
      ⟨0, by rw [P.width_last]; exact Nat.zero_lt_one⟩

/-- **Specialization at `z = 1`**: setting the homogenizing variable `Fin.last ℓ` to `1`
recovers `P.computePoly`. -/
theorem aeval_snoc_one_homogenize [CommSemiring F] (P : LayeredABP F ℓ) :
    aeval (Fin.snoc (X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1) P.homogenize.computePoly =
      P.computePoly := by
  have hedge : ∀ (k : Fin P.depth) (u : Fin (P.width k.castSucc)) (v : Fin (P.width k.succ)),
      aeval (Fin.snoc (X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1) (P.homogenize.edgePoly k u v) =
        P.edgePoly k u v := by
    intro k u v
    simp only [edgePoly, map_add, map_zero, zero_add, map_sum, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
    rw [add_comm]
  have hpath : ∀ (k : Fin (P.depth + 1)) (v : Fin (P.width k)),
      aeval (Fin.snoc (X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1) (P.homogenize.pathPoly k v) =
        P.pathPoly k v := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro v
      rw [P.homogenize.pathPoly_zero, P.pathPoly_zero, map_one]
    | succ k ih =>
      intro v
      rw [P.homogenize.pathPoly_succ k v, P.pathPoly_succ k v, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_mul, ih u, hedge k u v]
  exact hpath (Fin.last P.depth) ⟨0, by rw [P.width_last]; exact Nat.zero_lt_one⟩

/-- If some intermediate layer of `P` is empty (`width k = 0`), then `P.computePoly = 0`. -/
theorem computePoly_eq_zero_of_width_zero [CommSemiring F] (P : LayeredABP F ℓ)
    {k₀ : Fin (P.depth + 1)} (hk₀ : P.width k₀ = 0) : P.computePoly = 0 := by
  have hzero : ∀ (k : Fin (P.depth + 1)), k₀ ≤ k → ∀ v : Fin (P.width k), P.pathPoly k v = 0 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro hle v
      have hk : k₀ = 0 := le_antisymm hle (Fin.zero_le k₀)
      rw [hk] at hk₀
      exact absurd v.isLt (by omega)
    | succ k ih =>
      intro hle v
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd v.isLt (by omega)
      · rw [pathPoly_succ]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hle' : k₀ ≤ k.castSucc := Fin.le_castSucc_iff.2 hlt
        rw [ih hle' u, zero_mul]
  exact hzero (Fin.last P.depth) (Fin.le_last k₀) _

/-- Zero-computing layered ABP of depth `1` with `2` vertices (1 source, 1 sink, zero edge). -/
abbrev zeroABP (F : Type u) [Zero F] (ℓ : ℕ) : LayeredABP F ℓ where
  depth := 1
  width := fun _ ↦ 1
  width_zero := rfl
  width_last := rfl
  linWeight _ _ _ _ := 0
  constWeight _ _ _ := 0

theorem computePoly_zeroABP [CommSemiring F] : (zeroABP F ℓ).computePoly = 0 := by
  unfold computePoly
  have h1 : Fin.last 1 = (0 : Fin 1).succ := rfl
  rw [h1, (zeroABP F ℓ).pathPoly_succ]
  simp [zeroABP, edgePoly]

theorem numVertices_zeroABP [Zero F] : (zeroABP F ℓ).numVertices = 2 := by
  change ∑ _k : Fin 2, 1 = 2
  simp

/-- **Packaged homogenization without vertex blow-up**: for any layered ABP `P` on `m` vertices
(`m ≥ 1`), there is a homogeneous polynomial `ĝ ∈ F[ȳ, z]` of degree `D < m` (or `D = 1` when
`g = 0`) computed by a layered ABP on at most `m` vertices such that `ĝ(ȳ, 1) = P.computePoly`. -/
theorem homogenize_exists [CommSemiring F] (P : LayeredABP F ℓ) :
    ∃ (Q : LayeredABP F (ℓ + 1)),
      Q.numVertices ≤ P.numVertices ∧
      (∀ k, 0 < Q.width k) ∧
      Q.depth < Q.numVertices ∧
      Q.computePoly.IsHomogeneous Q.depth ∧
      aeval (Fin.snoc (X : Fin ℓ → MvPolynomial (Fin ℓ) F) 1) Q.computePoly = P.computePoly := by
  by_cases hall : ∀ k, 0 < P.width k
  · refine ⟨P.homogenize, le_rfl, hall, ?_, P.isHomogeneous_computePoly_homogenize,
      P.aeval_snoc_one_homogenize⟩
    have hsum : P.depth + 1 ≤ P.numVertices := by
      calc P.depth + 1 = ∑ _k : Fin (P.depth + 1), 1 := by simp
        _ ≤ ∑ k : Fin (P.depth + 1), P.width k := Finset.sum_le_sum fun k _ ↦ hall k
    exact Nat.lt_of_succ_le hsum
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hk₀0 : P.width k₀ = 0 := Nat.eq_zero_of_le_zero hk₀
    have hP0 : P.computePoly = 0 := P.computePoly_eq_zero_of_width_zero hk₀0
    have hdepth_pos : 0 < P.depth := by
      by_contra h0
      have hd : P.depth = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
      have hk0 : k₀ = 0 := Fin.ext (by omega)
      rw [hk0, P.width_zero] at hk₀0
      exact one_ne_zero hk₀0
    have h2 : 2 ≤ P.numVertices := by
      have hne : (0 : Fin (P.depth + 1)) ≠ Fin.last P.depth := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hsub : ({0, Fin.last P.depth} : Finset (Fin (P.depth + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc 2 = P.width 0 + P.width (Fin.last P.depth) := by rw [P.width_zero, P.width_last]
        _ = ∑ k ∈ ({0, Fin.last P.depth} : Finset (Fin (P.depth + 1))), P.width k := by
            rw [Finset.sum_pair hne]
        _ ≤ P.numVertices := Finset.sum_le_sum_of_subset hsub
    refine ⟨zeroABP F (ℓ + 1), by simpa [numVertices_zeroABP] using h2,
      fun _ ↦ Nat.zero_lt_one, by rw [numVertices_zeroABP]; change 1 < 2; omega, ?_, ?_⟩
    · rw [computePoly_zeroABP]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · rw [computePoly_zeroABP, map_zero, hP0]

/-! ### Expressing a layered ABP as a determinant with unit leading principal minors -/

/-- Order-preserving bijection flattening layered vertices `(k, v)` into `Fin P.numVertices`,
sending layer `0` (source) to `0` and layer `depth` (sink) to `Fin.last (P.numVertices - 1)`. -/
private def vertexOffset (P : LayeredABP F ℓ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (P.depth + 1) ↦ j.val < k), P.width j

private theorem vertexOffset_zero (P : LayeredABP F ℓ) : P.vertexOffset 0 = 0 := by
  simp [vertexOffset]

private theorem vertexOffset_succ (P : LayeredABP F ℓ) (k : Fin (P.depth + 1)) :
    P.vertexOffset (k.val + 1) = P.vertexOffset k.val + P.width k := by
  simp only [vertexOffset]
  have hset : (Finset.univ.filter fun j : Fin (P.depth + 1) ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter fun j : Fin (P.depth + 1) ↦ j.val < k.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp

private theorem vertexOffset_last_add (P : LayeredABP F ℓ) :
    P.vertexOffset (P.depth + 1) = P.numVertices := by
  simp only [vertexOffset, numVertices]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact j.isLt

private theorem vertexOffset_mono (P : LayeredABP F ℓ) {a b : ℕ} (hab : a ≤ b) :
    P.vertexOffset a ≤ P.vertexOffset b :=
  Finset.sum_le_sum_of_subset fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega

/-- Map a layered vertex `(k, u)` to its flat index in `Fin P.numVertices`. -/
private def flatIdx (P : LayeredABP F ℓ) (p : Σ k : Fin (P.depth + 1), Fin (P.width k)) :
    Fin P.numVertices :=
  ⟨P.vertexOffset p.1.val + p.2.val, by
    have h1 : P.vertexOffset p.1.val + p.2.val < P.vertexOffset (p.1.val + 1) := by
      rw [P.vertexOffset_succ p.1]; omega
    exact lt_of_lt_of_le h1 (P.vertexOffset_mono p.1.isLt |>.trans_eq P.vertexOffset_last_add)⟩

private theorem flatIdx_strictMono_layer (P : LayeredABP F ℓ)
    {p q : Σ k : Fin (P.depth + 1), Fin (P.width k)} (hk : p.1 < q.1) :
    P.flatIdx p < P.flatIdx q := by
  simp only [flatIdx, Fin.lt_def]
  have h1 : P.vertexOffset p.1.val + p.2.val < P.vertexOffset (p.1.val + 1) := by
    rw [P.vertexOffset_succ p.1]; omega
  have h2 : P.vertexOffset (p.1.val + 1) ≤ P.vertexOffset q.1.val :=
    P.vertexOffset_mono (Nat.succ_le_of_lt hk)
  omega

private theorem flatIdx_injective (P : LayeredABP F ℓ) : Function.Injective P.flatIdx := by
  rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (P.flatIdx_strictMono_layer hlt))
  · simp only [flatIdx, Fin.mk.injEq, add_right_inj] at h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  · exact absurd h.symm (ne_of_lt (P.flatIdx_strictMono_layer hgt))

private noncomputable def flatEquiv (P : LayeredABP F ℓ) :
    (Σ k : Fin (P.depth + 1), Fin (P.width k)) ≃ Fin P.numVertices :=
  Equiv.ofBijective P.flatIdx
    ((Fintype.bijective_iff_injective_and_card P.flatIdx).2
      ⟨P.flatIdx_injective, by rw [Fintype.card_sigma, Fintype.card_fin]; simp [numVertices]⟩)

/-- **Determinant representation of a layered ABP**: if `g ∈ F[ȳ]` is computed by a layered ABP
`P` with at most `r` vertices (`r ≥ 1`), then there exists an `r × r` matrix `A` over `F[ȳ]` with
affine (degree `≤ 1`) entries such that `det(A) = 1 + g(ȳ)` and `det(A_{[k], [k]}) = 1` for every
`1 ≤ k < r`. -/
theorem exists_affineMatrix_det_one_add [CommRing F] (P : LayeredABP F ℓ) {r : ℕ}
    (hr : P.numVertices ≤ r) (hr1 : 1 ≤ r) :
    ∃ A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin ℓ) F),
      (∀ i j, IsAffinePoly (A i j)) ∧
      A.det = 1 + P.computePoly ∧
      ∀ (k : ℕ) (hk : k < r),
        (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 := by
  by_cases hd0 : P.depth = 0
  · -- Depth 0: source = sink, computePoly = 1. Use diag(1, ..., 1, 2).
    have hcomp : P.computePoly = 1 := by
      unfold computePoly
      generalize_proofs h
      revert h
      have hlast : Fin.last P.depth = 0 := Fin.ext (by simp [hd0])
      rw [hlast]
      intro h
      exact P.pathPoly_zero ⟨0, h⟩
    let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin ℓ) F) :=
      Matrix.diagonal fun i : Fin r ↦ if i.val + 1 = r then (1 + 1 : MvPolynomial (Fin ℓ) F) else 1
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [A, Matrix.diagonal_apply_eq]
        split_ifs
        · exact isAffinePoly_add (isAffinePoly_C 1) (isAffinePoly_C 1)
        · exact isAffinePoly_C 1
      · simp [A, Matrix.diagonal_apply_ne _ hij, isAffinePoly_zero]
    · rw [Matrix.det_diagonal, hcomp]
      have hlast : (⟨r - 1, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [Finset.prod_eq_single ⟨r - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hr1]
      · intro b _ hb
        have hne : b.val + 1 ≠ r := by
          intro heq
          apply hb
          apply Fin.ext
          change b.val = r - 1
          omega
        simp [hne]
      · intro hnot; exact absurd hlast hnot
    · intro k hk
      have hsub : A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) = 1 := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.one_apply, A, Matrix.diagonal]
        by_cases hij : i = j
        · subst hij
          have hne : i.val + 1 ≠ r := by omega
          simp [hne]
        · have hne : Fin.castLE hk.le i ≠ Fin.castLE hk.le j :=
            fun h ↦ hij (Fin.castLE_injective _ h)
          simp [hij, hne]
      rw [hsub, Matrix.det_one]
  · -- Depth ≥ 1: P.numVertices ≥ 2. Build V × V matrix A₀ = (1 - N) + E_{V-1, 0}, pad top-left.
    have hd_pos : 0 < P.depth := Nat.pos_of_ne_zero hd0
    have hV2 : 2 ≤ P.numVertices := by
      have hne : (0 : Fin (P.depth + 1)) ≠ Fin.last P.depth := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      calc 2 = P.width 0 + P.width (Fin.last P.depth) := by rw [P.width_zero, P.width_last]
        _ = ∑ k ∈ ({0, Fin.last P.depth} : Finset (Fin (P.depth + 1))), P.width k := by
            rw [Finset.sum_pair hne]
        _ ≤ P.numVertices := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    set V := P.numVertices
    set m := V - 1 with hm_def
    have hVm : V = m + 1 := by omega
    have hm_pos : 0 < m := by omega
    let eV : Fin V ≃ Fin (m + 1) := finCongr hVm
    let flat := P.flatEquiv.trans eV
    -- Weighted adjacency matrix N on Fin (m + 1)
    let edgeOfPair (pa pb : Σ k : Fin (P.depth + 1), Fin (P.width k)) : MvPolynomial (Fin ℓ) F :=
      if hk : pa.1.val + 1 = pb.1.val then
        P.edgePoly ⟨pa.1.val, by omega⟩
          (pa.2.cast (by congr 1))
          (pb.2.cast (by congr 1; exact Fin.ext hk.symm))
      else 0
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin ℓ) F) :=
      Matrix.of fun a b ↦ edgeOfPair (flat.symm a) (flat.symm b)
    have hN_aff : ∀ a b, IsAffinePoly (N a b) := by
      intro a b
      simp only [N, Matrix.of_apply, edgeOfPair]
      split_ifs
      · exact P.isAffinePoly_edgePoly _ _ _
      · exact isAffinePoly_zero
    have hN_strict : ∀ a b : Fin (m + 1), b ≤ a → N a b = 0 := by
      intro a b hba
      simp only [N, Matrix.of_apply, edgeOfPair]
      split_ifs with hk
      · exfalso
        have hlt_layer : (flat.symm a).1 < (flat.symm b).1 := by
          simp only [Fin.lt_def]; omega
        have hlt_flat : (P.flatIdx (flat.symm a)).val < (P.flatIdx (flat.symm b)).val :=
          P.flatIdx_strictMono_layer hlt_layer
        have ha : (P.flatIdx (flat.symm a)).val = a.val := by
          have h := congrArg Fin.val (flat.apply_symm_apply a)
          simpa only [flat, Equiv.trans_apply, flatEquiv, Equiv.ofBijective_apply, eV,
            finCongr_apply, Fin.val_cast] using h
        have hb : (P.flatIdx (flat.symm b)).val = b.val := by
          have h := congrArg Fin.val (flat.apply_symm_apply b)
          simpa only [flat, Equiv.trans_apply, flatEquiv, Equiv.ofBijective_apply, eV,
            finCongr_apply, Fin.val_cast] using h
        have hab : a < b := by
          rw [Fin.lt_def, ← ha, ← hb]; exact hlt_flat
        exact not_lt_of_ge hba hab
      · rfl
    -- Source is at index 0, sink is at index Fin.last m
    let src : Σ k : Fin (P.depth + 1), Fin (P.width k) :=
      ⟨0, ⟨0, by rw [P.width_zero]; exact Nat.zero_lt_one⟩⟩
    let snk : Σ k : Fin (P.depth + 1), Fin (P.width k) :=
      ⟨Fin.last P.depth, ⟨0, by rw [P.width_last]; exact Nat.zero_lt_one⟩⟩
    have hsrc : flat src = 0 := by
      apply Fin.ext
      simp [flat, flatEquiv, flatIdx, src, vertexOffset_zero, eV]
    have hsnk : flat snk = Fin.last m := by
      apply Fin.ext
      have hlast_off : P.vertexOffset P.depth + 1 = V := by
        have := P.vertexOffset_succ (Fin.last P.depth)
        rw [Fin.val_last, P.vertexOffset_last_add, P.width_last] at this
        exact this.symm
      simp only [flat, Equiv.trans_apply, flatEquiv, Equiv.ofBijective_apply, flatIdx, snk,
        eV, finCongr_apply, Fin.val_cast, Fin.val_last]
      omega
    -- Path-sum vector q
    let q : Fin (m + 1) → MvPolynomial (Fin ℓ) F := fun b ↦
      let pb := flat.symm b
      P.pathPoly pb.1 pb.2
    have hq_snk : q (Fin.last m) = P.computePoly := by
      simp only [q, ← hsnk, snk, computePoly]
      rw [Equiv.symm_apply_apply]
    have hq_eq : q = Pi.single 0 1 + q ᵥ* N := by
      funext b
      obtain ⟨⟨kb, ub⟩, rfl⟩ := flat.surjective b
      simp only [Pi.add_apply, q]
      rw [Equiv.symm_apply_apply]
      induction kb using Fin.induction with
      | zero =>
        have hub0 : ub = ⟨0, by rw [P.width_zero]; exact Nat.zero_lt_one⟩ := by
          apply Fin.ext
          change ub.val = 0
          have hlt : ub.val < 1 := by simpa [P.width_zero] using ub.isLt
          omega
        have hfl0 : flat ⟨0, ub⟩ = 0 := by rw [hub0]; exact hsrc
        have hvm0 : (q ᵥ* N) (flat ⟨0, ub⟩) = 0 := by
          rw [Matrix.vecMul, dotProduct]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [hfl0, hN_strict a 0 (Fin.zero_le a), mul_zero]
        rw [hvm0, add_zero, hfl0, Pi.single_eq_same, pathPoly_zero]
      | succ k _ =>
        have hflne : flat ⟨k.succ, ub⟩ ≠ 0 := by
          rw [← hsrc]
          intro heq
          have hpair := flat.injective heq
          have hk0 : k.succ = 0 := congrArg Sigma.fst hpair
          exact Fin.succ_ne_zero k hk0
        rw [Pi.single_eq_of_ne hflne, zero_add, pathPoly_succ, Matrix.vecMul, dotProduct]
        rw [← Equiv.sum_comp flat]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single k.castSucc]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hN_uv : N (flat ⟨k.castSucc, u⟩) (flat ⟨k.succ, ub⟩) = P.edgePoly k u ub := by
            simp only [N, Matrix.of_apply, Equiv.symm_apply_apply]
            simp only [edgeOfPair]
            have hk : k.castSucc.val + 1 = k.succ.val := by simp
            rw [dite_eq_left hk]
            rfl
          rw [hN_uv, Equiv.symm_apply_apply]
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp only [N, Matrix.of_apply, Equiv.symm_apply_apply, edgeOfPair]
          have hne : k'.val + 1 ≠ k.succ.val := by
            intro h
            apply hk'
            apply Fin.ext
            simpa using h
          rw [dite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    -- Now form A₀ = (1 - N) + Matrix.single (Fin.last m) 0 1 on Fin (m + 1)
    let A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin ℓ) F) :=
      (1 - N) + Matrix.single (Fin.last m) 0 1
    have hA₀_aff : ∀ a b, IsAffinePoly (A₀ a b) := by
      intro a b
      refine isAffinePoly_add (isAffinePoly_sub ?_ (hN_aff a b)) ?_
      · by_cases hab : a = b
        · subst hab; simpa using isAffinePoly_one
        · simp [Matrix.one_apply_ne hab, isAffinePoly_zero]
      · by_cases h : Fin.last m = a ∧ (0 : Fin (m + 1)) = b
        · simp only [Matrix.single, Matrix.of_apply, h]
          exact isAffinePoly_one
        · simp only [Matrix.single, Matrix.of_apply, h]
          exact isAffinePoly_zero
    have hdet_one_sub_N : (1 - N).det = 1 := by
      rw [sub_eq_add_neg]
      exact Matrix.IsStrictUpperTriangular.det_one_add fun a b hab ↦ by
        simp [hN_strict a b (not_lt.1 hab)]
    have hA₀_det : A₀.det = 1 + P.computePoly := by
      have hlast_row : A₀ (Fin.last m) = (1 - N) (Fin.last m) + Pi.single 0 1 := by
        funext j
        simp only [A₀, Matrix.add_apply, Pi.add_apply, Matrix.single, Matrix.of_apply,
          Pi.single_apply, true_and]
        by_cases hj : j = 0 <;> simp [hj, eq_comm]
      have hupd : A₀ = (1 - N).updateRow (Fin.last m) ((1 - N) (Fin.last m) + Pi.single 0 1) := by
        apply Matrix.ext
        intro i j
        by_cases hi : i = Fin.last m
        · subst hi
          rw [Matrix.updateRow_self]
          exact congrFun hlast_row j
        · rw [Matrix.updateRow_ne hi]
          simp [A₀, Matrix.single, Ne.symm hi]
      rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hdet_one_sub_N]
      congr 1
      -- Second term: det ((1 - N).updateRow (Fin.last m) (Pi.single 0 1)) = P.computePoly
      rw [Matrix.det_succ_row _ (Fin.last m)]
      rw [Finset.sum_eq_single 0]
      · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, Fin.val_last, Fin.val_zero,
          add_zero, Fin.succAbove_last, Fin.succAbove_zero]
        have hsub :
            ((1 - N).updateRow (Fin.last m) (Pi.single 0 1)).submatrix Fin.castSucc Fin.succ =
            -((N - 1).submatrix Fin.castSucc Fin.succ) := by
          apply Matrix.ext
          intro i j
          simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.sub_apply,
            Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, neg_sub]
        rw [hsub, Matrix.det_neg, Fintype.card_fin]
        have hsign : (-1 : MvPolynomial (Fin ℓ) F) ^ m * ((-1 : MvPolynomial (Fin ℓ) F) ^ m *
            ((N - 1).submatrix Fin.castSucc Fin.succ).det) =
            ((N - 1).submatrix Fin.castSucc Fin.succ).det := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
        rw [hsign, ← Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul N hN_strict hq_eq,
          hq_snk]
      · intro j _ hj
        simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ 0) hnot
    have hA₀_lead : ∀ (k : ℕ) (hk : k < m + 1),
        (A₀.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 := by
      intro k hk
      have hsub : A₀.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) =
          1 + (-N.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)) := by
        ext i j
        have hi_ne : Fin.last m ≠ Fin.castLE hk.le i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castLE, Fin.val_last] at hv
          omega
        simp only [Matrix.submatrix_apply, A₀, Matrix.add_apply, Matrix.sub_apply,
          Matrix.single, Matrix.of_apply, hi_ne, false_and, ↓reduceIte, add_zero, Matrix.neg_apply]
        by_cases hij : i = j
        · subst hij; simp [sub_eq_add_neg]
        · have hne : Fin.castLE hk.le i ≠ Fin.castLE hk.le j :=
            fun h ↦ hij (Fin.castLE_injective _ h)
          simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
      rw [hsub]
      exact Matrix.IsStrictUpperTriangular.det_one_add fun i j hij ↦ by
        simp only [Matrix.neg_apply, Matrix.submatrix_apply, neg_eq_zero]
        exact hN_strict _ _ (by simp only [Fin.le_def, Fin.val_castLE]; exact not_lt.1 hij)
    -- Pad A₀ on the top-left by I_p where p = r - (m + 1)
    set p := r - (m + 1)
    have hpr : p + (m + 1) = r := by omega
    let eR : Fin p ⊕ Fin (m + 1) ≃ Fin r := finSumFinEquiv.trans (finCongr hpr)
    let A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin ℓ) F) :=
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) _) 0 0 A₀).submatrix eR.symm eR.symm
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i j
      simp only [A, Matrix.submatrix_apply]
      rcases eR.symm i with a | a <;> rcases eR.symm j with b | b
      · simp only [Matrix.fromBlocks_apply₁₁]
        by_cases hab : a = b
        · subst hab; simpa using isAffinePoly_one
        · simp [Matrix.one_apply_ne hab, isAffinePoly_zero]
      · simp [isAffinePoly_zero]
      · simp [isAffinePoly_zero]
      · exact hA₀_aff a b
    · rw [Matrix.det_submatrix_equiv_self eR.symm, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, one_mul, hA₀_det]
    · intro k hk
      by_cases hkp : k ≤ p
      · have hsub : A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) = 1 := by
          ext i j
          have hi : eR.symm (Fin.castLE hk.le i) = Sum.inl ⟨i.val, by omega⟩ := by
            apply eR.injective
            simp [eR, Fin.ext_iff]
          have hj : eR.symm (Fin.castLE hk.le j) = Sum.inl ⟨j.val, by omega⟩ := by
            apply eR.injective
            simp [eR, Fin.ext_iff]
          simp only [Matrix.submatrix_apply, A, hi, hj, Matrix.fromBlocks_apply₁₁,
            Matrix.one_apply, Fin.ext_iff]
        rw [hsub, Matrix.det_one]
      · push Not at hkp
        set k' := k - p
        have hk' : k' < m + 1 := by omega
        have hpk' : p + k' = k := by omega
        let eK : Fin p ⊕ Fin k' ≃ Fin k := finSumFinEquiv.trans (finCongr hpk')
        have hsub : (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).submatrix eK eK =
            Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) _) 0 0
              (A₀.submatrix (Fin.castLE hk'.le) (Fin.castLE hk'.le)) := by
          ext a b
          rcases a with a | a <;> rcases b with b | b
          · have ha : eR.symm (Fin.castLE hk.le (eK (Sum.inl a))) = Sum.inl a := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            have hb : eR.symm (Fin.castLE hk.le (eK (Sum.inl b))) = Sum.inl b := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            simp [A, ha, hb]
          · have ha : eR.symm (Fin.castLE hk.le (eK (Sum.inl a))) = Sum.inl a := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            have hb : eR.symm (Fin.castLE hk.le (eK (Sum.inr b))) =
                Sum.inr (Fin.castLE hk'.le b) := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            simp [A, ha, hb]
          · have ha : eR.symm (Fin.castLE hk.le (eK (Sum.inr a))) =
                Sum.inr (Fin.castLE hk'.le a) := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            have hb : eR.symm (Fin.castLE hk.le (eK (Sum.inl b))) = Sum.inl b := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            simp [A, ha, hb]
          · have ha : eR.symm (Fin.castLE hk.le (eK (Sum.inr a))) =
                Sum.inr (Fin.castLE hk'.le a) := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            have hb : eR.symm (Fin.castLE hk.le (eK (Sum.inr b))) =
                Sum.inr (Fin.castLE hk'.le b) := by
              apply eR.injective; simp [eR, eK, Fin.ext_iff]
            simp [A, ha, hb]
        rw [← Matrix.det_submatrix_equiv_self eK, hsub, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, one_mul, hA₀_lead k' hk']

end LayeredABP

end CslibFrontier.Computability.Circuit.Arithmetic
