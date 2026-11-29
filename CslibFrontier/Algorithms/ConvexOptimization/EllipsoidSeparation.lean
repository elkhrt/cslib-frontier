/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import Cslib.Algorithms.Lean.Query.Bounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

/-!
# Ellipsoid Volume Contraction and Equivalence of Separation and Linear Optimization

This module develops the geometric and algorithmic theory linking ellipsoid volume contraction,
deep-cut Loewner–John updates, polar duality for convex bodies, and polynomial-query reductions
between separation and linear optimization oracles.

Building on `Matrix.ellipsoid`, `Matrix.centralCutShape`, `Matrix.centralCutCenter`, and
`Cslib.Algorithms.Ellipsoid`, we establish:

1. **Well-bounded convex bodies and Euclidean geometry**: closed Euclidean balls, ball expansions
   and interiors, compactness and attainment of linear optima, and an inner-ball guarantee for
   level-set slices `K ∩ {x | c ⬝ᵥ x ≥ γ}`.
2. **Deep-cut Loewner–John ellipsoid updates and optimality**: for any depth `α ∈ (-1 / n, 1)`,
   the updated ellipsoid `E(deepCutShape A a α, deepCutCenter A c a α)` contains the cap
   `E(A, c) ∩ {x | a ⬝ᵥ (x - c) ≤ -α √(aᵀ A a)}`, has positive definite shape, exact determinant
   `((n² / (n² - 1)) (1 - α²)) ^ (n - 1) · (n (1 - α) / (n + 1))² · det A`, volume shrinking by
   strictly less than `exp (-1 / (2 (n + 1)))` for all `α ∈ [0, 1)`, and attains the minimum
   determinant and volume among all ellipsoids containing that cap.
3. **Polar body duality and the bipolar theorem**: for a closed convex set `K` containing `0`, the
   one-sided polar `K° = {y | ∀ x ∈ K, y ⬝ᵥ x ≤ 1}` satisfies `(K°)° = K` and inverts ball
   sandwiches `B(0, r) ⊆ K ⊆ B(0, R)` to `B(0, R⁻¹) ⊆ K° ⊆ B(0, r⁻¹)`.
4. **Separation and linear optimization oracle equivalence**: query-complexity programs in `FreeM`
   reducing weak linear optimization to weak separation via binary search with the ellipsoid method,
   and reducing weak separation to weak linear optimization via polar duality, together with
   rational-oracle bridges and concrete non-vacuity instances on the unit hypercube.

## Main definitions

* `Cslib.Algorithms.ConvexOptimization.closedEuclidBall`, `ballExpansion`, `ballInterior`,
  `ratCastVec`: Euclidean balls, metric neighborhoods, and rational vector embeddings in `ι → ℝ`.
* `Cslib.Algorithms.ConvexOptimization.IsWellBoundedConvexBody`,
  `IsWellBoundedRationalConvexBody`: closed convex bodies sandwiched between concentric balls.
* `Cslib.Algorithms.ConvexOptimization.deepCutCenter`, `deepCutShape`: Loewner–John deep-cut
  ellipsoid update formulas extending `Matrix.centralCutCenter` and `Matrix.centralCutShape`.
* `Cslib.Algorithms.ConvexOptimization.polarBody`: one-sided convex polar
  `{y | ∀ x ∈ K, y ⬝ᵥ x ≤ 1}`.
* `Cslib.Algorithms.ConvexOptimization.IsPromiseSeparationOracle`, `IsWeakSeparationOracle`,
  `IsWeakOptimizationOracle`, `IsStrongOptimizationOracle`, `IsRationalWeakSeparationOracle`,
  `IsRationalWeakOptimizationOracle`: separation and linear optimization oracle contracts.
* `Cslib.Algorithms.ConvexOptimization.SepQuery`, `OptQuery`, `RationalSepQuery`,
  `RationalOptQuery`: `FreeM` query signatures for structural query-complexity bounds.
* `Cslib.Algorithms.ConvexOptimization.optProgramOfSep`, `sepProgramOfOpt`,
  `rationalOptProgramOfRationalSep`, `rationalSepProgramOfRationalOpt`: explicit `FreeM`
  reductions equating separation and linear optimization complexity.
* `Cslib.Algorithms.ConvexOptimization.unitCube`, `l1UnitBall`, `unitCubeRationalSep`,
  `unitCubeRationalOpt`: concrete bounded rational convex bodies and computable oracles.

## Main results

* `Cslib.Algorithms.ConvexOptimization.posDef_deepCutShape`,
  `ellipsoid_inter_deepHalfspace_subset`, `det_deepCutShape`, `volume_ellipsoid_deepCut_lt`:
  positive definiteness, cap containment, exact determinant, and volume contraction
  `< exp (-1 / (2 (n + 1)))`.
* `Cslib.Algorithms.ConvexOptimization.det_le_prod_diag_of_posDef`,
  `det_deepCutShape_le_of_subset`, `volume_ellipsoid_deepCut_le_of_subset`,
  `volume_ellipsoid_centralCut_le_of_subset`: Hadamard's inequality and Loewner–John
  minimum-volume optimality of deep-cut and central-cut ellipsoids.
* `Cslib.Algorithms.ConvexOptimization.polarBody_closedEuclidBall`,
  `IsWellBoundedConvexBody.polarBody`, `polarBody_polarBody`: polar ball-sandwich inversion and
  the bipolar theorem `(K°)° = K`.
* `Cslib.Algorithms.ConvexOptimization.isWeakOptimizationOracle_optOfSep`,
  `countQueries_optProgramOfSep_le`, `mem_optOfStrongSep`: correctness and query-complexity bound
  for reducing weak linear optimization to separation via binary search and the ellipsoid method.
* `Cslib.Algorithms.ConvexOptimization.isWeakSeparationOracle_sepOfOpt`,
  `countQueries_sepProgramOfOpt_le`: correctness and query-complexity bound for reducing weak
  separation to linear optimization via polar duality.
* `Cslib.Algorithms.ConvexOptimization.equivalence_rationalWeakSeparation_rationalWeakOptimization`:
  two-way polynomial-query equivalence of rational weak separation and linear optimization for
  well-bounded rational convex bodies.
* `Cslib.Algorithms.ConvexOptimization.witness_unitCube_fin2_optFromSep`,
  `witness_unitCube_fin2_sepFromOpt`, `witness_deepCut_loewnerJohn_fin2`: non-vacuity witnesses.
-/

public section

namespace Cslib.Algorithms.ConvexOptimization

open Matrix MeasureTheory

/-! ### : Euclidean Balls, Neighborhoods, and Well-Bounded Convex Bodies -/

/-- Coordinatewise cast of a rational vector `ι → ℚ` to a real vector `ι → ℝ`. -/
@[expose] def ratCastVec {ι : Type*} (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)

theorem ratCastVec_injective {ι : Type*} : Function.Injective (ratCastVec (ι := ι)) := by
  intro p q h
  funext i
  exact Rat.cast_injective (congrFun h i)

@[simp] theorem ratCastVec_zero {ι : Type*} : ratCastVec (0 : ι → ℚ) = 0 := by
  funext i
  simp [ratCastVec]

@[simp] theorem ratCastVec_sub {ι : Type*} (p q : ι → ℚ) :
    ratCastVec (p - q) = ratCastVec p - ratCastVec q := by
  funext i
  simp [ratCastVec]

@[simp] theorem ratCastVec_add {ι : Type*} (p q : ι → ℚ) :
    ratCastVec (p + q) = ratCastVec p + ratCastVec q := by
  funext i
  simp [ratCastVec]

section EuclideanGeometry

variable {ι : Type*} [Fintype ι]

/-- The closed Euclidean ball `{x | (x - c) ⬝ᵥ (x - c) ≤ r ^ 2}` of radius `r` centered at `c`
in `ι → ℝ`. -/
@[expose] def closedEuclidBall (c : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {x | (x - c) ⬝ᵥ (x - c) ≤ r ^ 2}

/-- The closed Euclidean `ε`-expansion of `K`: points at Euclidean distance at most `ε` from
some point of `K`. -/
@[expose] def ballExpansion (K : Set (ι → ℝ)) (ε : ℝ) : Set (ι → ℝ) :=
  {y | ∃ x ∈ K, (x - y) ⬝ᵥ (x - y) ≤ ε ^ 2}

/-- The Euclidean `ε`-interior of `K`: points whose closed Euclidean ball of radius `ε` lies
inside `K`. -/
@[expose] def ballInterior (K : Set (ι → ℝ)) (ε : ℝ) : Set (ι → ℝ) :=
  {x | closedEuclidBall x ε ⊆ K}

@[simp] theorem ratCastVec_dotProduct (p q : ι → ℚ) :
    ratCastVec p ⬝ᵥ ratCastVec q = ((p ⬝ᵥ q : ℚ) : ℝ) := by
  simp [ratCastVec, dotProduct]

theorem dotProduct_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

theorem dotProduct_self_eq_zero {v : ι → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  have h : star v = v := by funext i; exact star_trivial (v i)
  simpa only [h] using (dotProduct_star_self_eq_zero (v := v))

theorem dotProduct_self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

theorem sq_dotProduct_le (u v : ι → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  classical
  have h := (Matrix.PosDef.one (n := ι) (R := ℝ)).star_dotProduct_mulVec_mul_le u v
  simpa only [star_trivial, one_mulVec, sq] using h

theorem abs_dotProduct_le_sqrt_mul_sqrt (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt (sq_dotProduct_le u v)

theorem dotProduct_le_sqrt_mul_sqrt (u v : ι → ℝ) :
    u ⬝ᵥ v ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) :=
  (le_abs_self _).trans (abs_dotProduct_le_sqrt_mul_sqrt u v)

theorem sqrt_dotProduct_add_le (u v : ι → ℝ) :
    √((u + v) ⬝ᵥ (u + v)) ≤ √(u ⬝ᵥ u) + √(v ⬝ᵥ v) := by
  have hu : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg u
  have hv : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
  rw [Real.sqrt_le_left (by positivity)]
  have hcs := dotProduct_le_sqrt_mul_sqrt u v
  have hexp : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u]
    ring
  have hsq : (√(u ⬝ᵥ u) + √(v ⬝ᵥ v)) ^ 2 =
      u ⬝ᵥ u + 2 * (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) + v ⬝ᵥ v := by
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    ring
  linarith

theorem sqrt_dotProduct_sub_le (u v w : ι → ℝ) :
    √((u - w) ⬝ᵥ (u - w)) ≤ √((u - v) ⬝ᵥ (u - v)) + √((v - w) ⬝ᵥ (v - w)) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact sqrt_dotProduct_add_le (u - v) (v - w)

theorem sqrt_dotProduct_smul (t : ℝ) (v : ι → ℝ) :
    √((t • v) ⬝ᵥ (t • v)) = |t| * √(v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem mem_closedEuclidBall {c x : ι → ℝ} {r : ℝ} :
    x ∈ closedEuclidBall c r ↔ (x - c) ⬝ᵥ (x - c) ≤ r ^ 2 := Iff.rfl

theorem center_mem_closedEuclidBall (c : ι → ℝ) (r : ℝ) : c ∈ closedEuclidBall c r := by
  simp only [mem_closedEuclidBall, sub_self, zero_dotProduct]
  exact sq_nonneg r

theorem closedEuclidBall_mono {c : ι → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    closedEuclidBall c r₁ ⊆ closedEuclidBall c r₂ := fun _ hx =>
  hx.trans (sq_le_sq' (by linarith) h)

theorem ellipsoid_sq_smul_one_eq_closedEuclidBall [DecidableEq ι] {r : ℝ} (hr : r ≠ 0)
    (c : ι → ℝ) :
    Matrix.ellipsoid ((r ^ 2) • (1 : Matrix ι ι ℝ)) c = closedEuclidBall c r :=
  Matrix.ellipsoid_sq_smul_one hr c

theorem convex_closedEuclidBall (c : ι → ℝ) (r : ℝ) : Convex ℝ (closedEuclidBall c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedEuclidBall] at hx hy ⊢
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have hc : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hc]
    rw [smul_sub, smul_sub]
    abel
  rw [hcomb]
  have h1 : √((a • (x - c) + b • (y - c)) ⬝ᵥ (a • (x - c) + b • (y - c))) ≤ |r| := by
    calc √((a • (x - c) + b • (y - c)) ⬝ᵥ (a • (x - c) + b • (y - c)))
        ≤ √((a • (x - c)) ⬝ᵥ (a • (x - c))) + √((b • (y - c)) ⬝ᵥ (b • (y - c))) :=
          sqrt_dotProduct_add_le _ _
      _ = a * √((x - c) ⬝ᵥ (x - c)) + b * √((y - c) ⬝ᵥ (y - c)) := by
          rw [sqrt_dotProduct_smul, sqrt_dotProduct_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |r| + b * |r| := by
          gcongr
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy
      _ = |r| := by rw [← add_mul, hab, one_mul]
  have hnn : 0 ≤ √((a • (x - c) + b • (y - c)) ⬝ᵥ (a • (x - c) + b • (y - c))) :=
    Real.sqrt_nonneg _
  have h2 := sq_le_sq' (by linarith) h1
  rwa [Real.sq_sqrt (dotProduct_self_nonneg _), sq_abs] at h2

theorem isClosed_closedEuclidBall (c : ι → ℝ) (r : ℝ) : IsClosed (closedEuclidBall c r) := by
  have hcont : Continuous (fun x : ι → ℝ => (x - c) ⬝ᵥ (x - c)) := by
    unfold dotProduct
    fun_prop
  exact isClosed_Iic.preimage hcont

theorem isCompact_closedEuclidBall (c : ι → ℝ) (r : ℝ) : IsCompact (closedEuclidBall c r) := by
  refine (isCompact_closedBall c |r|).of_isClosed_subset (isClosed_closedEuclidBall c r) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg r)]
  intro i
  rw [Real.dist_eq]
  have hi : (x i - c i) ^ 2 ≤ (x - c) ⬝ᵥ (x - c) := by
    have hle := Finset.single_le_sum (f := fun j => (x j - c j) * (x j - c j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa only [sq, dotProduct, Pi.sub_apply] using hle
  have hsq : |x i - c i| ^ 2 ≤ |r| ^ 2 := by
    rw [sq_abs, sq_abs]
    exact hi.trans hx
  exact le_of_sq_le_sq hsq (abs_nonneg r)

theorem subset_ballExpansion {K : Set (ι → ℝ)} {ε : ℝ} : K ⊆ ballExpansion K ε :=
  fun x hx => ⟨x, hx, by simp only [sub_self, zero_dotProduct]; exact sq_nonneg ε⟩

theorem ballExpansion_mono {K : Set (ι → ℝ)} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) :
    ballExpansion K ε₁ ⊆ ballExpansion K ε₂ := fun _ ⟨x, hx, hle⟩ =>
  ⟨x, hx, hle.trans (sq_le_sq' (by linarith) h)⟩

theorem ballInterior_subset {K : Set (ι → ℝ)} {ε : ℝ} : ballInterior K ε ⊆ K :=
  fun x hx => hx (center_mem_closedEuclidBall x ε)

/-- Every real vector in `ι → ℝ` admits a rational vector within any positive Euclidean distance. -/
theorem exists_ratCastVec_near (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ι → ℚ, (ratCastVec q - x) ⬝ᵥ (ratCastVec q - x) ≤ ε ^ 2 := by
  have hden : 0 < √((Fintype.card ι : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hcoord : ∀ i : ι, ∃ q : ℚ, |(q : ℝ) - x i| ≤ ε / √((Fintype.card ι : ℝ) + 1) := by
    intro i
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show x i - ε / √((Fintype.card ι : ℝ) + 1) < x i + ε / √((Fintype.card ι : ℝ) + 1) by
        linarith [div_pos hε hden])
    refine ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hcoord
  refine ⟨q, ?_⟩
  have hsum : (ratCastVec q - x) ⬝ᵥ (ratCastVec q - x) ≤
      (Fintype.card ι : ℝ) * (ε / √((Fintype.card ι : ℝ) + 1)) ^ 2 := by
    calc (ratCastVec q - x) ⬝ᵥ (ratCastVec q - x)
        = ∑ i : ι, ((q i : ℝ) - x i) ^ 2 := by
          simp only [dotProduct, Pi.sub_apply, ratCastVec, sq]
      _ ≤ ∑ _i : ι, (ε / √((Fintype.card ι : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg ((q i : ℝ) - x i), div_pos hε hden]) (hq i)
      _ = (Fintype.card ι : ℝ) * (ε / √((Fintype.card ι : ℝ) + 1)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine hsum.trans ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hpos]
  nlinarith [sq_nonneg ε]

/-- A closed convex body `K ⊆ (ι → ℝ)` sandwiched between concentric closed Euclidean balls
`closedEuclidBall a₀ r ⊆ K ⊆ closedEuclidBall a₀ R` with positive radii `r, R`. -/
structure IsWellBoundedConvexBody (K : Set (ι → ℝ)) (a₀ : ι → ℝ) (r R : ℝ) : Prop where
  /-- `K` is convex. -/
  convex : Convex ℝ K
  /-- `K` is closed. -/
  isClosed : IsClosed K
  /-- The inner radius `r` is positive. -/
  inner_pos : 0 < r
  /-- The outer radius `R` is positive. -/
  outer_pos : 0 < R
  /-- `K` contains the closed Euclidean ball of radius `r` around `a₀`. -/
  inner_subset : closedEuclidBall a₀ r ⊆ K
  /-- `K` is contained in the closed Euclidean ball of radius `R` around `a₀`. -/
  subset_outer : K ⊆ closedEuclidBall a₀ R

/-- A well-bounded convex body whose center and inner/outer radii are rational. -/
abbrev IsWellBoundedRationalConvexBody (K : Set (ι → ℝ)) (a₀ : ι → ℚ) (r R : ℚ) : Prop :=
  IsWellBoundedConvexBody K (ratCastVec a₀) (r : ℝ) (R : ℝ)

namespace IsWellBoundedConvexBody

variable {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}

theorem center_mem (hK : IsWellBoundedConvexBody K a₀ r R) : a₀ ∈ K :=
  hK.inner_subset (center_mem_closedEuclidBall a₀ r)

theorem nonempty (hK : IsWellBoundedConvexBody K a₀ r R) : K.Nonempty :=
  ⟨a₀, hK.center_mem⟩

theorem isCompact (hK : IsWellBoundedConvexBody K a₀ r R) : IsCompact K :=
  (isCompact_closedEuclidBall a₀ R).of_isClosed_subset hK.isClosed hK.subset_outer

theorem inner_le_outer [Nonempty ι] (hK : IsWellBoundedConvexBody K a₀ r R) : r ≤ R := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x : ι → ℝ := a₀ + r • Pi.single i₀ (1 : ℝ)
  have hdot : (x - a₀) ⬝ᵥ (x - a₀) = r ^ 2 := by
    have hsub : x - a₀ = r • Pi.single i₀ (1 : ℝ) := by simp [x]
    rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp [dotProduct, Pi.single_apply, sq]
  have hx : x ∈ closedEuclidBall a₀ r := by
    rw [mem_closedEuclidBall, hdot]
  have hxR := hK.subset_outer (hK.inner_subset hx)
  rw [mem_closedEuclidBall, hdot] at hxR
  exact le_of_sq_le_sq hxR hK.outer_pos.le

/-- Every linear functional attains its maximum on a well-bounded convex body. -/
theorem exists_isMaxOn_dotProduct (hK : IsWellBoundedConvexBody K a₀ r R) (c : ι → ℝ) :
    ∃ xstar ∈ K, ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ xstar := by
  have hcont : Continuous (fun x : ι → ℝ => c ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  obtain ⟨xstar, hxstar, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont.continuousOn
  exact ⟨xstar, hxstar, fun x hx => hmax hx⟩

/-- Translating a well-bounded convex body by `-a₀` centers its ball sandwich at the origin. -/
theorem translate_zero (hK : IsWellBoundedConvexBody K a₀ r R) :
    IsWellBoundedConvexBody ((fun x => x - a₀) '' K) 0 r R where
  convex := by
    intro u ⟨x, hx, hux⟩ v ⟨y, hy, hvy⟩ s t hs ht hst
    refine ⟨s • x + t • y, hK.convex hx hy hs ht hst, ?_⟩
    subst hux; subst hvy
    have ha : a₀ = s • a₀ + t • a₀ := by rw [← add_smul, hst, one_smul]
    conv_lhs => rw [ha]
    rw [smul_sub, smul_sub]
    abel_nf
  isClosed := by
    have heq : (fun x => x - a₀) '' K = (fun y => y + a₀) ⁻¹' K := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [Set.mem_preimage, sub_add_cancel] using hx
      · intro hy
        exact ⟨y + a₀, hy, add_sub_cancel_right y a₀⟩
    rw [heq]
    exact hK.isClosed.preimage (continuous_id.add continuous_const)
  inner_pos := hK.inner_pos
  outer_pos := hK.outer_pos
  inner_subset := by
    intro y hy
    refine ⟨y + a₀, hK.inner_subset ?_, add_sub_cancel_right y a₀⟩
    simpa only [mem_closedEuclidBall, add_sub_cancel_right, sub_zero] using hy
  subset_outer := by
    rintro y ⟨x, hx, rfl⟩
    have := hK.subset_outer hx
    simpa only [mem_closedEuclidBall, sub_zero] using this

/-- **Level-set inner-ball lemma**: if `xstar ∈ K` achieves `M = c ⬝ᵥ xstar` with `c ≠ 0` and
`γ ≤ M - δ` (`δ > 0`), then for `lam = min (1 / 2) (δ / (2 * R * √(c ⬝ᵥ c)))` and
`p = lam • a₀ + (1 - lam) • xstar`, the closed Euclidean ball of radius `lam * r / 4` around `p`
lies inside both the `(lam * r / 4)`-interior of `K` and the halfspace `{x | γ ≤ c ⬝ᵥ x}`. -/
theorem ball_subset_interior_inter_halfspace [Nonempty ι]
    (hK : IsWellBoundedConvexBody K a₀ r R) {c xstar : ι → ℝ} (hc : c ≠ 0) (hxstar : xstar ∈ K)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : γ ≤ c ⬝ᵥ xstar - δ) :
    let normc := √(c ⬝ᵥ c)
    let lam := min (1 / 2 : ℝ) (δ / (2 * R * normc))
    let p := lam • a₀ + (1 - lam) • xstar
    closedEuclidBall p (lam * r / 4) ⊆ ballInterior K (lam * r / 4) ∩ {x | γ ≤ c ⬝ᵥ x} := by
  intro normc lam p
  have hr_pos : 0 < r := hK.inner_pos
  have hR_pos : 0 < R := hK.outer_pos
  have hnormc : 0 < normc := Real.sqrt_pos.mpr (dotProduct_self_pos hc)
  have hrR : r ≤ R := hK.inner_le_outer
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_le_ratio : lam ≤ δ / (2 * R * normc) := min_le_right _ _
  have h1lam : 0 ≤ 1 - lam := by linarith
  -- First, `closedEuclidBall p (lam * r) ⊆ K` by convexity from `closedEuclidBall a₀ r ⊆ K`.
  have hballK : closedEuclidBall p (lam * r) ⊆ K := by
    intro v hv
    rw [mem_closedEuclidBall] at hv
    let w : ι → ℝ := a₀ + lam⁻¹ • (v - p)
    have hw : w ∈ closedEuclidBall a₀ r := by
      rw [mem_closedEuclidBall]
      have hsub : w - a₀ = lam⁻¹ • (v - p) := by simp [w]
      rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
      calc (lam⁻¹) ^ 2 * ((v - p) ⬝ᵥ (v - p))
          ≤ (lam⁻¹) ^ 2 * (lam * r) ^ 2 :=
            mul_le_mul_of_nonneg_left hv (sq_nonneg _)
        _ = r ^ 2 := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow, one_mul]
    have hv_eq : v = lam • w + (1 - lam) • xstar := by
      funext i
      simp only [w, p, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hv_eq]
    exact hK.convex (hK.inner_subset hw) hxstar hlam_pos.le h1lam (by ring)
  intro u hu
  rw [mem_closedEuclidBall] at hu
  have hu_norm : √((u - p) ⬝ᵥ (u - p)) ≤ lam * r / 4 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lam * r / 4)]
    exact Real.sqrt_le_sqrt hu
  refine ⟨?_, ?_⟩
  · -- `closedEuclidBall u (lam * r / 4) ⊆ K`
    intro v hv
    rw [mem_closedEuclidBall] at hv
    have hv_norm : √((v - u) ⬝ᵥ (v - u)) ≤ lam * r / 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ lam * r / 4)]
      exact Real.sqrt_le_sqrt hv
    refine hballK ?_
    rw [mem_closedEuclidBall]
    have htri : √((v - p) ⬝ᵥ (v - p)) ≤ lam * r := by
      calc √((v - p) ⬝ᵥ (v - p))
          ≤ √((v - u) ⬝ᵥ (v - u)) + √((u - p) ⬝ᵥ (u - p)) := sqrt_dotProduct_sub_le v u p
        _ ≤ lam * r / 4 + lam * r / 4 := add_le_add hv_norm hu_norm
        _ ≤ lam * r := by linarith [mul_pos hlam_pos hr_pos]
    have hvp_nn : 0 ≤ √((v - p) ⬝ᵥ (v - p)) := Real.sqrt_nonneg _
    have hlr_pos : 0 < lam * r := mul_pos hlam_pos hr_pos
    have hsq := sq_le_sq' (by linarith) htri
    rwa [Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq
  · -- `γ ≤ c ⬝ᵥ u`
    rw [Set.mem_ofPred_eq]
    have hdiff_star : c ⬝ᵥ xstar - c ⬝ᵥ a₀ ≤ R * normc := by
      have hxR := hK.subset_outer hxstar
      rw [mem_closedEuclidBall] at hxR
      have hsqrt : √((xstar - a₀) ⬝ᵥ (xstar - a₀)) ≤ R := by
        rw [← Real.sqrt_sq hK.outer_pos.le]
        exact Real.sqrt_le_sqrt hxR
      calc c ⬝ᵥ xstar - c ⬝ᵥ a₀ = c ⬝ᵥ (xstar - a₀) := by rw [dotProduct_sub]
        _ ≤ normc * √((xstar - a₀) ⬝ᵥ (xstar - a₀)) := dotProduct_le_sqrt_mul_sqrt c (xstar - a₀)
        _ ≤ normc * R := mul_le_mul_of_nonneg_left hsqrt hnormc.le
        _ = R * normc := mul_comm _ _
    have hcu : c ⬝ᵥ (p - u) ≤ (lam * r / 4) * normc := by
      have hpu : (p - u) ⬝ᵥ (p - u) = (u - p) ⬝ᵥ (u - p) := by
        rw [show p - u = -(u - p) by abel, neg_dotProduct, dotProduct_neg, neg_neg]
      calc c ⬝ᵥ (p - u) ≤ normc * √((p - u) ⬝ᵥ (p - u)) := dotProduct_le_sqrt_mul_sqrt c (p - u)
        _ = normc * √((u - p) ⬝ᵥ (u - p)) := by rw [hpu]
        _ ≤ normc * (lam * r / 4) := mul_le_mul_of_nonneg_left hu_norm hnormc.le
        _ = (lam * r / 4) * normc := mul_comm _ _
    have hcp : c ⬝ᵥ p = c ⬝ᵥ xstar - lam * (c ⬝ᵥ xstar - c ⬝ᵥ a₀) := by
      simp only [p, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have hlam_bound : lam * (R * normc) ≤ δ / 2 := by
      calc lam * (R * normc) ≤ (δ / (2 * R * normc)) * (R * normc) :=
            mul_le_mul_of_nonneg_right hlam_le_ratio (by positivity)
        _ = δ / 2 := by field_simp
    have hr_bound : (lam * r / 4) * normc ≤ δ / 8 := by
      have : (lam * r / 4) * normc ≤ (lam * R / 4) * normc := by gcongr
      linarith
    have h1 : lam * (c ⬝ᵥ xstar - c ⬝ᵥ a₀) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left hdiff_star hlam_pos.le).trans hlam_bound
    have h2 : c ⬝ᵥ u = c ⬝ᵥ p - c ⬝ᵥ (p - u) := by
      rw [dotProduct_sub]; ring
    linarith

end IsWellBoundedConvexBody

end EuclideanGeometry

/-! ### : Deep-Cut Loewner–John Ellipsoid Updates and Minimum-Volume Optimality -/

section DeepCutEllipsoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The center `c - ((1 + n · α) / (n + 1)) • b` of the Loewner–John ellipsoid after a deep cut
of `E(A, c)` with normal `a` and depth parameter `α ∈ (-1 / n, 1)`, keeping the cap
`E(A, c) ∩ {x | a ⬝ᵥ (x - c) ≤ -α √(aᵀ A a)}`. Here `n = card ι` and `b = Matrix.centralCutDir A a`.
Setting `α = 0` recovers `Matrix.centralCutCenter A c a`. -/
@[expose] noncomputable def deepCutCenter (A : Matrix ι ι ℝ) (c a : ι → ℝ) (α : ℝ) : ι → ℝ :=
  c - ((1 + (Fintype.card ι : ℝ) * α) / ((Fintype.card ι : ℝ) + 1)) • Matrix.centralCutDir A a

/-- The shape matrix of the Loewner–John ellipsoid after a deep cut of `E(A, c)` with normal `a`
and depth parameter `α ∈ (-1 / n, 1)`:
`((n² / (n² - 1)) · (1 - α²)) • (A - b bᵀ) + (n (1 - α) / (n + 1))² • (b bᵀ)`.
For `n ≥ 2` this equals `(n² / (n² - 1)) (1 - α²) · (A - (2 (1 + n α) / ((n + 1)(1 + α))) · b bᵀ)`,
for `n = 1` it is `((1 - α) / 2)² • A`, and for `α = 0` it equals `Matrix.centralCutShape A a`. -/
noncomputable def deepCutShape (A : Matrix ι ι ℝ) (a : ι → ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) •
      (A - vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a)) +
    ((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2 •
      vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a)

omit [DecidableEq ι] in
theorem deepCutCenter_zero (A : Matrix ι ι ℝ) (c a : ι → ℝ) :
    deepCutCenter A c a 0 = Matrix.centralCutCenter A c a := by
  simp only [deepCutCenter, Matrix.centralCutCenter, mul_zero, add_zero, one_div]

omit [DecidableEq ι] in
/-- For `n ≥ 2`, `deepCutShape` equals the standard rank-one update formula
`((n² / (n² - 1)) · (1 - α²)) • (A - (2 (1 + n α) / ((n + 1)(1 + α))) • b bᵀ)`. -/
theorem deepCutShape_of_two_le_card (A : Matrix ι ι ℝ) (a : ι → ℝ) {α : ℝ} (hα : α ≠ -1)
    (h : 2 ≤ Fintype.card ι) :
    deepCutShape A a α =
      ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) •
        (A - (2 * (1 + (Fintype.card ι : ℝ) * α) /
            (((Fintype.card ι : ℝ) + 1) * (1 + α))) •
          vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a)) := by
  have hnn : (Fintype.card ι : ℝ) ^ 2 - 1 ≠ 0 :=
    ne_of_gt (sub_pos.2 (one_lt_pow₀ (by cast_linarith only [h]) two_ne_zero))
  have hn1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  have h1α : 1 + α ≠ 0 := fun h0 => hα (by linarith)
  simp only [deepCutShape]
  match_scalars <;> field_simp; ring

section DeepCutProperties

variable {A : Matrix ι ι ℝ} {a : ι → ℝ} {α : ℝ}

omit [DecidableEq ι] in
private lemma card_pos_of_ne_zero' (ha : a ≠ 0) : 0 < Fintype.card ι :=
  Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))

private noncomputable def cutDual' (A : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ • a

omit [DecidableEq ι] in
private lemma mulVec_cutDual' : A *ᵥ cutDual' A a = Matrix.centralCutDir A a := by
  simp [cutDual', Matrix.centralCutDir, mulVec_smul]

private lemma inv_mulVec_centralCutDir' (hA : A.PosDef) :
    A⁻¹ *ᵥ Matrix.centralCutDir A a = cutDual' A a := by
  rw [← mulVec_cutDual', mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]

omit [DecidableEq ι] in
private lemma centralCutDir_dotProduct_cutDual' (hA : A.PosDef) (ha : a ≠ 0) :
    Matrix.centralCutDir A a ⬝ᵥ cutDual' A a = 1 := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  simp only [cutDual', Matrix.centralCutDir, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ a) a, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le,
    inv_mul_cancel₀ hs.ne']

private lemma vecMulVec_centralCutDir_mul_inv' (hA : A.PosDef) :
    vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) * A⁻¹ =
      vecMulVec (Matrix.centralCutDir A a) (cutDual' A a) := by
  rw [vecMulVec_mul, ← mulVec_transpose, hA.inv.isHermitian.isSymm.eq,
    inv_mulVec_centralCutDir' hA]

private lemma vecMulVec_eq_one_of_card_eq_one' (h : Fintype.card ι = 1) {u v : ι → ℝ}
    (huv : u ⬝ᵥ v = 1) : vecMulVec u v = 1 := by
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simpa [vecMulVec_apply, dotProduct] using huv

omit [DecidableEq ι] in
/-- In dimension one, the deep-cut shape scales `A` by `((1 - α) / 2)²`. -/
theorem deepCutShape_of_card_eq_one (hA : A.PosDef) (ha : a ≠ 0) (h : Fintype.card ι = 1)
    (α : ℝ) :
    deepCutShape A a α = ((1 - α) / 2) ^ 2 • A := by
  classical
  have hB : vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) = A := by
    have h1 : vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) * A⁻¹ * A = A := by
      rw [vecMulVec_centralCutDir_mul_inv' hA,
        vecMulVec_eq_one_of_card_eq_one' h (centralCutDir_dotProduct_cutDual' hA ha),
        Matrix.one_mul]
    rwa [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.mul_one] at h1
  simp only [deepCutShape, hB, h, sub_self, smul_zero, zero_add]
  congr 1
  norm_num

omit [DecidableEq ι] in
/-- Setting `α = 0` in `deepCutShape` recovers `Matrix.centralCutShape`. -/
theorem deepCutShape_zero (hA : A.PosDef) (ha : a ≠ 0) :
    deepCutShape A a 0 = Matrix.centralCutShape A a := by
  have hk : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt (card_pos_of_ne_zero' ha)
  rcases eq_or_lt_of_le hk with h1 | h2
  · rw [deepCutShape_of_card_eq_one hA ha h1.symm 0,
      Matrix.centralCutShape_of_card_eq_one hA ha h1.symm]
    norm_num
  · rw [deepCutShape_of_two_le_card A a (by norm_num) h2,
      Matrix.centralCutShape_of_two_le_card A a h2]
    norm_num

/-- The explicit inverse of `deepCutShape A a α`. -/
private noncomputable def deepCutInv (A : Matrix ι ι ℝ) (a : ι → ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) • A⁻¹ +
    (2 * ((Fintype.card ι : ℝ) + 1) * (1 + (Fintype.card ι : ℝ) * α) /
        ((Fintype.card ι : ℝ) ^ 2 * (1 - α) ^ 2 * (1 + α))) •
      vecMulVec (cutDual' A a) (cutDual' A a)

private lemma deepCutShape_mul_deepCutInv (hA : A.PosDef) (ha : a ≠ 0)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    deepCutShape A a α * deepCutInv A a α = 1 := by
  have hn_pos : 0 < Fintype.card ι := card_pos_of_ne_zero' ha
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn_pos
  have hba := centralCutDir_dotProduct_cutDual' hA ha
  have hAA : A * A⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hBA := vecMulVec_centralCutDir_mul_inv' (a := a) hA
  have hAW : A * vecMulVec (cutDual' A a) (cutDual' A a) =
      vecMulVec (Matrix.centralCutDir A a) (cutDual' A a) := by
    rw [mul_vecMulVec, mulVec_cutDual']
  have hBW : vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) *
      vecMulVec (cutDual' A a) (cutDual' A a) =
      vecMulVec (Matrix.centralCutDir A a) (cutDual' A a) := by
    rw [vecMulVec_mul_vecMulVec, hba, one_smul]
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : 0 < n := by linarith
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have : -(1 : ℝ) ≤ -1 / n := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1 hn0.le
    linarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  set δ := n ^ 2 / (n ^ 2 - 1) * (1 - α ^ 2)
  set β := (n * (1 - α) / (n + 1)) ^ 2
  set γ₁ := (n ^ 2 - 1) / (n ^ 2 * (1 - α ^ 2))
  set γ₂ := 2 * (n + 1) * (1 + n * α) / (n ^ 2 * (1 - α) ^ 2 * (1 + α))
  have key : deepCutShape A a α * deepCutInv A a α =
      (δ * γ₁) • (1 : Matrix ι ι ℝ) +
        (β * γ₁ + β * γ₂ - δ * γ₁) • vecMulVec (Matrix.centralCutDir A a) (cutDual' A a) := by
    simp only [deepCutShape, deepCutInv, ← hn_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_mul, hAA, hBA, hAW, hBW]
    module
  have hβ : β * γ₁ + β * γ₂ = 1 := by
    simp only [β, γ₁, γ₂]
    have h1mα2_eq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [h1mα2_eq]
    field_simp
    ring
  rw [key, hβ]
  rcases hn1.eq_or_lt with h1 | h2
  · rw [vecMulVec_eq_one_of_card_eq_one' (by rw [hn_def] at h1; exact_mod_cast h1.symm) hba]
    simp only [δ, γ₁, ← h1]
    norm_num
  · have hnn : n ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.2 (one_lt_pow₀ h2 two_ne_zero))
    have hδγ : δ * γ₁ = 1 := by
      simp only [δ, γ₁]
      field_simp
    rw [hδγ]
    simp

/-- The inverse of `deepCutShape A a α` for `-1 / n < α < 1`. -/
theorem inv_deepCutShape (hA : A.PosDef) (ha : a ≠ 0)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    (deepCutShape A a α)⁻¹ =
      (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) • A⁻¹ +
        (2 * ((Fintype.card ι : ℝ) + 1) * (1 + (Fintype.card ι : ℝ) * α) /
            ((Fintype.card ι : ℝ) ^ 2 * (1 - α) ^ 2 * (1 + α) * (a ⬝ᵥ (A *ᵥ a)))) •
          vecMulVec a a := by
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hW : vecMulVec (cutDual' A a) (cutDual' A a) = (a ⬝ᵥ (A *ᵥ a))⁻¹ • vecMulVec a a := by
    rw [cutDual', smul_vecMulVec, vecMulVec_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt hs.le]
  rw [inv_eq_right_inv (deepCutShape_mul_deepCutInv hA ha hα_lo hα_hi), deepCutInv, hW, smul_smul]
  congr 1; congr 1
  field_simp

private lemma posSemidef_deepCutInv (hA : A.PosDef) (ha : a ≠ 0)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    (deepCutInv A a α).PosSemidef := by
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (card_pos_of_ne_zero' ha)
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have : -(1 : ℝ) ≤ -1 / (Fintype.card ι : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1 hn0.le
    linarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  have h1pnα : 0 < 1 + (Fintype.card ι : ℝ) * α := by
    rw [div_lt_iff₀ hn0] at hα_lo
    linarith
  refine PosSemidef.add (hA.inv.posSemidef.smul
    (div_nonneg (sub_nonneg.2 (one_le_pow₀ hn1)) (mul_nonneg (sq_nonneg _) h1mα2.le)))
    (PosSemidef.smul ?_ (by positivity))
  simpa using posSemidef_vecMulVec_self_star (cutDual' A a)

omit [DecidableEq ι] in
/-- The deep-cut shape matrix is positive definite for every `-1 / n < α < 1`. -/
theorem posDef_deepCutShape (hA : A.PosDef) (ha : a ≠ 0)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    (deepCutShape A a α).PosDef := by
  classical
  have hunit : IsUnit (deepCutInv A a α) :=
    (isUnit_iff_isUnit_det _).mpr
      (isUnit_det_of_left_inverse (deepCutShape_mul_deepCutInv hA ha hα_lo hα_hi))
  have := ((posSemidef_deepCutInv hA ha hα_lo hα_hi).posDef_iff_isUnit.mpr hunit).inv
  rwa [inv_eq_left_inv (deepCutShape_mul_deepCutInv hA ha hα_lo hα_hi)] at this

/-- **Deep-cut half-ellipsoid containment**: for `-1 / n < α < 1`, the updated ellipsoid
`E(deepCutShape A a α, deepCutCenter A c a α)` contains the cap
`E(A, c) ∩ {x | a ⬝ᵥ (x - c) ≤ -α √(aᵀ A a)}`. -/
theorem ellipsoid_inter_deepHalfspace_subset (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    Matrix.ellipsoid A c ∩ {x | a ⬝ᵥ (x - c) ≤ -α * √(a ⬝ᵥ (A *ᵥ a))} ⊆
      Matrix.ellipsoid (deepCutShape A a α) (deepCutCenter A c a α) := by
  rintro x ⟨hxE, hxH⟩
  rw [Set.mem_ofPred_eq] at hxH
  rw [Matrix.mem_ellipsoid] at hxE ⊢
  rw [inv_eq_right_inv (deepCutShape_mul_deepCutInv hA ha hα_lo hα_hi)]
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_pos_of_ne_zero' ha
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : 0 < n := by linarith
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have : -(1 : ℝ) ≤ -1 / n := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1 hn0.le
    linarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  have h1pnα : 0 < 1 + n * α := by
    rw [div_lt_iff₀ hn0] at hα_lo
    linarith
  set y := x - c with hy
  set b := Matrix.centralCutDir A a with hb
  set a' := cutDual' A a with ha'
  set τ := (1 + n * α) / (n + 1)
  have hz : x - deepCutCenter A c a α = y + τ • b := by
    simp only [deepCutCenter, hy, hb, τ, ← hn_def]
    abel
  rw [hz]
  have hba : b ⬝ᵥ a' = 1 := centralCutDir_dotProduct_cutDual' hA ha
  have hab : a' ⬝ᵥ b = 1 := by rw [dotProduct_comm]; exact hba
  have hAb : A⁻¹ *ᵥ b = a' := inv_mulVec_centralCutDir' hA
  have hW (v : ι → ℝ) : vecMulVec a' a' *ᵥ v = (a' ⬝ᵥ v) • a' := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  set q := y ⬝ᵥ (A⁻¹ *ᵥ y) with hq
  set t := a' ⬝ᵥ y with ht
  have hyb : y ⬝ᵥ a' = t := dotProduct_comm _ _
  have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have ht_le : t ≤ -α := by
    rw [ht, ha', cutDual', smul_dotProduct, smul_eq_mul, hy]
    have hsqrt_pos : 0 < √(a ⬝ᵥ (A *ᵥ a)) := Real.sqrt_pos.mpr hs
    calc (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (a ⬝ᵥ (x - c))
        ≤ (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (-α * √(a ⬝ᵥ (A *ᵥ a))) :=
          mul_le_mul_of_nonneg_left hxH (inv_nonneg.mpr hsqrt_pos.le)
      _ = -α := by field_simp
  have htq : t ^ 2 ≤ q := by
    simpa only [star_trivial, hAb, hyb, hba, mul_one, ← sq] using
      hA.inv.star_dotProduct_mulVec_mul_le y b
  have hbAy : b ⬝ᵥ (A⁻¹ *ᵥ y) = t := by
    rw [hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm, hAb, hyb]
  simp only [deepCutInv, ← hn_def, ← ha', add_mulVec, smul_mulVec, hW, mulVec_add, mulVec_smul, hAb,
    dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, hba, hab, hyb, ← ht, ← hq,
    hbAy, smul_eq_mul]
  have hγ : 0 ≤ (n ^ 2 - 1) / (n ^ 2 * (1 - α ^ 2)) :=
    div_nonneg (sub_nonneg.2 (one_le_pow₀ hn1)) (mul_nonneg (sq_nonneg _) h1mα2.le)
  have hδ : 0 ≤ 2 * (n + 1) * (1 + n * α) / (n ^ 2 * (1 - α) ^ 2 * (1 + α)) := by positivity
  have ht1 : -1 ≤ t := (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 (htq.trans hxE))).1
  have h1mα2_eq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  calc _ = 1 + (n ^ 2 - 1) / (n ^ 2 * (1 - α ^ 2)) * (q - 1) +
            2 * (n + 1) * (1 + n * α) / (n ^ 2 * (1 - α) ^ 2 * (1 + α)) *
              ((t + 1) * (t + α)) := by
        simp only [τ]
        rw [h1mα2_eq]
        field_simp
        ring
    _ ≤ 1 := by
        have h1 := mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.2 hxE)
        have h2 := mul_nonpos_of_nonneg_of_nonpos hδ
          (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + 1 by linarith only [ht1])
            (show t + α ≤ 0 by linarith only [ht_le]))
        linarith only [h1, h2]

/-- **Exact determinant formula for a deep cut**:
`det (deepCutShape A a α) = ((n² / (n² - 1)) · (1 - α²)) ^ (n - 1) · (n (1 - α) / (n + 1))² · det A`
for every `n ≥ 1` and `-1 / n < α < 1`. -/
theorem det_deepCutShape (hA : A.PosDef) (ha : a ≠ 0)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1) :
    (deepCutShape A a α).det =
      ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) ^
          (Fintype.card ι - 1) *
        ((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2 * A.det := by
  have hba := centralCutDir_dotProduct_cutDual' hA ha
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨_, (Nat.sub_add_cancel (card_pos_of_ne_zero' ha)).symm⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [deepCutShape_of_card_eq_one hA ha hm α, det_smul, hm]
    norm_num
  rw [hm, Nat.add_sub_cancel]
  push_cast
  set n : ℝ := (m : ℝ) + 1 with hn_def
  have hn1 : (1 : ℝ) < n := by rw [hn_def]; linarith only [(Nat.one_le_cast.2 hm0 : (1 : ℝ) ≤ m)]
  have hnn : n ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.2 (one_lt_pow₀ hn1 two_ne_zero))
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have : -(1 : ℝ) ≤ -1 / n := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1.le (by positivity)
    rw [hm] at hα_lo
    push_cast at hα_lo
    rw [← hn_def] at hα_lo
    linarith
  have h1mα2 : 1 - α ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  set σ := 2 * (1 + n * α) / ((n + 1) * (1 + α))
  have hshape : deepCutShape A a α = (n ^ 2 / (n ^ 2 - 1) * (1 - α ^ 2)) •
      (A + vecMulVec (-σ • Matrix.centralCutDir A a) (cutDual' A a) * A) := by
    have hAW : vecMulVec (-σ • Matrix.centralCutDir A a) (cutDual' A a) * A =
        (-σ) • vecMulVec (Matrix.centralCutDir A a) (Matrix.centralCutDir A a) := by
      rw [vecMulVec_mul, ← mulVec_transpose, hA.isHermitian.isSymm.eq, mulVec_cutDual',
        smul_vecMulVec]
    rw [hAW]
    simp only [deepCutShape, hm, σ]
    push_cast
    rw [← hn_def]
    match_scalars <;> field_simp; ring
  have hrank : (A + vecMulVec (-σ • Matrix.centralCutDir A a) (cutDual' A a) * A).det =
      (1 - σ) * A.det := by
    have hab : cutDual' A a ⬝ᵥ Matrix.centralCutDir A a = 1 := by rw [dotProduct_comm]; exact hba
    rw [show ∀ U : Matrix ι ι ℝ, A + U * A = (1 + U) * A by
        intro U; rw [Matrix.add_mul, Matrix.one_mul], det_mul, vecMulVec_eq Unit,
      det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hab, smul_eq_mul]
    ring
  rw [hshape, det_smul, hrank, hm, pow_succ]
  simp only [σ]
  have h1mα2_eq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  rw [h1mα2_eq]
  field_simp
  ring

/-- **Volume contraction for deep cuts**: for every `α ∈ [0, 1)`, the deep-cut ellipsoid shrinks
in volume by strictly less than `exp (-1 / (2 (n + 1)))`. -/
theorem volume_ellipsoid_deepCut_lt (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ)
    (hα_lo : 0 ≤ α) (hα_hi : α < 1) :
    volume (Matrix.ellipsoid (deepCutShape A a α) (deepCutCenter A c a α)) <
      ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1)))) *
        volume (Matrix.ellipsoid A c) := by
  have hk := card_pos_of_ne_zero' ha
  have hα_neg : -(1 : ℝ) / (Fintype.card ι : ℝ) < α :=
    lt_of_lt_of_le (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hk)) hα_lo
  have hdet_le : (deepCutShape A a α).det ≤ (Matrix.centralCutShape A a).det := by
    rw [det_deepCutShape hA ha hα_neg hα_hi, Matrix.det_centralCutShape hA ha]
    have h1mα_le : 1 - α ≤ 1 := by linarith
    have h1mα_nn : 0 ≤ 1 - α := by linarith
    have h1mα2_le : 1 - α ^ 2 ≤ 1 := by nlinarith
    have h1mα2_nn : 0 ≤ 1 - α ^ 2 := by nlinarith
    have hdetA := hA.det_pos.le
    have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hk
    have hbase_nn : 0 ≤ (Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) :=
      div_nonneg (sq_nonneg _) (sub_nonneg.2 (one_le_pow₀ hn1))
    have hfac1 : ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) ^
        (Fintype.card ι - 1) ≤
        ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) ^ (Fintype.card ι - 1) := by
      refine pow_le_pow_left₀ (mul_nonneg hbase_nn h1mα2_nn) ?_ _
      exact mul_le_of_le_one_right hbase_nn h1mα2_le
    have hfac2 : ((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2 ≤
        ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) ^ 2 := by
      have h1 : 0 ≤ (Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1) := by positivity
      have h2 : (Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1) ≤
          (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_right (by positivity) h1mα_le
      exact sq_le_sq' (by linarith) h2
    have hpow_nn : 0 ≤ ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1)) ^
        (Fintype.card ι - 1) := pow_nonneg hbase_nn _
    have hfac1_nn : 0 ≤ ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) *
        (1 - α ^ 2)) ^ (Fintype.card ι - 1) :=
      pow_nonneg (mul_nonneg hbase_nn h1mα2_nn) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hfac1 hfac2 (sq_nonneg _) hpow_nn) hdetA
  have hvol_le : volume (Matrix.ellipsoid (deepCutShape A a α) (deepCutCenter A c a α)) ≤
      volume (Matrix.ellipsoid (Matrix.centralCutShape A a) (Matrix.centralCutCenter A c a)) := by
    rw [Matrix.volume_ellipsoid (posDef_deepCutShape hA ha hα_neg hα_hi),
      Matrix.volume_ellipsoid (hA.centralCutShape ha)]
    gcongr
  exact hvol_le.trans_lt (Matrix.volume_ellipsoid_centralCut_lt hA ha c)

/-! #### Hadamard's Inequality and Loewner–John Minimum-Volume Optimality -/

omit [DecidableEq ι] in
private lemma mulVec_dotProduct_eq (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- **Hadamard's inequality for positive definite matrices**: `det M ≤ ∏ i, M i i`. -/
theorem det_le_prod_diag_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M.det ≤ ∏ i : ι, M i i := by
  let d : ι → ℝ := fun i => (√(M i i))⁻¹
  let D : Matrix ι ι ℝ := diagonal d
  have hdiag_pos : ∀ i, 0 < M i i := fun _ => hM.diag_pos
  have hd_pos : ∀ i, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hdiag_pos i))
  have hD_det_ne : D.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hd_pos i).ne'
  have hN : (Dᴴ * M * D).PosDef :=
    hM.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hD_det_ne)
  have hN_diag : ∀ i, (Dᴴ * M * D) i i = 1 := by
    intro i
    have hD_herm : Dᴴ = D := by
      ext j k
      simp only [D, diagonal_apply, conjTranspose_apply, star_trivial]
      split_ifs with h1 h2 <;> simp_all
    rw [hD_herm]
    simp only [D, diagonal_mul, mul_diagonal, d]
    rw [mul_comm (√(M i i))⁻¹, mul_assoc, ← mul_inv, Real.mul_self_sqrt (hdiag_pos i).le,
      mul_inv_cancel₀ (hdiag_pos i).ne']
  have hN_trace : (Dᴴ * M * D).trace = (Fintype.card ι : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, hN_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have hN_det_le : (Dᴴ * M * D).det ≤ 1 := by
    rw [hN.isHermitian.det_eq_prod_eigenvalues]
    have hprod_le : ∏ i : ι, hN.isHermitian.eigenvalues i ≤
        ∏ i : ι, Real.exp (hN.isHermitian.eigenvalues i - 1) := by
      gcongr with i _
      · exact fun i _ => (hN.eigenvalues_pos i).le
      · have := Real.add_one_le_exp (hN.isHermitian.eigenvalues i - 1)
        linarith
    have htr : ∑ i : ι, hN.isHermitian.eigenvalues i = (Dᴴ * M * D).trace := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        hN.isHermitian.trace_eq_sum_eigenvalues.symm
    refine hprod_le.trans ?_
    rw [← Real.exp_sum, Finset.sum_sub_distrib, htr, hN_trace, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sub_self, Real.exp_zero]
  have hN_det_eq : (Dᴴ * M * D).det = (∏ i : ι, M i i)⁻¹ * M.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial, det_diagonal]
    have hprod_sq : (∏ i : ι, d i) * M.det * (∏ i : ι, d i) =
        (∏ i : ι, (d i) ^ 2) * M.det := by
      rw [Finset.prod_pow, sq]
      ring
    rw [hprod_sq]
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [d, inv_pow, Real.sq_sqrt (hdiag_pos i).le]
  rw [hN_det_eq] at hN_det_le
  have hprod_pos : 0 < ∏ i : ι, M i i := Finset.prod_pos fun i _ => hdiag_pos i
  rwa [inv_mul_le_iff₀ hprod_pos, mul_one] at hN_det_le

/-- Householder / signed-identity orthogonal matrix mapping `Pi.single i₀ 1` to any unit vector
`v : ι → ℝ`. -/
private lemma exists_orthog_mulVec_single {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) (i₀ : ι) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ Pi.single i₀ (1 : ℝ) = v := by
  let e : ι → ℝ := Pi.single i₀ (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    simp [e, dotProduct, Pi.single_apply]
  by_cases hve : v = e
  · refine ⟨1, by simp, ?_⟩
    rw [one_mulVec, hve]
  · let u : ι → ℝ := v - e
    have hu : u ≠ 0 := sub_ne_zero.mpr hve
    have huu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu
    have huu : u ⬝ᵥ u = 2 * (1 - v ⬝ᵥ e) := by
      simp only [u, sub_dotProduct, dotProduct_sub, hv, he, dotProduct_comm e v]
      ring
    have hue : u ⬝ᵥ e = -(1 - v ⬝ᵥ e) := by
      simp only [u, sub_dotProduct, he]
      ring
    let Q : Matrix ι ι ℝ := 1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u
    have hQT : Qᵀ = Q := by
      simp only [Q, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    refine ⟨Q, ?_, ?_⟩
    · rw [hQT]
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_sub,
        smul_smul]
      have hcoeff : 2 / (u ⬝ᵥ u) * (2 / (u ⬝ᵥ u) * (u ⬝ᵥ u)) =
          2 / (u ⬝ᵥ u) + 2 / (u ⬝ᵥ u) := by
        field_simp
        ring
      rw [hcoeff, add_smul]
      abel
    · simp only [Q, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        smul_smul]
      have hratio : 2 / (u ⬝ᵥ u) * (u ⬝ᵥ e) = -1 := by
        rw [huu, hue]
        have h1ve : 1 - v ⬝ᵥ e ≠ 0 := by linarith
        field_simp
      change e - (2 / (u ⬝ᵥ u) * (u ⬝ᵥ e)) • u = v
      rw [hratio]
      simp only [u, neg_smul, one_smul, sub_neg_eq_add, add_sub_cancel]

/-- Key scalar inequality for Loewner–John optimality: for `n ≥ 1` and `r ∈ [0, 1]`,
`(1 + r) ^ (n + 1) · (1 - r) ^ (n - 1) ≤ ((n + 1) / n) ^ 2 · ((n² - 1) / n²) ^ (n - 1)`. -/
private lemma lj_scalar_bound {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ 2 * (1 - r ^ 2) ^ (k - 1) ≤
      (((k : ℝ) + 1) / (k : ℝ)) ^ 2 * (((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.add_sub_cancel]
  push_cast
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_add]
    nlinarith
  set n : ℝ := (m : ℝ) + 1 with hn_def
  have hn1 : (1 : ℝ) < n := by rw [hn_def]; linarith only [(Nat.one_le_cast.2 hm0 : (1 : ℝ) ≤ m)]
  have hn0 : 0 < n := by linarith
  have hnm : (m : ℝ) = n - 1 := by rw [hn_def]; ring
  have h1 : (n / (n + 1) * (1 + r)) ^ (m + 2) ≤
      Real.exp ((m + 2 : ℕ) * (n / (n + 1) * (1 + r) - 1)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := Real.add_one_le_exp (n / (n + 1) * (1 + r) - 1)
    linarith
  have h2 : (n / (n - 1) * (1 - r)) ^ m ≤
      Real.exp ((m : ℕ) * (n / (n - 1) * (1 - r) - 1)) := by
    rw [Real.exp_nat_mul]
    have hnn : 0 < n - 1 := sub_pos.mpr hn1
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := Real.add_one_le_exp (n / (n - 1) * (1 - r) - 1)
    linarith
  have hprod : (n / (n + 1) * (1 + r)) ^ (m + 2) * (n / (n - 1) * (1 - r)) ^ m ≤ 1 := by
    calc (n / (n + 1) * (1 + r)) ^ (m + 2) * (n / (n - 1) * (1 - r)) ^ m
        ≤ Real.exp ((m + 2 : ℕ) * (n / (n + 1) * (1 + r) - 1)) *
            Real.exp ((m : ℕ) * (n / (n - 1) * (1 - r) - 1)) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((m + 2 : ℕ) * (n / (n + 1) * (1 + r) - 1) +
            (m : ℕ) * (n / (n - 1) * (1 - r) - 1)) := (Real.exp_add _ _).symm
      _ = 1 := by
          have hexp : ((m + 2 : ℕ) : ℝ) * (n / (n + 1) * (1 + r) - 1) +
              (m : ℝ) * (n / (n - 1) * (1 - r) - 1) = 0 := by
            push_cast
            rw [hnm]
            have hnm_ne : n - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hn1)
            field_simp
            ring
          rw [hexp, Real.exp_zero]
  have hfac_pos : 0 < ((n + 1) / n) ^ (m + 2) * ((n - 1) / n) ^ m := by
    have hnn : 0 < n - 1 := sub_pos.mpr hn1
    positivity
  have hmul := mul_le_mul_of_nonneg_left hprod hfac_pos.le
  rw [mul_one] at hmul
  have hlhs : ((n + 1) / n) ^ (m + 2) * ((n - 1) / n) ^ m *
      ((n / (n + 1) * (1 + r)) ^ (m + 2) * (n / (n - 1) * (1 - r)) ^ m) =
      (1 + r) ^ 2 * (1 - r ^ 2) ^ m := by
    have h1r : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    rw [h1r, mul_pow, mul_pow, mul_pow, pow_add (1 + r) m 2]
    have hnn : n - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hn1)
    have hcancel1 : ((n + 1) / n) ^ (m + 2) * (n / (n + 1)) ^ (m + 2) = 1 := by
      rw [← mul_pow]
      have : (n + 1) / n * (n / (n + 1)) = 1 := by field_simp
      rw [this, one_pow]
    have hcancel2 : ((n - 1) / n) ^ m * (n / (n - 1)) ^ m = 1 := by
      rw [← mul_pow]
      have : (n - 1) / n * (n / (n - 1)) = 1 := by field_simp
      rw [this, one_pow]
    calc ((n + 1) / n) ^ (m + 2) * ((n - 1) / n) ^ m *
          ((n / (n + 1)) ^ (m + 2) * ((1 + r) ^ m * (1 + r) ^ 2) *
            ((n / (n - 1)) ^ m * (1 - r) ^ m))
        = (((n + 1) / n) ^ (m + 2) * (n / (n + 1)) ^ (m + 2)) *
          (((n - 1) / n) ^ m * (n / (n - 1)) ^ m) *
          ((1 + r) ^ 2 * ((1 + r) ^ m * (1 - r) ^ m)) := by ring
      _ = (1 + r) ^ 2 * ((1 + r) ^ m * (1 - r) ^ m) := by rw [hcancel1, hcancel2, one_mul, one_mul]
  have hrhs : ((n + 1) / n) ^ (m + 2) * ((n - 1) / n) ^ m =
      ((n + 1) / n) ^ 2 * ((n ^ 2 - 1) / n ^ 2) ^ m := by
    rw [pow_add, mul_comm (((n + 1) / n) ^ m), mul_assoc, ← mul_pow]
    congr 2
    field_simp
    ring
  linarith [hlhs, hrhs]

/-- Unit-ball version of Loewner–John optimality: if a quadratic form `M` (`M.PosDef`) with center
`d` satisfies `(u - d)ᵀ M (u - d) ≤ 1` on the spherical cap `{u | uᵀ u ≤ 1 ∧ vᵀ u ≤ -α}` for a
unit vector `v` and `-1 / n < α < 1`, then `det M` is bounded above by the inverse of the
deep-cut determinant factor. -/
private lemma det_le_of_unitCap_subset {v d : ι → ℝ} (hv : v ⬝ᵥ v = 1) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1)
    (hcap : ∀ u : ι → ℝ, u ⬝ᵥ u ≤ 1 → v ⬝ᵥ u ≤ -α → (u - d) ⬝ᵥ (M *ᵥ (u - d)) ≤ 1) :
    M.det ≤ (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) ^ 2 *
      (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) ^
        (Fintype.card ι - 1) := by
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hv; norm_num at hv
  have hk : 1 ≤ Fintype.card ι := card_pos_of_ne_zero' hv_ne
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hk
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hk
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have : -(1 : ℝ) ≤ -1 / (Fintype.card ι : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1 hn0.le
    linarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  let w : ι → ℝ := (-α) • v - d
  let z : ι → ℝ := -v - d
  have hw_le : w ⬝ᵥ (M *ᵥ w) ≤ 1 := by
    refine hcap ((-α) • v) ?_ ?_
    · rw [smul_dotProduct, dotProduct_smul, hv]
      simp only [smul_eq_mul, mul_one]
      nlinarith
    · rw [dotProduct_smul, hv, smul_eq_mul, mul_one]
  have hz_le : z ⬝ᵥ (M *ᵥ z) ≤ 1 := by
    refine hcap (-v) ?_ ?_
    · simp only [neg_dotProduct, dotProduct_neg, neg_neg, hv, le_refl]
    · simp only [dotProduct_neg, hv]
      linarith
  set s := w ⬝ᵥ (M *ᵥ w) with hs_def
  have hs0 : 0 ≤ s := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg w
  have hs1 : s ≤ 1 := hw_le
  -- Bound along `v`: `vᵀ M v ≤ (1 + √s)² / (1 - α)²`.
  have hvM : v ⬝ᵥ (M *ᵥ v) ≤ (1 + √s) ^ 2 / (1 - α) ^ 2 := by
    have hdiff : (1 - α) • v = w - z := by
      simp only [w, z, sub_smul, one_smul, neg_smul]
      abel
    have hsym : w ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (M *ᵥ w) := hM.isHermitian.isSymm.dotProduct_mulVec_comm
    have hcs : |w ⬝ᵥ (M *ᵥ z)| ≤ √s * √(z ⬝ᵥ (M *ᵥ z)) := by
      have hsq := hM.star_dotProduct_mulVec_mul_le w z
      simp only [star_trivial] at hsq
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hs0]
      exact Real.sqrt_le_sqrt (by simpa only [sq] using hsq)
    have hwz : -(w ⬝ᵥ (M *ᵥ z)) ≤ √s := by
      have h1 : -(w ⬝ᵥ (M *ᵥ z)) ≤ |w ⬝ᵥ (M *ᵥ z)| := neg_le_abs _
      have h2 : √(z ⬝ᵥ (M *ᵥ z)) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz_le
      calc -(w ⬝ᵥ (M *ᵥ z)) ≤ √s * √(z ⬝ᵥ (M *ᵥ z)) := h1.trans hcs
        _ ≤ √s * 1 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg s)
        _ = √s := mul_one _
    have hquad : (1 - α) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) =
        s - 2 * (w ⬝ᵥ (M *ᵥ z)) + z ⬝ᵥ (M *ᵥ z) := by
      have h1 : ((1 - α) • v) ⬝ᵥ (M *ᵥ ((1 - α) • v)) = (w - z) ⬝ᵥ (M *ᵥ (w - z)) := by
        rw [hdiff]
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_sub,
        sub_dotProduct, dotProduct_sub, hsym, ← hs_def] at h1
      linarith
    have hle : (1 - α) ^ 2 * (v ⬝ᵥ (M *ᵥ v)) ≤ (1 + √s) ^ 2 := by
      rw [hquad, add_sq, one_pow, Real.sq_sqrt hs0]
      linarith
    rwa [le_div_iff₀ (sq_pos_of_pos h1mα), mul_comm]
  -- Bound orthogonal to `v`: for every unit `u ⊥ v`, `uᵀ M u ≤ (1 - s) / (1 - α²)`.
  have huM : ∀ u : ι → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ u = 0 →
      u ⬝ᵥ (M *ᵥ u) ≤ (1 - s) / (1 - α ^ 2) := by
    intro u hu1 huv
    set ρ := √(1 - α ^ 2)
    have hρ2 : ρ ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1mα2.le
    have hx_plus : ((-α) • v + ρ • u - d) ⬝ᵥ (M *ᵥ ((-α) • v + ρ • u - d)) ≤ 1 := by
      refine hcap ((-α) • v + ρ • u) ?_ ?_
      · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hv, hu1, huv, dotProduct_comm u v]
        nlinarith [hρ2]
      · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hv, huv]
        linarith
    have hx_minus : ((-α) • v - ρ • u - d) ⬝ᵥ (M *ᵥ ((-α) • v - ρ • u - d)) ≤ 1 := by
      refine hcap ((-α) • v - ρ • u) ?_ ?_
      · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hv, hu1, huv, dotProduct_comm u v]
        nlinarith [hρ2]
      · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hv, huv]
        linarith
    have hp_eq : (-α) • v + ρ • u - d = w + ρ • u := by simp only [w]; abel
    have hm_eq : (-α) • v - ρ • u - d = w - ρ • u := by simp only [w]; abel
    rw [hp_eq] at hx_plus
    rw [hm_eq] at hx_minus
    have hsym : w ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ w) := hM.isHermitian.isSymm.dotProduct_mulVec_comm
    have hpara : (w + ρ • u) ⬝ᵥ (M *ᵥ (w + ρ • u)) + (w - ρ • u) ⬝ᵥ (M *ᵥ (w - ρ • u)) =
        2 * s + 2 * (1 - α ^ 2) * (u ⬝ᵥ (M *ᵥ u)) := by
      simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym,
        ← hs_def]
      calc s + ρ * (u ⬝ᵥ M *ᵥ w) + ρ * (u ⬝ᵥ M *ᵥ w + ρ * (u ⬝ᵥ M *ᵥ u)) +
            (s - ρ * (u ⬝ᵥ M *ᵥ w) - ρ * (u ⬝ᵥ M *ᵥ w - ρ * (u ⬝ᵥ M *ᵥ u)))
          = 2 * s + 2 * ρ ^ 2 * (u ⬝ᵥ (M *ᵥ u)) := by ring
        _ = 2 * s + 2 * (1 - α ^ 2) * (u ⬝ᵥ (M *ᵥ u)) := by rw [hρ2]
    rw [le_div_iff₀ h1mα2]
    linarith
  -- Conjugate `M` by an orthogonal matrix `Q` sending `e_{i₀}` to `v`, then apply Hadamard.
  obtain ⟨Q, hQ_orth, hQe⟩ := exists_orthog_mulVec_single hv i₀
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have := congrArg Matrix.det hQ_orth
    rwa [det_mul, det_transpose, det_one, ← sq] at this
  have hQ_det_ne : Q.det ≠ 0 := by
    intro hd; rw [hd] at hQ_det_sq; norm_num at hQ_det_sq
  have hM'_posDef : (Qᴴ * M * Q).PosDef :=
    hM.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hQ_det_ne)
  have hM'_det : (Qᴴ * M * Q).det = M.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial]
    calc Q.det * M.det * Q.det = Q.det ^ 2 * M.det := by ring
      _ = M.det := by rw [hQ_det_sq, one_mul]
  have hhad := det_le_prod_diag_of_posDef hM'_posDef
  rw [hM'_det] at hhad
  have hdiag_eq : ∀ j, (Qᴴ * M * Q) j j =
      (Q *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ (Q *ᵥ Pi.single j (1 : ℝ))) := by
    intro j
    have h1 : (Qᴴ * M * Q) j j = Pi.single j (1 : ℝ) ⬝ᵥ ((Qᴴ * M * Q) *ᵥ Pi.single j (1 : ℝ)) := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [h1, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hQT : Qᴴ = Qᵀ := by ext r c; simp [conjTranspose_apply]
    rw [hQT, vecMul_transpose]
  have hcol_norm : ∀ j, (Q *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single j (1 : ℝ)) = 1 := by
    intro j
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ_orth, one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hcol_ortho : ∀ j, j ≠ i₀ → v ⬝ᵥ (Q *ᵥ Pi.single j (1 : ℝ)) = 0 := by
    intro j hj
    rw [← hQe, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ_orth, one_mulVec]
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ite_eq_right_iff]
    exact fun h => absurd h hj
  have hprod_bound : ∏ j : ι, (Qᴴ * M * Q) j j ≤
      ((1 + √s) ^ 2 / (1 - α) ^ 2) * ((1 - s) / (1 - α ^ 2)) ^ (Fintype.card ι - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (Qᴴ * M * Q) j j) (Finset.mem_univ i₀)]
    have hcard_erase : (Finset.univ.erase i₀).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have h1 : (Qᴴ * M * Q) i₀ i₀ ≤ (1 + √s) ^ 2 / (1 - α) ^ 2 := by
      rw [hdiag_eq i₀, hQe]; exact hvM
    have h2 : ∏ j ∈ Finset.univ.erase i₀, (Qᴴ * M * Q) j j ≤
        ((1 - s) / (1 - α ^ 2)) ^ (Fintype.card ι - 1) := by
      calc ∏ j ∈ Finset.univ.erase i₀, (Qᴴ * M * Q) j j
          ≤ ∏ _j ∈ Finset.univ.erase i₀, ((1 - s) / (1 - α ^ 2)) := by
            gcongr with j hj
            · exact fun _ _ => hM'_posDef.diag_pos.le
            · rw [hdiag_eq j]
              exact huM _ (hcol_norm j) (hcol_ortho j (Finset.ne_of_mem_erase hj))
        _ = ((1 - s) / (1 - α ^ 2)) ^ (Fintype.card ι - 1) := by
            rw [Finset.prod_const, hcard_erase]
    exact mul_le_mul h1 h2
      (Finset.prod_nonneg fun _ _ => hM'_posDef.diag_pos.le) (by positivity)
  refine (hhad.trans hprod_bound).trans ?_
  have hr1 : √s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
  have hlj := lj_scalar_bound hk (Real.sqrt_nonneg s) hr1
  rw [Real.sq_sqrt hs0] at hlj
  have hden1 : 0 < (1 - α) ^ 2 := sq_pos_of_pos h1mα
  have hden2 : 0 < (1 - α ^ 2) ^ (Fintype.card ι - 1) := pow_pos h1mα2 _
  calc ((1 + √s) ^ 2 / (1 - α) ^ 2) * ((1 - s) / (1 - α ^ 2)) ^ (Fintype.card ι - 1)
      = ((1 + √s) ^ 2 * (1 - s) ^ (Fintype.card ι - 1)) /
          ((1 - α) ^ 2 * (1 - α ^ 2) ^ (Fintype.card ι - 1)) := by
        rw [div_pow, div_mul_div_comm]
    _ ≤ ((((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) ^ 2 *
            (((Fintype.card ι : ℝ) ^ 2 - 1) / (Fintype.card ι : ℝ) ^ 2) ^ (Fintype.card ι - 1)) /
          ((1 - α) ^ 2 * (1 - α ^ 2) ^ (Fintype.card ι - 1)) :=
        div_le_div_of_nonneg_right hlj (mul_pos hden1 hden2).le
    _ = (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) ^ 2 *
          (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) ^
            (Fintype.card ι - 1) := by
        rw [← div_mul_div_comm, ← div_pow, ← div_pow, div_div, div_div]

open scoped MatrixOrder in
/-- **Loewner–John determinant optimality**: every ellipsoid `E(B, d)` containing the deep-cut cap
`E(A, c) ∩ {x | a ⬝ᵥ (x - c) ≤ -α √(aᵀ A a)}` has determinant at least
`det (deepCutShape A a α)`. -/
theorem det_deepCutShape_le_of_subset (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {d : ι → ℝ}
    (hsub : Matrix.ellipsoid A c ∩ {x | a ⬝ᵥ (x - c) ≤ -α * √(a ⬝ᵥ (A *ᵥ a))} ⊆
      Matrix.ellipsoid B d) :
    (deepCutShape A a α).det ≤ B.det := by
  set S := CFC.sqrt A
  have hSn : 0 ≤ S := CFC.sqrt_nonneg A
  have hSherm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hSn).isHermitian
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSdet : S.det = √A.det := by simpa using hA.posSemidef.det_sqrt
  have hSdet0 : S.det ≠ 0 := by rw [hSdet]; exact (Real.sqrt_pos.mpr hA.det_pos).ne'
  have hSunit : IsUnit S := (isUnit_iff_isUnit_det S).mpr hSdet0.isUnit
  have hSAinvS : S * A⁻¹ * S = 1 := by
    have hSS' : S * S = A := hSS
    have hSinvS : S⁻¹ * S = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det S).mp hSunit)
    have hSSinv : S * S⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit)
    calc S * A⁻¹ * S = S * (S * S)⁻¹ * S := by rw [hSS']
      _ = S * (S⁻¹ * S⁻¹) * S := by rw [Matrix.mul_inv_rev]
      _ = (S * S⁻¹) * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, hSinvS, Matrix.one_mul]
  have hs_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  let v : ι → ℝ := (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ • (S *ᵥ a)
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [mulVec_dotProduct_eq, hST, mulVec_mulVec, hSS,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs_pos.le,
      inv_mul_cancel₀ hs_pos.ne']
  let M : Matrix ι ι ℝ := Sᴴ * B⁻¹ * S
  have hM : M.PosDef :=
    hB.inv.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hSdet0)
  let d' : ι → ℝ := S⁻¹ *ᵥ (d - c)
  have hcap : ∀ u : ι → ℝ, u ⬝ᵥ u ≤ 1 → v ⬝ᵥ u ≤ -α → (u - d') ⬝ᵥ (M *ᵥ (u - d')) ≤ 1 := by
    intro u hu1 huv
    let x : ι → ℝ := c + S *ᵥ u
    have hxE : x ∈ Matrix.ellipsoid A c := by
      rw [Matrix.mem_ellipsoid]
      have hxc : x - c = S *ᵥ u := by simp [x]
      rw [hxc, mulVec_dotProduct_eq, hST, mulVec_mulVec, mulVec_mulVec, hSAinvS, one_mulVec]
      exact hu1
    have hxH : a ⬝ᵥ (x - c) ≤ -α * √(a ⬝ᵥ (A *ᵥ a)) := by
      have hxc : x - c = S *ᵥ u := by simp [x]
      have hav : a ⬝ᵥ (S *ᵥ u) = √(a ⬝ᵥ (A *ᵥ a)) * (v ⬝ᵥ u) := by
        simp only [v, smul_dotProduct, smul_eq_mul]
        rw [mulVec_dotProduct_eq, hST]
        have hsqrt_ne : √(a ⬝ᵥ (A *ᵥ a)) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
        field_simp
      rw [hxc, hav]
      calc √(a ⬝ᵥ (A *ᵥ a)) * (v ⬝ᵥ u)
          ≤ √(a ⬝ᵥ (A *ᵥ a)) * (-α) :=
            mul_le_mul_of_nonneg_left huv (Real.sqrt_nonneg _)
        _ = -α * √(a ⬝ᵥ (A *ᵥ a)) := mul_comm _ _
    have hxB := hsub ⟨hxE, hxH⟩
    rw [Matrix.mem_ellipsoid] at hxB
    have hxd : x - d = S *ᵥ (u - d') := by
      simp only [x, d', mulVec_sub, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hSunit), one_mulVec]
      abel
    rw [hxd] at hxB
    have hquad : (S *ᵥ (u - d')) ⬝ᵥ (B⁻¹ *ᵥ (S *ᵥ (u - d'))) = (u - d') ⬝ᵥ (M *ᵥ (u - d')) := by
      have hSH : Sᴴ = Sᵀ := by ext i j; simp [conjTranspose_apply]
      rw [mulVec_dotProduct_eq, mulVec_mulVec, mulVec_mulVec]
      simp only [M, hSH, Matrix.mul_assoc]
    rwa [← hquad]
  have hM_le := det_le_of_unitCap_subset hv hM hα_lo hα_hi hcap
  have hM_det : M.det = A.det / B.det := by
    simp only [M, det_mul, det_conjTranspose, star_trivial, det_nonsing_inv, Ring.inverse_eq_inv',
      hSdet]
    calc √A.det * B.det⁻¹ * √A.det = (√A.det) ^ 2 * B.det⁻¹ := by ring
      _ = A.det / B.det := by rw [Real.sq_sqrt hA.det_pos.le, div_eq_mul_inv]
  rw [hM_det, div_le_iff₀ hB.det_pos] at hM_le
  rw [det_deepCutShape hA ha hα_lo hα_hi]
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (card_pos_of_ne_zero' ha)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα_hi
  have h1pα : 0 < 1 + α := by
    have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
    have : -(1 : ℝ) ≤ -1 / (Fintype.card ι : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ hn1 hn0.le
    linarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  set F1 := ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) ^
      (Fintype.card ι - 1) *
    ((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2
  set F2 := (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) ^ 2 *
    (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) ^
      (Fintype.card ι - 1)
  have hF1_nn : 0 ≤ F1 := by
    refine mul_nonneg (pow_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
      (sub_nonneg.2 (one_le_pow₀ hn1))) h1mα2.le) _) (sq_nonneg _)
  have hF1F2 : F1 * F2 = 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (card_pos_of_ne_zero' ha)) with h1 | h2
    · simp only [F1, F2, ← h1, Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_one]
      field_simp
    · have hn_gt : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h2
      have hnn : (Fintype.card ι : ℝ) ^ 2 - 1 ≠ 0 :=
        ne_of_gt (sub_pos.2 (one_lt_pow₀ hn_gt two_ne_zero))
      have hprod1 : ((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) ^
          (Fintype.card ι - 1) *
          (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) ^
            (Fintype.card ι - 1) = 1 := by
        rw [← mul_pow]
        have : (Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2) *
            (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) = 1 := by
          field_simp
        rw [this, one_pow]
      have hprod2 : ((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2 *
          (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) ^ 2 = 1 := by
        rw [← mul_pow]
        have : (Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1) *
            (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) = 1 := by
          field_simp
        rw [this, one_pow]
      calc F1 * F2
          = (((Fintype.card ι : ℝ) ^ 2 / ((Fintype.card ι : ℝ) ^ 2 - 1) * (1 - α ^ 2)) ^
                (Fintype.card ι - 1) *
              (((Fintype.card ι : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 * (1 - α ^ 2))) ^
                (Fintype.card ι - 1)) *
            (((Fintype.card ι : ℝ) * (1 - α) / ((Fintype.card ι : ℝ) + 1)) ^ 2 *
              (((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) * (1 - α))) ^ 2) := by
            simp only [F1, F2]; ring
        _ = 1 := by rw [hprod1, hprod2, mul_one]
  calc F1 * A.det ≤ F1 * (F2 * B.det) := mul_le_mul_of_nonneg_left hM_le hF1_nn
    _ = B.det := by rw [← mul_assoc, hF1F2, one_mul]

/-- **Loewner–John minimum-volume optimality for deep cuts**: among all ellipsoids containing
`E(A, c) ∩ {x | a ⬝ᵥ (x - c) ≤ -α √(aᵀ A a)}`, the deep-cut ellipsoid achieves the minimum
volume. -/
theorem volume_ellipsoid_deepCut_le_of_subset (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ)
    (hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < α) (hα_hi : α < 1)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {d : ι → ℝ}
    (hsub : Matrix.ellipsoid A c ∩ {x | a ⬝ᵥ (x - c) ≤ -α * √(a ⬝ᵥ (A *ᵥ a))} ⊆
      Matrix.ellipsoid B d) :
    volume (Matrix.ellipsoid (deepCutShape A a α) (deepCutCenter A c a α)) ≤
      volume (Matrix.ellipsoid B d) := by
  rw [Matrix.volume_ellipsoid (posDef_deepCutShape hA ha hα_lo hα_hi),
    Matrix.volume_ellipsoid hB]
  gcongr
  exact det_deepCutShape_le_of_subset hA ha c hα_lo hα_hi hB hsub

/-- **Loewner–John minimum-volume optimality for central cuts**: among all ellipsoids containing
the half-ellipsoid `E(A, c) ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c}`, the central-cut ellipsoid
`E(Matrix.centralCutShape A a, Matrix.centralCutCenter A c a)` achieves the minimum volume. -/
theorem volume_ellipsoid_centralCut_le_of_subset (hA : A.PosDef) (ha : a ≠ 0) (c : ι → ℝ)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {d : ι → ℝ}
    (hsub : Matrix.ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ Matrix.ellipsoid B d) :
    volume (Matrix.ellipsoid (Matrix.centralCutShape A a) (Matrix.centralCutCenter A c a)) ≤
      volume (Matrix.ellipsoid B d) := by
  have hk := card_pos_of_ne_zero' ha
  have hα_lo : -(1 : ℝ) / (Fintype.card ι : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hk)
  rw [← deepCutShape_zero hA ha, ← deepCutCenter_zero A c a]
  refine volume_ellipsoid_deepCut_le_of_subset hA ha c hα_lo zero_lt_one hB ?_
  rintro x ⟨hxE, hxH⟩
  refine hsub ⟨hxE, ?_⟩
  rw [Set.mem_ofPred_eq] at hxH ⊢
  rw [dotProduct_sub] at hxH
  linarith

end DeepCutProperties

end DeepCutEllipsoid

/-! ### : Polar Body Duality and the Bipolar Theorem -/

section PolarDuality

variable {ι : Type*} [Fintype ι]

/-- The one-sided convex **polar body** `K° = {y | ∀ x ∈ K, y ⬝ᵥ x ≤ 1}` of `K ⊆ (ι → ℝ)`.
Unlike Mathlib's symmetric absolute polar `LinearMap.polar`, this asymmetric polar applies to
general (not necessarily centrally symmetric) convex bodies containing the origin. -/
@[expose] def polarBody (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∀ x ∈ K, y ⬝ᵥ x ≤ 1}

theorem mem_polarBody {K : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ polarBody K ↔ ∀ x ∈ K, y ⬝ᵥ x ≤ 1 := Iff.rfl

theorem zero_mem_polarBody (K : Set (ι → ℝ)) : (0 : ι → ℝ) ∈ polarBody K := by
  intro x _
  simp only [zero_dotProduct, zero_le_one]

theorem polarBody_antitone : Antitone (polarBody (ι := ι)) :=
  fun _ _ hSub _ hy x hx => hy x (hSub hx)

theorem convex_polarBody (K : Set (ι → ℝ)) : Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc a * (y₁ ⬝ᵥ x) + b * (y₂ ⬝ᵥ x)
      ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
        (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

theorem isClosed_polarBody (K : Set (ι → ℝ)) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : ι → ℝ | y ⬝ᵥ x ≤ 1} := by
    ext y
    simp only [mem_polarBody, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
  unfold dotProduct
  fun_prop

theorem subset_polarBody_polarBody (K : Set (ι → ℝ)) : K ⊆ polarBody (polarBody K) :=
  fun x hx y hy => by rw [dotProduct_comm]; exact hy x hx

/-- The polar of the centered Euclidean ball `B(0, r)` is `B(0, r⁻¹)`. -/
theorem polarBody_closedEuclidBall {r : ℝ} (hr : 0 < r) :
    polarBody (closedEuclidBall (0 : ι → ℝ) r) = closedEuclidBall 0 r⁻¹ := by
  ext y
  constructor
  · intro hy
    rw [mem_closedEuclidBall, sub_zero]
    by_cases hy0 : y = 0
    · rw [hy0, zero_dotProduct]; exact sq_nonneg _
    · set ny := √(y ⬝ᵥ y) with hny_def
      have hny_pos : 0 < ny := Real.sqrt_pos.mpr (dotProduct_self_pos hy0)
      let x : ι → ℝ := (r / ny) • y
      have hx : x ∈ closedEuclidBall 0 r := by
        rw [mem_closedEuclidBall, sub_zero]
        simp only [x, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hny2 : ny ^ 2 = y ⬝ᵥ y := Real.sq_sqrt (dotProduct_self_nonneg y)
        rw [← hny2]
        have hne : ny ≠ 0 := hny_pos.ne'
        field_simp
        rfl
      have hyx := hy x hx
      simp only [x, dotProduct_smul, smul_eq_mul] at hyx
      have hny2 : ny ^ 2 = y ⬝ᵥ y := Real.sq_sqrt (dotProduct_self_nonneg y)
      rw [← hny2] at hyx
      have hrny : r * ny ≤ 1 := by
        have hne : ny ≠ 0 := hny_pos.ne'
        have heq : r / ny * ny ^ 2 = r * ny := by field_simp
        linarith
      have hny_le : ny ≤ r⁻¹ := by
        rw [← one_div, le_div_iff₀ hr, mul_comm]
        exact hrny
      have hsq := sq_le_sq' (by linarith [inv_pos.mpr hr]) hny_le
      rwa [hny2] at hsq
  · intro hy x hx
    rw [mem_closedEuclidBall, sub_zero] at hy hx
    have hny : √(y ⬝ᵥ y) ≤ r⁻¹ := by
      rw [← Real.sqrt_sq (inv_pos.mpr hr).le]
      exact Real.sqrt_le_sqrt hy
    have hnx : √(x ⬝ᵥ x) ≤ r := by
      rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt hx
    calc y ⬝ᵥ x ≤ √(y ⬝ᵥ y) * √(x ⬝ᵥ x) := dotProduct_le_sqrt_mul_sqrt y x
      _ ≤ r⁻¹ * r := mul_le_mul hny hnx (Real.sqrt_nonneg _) (inv_pos.mpr hr).le
      _ = 1 := inv_mul_cancel₀ hr.ne'

/-- Polarity inverts a centered ball sandwich `B(0, r) ⊆ K ⊆ B(0, R)` into
`B(0, R⁻¹) ⊆ K° ⊆ B(0, r⁻¹)`. -/
theorem IsWellBoundedConvexBody.polarBody {K : Set (ι → ℝ)} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K 0 r R) :
    IsWellBoundedConvexBody (polarBody K) 0 R⁻¹ r⁻¹ where
  convex := convex_polarBody K
  isClosed := isClosed_polarBody K
  inner_pos := inv_pos.mpr hK.outer_pos
  outer_pos := inv_pos.mpr hK.inner_pos
  inner_subset := by
    rw [← polarBody_closedEuclidBall hK.outer_pos]
    exact polarBody_antitone hK.subset_outer
  subset_outer := by
    rw [← polarBody_closedEuclidBall hK.inner_pos]
    exact polarBody_antitone hK.inner_subset

/-- **Bipolar theorem**: for every closed convex set `K ⊆ (ι → ℝ)` containing the origin,
`(K°)° = K`. -/
theorem polarBody_polarBody {K : Set (ι → ℝ)} (hconv : Convex ℝ K) (hclosed : IsClosed K)
    (h0 : (0 : ι → ℝ) ∈ K) :
    polarBody (polarBody K) = K := by
  classical
  refine Set.Subset.antisymm (fun x₀ hx₀ => ?_) (subset_polarBody_polarBody K)
  by_contra hx₀K
  obtain ⟨f, u, hfu_lt, hlt_fx₀⟩ := geometric_hahn_banach_closed_point hconv hclosed hx₀K
  have hu_pos : 0 < u := by
    have := hfu_lt 0 h0
    rwa [map_zero] at this
  let c : ι → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have hf_eq : ∀ x : ι → ℝ, f x = c ⬝ᵥ x := by
    intro x
    have hx_sum : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, c]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  let y : ι → ℝ := u⁻¹ • c
  have hy_mem : y ∈ polarBody K := by
    intro x hx
    rw [smul_dotProduct, smul_eq_mul, ← hf_eq x]
    have hlt := mul_lt_mul_of_pos_left (hfu_lt x hx) (inv_pos.mpr hu_pos)
    rw [inv_mul_cancel₀ hu_pos.ne'] at hlt
    exact hlt.le
  have hle := hx₀ y hy_mem
  rw [dotProduct_comm, smul_dotProduct, smul_eq_mul, ← hf_eq x₀] at hle
  have hgt := mul_lt_mul_of_pos_left hlt_fx₀ (inv_pos.mpr hu_pos)
  rw [inv_mul_cancel₀ hu_pos.ne'] at hgt
  linarith

end PolarDuality

/-! ### : Promise Ellipsoid Feasibility and Oracle Interfaces -/

section PromiseEllipsoid

variable {ι : Type*} [Fintype ι]

/-- A *promise separation oracle* between an inner set `P_in` and an outer set `P_out`: returning
`none` certifies membership in `P_out`, while returning `some a` yields a nonzero hyperplane
strictly separating the query point from `P_in`. When `P_in = P_out = P`, this coincides with
`Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle P sep`. -/
structure IsPromiseSeparationOracle (P_in P_out : Set (ι → ℝ))
    (sep : (ι → ℝ) → Option (ι → ℝ)) : Prop where
  /-- Answering `none` certifies `z ∈ P_out`. -/
  mem_of_eq_none {z : ι → ℝ} : sep z = none → z ∈ P_out
  /-- Answering `some a` returns a nonzero separating normal. -/
  ne_zero_of_eq_some {z a : ι → ℝ} : sep z = some a → a ≠ 0
  /-- Answering `some a` strictly separates `z` from `P_in`. -/
  separates {z a : ι → ℝ} : sep z = some a → ∀ x ∈ P_in, a ⬝ᵥ x < a ⬝ᵥ z

theorem isPromiseSeparationOracle_of_strong {P : Set (ι → ℝ)} {sep : (ι → ℝ) → Option (ι → ℝ)}
    (h : Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle P sep) :
    IsPromiseSeparationOracle P P sep where
  mem_of_eq_none := h.mem_of_eq_none
  ne_zero_of_eq_some := h.ne_zero_of_eq_some
  separates := h.separates

theorem posDef_run_shape_of_promise {P_in P_out : Set (ι → ℝ)} {sep : (ι → ℝ) → Option (ι → ℝ)}
    (hsep : IsPromiseSeparationOracle P_in P_out sep) {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef)
    (c₀ : ι → ℝ) (N : ℕ) :
    (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).shape.PosDef := by
  induction N with
  | zero => rw [Cslib.Algorithms.Ellipsoid.run_zero]; exact hA₀
  | succ N ih =>
    rw [Cslib.Algorithms.Ellipsoid.run_succ]
    cases hs : sep (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center with
    | none => rwa [Cslib.Algorithms.Ellipsoid.step_of_eq_none hs]
    | some a =>
      rw [Cslib.Algorithms.Ellipsoid.step_of_eq_some hs]
      exact ih.centralCutShape (hsep.ne_zero_of_eq_some hs)

variable [DecidableEq ι]

theorem subset_ellipsoid_run_of_promise {P_in P_out : Set (ι → ℝ)} {sep : (ι → ℝ) → Option (ι → ℝ)}
    (hsep : IsPromiseSeparationOracle P_in P_out sep) {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef)
    {c₀ : ι → ℝ} (hP : P_in ⊆ Matrix.ellipsoid A₀ c₀) (N : ℕ) :
    P_in ⊆ Matrix.ellipsoid (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).shape
      (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center := by
  induction N with
  | zero => rw [Cslib.Algorithms.Ellipsoid.run_zero]; exact hP
  | succ N ih =>
    rw [Cslib.Algorithms.Ellipsoid.run_succ]
    cases hs : sep (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center with
    | none => rwa [Cslib.Algorithms.Ellipsoid.step_of_eq_none hs]
    | some a =>
      rw [Cslib.Algorithms.Ellipsoid.step_of_eq_some hs]
      exact fun x hx => Matrix.ellipsoid_inter_halfspace_subset
        (posDef_run_shape_of_promise hsep hA₀ c₀ N) (hsep.ne_zero_of_eq_some hs) _
        ⟨ih hx, (hsep.separates hs x hx).le⟩

/-- **Volume contraction for promise separation oracles**: after `N` steps of the central-cut
ellipsoid method, either the oracle accepts the current center (`sep center = none`, certifying
`center ∈ P_out`), or the current ellipsoid's volume has shrunk by `exp (-N / (2 (n + 1)))`. -/
theorem sep_center_eq_none_or_volume_ellipsoid_run_le {P_in P_out : Set (ι → ℝ)}
    {sep : (ι → ℝ) → Option (ι → ℝ)} (hsep : IsPromiseSeparationOracle P_in P_out sep)
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) (c₀ : ι → ℝ) (N : ℕ) :
    sep (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center = none ∨
      volume (Matrix.ellipsoid (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).shape
          (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center) ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)))) *
          volume (Matrix.ellipsoid A₀ c₀) := by
  induction N with
  | zero => exact .inr (by simp)
  | succ N ih =>
    rw [Cslib.Algorithms.Ellipsoid.run_succ]
    cases hs : sep (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center with
    | none =>
      left
      simpa only [Cslib.Algorithms.Ellipsoid.step_of_eq_none hs] using hs
    | some a =>
      right
      rw [Cslib.Algorithms.Ellipsoid.step_of_eq_some hs]
      refine (Matrix.volume_ellipsoid_centralCut_lt (posDef_run_shape_of_promise hsep hA₀ c₀ N)
        (hsep.ne_zero_of_eq_some hs) _).le.trans ?_
      have hne : sep (Cslib.Algorithms.Ellipsoid.run sep A₀ c₀ N).center ≠ none := by
        rw [hs]; exact Option.some_ne_none a
      refine (mul_le_mul_right (ih.resolve_left hne) _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      push_cast
      ring

/-- **Ball-sandwich acceptance for promise separation oracles**: if `P_in` contains a ball of
radius `r > 0` and lies in the ball of radius `R > 0` around `c₀`, then after any
`N > 2 n (n + 1) ln (R / r)` steps, the oracle returns `none` at the current center (which
therefore lies in `P_out`). -/
theorem sep_center_eq_none_of_ball_subset_of_promise {P_in P_out : Set (ι → ℝ)}
    {sep : (ι → ℝ) → Option (ι → ℝ)} (hsep : IsPromiseSeparationOracle P_in P_out sep)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {z c₀ : ι → ℝ}
    (hzP : closedEuclidBall z r ⊆ P_in) (hPc : P_in ⊆ closedEuclidBall c₀ R) {N : ℕ}
    (hN : 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * Real.log (R / r) < N) :
    sep (Cslib.Algorithms.Ellipsoid.run sep ((R ^ 2) • (1 : Matrix ι ι ℝ)) c₀ N).center = none := by
  rw [← ellipsoid_sq_smul_one_eq_closedEuclidBall hr.ne'] at hzP
  rw [← ellipsoid_sq_smul_one_eq_closedEuclidBall hR.ne'] at hPc
  refine (sep_center_eq_none_or_volume_ellipsoid_run_le hsep (Matrix.PosDef.sq_smul_one hR.ne')
    c₀ N).resolve_right fun h => ?_
  have h1 := (measure_mono (hzP.trans (subset_ellipsoid_run_of_promise hsep
    (Matrix.PosDef.sq_smul_one hR.ne') hPc N))).trans h
  rw [Matrix.volume_ellipsoid_sq_smul_one hr, Matrix.volume_ellipsoid_sq_smul_one hR, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  have h2 := Real.log_le_log (by positivity) <|
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    (ENNReal.mul_le_mul_iff_left Matrix.volume_ellipsoid_one_zero_pos.ne'
      Matrix.volume_ellipsoid_one_zero_lt_top.ne).mp h1
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
    neg_div, ← sub_eq_neg_add, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)] at h2
  rw [Real.log_div hR.ne' hr.ne'] at hN
  linarith

end PromiseEllipsoid

/-! #### Oracle Contracts and `FreeM` Query Signatures -/

section OracleContracts

variable {ι : Type*} [Fintype ι]

/-- A *weak separation oracle* for `K ⊆ (ι → ℝ)`: on any query point `y` and positive tolerance
`ε`, either returns `none` certifying `y ∈ ballExpansion K ε`, or returns a nonzero vector `a`
separating `y` from `K` up to Euclidean tolerance `ε`:
`∀ x ∈ K, a ⬝ᵥ x ≤ a ⬝ᵥ y + ε * √(a ⬝ᵥ a)`. -/
structure IsWeakSeparationOracle (K : Set (ι → ℝ))
    (sep : (ι → ℝ) → ℝ → Option (ι → ℝ)) : Prop where
  /-- Returning `none` certifies `y` lies within Euclidean distance `ε` of `K`. -/
  mem_of_eq_none {y : ι → ℝ} {ε : ℝ} : 0 < ε → sep y ε = none → y ∈ ballExpansion K ε
  /-- Returning `some a` supplies a nonzero separating normal. -/
  ne_zero_of_eq_some {y a : ι → ℝ} {ε : ℝ} : 0 < ε → sep y ε = some a → a ≠ 0
  /-- Returning `some a` separates `y` from `K` up to tolerance `ε * √(a ⬝ᵥ a)`. -/
  separates {y a : ι → ℝ} {ε : ℝ} : 0 < ε → sep y ε = some a →
    ∀ x ∈ K, a ⬝ᵥ x ≤ a ⬝ᵥ y + ε * √(a ⬝ᵥ a)

/-- A *weak linear optimization oracle* for `K ⊆ (ι → ℝ)`: on any linear objective `c` and
positive tolerance `ε`, returns a point `x_opt ∈ ballExpansion K ε` satisfying
`∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ x_opt + ε * √(c ⬝ᵥ c)`. -/
structure IsWeakOptimizationOracle (K : Set (ι → ℝ))
    (opt : (ι → ℝ) → ℝ → (ι → ℝ)) : Prop where
  /-- The returned point lies within Euclidean distance `ε` of `K`. -/
  mem_expansion {c : ι → ℝ} {ε : ℝ} : 0 < ε → opt c ε ∈ ballExpansion K ε
  /-- The returned point achieves the linear maximum over `K` up to `ε * √(c ⬝ᵥ c)`. -/
  le_opt {c : ι → ℝ} {ε : ℝ} : 0 < ε → ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ opt c ε + ε * √(c ⬝ᵥ c)

/-- A *strong linear optimization oracle* for `K ⊆ (ι → ℝ)`: on any linear objective `c`, returns
an exact maximizer `opt c ∈ K` of `x ↦ c ⬝ᵥ x`. -/
structure IsStrongOptimizationOracle (K : Set (ι → ℝ)) (opt : (ι → ℝ) → (ι → ℝ)) : Prop where
  /-- The returned point belongs to `K`. -/
  mem {c : ι → ℝ} : opt c ∈ K
  /-- The returned point maximizes `c ⬝ᵥ x` over `x ∈ K`. -/
  le_opt {c : ι → ℝ} : ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ opt c

/-- A *rational weak separation oracle* for `K ⊆ (ι → ℝ)` accepting rational query vectors
`y : ι → ℚ` and positive rational tolerances `ε : ℚ`, returning rational cuts `Option (ι → ℚ)`. -/
structure IsRationalWeakSeparationOracle (K : Set (ι → ℝ))
    (sep : (ι → ℚ) → ℚ → Option (ι → ℚ)) : Prop where
  /-- Returning `none` certifies `ratCastVec y ∈ ballExpansion K ε`. -/
  mem_of_eq_none {y : ι → ℚ} {ε : ℚ} : 0 < ε → sep y ε = none →
    ratCastVec y ∈ ballExpansion K (ε : ℝ)
  /-- Returning `some a` supplies a nonzero rational separating normal. -/
  ne_zero_of_eq_some {y a : ι → ℚ} {ε : ℚ} : 0 < ε → sep y ε = some a → a ≠ 0
  /-- Returning `some a` separates `y` from `K` up to tolerance `ε * √(a ⬝ᵥ a)`. -/
  separates {y a : ι → ℚ} {ε : ℚ} : 0 < ε → sep y ε = some a →
    ∀ x ∈ K, ratCastVec a ⬝ᵥ x ≤ ratCastVec a ⬝ᵥ ratCastVec y +
      (ε : ℝ) * √(ratCastVec a ⬝ᵥ ratCastVec a)

/-- A *rational weak linear optimization oracle* for `K ⊆ (ι → ℝ)` accepting rational objectives
`c : ι → ℚ` and positive rational tolerances `ε : ℚ`, returning a rational near-maximizer
`opt c ε : ι → ℚ`. -/
structure IsRationalWeakOptimizationOracle (K : Set (ι → ℝ))
    (opt : (ι → ℚ) → ℚ → (ι → ℚ)) : Prop where
  /-- The returned rational point lies within Euclidean distance `ε` of `K`. -/
  mem_expansion {c : ι → ℚ} {ε : ℚ} : 0 < ε → ratCastVec (opt c ε) ∈ ballExpansion K (ε : ℝ)
  /-- The returned rational point maximizes `c ⬝ᵥ x` over `K` up to `ε * √(c ⬝ᵥ c)`. -/
  le_opt {c : ι → ℚ} {ε : ℚ} : 0 < ε → ∀ x ∈ K,
    ratCastVec c ⬝ᵥ x ≤ ratCastVec c ⬝ᵥ ratCastVec (opt c ε) +
      (ε : ℝ) * √(ratCastVec c ⬝ᵥ ratCastVec c)

theorem isWeakSeparationOracle_of_strong {K : Set (ι → ℝ)} {sep : (ι → ℝ) → Option (ι → ℝ)}
    (h : Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle K sep) :
    IsWeakSeparationOracle K (fun y _ => sep y) where
  mem_of_eq_none _ hs := subset_ballExpansion (h.mem_of_eq_none hs)
  ne_zero_of_eq_some _ hs := h.ne_zero_of_eq_some hs
  separates {_y a ε} hε hs x hx := by
    have hlt := h.separates hs x hx
    have hnn : 0 ≤ ε * √(a ⬝ᵥ a) := mul_nonneg hε.le (Real.sqrt_nonneg _)
    linarith

theorem isWeakOptimizationOracle_of_strong {K : Set (ι → ℝ)} {opt : (ι → ℝ) → (ι → ℝ)}
    (h : IsStrongOptimizationOracle K opt) :
    IsWeakOptimizationOracle K (fun c _ => opt c) where
  mem_expansion _ := subset_ballExpansion h.mem
  le_opt {c ε} hε x hx := by
    have hle := h.le_opt (c := c) x hx
    have hnn : 0 ≤ ε * √(c ⬝ᵥ c) := mul_nonneg hε.le (Real.sqrt_nonneg _)
    linarith

/-- Any weak separation oracle at precision `η > 0` induces a promise separation oracle between
`ballInterior K η'` and `ballExpansion K η` whenever `η < η'`. -/
theorem IsWeakSeparationOracle.toPromise {K : Set (ι → ℝ)} {sep : (ι → ℝ) → ℝ → Option (ι → ℝ)}
    (hsep : IsWeakSeparationOracle K sep) {η η' : ℝ} (hη : 0 < η) (hηlt : η < η') :
    IsPromiseSeparationOracle (ballInterior K η') (ballExpansion K η) (fun z => sep z η) where
  mem_of_eq_none hs := hsep.mem_of_eq_none hη hs
  ne_zero_of_eq_some hs := hsep.ne_zero_of_eq_some hη hs
  separates {z a} hs x hx := by
    have ha : a ≠ 0 := hsep.ne_zero_of_eq_some hη hs
    have hna : 0 < √(a ⬝ᵥ a) := Real.sqrt_pos.mpr (dotProduct_self_pos ha)
    let x' : ι → ℝ := x + (η' / √(a ⬝ᵥ a)) • a
    have hx'K : x' ∈ K := by
      refine hx ?_
      rw [mem_closedEuclidBall]
      have hsub : x' - x = (η' / √(a ⬝ᵥ a)) • a := by simp [x']
      rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        div_pow, Real.sq_sqrt (dotProduct_self_nonneg a)]
      have haa_ne : a ⬝ᵥ a ≠ 0 := (dotProduct_self_pos ha).ne'
      field_simp
      rfl
    have hle := hsep.separates hη hs x' hx'K
    have hax' : a ⬝ᵥ x' = a ⬝ᵥ x + η' * √(a ⬝ᵥ a) := by
      simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hna_ne : √(a ⬝ᵥ a) ≠ 0 := hna.ne'
      calc a ⬝ᵥ x + η' / √(a ⬝ᵥ a) * (a ⬝ᵥ a)
          = a ⬝ᵥ x + η' / √(a ⬝ᵥ a) * (√(a ⬝ᵥ a) ^ 2) := by
            rw [Real.sq_sqrt (dotProduct_self_nonneg a)]
        _ = a ⬝ᵥ x + η' * √(a ⬝ᵥ a) := by field_simp
    have hstrict : η * √(a ⬝ᵥ a) < η' * √(a ⬝ᵥ a) := mul_lt_mul_of_pos_right hηlt hna
    linarith

end OracleContracts

section QuerySignatures

/-- Query signature for a real weak separation oracle on `ι → ℝ`. -/
inductive SepQuery (ι : Type) : Type → Type where
  /-- Query the separation oracle at point `y` with tolerance `ε`. -/
  | sep (y : ι → ℝ) (ε : ℝ) : SepQuery ι (Option (ι → ℝ))

/-- Query signature for a real weak linear optimization oracle on `ι → ℝ`. -/
inductive OptQuery (ι : Type) : Type → Type where
  /-- Query the linear optimization oracle for objective `c` with tolerance `ε`. -/
  | opt (c : ι → ℝ) (ε : ℝ) : OptQuery ι (ι → ℝ)

/-- Query signature for a rational weak separation oracle on `ι → ℚ`. -/
inductive RationalSepQuery (ι : Type) : Type → Type where
  /-- Query the rational separation oracle at point `y` with tolerance `ε`. -/
  | sep (y : ι → ℚ) (ε : ℚ) : RationalSepQuery ι (Option (ι → ℚ))

/-- Query signature for a rational weak linear optimization oracle on `ι → ℚ`. -/
inductive RationalOptQuery (ι : Type) : Type → Type where
  /-- Query the rational linear optimization oracle for objective `c` with tolerance `ε`. -/
  | opt (c : ι → ℚ) (ε : ℚ) : RationalOptQuery ι (ι → ℚ)

/-- Lift a single real separation query into `FreeM`. -/
abbrev SepQuery.ask {ι : Type} (y : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (SepQuery ι) (Option (ι → ℝ)) :=
  Cslib.FreeM.lift (.sep y ε)

/-- Interpret a function `(ι → ℝ) → ℝ → Option (ι → ℝ)` as a `SepQuery ι` oracle. -/
@[expose] def SepQuery.oracleOf {ι : Type} (sep : (ι → ℝ) → ℝ → Option (ι → ℝ)) :
    {τ : Type} → SepQuery ι τ → τ
  | _, .sep y ε => sep y ε

/-- Lift a single real linear optimization query into `FreeM`. -/
abbrev OptQuery.ask {ι : Type} (c : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (OptQuery ι) (ι → ℝ) :=
  Cslib.FreeM.lift (.opt c ε)

/-- Interpret a function `(ι → ℝ) → ℝ → (ι → ℝ)` as an `OptQuery ι` oracle. -/
@[expose] def OptQuery.oracleOf {ι : Type} (opt : (ι → ℝ) → ℝ → (ι → ℝ)) :
    {τ : Type} → OptQuery ι τ → τ
  | _, .opt c ε => opt c ε

/-- Lift a single rational separation query into `FreeM`. -/
abbrev RationalSepQuery.ask {ι : Type} (y : ι → ℚ) (ε : ℚ) :
    Cslib.FreeM (RationalSepQuery ι) (Option (ι → ℚ)) :=
  Cslib.FreeM.lift (.sep y ε)

/-- Interpret a function `(ι → ℚ) → ℚ → Option (ι → ℚ)` as a `RationalSepQuery ι` oracle. -/
@[expose] def RationalSepQuery.oracleOf {ι : Type} (sep : (ι → ℚ) → ℚ → Option (ι → ℚ)) :
    {τ : Type} → RationalSepQuery ι τ → τ
  | _, .sep y ε => sep y ε

/-- Lift a single rational linear optimization query into `FreeM`. -/
abbrev RationalOptQuery.ask {ι : Type} (c : ι → ℚ) (ε : ℚ) :
    Cslib.FreeM (RationalOptQuery ι) (ι → ℚ) :=
  Cslib.FreeM.lift (.opt c ε)

/-- Interpret a function `(ι → ℚ) → ℚ → (ι → ℚ)` as a `RationalOptQuery ι` oracle. -/
@[expose] def RationalOptQuery.oracleOf {ι : Type} (opt : (ι → ℚ) → ℚ → (ι → ℚ)) :
    {τ : Type} → RationalOptQuery ι τ → τ
  | _, .opt c ε => opt c ε

/-- Evaluating a lifted `FreeM` program agrees with evaluating the outer program against the
evaluated oracle adapter. -/
theorem eval_liftM_freeM {F G : Type → Type} {α : Type}
    (f : {τ : Type} → F τ → Cslib.FreeM G τ) (oracle : {τ : Type} → G τ → τ)
    (p : Cslib.FreeM F α) :
    (p.liftM f).eval oracle = p.eval (fun op => (f op).eval oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change ((f op) >>= fun r => (cont r).liftM f).eval oracle =
      (cont ((f op).eval oracle)).eval (fun op => (f op).eval oracle)
    rw [Cslib.FreeM.eval_bind, ih]

/-- If every single operation `op : F τ` is implemented by a `G`-program making at most `k`
queries, then lifting `p : FreeM F α` makes at most `k * p.countQueries (eval ∘ f)` queries. -/
theorem countQueries_liftM_le {F G : Type → Type} {α : Type}
    (f : {τ : Type} → F τ → Cslib.FreeM G τ) (oracle : {τ : Type} → G τ → τ) (k : ℕ)
    (hk : ∀ {τ : Type} (op : F τ), (f op).countQueries oracle ≤ k) (p : Cslib.FreeM F α) :
    (p.liftM f).countQueries oracle ≤ k * p.countQueries (fun op => (f op).eval oracle) := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    change ((f op) >>= fun r => (cont r).liftM f).countQueries oracle ≤
      k * (1 + (cont ((f op).eval oracle)).countQueries (fun op => (f op).eval oracle))
    rw [Cslib.FreeM.countQueries_bind, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (hk op) (ih _)

end QuerySignatures

/-! ### : Separation to Linear Optimization via Binary Search and Ellipsoid -/

section SepToOpt

/-- Number of binary-search iterations sufficient to shrink an interval of length `R * ‖c‖` to at
most `(ε / 2) * ‖c‖`: `Nat.log 2 ⌈2 * R / ε⌉₊ + 1`. -/
@[expose] noncomputable def bisectionSteps (R ε : ℝ) : ℕ :=
  Nat.log 2 ⌈2 * R / ε⌉₊ + 1

/-- Number of central-cut ellipsoid steps sufficient to guarantee feasibility detection on a
level-set slice `K_{-η'} ∩ {x | c ⬝ᵥ x ≥ γ}` of a well-bounded body `B(a₀, r) ⊆ K ⊆ B(a₀, R)`. -/
@[expose] noncomputable def ellipsoidSteps (n : ℕ) (r R ε : ℝ) : ℕ :=
  ⌊2 * (n : ℝ) * ((n : ℝ) + 1) *
    Real.log (max (8 * R / r) (16 * R ^ 2 / (r * ε)))⌋₊ + 1

/-- Total separation-oracle query bound for the binary-search ellipsoid optimization reduction. -/
@[expose] noncomputable def optQueryBound (n : ℕ) (r R ε : ℝ) : ℕ :=
  bisectionSteps R ε * (ellipsoidSteps n r R ε + 1)

/-- Separation tolerance passed to the weak separation oracle inside each ellipsoid probe. -/
@[expose] noncomputable def sepTol (r R ε : ℝ) : ℝ :=
  min (min (1 / 2 : ℝ) (ε / (4 * R)) * r / 8) ε

private lemma sepTol_pos {r R ε : ℝ} (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε) :
    0 < sepTol r R ε := by
  unfold sepTol
  refine lt_min ?_ hε
  have hlam : 0 < min (1 / 2 : ℝ) (ε / (4 * R)) := lt_min (by norm_num) (by positivity)
  positivity

private lemma sepTol_le_eps (r R ε : ℝ) : sepTol r R ε ≤ ε := min_le_right _ _

private lemma sepTol_lt_quarter {r R ε : ℝ} (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε) :
    sepTol r R ε < min (1 / 2 : ℝ) (ε / (4 * R)) * r / 4 := by
  have hlam : 0 < min (1 / 2 : ℝ) (ε / (4 * R)) := lt_min (by norm_num) (by positivity)
  have hle : sepTol r R ε ≤ min (1 / 2 : ℝ) (ε / (4 * R)) * r / 8 := min_le_left _ _
  linarith [mul_pos hlam hr]

private lemma div_pow_bisectionSteps_le {R ε : ℝ} (hε : 0 < ε) :
    R / (2 : ℝ) ^ bisectionSteps R ε ≤ ε / 2 := by
  have hlt : ⌈2 * R / ε⌉₊ < 2 ^ bisectionSteps R ε :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌈2 * R / ε⌉₊
  have hle1 : 2 * R / ε ≤ (⌈2 * R / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hle2 : (⌈2 * R / ε⌉₊ : ℝ) ≤ (2 : ℝ) ^ bisectionSteps R ε := by
    exact_mod_cast hlt.le
  have hbound : 2 * R / ε ≤ (2 : ℝ) ^ bisectionSteps R ε := hle1.trans hle2
  rw [div_le_iff₀ hε] at hbound
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ bisectionSteps R ε)]
  linarith

variable {ι : Type} [Fintype ι]

/-- Pure halfspace-intersected separation oracle: checks `c ⬝ᵥ z < γ` first (returning `-c`
without querying `sep`), otherwise delegates to `sep z`. -/
@[expose] noncomputable def sepHalfspace (sep : (ι → ℝ) → Option (ι → ℝ)) (c : ι → ℝ) (γ : ℝ)
    (z : ι → ℝ) : Option (ι → ℝ) :=
  open Classical in if c ⬝ᵥ z < γ then some (-c) else sep z

theorem isPromiseSeparationOracle_sepHalfspace {P_in P_out : Set (ι → ℝ)}
    {sep : (ι → ℝ) → Option (ι → ℝ)} (hsep : IsPromiseSeparationOracle P_in P_out sep)
    {c : ι → ℝ} (hc : c ≠ 0) (γ : ℝ) :
    IsPromiseSeparationOracle (P_in ∩ {x | γ ≤ c ⬝ᵥ x}) (P_out ∩ {x | γ ≤ c ⬝ᵥ x})
      (sepHalfspace sep c γ) where
  mem_of_eq_none {z} h := by
    unfold sepHalfspace at h
    split_ifs at h with hlt
    exact ⟨hsep.mem_of_eq_none h, not_lt.mp hlt⟩
  ne_zero_of_eq_some {z a} h := by
    unfold sepHalfspace at h
    split_ifs at h with hlt
    · cases h; exact neg_ne_zero.mpr hc
    · exact hsep.ne_zero_of_eq_some h
  separates {z a} h x hx := by
    unfold sepHalfspace at h
    split_ifs at h with hlt
    · cases h
      simp only [neg_dotProduct, neg_lt_neg_iff]
      exact hlt.trans_le hx.2
    · exact hsep.separates h x hx.1

/-- Single-query `FreeM` program implementing `sepHalfspace` at tolerance `η`. -/
noncomputable def sepHalfspaceProgram (c : ι → ℝ) (γ η : ℝ) (z : ι → ℝ) :
    Cslib.FreeM (SepQuery ι) (Option (ι → ℝ)) :=
  open Classical in
  if c ⬝ᵥ z < γ then pure (some (-c)) else SepQuery.ask z η

private lemma eval_sepHalfspaceProgram (oracle : {τ : Type} → SepQuery ι τ → τ)
    (c : ι → ℝ) (γ η : ℝ) (z : ι → ℝ) :
    (sepHalfspaceProgram c γ η z).eval oracle =
      sepHalfspace (fun y => oracle (.sep y η)) c γ z := by
  unfold sepHalfspaceProgram sepHalfspace
  split_ifs <;> rfl

private lemma countQueries_sepHalfspaceProgram_le (oracle : {τ : Type} → SepQuery ι τ → τ)
    (c : ι → ℝ) (γ η : ℝ) (z : ι → ℝ) :
    (sepHalfspaceProgram c γ η z).countQueries oracle ≤ 1 := by
  unfold sepHalfspaceProgram
  split_ifs
  · simp
  · simp [SepQuery.ask]

/-- `FreeM` program running `N` steps of the central-cut ellipsoid method with `sepHalfspaceProgram`
starting from `E(A₀, c₀)`. -/
noncomputable def ellipsoidLoopProgram (c : ι → ℝ) (γ η : ℝ) (A₀ : Matrix ι ι ℝ) (c₀ : ι → ℝ) :
    ℕ → Cslib.FreeM (SepQuery ι) (Cslib.Algorithms.Ellipsoid.State ι)
  | 0 => pure ⟨A₀, c₀⟩
  | N + 1 => do
    let s ← ellipsoidLoopProgram c γ η A₀ c₀ N
    let r ← sepHalfspaceProgram c γ η s.center
    pure <| match r with
      | none => s
      | some a => ⟨Matrix.centralCutShape s.shape a, Matrix.centralCutCenter s.shape s.center a⟩

private lemma eval_ellipsoidLoopProgram (oracle : {τ : Type} → SepQuery ι τ → τ)
    (c : ι → ℝ) (γ η : ℝ) (A₀ : Matrix ι ι ℝ) (c₀ : ι → ℝ) (N : ℕ) :
    (ellipsoidLoopProgram c γ η A₀ c₀ N).eval oracle =
      Cslib.Algorithms.Ellipsoid.run (sepHalfspace (fun y => oracle (.sep y η)) c γ) A₀ c₀ N := by
  induction N with
  | zero =>
    rw [ellipsoidLoopProgram, Cslib.FreeM.eval_pure, Cslib.Algorithms.Ellipsoid.run_zero]
  | succ N ih =>
    rw [ellipsoidLoopProgram, Cslib.FreeM.eval_bind, ih, Cslib.FreeM.eval_bind,
      eval_sepHalfspaceProgram, Cslib.FreeM.eval_pure, Cslib.Algorithms.Ellipsoid.run_succ]
    cases hs : sepHalfspace (fun y => oracle (.sep y η)) c γ
        (Cslib.Algorithms.Ellipsoid.run (sepHalfspace (fun y => oracle (.sep y η)) c γ)
          A₀ c₀ N).center with
    | none => rw [Cslib.Algorithms.Ellipsoid.step_of_eq_none hs]
    | some a => rw [Cslib.Algorithms.Ellipsoid.step_of_eq_some hs]

private lemma countQueries_ellipsoidLoopProgram_le (oracle : {τ : Type} → SepQuery ι τ → τ)
    (c : ι → ℝ) (γ η : ℝ) (A₀ : Matrix ι ι ℝ) (c₀ : ι → ℝ) (N : ℕ) :
    (ellipsoidLoopProgram c γ η A₀ c₀ N).countQueries oracle ≤ N := by
  induction N with
  | zero => simp [ellipsoidLoopProgram]
  | succ N ih =>
    rw [ellipsoidLoopProgram, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_bind,
      Cslib.FreeM.countQueries_pure, Nat.add_zero]
    exact Nat.add_le_add ih (countQueries_sepHalfspaceProgram_le oracle c γ η _)

variable [DecidableEq ι]

/-- `FreeM` feasibility probe on `K ∩ {x | c ⬝ᵥ x ≥ γ}` using `N` ellipsoid steps plus one
verification check, making at most `N + 1` queries. -/
noncomputable def ellipsoidFeasProgram (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (γ η : ℝ) (N : ℕ) :
    Cslib.FreeM (SepQuery ι) (Option (ι → ℝ)) := do
  let s ← ellipsoidLoopProgram c γ η ((R ^ 2) • (1 : Matrix ι ι ℝ)) a₀ N
  let r ← sepHalfspaceProgram c γ η s.center
  pure <| match r with
    | none => some s.center
    | some _ => none

private lemma countQueries_ellipsoidFeasProgram_le (oracle : {τ : Type} → SepQuery ι τ → τ)
    (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (γ η : ℝ) (N : ℕ) :
    (ellipsoidFeasProgram a₀ R c γ η N).countQueries oracle ≤ N + 1 := by
  rw [ellipsoidFeasProgram, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_bind,
    Cslib.FreeM.countQueries_pure, Nat.add_zero]
  exact Nat.add_le_add (countQueries_ellipsoidLoopProgram_le oracle c γ η _ a₀ N)
    (countQueries_sepHalfspaceProgram_le oracle c γ η _)

/-- `T` iterations of bisection on `[lo, hi]` using `ellipsoidFeasProgram` as the threshold
probe, carrying a certified feasible point `best`. -/
noncomputable def binarySearchOptLoop (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (η : ℝ) (N : ℕ) :
    ℕ → ℝ → ℝ → (ι → ℝ) → Cslib.FreeM (SepQuery ι) (ι → ℝ)
  | 0, _, _, best => pure best
  | k + 1, lo, hi, best => do
    let mid := (lo + hi) / 2
    let res ← ellipsoidFeasProgram a₀ R c mid η N
    match res with
    | some z => binarySearchOptLoop a₀ R c η N k mid hi z
    | none => binarySearchOptLoop a₀ R c η N k lo mid best

private lemma countQueries_binarySearchOptLoop_le (oracle : {τ : Type} → SepQuery ι τ → τ)
    (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (η : ℝ) (N k : ℕ) (lo hi : ℝ) (best : ι → ℝ) :
    (binarySearchOptLoop a₀ R c η N k lo hi best).countQueries oracle ≤ k * (N + 1) := by
  induction k generalizing lo hi best with
  | zero => simp [binarySearchOptLoop]
  | succ k ih =>
    rw [binarySearchOptLoop, Cslib.FreeM.countQueries_bind]
    have h1 := countQueries_ellipsoidFeasProgram_le oracle a₀ R c ((lo + hi) / 2) η N
    have h2 : (match (ellipsoidFeasProgram a₀ R c ((lo + hi) / 2) η N).eval oracle with
        | some z => binarySearchOptLoop a₀ R c η N k ((lo + hi) / 2) hi z
        | none => binarySearchOptLoop a₀ R c η N k lo ((lo + hi) / 2) best).countQueries oracle ≤
        k * (N + 1) := by
      cases (ellipsoidFeasProgram a₀ R c ((lo + hi) / 2) η N).eval oracle with
      | some z => exact ih ((lo + hi) / 2) hi z
      | none => exact ih lo ((lo + hi) / 2) best
    calc _ ≤ (N + 1) + k * (N + 1) := Nat.add_le_add h1 h2
      _ = (k + 1) * (N + 1) := by ring

private lemma binarySearchOptLoop_spec (oracle : {τ : Type} → SepQuery ι τ → τ)
    (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (η : ℝ) (N : ℕ) {S : Set (ι → ℝ)} {M δ : ℝ}
    (hprobe_some : ∀ γ z, (ellipsoidFeasProgram a₀ R c γ η N).eval oracle = some z →
      z ∈ S ∧ γ ≤ c ⬝ᵥ z)
    (hprobe_none : ∀ γ, (ellipsoidFeasProgram a₀ R c γ η N).eval oracle = none → M ≤ γ + δ) :
    ∀ (k : ℕ) (lo hi : ℝ) (best : ι → ℝ),
      best ∈ S → lo ≤ c ⬝ᵥ best → M ≤ hi + δ →
      let out := (binarySearchOptLoop a₀ R c η N k lo hi best).eval oracle
      out ∈ S ∧ M ≤ c ⬝ᵥ out + (hi - lo) / (2 : ℝ) ^ k + δ := by
  intro k
  induction k with
  | zero =>
    intro lo hi best hbest hlo hhi
    simp only [binarySearchOptLoop, Cslib.FreeM.eval_pure, pow_zero, div_one]
    exact ⟨hbest, by linarith⟩
  | succ k ih =>
    intro lo hi best hbest hlo hhi
    rw [binarySearchOptLoop, Cslib.FreeM.eval_bind]
    set mid := (lo + hi) / 2
    cases hres : (ellipsoidFeasProgram a₀ R c mid η N).eval oracle with
    | some z =>
      obtain ⟨hzS, hzγ⟩ := hprobe_some mid z hres
      obtain ⟨houtS, houtM⟩ := ih mid hi z hzS hzγ hhi
      refine ⟨houtS, ?_⟩
      have hhalf : (hi - mid) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        simp only [mid, pow_succ]
        field_simp
        ring
      linarith
    | none =>
      have hMmid := hprobe_none mid hres
      obtain ⟨houtS, houtM⟩ := ih lo mid best hbest hlo hMmid
      refine ⟨houtS, ?_⟩
      have hhalf : (mid - lo) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        simp only [mid, pow_succ]
        field_simp
        ring
      linarith

/-- **Reduction from weak linear optimization to weak separation**: given ball-sandwich parameters
`a₀, r, R`, linear objective `c`, and tolerance `ε`, runs binary search over central-cut ellipsoid
feasibility probes in `FreeM (SepQuery ι)`. -/
noncomputable def optProgramOfSep (a₀ : ι → ℝ) (r R : ℝ) (c : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (SepQuery ι) (ι → ℝ) :=
  open Classical in
  if c = 0 then
    pure a₀
  else
    let normc := √(c ⬝ᵥ c)
    let T := bisectionSteps R ε
    let N := ellipsoidSteps (Fintype.card ι) r R ε
    let η := sepTol r R ε
    binarySearchOptLoop a₀ R c η N T (c ⬝ᵥ a₀) (c ⬝ᵥ a₀ + R * normc) a₀

/-- **Query complexity of optimization from separation**: `optProgramOfSep` makes at most
`optQueryBound (card ι) r R ε` separation oracle queries against any oracle. -/
theorem countQueries_optProgramOfSep_le (oracle : {τ : Type} → SepQuery ι τ → τ)
    (a₀ : ι → ℝ) (r R : ℝ) (c : ι → ℝ) (ε : ℝ) :
    (optProgramOfSep a₀ r R c ε).countQueries oracle ≤
      optQueryBound (Fintype.card ι) r R ε := by
  unfold optProgramOfSep optQueryBound
  split_ifs
  · simp
  · exact countQueries_binarySearchOptLoop_le oracle a₀ R c _ _ _ _ _ _

/-- **Correctness of optimization from weak separation**: for any well-bounded convex body
`B(a₀, r) ⊆ K ⊆ B(a₀, R)` and any weak separation oracle `sep` for `K`, evaluating
`optProgramOfSep` against `sep` yields a weak linear optimization oracle for `K`. -/
theorem isWeakOptimizationOracle_optOfSep [Nonempty ι] {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K a₀ r R) {sep : (ι → ℝ) → ℝ → Option (ι → ℝ)}
    (hsep : IsWeakSeparationOracle K sep) :
    IsWeakOptimizationOracle K
      (fun c ε => (optProgramOfSep a₀ r R c ε).eval (SepQuery.oracleOf sep)) := by
  have hr_pos : 0 < r := hK.inner_pos
  have hR_pos : 0 < R := hK.outer_pos
  have hmain : ∀ (c : ι → ℝ) (ε : ℝ), 0 < ε →
      let out := (optProgramOfSep a₀ r R c ε).eval (SepQuery.oracleOf sep)
      out ∈ ballExpansion K ε ∧ ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ out + ε * √(c ⬝ᵥ c) := by
    intro c ε hε
    unfold optProgramOfSep
    split_ifs with hc0
    · simp only [Cslib.FreeM.eval_pure]
      refine ⟨subset_ballExpansion hK.center_mem, fun x _ => ?_⟩
      simp [hc0]
    · set normc := √(c ⬝ᵥ c) with hnormc_def
      have hnormc : 0 < normc := Real.sqrt_pos.mpr (dotProduct_self_pos hc0)
      set T := bisectionSteps R ε
      set N := ellipsoidSteps (Fintype.card ι) r R ε
      set η := sepTol r R ε
      have hη_pos : 0 < η := sepTol_pos hr_pos hR_pos hε
      set lam := min (1 / 2 : ℝ) (ε / (4 * R)) with hlam_def
      have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
      set η' := lam * r / 4 with hη'_def
      have hη_lt : η < η' := sepTol_lt_quarter hr_pos hR_pos hε
      have hη_le : η ≤ ε := sepTol_le_eps r R ε
      obtain ⟨xstar, hxstarK, hxstar_max⟩ := hK.exists_isMaxOn_dotProduct c
      set M := c ⬝ᵥ xstar
      set δ := (ε / 2) * normc with hδ_def
      have hδ_pos : 0 < δ := by positivity
      have hpromise : IsPromiseSeparationOracle (ballInterior K η') (ballExpansion K η)
          (fun z => sep z η) := hsep.toPromise hη_pos hη_lt
      have hprobe_some : ∀ γ z,
          (ellipsoidFeasProgram a₀ R c γ η N).eval (SepQuery.oracleOf sep) = some z →
          z ∈ ballExpansion K η ∧ γ ≤ c ⬝ᵥ z := by
        intro γ z hz
        rw [ellipsoidFeasProgram, Cslib.FreeM.eval_bind, eval_ellipsoidLoopProgram,
          Cslib.FreeM.eval_bind, eval_sepHalfspaceProgram, Cslib.FreeM.eval_pure] at hz
        have hph := isPromiseSeparationOracle_sepHalfspace hpromise hc0 γ
        cases hchk : sepHalfspace (fun y => sep y η) c γ
            (Cslib.Algorithms.Ellipsoid.run (sepHalfspace (fun y => sep y η) c γ)
              ((R ^ 2) • (1 : Matrix ι ι ℝ)) a₀ N).center with
        | none =>
          simp only [SepQuery.oracleOf, hchk] at hz
          cases hz
          exact hph.mem_of_eq_none hchk
        | some a =>
          simp only [SepQuery.oracleOf, hchk] at hz
          cases hz
      have hprobe_none : ∀ γ,
          (ellipsoidFeasProgram a₀ R c γ η N).eval (SepQuery.oracleOf sep) = none →
          M ≤ γ + δ := by
        intro γ hnone
        by_contra hlt
        push Not at hlt
        have hγ_le : γ ≤ M - δ := by linarith
        have hball := hK.ball_subset_interior_inter_halfspace hc0 hxstarK hδ_pos hγ_le
        dsimp only at hball
        have hlam_eq : min (1 / 2 : ℝ) (δ / (2 * R * normc)) = lam := by
          congr 1
          rw [hδ_def]
          field_simp
          ring
        rw [hlam_eq] at hball
        set p := lam • a₀ + (1 - lam) • xstar
        have hP_sub : ballInterior K η' ∩ {x | γ ≤ c ⬝ᵥ x} ⊆ closedEuclidBall a₀ R :=
          fun x hx => hK.subset_outer (ballInterior_subset hx.1)
        have hratio_le : R / η' ≤ max (8 * R / r) (16 * R ^ 2 / (r * ε)) := by
          rw [hη'_def]
          rcases le_total (1 / 2 : ℝ) (ε / (4 * R)) with h1 | h2
          · rw [hlam_def, min_eq_left h1]
            have : R / (1 / 2 * r / 4) = 8 * R / r := by field_simp; ring
            rw [this]
            exact le_max_left _ _
          · rw [hlam_def, min_eq_right h2]
            have : R / (ε / (4 * R) * r / 4) = 16 * R ^ 2 / (r * ε) := by field_simp; ring
            rw [this]
            exact le_max_right _ _
        have hN_gt : 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) *
            Real.log (R / η') < (N : ℝ) := by
          have hlog : Real.log (R / η') ≤
              Real.log (max (8 * R / r) (16 * R ^ 2 / (r * ε))) :=
            Real.log_le_log (by positivity) hratio_le
          have hN_lt : 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) *
              Real.log (max (8 * R / r) (16 * R ^ 2 / (r * ε))) < (N : ℝ) := by
            simpa only [N, ellipsoidSteps, Nat.cast_add, Nat.cast_one] using
              Nat.lt_floor_add_one (2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) *
                Real.log (max (8 * R / r) (16 * R ^ 2 / (r * ε))))
          have hnn : 0 ≤ 2 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) := by positivity
          exact (mul_le_mul_of_nonneg_left hlog hnn).trans_lt hN_lt
        have hph := isPromiseSeparationOracle_sepHalfspace hpromise hc0 γ
        have hacc := sep_center_eq_none_of_ball_subset_of_promise hph
          (by positivity : 0 < η') hR_pos hball hP_sub hN_gt
        rw [ellipsoidFeasProgram, Cslib.FreeM.eval_bind, eval_ellipsoidLoopProgram,
          Cslib.FreeM.eval_bind, eval_sepHalfspaceProgram, Cslib.FreeM.eval_pure] at hnone
        simp only [SepQuery.oracleOf, hacc] at hnone
        cases hnone
      have hM_hi : M ≤ c ⬝ᵥ a₀ + R * normc + δ := by
        have hxR := hK.subset_outer hxstarK
        rw [mem_closedEuclidBall] at hxR
        have hsqrt : √((xstar - a₀) ⬝ᵥ (xstar - a₀)) ≤ R := by
          rw [← Real.sqrt_sq hR_pos.le]
          exact Real.sqrt_le_sqrt hxR
        have hcs : c ⬝ᵥ (xstar - a₀) ≤ normc * R :=
          (dotProduct_le_sqrt_mul_sqrt c (xstar - a₀)).trans
            (mul_le_mul_of_nonneg_left hsqrt hnormc.le)
        rw [dotProduct_sub] at hcs
        linarith
      obtain ⟨hout_exp, hout_M⟩ := binarySearchOptLoop_spec (SepQuery.oracleOf sep) a₀ R c η N
        hprobe_some hprobe_none T (c ⬝ᵥ a₀) (c ⬝ᵥ a₀ + R * normc) a₀
        (subset_ballExpansion hK.center_mem) le_rfl hM_hi
      have hwidth : (c ⬝ᵥ a₀ + R * normc - c ⬝ᵥ a₀) / (2 : ℝ) ^ T ≤ δ := by
        rw [add_sub_cancel_left, mul_div_right_comm]
        have := div_pow_bisectionSteps_le (R := R) hε
        rw [hδ_def]
        exact mul_le_mul_of_nonneg_right this hnormc.le
      refine ⟨ballExpansion_mono hη_pos.le hη_le hout_exp, fun x hx => ?_⟩
      have hxM : c ⬝ᵥ x ≤ M := hxstar_max x hx
      linarith
  exact {
    mem_expansion := fun hε => (hmain _ _ hε).1
    le_opt := fun hε => (hmain _ _ hε).2
  }

/-- **Strong-separation refinement**: when the separation oracle is exact
(`IsStrongSeparationOracle`), `optProgramOfSep` returns a point lying strictly inside `K` (not
merely `ballExpansion K ε`) while still achieving `ε`-optimal linear objective value. -/
theorem mem_optOfStrongSep [Nonempty ι] {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K a₀ r R) {sep : (ι → ℝ) → Option (ι → ℝ)}
    (hsep : Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle K sep)
    (c : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let out := (optProgramOfSep a₀ r R c ε).eval (SepQuery.oracleOf (fun y _ => sep y))
    out ∈ K ∧ ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ out + ε * √(c ⬝ᵥ c) := by
  have hopt := isWeakOptimizationOracle_optOfSep hK (isWeakSeparationOracle_of_strong hsep)
  refine ⟨?_, hopt.le_opt hε⟩
  unfold optProgramOfSep
  split_ifs with hc0
  · simpa only [Cslib.FreeM.eval_pure] using hK.center_mem
  · set T := bisectionSteps R ε
    set N := ellipsoidSteps (Fintype.card ι) r R ε
    set η := sepTol r R ε
    suffices h : ∀ (k : ℕ) (lo hi : ℝ) (best : ι → ℝ), best ∈ K →
        (binarySearchOptLoop a₀ R c η N k lo hi best).eval
          (SepQuery.oracleOf (fun y _ => sep y)) ∈ K from
      h T _ _ a₀ hK.center_mem
    intro k
    induction k with
    | zero => intro _ _ best hbest; exact hbest
    | succ k ih =>
      intro lo hi best hbest
      rw [binarySearchOptLoop, Cslib.FreeM.eval_bind]
      cases hres : (ellipsoidFeasProgram a₀ R c ((lo + hi) / 2) η N).eval
          (SepQuery.oracleOf (fun y _ => sep y)) with
      | none => exact ih _ _ best hbest
      | some z =>
        refine ih _ _ z ?_
        rw [ellipsoidFeasProgram, Cslib.FreeM.eval_bind, eval_ellipsoidLoopProgram,
          Cslib.FreeM.eval_bind, eval_sepHalfspaceProgram, Cslib.FreeM.eval_pure] at hres
        have hph := isPromiseSeparationOracle_sepHalfspace
          (isPromiseSeparationOracle_of_strong hsep) hc0 ((lo + hi) / 2)
        cases hchk : sepHalfspace sep c ((lo + hi) / 2)
            (Cslib.Algorithms.Ellipsoid.run (sepHalfspace sep c ((lo + hi) / 2))
              ((R ^ 2) • (1 : Matrix ι ι ℝ)) a₀ N).center with
        | none =>
          simp only [SepQuery.oracleOf, hchk] at hres
          cases hres
          exact (hph.mem_of_eq_none hchk).1
        | some a =>
          simp only [SepQuery.oracleOf, hchk] at hres
          cases hres

end SepToOpt

/-! ### : Linear Optimization to Separation via Polar Duality -/

section OptToSep

variable {ι : Type} [Fintype ι]

/-- Single-query `FreeM (OptQuery ι)` program separating `w` from the polar body
`polarBody ((· - a₀) '' K)` of a translated well-bounded convex body `B(a₀, r) ⊆ K ⊆ B(a₀, R)`. -/
noncomputable def sepPolarProgramOfOpt (a₀ : ι → ℝ) (r : ℝ) (w : ι → ℝ) (η : ℝ) :
    Cslib.FreeM (OptQuery ι) (Option (ι → ℝ)) :=
  open Classical in
  if (1 / r) ^ 2 < w ⬝ᵥ w then
    pure (some w)
  else do
    let δ := η * r ^ 2 / 2
    let x_opt ← OptQuery.ask w δ
    let x₀ := x_opt - a₀
    if 1 + δ / r < w ⬝ᵥ x₀ then
      pure (some x₀)
    else
      pure none

private lemma countQueries_sepPolarProgramOfOpt_le (oracle : {τ : Type} → OptQuery ι τ → τ)
    (a₀ : ι → ℝ) (r : ℝ) (w : ι → ℝ) (η : ℝ) :
    (sepPolarProgramOfOpt a₀ r w η).countQueries oracle ≤ 1 := by
  unfold sepPolarProgramOfOpt
  split_ifs
  · simp
  · rw [Cslib.FreeM.countQueries_bind, OptQuery.ask, Cslib.FreeM.countQueries_lift]
    dsimp only
    split_ifs <;> simp

/-- Turning a weak linear optimization oracle for `K` into a weak separation oracle for the polar
body `polarBody ((· - a₀) '' K)`, using at most one optimization query per separation query. -/
theorem isWeakSeparationOracle_sepPolarOfOpt {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K a₀ r R) {opt : (ι → ℝ) → ℝ → (ι → ℝ)}
    (hopt : IsWeakOptimizationOracle K opt) :
    IsWeakSeparationOracle (polarBody ((fun x => x - a₀) '' K))
      (fun w η => (sepPolarProgramOfOpt a₀ r w η).eval (OptQuery.oracleOf opt)) := by
  set K₀ : Set (ι → ℝ) := (fun x => x - a₀) '' K
  have hK₀ : IsWellBoundedConvexBody K₀ 0 r R := hK.translate_zero
  have hK₀pol : IsWellBoundedConvexBody (polarBody K₀) 0 R⁻¹ r⁻¹ := hK₀.polarBody
  have hr_pos : 0 < r := hK.inner_pos
  have hmain : ∀ (w : ι → ℝ) (η : ℝ), 0 < η →
      match (sepPolarProgramOfOpt a₀ r w η).eval (OptQuery.oracleOf opt) with
      | none => w ∈ ballExpansion (polarBody K₀) η
      | some a => a ≠ 0 ∧ ∀ v ∈ polarBody K₀, a ⬝ᵥ v ≤ a ⬝ᵥ w + η * √(a ⬝ᵥ a) := by
    intro w η hη
    unfold sepPolarProgramOfOpt
    split_ifs with hw_out
    · simp only [Cslib.FreeM.eval_pure]
      have hw_pos : 0 < w ⬝ᵥ w := lt_trans (sq_pos_of_pos (one_div_pos.mpr hr_pos)) hw_out
      have hw_ne : w ≠ 0 := fun h0 => by
        rw [h0, zero_dotProduct] at hw_pos
        exact lt_irrefl 0 hw_pos
      refine ⟨hw_ne, fun v hv => ?_⟩
      have hvR := hK₀pol.subset_outer hv
      rw [mem_closedEuclidBall, sub_zero] at hvR
      have hnv : √(v ⬝ᵥ v) ≤ r⁻¹ := by
        rw [← Real.sqrt_sq (inv_pos.mpr hr_pos).le]
        exact Real.sqrt_le_sqrt hvR
      have hnw : r⁻¹ < √(w ⬝ᵥ w) := by
        rw [← Real.sqrt_sq (inv_pos.mpr hr_pos).le]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        simpa only [one_div] using hw_out
      have hvw : w ⬝ᵥ v ≤ √(w ⬝ᵥ w) * r⁻¹ :=
        (dotProduct_le_sqrt_mul_sqrt w v).trans (mul_le_mul_of_nonneg_left hnv (Real.sqrt_nonneg _))
      have hww : √(w ⬝ᵥ w) * r⁻¹ < w ⬝ᵥ w := by
        have h1 : √(w ⬝ᵥ w) * r⁻¹ < √(w ⬝ᵥ w) * √(w ⬝ᵥ w) :=
          mul_lt_mul_of_pos_left hnw (Real.sqrt_pos.mpr hw_pos)
        rwa [Real.mul_self_sqrt hw_pos.le] at h1
      have hnn : 0 ≤ η * √(w ⬝ᵥ w) := mul_nonneg hη.le (Real.sqrt_nonneg _)
      linarith
    · rw [Cslib.FreeM.eval_bind]
      set δ := η * r ^ 2 / 2 with hδ_def
      have hδ_pos : 0 < δ := by positivity
      set x_opt := opt w δ
      set x₀ := x_opt - a₀
      have heval_ask : (OptQuery.ask w δ).eval (OptQuery.oracleOf opt) = x_opt := rfl
      rw [heval_ask]
      have hw_le : w ⬝ᵥ w ≤ (1 / r) ^ 2 := not_lt.mp hw_out
      have hnw_le : √(w ⬝ᵥ w) ≤ 1 / r := by
        rw [← Real.sqrt_sq (one_div_pos.mpr hr_pos).le]
        exact Real.sqrt_le_sqrt hw_le
      obtain ⟨xK, hxK, hdist_x⟩ := hopt.mem_expansion (c := w) hδ_pos
      have hdist_x₀ : √((x₀ - (xK - a₀)) ⬝ᵥ (x₀ - (xK - a₀))) ≤ δ := by
        have hsub : x₀ - (xK - a₀) = -(xK - x_opt) := by simp only [x₀]; abel
        rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg, ← Real.sqrt_sq hδ_pos.le]
        exact Real.sqrt_le_sqrt hdist_x
      dsimp only
      split_ifs with hcut
      · simp only [Cslib.FreeM.eval_pure]
        change 1 + δ / r < w ⬝ᵥ x₀ at hcut
        have hx₀_ne : x₀ ≠ 0 := by
          intro h0
          rw [h0, dotProduct_zero] at hcut
          have : 0 < 1 + δ / r := by positivity
          linarith
        refine ⟨hx₀_ne, fun v hv => ?_⟩
        have hv_ball := hK₀pol.subset_outer hv
        rw [mem_closedEuclidBall, sub_zero] at hv_ball
        have hnv : √(v ⬝ᵥ v) ≤ r⁻¹ := by
          rw [← Real.sqrt_sq (inv_pos.mpr hr_pos).le]
          exact Real.sqrt_le_sqrt hv_ball
        have hvxK : v ⬝ᵥ (xK - a₀) ≤ 1 := hv (xK - a₀) ⟨xK, hxK, rfl⟩
        have hdiff : v ⬝ᵥ (x₀ - (xK - a₀)) ≤ δ / r := by
          calc v ⬝ᵥ (x₀ - (xK - a₀))
              ≤ √(v ⬝ᵥ v) * √((x₀ - (xK - a₀)) ⬝ᵥ (x₀ - (xK - a₀))) :=
                dotProduct_le_sqrt_mul_sqrt _ _
            _ ≤ r⁻¹ * δ := mul_le_mul hnv hdist_x₀ (Real.sqrt_nonneg _) (inv_pos.mpr hr_pos).le
            _ = δ / r := by rw [div_eq_inv_mul]
        have hvx₀ : x₀ ⬝ᵥ v ≤ 1 + δ / r := by
          rw [dotProduct_comm]
          have hsum : v ⬝ᵥ x₀ = v ⬝ᵥ (xK - a₀) + v ⬝ᵥ (x₀ - (xK - a₀)) := by
            rw [← dotProduct_add]
            congr 1
            abel
          linarith
        have hnn : 0 ≤ η * √(x₀ ⬝ᵥ x₀) := mul_nonneg hη.le (Real.sqrt_nonneg _)
        rw [dotProduct_comm x₀ w]
        linarith
      · simp only [Cslib.FreeM.eval_pure]
        have hwx₀ : w ⬝ᵥ x₀ ≤ 1 + δ / r := not_lt.mp hcut
        set t := 1 + 2 * δ / r with ht_def
        have ht_pos : 0 < t := by positivity
        refine ⟨t⁻¹ • w, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          rw [smul_dotProduct, smul_eq_mul]
          have hopt_x : w ⬝ᵥ x ≤ w ⬝ᵥ x_opt + δ * √(w ⬝ᵥ w) := hopt.le_opt (c := w) hδ_pos x hx
          have hwx : w ⬝ᵥ (x - a₀) ≤ t := by
            have h1 : w ⬝ᵥ (x - a₀) = w ⬝ᵥ x - w ⬝ᵥ a₀ := dotProduct_sub w x a₀
            have h2 : w ⬝ᵥ x₀ = w ⬝ᵥ x_opt - w ⬝ᵥ a₀ := dotProduct_sub w x_opt a₀
            have h3 : δ * √(w ⬝ᵥ w) ≤ δ / r := by
              calc δ * √(w ⬝ᵥ w) ≤ δ * (1 / r) := mul_le_mul_of_nonneg_left hnw_le hδ_pos.le
                _ = δ / r := by ring
            rw [ht_def, mul_div_assoc]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hwx (inv_pos.mpr ht_pos).le
          rwa [inv_mul_cancel₀ ht_pos.ne'] at hmul
        · have hsub : t⁻¹ • w - w = (-(2 * δ / r / t)) • w := by
            funext i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have ht_ne : t ≠ 0 := ht_pos.ne'
            rw [ht_def] at ht_ne ⊢
            field_simp
            ring
          rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
            neg_sq]
          have hfac : 2 * δ / r / t ≤ 2 * δ / r := by
            refine div_le_self (by positivity) ?_
            rw [ht_def]
            linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hδ_pos) hr_pos]
          have hnn1 : 0 ≤ 2 * δ / r / t := by positivity
          have hnn2 : 0 ≤ 2 * δ / r := by positivity
          have hsq1 : (2 * δ / r / t) ^ 2 ≤ (2 * δ / r) ^ 2 :=
            sq_le_sq' (by linarith) hfac
          calc (2 * δ / r / t) ^ 2 * (w ⬝ᵥ w)
              ≤ (2 * δ / r) ^ 2 * (1 / r) ^ 2 :=
                mul_le_mul hsq1 hw_le (dotProduct_self_nonneg w) (sq_nonneg _)
            _ = η ^ 2 := by
                rw [hδ_def]
                field_simp
  exact {
    mem_of_eq_none := fun {w η} hη h => by
      have hm := hmain w η hη
      rwa [h] at hm
    ne_zero_of_eq_some := fun {w a η} hη h => by
      have hm := hmain w η hη
      rw [h] at hm
      exact hm.1
    separates := fun {w a η} hη h => by
      have hm := hmain w η hη
      rw [h] at hm
      exact hm.2
  }

/-- `FreeM` effect handler translating `SepQuery ι` for the polar body into `OptQuery ι` for `K`. -/
noncomputable def sepPolarHandler (a₀ : ι → ℝ) (r : ℝ) :
    {τ : Type} → SepQuery ι τ → Cslib.FreeM (OptQuery ι) τ
  | _, .sep w η => sepPolarProgramOfOpt a₀ r w η

/-- Query-count bound for separating a point from `B(a₀, r) ⊆ K ⊆ B(a₀, R)` using a weak linear
optimization oracle via polar duality. -/
@[expose] noncomputable def sepQueryBound (n : ℕ) (r R ε : ℝ) : ℕ :=
  optQueryBound n R⁻¹ r⁻¹ (ε / (2 * R ^ 2))

variable [DecidableEq ι]

/-- **Reduction from weak separation to weak linear optimization via polar duality**: given
ball-sandwich parameters `a₀, r, R`, query point `y`, and tolerance `ε`, translates `y` by `-a₀`,
optimizes `y - a₀` over the polar body `(K - a₀)°` using `optProgramOfSep` lifted through
`sepPolarHandler`, and applies the bipolar theorem to certify either a separating hyperplane or
membership in `ballExpansion K ε`. -/
noncomputable def sepProgramOfOpt (a₀ : ι → ℝ) (r R : ℝ) (y : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (OptQuery ι) (Option (ι → ℝ)) :=
  open Classical in
  let y₀ := y - a₀
  if R ^ 2 < y₀ ⬝ᵥ y₀ then
    pure (some y₀)
  else if y₀ = 0 then
    pure none
  else do
    let ε_pol := ε / (2 * R ^ 2)
    let wstar ← (optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ y₀ ε_pol).liftM (sepPolarHandler a₀ r)
    if 1 + ε_pol * R < y₀ ⬝ᵥ wstar then
      pure (some wstar)
    else
      pure none

/-- **Query complexity of separation from linear optimization**: `sepProgramOfOpt` makes at most
`sepQueryBound (card ι) r R ε` linear optimization oracle queries against any oracle. -/
theorem countQueries_sepProgramOfOpt_le (oracle : {τ : Type} → OptQuery ι τ → τ)
    (a₀ : ι → ℝ) (r R : ℝ) (y : ι → ℝ) (ε : ℝ) :
    (sepProgramOfOpt a₀ r R y ε).countQueries oracle ≤
      sepQueryBound (Fintype.card ι) r R ε := by
  unfold sepProgramOfOpt sepQueryBound
  dsimp only
  split_ifs
  · simp
  · simp
  · rw [Cslib.FreeM.countQueries_bind]
    set w := ((optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ (y - a₀) (ε / (2 * R ^ 2))).liftM
      (sepPolarHandler a₀ r)).eval oracle
    have h1 : ((optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ (y - a₀) (ε / (2 * R ^ 2))).liftM
        (sepPolarHandler a₀ r)).countQueries oracle ≤
        1 * (optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ (y - a₀) (ε / (2 * R ^ 2))).countQueries
          (fun op => (sepPolarHandler a₀ r op).eval oracle) := by
      refine countQueries_liftM_le (sepPolarHandler a₀ r) oracle 1 ?_ _
      intro τ op
      cases op with
      | sep w η => exact countQueries_sepPolarProgramOfOpt_le oracle a₀ r w η
    rw [one_mul] at h1
    have h2 := countQueries_optProgramOfSep_le
      (fun op => (sepPolarHandler a₀ r op).eval oracle) (0 : ι → ℝ) R⁻¹ r⁻¹ (y - a₀)
      (ε / (2 * R ^ 2))
    have h3 : (if 1 + ε / (2 * R ^ 2) * R < (y - a₀) ⬝ᵥ w
        then (pure (some w) : Cslib.FreeM (OptQuery ι) (Option (ι → ℝ)))
        else pure none).countQueries oracle = 0 := by
      split_ifs <;> rfl
    rw [h3, Nat.add_zero]
    exact h1.trans h2

/-- **Correctness of weak separation from weak linear optimization**: for any well-bounded convex
body `B(a₀, r) ⊆ K ⊆ B(a₀, R)` and any weak linear optimization oracle `opt` for `K`, evaluating
`sepProgramOfOpt` against `opt` yields a weak separation oracle for `K`. -/
theorem isWeakSeparationOracle_sepOfOpt [Nonempty ι] {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K a₀ r R) {opt : (ι → ℝ) → ℝ → (ι → ℝ)}
    (hopt : IsWeakOptimizationOracle K opt) :
    IsWeakSeparationOracle K
      (fun y ε => (sepProgramOfOpt a₀ r R y ε).eval (OptQuery.oracleOf opt)) := by
  set K₀ : Set (ι → ℝ) := (fun x => x - a₀) '' K
  have hK₀ : IsWellBoundedConvexBody K₀ 0 r R := hK.translate_zero
  have hK₀pol : IsWellBoundedConvexBody (polarBody K₀) 0 R⁻¹ r⁻¹ := hK₀.polarBody
  have hR_pos : 0 < R := hK.outer_pos
  have hsep_pol : IsWeakSeparationOracle (polarBody K₀)
      (fun w η => (sepPolarProgramOfOpt a₀ r w η).eval (OptQuery.oracleOf opt)) :=
    isWeakSeparationOracle_sepPolarOfOpt hK hopt
  have hopt_pol : IsWeakOptimizationOracle (polarBody K₀)
      (fun c η => (optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ c η).eval
        (SepQuery.oracleOf
          (fun w η' => (sepPolarProgramOfOpt a₀ r w η').eval (OptQuery.oracleOf opt)))) :=
    isWeakOptimizationOracle_optOfSep hK₀pol hsep_pol
  have hmain : ∀ (y : ι → ℝ) (ε : ℝ), 0 < ε →
      match (sepProgramOfOpt a₀ r R y ε).eval (OptQuery.oracleOf opt) with
      | none => y ∈ ballExpansion K ε
      | some a => a ≠ 0 ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ a ⬝ᵥ y + ε * √(a ⬝ᵥ a) := by
    intro y ε hε
    unfold sepProgramOfOpt
    dsimp only
    set y₀ := y - a₀
    split_ifs with hy_out hy0
    · simp only [Cslib.FreeM.eval_pure]
      have hy₀_pos : 0 < y₀ ⬝ᵥ y₀ := lt_trans (sq_pos_of_pos hR_pos) hy_out
      have hy₀_ne : y₀ ≠ 0 := fun h0 => by
        rw [h0, zero_dotProduct] at hy₀_pos
        exact lt_irrefl _ hy₀_pos
      refine ⟨hy₀_ne, fun x hx => ?_⟩
      have hxR := hK.subset_outer hx
      rw [mem_closedEuclidBall] at hxR
      have hnx : √((x - a₀) ⬝ᵥ (x - a₀)) ≤ R := by
        rw [← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt hxR
      have hny : R < √(y₀ ⬝ᵥ y₀) := by
        rw [← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg R) hy_out
      have hdot : y₀ ⬝ᵥ (x - a₀) < y₀ ⬝ᵥ y₀ := by
        calc y₀ ⬝ᵥ (x - a₀)
            ≤ √(y₀ ⬝ᵥ y₀) * √((x - a₀) ⬝ᵥ (x - a₀)) := dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ √(y₀ ⬝ᵥ y₀) * R := mul_le_mul_of_nonneg_left hnx (Real.sqrt_nonneg _)
          _ < √(y₀ ⬝ᵥ y₀) * √(y₀ ⬝ᵥ y₀) := mul_lt_mul_of_pos_left hny (Real.sqrt_pos.mpr hy₀_pos)
          _ = y₀ ⬝ᵥ y₀ := Real.mul_self_sqrt hy₀_pos.le
      rw [dotProduct_sub, dotProduct_sub] at hdot
      have hnn : 0 ≤ ε * √(y₀ ⬝ᵥ y₀) := mul_nonneg hε.le (Real.sqrt_nonneg _)
      linarith
    · simp only [Cslib.FreeM.eval_pure]
      have hy_eq : y = a₀ := sub_eq_zero.mp hy0
      rw [hy_eq]
      exact subset_ballExpansion hK.center_mem
    · rw [Cslib.FreeM.eval_bind]
      set ε_pol := ε / (2 * R ^ 2) with hεp_def
      have hεp_pos : 0 < ε_pol := by positivity
      have heval_lift : ((optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ y₀ ε_pol).liftM
            (sepPolarHandler a₀ r)).eval (OptQuery.oracleOf opt) =
          (optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ y₀ ε_pol).eval
            (SepQuery.oracleOf
              (fun w η' => (sepPolarProgramOfOpt a₀ r w η').eval (OptQuery.oracleOf opt))) := by
        rw [eval_liftM_freeM]
        congr 1
        funext τ op
        cases op with
        | sep w η => rfl
      rw [heval_lift]
      set wstar := (optProgramOfSep (0 : ι → ℝ) R⁻¹ r⁻¹ y₀ ε_pol).eval
        (SepQuery.oracleOf
          (fun w η' => (sepPolarProgramOfOpt a₀ r w η').eval (OptQuery.oracleOf opt)))
      have hy₀_le : y₀ ⬝ᵥ y₀ ≤ R ^ 2 := not_lt.mp hy_out
      have hny₀_le : √(y₀ ⬝ᵥ y₀) ≤ R := by
        rw [← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt hy₀_le
      obtain ⟨w₀, hw₀_pol, hw_dist⟩ := hopt_pol.mem_expansion (c := y₀) hεp_pos
      have hw_norm : √((wstar - w₀) ⬝ᵥ (wstar - w₀)) ≤ ε_pol := by
        have hsub : wstar - w₀ = -(w₀ - wstar) := by abel
        rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg, ← Real.sqrt_sq hεp_pos.le]
        exact Real.sqrt_le_sqrt hw_dist
      split_ifs with hcut
      · simp only [Cslib.FreeM.eval_pure]
        have hw_ne : wstar ≠ 0 := by
          intro h0
          rw [h0, dotProduct_zero] at hcut
          have : 0 < 1 + ε_pol * R := by positivity
          linarith
        refine ⟨hw_ne, fun x hx => ?_⟩
        have hx₀K : x - a₀ ∈ K₀ := ⟨x, hx, rfl⟩
        have hx₀R := hK₀.subset_outer hx₀K
        rw [mem_closedEuclidBall, sub_zero] at hx₀R
        have hnx₀ : √((x - a₀) ⬝ᵥ (x - a₀)) ≤ R := by
          rw [← Real.sqrt_sq hR_pos.le]
          exact Real.sqrt_le_sqrt hx₀R
        have hw₀x : w₀ ⬝ᵥ (x - a₀) ≤ 1 := hw₀_pol (x - a₀) hx₀K
        have hdiff : (wstar - w₀) ⬝ᵥ (x - a₀) ≤ ε_pol * R :=
          (dotProduct_le_sqrt_mul_sqrt _ _).trans
            (mul_le_mul hw_norm hnx₀ (Real.sqrt_nonneg _) hεp_pos.le)
        have hwx : wstar ⬝ᵥ (x - a₀) ≤ 1 + ε_pol * R := by
          have : wstar ⬝ᵥ (x - a₀) = w₀ ⬝ᵥ (x - a₀) + (wstar - w₀) ⬝ᵥ (x - a₀) := by
            rw [sub_dotProduct]; ring
          linarith
        have hlt : wstar ⬝ᵥ (x - a₀) < wstar ⬝ᵥ y₀ := by
          rw [dotProduct_comm wstar y₀]; linarith
        rw [dotProduct_sub, dotProduct_sub] at hlt
        have hnn : 0 ≤ ε * √(wstar ⬝ᵥ wstar) := mul_nonneg hε.le (Real.sqrt_nonneg _)
        linarith
      · simp only [Cslib.FreeM.eval_pure]
        have hyw_le : y₀ ⬝ᵥ wstar ≤ 1 + ε_pol * R := not_lt.mp hcut
        set t := 1 + 2 * ε_pol * R with ht_def
        have ht_pos : 0 < t := by positivity
        have hx₀_bipolar : t⁻¹ • y₀ ∈ polarBody (polarBody K₀) := by
          intro w hw
          rw [smul_dotProduct, smul_eq_mul]
          have hopt_w := hopt_pol.le_opt (c := y₀) hεp_pos w hw
          have hyw : y₀ ⬝ᵥ w ≤ t := by
            have h1 : ε_pol * √(y₀ ⬝ᵥ y₀) ≤ ε_pol * R :=
              mul_le_mul_of_nonneg_left hny₀_le hεp_pos.le
            rw [ht_def]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hyw (inv_pos.mpr ht_pos).le
          rwa [inv_mul_cancel₀ ht_pos.ne'] at hmul
        rw [polarBody_polarBody hK₀.convex hK₀.isClosed hK₀.center_mem] at hx₀_bipolar
        obtain ⟨x_in, hx_inK, hx_eq⟩ := hx₀_bipolar
        refine ⟨x_in, hx_inK, ?_⟩
        have hdiff_eq : x_in - y = (-(2 * ε_pol * R / t)) • y₀ := by
          have hx_in_eq : x_in = a₀ + t⁻¹ • y₀ := by
            have h1 : x_in - a₀ = t⁻¹ • y₀ := hx_eq
            rw [← h1]
            abel
          funext i
          simp only [hx_in_eq, y₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have ht_ne : t ≠ 0 := ht_pos.ne'
          rw [ht_def] at ht_ne ⊢
          field_simp
          ring
        rw [hdiff_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
          neg_sq]
        have hfac : 2 * ε_pol * R / t ≤ 2 * ε_pol * R := by
          refine div_le_self (by positivity) ?_
          rw [ht_def]
          linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hεp_pos) hR_pos]
        have hnn1 : 0 ≤ 2 * ε_pol * R / t := by positivity
        have hnn2 : 0 ≤ 2 * ε_pol * R := by positivity
        have hsq1 : (2 * ε_pol * R / t) ^ 2 ≤ (2 * ε_pol * R) ^ 2 :=
          sq_le_sq' (by linarith) hfac
        calc (2 * ε_pol * R / t) ^ 2 * (y₀ ⬝ᵥ y₀)
            ≤ (2 * ε_pol * R) ^ 2 * R ^ 2 :=
              mul_le_mul hsq1 hy₀_le (dotProduct_self_nonneg y₀) (sq_nonneg _)
          _ = ε ^ 2 := by
              rw [hεp_def]
              field_simp
  exact {
    mem_of_eq_none := fun {y ε} hε h => by
      have hm := hmain y ε hε
      rwa [h] at hm
    ne_zero_of_eq_some := fun {y a ε} hε h => by
      have hm := hmain y ε hε
      rw [h] at hm
      exact hm.1
    separates := fun {y a ε} hε h => by
      have hm := hmain y ε hε
      rw [h] at hm
      exact hm.2
  }

end OptToSep

/-! ### : Rational Oracle Equivalence for Bounded Rational Convex Bodies -/

section RationalEquivalence

variable {ι : Type} [Fintype ι]

/-- Single-query adapter lifting a rational weak separation oracle into a real weak separation
query by rational approximation of the query point and tolerance. -/
noncomputable def sepProgramOfRationalSep (y : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (RationalSepQuery ι) (Option (ι → ℝ)) :=
  open Classical in
  if hε : 0 < ε then
    let q : ι → ℚ := Classical.choose (exists_ratCastVec_near y (half_pos hε))
    let εQ : ℚ := Classical.choose (exists_rat_btwn (half_pos hε))
    do
      let r ← RationalSepQuery.ask q εQ
      pure (r.map ratCastVec)
  else
    pure none

private lemma countQueries_sepProgramOfRationalSep_le
    (oracle : {τ : Type} → RationalSepQuery ι τ → τ) (y : ι → ℝ) (ε : ℝ) :
    (sepProgramOfRationalSep y ε).countQueries oracle ≤ 1 := by
  unfold sepProgramOfRationalSep
  split_ifs
  · dsimp only
    rw [Cslib.FreeM.countQueries_bind, RationalSepQuery.ask, Cslib.FreeM.countQueries_lift,
      Cslib.FreeM.countQueries_pure]
  · simp

/-- Evaluating `sepProgramOfRationalSep` against a rational weak separation oracle yields a real
weak separation oracle for `K`. -/
theorem isWeakSeparationOracle_of_rationalSep {K : Set (ι → ℝ)}
    {sepQ : (ι → ℚ) → ℚ → Option (ι → ℚ)} (hsepQ : IsRationalWeakSeparationOracle K sepQ) :
    IsWeakSeparationOracle K
      (fun y ε => (sepProgramOfRationalSep y ε).eval (RationalSepQuery.oracleOf sepQ)) := by
  have hmain : ∀ (y : ι → ℝ) (ε : ℝ), 0 < ε →
      match (sepProgramOfRationalSep y ε).eval (RationalSepQuery.oracleOf sepQ) with
      | none => y ∈ ballExpansion K ε
      | some a => a ≠ 0 ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ a ⬝ᵥ y + ε * √(a ⬝ᵥ a) := by
    intro y ε hε
    unfold sepProgramOfRationalSep
    rw [dite_eq_left hε]
    dsimp only
    rw [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    set q : ι → ℚ := Classical.choose (exists_ratCastVec_near y (half_pos hε))
    have hq_dist : (ratCastVec q - y) ⬝ᵥ (ratCastVec q - y) ≤ (ε / 2) ^ 2 :=
      Classical.choose_spec (exists_ratCastVec_near y (half_pos hε))
    have hq_norm : √((ratCastVec q - y) ⬝ᵥ (ratCastVec q - y)) ≤ ε / 2 := by
      rw [← Real.sqrt_sq (half_pos hε).le]
      exact Real.sqrt_le_sqrt hq_dist
    set εQ : ℚ := Classical.choose (exists_rat_btwn (half_pos hε))
    have hεQ_spec : (0 : ℝ) < (εQ : ℝ) ∧ (εQ : ℝ) < ε / 2 :=
      Classical.choose_spec (exists_rat_btwn (half_pos hε))
    have hεQ_pos : (0 : ℚ) < εQ := Rat.cast_pos.mp hεQ_spec.1
    change match (sepQ q εQ).map ratCastVec with
      | none => y ∈ ballExpansion K ε
      | some a => a ≠ 0 ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ a ⬝ᵥ y + ε * √(a ⬝ᵥ a)
    cases hres : sepQ q εQ with
    | none =>
      obtain ⟨x, hxK, hxq⟩ := hsepQ.mem_of_eq_none hεQ_pos hres
      have hxq_norm : √((x - ratCastVec q) ⬝ᵥ (x - ratCastVec q)) ≤ ε / 2 := by
        have h1 : √((x - ratCastVec q) ⬝ᵥ (x - ratCastVec q)) ≤ (εQ : ℝ) := by
          rw [← Real.sqrt_sq hεQ_spec.1.le]
          exact Real.sqrt_le_sqrt hxq
        exact h1.trans hεQ_spec.2.le
      refine ⟨x, hxK, ?_⟩
      have htri : √((x - y) ⬝ᵥ (x - y)) ≤ ε := by
        calc √((x - y) ⬝ᵥ (x - y))
            ≤ √((x - ratCastVec q) ⬝ᵥ (x - ratCastVec q)) +
                √((ratCastVec q - y) ⬝ᵥ (ratCastVec q - y)) :=
              sqrt_dotProduct_sub_le x (ratCastVec q) y
          _ ≤ ε / 2 + ε / 2 := add_le_add hxq_norm hq_norm
          _ = ε := add_halves ε
      have hnn : 0 ≤ √((x - y) ⬝ᵥ (x - y)) := Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by linarith) htri
      rwa [Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq
    | some a =>
      have ha_ne : a ≠ 0 := hsepQ.ne_zero_of_eq_some hεQ_pos hres
      have ha'_ne : ratCastVec a ≠ 0 := fun h0 => ha_ne (ratCastVec_injective (by simpa using h0))
      refine ⟨ha'_ne, fun x hxK => ?_⟩
      have hsep_x := hsepQ.separates hεQ_pos hres x hxK
      have hna_nn : 0 ≤ √(ratCastVec a ⬝ᵥ ratCastVec a) := Real.sqrt_nonneg _
      have hdiff : ratCastVec a ⬝ᵥ (ratCastVec q - y) ≤
          (ε / 2) * √(ratCastVec a ⬝ᵥ ratCastVec a) := by
        calc ratCastVec a ⬝ᵥ (ratCastVec q - y)
            ≤ √(ratCastVec a ⬝ᵥ ratCastVec a) *
                √((ratCastVec q - y) ⬝ᵥ (ratCastVec q - y)) := dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ √(ratCastVec a ⬝ᵥ ratCastVec a) * (ε / 2) :=
              mul_le_mul_of_nonneg_left hq_norm hna_nn
          _ = (ε / 2) * √(ratCastVec a ⬝ᵥ ratCastVec a) := mul_comm _ _
      have hsplit : ratCastVec a ⬝ᵥ ratCastVec q =
          ratCastVec a ⬝ᵥ y + ratCastVec a ⬝ᵥ (ratCastVec q - y) := by
        rw [dotProduct_sub]; ring
      have hεQ_mul : (εQ : ℝ) * √(ratCastVec a ⬝ᵥ ratCastVec a) ≤
          (ε / 2) * √(ratCastVec a ⬝ᵥ ratCastVec a) :=
        mul_le_mul_of_nonneg_right hεQ_spec.2.le hna_nn
      linarith
  exact {
    mem_of_eq_none := fun {y ε} hε h => by have hm := hmain y ε hε; rwa [h] at hm
    ne_zero_of_eq_some := fun {y a ε} hε h => by have hm := hmain y ε hε; rw [h] at hm; exact hm.1
    separates := fun {y a ε} hε h => by have hm := hmain y ε hε; rw [h] at hm; exact hm.2
  }

/-- Single-query adapter lifting a rational weak linear optimization oracle into a real weak linear
optimization query by rational approximation of the objective and tolerance. -/
noncomputable def optProgramOfRationalOpt (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (ε : ℝ) :
    Cslib.FreeM (RationalOptQuery ι) (ι → ℝ) :=
  open Classical in
  if h : 0 < ε ∧ c ≠ 0 then
    let normc := √(c ⬝ᵥ c)
    have hnormc : 0 < normc := Real.sqrt_pos.mpr (dotProduct_self_pos h.2)
    have hη_pos : 0 < min (normc / 2) (ε * normc / (8 * (|R| + ε + 1))) :=
      lt_min (half_pos hnormc) (div_pos (mul_pos h.1 hnormc) (by linarith [abs_nonneg R, h.1]))
    let cQ : ι → ℚ := Classical.choose (exists_ratCastVec_near c hη_pos)
    have hε4 : 0 < ε / 4 := div_pos h.1 (by norm_num)
    let εQ : ℚ := Classical.choose (exists_rat_btwn hε4)
    do
      let xQ ← RationalOptQuery.ask cQ εQ
      pure (ratCastVec xQ)
  else
    pure a₀

private lemma countQueries_optProgramOfRationalOpt_le
    (oracle : {τ : Type} → RationalOptQuery ι τ → τ)
    (a₀ : ι → ℝ) (R : ℝ) (c : ι → ℝ) (ε : ℝ) :
    (optProgramOfRationalOpt a₀ R c ε).countQueries oracle ≤ 1 := by
  unfold optProgramOfRationalOpt
  split_ifs
  · dsimp only
    rw [Cslib.FreeM.countQueries_bind, RationalOptQuery.ask, Cslib.FreeM.countQueries_lift,
      Cslib.FreeM.countQueries_pure]
  · simp

/-- Evaluating `optProgramOfRationalOpt` against a rational weak optimization oracle yields a real
weak optimization oracle for `K`. -/
theorem isWeakOptimizationOracle_of_rationalOpt {K : Set (ι → ℝ)} {a₀ : ι → ℝ} {r R : ℝ}
    (hK : IsWellBoundedConvexBody K a₀ r R) {optQ : (ι → ℚ) → ℚ → (ι → ℚ)}
    (hoptQ : IsRationalWeakOptimizationOracle K optQ) :
    IsWeakOptimizationOracle K
      (fun c ε => (optProgramOfRationalOpt a₀ R c ε).eval (RationalOptQuery.oracleOf optQ)) := by
  have hR_pos : 0 < R := hK.outer_pos
  have hmain : ∀ (c : ι → ℝ) (ε : ℝ), 0 < ε →
      let out := (optProgramOfRationalOpt a₀ R c ε).eval (RationalOptQuery.oracleOf optQ)
      out ∈ ballExpansion K ε ∧ ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ out + ε * √(c ⬝ᵥ c) := by
    intro c ε hε
    by_cases hc0 : c = 0
    · unfold optProgramOfRationalOpt
      rw [dite_eq_right (by simp [hc0])]
      simp only [Cslib.FreeM.eval_pure]
      refine ⟨subset_ballExpansion hK.center_mem, fun x _ => ?_⟩
      simp [hc0]
    · have hcond : 0 < ε ∧ c ≠ 0 := ⟨hε, hc0⟩
      unfold optProgramOfRationalOpt
      rw [dite_eq_left hcond]
      dsimp only
      rw [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
      set normc := √(c ⬝ᵥ c) with hnormc_def
      have hnormc : 0 < normc := Real.sqrt_pos.mpr (dotProduct_self_pos hc0)
      set η := min (normc / 2) (ε * normc / (8 * (|R| + ε + 1))) with hη_def
      have hη_pos : 0 < η :=
        lt_min (half_pos hnormc) (div_pos (mul_pos hε hnormc) (by linarith [abs_nonneg R]))
      set cQ : ι → ℚ := Classical.choose (exists_ratCastVec_near c hη_pos)
      have hcQ_dist : (ratCastVec cQ - c) ⬝ᵥ (ratCastVec cQ - c) ≤ η ^ 2 :=
        Classical.choose_spec (exists_ratCastVec_near c hη_pos)
      have hcQ_norm : √((ratCastVec cQ - c) ⬝ᵥ (ratCastVec cQ - c)) ≤ η := by
        rw [← Real.sqrt_sq hη_pos.le]
        exact Real.sqrt_le_sqrt hcQ_dist
      have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
      set εQ : ℚ := Classical.choose (exists_rat_btwn hε4)
      have hεQ_spec : (0 : ℝ) < (εQ : ℝ) ∧ (εQ : ℝ) < ε / 4 :=
        Classical.choose_spec (exists_rat_btwn hε4)
      have hεQ_pos : (0 : ℚ) < εQ := Rat.cast_pos.mp hεQ_spec.1
      change ratCastVec (optQ cQ εQ) ∈ ballExpansion K ε ∧
        ∀ x ∈ K, c ⬝ᵥ x ≤ c ⬝ᵥ ratCastVec (optQ cQ εQ) + ε * √(c ⬝ᵥ c)
      have hxQ_exp := hoptQ.mem_expansion (c := cQ) hεQ_pos
      refine ⟨ballExpansion_mono hεQ_spec.1.le (by linarith) hxQ_exp, fun x hxK => ?_⟩
      obtain ⟨x₁, hx₁K, hx₁_dist⟩ := hxQ_exp
      have hx₁_norm : √((x₁ - ratCastVec (optQ cQ εQ)) ⬝ᵥ (x₁ - ratCastVec (optQ cQ εQ))) ≤
          (εQ : ℝ) := by
        rw [← Real.sqrt_sq hεQ_spec.1.le]
        exact Real.sqrt_le_sqrt hx₁_dist
      have hx_ball : √((x - a₀) ⬝ᵥ (x - a₀)) ≤ R := by
        rw [← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt (hK.subset_outer hxK)
      have hx₁_ball : √((a₀ - x₁) ⬝ᵥ (a₀ - x₁)) ≤ R := by
        have hsub : a₀ - x₁ = -(x₁ - a₀) := by abel
        rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg, ← Real.sqrt_sq hR_pos.le]
        exact Real.sqrt_le_sqrt (hK.subset_outer hx₁K)
      have hdiam : √((x - ratCastVec (optQ cQ εQ)) ⬝ᵥ (x - ratCastVec (optQ cQ εQ))) ≤
          2 * (|R| + ε + 1) := by
        have h1 := sqrt_dotProduct_sub_le x x₁ (ratCastVec (optQ cQ εQ))
        have h2 := sqrt_dotProduct_sub_le x a₀ x₁
        have hR_le : R ≤ |R| := le_abs_self R
        linarith
      have hcQ_size : √(ratCastVec cQ ⬝ᵥ ratCastVec cQ) ≤ (3 / 2 : ℝ) * normc := by
        have hsum : ratCastVec cQ = (ratCastVec cQ - c) + c := by abel
        have htri : √(ratCastVec cQ ⬝ᵥ ratCastVec cQ) ≤
            √((ratCastVec cQ - c) ⬝ᵥ (ratCastVec cQ - c)) + normc := by
          conv_lhs => rw [hsum]
          exact sqrt_dotProduct_add_le (ratCastVec cQ - c) c
        have hη1 : η ≤ normc / 2 := min_le_left _ _
        linarith
      have hopt_le := hoptQ.le_opt (c := cQ) hεQ_pos x hxK
      have herr1 : (εQ : ℝ) * √(ratCastVec cQ ⬝ᵥ ratCastVec cQ) ≤ (3 / 8 : ℝ) * ε * normc := by
        calc (εQ : ℝ) * √(ratCastVec cQ ⬝ᵥ ratCastVec cQ)
            ≤ (ε / 4) * ((3 / 2 : ℝ) * normc) :=
              mul_le_mul hεQ_spec.2.le hcQ_size (Real.sqrt_nonneg _) hε4.le
          _ = (3 / 8 : ℝ) * ε * normc := by ring
      have hη2 : η ≤ ε * normc / (8 * (|R| + ε + 1)) := min_le_right _ _
      have herr2 : (c - ratCastVec cQ) ⬝ᵥ (x - ratCastVec (optQ cQ εQ)) ≤
          (1 / 4 : ℝ) * ε * normc := by
        have hsub_neg : (c - ratCastVec cQ) ⬝ᵥ (c - ratCastVec cQ) =
            (ratCastVec cQ - c) ⬝ᵥ (ratCastVec cQ - c) := by
          rw [show c - ratCastVec cQ = -(ratCastVec cQ - c) by abel, neg_dotProduct,
            dotProduct_neg, neg_neg]
        have hden_pos : 0 < |R| + ε + 1 := by linarith [abs_nonneg R]
        calc (c - ratCastVec cQ) ⬝ᵥ (x - ratCastVec (optQ cQ εQ))
            ≤ √((c - ratCastVec cQ) ⬝ᵥ (c - ratCastVec cQ)) *
                √((x - ratCastVec (optQ cQ εQ)) ⬝ᵥ (x - ratCastVec (optQ cQ εQ))) :=
              dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ η * (2 * (|R| + ε + 1)) := by
              rw [hsub_neg]
              exact mul_le_mul hcQ_norm hdiam (Real.sqrt_nonneg _) hη_pos.le
          _ ≤ (ε * normc / (8 * (|R| + ε + 1))) * (2 * (|R| + ε + 1)) :=
              mul_le_mul_of_nonneg_right hη2 (by linarith)
          _ = (1 / 4 : ℝ) * ε * normc := by field_simp; ring
      have hdecomp : c ⬝ᵥ x - c ⬝ᵥ ratCastVec (optQ cQ εQ) =
          (ratCastVec cQ ⬝ᵥ x - ratCastVec cQ ⬝ᵥ ratCastVec (optQ cQ εQ)) +
            (c - ratCastVec cQ) ⬝ᵥ (x - ratCastVec (optQ cQ εQ)) := by
        simp only [sub_dotProduct, dotProduct_sub]
        ring
      have hε_normc_pos : 0 ≤ ε * normc := mul_nonneg hε.le hnormc.le
      rw [← hnormc_def]
      linarith
  exact {
    mem_expansion := fun hε => (hmain _ _ hε).1
    le_opt := fun hε => (hmain _ _ hε).2
  }

/-- `FreeM` effect handler translating `SepQuery ι` into `RationalSepQuery ι` (1 query per call). -/
noncomputable def sepRationalHandler :
    {τ : Type} → SepQuery ι τ → Cslib.FreeM (RationalSepQuery ι) τ
  | _, .sep y ε => sepProgramOfRationalSep y ε

/-- `FreeM` effect handler translating `OptQuery ι` into `RationalOptQuery ι` (1 query per call). -/
noncomputable def optRationalHandler (a₀ : ι → ℝ) (R : ℝ) :
    {τ : Type} → OptQuery ι τ → Cslib.FreeM (RationalOptQuery ι) τ
  | _, .opt c ε => optProgramOfRationalOpt a₀ R c ε

variable [DecidableEq ι]

/-- **Rational optimization from rational separation**: solves rational weak linear optimization on
a well-bounded rational convex body `B(a₀, r) ⊆ K ⊆ B(a₀, R)` using at most
`optQueryBound (card ι) r R (ε / 2)` rational separation oracle queries. -/
noncomputable def rationalOptProgramOfRationalSep (a₀ : ι → ℚ) (r R : ℚ) (c : ι → ℚ) (ε : ℚ) :
    Cslib.FreeM (RationalSepQuery ι) (ι → ℚ) :=
  open Classical in
  if hε : 0 < (ε : ℝ) then do
    let x_real ← (optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c)
      ((ε : ℝ) / 2)).liftM sepRationalHandler
    pure (Classical.choose (exists_ratCastVec_near x_real (half_pos hε)))
  else
    pure a₀

/-- Query complexity bound for `rationalOptProgramOfRationalSep`. -/
theorem countQueries_rationalOptProgramOfRationalSep_le
    (oracle : {τ : Type} → RationalSepQuery ι τ → τ)
    (a₀ : ι → ℚ) (r R : ℚ) (c : ι → ℚ) (ε : ℚ) :
    (rationalOptProgramOfRationalSep a₀ r R c ε).countQueries oracle ≤
      optQueryBound (Fintype.card ι) (r : ℝ) (R : ℝ) ((ε : ℝ) / 2) := by
  unfold rationalOptProgramOfRationalSep
  split_ifs
  · rw [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, Nat.add_zero]
    have h1 : ((optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c)
          ((ε : ℝ) / 2)).liftM sepRationalHandler).countQueries oracle ≤
        1 * (optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c)
          ((ε : ℝ) / 2)).countQueries (fun op => (sepRationalHandler op).eval oracle) := by
      refine countQueries_liftM_le sepRationalHandler oracle 1 ?_ _
      intro τ op
      cases op with
      | sep y η => exact countQueries_sepProgramOfRationalSep_le oracle y η
    rw [one_mul] at h1
    exact h1.trans (countQueries_optProgramOfSep_le _ _ _ _ _ _)
  · simp

/-- **Correctness of rational optimization from rational separation**: evaluating
`rationalOptProgramOfRationalSep` against a rational weak separation oracle yields a rational weak
linear optimization oracle for `K`. -/
theorem isRationalWeakOptimizationOracle_of_rationalSep [Nonempty ι] {K : Set (ι → ℝ)}
    {a₀ : ι → ℚ} {r R : ℚ} (hK : IsWellBoundedRationalConvexBody K a₀ r R)
    {sepQ : (ι → ℚ) → ℚ → Option (ι → ℚ)} (hsepQ : IsRationalWeakSeparationOracle K sepQ) :
    IsRationalWeakOptimizationOracle K
      (fun c ε => (rationalOptProgramOfRationalSep a₀ r R c ε).eval
        (RationalSepQuery.oracleOf sepQ)) := by
  have hsep_real : IsWeakSeparationOracle K
      (fun y η => (sepProgramOfRationalSep y η).eval (RationalSepQuery.oracleOf sepQ)) :=
    isWeakSeparationOracle_of_rationalSep hsepQ
  have hopt_real := isWeakOptimizationOracle_optOfSep hK hsep_real
  have hmain : ∀ (c : ι → ℚ) (ε : ℚ), 0 < ε →
      let out := (rationalOptProgramOfRationalSep a₀ r R c ε).eval
        (RationalSepQuery.oracleOf sepQ)
      ratCastVec out ∈ ballExpansion K (ε : ℝ) ∧
        ∀ x ∈ K, ratCastVec c ⬝ᵥ x ≤
          ratCastVec c ⬝ᵥ ratCastVec out + (ε : ℝ) * √(ratCastVec c ⬝ᵥ ratCastVec c) := by
    intro c ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    unfold rationalOptProgramOfRationalSep
    rw [dite_eq_left hεR, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    have heval_lift : ((optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c)
          ((ε : ℝ) / 2)).liftM sepRationalHandler).eval (RationalSepQuery.oracleOf sepQ) =
        (optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c) ((ε : ℝ) / 2)).eval
          (SepQuery.oracleOf
            (fun y η => (sepProgramOfRationalSep y η).eval (RationalSepQuery.oracleOf sepQ))) := by
      rw [eval_liftM_freeM]
      congr 1
      funext τ op
      cases op with
      | sep y η => rfl
    set x_real := ((optProgramOfSep (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec c)
      ((ε : ℝ) / 2)).liftM sepRationalHandler).eval (RationalSepQuery.oracleOf sepQ)
    set xQ : ι → ℚ := Classical.choose (exists_ratCastVec_near x_real (half_pos hεR))
    have hxQ_dist : (ratCastVec xQ - x_real) ⬝ᵥ (ratCastVec xQ - x_real) ≤ ((ε : ℝ) / 2) ^ 2 :=
      Classical.choose_spec (exists_ratCastVec_near x_real (half_pos hεR))
    have hxQ_norm : √((ratCastVec xQ - x_real) ⬝ᵥ (ratCastVec xQ - x_real)) ≤ (ε : ℝ) / 2 := by
      rw [← Real.sqrt_sq (half_pos hεR).le]
      exact Real.sqrt_le_sqrt hxQ_dist
    have hx_exp : x_real ∈ ballExpansion K ((ε : ℝ) / 2) := by
      rw [heval_lift]
      exact hopt_real.mem_expansion (half_pos hεR)
    have hx_opt : ∀ x ∈ K, ratCastVec c ⬝ᵥ x ≤
        ratCastVec c ⬝ᵥ x_real + ((ε : ℝ) / 2) * √(ratCastVec c ⬝ᵥ ratCastVec c) := by
      rw [heval_lift]
      exact hopt_real.le_opt (half_pos hεR)
    refine ⟨?_, fun x hxK => ?_⟩
    · obtain ⟨xK, hxK, hxK_dist⟩ := hx_exp
      have hxK_norm : √((xK - x_real) ⬝ᵥ (xK - x_real)) ≤ (ε : ℝ) / 2 := by
        rw [← Real.sqrt_sq (half_pos hεR).le]
        exact Real.sqrt_le_sqrt hxK_dist
      have hsub_sym : (x_real - ratCastVec xQ) ⬝ᵥ (x_real - ratCastVec xQ) =
          (ratCastVec xQ - x_real) ⬝ᵥ (ratCastVec xQ - x_real) := by
        rw [show x_real - ratCastVec xQ = -(ratCastVec xQ - x_real) by abel, neg_dotProduct,
          dotProduct_neg, neg_neg]
      refine ⟨xK, hxK, ?_⟩
      have htri : √((xK - ratCastVec xQ) ⬝ᵥ (xK - ratCastVec xQ)) ≤ (ε : ℝ) := by
        calc √((xK - ratCastVec xQ) ⬝ᵥ (xK - ratCastVec xQ))
            ≤ √((xK - x_real) ⬝ᵥ (xK - x_real)) +
                √((x_real - ratCastVec xQ) ⬝ᵥ (x_real - ratCastVec xQ)) :=
              sqrt_dotProduct_sub_le xK x_real (ratCastVec xQ)
          _ ≤ (ε : ℝ) / 2 + (ε : ℝ) / 2 := by
              rw [hsub_sym]; exact add_le_add hxK_norm hxQ_norm
          _ = (ε : ℝ) := add_halves _
      have hnn : 0 ≤ √((xK - ratCastVec xQ) ⬝ᵥ (xK - ratCastVec xQ)) := Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by linarith) htri
      rwa [Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq
    · have h1 := hx_opt x hxK
      have hsub_sym : (x_real - ratCastVec xQ) ⬝ᵥ (x_real - ratCastVec xQ) =
          (ratCastVec xQ - x_real) ⬝ᵥ (ratCastVec xQ - x_real) := by
        rw [show x_real - ratCastVec xQ = -(ratCastVec xQ - x_real) by abel, neg_dotProduct,
          dotProduct_neg, neg_neg]
      have hdiff : ratCastVec c ⬝ᵥ (x_real - ratCastVec xQ) ≤
          ((ε : ℝ) / 2) * √(ratCastVec c ⬝ᵥ ratCastVec c) := by
        calc ratCastVec c ⬝ᵥ (x_real - ratCastVec xQ)
            ≤ √(ratCastVec c ⬝ᵥ ratCastVec c) *
                √((x_real - ratCastVec xQ) ⬝ᵥ (x_real - ratCastVec xQ)) :=
              dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ √(ratCastVec c ⬝ᵥ ratCastVec c) * ((ε : ℝ) / 2) := by
              rw [hsub_sym]
              exact mul_le_mul_of_nonneg_left hxQ_norm (Real.sqrt_nonneg _)
          _ = ((ε : ℝ) / 2) * √(ratCastVec c ⬝ᵥ ratCastVec c) := mul_comm _ _
      have hsplit : ratCastVec c ⬝ᵥ x_real =
          ratCastVec c ⬝ᵥ ratCastVec xQ + ratCastVec c ⬝ᵥ (x_real - ratCastVec xQ) := by
        rw [dotProduct_sub]; ring
      linarith
  exact {
    mem_expansion := fun hε => (hmain _ _ hε).1
    le_opt := fun hε => (hmain _ _ hε).2
  }

/-- **Rational separation from rational linear optimization**: solves rational weak separation on
a well-bounded rational convex body `B(a₀, r) ⊆ K ⊆ B(a₀, R)` via polar duality using at most
`sepQueryBound (card ι) r R (ε / 2)` rational linear optimization oracle queries. -/
noncomputable def rationalSepProgramOfRationalOpt (a₀ : ι → ℚ) (r R : ℚ) (y : ι → ℚ) (ε : ℚ) :
    Cslib.FreeM (RationalOptQuery ι) (Option (ι → ℚ)) :=
  open Classical in
  if hε : 0 < (ε : ℝ) then do
    let res ← (sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y)
      ((ε : ℝ) / 2)).liftM (optRationalHandler (ratCastVec a₀) (R : ℝ))
    pure <| match res with
      | none => none
      | some a =>
        if ha : a = 0 then
          none
        else
          let u : ι → ℝ := (√(a ⬝ᵥ a))⁻¹ • a
          let D : ℝ := |(R : ℝ)| +
            √((ratCastVec y - ratCastVec a₀) ⬝ᵥ (ratCastVec y - ratCastVec a₀)) + 1
          have hD : 0 < D := by
            have := abs_nonneg (R : ℝ)
            have := Real.sqrt_nonneg
              ((ratCastVec y - ratCastVec a₀) ⬝ᵥ (ratCastVec y - ratCastVec a₀))
            linarith
          have hη_pos : 0 < min (1 / 4 : ℝ) ((ε : ℝ) / (8 * D)) :=
            lt_min (by norm_num) (div_pos hε (by linarith))
          some (Classical.choose (exists_ratCastVec_near u hη_pos))
  else
    pure none

/-- Query complexity bound for `rationalSepProgramOfRationalOpt`. -/
theorem countQueries_rationalSepProgramOfRationalOpt_le
    (oracle : {τ : Type} → RationalOptQuery ι τ → τ)
    (a₀ : ι → ℚ) (r R : ℚ) (y : ι → ℚ) (ε : ℚ) :
    (rationalSepProgramOfRationalOpt a₀ r R y ε).countQueries oracle ≤
      sepQueryBound (Fintype.card ι) (r : ℝ) (R : ℝ) ((ε : ℝ) / 2) := by
  unfold rationalSepProgramOfRationalOpt
  split_ifs
  · rw [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, Nat.add_zero]
    have h1 : ((sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y)
          ((ε : ℝ) / 2)).liftM (optRationalHandler (ratCastVec a₀) (R : ℝ))).countQueries oracle ≤
        1 * (sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y)
          ((ε : ℝ) / 2)).countQueries
          (fun op => (optRationalHandler (ratCastVec a₀) (R : ℝ) op).eval oracle) := by
      refine countQueries_liftM_le (optRationalHandler (ratCastVec a₀) (R : ℝ)) oracle 1 ?_ _
      intro τ op
      cases op with
      | opt c η => exact countQueries_optProgramOfRationalOpt_le oracle (ratCastVec a₀) (R : ℝ) c η
    rw [one_mul] at h1
    exact h1.trans (countQueries_sepProgramOfOpt_le _ _ _ _ _ _)
  · simp

/-- **Correctness of rational separation from rational linear optimization**: evaluating
`rationalSepProgramOfRationalOpt` against a rational weak linear optimization oracle yields a
rational weak separation oracle for `K`. -/
theorem isRationalWeakSeparationOracle_of_rationalOpt [Nonempty ι] {K : Set (ι → ℝ)}
    {a₀ : ι → ℚ} {r R : ℚ} (hK : IsWellBoundedRationalConvexBody K a₀ r R)
    {optQ : (ι → ℚ) → ℚ → (ι → ℚ)} (hoptQ : IsRationalWeakOptimizationOracle K optQ) :
    IsRationalWeakSeparationOracle K
      (fun y ε => (rationalSepProgramOfRationalOpt a₀ r R y ε).eval
        (RationalOptQuery.oracleOf optQ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := hK.outer_pos
  have hopt_real : IsWeakOptimizationOracle K
      (fun c η => (optProgramOfRationalOpt (ratCastVec a₀) (R : ℝ) c η).eval
        (RationalOptQuery.oracleOf optQ)) :=
    isWeakOptimizationOracle_of_rationalOpt hK hoptQ
  have hsep_real := isWeakSeparationOracle_sepOfOpt hK hopt_real
  have hmain : ∀ (y : ι → ℚ) (ε : ℚ), 0 < ε →
      match (rationalSepProgramOfRationalOpt a₀ r R y ε).eval
          (RationalOptQuery.oracleOf optQ) with
      | none => ratCastVec y ∈ ballExpansion K (ε : ℝ)
      | some aQ => aQ ≠ 0 ∧ ∀ x ∈ K,
          ratCastVec aQ ⬝ᵥ x ≤ ratCastVec aQ ⬝ᵥ ratCastVec y +
            (ε : ℝ) * √(ratCastVec aQ ⬝ᵥ ratCastVec aQ) := by
    intro y ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    unfold rationalSepProgramOfRationalOpt
    rw [dite_eq_left hεR, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    have heval_lift : ((sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y)
          ((ε : ℝ) / 2)).liftM (optRationalHandler (ratCastVec a₀) (R : ℝ))).eval
            (RationalOptQuery.oracleOf optQ) =
        (sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y) ((ε : ℝ) / 2)).eval
          (OptQuery.oracleOf
            (fun c η => (optProgramOfRationalOpt (ratCastVec a₀) (R : ℝ) c η).eval
              (RationalOptQuery.oracleOf optQ))) := by
      rw [eval_liftM_freeM]
      congr 1
      funext τ op
      cases op with
      | opt c η => rfl
    rw [heval_lift]
    cases hres : (sepProgramOfOpt (ratCastVec a₀) (r : ℝ) (R : ℝ) (ratCastVec y)
        ((ε : ℝ) / 2)).eval
          (OptQuery.oracleOf
            (fun c η => (optProgramOfRationalOpt (ratCastVec a₀) (R : ℝ) c η).eval
              (RationalOptQuery.oracleOf optQ))) with
    | none =>
      exact ballExpansion_mono (half_pos hεR).le (by linarith)
        (hsep_real.mem_of_eq_none (half_pos hεR) hres)
    | some a =>
      have ha_ne : a ≠ 0 := hsep_real.ne_zero_of_eq_some (half_pos hεR) hres
      dsimp only
      rw [dite_eq_right ha_ne]
      dsimp only
      set u : ι → ℝ := (√(a ⬝ᵥ a))⁻¹ • a
      have hna_pos : 0 < √(a ⬝ᵥ a) := Real.sqrt_pos.mpr (dotProduct_self_pos ha_ne)
      have hu_norm : √(u ⬝ᵥ u) = 1 := by
        rw [sqrt_dotProduct_smul, abs_of_pos (inv_pos.mpr hna_pos),
          inv_mul_cancel₀ hna_pos.ne']
      set D : ℝ := |(R : ℝ)| +
        √((ratCastVec y - ratCastVec a₀) ⬝ᵥ (ratCastVec y - ratCastVec a₀)) + 1 with hD_def
      have hD : 0 < D := by
        have := abs_nonneg (R : ℝ)
        have := Real.sqrt_nonneg
          ((ratCastVec y - ratCastVec a₀) ⬝ᵥ (ratCastVec y - ratCastVec a₀))
        linarith
      set η := min (1 / 4 : ℝ) ((ε : ℝ) / (8 * D)) with hη_def
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hεR (by linarith))
      set aQ : ι → ℚ := Classical.choose (exists_ratCastVec_near u hη_pos)
      have haQ_dist : (ratCastVec aQ - u) ⬝ᵥ (ratCastVec aQ - u) ≤ η ^ 2 :=
        Classical.choose_spec (exists_ratCastVec_near u hη_pos)
      have haQ_diff_norm : √((ratCastVec aQ - u) ⬝ᵥ (ratCastVec aQ - u)) ≤ η := by
        rw [← Real.sqrt_sq hη_pos.le]
        exact Real.sqrt_le_sqrt haQ_dist
      have haQ_norm_ge : (3 / 4 : ℝ) ≤ √(ratCastVec aQ ⬝ᵥ ratCastVec aQ) := by
        have htri : √(u ⬝ᵥ u) ≤
            √((u - ratCastVec aQ) ⬝ᵥ (u - ratCastVec aQ)) +
              √(ratCastVec aQ ⬝ᵥ ratCastVec aQ) := by
          have hsum : u = (u - ratCastVec aQ) + ratCastVec aQ := by abel
          conv_lhs => rw [hsum]
          exact sqrt_dotProduct_add_le (u - ratCastVec aQ) (ratCastVec aQ)
        have hsub_sym : (u - ratCastVec aQ) ⬝ᵥ (u - ratCastVec aQ) =
            (ratCastVec aQ - u) ⬝ᵥ (ratCastVec aQ - u) := by
          rw [show u - ratCastVec aQ = -(ratCastVec aQ - u) by abel, neg_dotProduct,
            dotProduct_neg, neg_neg]
        rw [hu_norm, hsub_sym] at htri
        have hη1 : η ≤ 1 / 4 := min_le_left _ _
        linarith
      have haQ_ne : aQ ≠ 0 := by
        intro h0
        rw [h0, ratCastVec_zero, zero_dotProduct, Real.sqrt_zero] at haQ_norm_ge
        linarith
      refine ⟨haQ_ne, fun x hxK => ?_⟩
      have hsep_a := hsep_real.separates (half_pos hεR) hres x hxK
      have hu_sep : u ⬝ᵥ (x - ratCastVec y) ≤ (ε : ℝ) / 2 := by
        simp only [u, smul_dotProduct, smul_eq_mul, dotProduct_sub]
        have hmul := mul_le_mul_of_nonneg_left (show a ⬝ᵥ x - a ⬝ᵥ ratCastVec y ≤
            ((ε : ℝ) / 2) * √(a ⬝ᵥ a) by linarith) (inv_pos.mpr hna_pos).le
        have hrhs : (√(a ⬝ᵥ a))⁻¹ * (((ε : ℝ) / 2) * √(a ⬝ᵥ a)) = (ε : ℝ) / 2 := by
          have hne : √(a ⬝ᵥ a) ≠ 0 := hna_pos.ne'
          field_simp
        linarith
      have hxy_norm : √((x - ratCastVec y) ⬝ᵥ (x - ratCastVec y)) ≤ D := by
        have htri := sqrt_dotProduct_sub_le x (ratCastVec a₀) (ratCastVec y)
        have hxR : √((x - ratCastVec a₀) ⬝ᵥ (x - ratCastVec a₀)) ≤ (R : ℝ) := by
          rw [← Real.sqrt_sq hR_pos.le]
          exact Real.sqrt_le_sqrt (hK.subset_outer hxK)
        have hsym : (ratCastVec a₀ - ratCastVec y) ⬝ᵥ (ratCastVec a₀ - ratCastVec y) =
            (ratCastVec y - ratCastVec a₀) ⬝ᵥ (ratCastVec y - ratCastVec a₀) := by
          rw [show ratCastVec a₀ - ratCastVec y = -(ratCastVec y - ratCastVec a₀) by abel,
            neg_dotProduct, dotProduct_neg, neg_neg]
        rw [hsym] at htri
        have hR_abs : (R : ℝ) ≤ |(R : ℝ)| := le_abs_self _
        rw [hD_def]
        linarith
      have hη2 : η ≤ (ε : ℝ) / (8 * D) := min_le_right _ _
      have herr : (ratCastVec aQ - u) ⬝ᵥ (x - ratCastVec y) ≤ (ε : ℝ) / 8 := by
        calc (ratCastVec aQ - u) ⬝ᵥ (x - ratCastVec y)
            ≤ √((ratCastVec aQ - u) ⬝ᵥ (ratCastVec aQ - u)) *
                √((x - ratCastVec y) ⬝ᵥ (x - ratCastVec y)) := dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ η * D := mul_le_mul haQ_diff_norm hxy_norm (Real.sqrt_nonneg _) hη_pos.le
          _ ≤ ((ε : ℝ) / (8 * D)) * D := mul_le_mul_of_nonneg_right hη2 hD.le
          _ = (ε : ℝ) / 8 := by field_simp
      have hdecomp : ratCastVec aQ ⬝ᵥ x - ratCastVec aQ ⬝ᵥ ratCastVec y =
          u ⬝ᵥ (x - ratCastVec y) + (ratCastVec aQ - u) ⬝ᵥ (x - ratCastVec y) := by
        simp only [sub_dotProduct, dotProduct_sub]
        ring
      have hε_bound : (5 / 8 : ℝ) * (ε : ℝ) ≤ (ε : ℝ) * √(ratCastVec aQ ⬝ᵥ ratCastVec aQ) := by
        have := mul_le_mul_of_nonneg_left haQ_norm_ge hεR.le
        linarith
      linarith
  exact {
    mem_of_eq_none := fun {y ε} hε h => by have hm := hmain y ε hε; rwa [h] at hm
    ne_zero_of_eq_some := fun {y a ε} hε h => by have hm := hmain y ε hε; rw [h] at hm; exact hm.1
    separates := fun {y a ε} hε h => by have hm := hmain y ε hε; rw [h] at hm; exact hm.2
  }

/-- **Polynomial-query equivalence of rational weak separation and linear optimization**: for any
well-bounded rational convex body `B(a₀, r) ⊆ K ⊆ B(a₀, R)`:
1. Any rational weak separation oracle for `K` compiles via binary search + ellipsoid to a rational
   weak linear optimization oracle using at most `optQueryBound (card ι) r R (ε / 2)` queries.
2. Any rational weak linear optimization oracle for `K` compiles via polar duality + ellipsoid to a
   rational weak separation oracle using at most `sepQueryBound (card ι) r R (ε / 2)` queries. -/
theorem equivalence_rationalWeakSeparation_rationalWeakOptimization [Nonempty ι]
    {K : Set (ι → ℝ)} {a₀ : ι → ℚ} {r R : ℚ} (hK : IsWellBoundedRationalConvexBody K a₀ r R) :
    (∀ sepQ : (ι → ℚ) → ℚ → Option (ι → ℚ), IsRationalWeakSeparationOracle K sepQ →
      IsRationalWeakOptimizationOracle K
        (fun c ε => (rationalOptProgramOfRationalSep a₀ r R c ε).eval
          (RationalSepQuery.oracleOf sepQ)) ∧
      ∀ c ε, (rationalOptProgramOfRationalSep a₀ r R c ε).countQueries
        (RationalSepQuery.oracleOf sepQ) ≤
        optQueryBound (Fintype.card ι) (r : ℝ) (R : ℝ) ((ε : ℝ) / 2)) ∧
    (∀ optQ : (ι → ℚ) → ℚ → (ι → ℚ), IsRationalWeakOptimizationOracle K optQ →
      IsRationalWeakSeparationOracle K
        (fun y ε => (rationalSepProgramOfRationalOpt a₀ r R y ε).eval
          (RationalOptQuery.oracleOf optQ)) ∧
      ∀ y ε, (rationalSepProgramOfRationalOpt a₀ r R y ε).countQueries
        (RationalOptQuery.oracleOf optQ) ≤
        sepQueryBound (Fintype.card ι) (r : ℝ) (R : ℝ) ((ε : ℝ) / 2)) :=
  ⟨fun _sepQ hsepQ => ⟨isRationalWeakOptimizationOracle_of_rationalSep hK hsepQ,
      fun c ε => countQueries_rationalOptProgramOfRationalSep_le _ a₀ r R c ε⟩,
   fun _optQ hoptQ => ⟨isRationalWeakSeparationOracle_of_rationalOpt hK hoptQ,
      fun y ε => countQueries_rationalSepProgramOfRationalOpt_le _ a₀ r R y ε⟩⟩

end RationalEquivalence

/-! ### : Concrete Non-Vacuity Witnesses (Unit Hypercube and Polar `ℓ₁` Ball) -/

section ConcreteWitnesses

/-- The `ℓ_∞` unit hypercube `[-1, 1]^ι` in `ι → ℝ`. -/
@[expose] def unitCube (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, |x i| ≤ 1}

/-- The `ℓ₁` unit ball `{y | ∑ i, |y i| ≤ 1}` in `ι → ℝ`. -/
@[expose] def l1UnitBall (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {y | ∑ i : ι, |y i| ≤ 1}

/-- The unit hypercube `[-1, 1]^ι` is a well-bounded rational convex body with center `0`, inner
radius `1`, and outer radius `card ι`. -/
theorem isWellBoundedRationalConvexBody_unitCube {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsWellBoundedRationalConvexBody (unitCube ι) 0 1 (Fintype.card ι : ℚ) where
  convex := by
    intro x hx y hy a b ha hb hab i
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
          (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  isClosed := by
    have heq : unitCube ι = ⋂ i : ι, {x : ι → ℝ | |x i| ≤ 1} := by
      ext x; simp [unitCube]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    exact (continuous_apply i).abs
  inner_pos := by norm_num
  outer_pos := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast hpos
  inner_subset := by
    intro x hx i
    rw [mem_closedEuclidBall, ratCastVec_zero, sub_zero] at hx
    have hi : (x i) ^ 2 ≤ x ⬝ᵥ x := by
      have hle := Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa only [sq, dotProduct] using hle
    have hsq : |x i| ^ 2 ≤ 1 ^ 2 := by
      rw [sq_abs]
      exact hi.trans (by simpa using hx)
    exact le_of_sq_le_sq hsq zero_le_one
  subset_outer := by
    intro x hx
    rw [mem_closedEuclidBall, ratCastVec_zero, sub_zero]
    have hsum : x ⬝ᵥ x ≤ (Fintype.card ι : ℝ) := by
      calc x ⬝ᵥ x = ∑ i : ι, |x i| ^ 2 := by
            simp only [dotProduct, ← sq, sq_abs]
        _ ≤ ∑ _i : ι, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |x i| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (x i)]) (hx i)
            simpa using h1
        _ = (Fintype.card ι : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := ι)
    have hsq : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℚ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact hsum.trans hsq

/-- The polar body of the `ℓ_∞` unit cube `[-1, 1]^ι` is the `ℓ₁` unit ball. -/
theorem polarBody_unitCube {ι : Type*} [Fintype ι] :
    polarBody (unitCube ι) = l1UnitBall ι := by
  ext y
  constructor
  · intro hy
    let x : ι → ℝ := fun i => if 0 ≤ y i then 1 else -1
    have hx : x ∈ unitCube ι := by
      intro i
      simp only [x]
      split_ifs <;> norm_num
    have hdot : y ⬝ᵥ x = ∑ i : ι, |y i| := by
      simp only [dotProduct, x]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    have hle := hy x hx
    rw [hdot] at hle
    exact hle
  · intro hy x hx
    calc y ⬝ᵥ x = ∑ i : ι, y i * x i := rfl
      _ ≤ ∑ i : ι, |y i * x i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ = ∑ i : ι, |y i| * |x i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : ι, |y i| * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
      _ = ∑ i : ι, |y i| := by simp only [mul_one]
      _ ≤ 1 := hy

/-- Explicit computable rational linear optimization oracle for the unit hypercube `[-1, 1]^ι`. -/
@[expose] def unitCubeRationalOpt {ι : Type*} (c : ι → ℚ) (_ε : ℚ) : ι → ℚ :=
  fun i => if 0 ≤ c i then 1 else -1

/-- `unitCubeRationalOpt` is a valid rational weak linear optimization oracle for `unitCube ι`. -/
theorem isRationalWeakOptimizationOracle_unitCubeRationalOpt {ι : Type*} [Fintype ι] :
    IsRationalWeakOptimizationOracle (unitCube ι) (unitCubeRationalOpt (ι := ι)) where
  mem_expansion {c _ε} _ := by
    refine subset_ballExpansion ?_
    intro i
    simp only [ratCastVec, unitCubeRationalOpt]
    split_ifs <;> norm_num
  le_opt {c ε} hε x hx := by
    have hle : ratCastVec c ⬝ᵥ x ≤ ratCastVec c ⬝ᵥ ratCastVec (unitCubeRationalOpt c ε) := by
      simp only [dotProduct, ratCastVec, unitCubeRationalOpt]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · have h0 : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast h
        have hx1 : x i ≤ 1 := (le_abs_self (x i)).trans (hx i)
        have := mul_le_mul_of_nonneg_left hx1 h0
        simpa using this
      · have h0 : (c i : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
        have hx1 : -1 ≤ x i := (abs_le.mp (hx i)).1
        have := mul_le_mul_of_nonpos_left hx1 h0
        simpa using this
    have hnn : 0 ≤ (ε : ℝ) * √(ratCastVec c ⬝ᵥ ratCastVec c) :=
      mul_nonneg (Rat.cast_pos.mpr hε).le (Real.sqrt_nonneg _)
    linarith

/-- Explicit computable rational separation oracle for `unitCube (Fin n)`: returns the first
violated coordinate normal `±e_i`, or `none` if all coordinates satisfy `|y i| ≤ 1`. -/
@[expose] def unitCubeRationalSep {n : ℕ} (y : Fin n → ℚ) (_ε : ℚ) : Option (Fin n → ℚ) :=
  match (List.finRange n).find? (fun i => decide (1 < |y i|)) with
  | none => none
  | some i => some (Pi.single i (if 0 ≤ y i then 1 else -1))

/-- `unitCubeRationalSep` is a valid rational weak separation oracle for `unitCube (Fin n)`. -/
theorem isRationalWeakSeparationOracle_unitCubeRationalSep {n : ℕ} :
    IsRationalWeakSeparationOracle (unitCube (Fin n)) (unitCubeRationalSep (n := n)) where
  mem_of_eq_none {y ε} _ h := by
    unfold unitCubeRationalSep at h
    cases hf : (List.finRange n).find? (fun i => decide (1 < |y i|)) with
    | some i => simp only [hf] at h; cases h
    | none =>
      refine subset_ballExpansion ?_
      intro i
      have hfalse := List.find?_eq_none.mp hf i (List.mem_finRange i)
      simp only [decide_eq_true_eq, not_lt] at hfalse
      have hcast : ((|y i| : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hfalse
      simpa only [ratCastVec, ← Rat.cast_abs] using hcast
  ne_zero_of_eq_some {y a ε} _ h := by
    unfold unitCubeRationalSep at h
    cases hf : (List.finRange n).find? (fun i => decide (1 < |y i|)) with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf] at h
      cases h
      intro h0
      have hi := congrFun h0 i
      simp only [Pi.single_eq_same, Pi.zero_apply] at hi
      split_ifs at hi <;> norm_num at hi
  separates {y a ε} hε h x hx := by
    unfold unitCubeRationalSep at h
    cases hf : (List.finRange n).find? (fun i => decide (1 < |y i|)) with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf] at h
      cases h
      have hgt_q : (1 : ℚ) < |y i| := by
        have := List.find?_some hf
        simpa only [decide_eq_true_eq] using this
      have hgt : (1 : ℝ) < |(y i : ℝ)| := by
        rw [← Rat.cast_abs]; exact_mod_cast hgt_q
      have hdot : ∀ v : Fin n → ℝ,
          ratCastVec (Pi.single i (if 0 ≤ y i then (1 : ℚ) else -1)) ⬝ᵥ v =
            (if 0 ≤ y i then (1 : ℝ) else -1) * v i := by
        intro v
        simp only [dotProduct, ratCastVec, Pi.single_apply]
        have hcast : ∀ j : Fin n,
            ((if j = i then (if 0 ≤ y i then (1 : ℚ) else -1) else 0 : ℚ) : ℝ) * v j =
              if j = i then (if 0 ≤ y i then (1 : ℝ) else -1) * v i else 0 := by
          intro j
          split_ifs <;> simp_all
        simp_rw [hcast]
        simp
      rw [hdot x, hdot (ratCastVec y)]
      have hlt : (if 0 ≤ y i then (1 : ℝ) else -1) * x i <
          (if 0 ≤ y i then (1 : ℝ) else -1) * ratCastVec y i := by
        simp only [ratCastVec]
        split_ifs with h0
        · have hy0 : (0 : ℝ) ≤ (y i : ℝ) := by exact_mod_cast h0
          rw [abs_of_nonneg hy0] at hgt
          have hx1 : x i ≤ 1 := (le_abs_self (x i)).trans (hx i)
          linarith
        · have hy0 : (y i : ℝ) < 0 := by exact_mod_cast (not_le.mp h0)
          rw [abs_of_neg hy0] at hgt
          have hx1 : -1 ≤ x i := (abs_le.mp (hx i)).1
          linarith
      have hnn : 0 ≤ (ε : ℝ) * √(ratCastVec (Pi.single i (if 0 ≤ y i then (1 : ℚ) else -1)) ⬝ᵥ
          ratCastVec (Pi.single i (if 0 ≤ y i then (1 : ℚ) else -1))) :=
        mul_nonneg (Rat.cast_pos.mpr hε).le (Real.sqrt_nonneg _)
      linarith

/-- Non-vacuity witness: rational weak linear optimization from rational weak separation on the
2D unit square `[-1, 1]^2`. -/
theorem witness_unitCube_fin2_optFromSep :
    IsRationalWeakOptimizationOracle (unitCube (Fin 2))
      (fun c ε => (rationalOptProgramOfRationalSep (0 : Fin 2 → ℚ) 1 2 c ε).eval
        (RationalSepQuery.oracleOf unitCubeRationalSep)) ∧
    ∀ c ε, (rationalOptProgramOfRationalSep (0 : Fin 2 → ℚ) 1 2 c ε).countQueries
      (RationalSepQuery.oracleOf unitCubeRationalSep) ≤
      optQueryBound 2 1 2 ((ε : ℝ) / 2) := by
  simpa using (equivalence_rationalWeakSeparation_rationalWeakOptimization
    (isWellBoundedRationalConvexBody_unitCube (ι := Fin 2))).1
    unitCubeRationalSep isRationalWeakSeparationOracle_unitCubeRationalSep

/-- Non-vacuity witness: rational weak separation from rational weak linear optimization via polar
duality on the 2D unit square `[-1, 1]^2`. -/
theorem witness_unitCube_fin2_sepFromOpt :
    IsRationalWeakSeparationOracle (unitCube (Fin 2))
      (fun y ε => (rationalSepProgramOfRationalOpt (0 : Fin 2 → ℚ) 1 2 y ε).eval
        (RationalOptQuery.oracleOf unitCubeRationalOpt)) ∧
    ∀ y ε, (rationalSepProgramOfRationalOpt (0 : Fin 2 → ℚ) 1 2 y ε).countQueries
      (RationalOptQuery.oracleOf unitCubeRationalOpt) ≤
      sepQueryBound 2 1 2 ((ε : ℝ) / 2) := by
  simpa using (equivalence_rationalWeakSeparation_rationalWeakOptimization
    (isWellBoundedRationalConvexBody_unitCube (ι := Fin 2))).2
    unitCubeRationalOpt isRationalWeakOptimizationOracle_unitCubeRationalOpt

/-- Non-vacuity witness: strict volume contraction and Loewner–John determinant optimality for a
deep cut (`α = 1 / 4`) of the unit disk in `ℝ²`. -/
theorem witness_deepCut_loewnerJohn_fin2 :
    volume (Matrix.ellipsoid (deepCutShape (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (1 / 4))
        (deepCutCenter 1 0 ![1, 0] (1 / 4))) <
      ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card (Fin 2) : ℝ) + 1)))) *
        volume (Matrix.ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) ∧
    (deepCutShape (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (1 / 4)).det ≤
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have ha : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  refine ⟨volume_ellipsoid_deepCut_lt Matrix.PosDef.one ha 0 (by norm_num) (by norm_num), ?_⟩
  refine det_deepCutShape_le_of_subset Matrix.PosDef.one ha 0 (by norm_num) (by norm_num)
    Matrix.PosDef.one (d := 0) ?_
  exact Set.inter_subset_left

end ConcreteWitnesses

end Cslib.Algorithms.ConvexOptimization
