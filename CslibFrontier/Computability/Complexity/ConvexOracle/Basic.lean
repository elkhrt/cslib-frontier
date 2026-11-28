module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered Convex Bodies, Weak Validity, and Weak Membership Oracles

Geometric carriers and binary-encoded oracle query specifications for weak validity (`WVAL`) and
weak membership (`WMEM`) on well-bounded centered compact convex bodies in finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin m)`:

- Inner and outer Euclidean parallel bodies (`outerParallel`, `innerParallel`) and centered
  well-bounded convex bodies (`IsWellBoundedCenteredBody`).
- Binary-encoded query records (`WvalQuery`, `encWvalQuery`, `CenteredWmemInput`,
  `encCenteredWmemInput`) and admissibility predicates (`ValidWvalReply`, `ValidWmemReply`,
  `IsWvalOracleFor`).
- Unconditional existence of valid `WVAL` oracles on nonempty compact sets, construction from
  additive support-function approximations, base-case reductions in dimensions `0` and `1`, and
  sharpness counterexamples.
-/

public section

namespace CslibFrontier.Complexity

open Turing.MultiTapeTM
open scoped RealInnerProductSpace

/-- Embed a rational list `v : List ℚ` into `EuclideanSpace ℝ (Fin m)`, padding missing entries with
`0`. -/
@[expose] noncomputable def ratListToEuclid (m : ℕ) (v : List ℚ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ((v.getD i.1 0 : ℚ) : ℝ)

@[simp]
theorem ratListToEuclid_apply (m : ℕ) (v : List ℚ) (i : Fin m) :
    ratListToEuclid m v i = ((v.getD i.1 0 : ℚ) : ℝ) := rfl

/-- Outer parallel body `S(K, ε) = {x | ∃ z ∈ K, ‖x - z‖ ≤ ε}`. -/
@[expose] def outerParallel {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ z ∈ K, ‖x - z‖ ≤ ε}

/-- Inner parallel body `S(K, -ε) = {x | Metric.closedBall x ε ⊆ K}`. -/
@[expose] def innerParallel {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | Metric.closedBall x ε ⊆ K}

theorem subset_outerParallel {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {ε : ℝ} (hε : 0 ≤ ε) :
    K ⊆ outerParallel K ε :=
  fun x hx ↦ ⟨x, hx, by simpa using hε⟩

theorem innerParallel_subset {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {ε : ℝ} (hε : 0 ≤ ε) :
    innerParallel K ε ⊆ K :=
  fun _ hx ↦ hx (Metric.mem_closedBall_self hε)

/-- A *well-bounded centered convex body* `(K; m, a₀, r, R)` in `EuclideanSpace ℝ (Fin m)` is a
compact convex subset containing `closedBall a₀ r` and contained in `closedBall a₀ R` with
`0 < r ≤ R`. -/
structure IsWellBoundedCenteredBody {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) (r R : ℝ) : Prop where
  /-- Strictly positive inner radius. -/
  r_pos : 0 < r
  /-- Compatibility of inner and outer radii. -/
  r_le_R : r ≤ R
  /-- Compactness of `K`. -/
  isCompact : IsCompact K
  /-- Convexity of `K`. -/
  convex : Convex ℝ K
  /-- Inner Euclidean ball containment `B(a₀, r) ⊆ K`. -/
  ball_subset : Metric.closedBall a₀ r ⊆ K
  /-- Outer Euclidean ball containment `K ⊆ B(a₀, R)`. -/
  subset_ball : K ⊆ Metric.closedBall a₀ R

theorem IsWellBoundedCenteredBody.nonempty {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ}
    (h : IsWellBoundedCenteredBody K a₀ r R) : K.Nonempty :=
  ⟨a₀, h.ball_subset (Metric.mem_closedBall_self h.r_pos.le)⟩

/-- Positive witness for `IsWellBoundedCenteredBody`: any closed Euclidean ball of radius `r > 0`
is a well-bounded centered convex body with `R = r`. -/
theorem isWellBoundedCenteredBody_closedBall {m : ℕ} (a₀ : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    IsWellBoundedCenteredBody (Metric.closedBall a₀ r) a₀ r r where
  r_pos := hr
  r_le_R := le_rfl
  isCompact := isCompact_closedBall a₀ r
  convex := convex_closedBall a₀ r
  ball_subset := Set.Subset.refl _
  subset_ball := Set.Subset.refl _

/-- Negative sharpness witness for `IsWellBoundedCenteredBody`: no subset `K` satisfies
`IsWellBoundedCenteredBody K a₀ r R` when `R < r`. -/
theorem not_isWellBoundedCenteredBody_of_r_gt_R {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) {r R : ℝ} (hgt : R < r) :
    ¬ IsWellBoundedCenteredBody K a₀ r R :=
  fun h ↦ not_le_of_gt hgt h.r_le_R

/-- Query `(coeffs, rhs, tol)` to a weak-validity (`WVAL`) oracle. -/
@[ext]
structure WvalQuery where
  /-- Rational objective vector `c ∈ ℚ^m`. -/
  coeffs : List ℚ
  /-- Rational threshold `γ ∈ ℚ`. -/
  rhs : ℚ
  /-- Positive rational error tolerance `ε ∈ ℚ`. -/
  tol : ℚ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `WvalQuery`. -/
enc_structure encWvalQuery : WvalQuery where
  coeffs : (encList encRat),
  rhs : encRat,
  tol : encRat

/-- Input `(center, r, R, point, tol)` to the centered weak-membership (`WMEM`) problem; the ambient
dimension is `center.length`. -/
@[ext]
structure CenteredWmemInput where
  /-- Rational center `a₀ ∈ ℚ^m`, whose length specifies the ambient dimension `m`. -/
  center : List ℚ
  /-- Rational inner radius `r > 0`. -/
  r : ℚ
  /-- Rational outer radius `R ≥ r`. -/
  R : ℚ
  /-- Query point `y ∈ ℚ^m`. -/
  point : List ℚ
  /-- Positive rational membership tolerance `δ > 0`. -/
  tol : ℚ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `CenteredWmemInput`. -/
enc_structure encCenteredWmemInput : CenteredWmemInput where
  center : (encList encRat),
  r : encRat,
  R : encRat,
  point : (encList encRat),
  tol : encRat

/-- Relational specification of Grötschel–Lovász–Schrijver's Weak Validity Problem
: `true` asserts `∃ x ∈ S(K, ε), γ - ε ≤ ⟪c, x⟫`, whereas `false` asserts
`∀ x ∈ S(K, -ε), ⟪c, x⟫ ≤ γ + ε`.
-/
@[expose] def ValidWvalReply {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (c : List ℚ) (γ ε : ℚ) (b : Bool) : Prop :=
  if b then
    ∃ x ∈ outerParallel K (ε : ℝ), (γ : ℝ) - (ε : ℝ) ≤ ⟪ratListToEuclid m c, x⟫
  else
    ∀ x ∈ innerParallel K (ε : ℝ), ⟪ratListToEuclid m c, x⟫ ≤ (γ : ℝ) + (ε : ℝ)

theorem validWvalReply_true {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (c : List ℚ) (γ ε : ℚ) :
    ValidWvalReply K c γ ε true ↔
      ∃ x ∈ outerParallel K (ε : ℝ), (γ : ℝ) - (ε : ℝ) ≤ ⟪ratListToEuclid m c, x⟫ := Iff.rfl

theorem validWvalReply_false {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (c : List ℚ) (γ ε : ℚ) :
    ValidWvalReply K c γ ε false ↔
      ∀ x ∈ innerParallel K (ε : ℝ), ⟪ratListToEuclid m c, x⟫ ≤ (γ : ℝ) + (ε : ℝ) := Iff.rfl

/-- Relational specification of Grötschel–Lovász–Schrijver's Weak Membership Problem
: `true` asserts `y ∈ S(K, δ)`, whereas `false` asserts `y ∉ S(K, -δ)`.
-/
@[expose] def ValidWmemReply {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (y : List ℚ) (δ : ℚ) (b : Bool) : Prop :=
  if b then
    ratListToEuclid m y ∈ outerParallel K (δ : ℝ)
  else
    ratListToEuclid m y ∉ innerParallel K (δ : ℝ)

@[simp]
theorem validWmemReply_true {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (y : List ℚ) (δ : ℚ) :
    ValidWmemReply K y δ true ↔ ratListToEuclid m y ∈ outerParallel K (δ : ℝ) := Iff.rfl

@[simp]
theorem validWmemReply_false {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (y : List ℚ) (δ : ℚ) :
    ValidWmemReply K y δ false ↔ ratListToEuclid m y ∉ innerParallel K (δ : ℝ) := Iff.rfl

/-- An oracle language `A : Set (List Bool)` is a valid `WVAL` oracle for `K ⊆ ℝ^m` if every encoded
query `(c, γ, ε)` with `c.length = m` and `0 < ε` receives a `ValidWvalReply`. -/
@[expose] noncomputable def IsWvalOracleFor (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin m)))
    (A : Set (List Bool)) : Prop :=
  ∀ w : WvalQuery, w.coeffs.length = m → 0 < w.tol →
    ValidWvalReply K w.coeffs w.rhs w.tol (@decide (encWvalQuery w ∈ A) (Classical.propDecidable _))

/-- Any additive approximation `val` within `ε / 2` of the support function
`sup_{x ∈ K} ⟪c, x⟫` on a nonempty compact set `K` produces a `ValidWvalReply` via
`decide (γ ≤ val)`. -/
theorem validWvalReply_of_approx_sup {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (c : List ℚ) (γ ε val : ℚ) (hε : 0 < ε)
    (happrox : |(val : ℝ) - sSup ((fun x ↦ ⟪ratListToEuclid m c, x⟫) '' K)| ≤ (ε : ℝ) / 2) :
    ValidWvalReply K c γ ε (decide (γ ≤ val)) := by
  set cE := ratListToEuclid m c
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪cE, x⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x_max, hx_K, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  have hbdd : BddAbove ((fun x ↦ ⟪cE, x⟫) '' K) :=
    ⟨⟪cE, x_max⟫, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  have hsSup_eq : sSup ((fun x ↦ ⟪cE, x⟫) '' K) = ⟪cE, x_max⟫ :=
    le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
      (le_csSup hbdd ⟨x_max, hx_K, rfl⟩)
  rw [hsSup_eq] at happrox
  have habs := abs_le.mp happrox
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  by_cases hle : γ ≤ val
  · simp only [ValidWvalReply, decide_eq_true hle]
    refine ⟨x_max, subset_outerParallel hεR.le hx_K, ?_⟩
    have hγR : (γ : ℝ) ≤ (val : ℝ) := by exact_mod_cast hle
    linarith
  · simp only [ValidWvalReply, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
    intro x hx
    have hx_K' : x ∈ K := innerParallel_subset hεR.le hx
    have hx_le : ⟪cE, x⟫ ≤ ⟪cE, x_max⟫ := hmax hx_K'
    have hltR : (val : ℝ) < (γ : ℝ) := by exact_mod_cast not_le.mp hle
    linarith

/-- Every nonempty compact set `K ⊆ EuclideanSpace ℝ (Fin m)` admits at least one valid `WVAL`
oracle language. -/
theorem exists_wvalOracleFor {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (_hK_ne : K.Nonempty) :
    ∃ A : Set (List Bool), IsWvalOracleFor m K A := by
  classical
  let A : Set (List Bool) :=
    {bits | ∃ w : WvalQuery, encWvalQuery w = bits ∧
      ∃ x ∈ K, (w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫}
  refine ⟨A, fun w _ htol ↦ ?_⟩
  have htolR : (0 : ℝ) < (w.tol : ℝ) := by exact_mod_cast htol
  have hmem_iff : encWvalQuery w ∈ A ↔
      ∃ x ∈ K, (w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫ := by
    refine ⟨fun ⟨w', hw', hx⟩ ↦ ?_, fun hx ↦ ⟨w, rfl, hx⟩⟩
    obtain rfl := encWvalQuery.injective hw'
    exact hx
  by_cases h : encWvalQuery w ∈ A
  · simp only [ValidWvalReply, decide_eq_true h]
    obtain ⟨x, hxK, hge⟩ := hmem_iff.mp h
    exact ⟨x, subset_outerParallel htolR.le hxK, by linarith⟩
  · simp only [ValidWvalReply, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    intro x hx
    have hxK : x ∈ K := innerParallel_subset htolR.le hx
    have hnot : ¬ ((w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫) :=
      fun hge ↦ h (hmem_iff.mpr ⟨x, hxK, hge⟩)
    linarith

/-- **`0`-dimensional base case**: for any nonempty `K ⊆ EuclideanSpace ℝ (Fin 0)` and `0 < δ`,
`true` is unconditionally a valid weak-membership reply. -/
theorem validWmemReply_dim_zero {K : Set (EuclideanSpace ℝ (Fin 0))} (hK : K.Nonempty)
    (y : List ℚ) {δ : ℚ} (hδ : 0 < δ) :
    ValidWmemReply K y δ true := by
  obtain ⟨z, hz⟩ := hK
  refine ⟨z, hz, ?_⟩
  have heq : ratListToEuclid 0 y = z := Subsingleton.elim _ _
  rw [heq, sub_self, norm_zero]
  exact_mod_cast hδ.le

/-- **`1`-dimensional 2-query reduction **: for any
convex `K ⊆ EuclideanSpace ℝ (Fin 1)`, `y : ℚ`, and `0 < δ`, two `WVAL` queries at tolerance
`δ / 3` determine a `ValidWmemReply K [y] δ`. -/
theorem validWmemReply_dim_one_of_two_wval {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : Convex ℝ K) (y : ℚ) {δ : ℚ} (hδ : 0 < δ) {b₁ b₂ : Bool}
    (h₁ : ValidWvalReply K [1] (y - δ / 3) (δ / 3) b₁)
    (h₂ : ValidWvalReply K [-1] (-y - δ / 3) (δ / 3) b₂) :
    ValidWmemReply K [y] δ (b₁ && b₂) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hnorm1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ = |u 0 - v 0| := fun u v ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have heval_pos : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪ratListToEuclid 1 [1], x⟫ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [ratListToEuclid]
  have heval_neg : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪ratListToEuclid 1 [-1], x⟫ = -x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [ratListToEuclid]
  have hy0 : (ratListToEuclid 1 [y]) 0 = (y : ℝ) := by simp [ratListToEuclid]
  cases b₁ <;> cases b₂
  · -- b₁ = false: y ∉ S(K, -δ).
    simp only [Bool.false_and, ValidWmemReply, Bool.false_eq_true, ↓reduceIte]
    intro hy_in
    let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (y : ℝ) + 2 * (δ : ℝ) / 3
    have hx_in : x_test ∈ innerParallel K ((δ / 3 : ℚ) : ℝ) := by
      intro w hw
      apply hy_in
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1] at hw
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1, hy0]
      have hwx : |w 0 - ((y : ℝ) + 2 * (δ : ℝ) / 3)| ≤ (δ : ℝ) / 3 := by
        simpa [x_test] using hw
      rw [abs_le] at hwx ⊢
      constructor <;> linarith
    have hle := h₁ x_test hx_in
    rw [heval_pos] at hle
    change (y : ℝ) + 2 * (δ : ℝ) / 3 ≤ ((y - δ / 3 : ℚ) : ℝ) + ((δ / 3 : ℚ) : ℝ) at hle
    push_cast at hle
    linarith
  · -- b₁ = false, b₂ = true: same.
    simp only [Bool.false_and, ValidWmemReply, Bool.false_eq_true, ↓reduceIte]
    intro hy_in
    let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (y : ℝ) + 2 * (δ : ℝ) / 3
    have hx_in : x_test ∈ innerParallel K ((δ / 3 : ℚ) : ℝ) := by
      intro w hw
      apply hy_in
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1] at hw
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1, hy0]
      have hwx : |w 0 - ((y : ℝ) + 2 * (δ : ℝ) / 3)| ≤ (δ : ℝ) / 3 := by
        simpa [x_test] using hw
      rw [abs_le] at hwx ⊢
      constructor <;> linarith
    have hle := h₁ x_test hx_in
    rw [heval_pos] at hle
    change (y : ℝ) + 2 * (δ : ℝ) / 3 ≤ ((y - δ / 3 : ℚ) : ℝ) + ((δ / 3 : ℚ) : ℝ) at hle
    push_cast at hle
    linarith
  · -- b₁ = true, b₂ = false: y - 2δ/3 ∈ S(K, -δ/3) contradicts h₂.
    simp only [Bool.and_false, ValidWmemReply, Bool.false_eq_true, ↓reduceIte]
    intro hy_in
    let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (y : ℝ) - 2 * (δ : ℝ) / 3
    have hx_in : x_test ∈ innerParallel K ((δ / 3 : ℚ) : ℝ) := by
      intro w hw
      apply hy_in
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1] at hw
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1, hy0]
      have hwx : |w 0 - ((y : ℝ) - 2 * (δ : ℝ) / 3)| ≤ (δ : ℝ) / 3 := by
        simpa [x_test] using hw
      rw [abs_le] at hwx ⊢
      constructor <;> linarith
    have hle := h₂ x_test hx_in
    rw [heval_neg] at hle
    change -((y : ℝ) - 2 * (δ : ℝ) / 3) ≤ ((-y - δ / 3 : ℚ) : ℝ) + ((δ / 3 : ℚ) : ℝ) at hle
    push_cast at hle
    linarith
  · -- b₁ = true, b₂ = true: z₁ ≥ y - δ and z₂ ≤ y + δ in convex K give y ∈ S(K, δ).
    simp only [Bool.and_self, ValidWmemReply, ↓reduceIte]
    obtain ⟨x₁, ⟨z₁, hz₁, hxz₁⟩, hx₁_ge⟩ := h₁
    obtain ⟨x₂, ⟨z₂, hz₂, hxz₂⟩, hx₂_ge⟩ := h₂
    rw [heval_pos] at hx₁_ge
    rw [heval_neg] at hx₂_ge
    rw [hnorm1, abs_le] at hxz₁ hxz₂
    push_cast at hx₁_ge hx₂_ge hxz₁ hxz₂
    have hz₁_ge : (y : ℝ) - (δ : ℝ) ≤ z₁ 0 := by linarith
    have hz₂_le : z₂ 0 ≤ (y : ℝ) + (δ : ℝ) := by linarith
    by_cases hy_lt : (y : ℝ) < z₂ 0
    · refine ⟨z₂, hz₂, ?_⟩
      rw [hnorm1, hy0, abs_le]
      constructor <;> linarith
    · by_cases hz₁_lt : z₁ 0 < (y : ℝ)
      · refine ⟨z₁, hz₁, ?_⟩
        rw [hnorm1, hy0, abs_le]
        constructor <;> linarith
      · -- z₂ 0 ≤ y ≤ z₁ 0: convex combination of z₂ and z₁ equals y!
        have h21 : z₂ 0 ≤ z₁ 0 := by linarith
        by_cases heq : z₁ 0 = z₂ 0
        · refine ⟨z₁, hz₁, ?_⟩
          rw [hnorm1, hy0, abs_le]
          constructor <;> linarith
        · have hpos_diff : 0 < z₁ 0 - z₂ 0 :=
          lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
          set t : ℝ := ((y : ℝ) - z₂ 0) / (z₁ 0 - z₂ 0)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos_diff.le
          have ht1 : 0 ≤ 1 - t := by
            dsimp [t]; rw [one_sub_div hpos_diff.ne']; exact div_nonneg (by linarith) hpos_diff.le
          have hz_comb : t • z₁ + (1 - t) • z₂ ∈ K := hconv hz₁ hz₂ ht0 ht1 (by ring)
          refine ⟨t • z₁ + (1 - t) • z₂, hz_comb, ?_⟩
          have hcoord : (t • z₁ + (1 - t) • z₂) 0 = (y : ℝ) := by
            change t * z₁ 0 + (1 - t) * z₂ 0 = (y : ℝ)
            dsimp [t]; field_simp [hpos_diff.ne']; ring
          rw [hnorm1, hy0, hcoord, sub_self, abs_zero]
          exact hδR.le

/-- **Sharpness of convexity (unconditional counterexample)**: on the non-convex union
`K = {-2, 2} ⊆ ℝ^1`, both `1`-dimensional `WVAL` queries around `y = 0`, `δ = 1/2` accept, yet
`0 ∉ outerParallel K (1 / 2)`. -/
theorem nonconvex_counterexample_dim_one :
    let z_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
    let z_pos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {z_neg, z_pos}
    ValidWvalReply K [1] (0 - (1 / 2 : ℚ) / 3) ((1 / 2 : ℚ) / 3) true ∧
      ValidWvalReply K [-1] (-0 - (1 / 2 : ℚ) / 3) ((1 / 2 : ℚ) / 3) true ∧
      ¬ ValidWmemReply K [0] (1 / 2) true := by
  intro z_neg z_pos K
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨z_pos, ⟨z_pos, .inr rfl, by norm_num⟩, ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    norm_num [ratListToEuclid, z_pos]
  · refine ⟨z_neg, ⟨z_neg, .inl rfl, by norm_num⟩, ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    norm_num [ratListToEuclid, z_neg]
  · simp only [ValidWmemReply, ↓reduceIte]
    rintro ⟨z, hz, hnorm⟩
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one] at hnorm
    rcases hz with rfl | rfl <;>
      · simp [ratListToEuclid, z_neg, z_pos] at hnorm
        norm_num at hnorm

end CslibFrontier.Complexity
