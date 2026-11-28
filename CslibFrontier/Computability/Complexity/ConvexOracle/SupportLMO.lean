module

public import CslibFrontier.Computability.Complexity.ConvexOracle.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-by-Coordinate Inexact Linear Maximization from a Weak-Validity Oracle

Deterministic rational loops and quantitative soundness proofs reducing a weak-validity (`WVAL`)
oracle on a well-bounded centered compact convex body to an inexact linear maximization oracle
(`LMO`) on the normalized unit-ball convex body:

- Denominator-cleared exact rational list primitives (`prodDenRatList`, `sumRatList`,
  `dotRatList`, `sumNumAbs`, `addAt`) and inner-parallel homothety bounds.
- Dyadic midpoint bisection (`approxSupLoop`) recovering the normalized support function to
  prescribed additive accuracy with uniformly bounded integer state.
- One-dimensional quarter-split convex secant binary search (`secantSearchLoop`) bracketing
  directional subgradients without error blowup.
- Coordinate-by-coordinate inexact linear maximization (`coordLmoLoop`) producing a dyadic integer
  vector close in `ℓ_∞` norm to a near-maximizer of the normalized body.
-/

public section

namespace CslibFrontier.Complexity

open scoped RealInnerProductSpace

/-! ### Exact Rational List Primitives -/

/-- Product of denominators of a rational list as a positive integer. -/
@[expose] def prodDenRatList (l : List ℚ) : ℤ :=
  (l.map fun q ↦ (q.den : ℤ)).prod

theorem prodDenRatList_pos (l : List ℚ) : 0 < prodDenRatList l := by
  induction l with
  | nil => simp [prodDenRatList]
  | cons q qs ih =>
    simp only [prodDenRatList, List.map_cons, List.prod_cons]
    exact mul_pos (by exact_mod_cast q.pos) ih

theorem den_dvd_prodDenRatList {l : List ℚ} {q : ℚ} (hq : q ∈ l) :
    (q.den : ℤ) ∣ prodDenRatList l := by
  induction l with
  | nil => cases hq
  | cons a as ih =>
    simp only [prodDenRatList, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hmem) _

private theorem list_sum_map_div_rat (f : ℚ → ℚ) (d : ℚ) (xs : List ℚ) :
    (xs.map f).sum / d = (xs.map fun x ↦ f x / d).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [add_div, ih]

/-- Sum of a list of rationals computed via a single common denominator `prodDenRatList l`. -/
@[expose] def sumRatList (l : List ℚ) : ℚ :=
  let D : ℕ := (prodDenRatList l).toNat
  let num : ℤ := (l.map fun q ↦ q.num * ((D / q.den : ℕ) : ℤ)).sum
  Rat.divInt num (D : ℤ)

theorem sumRatList_eq_sum (l : List ℚ) : sumRatList l = l.sum := by
  dsimp only [sumRatList]
  set D : ℕ := (prodDenRatList l).toNat
  have hD_cast : (D : ℤ) = prodDenRatList l := Int.toNat_of_nonneg (prodDenRatList_pos l).le
  have hD_pos : (0 : ℚ) < (D : ℚ) := by
    have : 0 < (D : ℤ) := hD_cast ▸ prodDenRatList_pos l
    exact_mod_cast this
  rw [Rat.divInt_eq_div, Int.cast_list_sum, List.map_map, list_sum_map_div_rat]
  have hterm : ∀ q ∈ l,
      ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) / (D : ℚ) = q := fun q hq ↦ by
    have hdvdZ : (q.den : ℤ) ∣ (D : ℤ) := hD_cast ▸ den_dvd_prodDenRatList hq
    have hdvd : q.den ∣ D := Int.ofNat_dvd.mp hdvdZ
    have hmul : q.den * (D / q.den) = D := Nat.mul_div_cancel' hdvd
    have hmulQ : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
    rw [Int.cast_mul, Int.cast_natCast, ← hmulQ, mul_div_mul_right _ _ (by
      intro h0
      rw [h0, mul_zero] at hmulQ
      exact hD_pos.ne' hmulQ.symm)]
    exact Rat.num_div_den q
  have hmap : (l.map fun q ↦ ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) / (D : ℚ)) = l :=
    (List.map_congr_left hterm).trans (List.map_id l)
  simpa [Function.comp_def] using congrArg List.sum hmap

/-- Dot product of two rational lists computed via `sumRatList`. -/
@[expose] def dotRatList (u v : List ℚ) : ℚ :=
  sumRatList ((u.zip v).map fun p ↦ p.1 * p.2)

theorem dotRatList_cast_eq_inner {m : ℕ} {u v : List ℚ} (hu : u.length = m) (hv : v.length = m) :
    (dotRatList u v : ℝ) = ⟪ratListToEuclid m u, ratListToEuclid m v⟫ := by
  rw [dotRatList, sumRatList_eq_sum, PiLp.inner_apply]
  have hlen : (u.zip v).length = m := by simp [hu, hv]
  have hsum : ((((u.zip v).map fun p ↦ p.1 * p.2).sum : ℚ) : ℝ) =
      ∑ i : Fin m, ((u.getD i.1 0 : ℚ) : ℝ) * ((v.getD i.1 0 : ℚ) : ℝ) := by
    rw [Rat.cast_list_sum, List.map_map, ← List.sum_ofFn]
    have heq : (List.ofFn fun i : Fin m ↦
          ((u.getD i.1 0 : ℚ) : ℝ) * ((v.getD i.1 0 : ℚ) : ℝ)) =
        (u.zip v).map (fun p : ℚ × ℚ ↦ ((p.1 * p.2 : ℚ) : ℝ)) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 _
        have him : i < m := by simpa using hi1
        simp [List.getElem_zip, List.getElem?_eq_getElem (hu ▸ him),
          List.getElem?_eq_getElem (hv ▸ him)]
    simpa [Function.comp_def] using congrArg List.sum heq.symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ratListToEuclid_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem dotRatList_self (l : List ℚ) :
    dotRatList l l = sumRatList (l.map fun q ↦ q * q) := by
  dsimp only [dotRatList]
  congr 1
  induction l with
  | nil => rfl
  | cons q qs ih => simp [ih]

/-- Sum of numerator absolute values of a rational list, bounding `‖ratListToEuclid m c‖₂`. -/
@[expose] def sumNumAbs (c : List ℚ) : ℕ :=
  (c.map fun q ↦ q.num.natAbs).sum

theorem norm_ratListToEuclid_le_sumNumAbs {m : ℕ} {c : List ℚ} (hc : c.length = m) :
    ‖ratListToEuclid m c‖ ≤ (sumNumAbs c : ℝ) := by
  have hsq : ‖ratListToEuclid m c‖ ^ 2 ≤ ((sumNumAbs c : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord : ∀ i : Fin m, ‖ratListToEuclid m c i‖ ≤ ((c.getD i.1 0).num.natAbs : ℝ) := by
      intro i
      rw [ratListToEuclid_apply, Real.norm_eq_abs]
      set q := c.getD i.1 0
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
      have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
      have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hq, abs_div, abs_of_pos hden_pos, habs]
      exact div_le_self (by positivity) hden1
    have hsum_eq : (sumNumAbs c : ℝ) = ∑ i : Fin m, ((c.getD i.1 0).num.natAbs : ℝ) := by
      dsimp only [sumNumAbs]
      rw [Nat.cast_list_sum, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hc]
      · intro i hi1 _
        have him : i < m := by simpa [hc] using hi1
        simp [List.getElem?_eq_getElem (hc ▸ him)]
    calc ∑ i : Fin m, ‖ratListToEuclid m c i‖ ^ 2
        ≤ ∑ i : Fin m, ((c.getD i.1 0).num.natAbs : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ ≤ (∑ i : Fin m, ((c.getD i.1 0).num.natAbs : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
      _ = (sumNumAbs c : ℝ) ^ 2 := by rw [hsum_eq]
  nlinarith [norm_nonneg (ratListToEuclid m c), (Nat.cast_nonneg (α := ℝ) (sumNumAbs c))]

/-- Add `delta` to coordinate `r` of a rational list `c`. -/
@[expose] def addAt (c : List ℚ) (r : ℕ) (delta : ℚ) : List ℚ :=
  c.zipIdx.map fun p ↦ if decide (p.2 = r) then p.1 + delta else p.1

@[simp]
theorem length_addAt (c : List ℚ) (r : ℕ) (delta : ℚ) :
    (addAt c r delta).length = c.length := by
  simp [addAt]

theorem getD_addAt {c : List ℚ} {r i : ℕ} (hi : i < c.length) (delta : ℚ) :
    (addAt c r delta).getD i 0 = if i = r then c.getD i 0 + delta else c.getD i 0 := by
  have hi' : i < (addAt c r delta).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp [addAt, List.getElem_zipIdx]

theorem ratListToEuclid_addAt {m : ℕ} {c : List ℚ} (hc : c.length = m) {r : Fin m} (delta : ℚ) :
    ratListToEuclid m (addAt c r.1 delta) =
      ratListToEuclid m c + (delta : ℝ) • EuclideanSpace.single r (1 : ℝ) := by
  ext i
  rw [ratListToEuclid_apply, getD_addAt (hc ▸ i.2)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ratListToEuclid_apply]
  by_cases hir : i = r
  · subst hir; simp [EuclideanSpace.single]
  · have hne : i.1 ≠ r.1 := fun h ↦ hir (Fin.ext h)
    simp [EuclideanSpace.single, hir, hne]

/-! ### Inner-Parallel Homothety and Normalized Convex Body `K₁` -/

/-- **Inner-parallel homothety**: for a well-bounded centered convex body `(K; a₀, r, R)`, every
`x ∈ K` and `0 < ε < r` have a point `z' ∈ innerParallel K ε` at distance at most `(R / r) * ε`
from `x`. -/
theorem exists_mem_innerParallel_of_mem_body {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < r) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ K) :
    ∃ z' ∈ innerParallel K ε, ‖x - z'‖ ≤ (R / r) * ε := by
  set t : ℝ := ε / r
  have ht0 : 0 < t := div_pos hε0 hbody.r_pos
  have ht1 : t < 1 := (div_lt_one hbody.r_pos).mpr hεr
  let z' : EuclideanSpace ℝ (Fin m) := (1 - t) • x + t • a₀
  refine ⟨z', ?_, ?_⟩
  · intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    let u : EuclideanSpace ℝ (Fin m) := a₀ + t⁻¹ • (w - z')
    have hu_ball : u ∈ Metric.closedBall a₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : u - a₀ = t⁻¹ • (w - z') := by dsimp [u]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
      calc t⁻¹ * ‖w - z'‖ ≤ t⁻¹ * ε := mul_le_mul_of_nonneg_left hw (inv_pos.mpr ht0).le
        _ = r := by dsimp [t]; field_simp [hε0.ne', hbody.r_pos.ne']
    have hw_eq : w = (1 - t) • x + t • u := by
      dsimp only [u, z']
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      abel
    rw [hw_eq]
    exact hbody.convex hx (hbody.ball_subset hu_ball) (by linarith) ht0.le (by ring)
  · have hdiff : x - z' = t • (x - a₀) := by
      dsimp only [z']
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hx_ball : ‖x - a₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hbody.subset_ball hx
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖x - a₀‖ ≤ t * R := mul_le_mul_of_nonneg_left hx_ball ht0.le
      _ = (R / r) * ε := by dsimp [t]; ring

/-- Normalized convex body `K₁ = (R⁻¹ • ·) '' ((· - a₀) '' K)` inside the closed unit ball around
`0`. -/
@[expose] noncomputable def normBody {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  (fun x ↦ R⁻¹ • (x - a₀)) '' K

/-- Support function `h_{K₁}(c) = sup_{x ∈ K₁} ⟪c, x⟫` of the normalized body `K₁`. -/
@[expose] noncomputable def supNormBody {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) (R : ℝ) (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun x ↦ ⟪c, x⟫) '' normBody K a₀ R)

theorem zero_mem_normBody {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ normBody K a₀ R :=
  ⟨a₀, hbody.ball_subset (Metric.mem_closedBall_self hbody.r_pos.le), by simp⟩

theorem normBody_subset_unitBall {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R) :
    normBody K a₀ R ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  have hR : 0 < R := lt_of_lt_of_le hbody.r_pos hbody.r_le_R
  have hxR : ‖x - a₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hbody.subset_ball hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  exact (inv_mul_le_iff₀ hR).mpr (by simpa using hxR)

theorem isCompact_normBody {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R) :
    IsCompact (normBody K a₀ R) :=
  hbody.isCompact.image (by fun_prop)

theorem convex_normBody {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R) :
    Convex ℝ (normBody K a₀ R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hbody.convex hx hy ha hb hab, ?_⟩
  dsimp only
  have hcomb : a • x + b • y - a₀ = a • (x - a₀) + b • (y - a₀) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hcomb, smul_add, smul_comm R⁻¹ a, smul_comm R⁻¹ b]

theorem exists_max_supNormBody {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R)
    (c : EuclideanSpace ℝ (Fin m)) :
    ∃ x ∈ normBody K a₀ R, ⟪c, x⟫ = supNormBody K a₀ R c ∧
      ∀ z ∈ normBody K a₀ R, ⟪c, z⟫ ≤ ⟪c, x⟫ := by
  have hcomp := isCompact_normBody hbody
  have hne : (normBody K a₀ R).Nonempty := ⟨0, zero_mem_normBody hbody⟩
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪c, x⟫) (normBody K a₀ R) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hbdd : BddAbove ((fun z ↦ ⟪c, z⟫) '' normBody K a₀ R) :=
    ⟨⟪c, x⟫, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  have heq : supNormBody K a₀ R c = ⟪c, x⟫ :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz))
      (le_csSup hbdd ⟨x, hx, rfl⟩)
  exact ⟨x, hx, heq.symm, fun z hz ↦ hmax hz⟩

theorem abs_supNormBody_le_norm {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R)
    (c : EuclideanSpace ℝ (Fin m)) :
    |supNormBody K a₀ R c| ≤ ‖c‖ := by
  obtain ⟨x, hx, hxe, hmax⟩ := exists_max_supNormBody hbody c
  have hx1 : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hx
  have hge0 : 0 ≤ supNormBody K a₀ R c := by
    rw [← hxe]
    simpa using hmax 0 (zero_mem_normBody hbody)
  rw [abs_of_nonneg hge0, ← hxe]
  calc ⟪c, x⟫ ≤ |⟪c, x⟫| := le_abs_self _
    _ ≤ ‖c‖ * ‖x‖ := abs_real_inner_le_norm c x
    _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg c)
    _ = ‖c‖ := mul_one _

/-- **Support-function translation of `WVAL` replies**: given a valid `WVAL` reply on `K` at
`(c, R * γ₁ + ⟪c, a₀⟫, ε_K)` with `0 < ε_K < r`, `true` gives a lower bound on `h_{K₁}(c)` and
`false` gives an upper bound on `h_{K₁}(c)`. -/
theorem validWvalReply_normBody_bounds {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R)
    {c : List ℚ} {γ₁ γ_K ε_K : ℚ} {b : Bool}
    (hγK : (γ_K : ℝ) = R * (γ₁ : ℝ) + ⟪ratListToEuclid m c, a₀⟫)
    (hε0 : 0 < (ε_K : ℝ)) (hεr : (ε_K : ℝ) < r)
    (hval : ValidWvalReply K c γ_K ε_K b) :
    let err : ℝ := (1 / r) * (1 + ‖ratListToEuclid m c‖) * (ε_K : ℝ)
    if b then (γ₁ : ℝ) - err ≤ supNormBody K a₀ R (ratListToEuclid m c)
    else supNormBody K a₀ R (ratListToEuclid m c) ≤ (γ₁ : ℝ) + err := by
  intro err
  set cE := ratListToEuclid m c
  have hr_pos : 0 < r := hbody.r_pos
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hbody.r_le_R
  have hinv_le : 1 / R ≤ 1 / r := one_div_le_one_div_of_le hr_pos hbody.r_le_R
  obtain ⟨x_opt, hx_opt, hopt_eq, hopt_max⟩ := exists_max_supNormBody hbody cE
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [validWvalReply_false] at hval
    obtain ⟨xK, hxK, rfl⟩ := hx_opt
    obtain ⟨z', hz'_in, hdist⟩ := exists_mem_innerParallel_of_mem_body hbody hε0 hεr hxK
    have hz'_le : ⟪cE, z'⟫ ≤ (γ_K : ℝ) + (ε_K : ℝ) := hval z' hz'_in
    have hcs : ⟪cE, xK - z'⟫ ≤ ‖cE‖ * ((R / r) * (ε_K : ℝ)) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm cE (xK - z')).trans
        (mul_le_mul_of_nonneg_left hdist (norm_nonneg cE)))
    have hxK_le : ⟪cE, xK⟫ ≤ (γ_K : ℝ) + (ε_K : ℝ) + ‖cE‖ * ((R / r) * (ε_K : ℝ)) := by
      have hdecomp : ⟪cE, xK⟫ = ⟪cE, z'⟫ + ⟪cE, xK - z'⟫ := by
        rw [inner_sub_right]; ring
      linarith
    have hnorm_in : ⟪cE, R⁻¹ • (xK - a₀)⟫ = R⁻¹ * (⟪cE, xK⟫ - ⟪cE, a₀⟫) := by
      rw [inner_smul_right, inner_sub_right]
    rw [← hopt_eq, hnorm_in]
    have hsub : ⟪cE, xK⟫ - ⟪cE, a₀⟫ ≤
        R * (γ₁ : ℝ) + (ε_K : ℝ) + ‖cE‖ * ((R / r) * (ε_K : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hR_pos).le
    have h1 : R⁻¹ * (R * (γ₁ : ℝ) + (ε_K : ℝ) + ‖cE‖ * ((R / r) * (ε_K : ℝ))) =
        (γ₁ : ℝ) + (1 / R) * (ε_K : ℝ) + (1 / r) * ‖cE‖ * (ε_K : ℝ) := by
      field_simp [hR_pos.ne', hr_pos.ne']
    rw [h1] at hmul
    have h2 : (1 / R) * (ε_K : ℝ) ≤ (1 / r) * (ε_K : ℝ) :=
      mul_le_mul_of_nonneg_right hinv_le hε0.le
    dsimp only [err]
    linarith
  · simp only [↓reduceIte]
    rw [validWvalReply_true] at hval
    obtain ⟨x', ⟨xK, hxK, hx'xK⟩, hge⟩ := hval
    have hcs : ⟪cE, x' - xK⟫ ≤ ‖cE‖ * (ε_K : ℝ) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm cE (x' - xK)).trans
        (mul_le_mul_of_nonneg_left hx'xK (norm_nonneg cE)))
    have hxK_ge : (γ_K : ℝ) - (ε_K : ℝ) - ‖cE‖ * (ε_K : ℝ) ≤ ⟪cE, xK⟫ := by
      have hdecomp : ⟪cE, x'⟫ = ⟪cE, xK⟫ + ⟪cE, x' - xK⟫ := by
        rw [inner_sub_right]; ring
      linarith
    have hmem : R⁻¹ • (xK - a₀) ∈ normBody K a₀ R := ⟨xK, hxK, rfl⟩
    have hsup_ge : ⟪cE, R⁻¹ • (xK - a₀)⟫ ≤ supNormBody K a₀ R cE := by
      rw [← hopt_eq]; exact hopt_max _ hmem
    have hnorm_in : ⟪cE, R⁻¹ • (xK - a₀)⟫ = R⁻¹ * (⟪cE, xK⟫ - ⟪cE, a₀⟫) := by
      rw [inner_smul_right, inner_sub_right]
    have hsub : R * (γ₁ : ℝ) - (1 + ‖cE‖) * (ε_K : ℝ) ≤ ⟪cE, xK⟫ - ⟪cE, a₀⟫ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hR_pos).le
    have h1 : R⁻¹ * (R * (γ₁ : ℝ) - (1 + ‖cE‖) * (ε_K : ℝ)) =
        (γ₁ : ℝ) - (1 / R) * (1 + ‖cE‖) * (ε_K : ℝ) := by
      field_simp [hR_pos.ne']
    rw [h1] at hmul
    have h2 : (1 / R) * (1 + ‖cE‖) * (ε_K : ℝ) ≤ err := by
      dsimp only [err]
      have hnn : 0 ≤ (1 + ‖cE‖) * (ε_K : ℝ) := mul_nonneg (by positivity) hε0.le
      calc (1 / R) * (1 + ‖cE‖) * (ε_K : ℝ)
          = (1 / R) * ((1 + ‖cE‖) * (ε_K : ℝ)) := by ring
        _ ≤ (1 / r) * ((1 + ‖cE‖) * (ε_K : ℝ)) := mul_le_mul_of_nonneg_right hinv_le hnn
        _ = (1 / r) * (1 + ‖cE‖) * (ε_K : ℝ) := by ring
    linarith

/-! ### Stage 1: Dyadic Support-Function Bisection (`approxSupLoop`) -/

/-- Exponent `B_c` with `‖c‖₂ < 2 ^ B_c`. -/
@[expose] def approxSupBoundExp (c : List ℚ) : ℕ :=
  (sumNumAbs c + 1).size

theorem approxSupBoundExp_eq_size (c : List ℚ) :
    approxSupBoundExp c = (sumNumAbs c + 1).size := rfl

/-- Query precision exponent `E_q` for `WVAL` queries on `K` when approximating `h_{K₁}(c)` to
within `2^(-E)`. -/
@[expose] def approxSupQueryExp (inp : CenteredWmemInput) (c : List ℚ) (E : ℕ) : ℕ :=
  E + approxSupBoundExp c + inp.r.den.size + 4

/-- Number of bisection iterations `K_sup = B_c + E + 2`. -/
@[expose] def approxSupSteps (c : List ℚ) (E : ℕ) : ℕ :=
  approxSupBoundExp c + E + 2

theorem approxSupSteps_eq_add (c : List ℚ) (E : ℕ) :
    approxSupSteps c E = approxSupBoundExp c + E + 2 := rfl

/-- Single deterministic step of support-value bisection using a `WVAL` answer function `oracle`. -/
@[expose] def approxSupStep (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (E : ℕ) (cDotA0 : ℚ) (st : ℕ × ℤ) : ℕ × ℤ :=
  let K_sup := approxSupSteps c E
  let half : ℤ := (2 : ℤ) ^ (K_sup - 1 - st.1)
  let midInt : ℤ := st.2 + half
  let γ₁ : ℚ := Rat.divInt midInt ((2 : ℤ) ^ (E + 1))
  let γ_K : ℚ := inp.R * γ₁ + cDotA0
  let ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp inp c E))
  let b := oracle ⟨c, γ_K, ε_K⟩
  (st.1 + 1, if b then midInt else st.2)

theorem approxSupStep_eq_pair (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (E : ℕ) (cDotA0 : ℚ) (st : ℕ × ℤ) :
    approxSupStep oracle inp c E cDotA0 st =
      let half : ℤ := (2 : ℤ) ^ (approxSupSteps c E - 1 - st.1)
      let midInt : ℤ := st.2 + half
      let γ_K : ℚ := inp.R * Rat.divInt midInt ((2 : ℤ) ^ (E + 1)) + cDotA0
      let ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ (approxSupQueryExp inp c E))
      (st.1 + 1, if oracle ⟨c, γ_K, ε_K⟩ then midInt else st.2) := rfl

/-- Deterministic support-value bisection loop returning integer `lo` representing
`lo / 2^(E + 1) ≈ h_{K₁}(c)`. -/
@[expose] def approxSupLoop (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (E : ℕ) : ℤ :=
  let B_c := approxSupBoundExp c
  let cDotA0 := dotRatList c inp.center
  let init : ℕ × ℤ := (0, -((2 : ℤ) ^ (B_c + E + 1)))
  ((approxSupStep oracle inp c E cDotA0)^[approxSupSteps c E] init).2

theorem approxSupLoop_eq_iterate (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (E : ℕ) :
    approxSupLoop oracle inp c E =
      ((approxSupStep oracle inp c E (dotRatList c inp.center))^[approxSupSteps c E]
        (0, -((2 : ℤ) ^ (approxSupBoundExp c + E + 1)))).2 := rfl

theorem approxSupLoop_spec {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {inp : CenteredWmemInput} (hm : inp.center.length = m)
    (hbody : IsWellBoundedCenteredBody K (ratListToEuclid m inp.center) (inp.r : ℝ) (inp.R : ℝ))
    {oracle : WvalQuery → Bool}
    (horacle : ∀ w : WvalQuery, w.coeffs.length = m → 0 < w.tol →
      ValidWvalReply K w.coeffs w.rhs w.tol (oracle w))
    {c : List ℚ} (hc : c.length = m) (E : ℕ) :
    let hInt := approxSupLoop oracle inp c E
    hInt.natAbs ≤ 2 ^ (approxSupBoundExp c + E + 1) ∧
      |(hInt : ℝ) / (2 : ℝ) ^ (E + 1) -
        supNormBody K (ratListToEuclid m inp.center) (inp.R : ℝ) (ratListToEuclid m c)| ≤
        1 / (2 : ℝ) ^ E := by
  set B_c := approxSupBoundExp c
  set K_sup := approxSupSteps c E
  set E_q := approxSupQueryExp inp c E
  set a₀ := ratListToEuclid m inp.center
  set cE := ratListToEuclid m c
  set h_val := supNormBody K a₀ (inp.R : ℝ) cE
  have hnorm_lt : ‖cE‖ < (2 : ℝ) ^ B_c := by
    have h1 := norm_ratListToEuclid_le_sumNumAbs hc
    have h2 : sumNumAbs c + 1 < 2 ^ B_c := Nat.lt_size_self (sumNumAbs c + 1)
    have h2R : (sumNumAbs c : ℝ) + 1 < (2 : ℝ) ^ B_c := by exact_mod_cast h2
    linarith
  have hh_abs : |h_val| < (2 : ℝ) ^ B_c :=
    (abs_supNormBody_le_norm hbody cE).trans_lt hnorm_lt
  set ε_K : ℚ := Rat.divInt 1 ((2 : ℤ) ^ E_q)
  have hε_cast : (ε_K : ℝ) = 1 / (2 : ℝ) ^ E_q := by
    dsimp [ε_K]; rw [Rat.divInt_eq_div]; push_cast; rfl
  have hε_posQ : 0 < ε_K := by
    dsimp [ε_K]; rw [Rat.divInt_eq_div]; positivity
  have hε_pos : 0 < (ε_K : ℝ) := by exact_mod_cast hε_posQ
  have hr_gt : 1 / (2 : ℝ) ^ inp.r.den.size < (inp.r : ℝ) := by
    have hnum_ge : (1 : ℝ) ≤ (inp.r.num : ℝ) := by
      have hpos : (0 : ℚ) < inp.r := by exact_mod_cast hbody.r_pos
      have hnum_pos : 0 < inp.r.num := Rat.num_pos.mpr hpos
      exact_mod_cast hnum_pos
    have hden_lt : (inp.r.den : ℝ) < (2 : ℝ) ^ inp.r.den.size := by
      exact_mod_cast Nat.lt_size_self inp.r.den
    rw [Rat.cast_def]
    calc 1 / (2 : ℝ) ^ inp.r.den.size
        < 1 / (inp.r.den : ℝ) := one_div_lt_one_div_of_lt (by exact_mod_cast inp.r.pos) hden_lt
      _ ≤ (inp.r.num : ℝ) / (inp.r.den : ℝ) :=
          div_le_div_of_nonneg_right hnum_ge (by exact_mod_cast inp.r.pos.le)
  have hε_lt_r : (ε_K : ℝ) < (inp.r : ℝ) := by
    rw [hε_cast]
    have hpow_le : (2 : ℝ) ^ inp.r.den.size ≤ (2 : ℝ) ^ E_q :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [E_q, approxSupQueryExp]; omega)
    exact (one_div_le_one_div_of_le (by positivity) hpow_le).trans_lt hr_gt
  have herr_le : (1 / (inp.r : ℝ)) * (1 + ‖cE‖) * (ε_K : ℝ) ≤ 1 / (2 : ℝ) ^ (E + 2) := by
    have hinv_r : 1 / (inp.r : ℝ) < (2 : ℝ) ^ inp.r.den.size := by
      rw [div_lt_iff₀ hbody.r_pos]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ inp.r.den.size := by positivity
      have := mul_lt_mul_of_pos_left hr_gt h2pos
      simpa [mul_one_div_cancel h2pos.ne', mul_comm] using this
    have h1c : 1 + ‖cE‖ ≤ (2 : ℝ) ^ (B_c + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B_c := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    rw [hε_cast]
    have hprod : (1 / (inp.r : ℝ)) * (1 + ‖cE‖) ≤ (2 : ℝ) ^ (inp.r.den.size + B_c + 1) := by
      calc (1 / (inp.r : ℝ)) * (1 + ‖cE‖)
          ≤ (2 : ℝ) ^ inp.r.den.size * (2 : ℝ) ^ (B_c + 1) :=
            mul_le_mul hinv_r.le h1c (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (inp.r.den.size + B_c + 1) := by rw [← pow_add]; ring_nf
    calc (1 / (inp.r : ℝ)) * (1 + ‖cE‖) * (1 / (2 : ℝ) ^ E_q)
        ≤ (2 : ℝ) ^ (inp.r.den.size + B_c + 1) * (1 / (2 : ℝ) ^ E_q) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ (E + 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by dsimp [E_q, approxSupQueryExp]; omega)
  set step := approxSupStep oracle inp c E (dotRatList c inp.center)
  set init : ℕ × ℤ := (0, -((2 : ℤ) ^ (B_c + E + 1)))
  have hinv : ∀ j ≤ K_sup,
      let st := step^[j] init
      st.1 = j ∧
        -((2 : ℤ) ^ (B_c + E + 1)) ≤ st.2 ∧
        st.2 + (2 : ℤ) ^ (K_sup - j) ≤ (2 : ℤ) ^ (B_c + E + 1) ∧
        (st.2 : ℝ) / (2 : ℝ) ^ (E + 1) - 1 / (2 : ℝ) ^ (E + 2) ≤ h_val ∧
        h_val ≤ ((st.2 + (2 : ℤ) ^ (K_sup - j) : ℤ) : ℝ) / (2 : ℝ) ^ (E + 1) +
          1 / (2 : ℝ) ^ (E + 2) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init, Nat.sub_zero]
      have hKpow : (2 : ℤ) ^ K_sup = 2 * (2 : ℤ) ^ (B_c + E + 1) := by
        dsimp [K_sup, approxSupSteps]; rw [pow_succ, mul_comm]
      have hloR :
          ((-((2 : ℤ) ^ (B_c + E + 1)) : ℤ) : ℝ) / (2 : ℝ) ^ (E + 1) = -((2 : ℝ) ^ B_c) := by
        push_cast
        rw [add_assoc B_c E 1, pow_add, neg_div,
          mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ (E + 1) ≠ 0)]
      have hhiR : (((-((2 : ℤ) ^ (B_c + E + 1)) + (2 : ℤ) ^ K_sup : ℤ) : ℝ)) /
          (2 : ℝ) ^ (E + 1) = (2 : ℝ) ^ B_c := by
        rw [hKpow]; push_cast
        have : -((2 : ℝ) ^ (B_c + E + 1)) + 2 * (2 : ℝ) ^ (B_c + E + 1) =
            (2 : ℝ) ^ B_c * (2 : ℝ) ^ (E + 1) := by
          rw [add_assoc B_c E 1, pow_add]; ring
        rw [this, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ (E + 1) ≠ 0)]
      have habs' := abs_lt.mp hh_abs
      refine ⟨trivial, le_rfl, by omega, ?_, ?_⟩
      · rw [hloR]; linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (E + 2) by positivity]
      · rw [hhiR]; linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (E + 2) by positivity]
    | succ j ih =>
      obtain ⟨h1, hlo_ge, hhi_le, hlow, hhigh⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := step^[j] init
      set half : ℤ := (2 : ℤ) ^ (K_sup - 1 - j)
      have hpow_split : (2 : ℤ) ^ (K_sup - j) = 2 * half := by
        have hsub : K_sup - j = (K_sup - 1 - j) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      have hpow_next : (2 : ℤ) ^ (K_sup - (j + 1)) = half := by
        congr 1; omega
      have hstep_eq : step st =
          (j + 1, if oracle ⟨c, inp.R * Rat.divInt (st.2 + half) ((2 : ℤ) ^ (E + 1)) +
              dotRatList c inp.center, ε_K⟩ then st.2 + half else st.2) := by
        dsimp only [step, approxSupStep]
        rw [h1]
      rw [hstep_eq]
      set γ₁ : ℚ := Rat.divInt (st.2 + half) ((2 : ℤ) ^ (E + 1))
      set γ_K : ℚ := inp.R * γ₁ + dotRatList c inp.center
      have hγK_R : (γ_K : ℝ) = (inp.R : ℝ) * (γ₁ : ℝ) + ⟪cE, a₀⟫ := by
        dsimp [γ_K]; push_cast; rw [dotRatList_cast_eq_inner hc hm]
      have hγ₁_R : (γ₁ : ℝ) = ((st.2 + half : ℤ) : ℝ) / (2 : ℝ) ^ (E + 1) := by
        dsimp [γ₁]; rw [Rat.divInt_eq_div]; push_cast; rfl
      have hval := horacle ⟨c, γ_K, ε_K⟩ hc hε_posQ
      have hbd := validWvalReply_normBody_bounds hbody hγK_R hε_pos hε_lt_r hval
      have hhalf_nn : (0 : ℤ) ≤ half := by positivity
      cases hb : oracle ⟨c, γ_K, ε_K⟩
      · rw [hb] at hbd
        simp only [Bool.false_eq_true, ↓reduceIte] at hbd ⊢
        refine ⟨trivial, hlo_ge, by omega, hlow, ?_⟩
        rw [hpow_next, ← hγ₁_R]
        linarith
      · rw [hb] at hbd
        simp only [↓reduceIte] at hbd ⊢
        refine ⟨trivial, by omega, by omega, ?_, ?_⟩
        · rw [← hγ₁_R]; linarith
        · rw [hpow_next]
          have heq : (st.2 + half + half : ℤ) = st.2 + (2 : ℤ) ^ (K_sup - j) := by omega
          rw [heq]
          exact hhigh
  obtain ⟨_, hlo_ge, hhi_le, hlow, hhigh⟩ := hinv K_sup le_rfl
  rw [Nat.sub_self, pow_zero] at hhi_le hhigh
  set hInt := (step^[K_sup] init).2
  have habs_int : hInt.natAbs ≤ 2 ^ (B_c + E + 1) := by
    zify
    rw [abs_le]
    exact ⟨hlo_ge, by omega⟩
  refine ⟨habs_int, ?_⟩
  rw [abs_le]
  have hhigh' : h_val ≤ (hInt : ℝ) / (2 : ℝ) ^ (E + 1) + 1 / (2 : ℝ) ^ (E + 1) +
      1 / (2 : ℝ) ^ (E + 2) := by
    push_cast at hhigh
    rw [add_div] at hhigh
    exact hhigh
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (E + 1) + 1 / (2 : ℝ) ^ (E + 2) ≤ 1 / (2 : ℝ) ^ E := by
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ E := by positivity
    have heq : (1 : ℝ) / (2 : ℝ) ^ (E + 1) + 1 / (2 : ℝ) ^ (E + 2) =
        (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ E) := by
      rw [pow_add, pow_add]; ring
    linarith
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (E + 2) ≤ 1 / (2 : ℝ) ^ E :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  change -(1 / (2 : ℝ) ^ E) ≤ (hInt : ℝ) / (2 : ℝ) ^ (E + 1) - h_val ∧
    (hInt : ℝ) / (2 : ℝ) ^ (E + 1) - h_val ≤ 1 / (2 : ℝ) ^ E
  exact ⟨by linarith, by linarith⟩

/-! ### Stage 2: 1D Convex Secant Binary Search (`secantSearchLoop`) -/

/-- Secant monotonicity for the 1D slice `t ↦ supNormBody K a₀ R (c + t e_r)`. -/
private theorem secant_mono_of_supNormBody {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ} (hbody : IsWellBoundedCenteredBody K a₀ r R)
    (c : EuclideanSpace ℝ (Fin m)) (idx : Fin m) :
    let φ : ℝ → ℝ := fun t ↦
      supNormBody K a₀ R (c + t • EuclideanSpace.single idx (1 : ℝ))
    (∀ t₁ t₂ t₃ t₄ : ℝ, t₁ < t₂ → t₂ ≤ t₃ → t₃ < t₄ →
      (φ t₂ - φ t₁) / (t₂ - t₁) ≤ (φ t₄ - φ t₃) / (t₄ - t₃)) ∧
    (∀ t₁ t₂ : ℝ, t₁ < t₂ → -1 ≤ (φ t₂ - φ t₁) / (t₂ - t₁) ∧
      (φ t₂ - φ t₁) / (t₂ - t₁) ≤ 1) := by
  intro φ
  have hsubgrad : ∀ t : ℝ, ∃ x ∈ normBody K a₀ R,
      (∀ t' : ℝ, t < t' → x idx ≤ (φ t' - φ t) / (t' - t)) ∧
      (∀ t' : ℝ, t' < t → (φ t - φ t') / (t - t') ≤ x idx) := by
    intro t
    obtain ⟨x, hx, hxe, _⟩ :=
      exists_max_supNormBody hbody (c + t • EuclideanSpace.single idx (1 : ℝ))
    refine ⟨x, hx, fun t' htt' ↦ ?_, fun t' ht't ↦ ?_⟩
    · have hge : φ t + (t' - t) * x idx ≤ φ t' := by
        obtain ⟨x', _, hx'e, hx'max⟩ :=
          exists_max_supNormBody hbody (c + t' • EuclideanSpace.single idx (1 : ℝ))
        have h1 := hx'max x hx
        have hinner : ⟪c + t' • EuclideanSpace.single idx (1 : ℝ), x⟫ =
            ⟪c + t • EuclideanSpace.single idx (1 : ℝ), x⟫ + (t' - t) * x idx := by
          rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            EuclideanSpace.inner_single_left]
          simp; ring
        rw [hx'e, hinner, hxe] at h1
        exact h1
      rw [le_div_iff₀ (sub_pos.mpr htt')]
      linarith
    · have hge : φ t - (t - t') * x idx ≤ φ t' := by
        obtain ⟨x', _, hx'e, hx'max⟩ :=
          exists_max_supNormBody hbody (c + t' • EuclideanSpace.single idx (1 : ℝ))
        have h1 := hx'max x hx
        have hinner : ⟪c + t' • EuclideanSpace.single idx (1 : ℝ), x⟫ =
            ⟪c + t • EuclideanSpace.single idx (1 : ℝ), x⟫ - (t - t') * x idx := by
          rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            EuclideanSpace.inner_single_left]
          simp; ring
        rw [hx'e, hinner, hxe] at h1
        exact h1
      rw [div_le_iff₀ (sub_pos.mpr ht't)]
      linarith
  have hcoord_bd : ∀ x ∈ normBody K a₀ R, -1 ≤ x idx ∧ x idx ≤ 1 := fun x hx ↦ by
    have h1 : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hx
    have h2 : |x idx| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x idx
    exact abs_le.mp (h2.trans h1)
  refine ⟨fun t₁ t₂ t₃ t₄ h12 h23 h34 ↦ ?_, fun t₁ t₂ h12 ↦ ?_⟩
  · obtain ⟨x₂, _, hx₂_r, hx₂_l⟩ := hsubgrad t₂
    obtain ⟨x₃, _, hx₃_r, hx₃_l⟩ := hsubgrad t₃
    rcases eq_or_lt_of_le h23 with rfl | h23lt
    · exact (hx₂_l t₁ h12).trans (hx₂_r t₄ h34)
    · exact ((hx₂_l t₁ h12).trans (hx₂_r t₃ h23lt)).trans ((hx₃_l t₂ h23lt).trans (hx₃_r t₄ h34))
  · obtain ⟨x₁, hx₁, hx₁_r, _⟩ := hsubgrad t₁
    obtain ⟨x₂, hx₂, _, hx₂_l⟩ := hsubgrad t₂
    exact ⟨(hcoord_bd x₁ hx₁).1.trans (hx₁_r t₂ h12), (hx₂_l t₁ h12).trans (hcoord_bd x₂ hx₂).2⟩

/-- State of 1D quarter-split convex secant binary search: `(j, aInt, sLInt, sRInt)`. -/
abbrev SecantState : Type := (ℕ × ℕ) × (ℤ × ℤ)

/-- Single deterministic step of 1D quarter-split convex secant binary search on `[0, 2^(-P)]`
with `K_bs = g + 6` steps and slope unit `2^(-(g + 5))`. -/
@[expose] def secantSearchStep (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (r P g : ℕ) (st : SecantState) : SecantState :=
  let K_bs := g + 6
  let j := st.1.1
  let aInt := st.1.2
  let sLInt := st.2.1
  let sRInt := st.2.2
  let qStep : ℕ := 4 ^ (K_bs - 1 - j)
  let denT : ℤ := (2 : ℤ) ^ (P + 2 * K_bs)
  let m1 : ℚ := Rat.divInt ((aInt + qStep : ℕ) : ℤ) denT
  let m2 : ℚ := Rat.divInt ((aInt + 3 * qStep : ℕ) : ℤ) denT
  let E_r := P + 2 * K_bs + g + 4
  let h1Int := approxSupLoop oracle inp (addAt c r m1) E_r
  let h2Int := approxSupLoop oracle inp (addAt c r m2) E_r
  let shift : ℕ := 2 * (K_bs - j) - 1
  let sRoundInt : ℤ := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift)).floor
  let sClamped : ℤ := max sLInt (min sRInt sRoundInt)
  if decide (sClamped - sLInt ≤ sRInt - sClamped) then
    ((j + 1, aInt), (sLInt, sClamped))
  else
    ((j + 1, aInt + 3 * qStep), (sClamped, sRInt))

theorem secantSearchStep_eq_ite (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (r P g : ℕ) (st : SecantState) :
    secantSearchStep oracle inp c r P g st =
      let K_bs := g + 6
      let qStep : ℕ := 4 ^ (K_bs - 1 - st.1.1)
      let denT : ℤ := (2 : ℤ) ^ (P + 2 * K_bs)
      let m1 : ℚ := Rat.divInt ((st.1.2 + qStep : ℕ) : ℤ) denT
      let m2 : ℚ := Rat.divInt ((st.1.2 + 3 * qStep : ℕ) : ℤ) denT
      let E_r := P + 2 * K_bs + g + 4
      let h1Int := approxSupLoop oracle inp (addAt c r m1) E_r
      let h2Int := approxSupLoop oracle inp (addAt c r m2) E_r
      let sRoundInt : ℤ := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ (2 * (K_bs - st.1.1) - 1))).floor
      let sClamped : ℤ := max st.2.1 (min st.2.2 sRoundInt)
      if decide (sClamped - st.2.1 ≤ st.2.2 - sClamped) then
        ((st.1.1 + 1, st.1.2), (st.2.1, sClamped))
      else
        ((st.1.1 + 1, st.1.2 + 3 * qStep), (sClamped, st.2.2)) := rfl

/-- Deterministic 1D quarter-split convex secant binary search returning `(aInt, sLInt)`. -/
@[expose] def secantSearchLoop (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (r P g : ℕ) : ℕ × ℤ :=
  let K_bs := g + 6
  let S_unit : ℤ := (2 : ℤ) ^ (g + 5)
  let init : SecantState := ((0, 0), (-S_unit, S_unit))
  let fin := (secantSearchStep oracle inp c r P g)^[K_bs] init
  (fin.1.2, fin.2.1)

theorem secantSearchLoop_eq_iterate (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (r P g : ℕ) :
    secantSearchLoop oracle inp c r P g =
      let fin := (secantSearchStep oracle inp c r P g)^[g + 6]
        ((0, 0), (-((2 : ℤ) ^ (g + 5)), (2 : ℤ) ^ (g + 5)))
      (fin.1.2, fin.2.1) := rfl

theorem secantSearchLoop_spec {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {inp : CenteredWmemInput} (hm : inp.center.length = m)
    (hbody : IsWellBoundedCenteredBody K (ratListToEuclid m inp.center) (inp.r : ℝ) (inp.R : ℝ))
    {oracle : WvalQuery → Bool}
    (horacle : ∀ w : WvalQuery, w.coeffs.length = m → 0 < w.tol →
      ValidWvalReply K w.coeffs w.rhs w.tol (oracle w))
    {c : List ℚ} (hc : c.length = m) (r : Fin m) (P g : ℕ) :
    let K_bs := g + 6
    let res := secantSearchLoop oracle inp c r.1 P g
    let aInt := res.1
    let sLInt := res.2
    let γ : ℝ := 1 / (2 : ℝ) ^ g
    let t_r : ℝ := ((2 * aInt + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs + 1)
    let τ_r : ℝ := 1 / (2 : ℝ) ^ (P + 2 * K_bs + 1)
    let xHat : ℝ := (sLInt : ℝ) / (2 : ℝ) ^ (g + 5)
    let φ : ℝ → ℝ := fun t ↦
      supNormBody K (ratListToEuclid m inp.center) (inp.R : ℝ)
        (ratListToEuclid m c + t • EuclideanSpace.single r (1 : ℝ))
    aInt < 4 ^ K_bs ∧ sLInt.natAbs ≤ 2 ^ (g + 5) ∧
      (φ (t_r + τ_r) - φ t_r) / τ_r ≤ xHat + γ / 8 ∧
      xHat - γ / 8 ≤ (φ t_r - φ (t_r - τ_r)) / τ_r := by
  set K_bs := g + 6
  set S_unit : ℤ := (2 : ℤ) ^ (g + 5)
  set γ : ℝ := 1 / (2 : ℝ) ^ g
  set a₀ := ratListToEuclid m inp.center
  set cE := ratListToEuclid m c
  set φ : ℝ → ℝ := fun t ↦ supNormBody K a₀ (inp.R : ℝ) (cE + t • EuclideanSpace.single r (1 : ℝ))
  obtain ⟨hmono, hslope_bd⟩ := secant_mono_of_supNormBody hbody cE r
  set step := secantSearchStep oracle inp c r.1 P g
  set init : SecantState := ((0, 0), (-S_unit, S_unit))
  have hinv : ∀ j ≤ K_bs,
      let st := step^[j] init
      let a : ℝ := (st.1.2 : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs)
      let b : ℝ := ((st.1.2 + 4 ^ (K_bs - j) : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs)
      st.1.1 = j ∧
        st.1.2 + 4 ^ (K_bs - j) ≤ 4 ^ K_bs ∧
        -S_unit ≤ st.2.1 ∧ st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ S_unit ∧
        st.2.2 - st.2.1 ≤ (2 : ℤ) ^ (K_bs - j) ∧
        (∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ < t₂ → t₂ ≤ b →
          (st.2.1 : ℝ) / (2 : ℝ) ^ (g + 5) - (3 / 32 : ℝ) * γ ≤ (φ t₂ - φ t₁) / (t₂ - t₁) ∧
          (φ t₂ - φ t₁) / (t₂ - t₁) ≤ (st.2.2 : ℝ) / (2 : ℝ) ^ (g + 5) + (3 / 32 : ℝ) * γ) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init, Nat.sub_zero, zero_add]
      have hS_pos : (0 : ℤ) ≤ S_unit := by positivity
      have hdiff : S_unit - -S_unit = (2 : ℤ) ^ K_bs := by
        dsimp [S_unit, K_bs]; rw [pow_succ]; ring
      have hSU_R : (S_unit : ℝ) / (2 : ℝ) ^ (g + 5) = 1 := by
        dsimp [S_unit]; push_cast; exact div_self (by positivity)
      have hnegSU_R : ((-S_unit : ℤ) : ℝ) / (2 : ℝ) ^ (g + 5) = -1 := by
        dsimp [S_unit]; push_cast; rw [neg_div, div_self (by positivity)]
      refine ⟨trivial, le_rfl, le_rfl, by omega, le_rfl, by omega, fun t₁ t₂ _ h12 _ ↦ ?_⟩
      obtain ⟨hl, hu⟩ := hslope_bd t₁ t₂ h12
      rw [hnegSU_R, hSU_R]
      have hγ_nn : 0 ≤ (3 / 32 : ℝ) * γ := by positivity
      exact ⟨by linarith, by linarith⟩
    | succ j ih =>
      obtain ⟨hj_eq, ha_le, hsL_ge, hsLR, hsR_le, hwidth, hslopes⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := step^[j] init
      set qStep : ℕ := 4 ^ (K_bs - 1 - j)
      have hq4 : 4 ^ (K_bs - j) = 4 * qStep := by
        have : K_bs - j = (K_bs - 1 - j) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hq_next : 4 ^ (K_bs - (j + 1)) = qStep := by congr 1; omega
      have h2_split : (2 : ℤ) ^ (K_bs - j) = 2 * (2 : ℤ) ^ (K_bs - (j + 1)) := by
        have : K_bs - j = (K_bs - (j + 1)) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      set denT : ℤ := (2 : ℤ) ^ (P + 2 * K_bs)
      set m1Q : ℚ := Rat.divInt ((st.1.2 + qStep : ℕ) : ℤ) denT
      set m2Q : ℚ := Rat.divInt ((st.1.2 + 3 * qStep : ℕ) : ℤ) denT
      set E_r := P + 2 * K_bs + g + 4
      set h1Int := approxSupLoop oracle inp (addAt c r.1 m1Q) E_r
      set h2Int := approxSupLoop oracle inp (addAt c r.1 m2Q) E_r
      set shift : ℕ := 2 * (K_bs - j) - 1
      set sRoundInt : ℤ := (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift)).floor
      set sClamped : ℤ := max st.2.1 (min st.2.2 sRoundInt)
      have hm1R : (m1Q : ℝ) = ((st.1.2 + qStep : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
        dsimp [m1Q, denT]; rw [Rat.divInt_eq_div]; push_cast; rfl
      have hm2R : (m2Q : ℝ) = ((st.1.2 + 3 * qStep : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
        dsimp [m2Q, denT]; rw [Rat.divInt_eq_div]; push_cast; rfl
      have h1spec := approxSupLoop_spec hm hbody horacle (c := addAt c r.1 m1Q)
        (by rw [length_addAt, hc]) E_r
      have h2spec := approxSupLoop_spec hm hbody horacle (c := addAt c r.1 m2Q)
        (by rw [length_addAt, hc]) E_r
      rw [ratListToEuclid_addAt hc m1Q] at h1spec
      rw [ratListToEuclid_addAt hc m2Q] at h2spec
      have hqStep_pow : (qStep : ℝ) = (2 : ℝ) ^ (2 * (K_bs - 1 - j)) := by
        dsimp [qStep]
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        push_cast; rfl
      have hdm : (m2Q : ℝ) - (m1Q : ℝ) = 1 / (2 : ℝ) ^ (P + 2 * j + 1) := by
        rw [hm2R, hm1R, ← sub_div]
        have hnum : ((st.1.2 + 3 * qStep : ℕ) : ℝ) - ((st.1.2 + qStep : ℕ) : ℝ) =
            (2 : ℝ) ^ (2 * (K_bs - 1 - j) + 1) := by
          push_cast; rw [hqStep_pow, pow_succ]; ring
        rw [hnum, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
        congr 1; omega
      have hdm_pos : 0 < (m2Q : ℝ) - (m1Q : ℝ) := by rw [hdm]; positivity
      have hsM_tilde : ((h2Int - h1Int : ℤ) : ℝ) / (2 : ℝ) ^ shift / (2 : ℝ) ^ (g + 5) =
          (((h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1)) - ((h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1))) /
            ((m2Q : ℝ) - (m1Q : ℝ)) := by
        rw [hdm, one_div, div_inv_eq_mul, div_div, ← pow_add, ← sub_div, div_mul_eq_mul_div,
          div_eq_div_iff (by positivity) (by positivity)]
        push_cast
        have hexp : shift + (g + 5) + (P + 2 * j + 1) = E_r + 1 := by
          dsimp [shift, E_r]; omega
        calc ((h2Int : ℝ) - (h1Int : ℝ)) * (2 : ℝ) ^ (E_r + 1)
            = ((h2Int : ℝ) - (h1Int : ℝ)) * ((2 : ℝ) ^ (P + 2 * j + 1) *
                (2 : ℝ) ^ (shift + (g + 5))) := by
                  rw [← pow_add, add_comm (P + 2 * j + 1), hexp]
          _ = ((h2Int : ℝ) - (h1Int : ℝ)) * (2 : ℝ) ^ (P + 2 * j + 1) *
                (2 : ℝ) ^ (shift + (g + 5)) := by ring
      have herr_tilde :
          |(((h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1)) - ((h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1))) /
              ((m2Q : ℝ) - (m1Q : ℝ)) -
            (φ (m2Q : ℝ) - φ (m1Q : ℝ)) / ((m2Q : ℝ) - (m1Q : ℝ))| ≤ γ / 16 := by
        rw [← sub_div, abs_div, abs_of_pos hdm_pos, hdm, one_div, div_inv_eq_mul]
        have htri : |((h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - (h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1)) -
            (φ (m2Q : ℝ) - φ (m1Q : ℝ))| ≤ 2 / (2 : ℝ) ^ E_r := by
          have hre : ((h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - (h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1)) -
              (φ (m2Q : ℝ) - φ (m1Q : ℝ)) =
              ((h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - φ (m2Q : ℝ)) -
              ((h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - φ (m1Q : ℝ)) := by ring
          rw [hre]
          calc _ ≤ |(h2Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - φ (m2Q : ℝ)| +
                |(h1Int : ℝ) / (2 : ℝ) ^ (E_r + 1) - φ (m1Q : ℝ)| := abs_sub _ _
            _ ≤ 1 / (2 : ℝ) ^ E_r + 1 / (2 : ℝ) ^ E_r := add_le_add h2spec.2 h1spec.2
            _ = 2 / (2 : ℝ) ^ E_r := by ring
        calc _ ≤ (2 / (2 : ℝ) ^ E_r) * (2 : ℝ) ^ (P + 2 * j + 1) :=
              mul_le_mul_of_nonneg_right htri (by positivity)
          _ ≤ γ / 16 := by
              dsimp only [γ]
              rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              rw [h16, ← pow_add]
              calc 2 * (2 : ℝ) ^ (P + 2 * j + 1) * (2 : ℝ) ^ (g + 4)
                  = (2 : ℝ) ^ (P + 2 * j + 1 + (g + 4) + 1) := by
                    rw [pow_succ, pow_add]; ring
                _ ≤ (2 : ℝ) ^ E_r :=
                    pow_le_pow_right₀ (by norm_num) (by dsimp [E_r]; omega)
                _ = 1 * (2 : ℝ) ^ E_r := (one_mul _).symm
      have hfloor_err : |(sRoundInt : ℝ) / (2 : ℝ) ^ (g + 5) -
          ((h2Int - h1Int : ℤ) : ℝ) / (2 : ℝ) ^ shift / (2 : ℝ) ^ (g + 5)| ≤ γ / 32 := by
        have hfl_le : (sRoundInt : ℝ) ≤ ((h2Int - h1Int : ℤ) : ℝ) / (2 : ℝ) ^ shift := by
          have h1 : (sRoundInt : ℚ) ≤ Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift) :=
            Rat.floor_le _
          have h1R : (sRoundInt : ℝ) ≤ (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift) : ℝ) := by
            exact_mod_cast h1
          rw [Rat.divInt_eq_div] at h1R
          push_cast at h1R ⊢
          exact h1R
        have hfl_gt : ((h2Int - h1Int : ℤ) : ℝ) / (2 : ℝ) ^ shift - 1 < (sRoundInt : ℝ) := by
          have h1 : Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift) < ((sRoundInt + 1 : ℤ) : ℚ) :=
            Rat.lt_floor_add_one _
          have h1R : (Rat.divInt (h2Int - h1Int) ((2 : ℤ) ^ shift) : ℝ) <
              ((sRoundInt + 1 : ℤ) : ℝ) := by exact_mod_cast h1
          rw [Rat.divInt_eq_div] at h1R
          push_cast at h1R ⊢
          linarith
        have h32 : γ / 32 = 1 / (2 : ℝ) ^ (g + 5) := by
          dsimp only [γ]; rw [div_div, pow_add]; norm_num
        rw [h32, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g + 5))]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
      have hsRound_err : |(sRoundInt : ℝ) / (2 : ℝ) ^ (g + 5) -
          (φ (m2Q : ℝ) - φ (m1Q : ℝ)) / ((m2Q : ℝ) - (m1Q : ℝ))| ≤ (3 / 32 : ℝ) * γ := by
        rw [← hsM_tilde] at herr_tilde
        have htri := abs_sub_le ((sRoundInt : ℝ) / (2 : ℝ) ^ (g + 5))
          (((h2Int - h1Int : ℤ) : ℝ) / (2 : ℝ) ^ shift / (2 : ℝ) ^ (g + 5))
          ((φ (m2Q : ℝ) - φ (m1Q : ℝ)) / ((m2Q : ℝ) - (m1Q : ℝ)))
        linarith
      have hsClamped_lo : st.2.1 ≤ sClamped := le_max_left _ _
      have hsClamped_hi : sClamped ≤ st.2.2 := max_le hsLR (min_le_left _ _)
      have hstep_eq : step st =
          if decide (sClamped - st.2.1 ≤ st.2.2 - sClamped) then
            ((j + 1, st.1.2), (st.2.1, sClamped))
          else
            ((j + 1, st.1.2 + 3 * qStep), (sClamped, st.2.2)) := by
        dsimp only [step, secantSearchStep]
        rw [hj_eq]
      rw [hstep_eq]
      by_cases hbr : sClamped - st.2.1 ≤ st.2.2 - sClamped
      · simp only [decide_eq_true hbr, ↓reduceIte]
        refine ⟨trivial, by rw [hq_next]; omega, hsL_ge, hsClamped_lo, hsClamped_hi.trans hsR_le,
          by rw [h2_split] at hwidth; omega, ?_⟩
        intro t₁ t₂ ht₁ h12 ht₂
        have ht₂_m1 : t₂ ≤ (m1Q : ℝ) := by rwa [hm1R, ← hq_next]
        have hm1_b :
            (m1Q : ℝ) ≤ ((st.1.2 + 4 ^ (K_bs - j) : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
          rw [hm1R]
          have hleN : st.1.2 + qStep ≤ st.1.2 + 4 ^ (K_bs - j) := by omega
          exact div_le_div_of_nonneg_right (by exact_mod_cast hleN) (by positivity)
        obtain ⟨hlow_old, hhigh_old⟩ := hslopes t₁ t₂ ht₁ h12 (ht₂_m1.trans hm1_b)
        refine ⟨hlow_old, ?_⟩
        by_cases hhi_case : st.2.2 ≤ sRoundInt
        · have hcl_eq : sClamped = st.2.2 := by
            dsimp [sClamped]; rw [min_eq_left hhi_case, max_eq_right hsLR]
          rw [hcl_eq]; exact hhigh_old
        · have hlt : sRoundInt < st.2.2 := not_le.mp hhi_case
          have hround_le_cl : (sRoundInt : ℝ) ≤ (sClamped : ℝ) := by
            have : sRoundInt ≤ sClamped := by
              dsimp [sClamped]; rw [min_eq_right hlt.le]; exact le_max_right _ _
            exact_mod_cast this
          have hmono_step : (φ t₂ - φ t₁) / (t₂ - t₁) ≤
              (φ (m2Q : ℝ) - φ (m1Q : ℝ)) / ((m2Q : ℝ) - (m1Q : ℝ)) :=
            hmono t₁ t₂ (m1Q : ℝ) (m2Q : ℝ) h12 ht₂_m1 (by linarith)
          have herr_hi := (abs_le.mp hsRound_err).1
          have hdiv_le : (sRoundInt : ℝ) / (2 : ℝ) ^ (g + 5) ≤
              (sClamped : ℝ) / (2 : ℝ) ^ (g + 5) :=
            div_le_div_of_nonneg_right hround_le_cl (by positivity)
          linarith
      · simp only [decide_eq_false hbr, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, by rw [hq_next]; omega, hsL_ge.trans hsClamped_lo, hsClamped_hi, hsR_le,
          by rw [h2_split] at hwidth; omega, ?_⟩
        intro t₁ t₂ ht₁ h12 ht₂
        have ht₁_m2 : (m2Q : ℝ) ≤ t₁ := by rwa [hm2R]
        have ha_m2 : (st.1.2 : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) ≤ (m2Q : ℝ) := by
          rw [hm2R]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_right st.1.2 (3 * qStep))) (by positivity)
        have ht₂_b :
            t₂ ≤ ((st.1.2 + 4 ^ (K_bs - j) : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
          have heq : st.1.2 + 3 * qStep + 4 ^ (K_bs - (j + 1)) = st.1.2 + 4 ^ (K_bs - j) := by
            omega
          rwa [heq] at ht₂
        obtain ⟨hlow_old, hhigh_old⟩ := hslopes t₁ t₂ (ha_m2.trans ht₁_m2) h12 ht₂_b
        refine ⟨?_, hhigh_old⟩
        by_cases hlo_case : sRoundInt ≤ st.2.1
        · have hcl_eq : sClamped = st.2.1 := by
            dsimp [sClamped]; rw [min_eq_right (hlo_case.trans hsLR), max_eq_left hlo_case]
          rw [hcl_eq]; exact hlow_old
        · have hgt : st.2.1 < sRoundInt := not_le.mp hlo_case
          have hcl_le_round : (sClamped : ℝ) ≤ (sRoundInt : ℝ) := by
            have : sClamped ≤ sRoundInt := max_le hgt.le (min_le_right _ _)
            exact_mod_cast this
          have hmono_step : (φ (m2Q : ℝ) - φ (m1Q : ℝ)) / ((m2Q : ℝ) - (m1Q : ℝ)) ≤
              (φ t₂ - φ t₁) / (t₂ - t₁) :=
            hmono (m1Q : ℝ) (m2Q : ℝ) t₁ t₂ (by linarith) ht₁_m2 h12
          have herr_lo := (abs_le.mp hsRound_err).2
          have hdiv_le : (sClamped : ℝ) / (2 : ℝ) ^ (g + 5) ≤
              (sRoundInt : ℝ) / (2 : ℝ) ^ (g + 5) :=
            div_le_div_of_nonneg_right hcl_le_round (by positivity)
          linarith
  obtain ⟨_, ha_le, hsL_ge, hsLR, hsR_le, hwidth, hslopes⟩ := hinv K_bs le_rfl
  rw [Nat.sub_self, pow_zero] at ha_le hwidth
  set st := step^[K_bs] init
  have hsL_abs : st.2.1.natAbs ≤ 2 ^ (g + 5) := by
    zify; rw [abs_le]; exact ⟨hsL_ge, hsLR.trans hsR_le⟩
  have ha_lt : st.1.2 < 4 ^ K_bs := by omega
  set t_r : ℝ := ((2 * st.1.2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs + 1)
  set τ_r : ℝ := 1 / (2 : ℝ) ^ (P + 2 * K_bs + 1)
  have hτ_pos : 0 < τ_r := by positivity
  have hsub_eq : t_r - τ_r = (st.1.2 : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
    dsimp [t_r, τ_r]; rw [pow_succ]; push_cast; field_simp; ring
  have hadd_eq : t_r + τ_r = ((st.1.2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (P + 2 * K_bs) := by
    dsimp [t_r, τ_r]; rw [pow_succ]; push_cast; field_simp; ring
  have hright := (hslopes t_r (t_r + τ_r) (by linarith [hsub_eq, hτ_pos]) (by linarith)
    (by rw [hadd_eq]; simp)).2
  have hleft := (hslopes (t_r - τ_r) t_r (by rw [hsub_eq]) (by linarith)
    (by rw [Nat.sub_self, pow_zero]; linarith [hadd_eq, hτ_pos])).1
  have hR_minus_L : (st.2.2 : ℝ) / (2 : ℝ) ^ (g + 5) ≤
      (st.2.1 : ℝ) / (2 : ℝ) ^ (g + 5) + γ / 32 := by
    have hdiff_le : (st.2.2 : ℝ) - (st.2.1 : ℝ) ≤ 1 := by exact_mod_cast hwidth
    have h32 : γ / 32 = 1 / (2 : ℝ) ^ (g + 5) := by
      dsimp only [γ]; rw [div_div, pow_add]; norm_num
    rw [h32, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsub1 : t_r + τ_r - t_r = τ_r := by ring
  have hsub2 : t_r - (t_r - τ_r) = τ_r := by ring
  rw [hsub1] at hright
  rw [hsub2] at hleft
  have hγ_pos : 0 < γ := by positivity
  change st.1.2 < 4 ^ K_bs ∧ st.2.1.natAbs ≤ 2 ^ (g + 5) ∧
    (φ (t_r + τ_r) - φ t_r) / τ_r ≤ (st.2.1 : ℝ) / (2 : ℝ) ^ (g + 5) + γ / 8 ∧
    (st.2.1 : ℝ) / (2 : ℝ) ^ (g + 5) - γ / 8 ≤ (φ t_r - φ (t_r - τ_r)) / τ_r
  exact ⟨ha_lt, hsL_abs, by linarith, by linarith⟩

/-! ### Stage 3: Coordinate-by-Coordinate Inexact LMO (`coordLmoLoop`) -/

/-- State of coordinate-by-coordinate LMO: `(r, cCur, sRev)`. -/
abbrev CoordLmoState : Type := (ℕ × List ℚ) × List ℤ

/-- Exponent `P_r = (g + 2) + r * (3 * g + 16)` for coordinate `r`. -/
@[expose] def coordExp (g r : ℕ) : ℕ :=
  (g + 2) + r * (3 * g + 16)

theorem coordExp_eq_formula (g r : ℕ) :
    coordExp g r = (g + 2) + r * (3 * g + 16) := rfl

@[gcongr]
theorem coordExp_mono {g₁ g₂ r₁ r₂ : ℕ} (hg : g₁ ≤ g₂) (hr : r₁ ≤ r₂) :
    coordExp g₁ r₁ ≤ coordExp g₂ r₂ := by
  dsimp [coordExp]; gcongr

/-- Single deterministic step of coordinate-by-coordinate LMO. -/
@[expose] def coordLmoStep (oracle : WvalQuery → Bool) (inp : CenteredWmemInput) (g : ℕ)
    (st : CoordLmoState) : CoordLmoState :=
  let r := st.1.1
  let cCur := st.1.2
  let P_r := coordExp g r
  let K_bs := g + 6
  let res := secantSearchLoop oracle inp cCur r P_r g
  let t_r : ℚ := Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (P_r + 2 * K_bs + 1))
  ((r + 1, addAt cCur r t_r), res.2 :: st.2)

theorem coordLmoStep_eq_cons (oracle : WvalQuery → Bool) (inp : CenteredWmemInput) (g : ℕ)
    (st : CoordLmoState) :
    coordLmoStep oracle inp g st =
      let res := secantSearchLoop oracle inp st.1.2 st.1.1 (coordExp g st.1.1) g
      let t_r : ℚ :=
        Rat.divInt ((2 * res.1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (coordExp g st.1.1 + 2 * (g + 6) + 1))
      ((st.1.1 + 1, addAt st.1.2 st.1.1 t_r), res.2 :: st.2) := rfl

/-- Coordinate-by-coordinate inexact LMO returning an integer list `sInt` of length `m`
representing `ŝ = sInt / 2^(g + 5)` within `ℓ_∞`-distance `2^(-g)` of a `2^(-g)`-optimal point
`s* ∈ K₁`. -/
@[expose] def coordLmoLoop (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (g : ℕ) : List ℤ :=
  (((coordLmoStep oracle inp g)^[c.length] ((0, c), [])).2).reverse

theorem coordLmoLoop_eq_iterate (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (c : List ℚ) (g : ℕ) :
    coordLmoLoop oracle inp c g =
      (((coordLmoStep oracle inp g)^[c.length] ((0, c), [])).2).reverse := rfl

private theorem geom_two_sum_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ i ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ∑ i ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (i + 1) =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]; ring
    rw [Finset.sum_range_succ']
    simp only [pow_zero, div_one, hpow]
    linarith

theorem coordLmoLoop_spec {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {inp : CenteredWmemInput} (hm : inp.center.length = m)
    (hbody : IsWellBoundedCenteredBody K (ratListToEuclid m inp.center) (inp.r : ℝ) (inp.R : ℝ))
    {oracle : WvalQuery → Bool}
    (horacle : ∀ w : WvalQuery, w.coeffs.length = m → 0 < w.tol →
      ValidWvalReply K w.coeffs w.rhs w.tol (oracle w))
    {c : List ℚ} (hc : c.length = m) (g : ℕ) :
    let sInt := coordLmoLoop oracle inp c g
    let γ : ℝ := 1 / (2 : ℝ) ^ g
    sInt.length = m ∧ (∀ z ∈ sInt, z.natAbs ≤ 2 ^ (g + 5)) ∧
      ∃ s_star ∈ normBody K (ratListToEuclid m inp.center) (inp.R : ℝ),
        (∀ r : Fin m, |s_star r - ((sInt.getD r.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ (g + 5)| ≤ γ) ∧
        supNormBody K (ratListToEuclid m inp.center) (inp.R : ℝ) (ratListToEuclid m c) - γ ≤
          ⟪ratListToEuclid m c, s_star⟫ := by
  set a₀ := ratListToEuclid m inp.center
  set K_bs := g + 6
  set γ : ℝ := 1 / (2 : ℝ) ^ g
  set step := coordLmoStep oracle inp g
  set init : CoordLmoState := ((0, c), [])
  set stAt : ℕ → CoordLmoState := fun k ↦ step^[k] init
  have hst_basic : ∀ k ≤ m,
      (stAt k).1.1 = k ∧ (stAt k).1.2.length = m ∧ (stAt k).2.length = k ∧
      (∀ z ∈ (stAt k).2, z.natAbs ≤ 2 ^ (g + 5)) := by
    intro k hk
    induction k with
    | zero => simp [stAt, init, hc]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have hsucc : stAt (k + 1) = step (stAt k) := Function.iterate_succ_apply' ..
      rw [hsucc]
      dsimp only [step, coordLmoStep]
      rw [h1]
      have hsec := secantSearchLoop_spec hm hbody horacle h2 ⟨k, by omega⟩ (coordExp g k) g
      refine ⟨rfl, by rw [length_addAt, h2], by simp [h3], fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hsec.2.1
      · exact h4 z hmem
  let resAt (k : Fin m) : ℕ × ℤ :=
    secantSearchLoop oracle inp (stAt k.1).1.2 k.1 (coordExp g k.1) g
  let tAt (k : Fin m) : ℚ :=
    Rat.divInt ((2 * (resAt k).1 + 1 : ℕ) : ℤ) ((2 : ℤ) ^ (coordExp g k.1 + 2 * K_bs + 1))
  have htAt_bounds :
      ∀ k : Fin m, 0 ≤ (tAt k : ℝ) ∧ (tAt k : ℝ) ≤ 1 / (2 : ℝ) ^ (coordExp g k.1) := by
    intro k
    have hk_len := (hst_basic k.1 k.2.le).2.1
    have hsec := secantSearchLoop_spec hm hbody horacle hk_len k (coordExp g k.1) g
    have ha_lt : (resAt k).1 < 4 ^ K_bs := hsec.1
    have htR : (tAt k : ℝ) =
        ((2 * (resAt k).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (coordExp g k.1 + 2 * K_bs + 1) := by
      dsimp [tAt]; rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [htR]
    refine ⟨by positivity, ?_⟩
    have hnum_le : 2 * (resAt k).1 + 1 ≤ 2 ^ (2 * K_bs + 1) := by
      have h4 : 4 ^ K_bs = 2 ^ (2 * K_bs) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4] at ha_lt
      rw [pow_succ]; omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      add_assoc (coordExp g k.1) (2 * K_bs) 1, pow_add]
    have hnumR : ((2 * (resAt k).1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * K_bs + 1) := by
      exact_mod_cast hnum_le
    rw [mul_comm ((2 : ℝ) ^ (coordExp g k.1))]
    exact mul_le_mul_of_nonneg_right hnumR (by positivity)
  have hst_euclid : ∀ k (hk : k ≤ m),
      ratListToEuclid m (stAt k).1.2 =
        ratListToEuclid m c +
          ∑ j : Fin m, if j.1 < k then (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0 := by
    intro k hk
    induction k with
    | zero => simp [stAt, init]
    | succ k ih =>
      have hsucc : stAt (k + 1) = step (stAt k) := Function.iterate_succ_apply' ..
      obtain ⟨hk1, hk2, _, _⟩ := hst_basic k (by omega)
      rw [hsucc]
      dsimp only [step, coordLmoStep]
      rw [hk1]
      let kF : Fin m := ⟨k, hk⟩
      have hadd := ratListToEuclid_addAt hk2 (r := kF) (tAt kF)
      rw [hadd, ih (by omega), add_assoc]
      congr 1
      have hsplit : ∑ j : Fin m, (if j.1 < k + 1 then
            (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0) =
          (∑ j : Fin m, if j.1 < k then
            (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0) +
          (tAt kF : ℝ) • EuclideanSpace.single kF (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kF),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ kF)]
        have hk_not : ¬ kF.1 < k := by dsimp [kF]; omega
        have hk_lt : kF.1 < k + 1 := by dsimp [kF]; omega
        simp only [hk_lt, hk_not, ↓reduceIte, zero_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : j.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
        by_cases h : j.1 < k
        · simp only [h, hiff.mpr h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      exact hsplit.symm
  have hsInt_getD : ∀ k (hk : k ≤ m) (j : Fin m) (hjk : j.1 < k),
      ((stAt k).2.reverse).getD j.1 0 = (resAt j).2 := by
    intro k hk
    induction k with
    | zero => intro j hjk; omega
    | succ k ih =>
      intro j hjk
      have hsucc : stAt (k + 1) = step (stAt k) := Function.iterate_succ_apply' ..
      obtain ⟨hk1, _, hklen, _⟩ := hst_basic k (by omega)
      rw [hsucc]
      dsimp only [step, coordLmoStep]
      rw [hk1, List.reverse_cons]
      have hrev_len : (stAt k).2.reverse.length = k := by rw [List.length_reverse, hklen]
      by_cases hlt : j.1 < k
      · have hjlen : j.1 < (stAt k).2.reverse.length := by rwa [hrev_len]
        have hjapp : j.1 < ((stAt k).2.reverse ++ [(resAt ⟨k, hk⟩).2]).length := by
          rw [List.length_append, hrev_len]; simp; omega
        rw [List.getD_eq_getElem _ _ hjapp, List.getElem_append_left hjlen,
          ← List.getD_eq_getElem _ _ hjlen]
        exact ih (by omega) j hlt
      · have hj_eq : j.1 = k := by omega
        have hjeq : j = ⟨k, hk⟩ := Fin.ext hj_eq
        subst hjeq
        have hjapp : k < ((stAt k).2.reverse ++ [(resAt ⟨k, hk⟩).2]).length := by
          rw [List.length_append, hrev_len]; simp
        rw [List.getD_eq_getElem _ _ hjapp, List.getElem_append_right (by rw [hrev_len])]
        simp [hrev_len]
  obtain ⟨s_star, hs_mem, _, hs_max⟩ :=
    exists_max_supNormBody hbody (ratListToEuclid m (stAt m).1.2)
  have htail_bound : ∀ (k : ℕ),
      ∑ j : Fin m, (if k ≤ j.1 then (tAt j : ℝ) else 0) ≤ 2 / (2 : ℝ) ^ (coordExp g k) := by
    intro k
    have hstep_le : ∀ j : Fin m, k ≤ j.1 →
        (tAt j : ℝ) ≤ (1 / (2 : ℝ) ^ (coordExp g k)) * (1 / (2 : ℝ) ^ (j.1 - k)) := fun j hkj ↦ by
      calc (tAt j : ℝ) ≤ 1 / (2 : ℝ) ^ (coordExp g j.1) := (htAt_bounds j).2
        _ ≤ 1 / (2 : ℝ) ^ (coordExp g k + (j.1 - k)) := by
            refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
            dsimp [coordExp]
            have hmul : (j.1 - k) * (3 * g + 16) ≥ j.1 - k :=
              Nat.le_mul_of_pos_right _ (by omega)
            have hadd : k + (j.1 - k) = j.1 := by omega
            have hdist : j.1 * (3 * g + 16) = k * (3 * g + 16) + (j.1 - k) * (3 * g + 16) := by
              rw [← Nat.add_mul, hadd]
            omega
        _ = (1 / (2 : ℝ) ^ (coordExp g k)) * (1 / (2 : ℝ) ^ (j.1 - k)) := by
            rw [pow_add]; ring
    calc ∑ j : Fin m, (if k ≤ j.1 then (tAt j : ℝ) else 0)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
            (1 / (2 : ℝ) ^ (coordExp g k)) * (1 / (2 : ℝ) ^ (j.1 - k)) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum fun j hj ↦ hstep_le j (Finset.mem_filter.mp hj).2
      _ = (1 / (2 : ℝ) ^ (coordExp g k)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
              (1 / (2 : ℝ) ^ (j.1 - k)) := by rw [← Finset.mul_sum]
      _ ≤ (1 / (2 : ℝ) ^ (coordExp g k)) *
            ∑ i ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ i := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hinj : Set.InjOn (fun j : Fin m ↦ j.1 - k)
              (Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1)) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : k ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hb' : k ≤ b.1 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          have hsub :
              (Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1)).image (fun j : Fin m ↦ j.1 - k) ⊆
                Finset.range m := by
            intro i hi
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_image (f := fun i ↦ (1 : ℝ) / (2 : ℝ) ^ i) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / (2 : ℝ) ^ (coordExp g k)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_two_sum_le m) (by positivity)
      _ = 2 / (2 : ℝ) ^ (coordExp g k) := by ring
  obtain ⟨_, _, hlen_m, hmem_m⟩ := hst_basic m le_rfl
  have hsInt_eq : coordLmoLoop oracle inp c g = (stAt m).2.reverse := by
    dsimp only [coordLmoLoop, stAt, step, init]; rw [hc]
  refine ⟨by rw [hsInt_eq, List.length_reverse, hlen_m],
    fun z hz ↦ hmem_m z (List.mem_reverse.mp (hsInt_eq ▸ hz)),
    s_star, hs_mem, ?_, ?_⟩
  · intro r
    rw [hsInt_eq, hsInt_getD m le_rfl r r.2]
    have hsec :=
      secantSearchLoop_spec hm hbody horacle (hst_basic r.1 r.2.le).2.1 r (coordExp g r.1) g
    set τ_r : ℝ := 1 / (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1)
    have hτ_pos : 0 < τ_r := by positivity
    set c_r := ratListToEuclid m (stAt r.1).1.2
    set c_rp1 := ratListToEuclid m (stAt (r.1 + 1)).1.2
    set c_m := ratListToEuclid m (stAt m).1.2
    have hc_rp1_eq : c_rp1 = c_r + (tAt r : ℝ) • EuclideanSpace.single r (1 : ℝ) := by
      have hsucc : stAt (r.1 + 1) = step (stAt r.1) := Function.iterate_succ_apply' ..
      dsimp only [c_rp1]
      rw [hsucc]; dsimp only [step, coordLmoStep]
      rw [(hst_basic r.1 r.2.le).1]
      exact ratListToEuclid_addAt (hst_basic r.1 r.2.le).2.1 (r := r) (tAt r)
    have hdiff_tail : ∀ x ∈ normBody K a₀ (inp.R : ℝ),
        |⟪c_m - c_rp1, x⟫| ≤ 2 / (2 : ℝ) ^ (coordExp g (r.1 + 1)) := fun x hx ↦ by
      have hx1 : ∀ j : Fin m, |x j| ≤ 1 := fun j ↦ by
        have h1 : ‖x‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hx
        have h2 : |x j| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        exact h2.trans h1
      have hcm : c_m - c_rp1 = ∑ j : Fin m,
          if r.1 + 1 ≤ j.1 then (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0 := by
        dsimp only [c_m, c_rp1]
        rw [hst_euclid m le_rfl, hst_euclid (r.1 + 1) r.2, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1 < m := j.2
        simp only [hj, ↓reduceIte]
        by_cases hlt : j.1 < r.1 + 1
        · have hnot : ¬ r.1 + 1 ≤ j.1 := by omega
          simp only [hlt, hnot, ↓reduceIte, sub_self]
        · have hge : r.1 + 1 ≤ j.1 := by omega
          simp only [hlt, hge, ↓reduceIte, sub_zero]
      rw [hcm, sum_inner]
      calc |∑ j : Fin m, ⟪if r.1 + 1 ≤ j.1 then
              (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0, x⟫|
          ≤ ∑ j : Fin m, |⟪if r.1 + 1 ≤ j.1 then
              (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0, x⟫| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (if r.1 + 1 ≤ j.1 then (tAt j : ℝ) else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hge : r.1 + 1 ≤ j.1
            · simp only [hge, ↓reduceIte, inner_smul_left, EuclideanSpace.inner_single_left,
                starRingEnd_apply, star_trivial, one_mul, abs_mul,
                abs_of_nonneg (htAt_bounds j).1]
              calc (tAt j : ℝ) * |x j| ≤ (tAt j : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left (hx1 j) (htAt_bounds j).1
                _ = (tAt j : ℝ) := mul_one _
            · simp only [hge, ↓reduceIte, inner_zero_left, abs_zero, le_refl]
        _ ≤ 2 / (2 : ℝ) ^ (coordExp g (r.1 + 1)) := htail_bound (r.1 + 1)
    set Δ_bd : ℝ := 2 / (2 : ℝ) ^ (coordExp g (r.1 + 1))
    have hs_near : supNormBody K a₀ (inp.R : ℝ) c_rp1 - 2 * Δ_bd ≤ ⟪c_rp1, s_star⟫ := by
      obtain ⟨z, hz, hze, _⟩ := exists_max_supNormBody hbody c_rp1
      have h1 := hs_max z hz
      have h2 := (abs_le.mp (hdiff_tail s_star hs_mem)).2
      have h3 := (abs_le.mp (hdiff_tail z hz)).1
      rw [inner_sub_left] at h2 h3
      rw [← hze]
      linarith
    have h2Δ_div : 2 * Δ_bd / τ_r ≤ γ / 2 := by
      dsimp only [Δ_bd, τ_r, γ]
      rw [div_div, one_div ((2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1)), div_inv_eq_mul,
        mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul]
      have hmul : 2 * 2 * (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1) * ((2 : ℝ) ^ g * 2) =
          (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1 + g + 3) := by
        have : 2 * 2 * (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1) * ((2 : ℝ) ^ g * 2) =
            (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1) * (2 : ℝ) ^ g * (2 : ℝ) ^ 3 := by ring
        rw [this, ← pow_add, ← pow_add]
      have hle : (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1 + g + 3) ≤
          (2 : ℝ) ^ (coordExp g (r.1 + 1)) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        dsimp [coordExp, K_bs]; ring_nf; omega
      linarith
    set φ_r : ℝ → ℝ := fun t ↦
      supNormBody K a₀ (inp.R : ℝ) (c_r + t • EuclideanSpace.single r (1 : ℝ))
    have ht_eq : (tAt r : ℝ) =
        ((2 * (resAt r).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (coordExp g r.1 + 2 * K_bs + 1) := by
      dsimp [tAt]; rw [Rat.divInt_eq_div]; push_cast; rfl
    have hright_bound :
        s_star r ≤ (φ_r ((tAt r : ℝ) + τ_r) - φ_r (tAt r : ℝ)) / τ_r + 2 * Δ_bd / τ_r := by
      obtain ⟨_, _, hze, hzmax⟩ :=
        exists_max_supNormBody hbody (c_r + ((tAt r : ℝ) + τ_r) • EuclideanSpace.single r (1 : ℝ))
      have h1 := hzmax s_star hs_mem
      have hinner : ⟪c_r + ((tAt r : ℝ) + τ_r) • EuclideanSpace.single r (1 : ℝ), s_star⟫ =
          ⟪c_rp1, s_star⟫ + τ_r * s_star r := by
        rw [hc_rp1_eq, add_smul, ← add_assoc, inner_add_left, inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp
      have hφ_tr : φ_r (tAt r : ℝ) = supNormBody K a₀ (inp.R : ℝ) c_rp1 := by
        dsimp [φ_r]; rw [hc_rp1_eq]
      rw [hinner, hze] at h1
      have h2 : τ_r * s_star r ≤ φ_r ((tAt r : ℝ) + τ_r) - φ_r (tAt r : ℝ) + 2 * Δ_bd := by
        rw [hφ_tr]; linarith
      rw [← add_div, le_div_iff₀ hτ_pos]
      linarith
    have hleft_bound :
        (φ_r (tAt r : ℝ) - φ_r ((tAt r : ℝ) - τ_r)) / τ_r - 2 * Δ_bd / τ_r ≤ s_star r := by
      obtain ⟨_, _, hze, hzmax⟩ :=
        exists_max_supNormBody hbody (c_r + ((tAt r : ℝ) - τ_r) • EuclideanSpace.single r (1 : ℝ))
      have h1 := hzmax s_star hs_mem
      have hinner : ⟪c_r + ((tAt r : ℝ) - τ_r) • EuclideanSpace.single r (1 : ℝ), s_star⟫ =
          ⟪c_rp1, s_star⟫ - τ_r * s_star r := by
        rw [hc_rp1_eq, sub_smul, ← add_sub_assoc, inner_sub_left, inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp
      have hφ_tr : φ_r (tAt r : ℝ) = supNormBody K a₀ (inp.R : ℝ) c_rp1 := by
        dsimp [φ_r]; rw [hc_rp1_eq]
      rw [hinner, hze] at h1
      have h2 : φ_r (tAt r : ℝ) - φ_r ((tAt r : ℝ) - τ_r) - 2 * Δ_bd ≤ τ_r * s_star r := by
        rw [hφ_tr]; linarith
      rw [← sub_div, div_le_iff₀ hτ_pos]
      linarith
    rw [abs_le]
    have hsr1 : (φ_r ((tAt r : ℝ) + τ_r) - φ_r (tAt r : ℝ)) / τ_r ≤
        ((resAt r).2 : ℝ) / (2 : ℝ) ^ (g + 5) + γ / 8 := by
      simpa [ht_eq, resAt, φ_r, c_r, τ_r, K_bs, γ] using hsec.2.2.1
    have hsr2 : ((resAt r).2 : ℝ) / (2 : ℝ) ^ (g + 5) - γ / 8 ≤
        (φ_r (tAt r : ℝ) - φ_r ((tAt r : ℝ) - τ_r)) / τ_r := by
      simpa [ht_eq, resAt, φ_r, c_r, τ_r, K_bs, γ] using hsec.2.2.2
    have hγ_pos : 0 < γ := by positivity
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨x_opt, hx_opt, hopt_eq, _⟩ := exists_max_supNormBody hbody (ratListToEuclid m c)
    have hdiff_all : ∀ x ∈ normBody K a₀ (inp.R : ℝ),
        |⟪ratListToEuclid m (stAt m).1.2 - ratListToEuclid m c, x⟫| ≤ γ / 2 := fun x hx ↦ by
      have hx1 : ∀ j : Fin m, |x j| ≤ 1 := fun j ↦ by
        have h1 : ‖x‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hx
        have h2 : |x j| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        exact h2.trans h1
      rw [hst_euclid m le_rfl, add_sub_cancel_left, sum_inner]
      calc |∑ j : Fin m, ⟪if j.1 < m then
              (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0, x⟫|
          ≤ ∑ j : Fin m, |⟪if j.1 < m then
              (tAt j : ℝ) • EuclideanSpace.single j (1 : ℝ) else 0, x⟫| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (if 0 ≤ j.1 then (tAt j : ℝ) else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [j.2, Nat.zero_le, ↓reduceIte, inner_smul_left,
              EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, abs_mul,
              abs_of_nonneg (htAt_bounds j).1]
            calc (tAt j : ℝ) * |x j| ≤ (tAt j : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (hx1 j) (htAt_bounds j).1
              _ = (tAt j : ℝ) := mul_one _
        _ ≤ 2 / (2 : ℝ) ^ (coordExp g 0) := htail_bound 0
        _ = γ / 2 := by
            dsimp [coordExp, γ]; rw [pow_add]; ring
    have h1 := hs_max x_opt hx_opt
    have h2 := (abs_le.mp (hdiff_all s_star hs_mem)).2
    have h3 := (abs_le.mp (hdiff_all x_opt hx_opt)).1
    rw [inner_sub_left] at h2 h3
    rw [← hopt_eq]
    linarith

end CslibFrontier.Complexity
