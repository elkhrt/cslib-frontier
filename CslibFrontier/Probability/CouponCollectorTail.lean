module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.UniformOn

/-!
# General-Distribution Coupon Collector Tail Lower Bounds

For an arbitrary probability measure `ν` on a measurable space `α` with measurable singletons,
and `n` distinct target coupons `s : Fin n → α`, consider `N` independent draws distributed
according to the product measure `μ_N := Measure.pi (fun _ : Fin N ↦ ν)` on `Fin N → α`.

Writing `missedCoupon s ω` for the event `∃ i : Fin n, ∀ j : Fin N, ω j ≠ s i` that at least one
coupon in `range s` is missed, and `missedCouponCount s ω` for the number `M(ω)` of missed
coupons, this module proves by the second-moment method:

1. **Exact first and second moments**:
   `∫ ω, (M ω : ℝ) ∂μ_N = ∑ i : Fin n, (1 - ν.real {s i}) ^ N` and
   `∫ ω, (M ω : ℝ) ^ 2 ∂μ_N = ∑ i : Fin n, (1 - p_i)^N + ∑ i, ∑ k ≠ i, (1 - p_i - p_k)^N`.
2. **Jensen lower bound on the expected miss count**:
   `(n : ℝ) * (1 - 1 / (n : ℝ)) ^ N ≤ ∑ i : Fin n, (1 - ν.real {s i}) ^ N`.
3. **Negative-correlation variance bound**:
   `Var[(M : ℝ); μ_N] ≤ ∫ M`.
4. **Chebyshev miss-probability lower bounds (`probReal_missedCoupon_ge`)** and non-asymptotic /
   asymptotic high-probability lower bounds (`tendsto_probReal_missedCoupon_one`).

## Main definitions

* `CslibFrontier.Probability.missedCoupon`, `CslibFrontier.Probability.missedCouponCount`.

## Main results

* `CslibFrontier.Probability.integral_missedCouponCount`,
  `CslibFrontier.Probability.jensen_sum_one_sub_pow_le`,
  `CslibFrontier.Probability.variance_missedCouponCount_le`,
  `CslibFrontier.Probability.probReal_missedCoupon_ge`,
  `CslibFrontier.Probability.tendsto_probReal_missedCoupon_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace CslibFrontier.Probability

/-! ### Miss event, missed-coupon count, and measurability -/

section Definitions

/-- The event predicate that `N` draws `ω : Fin N → α` miss at least one coupon from
`s : Fin n → α`. -/
def missedCoupon {α : Type*} {n N : ℕ} (s : Fin n → α) (ω : Fin N → α) : Prop :=
  ∃ i : Fin n, ∀ j : Fin N, ω j ≠ s i

/-- Unfolding characterization of `ProbabilityTheory.missedCoupon`. -/
theorem missedCoupon_def {α : Type*} {n N : ℕ} (s : Fin n → α) (ω : Fin N → α) :
    missedCoupon s ω ↔ ∃ i : Fin n, ∀ j : Fin N, ω j ≠ s i := Iff.rfl

/-- Characterization of `missedCoupon` for the canonical inclusion `Fin.val : Fin n → ℕ`. -/
theorem missedCoupon_finVal_iff {n N : ℕ} (ω : Fin N → ℕ) :
    missedCoupon (Fin.val : Fin n → ℕ) ω ↔ ∃ i < n, ∀ j : Fin N, ω j ≠ i := by
  simp only [missedCoupon_def]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hin, hi⟩ ↦ ⟨⟨i, hin⟩, hi⟩⟩

/-- The number of coupons in `s : Fin n → α` missed by the `N` draws `ω : Fin N → α`. -/
noncomputable def missedCouponCount {α : Type*} {n N : ℕ} (s : Fin n → α)
    (ω : Fin N → α) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin N, ω j ≠ s i).card

/-- Card formula for `missedCouponCount` when `α` has decidable equality. -/
theorem missedCouponCount_eq_card {α : Type*} [DecidableEq α] {n N : ℕ} (s : Fin n → α)
    (ω : Fin N → α) :
    missedCouponCount s ω = (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin N, ω j ≠ s i).card := by
  classical
  unfold missedCouponCount
  congr 1
  ext i
  simp

/-- Expansion of `(missedCouponCount s ω : ℝ)` as a sum of miss-event indicators. -/
theorem cast_missedCouponCount_eq_sum_indicator {α : Type*} {n N : ℕ} (s : Fin n → α)
    (ω : Fin N → α) :
    (missedCouponCount s ω : ℝ) =
      ∑ i : Fin n, ({ω' : Fin N → α | ∀ j : Fin N, ω' j ≠ s i}.indicator
        (1 : (Fin N → α) → ℝ) ω) := by
  classical
  have hcard : missedCouponCount s ω =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin N, ω j ≠ s i).card := by
    unfold missedCouponCount
    congr 1
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : ∀ j : Fin N, ω j ≠ s i
  · simp [hi]
  · simp [hi]

/-- The number of missed coupons is at most `n`. -/
theorem missedCouponCount_le {α : Type*} {n N : ℕ} (s : Fin n → α) (ω : Fin N → α) :
    missedCouponCount s ω ≤ n := by
  classical
  have hcard : missedCouponCount s ω =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin N, ω j ≠ s i).card := by
    unfold missedCouponCount
    congr 1
  rw [hcard]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- `missedCoupon s ω` holds if and only if at least one coupon is missed (`0 < M ω`). -/
theorem missedCoupon_iff_missedCouponCount_pos {α : Type*} {n N : ℕ} (s : Fin n → α)
    (ω : Fin N → α) :
    missedCoupon s ω ↔ 0 < missedCouponCount s ω := by
  classical
  have hcard : missedCouponCount s ω =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin N, ω j ≠ s i).card := by
    unfold missedCouponCount
    congr 1
  rw [hcard, Finset.card_pos, missedCoupon_def]
  simp [Finset.Nonempty]

/-- All coupons are collected (`missedCouponCount s ω = 0`) if and only if `¬ missedCoupon s ω`. -/
@[simp, grind =]
theorem missedCouponCount_eq_zero_iff {α : Type*} {n N : ℕ} (s : Fin n → α) (ω : Fin N → α) :
    missedCouponCount s ω = 0 ↔ ¬ missedCoupon s ω := by
  rw [missedCoupon_iff_missedCouponCount_pos, Nat.pos_iff_ne_zero, not_not]

private def avoidCouponSet {α : Type*} (N : ℕ) (a : α) : Set (Fin N → α) :=
  {ω : Fin N → α | ∀ j : Fin N, ω j ≠ a}

private lemma avoidCouponSet_eq_pi {α : Type*} (N : ℕ) (a : α) :
    avoidCouponSet N a = Set.univ.pi fun _ : Fin N ↦ ({a} : Set α)ᶜ := by
  ext ω
  simp [avoidCouponSet]

private lemma measurableSet_avoidCouponSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (N : ℕ) (a : α) :
    MeasurableSet (avoidCouponSet N a) := by
  rw [avoidCouponSet_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton a).compl

/-- Measurability of the missed-coupon event `{ω | missedCoupon s ω}` when singletons in `α`
are measurable. -/
theorem measurableSet_missedCoupon {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n N : ℕ} (s : Fin n → α) :
    MeasurableSet {ω : Fin N → α | missedCoupon s ω} := by
  have heq : {ω : Fin N → α | missedCoupon s ω} = ⋃ i : Fin n, avoidCouponSet N (s i) := by
    ext ω
    simp [missedCoupon_def, avoidCouponSet]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_avoidCouponSet N (s i)

/-- Measurability of the missed-coupon count `missedCouponCount s : (Fin N → α) → ℕ`. -/
theorem measurable_missedCouponCount {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n N : ℕ} (s : Fin n → α) :
    Measurable (missedCouponCount s : (Fin N → α) → ℕ) := by
  have hreal : Measurable (fun ω : Fin N → α ↦ (missedCouponCount s ω : ℝ)) := by
    have heq : (fun ω : Fin N → α ↦ (missedCouponCount s ω : ℝ)) =
        fun ω ↦ ∑ i : Fin n, (avoidCouponSet N (s i)).indicator (1 : (Fin N → α) → ℝ) ω := by
      ext ω
      exact cast_missedCouponCount_eq_sum_indicator s ω
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator (measurableSet_avoidCouponSet N (s i))
  intro t _
  have hpre : (missedCouponCount s : (Fin N → α) → ℕ) ⁻¹' t =
      (fun ω : Fin N → α ↦ (missedCouponCount s ω : ℝ)) ⁻¹' (Nat.cast '' t) := by
    ext ω
    simp [Set.mem_preimage]
  rw [hpre]
  exact hreal (Set.Countable.measurableSet ((Set.to_countable t).image Nat.cast))

/-- On any probability space over `Fin N → α`, the real-valued missed-coupon count lies in
`L²`. -/
theorem memLp_cast_missedCouponCount {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n N : ℕ} (s : Fin n → α) :
    MemLp (fun ω : Fin N → α ↦ (missedCouponCount s ω : ℝ)) 2 (Measure.pi fun _ : Fin N ↦ ν) := by
  refine MemLp.of_bound
    ((measurable_from_top.comp (measurable_missedCouponCount s)).aestronglyMeasurable) n
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (missedCouponCount_le s ω)

end Definitions

/-! ### Exact moments, Jensen bound, and negative-correlation variance bound -/

section Moments

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma probReal_avoidCouponSet (ν : Measure α) [IsProbabilityMeasure ν]
    (N : ℕ) (a : α) :
    (Measure.pi fun _ : Fin N ↦ ν).real (avoidCouponSet N a) = (1 - ν.real {a}) ^ N := by
  rw [avoidCouponSet_eq_pi, measureReal_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_singleton a)]

private lemma probReal_avoidCouponSet_inter_of_ne (ν : Measure α) [IsProbabilityMeasure ν]
    (N : ℕ) {a b : α} (hab : a ≠ b) :
    (Measure.pi fun _ : Fin N ↦ ν).real (avoidCouponSet N a ∩ avoidCouponSet N b) =
      (1 - ν.real {a} - ν.real {b}) ^ N := by
  have hinter : avoidCouponSet N a ∩ avoidCouponSet N b =
      Set.univ.pi fun _ : Fin N ↦ ({a, b} : Set α)ᶜ := by
    ext ω
    simp [avoidCouponSet, not_or, forall_and]
  have hmeas_ab : MeasurableSet ({a, b} : Set α) :=
    (measurableSet_singleton b).insert a
  have hunion : ({a, b} : Set α) = {a} ∪ {b} := Set.insert_eq a {b}
  have hdisj : Disjoint ({a} : Set α) {b} := Set.disjoint_singleton.mpr hab
  have hmeas_real : ν.real ({a, b} : Set α) = ν.real {a} + ν.real {b} := by
    rw [hunion, measureReal_def, measure_union hdisj (measurableSet_singleton b),
      ENNReal.toReal_add (measure_ne_top ν {a}) (measure_ne_top ν {b}), ← measureReal_def,
      ← measureReal_def]
  rw [hinter, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hmeas_ab,
    hmeas_real, sub_add_eq_sub_sub]

private lemma sum_probReal_singleton_le_one (ν : Measure α) [IsProbabilityMeasure ν]
    {n : ℕ} {s : Fin n → α} (hs : Function.Injective s) :
    ∑ i : Fin n, ν.real {s i} ≤ 1 := by
  have hdisj : Pairwise fun i j : Fin n ↦ Disjoint ({s i} : Set α) {s j} :=
    fun _ _ hij ↦ Set.disjoint_singleton.mpr (hs.ne hij)
  have hbi : ν (⋃ i ∈ (Finset.univ : Finset (Fin n)), {s i}) = ∑ i : Fin n, ν {s i} :=
    measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
      (fun i _ ↦ measurableSet_singleton (s i))
  calc
    ∑ i : Fin n, ν.real {s i} = (∑ i : Fin n, ν {s i}).toReal := by
      simp only [measureReal_def]
      exact (ENNReal.toReal_sum fun i _ ↦ measure_ne_top ν {s i}).symm
    _ = (ν (⋃ i ∈ (Finset.univ : Finset (Fin n)), {s i})).toReal := by rw [hbi]
    _ ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))
    _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

private lemma probReal_singleton_add_le_one (ν : Measure α) [IsProbabilityMeasure ν]
    {a b : α} (hab : a ≠ b) :
    ν.real {a} + ν.real {b} ≤ 1 := by
  have hdisj : Disjoint ({a} : Set α) {b} := Set.disjoint_singleton.mpr hab
  calc
    ν.real {a} + ν.real {b} = (ν ({a} ∪ {b})).toReal := by
      rw [measure_union hdisj (measurableSet_singleton b),
        ENNReal.toReal_add (measure_ne_top ν {a}) (measure_ne_top ν {b}), measureReal_def,
        measureReal_def]
    _ ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))
    _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

/-- **Exact first moment of the number of missed coupons.** For any probability measure `ν` on
`α` with measurable singletons and any family `s : Fin n → α` (injectivity not required here),
`∫ ω, (missedCouponCount s ω : ℝ) ∂μ_N = ∑ i : Fin n, (1 - ν.real {s i}) ^ N`. -/
theorem integral_missedCouponCount (ν : Measure α) [IsProbabilityMeasure ν] {n N : ℕ}
    (s : Fin n → α) :
    ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) =
      ∑ i : Fin n, (1 - ν.real {s i}) ^ N := by
  let μ : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ ν
  have hint : ∀ i : Fin n,
      Integrable (fun ω : Fin N → α ↦
        (avoidCouponSet N (s i)).indicator (1 : (Fin N → α) → ℝ) ω) μ := fun i ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_avoidCouponSet N (s i))
  calc
    ∫ ω, (missedCouponCount s ω : ℝ) ∂μ
        = ∫ ω, ∑ i : Fin n, (avoidCouponSet N (s i)).indicator (1 : (Fin N → α) → ℝ) ω ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact cast_missedCouponCount_eq_sum_indicator s ω
    _ = ∑ i : Fin n, ∫ ω, (avoidCouponSet N (s i)).indicator (1 : (Fin N → α) → ℝ) ω ∂μ :=
      integral_finsetSum Finset.univ fun i _ ↦ hint i
    _ = ∑ i : Fin n, μ.real (avoidCouponSet N (s i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_indicator_one (measurableSet_avoidCouponSet N (s i))]
    _ = ∑ i : Fin n, (1 - ν.real {s i}) ^ N := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact probReal_avoidCouponSet ν N (s i)

/-- **Jensen lower bound on the expected number of missed coupons.** For any probability measure
`ν`, any injective family `s : Fin n → α`, and any number of draws `N`,
`(n : ℝ) * (1 - 1 / (n : ℝ)) ^ N ≤ ∑ i : Fin n, (1 - ν.real {s i}) ^ N`. -/
theorem jensen_sum_one_sub_pow_le (ν : Measure α) [IsProbabilityMeasure ν] {n N : ℕ}
    {s : Fin n → α} (hs : Function.Injective s) :
    (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N ≤ ∑ i : Fin n, (1 - ν.real {s i}) ^ N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (1 - t) ^ N) := by
    have hlin : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ 1 - t) :=
      (convexOn_const 1 (convex_Icc (0 : ℝ) 1)).sub (concaveOn_id (convex_Icc (0 : ℝ) 1))
    exact hlin.pow (fun t ht ↦ sub_nonneg.mpr ht.2) N
  have hw0 : ∀ _i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), ν.real {s i} ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hjensen := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul] at hjensen
  have havg_le : ∑ i : Fin n, (n : ℝ)⁻¹ * ν.real {s i} ≤ 1 / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div]
    exact (mul_le_mul_of_nonneg_left (sum_probReal_singleton_le_one ν hs)
      (inv_nonneg.mpr hn_nonneg)).trans_eq (mul_one _)
  have hbase_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn_pos)]
    exact Nat.one_le_cast.mpr hn_pos
  have hmono : (1 - 1 / (n : ℝ)) ^ N ≤
      (1 - ∑ i : Fin n, (n : ℝ)⁻¹ * ν.real {s i}) ^ N :=
    pow_le_pow_left₀ hbase_nonneg (sub_le_sub_left havg_le 1) N
  have hcomb := hmono.trans hjensen
  rw [← Finset.mul_sum] at hcomb
  calc
    (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N
        ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - ν.real {s i}) ^ N) :=
      mul_le_mul_of_nonneg_left hcomb hn_nonneg
    _ = ∑ i : Fin n, (1 - ν.real {s i}) ^ N := by
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

/-- Jensen lower bound expressed directly as a lower bound on `∫ ω, (missedCouponCount s ω : ℝ)`.
-/
theorem mul_one_sub_div_pow_le_integral_missedCouponCount (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} {s : Fin n → α} (hs : Function.Injective s) :
    (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N ≤
      ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  rw [integral_missedCouponCount]
  exact jensen_sum_one_sub_pow_le ν hs

/-- **Exact second moment of the number of missed coupons** for an injective coupon family
`s : Fin n → α`. -/
theorem integral_sq_missedCouponCount (ν : Measure α) [IsProbabilityMeasure ν] {n N : ℕ}
    {s : Fin n → α} (hs : Function.Injective s) :
    ∫ ω, (missedCouponCount s ω : ℝ) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ν) =
      (∑ i : Fin n, (1 - ν.real {s i}) ^ N) +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - ν.real {s i} - ν.real {s k}) ^ N := by
  classical
  let μ : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ ν
  have hint : ∀ i k : Fin n,
      Integrable (fun ω : Fin N → α ↦
        (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)).indicator
          (1 : (Fin N → α) → ℝ) ω) μ := fun i k ↦
    (integrable_const (1 : ℝ)).indicator
      ((measurableSet_avoidCouponSet N (s i)).inter (measurableSet_avoidCouponSet N (s k)))
  have hsq : ∀ ω : Fin N → α,
      (missedCouponCount s ω : ℝ) ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n,
          (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)).indicator
            (1 : (Fin N → α) → ℝ) ω := fun ω ↦ by
    rw [cast_missedCouponCount_eq_sum_indicator, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hi : ∀ j : Fin N, ω j ≠ s i <;> by_cases hk : ∀ j : Fin N, ω j ≠ s k <;>
      simp [avoidCouponSet, hi, hk]
  calc
    ∫ ω, (missedCouponCount s ω : ℝ) ^ 2 ∂μ
        = ∫ ω, ∑ i : Fin n, ∑ k : Fin n,
            (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)).indicator
              (1 : (Fin N → α) → ℝ) ω ∂μ :=
      integral_congr_ae (ae_of_all _ hsq)
    _ = ∑ i : Fin n, ∫ ω, ∑ k : Fin n,
          (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)).indicator
            (1 : (Fin N → α) → ℝ) ω ∂μ :=
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint i k
    _ = ∑ i : Fin n, ∑ k : Fin n,
          ∫ ω, (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)).indicator
            (1 : (Fin N → α) → ℝ) ω ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum Finset.univ fun k _ ↦ hint i k
    _ = ∑ i : Fin n, ∑ k : Fin n, μ.real (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator_one
        ((measurableSet_avoidCouponSet N (s i)).inter (measurableSet_avoidCouponSet N (s k)))]
    _ = ∑ i : Fin n, (μ.real (avoidCouponSet N (s i)) +
          ∑ k ∈ Finset.univ.erase i,
            μ.real (avoidCouponSet N (s i) ∩ avoidCouponSet N (s k))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Set.inter_self]
    _ = (∑ i : Fin n, (1 - ν.real {s i}) ^ N) +
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - ν.real {s i} - ν.real {s k}) ^ N := by
      rw [Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ probReal_avoidCouponSet ν N (s i)
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        exact probReal_avoidCouponSet_inter_of_ne ν N (hs.ne (Finset.ne_of_mem_erase hk).symm)

/-- **Negative-correlation variance bound (moment form).** For any probability measure `ν` and
injective coupon family `s : Fin n → α`, the variance `E[M^2] - E[M]^2` of the missed-coupon
count is at most its expectation `E[M]`. -/
theorem integral_sq_missedCouponCount_sub_sq_le (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} {s : Fin n → α} (hs : Function.Injective s) :
    ∫ ω, (missedCouponCount s ω : ℝ) ^ 2 ∂(Measure.pi fun _ : Fin N ↦ ν) -
        (∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν)) ^ 2 ≤
      ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  classical
  let p : Fin n → ℝ := fun i ↦ ν.real {s i}
  have h1_nonneg : ∀ i : Fin n, 0 ≤ (1 - p i) ^ N := fun i ↦
    pow_nonneg (sub_nonneg.mpr measureReal_le_one) N
  have hsq_mean :
      (∑ i : Fin n, (1 - p i) ^ N) ^ 2 =
        (∑ i : Fin n, ((1 - p i) ^ N) ^ 2) +
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - p i) ^ N * (1 - p k) ^ N := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
  have hdiag : 0 ≤ ∑ i : Fin n, ((1 - p i) ^ N) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hoff :
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - p i - p k) ^ N ≤
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - p i) ^ N * (1 - p k) ^ N := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
    have hik : s i ≠ s k := hs.ne (Finset.ne_of_mem_erase hk).symm
    have hsum_le : p i + p k ≤ 1 := probReal_singleton_add_le_one ν hik
    have hsub_nn : 0 ≤ 1 - p i - p k := by linarith
    have hprod_ge : 1 - p i - p k ≤ (1 - p i) * (1 - p k) := by
      have h0 : 0 ≤ p i * p k := mul_nonneg measureReal_nonneg measureReal_nonneg
      nlinarith
    calc
      (1 - p i - p k) ^ N ≤ ((1 - p i) * (1 - p k)) ^ N := pow_le_pow_left₀ hsub_nn hprod_ge N
      _ = (1 - p i) ^ N * (1 - p k) ^ N := mul_pow _ _ N
  rw [integral_sq_missedCouponCount ν hs, integral_missedCouponCount ν s]
  change (∑ i : Fin n, (1 - p i) ^ N) +
        (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, (1 - p i - p k) ^ N) -
      (∑ i : Fin n, (1 - p i) ^ N) ^ 2 ≤ ∑ i : Fin n, (1 - p i) ^ N
  linarith [hsq_mean, hdiag, hoff]

/-- **Negative-correlation variance bound (`Var` form).** -/
theorem variance_missedCouponCount_le (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} {s : Fin n → α} (hs : Function.Injective s) :
    Var[(fun ω : Fin N → α ↦ (missedCouponCount s ω : ℝ)); Measure.pi fun _ : Fin N ↦ ν] ≤
      ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  rw [variance_eq_sub (memLp_cast_missedCouponCount ν s)]
  exact integral_sq_missedCouponCount_sub_sq_le ν hs

end Moments

/-! ### Chebyshev lower bounds on the miss probability -/

section Chebyshev

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Chebyshev zero-count upper bound.** Whenever `0 < E[M]`, the probability that all `n`
coupons are hit (`M = 0`) is at most `(E[M])⁻¹`. -/
theorem probReal_missedCouponCount_eq_zero_le (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} {s : Fin n → α} (hs : Function.Injective s)
    (hpos : 0 < ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν)) :
    (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCouponCount s ω = 0} ≤
      (∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν))⁻¹ := by
  let μ : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ ν
  let M : (Fin N → α) → ℝ := fun ω ↦ (missedCouponCount s ω : ℝ)
  let m : ℝ := ∫ ω, M ω ∂μ
  let Z : Set (Fin N → α) := {ω | missedCouponCount s ω = 0}
  have hM_Lp : MemLp M 2 μ := memLp_cast_missedCouponCount ν s
  have hZ_meas : MeasurableSet Z := (measurable_missedCouponCount s) (measurableSet_singleton 0)
  have h_ind_le : ∀ ω, Z.indicator (fun _ ↦ m ^ 2) ω ≤ (M ω - m) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ Z
    · have hM0 : M ω = 0 := by simp only [M, Z, Set.mem_ofPred_eq] at hω ⊢; exact_mod_cast hω
      simp [hω, hM0]
    · simp [hω, sq_nonneg]
  have h_int_sq_sub : Integrable (fun ω ↦ (M ω - m) ^ 2) μ := by
    have hsub : MemLp (fun ω ↦ M ω - m) 2 μ := hM_Lp.sub (memLp_const m)
    exact hsub.integrable_sq
  have h_cheb : μ.real Z * m ^ 2 ≤ Var[M; μ] := by
    calc
      μ.real Z * m ^ 2 = ∫ ω, Z.indicator (fun _ ↦ m ^ 2) ω ∂μ := by
        rw [integral_indicator_const _ hZ_meas, smul_eq_mul]
      _ ≤ ∫ ω, (M ω - m) ^ 2 ∂μ :=
        integral_mono ((integrable_const (m ^ 2)).indicator hZ_meas) h_int_sq_sub h_ind_le
      _ = Var[M; μ] := (variance_eq_integral hM_Lp.aemeasurable).symm
  have hle_m : μ.real Z * m ^ 2 ≤ m := h_cheb.trans (variance_missedCouponCount_le ν hs)
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hpos
  calc
    μ.real Z = (μ.real Z * m ^ 2) / m ^ 2 := (mul_div_cancel_right₀ _ hm2_pos.ne').symm
    _ ≤ m / m ^ 2 := div_le_div_of_nonneg_right hle_m hm2_pos.le
    _ = m⁻¹ := by rw [sq, div_mul_cancel_left₀ hpos.ne']

/-- **Chebyshev miss-probability lower bound in terms of `E[M]`.** Whenever `0 < E[M]`,
`1 - (E[M])⁻¹ ≤ μ_N.real {ω | missedCoupon s ω}`. -/
theorem one_sub_inv_integral_le_probReal_missedCoupon (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} {s : Fin n → α} (hs : Function.Injective s)
    (hpos : 0 < ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν)) :
    1 - (∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν))⁻¹ ≤
      (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCoupon s ω} := by
  let μ : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ ν
  have hcompl : {ω : Fin N → α | missedCoupon s ω} =
      {ω : Fin N → α | missedCouponCount s ω = 0}ᶜ := by
    ext ω
    simp [missedCouponCount_eq_zero_iff]
  have hZ_meas : MeasurableSet {ω : Fin N → α | missedCouponCount s ω = 0} :=
    (measurable_missedCouponCount s) (measurableSet_singleton 0)
  rw [hcompl, probReal_compl_eq_one_sub hZ_meas]
  linarith [probReal_missedCouponCount_eq_zero_le ν hs hpos]

/-- **Chebyshev–Jensen miss-probability lower bound.** For any probability measure `ν` on `α`,
any `2 ≤ n`, any injective coupon family `s : Fin n → α`, and any number of draws `N : ℕ`,
`1 - ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ N)⁻¹ ≤ μ_N.real {ω | missedCoupon s ω}`. -/
theorem probReal_missedCoupon_ge (ν : Measure α) [IsProbabilityMeasure ν] {n N : ℕ}
    (hn : 2 ≤ n) {s : Fin n → α} (hs : Function.Injective s) :
    1 - ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ N)⁻¹ ≤
      (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCoupon s ω} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    exact_mod_cast (by omega : 1 < n)
  have hlow_pos : 0 < (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N :=
    mul_pos hn_pos (pow_pos h1sub_pos N)
  have hEM_ge : (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N ≤
      ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) :=
    mul_one_sub_div_pow_le_integral_missedCouponCount ν hs
  have hEM_pos : 0 < ∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν) :=
    hlow_pos.trans_le hEM_ge
  have hinv_le : (∫ ω, (missedCouponCount s ω : ℝ) ∂(Measure.pi fun _ : Fin N ↦ ν))⁻¹ ≤
      ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ N)⁻¹ :=
    inv_anti₀ hlow_pos hEM_ge
  linarith [one_sub_inv_integral_le_probReal_missedCoupon ν hs hEM_pos]

/-- Specialization of `probReal_missedCoupon_ge` to the first `n` natural numbers
`Fin.val : Fin n → ℕ` under an arbitrary probability measure `ν : Measure ℕ`. -/
theorem probReal_missedCoupon_finVal_ge (ν : Measure ℕ) [IsProbabilityMeasure ν] {n N : ℕ}
    (hn : 2 ≤ n) :
    1 - ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ N)⁻¹ ≤
      (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCoupon (Fin.val : Fin n → ℕ) ω} :=
  probReal_missedCoupon_ge ν hn Fin.val_injective

end Chebyshev

/-! ### Non-asymptotic and asymptotic high-probability lower bounds -/

section Asymptotic

/-- **Non-asymptotic lower bound on the expected miss count.** For every `n ≥ 2` and `N : ℕ`
satisfying `(N : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n`,
`Real.sqrt n / 2 ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N`. -/
theorem sqrt_div_two_le_mul_one_sub_div_pow {n N : ℕ} (hn : 2 ≤ n)
    (hN : (N : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n) :
    Real.sqrt n / 2 ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hp_pos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    exact_mod_cast (by omega : 1 < n)
  have hlog_p : -1 / ((n : ℝ) - 1) ≤ Real.log (1 - 1 / (n : ℝ)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hp_pos
    have hid : 1 - (1 - 1 / (n : ℝ))⁻¹ = -1 / ((n : ℝ) - 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    rwa [hid] at h1
  have hlog_pow : -(N : ℝ) / ((n : ℝ) - 1) ≤ Real.log ((1 - 1 / (n : ℝ)) ^ N) := by
    rw [Real.log_pow]
    calc
      -(N : ℝ) / ((n : ℝ) - 1) = (N : ℝ) * (-1 / ((n : ℝ) - 1)) := by ring
      _ ≤ (N : ℝ) * Real.log (1 - 1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_p (Nat.cast_nonneg N)
  have hexp_pow : Real.exp (-(N : ℝ) / ((n : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ N := by
    have h1 := Real.exp_le_exp.mpr hlog_pow
    rwa [Real.exp_log (pow_pos hp_pos N)] at h1
  have hlog_n_le : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
  have hlog_div_le : Real.log n / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr hlog_n_le
  have hN_div_le : (N : ℝ) / ((n : ℝ) - 1) ≤ (1 / 2 : ℝ) * Real.log n + 1 / 2 := by
    calc
      (N : ℝ) / ((n : ℝ) - 1)
          ≤ ((1 / 2 : ℝ) * (n : ℝ) * Real.log n) / ((n : ℝ) - 1) :=
        div_le_div_of_nonneg_right hN hn1_pos.le
      _ = (1 / 2 : ℝ) * Real.log n + (1 / 2 : ℝ) * (Real.log n / ((n : ℝ) - 1)) := by
        field_simp [hn1_pos.ne']
        ring
      _ ≤ (1 / 2 : ℝ) * Real.log n + (1 / 2 : ℝ) * 1 := by linarith
      _ = (1 / 2 : ℝ) * Real.log n + 1 / 2 := by ring
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_three.trans (by norm_num)
    have hlt2 : Real.exp (2⁻¹ : ℝ) < 2 := by
      simpa only [one_div] using (by nlinarith [Real.exp_pos (1 / 2 : ℝ)] :
        Real.exp (1 / 2 : ℝ) < 2)
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) hlt2
  have hexp_sqrt : Real.exp (-((1 / 2 : ℝ) * Real.log n)) = (Real.sqrt n)⁻¹ := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) * Real.log n = Real.log n / 2 by ring,
      ← Real.log_sqrt hn_pos.le, Real.exp_log (Real.sqrt_pos.mpr hn_pos)]
  have hpow_ge : (1 / 2 : ℝ) * (Real.sqrt n)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ N := by
    have harg : -((1 / 2 : ℝ) * Real.log n + 1 / 2) ≤ -(N : ℝ) / ((n : ℝ) - 1) := by
      rw [neg_div]
      exact neg_le_neg hN_div_le
    calc
      (1 / 2 : ℝ) * (Real.sqrt n)⁻¹
          ≤ Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt n)⁻¹ :=
        mul_le_mul_of_nonneg_right hexp_half.le (inv_nonneg.mpr (Real.sqrt_nonneg n))
      _ = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-((1 / 2 : ℝ) * Real.log n)) := by rw [hexp_sqrt]
      _ = Real.exp (-((1 / 2 : ℝ) * Real.log n + 1 / 2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(N : ℝ) / ((n : ℝ) - 1)) := Real.exp_le_exp.mpr harg
      _ ≤ (1 - 1 / (n : ℝ)) ^ N := hexp_pow
  have hmul : (n : ℝ) * ((1 / 2 : ℝ) * (Real.sqrt n)⁻¹) = Real.sqrt n / 2 := by
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne']
    linarith
  calc
    Real.sqrt n / 2 = (n : ℝ) * ((1 / 2 : ℝ) * (Real.sqrt n)⁻¹) := hmul.symm
    _ ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ N := mul_le_mul_of_nonneg_left hpow_ge hn_pos.le

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Non-asymptotic quantitative lower bound (`2 / √n` error).** For any probability measure
`ν`, `2 ≤ n`, injective `s : Fin n → α`, and `(N : ℝ) ≤ (1 / 2 : ℝ) * n * Real.log n`,
`1 - 2 / Real.sqrt n ≤ μ_N.real {ω | missedCoupon s ω}`. -/
theorem one_sub_two_div_sqrt_le_probReal_missedCoupon (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} (hn : 2 ≤ n) (hN : (N : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n)
    {s : Fin n → α} (hs : Function.Injective s) :
    1 - 2 / Real.sqrt n ≤
      (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCoupon s ω} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlow := sqrt_div_two_le_mul_one_sub_div_pow hn hN
  have hinv : ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ N)⁻¹ ≤ 2 / Real.sqrt n := by
    have h1 := inv_anti₀ (div_pos hsqrt_pos zero_lt_two) hlow
    rwa [inv_div] at h1
  linarith [probReal_missedCoupon_ge ν (N := N) hn hs]

/-- **Non-asymptotic quantitative lower bound (`4 / √n` error).** For `4 ≤ n`, injective
`s : Fin n → α`, and `(N : ℝ) ≤ (1 / 2 : ℝ) * n * Real.log n`,
`1 - 4 / Real.sqrt n ≤ μ_N.real {ω | missedCoupon s ω}`. -/
theorem one_sub_four_div_sqrt_le_probReal_missedCoupon (ν : Measure α) [IsProbabilityMeasure ν]
    {n N : ℕ} (hn : 4 ≤ n) (hN : (N : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n)
    {s : Fin n → α} (hs : Function.Injective s) :
    1 - 4 / Real.sqrt n ≤
      (Measure.pi fun _ : Fin N ↦ ν).real {ω | missedCoupon s ω} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h24 : 2 / Real.sqrt n ≤ 4 / Real.sqrt n :=
    div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
  linarith [one_sub_two_div_sqrt_le_probReal_missedCoupon ν (by omega : 2 ≤ n) hN hs]

private lemma tendsto_two_div_sqrt_zero :
    Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ by
      refine eventually_atTop.mpr ⟨Nat.ceil (max B 0 ^ 2), fun n hn ↦ ?_⟩
      have h1 : max B 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      calc
        B ≤ max B 0 := le_max_left B 0
        _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
  simpa using tendsto_const_nhds.div_atTop hsqrt

/-- **Asymptotic limit of the Chebyshev–Jensen lower bound.** Whenever `N n ≤ (1 / 2) * n * log n`
eventually, `1 - ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ (N n))⁻¹ → 1` as `n → ∞`. -/
theorem tendsto_one_sub_inv_mul_one_sub_div_pow_one {N : ℕ → ℕ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n) :
    Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ (N n))⁻¹) atTop (𝓝 1) := by
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 - 2 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_two_div_sqrt_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hN] with n hn hNn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hinv := inv_anti₀ (div_pos hsqrt_pos zero_lt_two)
      (sqrt_div_two_le_mul_one_sub_div_pow hn hNn)
    rw [inv_div] at hinv
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]
      exact_mod_cast (by omega : 1 < n)
    have hpos : 0 < (n : ℝ) * (1 - 1 / (n : ℝ)) ^ (N n) :=
      mul_pos hn_pos (pow_pos h1sub_pos (N n))
    linarith [inv_pos.mpr hpos]

/-- **High-probability missed-coupon theorem (eventually `N ≤ (1/2) n log n`, possibly varying
distributions).** If `(ν n)` are probability measures on `α`, `(s n : Fin n → α)` are injective,
and eventually `(N n : ℝ) ≤ (1 / 2 : ℝ) * n * Real.log n`, then the miss probability converges
to `1`. -/
theorem tendsto_probReal_missedCoupon_one_of_eventually_le (ν : ℕ → Measure α)
    [∀ n, IsProbabilityMeasure (ν n)] (s : ∀ n, Fin n → α) (hs : ∀ n, Function.Injective (s n))
    {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (N n) ↦ ν n).real {ω | missedCoupon (s n) ω}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_sub_inv_mul_one_sub_div_pow_one hN) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact probReal_missedCoupon_ge (ν n) hn (hs n)
  · exact Eventually.of_forall fun n ↦ measureReal_le_one

private lemma eventually_le_half_mul_log_of_tendsto_div_zero {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (N n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n := by
  have hev : ∀ᶠ n in atTop, (N n : ℝ) / ((n : ℝ) * Real.log n) < 1 / 2 :=
    hN.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 2, hev] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_lt_n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos h1_lt_n
  have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
  have h1 : (N n : ℝ) < (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) :=
    (div_lt_iff₀ hden_pos).mp hlt
  linarith

/-- **High-probability missed-coupon theorem under sub-logarithmic sampling `N n / (n log n) → 0`.**
For any probability measure `ν` on `α` with measurable singletons and any sequence of injective
coupon families `s n : Fin n → α`, if `N n / (n * Real.log n) → 0`, then
`μ_{N n}.real {ω | missedCoupon (s n) ω} → 1`. -/
theorem tendsto_probReal_missedCoupon_one (ν : Measure α) [IsProbabilityMeasure ν]
    (s : ∀ n, Fin n → α) (hs : ∀ n, Function.Injective (s n)) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (N n) ↦ ν).real {ω | missedCoupon (s n) ω}) atTop (𝓝 1) :=
  tendsto_probReal_missedCoupon_one_of_eventually_le (fun _ ↦ ν) s hs
    (eventually_le_half_mul_log_of_tendsto_div_zero hN)

/-- Specialization of `tendsto_probReal_missedCoupon_one` to `α = ℕ` and the first `n` natural
numbers `Fin.val : Fin n → ℕ`. -/
theorem tendsto_probReal_missedCoupon_finVal_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (N n) ↦ ν).real {ω | missedCoupon (Fin.val : Fin n → ℕ) ω})
      atTop (𝓝 1) :=
  tendsto_probReal_missedCoupon_one ν (fun _ ↦ Fin.val) (fun _ ↦ Fin.val_injective) hN

end Asymptotic

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- **Concrete `n = 2, N = 1` witness:** a single draw from any probability measure `ν` misses at
least one of any two distinct coupons `s : Fin 2 → α`, so the miss probability equals `1`. -/
theorem probReal_missedCoupon_two_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {s : Fin 2 → α} (hs : Function.Injective s) :
    (Measure.pi fun _ : Fin 1 ↦ ν).real {ω | missedCoupon s ω} = 1 := by
  have huniv : {ω : Fin 1 → α | missedCoupon s ω} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, missedCoupon_def]
    by_cases h0 : ω 0 = s 0
    · refine ⟨1, fun j ↦ ?_⟩
      rw [Fin.eq_zero j, h0]
      exact hs.ne (by decide)
    · exact ⟨0, fun j ↦ by rw [Fin.eq_zero j]; exact h0⟩
  rw [huniv, probReal_univ]

/-- **Concrete `n = 4, N = 2` witness:** two draws lie in the `N ≤ (1/2) * n * log n` regime
and have Chebyshev–Jensen miss-probability lower bound `5 / 9 ≤ μ_2.real {ω | missedCoupon s ω}`
for every probability measure `ν` and injective `s : Fin 4 → α`. -/
theorem five_div_nine_le_probReal_missedCoupon_four_two {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] {s : Fin 4 → α}
    (hs : Function.Injective s) :
    ((2 : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) * Real.log 4) ∧
      (5 / 9 : ℝ) ≤ (Measure.pi fun _ : Fin 2 ↦ ν).real {ω | missedCoupon s ω} := by
  refine ⟨?_, ?_⟩
  · have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  · have hge := probReal_missedCoupon_ge ν (N := 2) (by decide : 2 ≤ 4) hs
    norm_num at hge
    exact hge

/-- **Concrete non-degenerate `n = 4, N = 4` witness:** under uniform draws on `Fin 4`, the
miss probability satisfies both the nontrivial Chebyshev lower bound `17 / 81 ≤ p` and strict
sub-unit upper bound `p < 1`. -/
private theorem probReal_missedCoupon_four_four_witness :
    (17 / 81 : ℝ) ≤
        (Measure.pi fun _ : Fin 4 ↦ uniformOn (Set.univ : Set (Fin 4))).real
          {ω | missedCoupon (id : Fin 4 → Fin 4) ω} ∧
      (Measure.pi fun _ : Fin 4 ↦ uniformOn (Set.univ : Set (Fin 4))).real
          {ω | missedCoupon (id : Fin 4 → Fin 4) ω} < 1 := by
  let ν : Measure (Fin 4) := uniformOn (Set.univ : Set (Fin 4))
  let μ : Measure (Fin 4 → Fin 4) := Measure.pi fun _ : Fin 4 ↦ ν
  refine ⟨?_, ?_⟩
  · have hge := probReal_missedCoupon_ge ν (N := 4) (by decide : 2 ≤ 4) Function.injective_id
    norm_num at hge
    exact hge
  · have hid_not_mem : (id : Fin 4 → Fin 4) ∉ {ω | missedCoupon (id : Fin 4 → Fin 4) ω} := by
      simp only [Set.mem_ofPred_eq, missedCoupon_def, id_eq, not_exists, not_forall, not_not]
      exact fun i ↦ ⟨i, rfl⟩
    have hsub : ({(id : Fin 4 → Fin 4)} : Set (Fin 4 → Fin 4)) ⊆
        {ω | missedCoupon (id : Fin 4 → Fin 4) ω}ᶜ :=
      Set.singleton_subset_iff.mpr hid_not_mem
    have hsing : μ.real {(id : Fin 4 → Fin 4)} = 1 / 256 := by
      rw [measureReal_def, Measure.pi_singleton]
      have hunif : ∀ i : Fin 4, ν {i} = (4 : ℝ≥0∞)⁻¹ := fun i ↦ by
        simp [ν, uniformOn_univ]
      simp_rw [hunif, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hle_compl : μ.real {(id : Fin 4 → Fin 4)} ≤
        μ.real ({ω | missedCoupon (id : Fin 4 → Fin 4) ω}ᶜ) :=
      measureReal_mono hsub (measure_ne_top μ _)
    rw [probReal_compl_eq_one_sub (measurableSet_missedCoupon (id : Fin 4 → Fin 4))] at hle_compl
    linarith

end Witnesses

end CslibFrontier.Probability

end
