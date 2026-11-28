module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Product Distributions and the Poincaré Inequality on Finite Boolean Cubes

This module develops arbitrary product probability distributions over finite Boolean cubes
`ι → Bool`, including coordinate restriction to subcubes, coordinate-flip distributions,
variance, coordinate influence, and total influence.

## Main definitions

* `CslibFrontier.BooleanAnalysis.ProductDist`: a product distribution on `ι → Bool` with
  coordinate marginals in `[0, 1]`.
* `CslibFrontier.BooleanAnalysis.ProductDist.restrict`: conditioning a product distribution on a
  partial assignment.
* `CslibFrontier.BooleanAnalysis.ProductDist.variance` and `boolVariance`: variance of
  real-valued and `{0, 1}`-valued functions under a product distribution.
* `CslibFrontier.BooleanAnalysis.ProductDist.influenceAt` and `totalInfluence`: coordinate and
  total influence of a Boolean function under a product distribution.

## Main results

* `CslibFrontier.BooleanAnalysis.ProductDist.totalInfluence_le_expect_sensitivityAt`: total
  influence under any product distribution is bounded above by expected sensitivity.
* `CslibFrontier.BooleanAnalysis.ProductDist.variance_le_sum_coord_sq`: the Efron–Stein variance
  inequality on finite Boolean cubes under arbitrary product distributions.
* `CslibFrontier.BooleanAnalysis.ProductDist.four_mul_boolVariance_le_totalInfluence`: the
  product-distribution Poincaré inequality `4 · Var_p(g) ≤ Inf_p(g)` for total Boolean functions.
-/

public section

open scoped BigOperators
open Cslib Convexity Finset

namespace CslibFrontier.BooleanAnalysis

/-- A product distribution over `ι → Bool`, where coordinate `i` independently takes value `true`
with probability `prob i ∈ [0, 1]` and `false` with probability `1 - prob i`. -/
@[ext]
structure ProductDist (ι : Type*) where
  /-- Marginal probability that coordinate `i` equals `true`. -/
  prob : ι → ℝ
  /-- Marginal probabilities are nonnegative. -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- Marginal probabilities are at most `1`. -/
  prob_le_one : ∀ i, prob i ≤ 1

/-- Coordinate `i` is sensitive for `g` at input `x` if flipping `x i` changes `g x`. -/
@[expose] def IsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) (i : ι) : Prop :=
  g (Function.update x i (!x i)) ≠ g x

instance instDecidableIsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : DecidablePred (IsSensitive g x) :=
  fun i ↦ inferInstanceAs (Decidable (g (Function.update x i (!x i)) ≠ g x))

/-- The set of coordinates sensitive for `g` at `x`. -/
@[expose] def sensitiveCoords {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : Finset ι :=
  Finset.univ.filter (IsSensitive g x)

/-- Membership characterization for `sensitiveCoords`. -/
@[simp] theorem mem_sensitiveCoords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {x : ι → Bool} {i : ι} :
    i ∈ sensitiveCoords g x ↔ IsSensitive g x i := by
  simp [sensitiveCoords]

/-- Pointwise sensitivity `s(g, x)`: the number of sensitive coordinates of `x` for `g`. -/
@[expose] def sensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : ℕ :=
  (sensitiveCoords g x).card

/-- Maximum sensitivity `s(g) = max_x s(g, x)` of a Boolean function `g`. -/
@[expose] def sensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt g)

/-- Pointwise sensitivity is bounded by maximum sensitivity. -/
theorem sensitivityAt_le_sensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (x : ι → Bool) : sensitivityAt g x ≤ sensitivity g :=
  Finset.le_sup (Finset.mem_univ x)

namespace ProductDist

variable {ι : Type*}

/-- The uniform product distribution on `ι → Bool` with marginal `1 / 2` on every coordinate. -/
@[expose] noncomputable def uniform (ι : Type*) : ProductDist ι where
  prob := fun _ ↦ 1 / 2
  prob_nonneg := fun _ ↦ by norm_num
  prob_le_one := fun _ ↦ by norm_num

noncomputable instance : Inhabited (ProductDist ι) := ⟨uniform ι⟩

/-- The probability factor contributed by a single coordinate `i` with bit value `b`. -/
@[expose] def coordWeight (p : ProductDist ι) (i : ι) (b : Bool) : ℝ :=
  if b then p.prob i else 1 - p.prob i

/-- Coordinate weights are nonnegative. -/
theorem coordWeight_nonneg (p : ProductDist ι) (i : ι) (b : Bool) : 0 ≤ p.coordWeight i b := by
  cases b
  · simp [coordWeight, sub_nonneg.mpr (p.prob_le_one i)]
  · simp [coordWeight, p.prob_nonneg i]

/-- Coordinate weights are at most `1`. -/
theorem coordWeight_le_one (p : ProductDist ι) (i : ι) (b : Bool) : p.coordWeight i b ≤ 1 := by
  cases b
  · simp only [coordWeight, Bool.false_eq_true, ↓reduceIte]
    linarith [p.prob_nonneg i]
  · simp [coordWeight, p.prob_le_one i]

/-- The two coordinate weights at any coordinate `i` sum to `1`. -/
theorem coordWeight_false_add_true (p : ProductDist ι) (i : ι) :
    p.coordWeight i false + p.coordWeight i true = 1 := by
  simp [coordWeight]

/-- The probability mass of an input `x : ι → Bool` under the product distribution `p`. -/
@[expose] def weight [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : ℝ :=
  ∏ i, p.coordWeight i (x i)

/-- Input weights are nonnegative. -/
theorem weight_nonneg [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : 0 ≤ p.weight x :=
  Finset.prod_nonneg fun i _ ↦ p.coordWeight_nonneg i (x i)

private theorem prod_le_one_of_mem_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hs1 : ∏ b ∈ s, f b ≤ 1 :=
      ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h1 b (Finset.mem_insert_of_mem hb))
    nlinarith

/-- Input weights are at most `1`. -/
theorem weight_le_one [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : p.weight x ≤ 1 :=
  prod_le_one_of_mem_Icc Finset.univ _
    (fun i _ ↦ p.coordWeight_nonneg i (x i))
    (fun i _ ↦ p.coordWeight_le_one i (x i))

/-- The product distribution weights sum to `1` over all inputs. -/
theorem sum_weight [Fintype ι] [DecidableEq ι] (p : ProductDist ι) :
    ∑ x : ι → Bool, p.weight x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b ↦ p.coordWeight i b)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  exact p.coordWeight_false_add_true i

/-- View a product distribution as a point of `Convexity.StdSimplex ℝ (ι → Bool)`. -/
@[expose] noncomputable def toStdSimplex [Fintype ι] [DecidableEq ι] (p : ProductDist ι) :
    StdSimplex ℝ (ι → Bool) where
  weights := Finsupp.equivFunOnFinite.symm p.weight
  nonneg x := p.weight_nonneg x
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact p.sum_weight

/-- Weights of `p.toStdSimplex` agree with `p.weight`. -/
@[simp] theorem weights_toStdSimplex [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (x : ι → Bool) :
    p.toStdSimplex.weights x = p.weight x :=
  rfl

/-- Expectation of a real-valued function under the product distribution `p`. -/
@[expose] def expect [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, p.weight x * f x

/-- Probability of a decidable event under the product distribution `p`. -/
@[expose] def probEvent [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : ℝ :=
  ∑ x, if P x then p.weight x else 0

/-- Expectation of a constant function equals that constant. -/
theorem expect_const [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (c : ℝ) :
    p.expect (fun _ ↦ c) = c := by
  rw [expect, ← Finset.sum_mul, p.sum_weight, one_mul]

/-- Expectation is additive. -/
theorem expect_add [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f g : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ f x + g x) = p.expect f + p.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

/-- Expectation respects subtraction. -/
theorem expect_sub [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f g : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ f x - g x) = p.expect f - p.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- Expectation pulls out scalar multiples. -/
theorem expect_const_mul [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (c : ℝ)
    (f : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ c * f x) = c * p.expect f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Expectation is monotone. -/
theorem expect_mono [Fintype ι] [DecidableEq ι] (p : ProductDist ι) {f g : (ι → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.weight_nonneg x)

/-- Expectation of a nonnegative function is nonnegative. -/
theorem expect_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι) {f : (ι → Bool) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ p.expect f := by
  simpa only [expect_const] using p.expect_mono h

/-- Expectation commutes with finite sums. -/
theorem expect_sum [Fintype ι] [DecidableEq ι] {α : Type*} (p : ProductDist ι) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    p.expect (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, p.expect (f a) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Event probability equals the expectation of its `{0, 1}` indicator. -/
theorem probEvent_eq_expect [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    p.probEvent P = p.expect (fun x ↦ if P x then 1 else 0) := by
  simp [probEvent, expect]

/-- Event probabilities are nonnegative. -/
theorem probEvent_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : 0 ≤ p.probEvent P :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact p.weight_nonneg x; exact le_rfl]

/-- Event probabilities are at most `1`. -/
theorem probEvent_le_one [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : p.probEvent P ≤ 1 := by
  calc p.probEvent P ≤ ∑ x, p.weight x :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact p.weight_nonneg x]
    _ = 1 := p.sum_weight

/-- Probabilities of `g = false` and `g = true` sum to `1`. -/
theorem probEvent_bool_add [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    p.probEvent (fun x ↦ g x = false) + p.probEvent (fun x ↦ g x = true) = 1 := by
  rw [probEvent, probEvent, ← Finset.sum_add_distrib, ← p.sum_weight]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases g x <;> simp

/-- Reindexing coordinates along an equivalence preserves product distributions. -/
@[expose] def reindex {κ : Type*} (e : ι ≃ κ) (p : ProductDist κ) : ProductDist ι where
  prob := fun i ↦ p.prob (e i)
  prob_nonneg := fun i ↦ p.prob_nonneg (e i)
  prob_le_one := fun i ↦ p.prob_le_one (e i)

/-- Reindexing preserves input weights. -/
theorem weight_reindex {κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : ProductDist κ) (x : κ → Bool) :
    (p.reindex e).weight (fun i ↦ x (e i)) = p.weight x :=
  e.prod_comp fun k ↦ p.coordWeight k (x k)

/-- Reindexing preserves expectations. -/
theorem expect_reindex {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (p : ProductDist κ) (f : (κ → Bool) → ℝ) :
    (p.reindex e).expect (fun y ↦ f (fun k ↦ y (e.symm k))) = p.expect f := by
  let E : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold expect
  rw [← E.sum_comp (fun x ↦ p.weight x * f x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hwt : p.weight (E y) = (p.reindex e).weight y := by
    rw [← weight_reindex e p (E y)]
    congr 1 with i
    simp [E]
  rw [hwt]
  rfl

/-- Conditioning a product distribution `p` on a partial assignment `ρ`: fixed coordinates become
deterministic (`0` or `1`) while free coordinates retain their marginals from `p`. -/
@[expose] def restrict (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι) :
    ProductDist ι where
  prob := fun i ↦ match ρ i with
    | some true => 1
    | some false => 0
    | none => p.prob i
  prob_nonneg := fun i ↦ by
    cases h : ρ i with
    | none => exact p.prob_nonneg i
    | some b => cases b <;> norm_num
  prob_le_one := fun i ↦ by
    cases h : ρ i with
    | none => exact p.prob_le_one i
    | some b => cases b <;> norm_num

/-- Coordinate weight of a restricted product distribution on a fixed coordinate. -/
theorem coordWeight_restrict_of_some (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι)
    {i : ι} {b : Bool} (h : ρ i = some b) (c : Bool) :
    (p.restrict ρ).coordWeight i c = if c = b then 1 else 0 := by
  cases b <;> cases c <;> simp [coordWeight, restrict, h]

/-- Coordinate weight of a restricted product distribution on a free coordinate. -/
theorem coordWeight_restrict_of_none (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι)
    {i : ι} (h : ρ i = none) (c : Bool) :
    (p.restrict ρ).coordWeight i c = p.coordWeight i c := by
  simp [coordWeight, restrict, h]

/-- Inputs disagreeing with `ρ` have zero weight under `p.restrict ρ`. -/
theorem weight_restrict_of_not_agrees [Fintype ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) {x : ι → Bool} (hx : ¬ ρ.Agrees x) :
    (p.restrict ρ).weight x = 0 := by
  simp only [Cslib.BitString.PartialAssignment.Agrees, not_forall] at hx
  obtain ⟨i, b, hi, hne⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [coordWeight_restrict_of_some p ρ hi, ite_eq_right hne]

/-- The probability of the subcube cut out by `ρ` is the product of the fixed coordinate weights. -/
theorem probEvent_agrees [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    p.probEvent ρ.Agrees =
      ∏ i, match ρ i with | some b => p.coordWeight i b | none => 1 := by
  have hsplit (x : ι → Bool) :
      (if ρ.Agrees x then p.weight x else 0) =
        ∏ i, match ρ i with
          | some b => if x i = b then p.coordWeight i b else 0
          | none => p.coordWeight i (x i) := by
    by_cases hx : ρ.Agrees x
    · rw [ite_eq_left hx, weight]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hi : ρ i with
      | none => rfl
      | some b => simp [hx i b hi]
    · rw [ite_eq_right hx]
      simp only [Cslib.BitString.PartialAssignment.Agrees, not_forall] at hx
      obtain ⟨i, b, hi, hne⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])).symm
  rw [probEvent]
  simp_rw [hsplit]
  refine (Fintype.prod_sum fun i c ↦
    match ρ i with
    | some b => if c = b then p.coordWeight i b else 0
    | none => p.coordWeight i c).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hi : ρ i with
  | none =>
    rw [Fintype.sum_bool, add_comm]
    exact p.coordWeight_false_add_true i
  | some b =>
    cases b <;> simp

/-- Factoring `p.weight x` on the subcube `ρ.Agrees` into the subcube probability times the
restricted product weight. -/
theorem probEvent_agrees_mul_weight_restrict [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) (x : ι → Bool) :
    p.probEvent ρ.Agrees * (p.restrict ρ).weight x = if ρ.Agrees x then p.weight x else 0 := by
  by_cases hx : ρ.Agrees x
  · rw [ite_eq_left hx, probEvent_agrees, weight, weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hi : ρ i with
    | none => simp [coordWeight_restrict_of_none p ρ hi]
    | some b =>
      have hxb : x i = b := hx i b hi
      simp [coordWeight_restrict_of_some p ρ hi, hxb]
  · rw [ite_eq_right hx, weight_restrict_of_not_agrees p ρ hx, mul_zero]

/-- Conditional expectation on a subcube `ρ` multiplied by the subcube mass equals the unnormalized
expectation restricted to `ρ`. -/
theorem probEvent_agrees_mul_expect_restrict [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) (f : (ι → Bool) → ℝ) :
    p.probEvent ρ.Agrees * (p.restrict ρ).expect f =
      ∑ x, if ρ.Agrees x then p.weight x * f x else 0 := by
  rw [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, probEvent_agrees_mul_weight_restrict]
  split_ifs <;> ring

/-- Variance `𝔼[(f(x) - 𝔼[f])²]` of a real-valued function under a product distribution `p`. -/
@[expose] def variance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : ℝ :=
  p.expect fun x ↦ (f x - p.expect f) ^ 2

/-- Variance is nonnegative. -/
theorem variance_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    0 ≤ p.variance f :=
  p.expect_nonneg fun _ ↦ sq_nonneg _

/-- Variance of a `{0, 1}`-valued Boolean function under `p`. -/
@[expose] def boolVariance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) : ℝ :=
  p.variance fun x ↦ if g x then 1 else 0

/-- For a `{0, 1}`-valued Boolean function `g`, `Var(g) = Pr[g = 0] · Pr[g = 1]`. -/
theorem boolVariance_eq_mul [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    p.boolVariance g =
      p.probEvent (fun x ↦ g x = false) * p.probEvent (fun x ↦ g x = true) := by
  set q := p.probEvent (fun x ↦ g x = true)
  set r := p.probEvent (fun x ↦ g x = false)
  have hqr : r + q = 1 := p.probEvent_bool_add g
  have hexp : p.expect (fun x ↦ if g x then (1 : ℝ) else 0) = q := by
    simp [q, probEvent_eq_expect]
  have hsq : p.expect (fun x ↦ ((if g x then (1 : ℝ) else 0) - q) ^ 2) =
      q * (1 - q) ^ 2 + r * q ^ 2 := by
    have hpt (x : ι → Bool) :
        p.weight x * ((if g x then (1 : ℝ) else 0) - q) ^ 2 =
          (if g x = true then p.weight x else 0) * (1 - q) ^ 2 +
            (if g x = false then p.weight x else 0) * q ^ 2 := by
      cases g x <;> simp
    unfold expect
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  rw [boolVariance, variance, hexp, hsq]
  have h1q : 1 - q = r := by linarith
  rw [h1q]
  linear_combination r * q * hqr

/-- For a `{0, 1}`-valued Boolean function, `min(Pr[g = 0], Pr[g = 1]) ≤ 2 Var(g)`. -/
theorem min_probEvent_le_two_mul_boolVariance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    min (p.probEvent (fun x ↦ g x = false)) (p.probEvent (fun x ↦ g x = true)) ≤
      2 * p.boolVariance g := by
  rw [boolVariance_eq_mul]
  have h0 := p.probEvent_nonneg (fun x ↦ g x = false)
  have h1 := p.probEvent_nonneg (fun x ↦ g x = true)
  have hsum := p.probEvent_bool_add g
  rcases le_total (p.probEvent (fun x ↦ g x = false)) (p.probEvent (fun x ↦ g x = true)) with
    h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Influence `Inf_i(g) = 4 p_i (1 - p_i) Pr_{x ~ p}[g(x) ≠ g(x^{⊕ i})]` of coordinate `i`
on `g` under product distribution `p`. -/
@[expose] def influenceAt [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (i : ι) (g : (ι → Bool) → Bool) : ℝ :=
  4 * p.prob i * (1 - p.prob i) * p.probEvent (fun x ↦ IsSensitive g x i)

/-- Total influence `Inf(g) = ∑_i Inf_i(g)` of `g` under product distribution `p`. -/
@[expose] def totalInfluence [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) : ℝ :=
  ∑ i, p.influenceAt i g

/-- The variance scaling factor `4 p_i (1 - p_i)` is bounded above by `1`. -/
theorem four_mul_prob_mul_one_sub_le_one (p : ProductDist ι) (i : ι) :
    4 * p.prob i * (1 - p.prob i) ≤ 1 := by
  nlinarith [sq_nonneg (2 * p.prob i - 1)]

/-- Under any product distribution `p`, total influence is bounded by average sensitivity:
`Inf_p(g) ≤ 𝔼_{x ~ p}[s(g, x)]`. -/
theorem totalInfluence_le_expect_sensitivityAt [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    p.totalInfluence g ≤ p.expect (fun x ↦ (sensitivityAt g x : ℝ)) := by
  have h1 : p.totalInfluence g ≤ ∑ i, p.probEvent (fun x ↦ IsSensitive g x i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc p.influenceAt i g
        = (4 * p.prob i * (1 - p.prob i)) * p.probEvent (fun x ↦ IsSensitive g x i) := rfl
      _ ≤ 1 * p.probEvent (fun x ↦ IsSensitive g x i) :=
          mul_le_mul_of_nonneg_right (p.four_mul_prob_mul_one_sub_le_one i)
            (p.probEvent_nonneg _)
      _ = p.probEvent (fun x ↦ IsSensitive g x i) := one_mul _
  refine h1.trans_eq ?_
  simp only [probEvent_eq_expect, ← p.expect_sum]
  congr 1 with x
  simp only [sensitivityAt, sensitiveCoords, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- On a restricted product distribution `p.restrict ρ`, coordinates fixed by `ρ` have zero
influence, so `Inf^{p|_ρ}(g)` is bounded by the expected number of free sensitive coordinates. -/
theorem totalInfluence_restrict_le [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι) (g : (ι → Bool) → Bool) :
    (p.restrict ρ).totalInfluence g ≤
      (p.restrict ρ).expect fun x ↦
        ((sensitiveCoords g x).filter (fun i ↦ ρ i = none)).card := by
  have hterm (i : ι) :
      (p.restrict ρ).influenceAt i g ≤
        (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ ρ i = none then 1 else 0 := by
    cases hρ : ρ i with
    | some b =>
      have h0 : 4 * (p.restrict ρ).prob i * (1 - (p.restrict ρ).prob i) = 0 := by
        cases b <;> simp [restrict, hρ]
      have hinf : (p.restrict ρ).influenceAt i g = 0 := by simp [influenceAt, h0]
      rw [hinf]
      exact (p.restrict ρ).expect_nonneg fun x ↦ by split_ifs <;> norm_num
    | none =>
      calc (p.restrict ρ).influenceAt i g
          ≤ 1 * (p.restrict ρ).probEvent (fun x ↦ IsSensitive g x i) :=
            mul_le_mul_of_nonneg_right ((p.restrict ρ).four_mul_prob_mul_one_sub_le_one i)
              ((p.restrict ρ).probEvent_nonneg _)
        _ = (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ none = none then 1 else 0 := by
            rw [one_mul, probEvent_eq_expect]
            simp only [and_true]
  calc (p.restrict ρ).totalInfluence g
      ≤ ∑ i, (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ ρ i = none then 1 else 0 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (p.restrict ρ).expect fun x ↦
          ∑ i, if IsSensitive g x i ∧ ρ i = none then (1 : ℝ) else 0 :=
        ((p.restrict ρ).expect_sum Finset.univ _).symm
    _ = _ := by
        congr 1 with x
        rw [Finset.card_filter, sensitiveCoords, Finset.sum_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : IsSensitive g x i <;> by_cases h2 : ρ i = none <;> simp [h1, h2]

private def tail {n : ℕ} (p : ProductDist (Fin (n + 1))) : ProductDist (Fin n) where
  prob := fun i ↦ p.prob i.succ
  prob_nonneg := fun i ↦ p.prob_nonneg i.succ
  prob_le_one := fun i ↦ p.prob_le_one i.succ

private theorem weight_cons {n : ℕ} (p : ProductDist (Fin (n + 1))) (a : Bool)
    (r : Fin n → Bool) :
    p.weight (Fin.cons a r) = p.coordWeight 0 a * p.tail.weight r := by
  simp [weight, tail, coordWeight, Fin.prod_univ_succ]

private theorem update_cons_succ {n : ℕ} (a : Bool) (r : Fin n → Bool) (i : Fin n) (b : Bool) :
    Function.update (Fin.cons a r : Fin (n + 1) → Bool) i.succ b =
      Fin.cons a (Function.update r i b) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Function.update, (Fin.succ_ne_zero i).symm]
  · intro k
    by_cases hk : k = i
    · subst hk; simp [Function.update]
    · have hne : k.succ ≠ i.succ := fun h ↦ hk (Fin.succ_injective _ h)
      simp [Function.update, hk, hne]

private theorem expect_cons {n : ℕ} (p : ProductDist (Fin (n + 1)))
    (f : (Fin (n + 1) → Bool) → ℝ) :
    p.expect f =
      (1 - p.prob 0) * p.tail.expect (fun r ↦ f (Fin.cons false r)) +
        p.prob 0 * p.tail.expect (fun r ↦ f (Fin.cons true r)) := by
  unfold expect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [Fin.consEquiv_apply, weight_cons, coordWeight, Bool.false_eq_true, ↓reduceIte,
    mul_assoc, ← Finset.mul_sum]

private theorem expect_sub_sq_eq [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) (c : ℝ) :
    p.expect (fun x ↦ (f x - c) ^ 2) = p.variance f + (p.expect f - c) ^ 2 := by
  set m := p.expect f
  have hzero : p.expect (fun x ↦ f x - m) = 0 := by
    rw [p.expect_sub, p.expect_const, sub_self]
  have hpt (x : ι → Bool) :
      (f x - c) ^ 2 = (f x - m) ^ 2 + (2 * (m - c)) * (f x - m) + (m - c) ^ 2 := by
    ring
  simp_rw [hpt]
  rw [p.expect_add, p.expect_add, p.expect_const_mul, hzero, mul_zero, add_zero, p.expect_const]
  rfl

private theorem sq_expect_le_expect_sq [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : p.expect f ^ 2 ≤ p.expect (fun x ↦ f x ^ 2) := by
  have h := p.expect_sub_sq_eq f 0
  have hv := p.variance_nonneg f
  simp only [sub_zero] at h
  linarith

private theorem bernoulli_var_eq (q a b : ℝ) :
    (1 - q) * (a - ((1 - q) * a + q * b)) ^ 2 + q * (b - ((1 - q) * a + q * b)) ^ 2 =
      q * (1 - q) * (b - a) ^ 2 := by
  ring

private theorem variance_le_sum_coord_sq_fin :
    ∀ {n : ℕ} (p : ProductDist (Fin n)) (f : (Fin n → Bool) → ℝ),
      p.variance f ≤
        ∑ i : Fin n,
          p.prob i * (1 - p.prob i) *
            p.expect (fun x ↦ (f (Function.update x i true) - f (Function.update x i false)) ^ 2)
  | 0, p, f => by
    have hconst (x : Fin 0 → Bool) : f x = f Fin.elim0 :=
      congrArg f (Subsingleton.elim x Fin.elim0)
    have hexp : p.expect f = f Fin.elim0 := by
      simpa [p.expect_const] using congrArg p.expect (funext hconst)
    have hvar : p.variance f = 0 := by
      simp [variance, hexp, hconst, expect_const]
    simp [hvar]
  | n + 1, p, f => by
    set f₀ : (Fin n → Bool) → ℝ := fun r ↦ f (Fin.cons false r)
    set f₁ : (Fin n → Bool) → ℝ := fun r ↦ f (Fin.cons true r)
    set m₀ := p.tail.expect f₀
    set m₁ := p.tail.expect f₁
    set m := p.expect f
    have hm : m = (1 - p.prob 0) * m₀ + p.prob 0 * m₁ := p.expect_cons f
    have htot : p.variance f =
        ((1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁) +
          p.prob 0 * (1 - p.prob 0) * (m₁ - m₀) ^ 2 := by
      rw [variance, p.expect_cons]
      change (1 - p.prob 0) * p.tail.expect (fun r ↦ (f₀ r - m) ^ 2) +
        p.prob 0 * p.tail.expect (fun r ↦ (f₁ r - m) ^ 2) = _
      rw [p.tail.expect_sub_sq_eq f₀ m, p.tail.expect_sub_sq_eq f₁ m]
      have hbern := bernoulli_var_eq (p.prob 0) m₀ m₁
      rw [← hm] at hbern
      linarith
    have hhead :
        p.prob 0 * (1 - p.prob 0) * (m₁ - m₀) ^ 2 ≤
          p.prob 0 * (1 - p.prob 0) *
            p.expect (fun x ↦
              (f (Function.update x 0 true) - f (Function.update x 0 false)) ^ 2) := by
      have hnn : 0 ≤ p.prob 0 * (1 - p.prob 0) :=
        mul_nonneg (p.prob_nonneg 0) (sub_nonneg.mpr (p.prob_le_one 0))
      refine mul_le_mul_of_nonneg_left ?_ hnn
      have hdiff : m₁ - m₀ = p.tail.expect (fun r ↦ f₁ r - f₀ r) :=
        (p.tail.expect_sub f₁ f₀).symm
      rw [hdiff]
      refine (p.tail.sq_expect_le_expect_sq (fun r ↦ f₁ r - f₀ r)).trans_eq ?_
      rw [p.expect_cons]
      have h0 : p.tail.expect (fun r ↦
          (f (Function.update (Fin.cons false r) 0 true) -
            f (Function.update (Fin.cons false r) 0 false)) ^ 2) =
          p.tail.expect (fun r ↦ (f₁ r - f₀ r) ^ 2) := by
        simp [f₀, f₁]
      have h1 : p.tail.expect (fun r ↦
          (f (Function.update (Fin.cons true r) 0 true) -
            f (Function.update (Fin.cons true r) 0 false)) ^ 2) =
          p.tail.expect (fun r ↦ (f₁ r - f₀ r) ^ 2) := by
        simp [f₀, f₁]
      rw [h0, h1]
      ring
    have hih₀ := variance_le_sum_coord_sq_fin p.tail f₀
    have hih₁ := variance_le_sum_coord_sq_fin p.tail f₁
    have htail_bound :
        (1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁ ≤
          ∑ i : Fin n,
            p.prob i.succ * (1 - p.prob i.succ) *
              p.expect (fun x ↦
                (f (Function.update x i.succ true) - f (Function.update x i.succ false)) ^ 2) := by
      calc (1 - p.prob 0) * p.tail.variance f₀ + p.prob 0 * p.tail.variance f₁
          ≤ (1 - p.prob 0) * (∑ i : Fin n, p.tail.prob i * (1 - p.tail.prob i) *
              p.tail.expect (fun r ↦
                (f₀ (Function.update r i true) - f₀ (Function.update r i false)) ^ 2)) +
            p.prob 0 * (∑ i : Fin n, p.tail.prob i * (1 - p.tail.prob i) *
              p.tail.expect (fun r ↦
                (f₁ (Function.update r i true) - f₁ (Function.update r i false)) ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hih₀ (sub_nonneg.mpr (p.prob_le_one 0)))
              (mul_le_mul_of_nonneg_left hih₁ (p.prob_nonneg 0))
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [p.expect_cons]
            simp only [tail, f₀, f₁, update_cons_succ]
            ring
    rw [htot, Fin.sum_univ_succ]
    linarith

/-- Efron–Stein variance inequality on any finite Boolean cube `ι → Bool` under an arbitrary
product distribution `p`. -/
theorem variance_le_sum_coord_sq [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    p.variance f ≤
      ∑ i : ι,
        p.prob i * (1 - p.prob i) *
          p.expect (fun x ↦
            (f (Function.update x i true) - f (Function.update x i false)) ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let q : ProductDist (Fin (Fintype.card ι)) := p.reindex e
  let g : (Fin (Fintype.card ι) → Bool) → ℝ := fun y ↦ f (fun k ↦ y (e.symm k))
  have hvar : q.variance g = p.variance f := by
    have hmean : q.expect g = p.expect f := p.expect_reindex e f
    simp only [variance, hmean]
    exact p.expect_reindex e (fun x ↦ (f x - p.expect f) ^ 2)
  have hterm (j : Fin (Fintype.card ι)) :
      q.expect (fun y ↦ (g (Function.update y j true) - g (Function.update y j false)) ^ 2) =
        p.expect (fun x ↦
          (f (Function.update x (e j) true) - f (Function.update x (e j) false)) ^ 2) := by
    rw [← p.expect_reindex e]
    congr 1 with y
    have hupd (b : Bool) :
        (fun k ↦ Function.update y j b (e.symm k)) =
          Function.update (fun k ↦ y (e.symm k)) (e j) b := by
      funext k
      by_cases hk : k = e j
      · subst hk; simp
      · have hne : e.symm k ≠ j := fun h ↦ hk (by simpa using congrArg e h)
        simp [hk, hne]
    simp only [g, hupd]
  rw [← hvar]
  refine (variance_le_sum_coord_sq_fin q g).trans_eq ?_
  simp_rw [hterm]
  exact e.sum_comp fun i ↦
    p.prob i * (1 - p.prob i) *
      p.expect (fun x ↦ (f (Function.update x i true) - f (Function.update x i false)) ^ 2)

/-- Product-distribution Poincaré inequality: for every product distribution `p` and total Boolean
function `g : (ι → Bool) → Bool`, `4 · Var_p(g) ≤ Inf_p(g)`. -/
theorem four_mul_boolVariance_le_totalInfluence [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    4 * p.boolVariance g ≤ p.totalInfluence g := by
  have h := p.variance_le_sum_coord_sq (fun x ↦ if g x then (1 : ℝ) else 0)
  have h4 : 4 * p.boolVariance g ≤
      ∑ i : ι, 4 * p.prob i * (1 - p.prob i) *
        p.expect (fun x ↦
          ((if g (Function.update x i true) then (1 : ℝ) else 0) -
            (if g (Function.update x i false) then (1 : ℝ) else 0)) ^ 2) := by
    rw [boolVariance]
    calc 4 * p.variance (fun x ↦ if g x then (1 : ℝ) else 0)
        ≤ 4 * ∑ i : ι, p.prob i * (1 - p.prob i) *
            p.expect (fun x ↦
              ((if g (Function.update x i true) then (1 : ℝ) else 0) -
                (if g (Function.update x i false) then (1 : ℝ) else 0)) ^ 2) := by
          linarith
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine h4.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [influenceAt, probEvent_eq_expect]
  congr 2 with x
  cases hxi : x i
  · have h0 : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
    simp only [IsSensitive, hxi, Bool.not_false, h0]
    cases g (Function.update x i true) <;> cases g x <;> norm_num
  · have h1 : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
    simp only [IsSensitive, hxi, Bool.not_true, h1]
    cases g (Function.update x i false) <;> cases g x <;> norm_num

end ProductDist

end CslibFrontier.BooleanAnalysis
