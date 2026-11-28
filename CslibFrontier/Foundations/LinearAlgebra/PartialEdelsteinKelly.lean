module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Linear Edelstein-Kelly and Robust Sylvester-Gallai Configurations

This module defines classical linear Edelstein-Kelly configurations, robust linear
Sylvester-Gallai configurations over a bounded-dimension error subspace, and partial linear
Edelstein-Kelly configurations, and proves the probabilistic subsampling and balancing dichotomy
reducing any partial linear Edelstein-Kelly configuration either to an explicit linear rank bound
or to a spanning robust linear Sylvester-Gallai configuration.

## Main definitions

- `IsLinearEKConfig`, `linearEKRank`: classical three-color linear Edelstein-Kelly configurations
  and their ambient span dimension.
- `IsLinearRobustSGOver`, `IsLinearRobustSG`: robust linear Sylvester-Gallai configurations over
  an error subspace of bounded dimension.
- `IsPartialLinearEKWith`, `IsPartialLinearEK`: partial three-color linear Edelstein-Kelly
  configurations with an error set of bounded cardinality.

## Main results

- `partialLinearEK_span_eq_of_subset`: every vector of the first color class lies in the linear
  span of the remaining two color classes and the error set when the second color class is
  nonempty.
- `partialLinearEK_rank_le_of_small_F2`: explicit linear rank bound `dim span(F) ≤ r + 2 * M`
  when the second color class has cardinality at most `M`.
- `partialLinearEK_balanced_to_robustSG`: reduction from a balanced partial linear
  Edelstein-Kelly configuration (`|F₁'| ≤ 2 |F₂|`) to a robust linear Sylvester-Gallai
  configuration over `span(G)` with parameter `δ' / 4`.
- `partialLinearEK_subsampling_reduction`: finite-probability Chernoff-bound subsampling and
  balancing dichotomy showing that either `dim span(F) ≤ r + 8192 * ⌈δ⁻¹ * (1 + log(δ⁻¹))⌉₊` or
  there exists a subset `F₀ ⊆ F` spanning `span(F)` together with `span(G)` that forms an
  `(r, δ / 16)`-robust linear Sylvester-Gallai configuration over `span(G)`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra

open scoped BigOperators

/-! ### Core Definitions -/

/-- A classical linear Edelstein-Kelly configuration: three pairwise disjoint finite sets of
nonzero, pairwise linearly independent vectors such that the span of any two vectors from
distinct sets meets the third. -/
def IsLinearEKConfig {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (A B C : Finset V) : Prop :=
  let all : Set V := (A : Set V) ∪ (B : Set V) ∪ (C : Set V)
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  (∀ u ∈ all, u ≠ 0) ∧
  (∀ u ∈ all, ∀ v ∈ all, u ≠ v → LinearIndependent K ![u, v]) ∧
  (∀ u ∈ A, ∀ v ∈ B, ∃ w ∈ C, w ∈ Submodule.span K ({u, v} : Set V)) ∧
  (∀ u ∈ A, ∀ w ∈ C, ∃ v ∈ B, v ∈ Submodule.span K ({u, w} : Set V)) ∧
  (∀ v ∈ B, ∀ w ∈ C, ∃ u ∈ A, u ∈ Submodule.span K ({v, w} : Set V))

/-- The rank of a linear Edelstein-Kelly configuration is the dimension of the linear span of
`A ∪ B ∪ C`. -/
noncomputable def linearEKRank {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (A B C : Finset V) : ℕ :=
  Module.finrank K (Submodule.span K ((A : Set V) ∪ (B : Set V) ∪ (C : Set V)))

/-- A finite set `F` of nonzero, pairwise linearly independent vectors is an `(r, δ)`-robust
linear Sylvester-Gallai configuration over a subspace `U` of dimension at most `r` if for every
`v ∈ F \ U`, at least `δ * (|F| - 1)` elements `w ∈ F \ (U ∪ {v})` satisfy either that
`span {v, w}` contains at least `3` elements of `F` or that `span {v, w}` meets `U`
nontrivially. -/
def IsLinearRobustSGOver {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) (δ : ℝ) (U : Submodule K V) (F : Finset V) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧
  Module.Finite K U ∧ Module.finrank K U ≤ r ∧
  (∀ v ∈ F, v ≠ 0) ∧
  (∀ u ∈ F, ∀ v ∈ F, u ≠ v → LinearIndependent K ![u, v]) ∧
  (∀ v ∈ F, v ∉ U →
    δ * ((F.card : ℝ) - 1) ≤
      ((let _ := Classical.decEq V
        let _ : DecidablePred (· ∈ U) := Classical.decPred _
        F.filter fun w ↦ w ≠ v ∧ w ∉ U ∧
          (3 ≤ (let _ : DecidablePred (· ∈ Submodule.span K ({v, w} : Set V)) := Classical.decPred _
                (F.filter fun u ↦ u ∈ Submodule.span K ({v, w} : Set V)).card) ∨
            Submodule.span K ({v, w} : Set V) ⊓ U ≠ ⊥)).card : ℝ))

/-- `F` is an `(r, δ)`-robust linear Sylvester-Gallai configuration if it is one over some
subspace `U` of dimension at most `r`. -/
def IsLinearRobustSG {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) (δ : ℝ) (F : Finset V) : Prop :=
  ∃ U : Submodule K V, IsLinearRobustSGOver r δ U F

/-- A finite set `F` of nonzero, pairwise linearly independent vectors is an `(r, δ)`-partial
linear Edelstein-Kelly configuration with respect to error set `G` (`|G| ≤ r`) and ordered
partition `F \ G = F₁ ⊔ F₂ ⊔ F₃` (`|F₃| ≤ |F₂| ≤ |F₁|`) if each vector in one color class forms
a dependent triple with at least a `δ`-fraction of another color class and a vector from the
third color class or `G`. -/
def IsPartialLinearEKWith {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) (δ : ℝ) (F F₁ F₂ F₃ G : Finset V) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧
  (∀ v ∈ F, v ≠ 0) ∧
  (∀ u ∈ F, ∀ v ∈ F, u ≠ v → LinearIndependent K ![u, v]) ∧
  G ⊆ F ∧ G.card ≤ r ∧
  (let _ := Classical.decEq V; F₁ ∪ F₂ ∪ F₃ = F \ G) ∧
  Disjoint F₁ F₂ ∧ Disjoint F₁ F₃ ∧ Disjoint F₂ F₃ ∧
  F₃.card ≤ F₂.card ∧ F₂.card ≤ F₁.card ∧
  (∀ v ∈ F₁, δ * (F₂.card : ℝ) ≤
    ((let _ := Classical.decEq V
      let _ : DecidablePred (fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)) :=
        Classical.decPred _
      (F₂.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card) : ℝ)) ∧
  (∀ v ∈ F₂, δ * (F₁.card : ℝ) ≤
    ((let _ := Classical.decEq V
      let _ : DecidablePred (fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)) :=
        Classical.decPred _
      (F₁.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card) : ℝ)) ∧
  (∀ v ∈ F₃, δ * (F₁.card : ℝ) ≤
    ((let _ := Classical.decEq V
      let _ : DecidablePred (fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)) :=
        Classical.decPred _
      (F₁.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card) : ℝ))

/-- `F` is an `(r, δ)`-partial linear Edelstein-Kelly configuration if there exist `F₁, F₂, F₃, G`
witnessing `IsPartialLinearEKWith`. -/
def IsPartialLinearEK {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) (δ : ℝ) (F : Finset V) : Prop :=
  ∃ F₁ F₂ F₃ G : Finset V, IsPartialLinearEKWith (K := K) r δ F F₁ F₂ F₃ G

/-! ### Elementary Finite-Sum Bernoulli Chernoff Bounds -/

section FiniteChernoff

variable {α : Type*}

/-- Exact finite Bernoulli product weight `p^{|T|} (1 - p)^{|S| - |T|}` for `T ⊆ S`. -/
private def bernWeight (S : Finset α) (p : ℝ) (T : Finset α) : ℝ :=
  p ^ T.card * (1 - p) ^ (S.card - T.card)

private theorem bernWeight_nonneg {S : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Finset α) : 0 ≤ bernWeight S p T := by
  unfold bernWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private theorem sum_bernWeight_mul_prod (S : Finset α) (p : ℝ) (f : α → ℝ) :
    ∑ T ∈ S.powerset, bernWeight S p T * (∏ x ∈ T, f x) =
      ∏ x ∈ S, (1 - p + p * f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [bernWeight]
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
    · have h1 :
          ∑ T ∈ S.powerset, bernWeight (insert a S) p T * ∏ x ∈ T, f x =
            (1 - p) * ∑ T ∈ S.powerset, bernWeight S p T * ∏ x ∈ T, f x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
        have hsub : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
        unfold bernWeight
        rw [hcard, hsub, pow_succ]
        ring
      have h2 :
          ∑ T ∈ S.powerset.image (insert a), bernWeight (insert a S) p T * ∏ x ∈ T, f x =
            (p * f a) * ∑ T ∈ S.powerset, bernWeight S p T * ∏ x ∈ T, f x := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
          have hcardS : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
          have hcardT : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem haT
          unfold bernWeight
          rw [hcardS, hcardT, Nat.add_sub_add_right, pow_succ, Finset.prod_insert haT]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X ↦ X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro T hT hTim
      rcases Finset.mem_image.mp hTim with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

private theorem sum_bernWeight_eq_one (S : Finset α) (p : ℝ) :
    ∑ T ∈ S.powerset, bernWeight S p T = 1 := by
  have h := sum_bernWeight_mul_prod S p (fun _ ↦ 1)
  simpa using h

private theorem chernoff_upper_two (S : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ T ∈ S.powerset.filter (fun T ↦ 2 * (p * (S.card : ℝ)) < (T.card : ℝ)), bernWeight S p T ≤
      Real.exp (-(p * (S.card : ℝ)) / 4) := by
  let μ : ℝ := p * (S.card : ℝ)
  have hμ0 : 0 ≤ μ := by positivity
  have hmgf : ∑ T ∈ S.powerset, bernWeight S p T * (2 : ℝ) ^ T.card ≤ Real.exp μ := by
    have h1 := sum_bernWeight_mul_prod S p (fun _ ↦ (2 : ℝ))
    simp only [Finset.prod_const] at h1
    rw [h1]
    have hbase : 1 - p + p * 2 = 1 + p := by ring
    rw [hbase]
    calc
      (1 + p) ^ S.card ≤ (Real.exp p) ^ S.card := by
        refine pow_le_pow_left₀ (by linarith) ?_ S.card
        linarith [Real.add_one_le_exp p]
      _ = Real.exp μ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmarkov :
      Real.exp (2 * Real.log 2 * μ) *
        ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)), bernWeight S p T ≤
        ∑ T ∈ S.powerset, bernWeight S p T * (2 : ℝ) ^ T.card := by
    rw [Finset.mul_sum]
    calc
      ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)),
          Real.exp (2 * Real.log 2 * μ) * bernWeight S p T
        ≤ ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)),
            bernWeight S p T * (2 : ℝ) ^ T.card := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hgt : 2 * μ < (T.card : ℝ) := (Finset.mem_filter.mp hT).2
          have hpow : (2 : ℝ) ^ T.card = Real.exp (Real.log 2 * (T.card : ℝ)) := by
            rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [hpow, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp0 hp1 T)
          apply Real.exp_le_exp.mpr
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          nlinarith
      _ ≤ ∑ T ∈ S.powerset, bernWeight S p T * (2 : ℝ) ^ T.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ ↦ ?_
          have := bernWeight_nonneg (S := S) hp0 hp1 T
          positivity
  have hbound :
      ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)), bernWeight S p T ≤
        Real.exp (μ - 2 * Real.log 2 * μ) := by
    have hpos : 0 < Real.exp (2 * Real.log 2 * μ) := Real.exp_pos _
    have hle : Real.exp (2 * Real.log 2 * μ) *
        ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)), bernWeight S p T ≤
        Real.exp μ := hmarkov.trans hmgf
    calc
      ∑ T ∈ S.powerset.filter (fun T ↦ 2 * μ < (T.card : ℝ)), bernWeight S p T
        ≤ Real.exp μ / Real.exp (2 * Real.log 2 * μ) := (le_div_iff₀' hpos).mpr hle
      _ = Real.exp (μ - 2 * Real.log 2 * μ) := (Real.exp_sub _ _).symm
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith

private theorem chernoff_lower_half [DecidableEq α] (S A : Finset α) (hAS : A ⊆ S) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < p * (A.card : ℝ) / 2), bernWeight S p T ≤
      Real.exp (-(p * (A.card : ℝ)) / 8) := by
  let μ : ℝ := p * (A.card : ℝ)
  have hμ0 : 0 ≤ μ := by positivity
  let f : α → ℝ := fun x ↦ if x ∈ A then (1 / 2 : ℝ) else 1
  have hprod_T : ∀ T : Finset α, ∏ x ∈ T, f x = (1 / 2 : ℝ) ^ (T ∩ A).card := by
    intro T
    have hsplit : T = (T ∩ A) ∪ (T \ A) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (T ∩ A) (T \ A) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
    have h1 : ∏ x ∈ T ∩ A, f x = (1 / 2 : ℝ) ^ (T ∩ A).card := by
      calc
        ∏ x ∈ T ∩ A, f x = ∏ _x ∈ T ∩ A, (1 / 2 : ℝ) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          simp [f, (Finset.mem_inter.mp hx).2]
        _ = (1 / 2 : ℝ) ^ (T ∩ A).card := Finset.prod_const _
    have h2 : ∏ x ∈ T \ A, f x = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      simp [f, (Finset.mem_sdiff.mp hx).2]
    rw [h1, h2, mul_one]
  have hmgf : ∑ T ∈ S.powerset, bernWeight S p T * (1 / 2 : ℝ) ^ (T ∩ A).card ≤
      Real.exp (-μ / 2) := by
    have h1 := sum_bernWeight_mul_prod S p f
    have hlhs : ∑ T ∈ S.powerset, bernWeight S p T * (1 / 2 : ℝ) ^ (T ∩ A).card =
        ∏ x ∈ S, (1 - p + p * f x) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun T _ ↦ by rw [hprod_T T]
    rw [hlhs]
    have hSsplit : S = A ∪ (S \ A) := (Finset.union_sdiff_of_subset hAS).symm
    conv_lhs => rw [hSsplit]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    have hA : ∏ x ∈ A, (1 - p + p * f x) = (1 - p / 2) ^ A.card := by
      calc
        ∏ x ∈ A, (1 - p + p * f x) = ∏ _x ∈ A, (1 - p / 2) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          simp only [f, hx, ↓reduceIte]
          ring
        _ = (1 - p / 2) ^ A.card := Finset.prod_const _
    have hSA : ∏ x ∈ S \ A, (1 - p + p * f x) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      simp only [f, hxA, ↓reduceIte]
      ring
    rw [hA, hSA, mul_one]
    calc
      (1 - p / 2) ^ A.card ≤ (Real.exp (-p / 2)) ^ A.card := by
        refine pow_le_pow_left₀ (by linarith) ?_ A.card
        linarith [Real.add_one_le_exp (-p / 2)]
      _ = Real.exp (-μ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmarkov :
      Real.exp (-Real.log 2 * (μ / 2)) *
        ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2), bernWeight S p T ≤
        ∑ T ∈ S.powerset, bernWeight S p T * (1 / 2 : ℝ) ^ (T ∩ A).card := by
    rw [Finset.mul_sum]
    calc
      ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2),
          Real.exp (-Real.log 2 * (μ / 2)) * bernWeight S p T
        ≤ ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2),
            bernWeight S p T * (1 / 2 : ℝ) ^ (T ∩ A).card := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hlt : ((T ∩ A).card : ℝ) < μ / 2 := (Finset.mem_filter.mp hT).2
          have hpow : (1 / 2 : ℝ) ^ (T ∩ A).card =
              Real.exp (-Real.log 2 * ((T ∩ A).card : ℝ)) := by
            have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
            rw [hhalf, ← Real.exp_nat_mul]
            congr 1; ring
          rw [hpow, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg (S := S) hp0 hp1 T)
          apply Real.exp_le_exp.mpr
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          nlinarith
      _ ≤ ∑ T ∈ S.powerset, bernWeight S p T * (1 / 2 : ℝ) ^ (T ∩ A).card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ ↦ ?_
          have := bernWeight_nonneg (S := S) hp0 hp1 T
          positivity
  have hbound :
      ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2), bernWeight S p T ≤
        Real.exp (-μ / 2 - (-Real.log 2 * (μ / 2))) := by
    have hpos : 0 < Real.exp (-Real.log 2 * (μ / 2)) := Real.exp_pos _
    have hle : Real.exp (-Real.log 2 * (μ / 2)) *
        ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2), bernWeight S p T ≤
        Real.exp (-μ / 2) := hmarkov.trans hmgf
    calc
      ∑ T ∈ S.powerset.filter (fun T ↦ ((T ∩ A).card : ℝ) < μ / 2), bernWeight S p T
        ≤ Real.exp (-μ / 2) / Real.exp (-Real.log 2 * (μ / 2)) := (le_div_iff₀' hpos).mpr hle
      _ = Real.exp (-μ / 2 - (-Real.log 2 * (μ / 2))) := (Real.exp_sub _ _).symm
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  nlinarith

end FiniteChernoff

/-! ### Linear Algebra Helpers -/

section LinearAlgebraHelpers

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem mem_span_pair_swap {u v w : V}
    (huw : LinearIndependent K ![u, w])
    (hw_mem : w ∈ Submodule.span K ({v, u} : Set V)) :
    v ∈ Submodule.span K ({u, w} : Set V) := by
  rw [Submodule.mem_span_pair] at hw_mem ⊢
  rcases hw_mem with ⟨a, b, hab⟩
  have ha0 : a ≠ 0 := by
    intro h
    subst h
    rw [zero_smul, zero_add] at hab
    have hlin := Fintype.linearIndependent_iff.mp huw ![b, -1] (by
      simp [Fin.sum_univ_two, hab])
    have h1 := hlin 1
    simp at h1
  refine ⟨-(a⁻¹ * b), a⁻¹, ?_⟩
  calc
    (-(a⁻¹ * b)) • u + a⁻¹ • w
      = (-(a⁻¹ * b)) • u + a⁻¹ • (a • v + b • u) := by rw [hab]
    _ = (-(a⁻¹ * b)) • u + ((a⁻¹ * a) • v + (a⁻¹ * b) • u) := by
        rw [smul_add, smul_smul, smul_smul]
    _ = v := by
        rw [inv_mul_cancel₀ ha0, one_smul, neg_smul]
        abel

private theorem eq_of_mem_span_pair_and_mem_submodule {U : Submodule K V} {v w u₁ u₂ : V}
    (hvU : v ∉ U) (hu₁U : u₁ ∈ U) (hu₂U : u₂ ∈ U)
    (h1 : u₁ ∈ Submodule.span K ({v, w} : Set V))
    (h2 : u₂ ∈ Submodule.span K ({v, w} : Set V))
    (hind : u₁ ≠ u₂ → LinearIndependent K ![u₁, u₂]) : u₁ = u₂ := by
  by_contra hne
  have hli := hind hne
  rw [Submodule.mem_span_pair] at h1 h2
  rcases h1 with ⟨a₁, b₁, hab₁⟩
  rcases h2 with ⟨a₂, b₂, hab₂⟩
  have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro h0
    by_cases hb1 : b₁ = 0
    · by_cases hb2 : b₂ = 0
      · have hcomb : a₂ • u₁ + (-a₁) • u₂ = 0 := by
          rw [← hab₁, ← hab₂, hb1, hb2, zero_smul, add_zero, add_zero,
            smul_smul, smul_smul, neg_mul, mul_comm a₂ a₁, neg_smul, add_neg_cancel]
        have hlin := Fintype.linearIndependent_iff.mp hli ![a₂, -a₁] (by
          simpa [Fin.sum_univ_two] using hcomb)
        have ha2 : a₂ = 0 := by simpa using hlin 0
        have ha1 : a₁ = 0 := neg_eq_zero.mp (by simpa using hlin 1)
        have hu10 : u₁ = 0 := by rw [← hab₁, ha1, hb1, zero_smul, zero_smul, add_zero]
        have h0' := Fintype.linearIndependent_iff.mp hli ![(1 : K), 0] (by
          simp [Fin.sum_univ_two, hu10])
        exact (one_ne_zero (α := K)) (by simpa using h0' 0)
      · have ha1 : a₁ = 0 := by
          have : a₁ * b₂ = 0 := by linear_combination h0 + a₂ * hb1
          exact (mul_eq_zero.mp this).resolve_right hb2
        have hu10 : u₁ = 0 := by rw [← hab₁, ha1, hb1, zero_smul, zero_smul, add_zero]
        have h0' := Fintype.linearIndependent_iff.mp hli ![(1 : K), 0] (by
          simp [Fin.sum_univ_two, hu10])
        exact (one_ne_zero (α := K)) (by simpa using h0' 0)
    · have hcomb : b₂ • u₁ + (-b₁) • u₂ = 0 := by
        rw [← hab₁, ← hab₂]
        calc
          b₂ • (a₁ • v + b₁ • w) + (-b₁) • (a₂ • v + b₂ • w)
            = (b₂ * a₁ + (-b₁) * a₂) • v + (b₂ * b₁ + (-b₁) * b₂) • w := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              rw [add_smul, add_smul]
              abel
          _ = 0 := by
              have hcoef1 : b₂ * a₁ + (-b₁) * a₂ = 0 := by linear_combination h0
              have hcoef2 : b₂ * b₁ + (-b₁) * b₂ = 0 := by ring
              rw [hcoef1, hcoef2, zero_smul, zero_smul, add_zero]
      have hlin := Fintype.linearIndependent_iff.mp hli ![b₂, -b₁] (by
        simpa [Fin.sum_univ_two] using hcomb)
      exact hb1 (neg_eq_zero.mp (by simpa using hlin 1))
  have hv_mem : v ∈ U := by
    have hcomb : (a₁ * b₂ - a₂ * b₁) • v = b₂ • u₁ + (-b₁) • u₂ := by
      rw [← hab₁, ← hab₂, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        sub_smul]
      have h1' : b₂ * a₁ = a₁ * b₂ := mul_comm _ _
      have h2' : (-b₁) * a₂ = -(a₂ * b₁) := by ring
      have h3' : (-b₁) * b₂ = -(b₂ * b₁) := by ring
      rw [h1', h2', h3', neg_smul, neg_smul]
      abel
    have hUmem : (a₁ * b₂ - a₂ * b₁) • v ∈ U := by
      rw [hcomb]
      exact U.add_mem (U.smul_mem b₂ hu₁U) (U.smul_mem (-b₁) hu₂U)
    have hscaled := U.smul_mem (a₁ * b₂ - a₂ * b₁)⁻¹ hUmem
    rwa [smul_smul, inv_mul_cancel₀ hdet, one_smul] at hscaled
  exact hvU hv_mem

end LinearAlgebraHelpers

/-! ### Subsampling and Balancing Reduction -/

section PartialLinearEKReduction

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Every element of `F₁` lies in `span(F₂ ∪ F₃ ∪ G)` whenever `F₂` is nonempty. -/
theorem partialLinearEK_span_eq_of_subset {r : ℕ} {δ : ℝ} {F F₁ F₂ F₃ G F₁' : Finset V}
    (hEK : IsPartialLinearEKWith (K := K) r δ F F₁ F₂ F₃ G)
    (hF₂ne : F₂.Nonempty) (hF₁' : F₁' ⊆ F₁) :
    Submodule.span K ((F₁' : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V)) =
      Submodule.span K (F : Set V) := by
  classical
  rcases hEK with
    ⟨hδpos, _, hFne, hFli, hGF, _, hpart, hdisj12, hdisj13, hdisj23, _, _, hF1cond, _, _⟩
  apply le_antisymm
  · refine Submodule.span_mono ?_
    intro x hx
    have hsub1 : F₁ ⊆ F := fun a ha ↦ by
      have : a ∈ F \ G := by rw [← hpart]; simp [ha]
      exact (Finset.mem_sdiff.mp this).1
    have hsub2 : F₂ ⊆ F := fun a ha ↦ by
      have : a ∈ F \ G := by rw [← hpart]; simp [ha]
      exact (Finset.mem_sdiff.mp this).1
    have hsub3 : F₃ ⊆ F := fun a ha ↦ by
      have : a ∈ F \ G := by rw [← hpart]; simp [ha]
      exact (Finset.mem_sdiff.mp this).1
    simp only [Set.mem_union, Finset.mem_coe] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact hsub1 (hF₁' hx)
    · exact hsub2 hx
    · exact hsub3 hx
    · exact hGF hx
  · rw [Submodule.span_le]
    intro v hv
    by_cases hvG : v ∈ G
    · exact Submodule.subset_span (by simp [hvG])
    · have hv' : v ∈ F₁ ∪ F₂ ∪ F₃ := by rw [hpart]; exact Finset.mem_sdiff.mpr ⟨hv, hvG⟩
      simp only [Finset.mem_union] at hv'
      rcases hv' with (hv1 | hv2) | hv3
      · have hcnt := hF1cond v hv1
        have hpos : (0 : ℝ) < δ * (F₂.card : ℝ) := by
          have hcard : (0 : ℝ) < (F₂.card : ℝ) := Nat.cast_pos.mpr hF₂ne.card_pos
          positivity
        have hfilt_ne :
            (F₂.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hcnt0 : δ * (F₂.card : ℝ) ≤ 0 := by
            have h1 : δ * (F₂.card : ℝ) ≤
                ((F₂.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card :
                  ℝ) :=
              hcnt.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
                (congrArg Finset.card (by ext x; simp))))
            rw [hempty, Finset.card_empty, Nat.cast_zero] at h1
            exact h1
          linarith
        rcases hfilt_ne with ⟨u, hu⟩
        rcases Finset.mem_filter.mp hu with ⟨hu2, w, hw, hwspan⟩
        have huF : u ∈ F := by
          have : u ∈ F \ G := by rw [← hpart]; simp [hu2]
          exact (Finset.mem_sdiff.mp this).1
        have hwF : w ∈ F := by
          rcases Finset.mem_union.mp hw with hw3 | hwG
          · have : w ∈ F \ G := by rw [← hpart]; simp [hw3]
            exact (Finset.mem_sdiff.mp this).1
          · exact hGF hwG
        have huw_ne : u ≠ w := by
          intro heq
          subst heq
          rcases Finset.mem_union.mp hw with hw3 | hwG
          · exact Finset.disjoint_left.mp hdisj23 hu2 hw3
          · have : u ∈ F \ G := by rw [← hpart]; simp [hu2]
            exact (Finset.mem_sdiff.mp this).2 hwG
        have hv_in_uw : v ∈ Submodule.span K ({u, w} : Set V) :=
          mem_span_pair_swap (hFli u huF w hwF huw_ne) hwspan
        refine Submodule.span_mono ?_ hv_in_uw
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · simp [hu2]
        · rw [Set.mem_singleton_iff] at hx'
          subst hx'
          rcases Finset.mem_union.mp hw with hw3 | hwG
          · simp [hw3]
          · simp [hwG]
      · exact Submodule.subset_span (by simp [hv2])
      · exact Submodule.subset_span (by simp [hv3])

/-- Small-`F₂` rank bound for partial linear Edelstein-Kelly configurations: if `F₂` is nonempty
and `|F₂| ≤ M`, then `dim span(F) ≤ r + 2 * M`. -/
theorem partialLinearEK_rank_le_of_small_F2 {r M : ℕ} {δ : ℝ} {F F₁ F₂ F₃ G : Finset V}
    (hEK : IsPartialLinearEKWith (K := K) r δ F F₁ F₂ F₃ G)
    (hF₂ne : F₂.Nonempty) (hM : F₂.card ≤ M) :
    Module.finrank K (Submodule.span K (F : Set V)) ≤ r + 2 * M := by
  classical
  have hspan := partialLinearEK_span_eq_of_subset hEK hF₂ne (Finset.empty_subset F₁)
  rcases hEK with ⟨_, _, _, _, _, hGr, _, _, _, _, h32, _⟩
  let S : Finset V := F₂ ∪ F₃ ∪ G
  have hS_eq : ((∅ : Finset V) : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V) =
      (S : Set V) := by
    ext x; simp [S, or_assoc]
  rw [hS_eq] at hspan
  rw [← hspan]
  have h1 : Module.finrank K (Submodule.span K (S : Set V)) ≤ S.card := by
    simpa using finrank_span_le_card (R := K) (S : Set V)
  have h2 : S.card ≤ F₂.card + F₃.card + G.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  omega

/-- Reduction from a balanced partial linear Edelstein-Kelly configuration (`|F₁'| ≤ 2 |F₂|`) to
an `(r, δ' / 4)`-robust linear Sylvester-Gallai configuration over `U = span(G)`. -/
theorem partialLinearEK_balanced_to_robustSG {r : ℕ} {δ' : ℝ} {F' F₁' F₂ F₃ G : Finset V}
    (hEK : IsPartialLinearEKWith (K := K) r δ' F' F₁' F₂ F₃ G)
    (hbal : F₁'.card ≤ 2 * F₂.card) :
    let U : Submodule K V := Submodule.span K (G : Set V)
    let F₀ : Finset V :=
      let _ := Classical.decEq V
      let _ : DecidablePred (· ∈ U) := Classical.decPred _
      (F₁' ∪ F₂ ∪ F₃).filter (· ∉ U)
    F₀ ⊆ F' ∧
    Submodule.span K ((F₀ : Set V) ∪ (G : Set V)) = Submodule.span K (F' : Set V) ∧
    IsLinearRobustSGOver r (δ' / 4) U F₀ := by
  classical
  intro U F₀
  rcases hEK with
    ⟨hδ'pos, hδ'le1, hF'ne, hF'li, hGF', hGr, hpart, hdisj12, hdisj13, hdisj23,
      h32, h21, hF1cond, hF2cond, hF3cond⟩
  have hF0_sub_parts : F₀ ⊆ F₁' ∪ F₂ ∪ F₃ := Finset.filter_subset _ _
  have hparts_sub_F' : F₁' ∪ F₂ ∪ F₃ ⊆ F' := by
    rw [hpart]
    exact Finset.sdiff_subset
  have hF0_sub : F₀ ⊆ F' := hF0_sub_parts.trans hparts_sub_F'
  have hspan_eq :
      Submodule.span K ((F₀ : Set V) ∪ (G : Set V)) = Submodule.span K (F' : Set V) := by
    apply le_antisymm
    · refine Submodule.span_mono ?_
      intro x hx
      rcases hx with hx0 | hxG
      · exact hF0_sub hx0
      · exact hGF' hxG
    · rw [Submodule.span_le]
      intro x hx
      by_cases hxU : x ∈ U
      · exact Submodule.span_mono Set.subset_union_right hxU
      · have hxG : x ∉ G := fun h ↦ hxU (Submodule.subset_span h)
        have hxparts : x ∈ F₁' ∪ F₂ ∪ F₃ := by rw [hpart]; exact Finset.mem_sdiff.mpr ⟨hx, hxG⟩
        have hxF0 : x ∈ F₀ := Finset.mem_filter.mpr ⟨hxparts, hxU⟩
        exact Submodule.subset_span (Or.inl hxF0)
  have hUfin : Module.Finite K U := Module.Finite.span_of_finite K G.finite_toSet
  have hUdim : Module.finrank K U ≤ r := by
    have h1 : Module.finrank K U ≤ G.card := by
      simpa using finrank_span_le_card (R := K) (G : Set V)
    omega
  have hF0_card : F₀.card ≤ 4 * F₂.card := by
    have h1 : F₀.card ≤ (F₁' ∪ F₂ ∪ F₃).card := Finset.card_le_card hF0_sub_parts
    have h2 : (F₁' ∪ F₂ ∪ F₃).card ≤ F₁'.card + F₂.card + F₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  refine ⟨hF0_sub, hspan_eq, ?_⟩
  refine ⟨by linarith, by linarith, hUfin, hUdim,
    fun v hv ↦ hF'ne v (hF0_sub hv),
    fun u hu v hv hne ↦ hF'li u (hF0_sub hu) v (hF0_sub hv) hne, ?_⟩
  have hcount_neighbors :
      ∀ {A B : Finset V} (_hA : A ⊆ F₁' ∪ F₂ ∪ F₃) (_hB : B ⊆ F₁' ∪ F₂ ∪ F₃)
        (_hAB : Disjoint A B) {v : V} (_hv : v ∈ F₀) (_hvA : v ∉ A) (_hvB : v ∉ B),
        (A.filter fun u ↦ ∃ w ∈ B ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card ≤
          (F₀.filter fun w ↦ w ≠ v ∧ w ∉ U ∧
            (3 ≤ (F₀.filter fun u ↦ u ∈ Submodule.span K ({v, w} : Set V)).card ∨
              Submodule.span K ({v, w} : Set V) ⊓ U ≠ ⊥)).card := by
    intro A B hA hB hAB v hv hvA hvB
    have hvU : v ∉ U := (Finset.mem_filter.mp hv).2
    let Agood := A.filter fun u ↦ ∃ w ∈ B ∪ G, w ∈ Submodule.span K ({v, u} : Set V)
    let Nv := F₀.filter fun w ↦ w ≠ v ∧ w ∉ U ∧
      (3 ≤ (F₀.filter fun u ↦ u ∈ Submodule.span K ({v, w} : Set V)).card ∨
        Submodule.span K ({v, w} : Set V) ⊓ U ≠ ⊥)
    have hmap_ex : ∀ u ∈ Agood,
        ∃ z ∈ Nv, (u ∉ U → z = u) ∧ (u ∈ U → z ∈ B ∧ u ∈ Submodule.span K ({v, z} : Set V)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, w, hwBG, hwspan⟩
      have huF' : u ∈ F' := hparts_sub_F' (hA huA)
      have hvF' : v ∈ F' := hF0_sub hv
      have huv_ne : u ≠ v := fun h ↦ hvA (h ▸ huA)
      have hwF' : w ∈ F' := by
        rcases Finset.mem_union.mp hwBG with hwB | hwG
        · exact hparts_sub_F' (hB hwB)
        · exact hGF' hwG
      have hvw_ne : v ≠ w := by
        intro h
        subst h
        rcases Finset.mem_union.mp hwBG with hwB | hwG
        · exact hvB hwB
        · exact hvU (Submodule.subset_span hwG)
      have huw_ne : u ≠ w := by
        intro h
        subst h
        rcases Finset.mem_union.mp hwBG with hwB | hwG
        · exact Finset.disjoint_left.mp hAB huA hwB
        · have : u ∈ F' \ G := by rw [← hpart]; exact hA huA
          exact (Finset.mem_sdiff.mp this).2 hwG
      by_cases huU : u ∈ U
      · have hwU : w ∉ U := by
          intro hwU'
          have hv_in : v ∈ Submodule.span K ({u, w} : Set V) :=
            mem_span_pair_swap (hF'li u huF' w hwF' huw_ne) hwspan
          have hsubU : Submodule.span K ({u, w} : Set V) ≤ U := by
            rw [Submodule.span_le]
            rintro x (rfl | rfl) <;> assumption
          exact hvU (hsubU hv_in)
        have hwB : w ∈ B := by
          rcases Finset.mem_union.mp hwBG with hwB | hwG
          · exact hwB
          · exact (hwU (Submodule.subset_span hwG)).elim
        have hwF0 : w ∈ F₀ := Finset.mem_filter.mpr ⟨hB hwB, hwU⟩
        have hu_in_vw : u ∈ Submodule.span K ({v, w} : Set V) := by
          have h1 : u ∈ Submodule.span K ({w, v} : Set V) := by
            have hswap : Submodule.span K ({v, u} : Set V) = Submodule.span K ({u, v} : Set V) := by
              rw [Set.pair_comm]
            rw [hswap] at hwspan
            have := mem_span_pair_swap (hF'li v hvF' w hwF' hvw_ne) hwspan
            rwa [Set.pair_comm] at this
          rwa [Set.pair_comm] at h1
        have hinf : Submodule.span K ({v, w} : Set V) ⊓ U ≠ ⊥ := by
          intro hbot
          have hmem : u ∈ (⊥ : Submodule K V) := hbot ▸ ⟨hu_in_vw, huU⟩
          exact hF'ne u huF' hmem
        have hwNv : w ∈ Nv :=
          Finset.mem_filter.mpr ⟨hwF0, hvw_ne.symm, hwU, Or.inr hinf⟩
        exact ⟨w, hwNv, fun h ↦ (h huU).elim, fun _ ↦ ⟨hwB, hu_in_vw⟩⟩
      · have huF0 : u ∈ F₀ := Finset.mem_filter.mpr ⟨hA huA, huU⟩
        have hcond : 3 ≤ (F₀.filter fun x ↦ x ∈ Submodule.span K ({v, u} : Set V)).card ∨
            Submodule.span K ({v, u} : Set V) ⊓ U ≠ ⊥ := by
          by_cases hwU : w ∈ U
          · right
            intro hbot
            have hmem : w ∈ (⊥ : Submodule K V) := hbot ▸ ⟨hwspan, hwU⟩
            exact hF'ne w hwF' hmem
          · left
            have hwB : w ∈ B := by
              rcases Finset.mem_union.mp hwBG with hwB | hwG
              · exact hwB
              · exact (hwU (Submodule.subset_span hwG)).elim
            have hwF0 : w ∈ F₀ := Finset.mem_filter.mpr ⟨hB hwB, hwU⟩
            have hsub3 : ({v, u, w} : Finset V) ⊆
                F₀.filter fun x ↦ x ∈ Submodule.span K ({v, u} : Set V) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hv, Submodule.subset_span (Set.mem_insert _ _)⟩
              · exact Finset.mem_filter.mpr
                  ⟨huF0, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
              · exact Finset.mem_filter.mpr ⟨hwF0, hwspan⟩
            have hcard3 : ({v, u, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [huw_ne]
              · simp [huv_ne.symm, hvw_ne]
            exact hcard3 ▸ Finset.card_le_card hsub3
        have huNv : u ∈ Nv := Finset.mem_filter.mpr ⟨huF0, huv_ne, huU, hcond⟩
        exact ⟨u, huNv, fun _ ↦ rfl, fun h ↦ (huU h).elim⟩
    choose z hzNv hz_notU hz_inU using hmap_ex
    refine Finset.card_le_card_of_injOn (fun u ↦ if h : u ∈ Agood then z u h else v) ?_ ?_
    · intro u hu
      change (if h : u ∈ Agood then z u h else v) ∈ Nv
      split_ifs with h
      · exact hzNv u h
      · exact (h hu).elim
    · intro u₁ hu₁ u₂ hu₂ heq
      change (if h : u₁ ∈ Agood then z u₁ h else v) =
          (if h : u₂ ∈ Agood then z u₂ h else v) at heq
      split_ifs at heq with h₁ h₂
      · have hu₁A : u₁ ∈ A := (Finset.mem_filter.mp hu₁).1
        have hu₂A : u₂ ∈ A := (Finset.mem_filter.mp hu₂).1
        by_cases h1U : u₁ ∈ U <;> by_cases h2U : u₂ ∈ U
        · obtain ⟨_, hu₁span⟩ := hz_inU u₁ h₁ h1U
          obtain ⟨_, hu₂span⟩ := hz_inU u₂ h₂ h2U
          rw [heq] at hu₁span
          exact eq_of_mem_span_pair_and_mem_submodule hvU h1U h2U hu₁span hu₂span
            (hF'li u₁ (hparts_sub_F' (hA hu₁A)) u₂ (hparts_sub_F' (hA hu₂A)))
        · obtain ⟨hz₁B, _⟩ := hz_inU u₁ h₁ h1U
          rw [heq, hz_notU u₂ h₂ h2U] at hz₁B
          exact (Finset.disjoint_left.mp hAB hu₂A hz₁B).elim
        · obtain ⟨hz₂B, _⟩ := hz_inU u₂ h₂ h2U
          rw [← heq, hz_notU u₁ h₁ h1U] at hz₂B
          exact (Finset.disjoint_left.mp hAB hu₁A hz₂B).elim
        · rw [hz_notU u₁ h₁ h1U, hz_notU u₂ h₂ h2U] at heq
          exact heq
      · exact (h₂ hu₂).elim
      · exact (h₁ hu₁).elim
      · exact (h₁ hu₁).elim
  intro v hvF0 hvU
  have hvparts : v ∈ F₁' ∪ F₂ ∪ F₃ := hF0_sub_parts hvF0
  have hsub1 : F₁' ⊆ F₁' ∪ F₂ ∪ F₃ := fun x hx ↦ by simp [hx]
  have hsub2 : F₂ ⊆ F₁' ∪ F₂ ∪ F₃ := fun x hx ↦ by simp [hx]
  have hsub3 : F₃ ⊆ F₁' ∪ F₂ ∪ F₃ := fun x hx ↦ by simp [hx]
  have hge_F2 : δ' * (F₂.card : ℝ) ≤
      ((F₀.filter fun w ↦ w ≠ v ∧ w ∉ U ∧
        (3 ≤ (F₀.filter fun u ↦ u ∈ Submodule.span K ({v, w} : Set V)).card ∨
          Submodule.span K ({v, w} : Set V) ⊓ U ≠ ⊥)).card : ℝ) := by
    simp only [Finset.mem_union] at hvparts
    rcases hvparts with (hv1 | hv2) | hv3
    · have h1 := hF1cond v hv1
      have h1' : δ' * (F₂.card : ℝ) ≤
          ((F₂.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card : ℝ) :=
        h1.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by ext x; simp))))
      have h2 := hcount_neighbors hsub2 hsub3 hdisj23 hvF0
        (Finset.disjoint_left.mp hdisj12 hv1) (Finset.disjoint_left.mp hdisj13 hv1)
      exact h1'.trans (Nat.cast_le.mpr h2)
    · have h1 := hF2cond v hv2
      have h1' : δ' * (F₁'.card : ℝ) ≤
          ((F₁'.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card : ℝ) :=
        h1.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by ext x; simp))))
      have h2 := hcount_neighbors hsub1 hsub3 hdisj13 hvF0
        (Finset.disjoint_right.mp hdisj12 hv2) (Finset.disjoint_left.mp hdisj23 hv2)
      have hcard_le : (F₂.card : ℝ) ≤ (F₁'.card : ℝ) := Nat.cast_le.mpr h21
      exact (mul_le_mul_of_nonneg_left hcard_le hδ'pos.le).trans (h1'.trans (Nat.cast_le.mpr h2))
    · have h1 := hF3cond v hv3
      have h1' : δ' * (F₁'.card : ℝ) ≤
          ((F₁'.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card : ℝ) :=
        h1.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (by ext x; simp))))
      have h2 := hcount_neighbors hsub1 hsub2 hdisj12 hvF0
        (Finset.disjoint_right.mp hdisj13 hv3) (Finset.disjoint_right.mp hdisj23 hv3)
      have hcard_le : (F₂.card : ℝ) ≤ (F₁'.card : ℝ) := Nat.cast_le.mpr h21
      exact (mul_le_mul_of_nonneg_left hcard_le hδ'pos.le).trans (h1'.trans (Nat.cast_le.mpr h2))
  have hF0_real : (F₀.card : ℝ) ≤ 4 * (F₂.card : ℝ) := by exact_mod_cast hF0_card
  have hgoal : δ' / 4 * ((F₀.card : ℝ) - 1) ≤ δ' * (F₂.card : ℝ) := by nlinarith
  have hfin := hgoal.trans hge_F2
  refine hfin.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)))
  ext x
  simp only [Finset.mem_filter]

/-- Probabilistic subsampling and balancing dichotomy for partial linear Edelstein-Kelly
configurations: for any `(r, δ)`-partial linear EK configuration `F` with nonempty `F₂`,
either `dim span(F) ≤ r + 8192 * ⌈δ⁻¹ * (1 + log(δ⁻¹))⌉₊`, or there exists a subset `F₀ ⊆ F`
spanning `span(F)` together with `U = span(G)` that forms an `(r, δ / 16)`-robust linear
Sylvester-Gallai configuration over `U`. -/
theorem partialLinearEK_subsampling_reduction {r : ℕ} {δ : ℝ} {F F₁ F₂ F₃ G : Finset V}
    (hEK : IsPartialLinearEKWith (K := K) r δ F F₁ F₂ F₃ G) (hF₂ne : F₂.Nonempty) :
    Module.finrank K (Submodule.span K (F : Set V)) ≤
        r + 8192 * Nat.ceil (δ⁻¹ * (1 + Real.log (δ⁻¹))) ∨
      ∃ F₀ : Finset V, F₀ ⊆ F ∧
        Submodule.span K ((F₀ : Set V) ∪ (G : Set V)) = Submodule.span K (F : Set V) ∧
        IsLinearRobustSGOver r (δ / 16) (Submodule.span K (G : Set V)) F₀ := by
  classical
  rcases hEK with
    ⟨hδpos, hδle1, hFne, hFli, hGF, hGr, hpart, hdisj12, hdisj13, hdisj23,
      h32, h21, hF1cond, hF2cond, hF3cond⟩
  let M : ℕ := 4096 * Nat.ceil (δ⁻¹ * (1 + Real.log (δ⁻¹)))
  by_cases hsmall : F₂.card ≤ M
  · left
    have hrank := partialLinearEK_rank_le_of_small_F2
      ⟨hδpos, hδle1, hFne, hFli, hGF, hGr, hpart, hdisj12, hdisj13, hdisj23,
        h32, h21, hF1cond, hF2cond, hF3cond⟩ hF₂ne hsmall
    have h2M : 2 * M = 8192 * Nat.ceil (δ⁻¹ * (1 + Real.log (δ⁻¹))) := by
      dsimp [M]; ring
    omega
  · right
    by_cases hbal0 : F₁.card ≤ 2 * F₂.card
    · have hEK' : IsPartialLinearEKWith (K := K) r (δ / 4) F F₁ F₂ F₃ G := by
        refine ⟨by linarith, by linarith, hFne, hFli, hGF, hGr, hpart, hdisj12, hdisj13,
          hdisj23, h32, h21, ?_, ?_, ?_⟩
        · intro v hv
          have := hF1cond v hv
          have h0 : (0 : ℝ) ≤ (F₂.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · intro v hv
          have := hF2cond v hv
          have h0 : (0 : ℝ) ≤ (F₁.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · intro v hv
          have := hF3cond v hv
          have h0 : (0 : ℝ) ≤ (F₁.card : ℝ) := Nat.cast_nonneg _
          nlinarith
      obtain ⟨hsub, hspan, hSG⟩ := partialLinearEK_balanced_to_robustSG hEK' hbal0
      have hdiv : δ / 4 / 4 = δ / 16 := by ring
      rw [hdiv] at hSG
      exact ⟨_, hsub, hspan, hSG⟩
    · have hMlt : M < F₂.card := lt_of_not_ge hsmall
      have hF2_pos : 0 < F₂.card := hF₂ne.card_pos
      have hF1_pos : 0 < F₁.card := lt_of_lt_of_le hF2_pos h21
      let p : ℝ := (F₂.card : ℝ) / (F₁.card : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hF1_pos)]
        exact Nat.cast_le.mpr h21
      let A₂ : V → Finset V := fun v ↦
        F₁.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)
      let A₃ : V → Finset V := fun v ↦
        F₁.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)
      let badTop : Finset (Finset V) :=
        F₁.powerset.filter fun T ↦ 2 * (p * (F₁.card : ℝ)) < (T.card : ℝ)
      let bad₂ : V → Finset (Finset V) := fun v ↦
        F₁.powerset.filter fun T ↦ ((T ∩ A₂ v).card : ℝ) < (δ / 2) * (F₂.card : ℝ)
      let bad₃ : V → Finset (Finset V) := fun v ↦
        F₁.powerset.filter fun T ↦ ((T ∩ A₃ v).card : ℝ) < (δ / 2) * (F₂.card : ℝ)
      let badAll : Finset (Finset V) :=
        badTop ∪ F₂.biUnion bad₂ ∪ F₃.biUnion bad₃
      have hpF1 : p * (F₁.card : ℝ) = (F₂.card : ℝ) := by
        dsimp [p]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF1_pos))
      have hbadTop_le : ∑ T ∈ badTop, bernWeight F₁ p T ≤ Real.exp (-(F₂.card : ℝ) / 4) := by
        simpa [badTop, hpF1] using chernoff_upper_two F₁ hp0 hp1
      have hbad₂_le : ∀ v ∈ F₂, ∑ T ∈ bad₂ v, bernWeight F₁ p T ≤
          Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
        intro v hv
        have hAv_sub : A₂ v ⊆ F₁ := Finset.filter_subset _ _
        have hAv_card : δ * (F₁.card : ℝ) ≤ ((A₂ v).card : ℝ) :=
          (hF2cond v hv).trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
            (congrArg Finset.card (by ext x; simp [A₂]))))
        have hμ_ge : δ * (F₂.card : ℝ) ≤ p * ((A₂ v).card : ℝ) := by
          calc
            δ * (F₂.card : ℝ) = p * (δ * (F₁.card : ℝ)) := by
              rw [← hpF1]; ring
            _ ≤ p * ((A₂ v).card : ℝ) := mul_le_mul_of_nonneg_left hAv_card hp0
        have hsub : bad₂ v ⊆
            F₁.powerset.filter fun T ↦ ((T ∩ A₂ v).card : ℝ) < p * ((A₂ v).card : ℝ) / 2 := by
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTp, hlt⟩
          refine Finset.mem_filter.mpr ⟨hTp, ?_⟩
          linarith
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦
          bernWeight_nonneg (S := F₁) hp0 hp1 T
        have h2 := chernoff_lower_half F₁ (A₂ v) hAv_sub hp0 hp1
        have h3 : Real.exp (-(p * ((A₂ v).card : ℝ)) / 8) ≤
            Real.exp (-(δ * (F₂.card : ℝ)) / 8) :=
          Real.exp_le_exp.mpr (by linarith)
        exact (h1.trans h2).trans h3
      have hbad₃_le : ∀ v ∈ F₃, ∑ T ∈ bad₃ v, bernWeight F₁ p T ≤
          Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
        intro v hv
        have hAv_sub : A₃ v ⊆ F₁ := Finset.filter_subset _ _
        have hAv_card : δ * (F₁.card : ℝ) ≤ ((A₃ v).card : ℝ) :=
          (hF3cond v hv).trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
            (congrArg Finset.card (by ext x; simp [A₃]))))
        have hμ_ge : δ * (F₂.card : ℝ) ≤ p * ((A₃ v).card : ℝ) := by
          calc
            δ * (F₂.card : ℝ) = p * (δ * (F₁.card : ℝ)) := by
              rw [← hpF1]; ring
            _ ≤ p * ((A₃ v).card : ℝ) := mul_le_mul_of_nonneg_left hAv_card hp0
        have hsub : bad₃ v ⊆
            F₁.powerset.filter fun T ↦ ((T ∩ A₃ v).card : ℝ) < p * ((A₃ v).card : ℝ) / 2 := by
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTp, hlt⟩
          refine Finset.mem_filter.mpr ⟨hTp, ?_⟩
          linarith
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦
          bernWeight_nonneg (S := F₁) hp0 hp1 T
        have h2 := chernoff_lower_half F₁ (A₃ v) hAv_sub hp0 hp1
        have h3 : Real.exp (-(p * ((A₃ v).card : ℝ)) / 8) ≤
            Real.exp (-(δ * (F₂.card : ℝ)) / 8) :=
          Real.exp_le_exp.mpr (by linarith)
        exact (h1.trans h2).trans h3
      have hsum_union_le : ∀ (s : Finset V) (g : V → Finset (Finset V)),
          ∑ T ∈ s.biUnion g, bernWeight F₁ p T ≤ ∑ i ∈ s, ∑ T ∈ g i, bernWeight F₁ p T := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have h1 : ∑ T ∈ g a ∪ t.biUnion g, bernWeight F₁ p T ≤
              (∑ T ∈ g a, bernWeight F₁ p T) + ∑ T ∈ t.biUnion g, bernWeight F₁ p T := by
            have := Finset.sum_union_inter (s₁ := g a) (s₂ := t.biUnion g) (f := bernWeight F₁ p)
            have hnonneg : 0 ≤ ∑ T ∈ g a ∩ t.biUnion g, bernWeight F₁ p T :=
              Finset.sum_nonneg fun T _ ↦ bernWeight_nonneg hp0 hp1 T
            linarith
          exact h1.trans (add_le_add le_rfl ih)
      have hbadAll_le : ∑ T ∈ badAll, bernWeight F₁ p T ≤
          (1 + (F₂.card : ℝ) + (F₃.card : ℝ)) * Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
        have hu1 : ∑ T ∈ badAll, bernWeight F₁ p T ≤
            (∑ T ∈ badTop ∪ F₂.biUnion bad₂, bernWeight F₁ p T) +
              ∑ T ∈ F₃.biUnion bad₃, bernWeight F₁ p T := by
          have := Finset.sum_union_inter (s₁ := badTop ∪ F₂.biUnion bad₂) (s₂ := F₃.biUnion bad₃)
            (f := bernWeight F₁ p)
          have hnn : 0 ≤ ∑ T ∈ (badTop ∪ F₂.biUnion bad₂) ∩ F₃.biUnion bad₃, bernWeight F₁ p T :=
            Finset.sum_nonneg fun T _ ↦ bernWeight_nonneg hp0 hp1 T
          linarith
        have hu2 : ∑ T ∈ badTop ∪ F₂.biUnion bad₂, bernWeight F₁ p T ≤
            (∑ T ∈ badTop, bernWeight F₁ p T) + ∑ T ∈ F₂.biUnion bad₂, bernWeight F₁ p T := by
          have := Finset.sum_union_inter (s₁ := badTop) (s₂ := F₂.biUnion bad₂)
            (f := bernWeight F₁ p)
          have hnn : 0 ≤ ∑ T ∈ badTop ∩ F₂.biUnion bad₂, bernWeight F₁ p T :=
            Finset.sum_nonneg fun T _ ↦ bernWeight_nonneg hp0 hp1 T
          linarith
        have htop' : Real.exp (-(F₂.card : ℝ) / 4) ≤ Real.exp (-(δ * (F₂.card : ℝ)) / 8) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hb2 : ∑ T ∈ F₂.biUnion bad₂, bernWeight F₁ p T ≤
            (F₂.card : ℝ) * Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
          refine (hsum_union_le F₂ bad₂).trans ?_
          calc
            ∑ v ∈ F₂, ∑ T ∈ bad₂ v, bernWeight F₁ p T
              ≤ ∑ _v ∈ F₂, Real.exp (-(δ * (F₂.card : ℝ)) / 8) := Finset.sum_le_sum hbad₂_le
            _ = (F₂.card : ℝ) * Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hb3 : ∑ T ∈ F₃.biUnion bad₃, bernWeight F₁ p T ≤
            (F₃.card : ℝ) * Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
          refine (hsum_union_le F₃ bad₃).trans ?_
          calc
            ∑ v ∈ F₃, ∑ T ∈ bad₃ v, bernWeight F₁ p T
              ≤ ∑ _v ∈ F₃, Real.exp (-(δ * (F₂.card : ℝ)) / 8) := Finset.sum_le_sum hbad₃_le
            _ = (F₃.card : ℝ) * Real.exp (-(δ * (F₂.card : ℝ)) / 8) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have htop'' := hbadTop_le.trans htop'
        linarith
      have hbadAll_lt_one : ∑ T ∈ badAll, bernWeight F₁ p T < 1 := by
        refine lt_of_le_of_lt hbadAll_le ?_
        have hδinv_ge : (1 : ℝ) ≤ δ⁻¹ := one_le_inv₀ hδpos |>.mpr hδle1
        have hlog_nn : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg hδinv_ge
        have hM_real : 4096 * (δ⁻¹ * (1 + Real.log (δ⁻¹))) ≤ (M : ℝ) := by
          dsimp [M]
          push_cast
          have := Nat.le_ceil (δ⁻¹ * (1 + Real.log (δ⁻¹)))
          linarith
        have hF2_gt : 4096 * (δ⁻¹ * (1 + Real.log (δ⁻¹))) < (F₂.card : ℝ) :=
          lt_of_le_of_lt hM_real (Nat.cast_lt.mpr hMlt)
        let x : ℝ := δ * (F₂.card : ℝ)
        have hx_gt : 4096 * (1 + Real.log (δ⁻¹)) < x := by
          have : δ * (4096 * (δ⁻¹ * (1 + Real.log (δ⁻¹)))) < δ * (F₂.card : ℝ) :=
            mul_lt_mul_of_pos_left hF2_gt hδpos
          have hsimp : δ * (4096 * (δ⁻¹ * (1 + Real.log (δ⁻¹)))) =
              4096 * (1 + Real.log (δ⁻¹)) := by
            field_simp [hδpos.ne']
          linarith
        have hx_ge_4096 : (4096 : ℝ) ≤ x := by nlinarith
        have hexp1 : δ⁻¹ ≤ Real.exp (x / 16) := by
          rw [← Real.exp_log (inv_pos.mpr hδpos)]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hexp2 : 4 * x ≤ Real.exp (x / 16) := by
          have h1 : x / 32 ≤ Real.exp (x / 32) := by linarith [Real.add_one_le_exp (x / 32)]
          have hsq : (x / 32) ^ 2 ≤ Real.exp (x / 16) := by
            have h2 : Real.exp (x / 16) = (Real.exp (x / 32)) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [h2]
            exact pow_le_pow_left₀ (by linarith) h1 2
          nlinarith
        have hexp_prod : 4 * (F₂.card : ℝ) ≤ Real.exp (x / 8) := by
          have hsplit : Real.exp (x / 8) = Real.exp (x / 16) * Real.exp (x / 16) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          have hmul : (4 * x) * δ⁻¹ ≤ Real.exp (x / 16) * Real.exp (x / 16) :=
            mul_le_mul hexp2 hexp1 (by positivity) (by positivity)
          have hsimp : (4 * x) * δ⁻¹ = 4 * (F₂.card : ℝ) := by
            dsimp [x]
            field_simp [hδpos.ne']
          linarith
        have hF3_le : (F₃.card : ℝ) ≤ (F₂.card : ℝ) := Nat.cast_le.mpr h32
        have hF2_ge1 : (1 : ℝ) ≤ (F₂.card : ℝ) := by exact_mod_cast hF2_pos
        have hcoef_lt : 1 + (F₂.card : ℝ) + (F₃.card : ℝ) < Real.exp (x / 8) := by linarith
        rw [show -(δ * (F₂.card : ℝ)) / 8 = -(x / 8) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (div_lt_one (Real.exp_pos _)).mpr hcoef_lt
      have hex_good : ∃ T ∈ F₁.powerset, T ∉ badAll := by
        by_contra hnone
        push Not at hnone
        have hsub : F₁.powerset ⊆ badAll := fun T hT ↦ hnone T hT
        have h1 : ∑ T ∈ F₁.powerset, bernWeight F₁ p T ≤ ∑ T ∈ badAll, bernWeight F₁ p T :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦ bernWeight_nonneg hp0 hp1 T
        rw [sum_bernWeight_eq_one] at h1
        linarith
      rcases hex_good with ⟨T, hTp, hTgood⟩
      have hT_sub : T ⊆ F₁ := Finset.mem_powerset.mp hTp
      have hT_notTop : T ∉ badTop := fun h ↦
        hTgood (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hT_card_le : T.card ≤ 2 * F₂.card := by
        have hnotgt : ¬ (2 * (p * (F₁.card : ℝ)) < (T.card : ℝ)) := fun h ↦
          hT_notTop (Finset.mem_filter.mpr ⟨hTp, h⟩)
        rw [hpF1] at hnotgt
        have hle : (T.card : ℝ) ≤ 2 * (F₂.card : ℝ) := le_of_not_gt hnotgt
        exact_mod_cast hle
      have hT_A2 : ∀ v ∈ F₂, (δ / 2) * (F₂.card : ℝ) ≤ ((T ∩ A₂ v).card : ℝ) := by
        intro v hv
        by_contra hlt
        push Not at hlt
        apply hTgood
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hTp, hlt⟩⟩
      have hT_A3 : ∀ v ∈ F₃, (δ / 2) * (F₂.card : ℝ) ≤ ((T ∩ A₃ v).card : ℝ) := by
        intro v hv
        by_contra hlt
        push Not at hlt
        apply hTgood
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hTp, hlt⟩⟩
      have hex_F1' : ∃ F₁' : Finset V, T ⊆ F₁' ∧ F₁' ⊆ F₁ ∧
          F₂.card ≤ F₁'.card ∧ F₁'.card ≤ 2 * F₂.card := by
        by_cases hge : F₂.card ≤ T.card
        · exact ⟨T, le_rfl, hT_sub, hge, hT_card_le⟩
        · have hneed : F₂.card - T.card ≤ (F₁ \ T).card := by
            rw [Finset.card_sdiff_of_subset hT_sub]
            omega
          obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
          have hdisjTE : Disjoint T E :=
            Finset.disjoint_sdiff.mono_right hEsub
          refine ⟨T ∪ E, Finset.subset_union_left,
            Finset.union_subset hT_sub (hEsub.trans Finset.sdiff_subset), ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjTE, hEcard]; omega
          · rw [Finset.card_union_of_disjoint hdisjTE, hEcard]; omega
      rcases hex_F1' with ⟨F₁', hTF1', hF1'sub, hF2_le_F1', hF1'_le_2F2⟩
      let F' : Finset V := F₁' ∪ F₂ ∪ F₃ ∪ G
      have hF'sub : F' ⊆ F := by
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) hGF
        · intro x hx; have : x ∈ F \ G := by rw [← hpart]; simp [hF1'sub hx]
          exact (Finset.mem_sdiff.mp this).1
        · intro x hx; have : x ∈ F \ G := by rw [← hpart]; simp [hx]
          exact (Finset.mem_sdiff.mp this).1
        · intro x hx; have : x ∈ F \ G := by rw [← hpart]; simp [hx]
          exact (Finset.mem_sdiff.mp this).1
      have hdisj_parts_G : Disjoint (F₁' ∪ F₂ ∪ F₃) G := by
        rw [Finset.disjoint_left]
        intro x hx hxG
        have hxF1 : x ∈ F₁ ∪ F₂ ∪ F₃ := by
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with (h | h) | h
          · exact Or.inl (Or.inl (hF1'sub h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        rw [hpart] at hxF1
        exact (Finset.mem_sdiff.mp hxF1).2 hxG
      have hF'_part : F₁' ∪ F₂ ∪ F₃ = F' \ G := by
        dsimp [F']
        rw [Finset.union_sdiff_cancel_right hdisj_parts_G]
      have hEK' : IsPartialLinearEKWith (K := K) r (δ / 4) F' F₁' F₂ F₃ G := by
        refine ⟨by linarith, by linarith,
          fun v hv ↦ hFne v (hF'sub hv),
          fun u hu v hv hne ↦ hFli u (hF'sub hu) v (hF'sub hv) hne,
          Finset.subset_union_right, hGr, hF'_part,
          hdisj12.mono_left hF1'sub, hdisj13.mono_left hF1'sub, hdisj23,
          h32, hF2_le_F1', ?_, ?_, ?_⟩
        · intro v hv
          have h1 := hF1cond v (hF1'sub hv)
          have h0 : (0 : ℝ) ≤ (F₂.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · intro v hv
          have h1 := hT_A2 v hv
          have hsub : T ∩ A₂ v ⊆
              F₁'.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V) := by
            intro u hu
            rcases Finset.mem_inter.mp hu with ⟨huT, huA⟩
            exact Finset.mem_filter.mpr ⟨hTF1' huT, (Finset.mem_filter.mp huA).2⟩
          have h2 : ((T ∩ A₂ v).card : ℝ) ≤
              ((F₁'.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card :
                ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          have h3 : (F₁'.card : ℝ) ≤ 2 * (F₂.card : ℝ) := by exact_mod_cast hF1'_le_2F2
          have hfin : δ / 4 * (F₁'.card : ℝ) ≤
              ((F₁'.filter fun u ↦ ∃ w ∈ F₃ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card :
                ℝ) := by nlinarith
          exact hfin.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
            (congrArg Finset.card (by ext x; simp))))
        · intro v hv
          have h1 := hT_A3 v hv
          have hsub : T ∩ A₃ v ⊆
              F₁'.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V) := by
            intro u hu
            rcases Finset.mem_inter.mp hu with ⟨huT, huA⟩
            exact Finset.mem_filter.mpr ⟨hTF1' huT, (Finset.mem_filter.mp huA).2⟩
          have h2 : ((T ∩ A₃ v).card : ℝ) ≤
              ((F₁'.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card :
                ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          have h3 : (F₁'.card : ℝ) ≤ 2 * (F₂.card : ℝ) := by exact_mod_cast hF1'_le_2F2
          have hfin : δ / 4 * (F₁'.card : ℝ) ≤
              ((F₁'.filter fun u ↦ ∃ w ∈ F₂ ∪ G, w ∈ Submodule.span K ({v, u} : Set V)).card :
                ℝ) := by nlinarith
          exact hfin.trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
            (congrArg Finset.card (by ext x; simp))))
      obtain ⟨hF0_sub_F', hF0_span_F', hSG⟩ := partialLinearEK_balanced_to_robustSG hEK' hF1'_le_2F2
      have hF'_span_F : Submodule.span K (F' : Set V) = Submodule.span K (F : Set V) := by
        have hF'_coe :
            (F' : Set V) = (F₁' : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V) := by
          ext x; simp [F', or_assoc]
        rw [hF'_coe]
        exact partialLinearEK_span_eq_of_subset
          ⟨hδpos, hδle1, hFne, hFli, hGF, hGr, hpart, hdisj12, hdisj13, hdisj23,
            h32, h21, hF1cond, hF2cond, hF3cond⟩ hF₂ne hF1'sub
      have hdiv : δ / 4 / 4 = δ / 16 := by ring
      rw [hdiv] at hSG
      exact ⟨_, hF0_sub_F'.trans hF'sub, hF0_span_F'.trans hF'_span_F, hSG⟩

end PartialLinearEKReduction

end CslibFrontier.Foundations.LinearAlgebra

end
