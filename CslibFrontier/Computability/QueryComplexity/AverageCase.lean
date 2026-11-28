module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Average-Case and Aborting Randomized Query Complexity

This module defines finite-support simplex combinators (`simplexBind`, `uniformSimplex`,
`mixSimplex`, `simplexProd`, `simplexIid`, `simplexPiFintype`), average-case randomized query
complexity (`avgRandQueryComplexity`), plurality error amplification for randomized decision trees
(`amplifyTree`), and randomized/distributional query complexity with aborting algorithms
(`abortRandComplexity`, `abortDistComplexity`).

## Main definitions

* `avgRandQueryComplexity`: infimum of worst-case expected query cost over randomized decision
  trees achieving bounded pointwise error.
* `amplifyTree`: independent repetition with plurality decoding for randomized decision trees.
* `abortRandComplexity`, `abortDistComplexity`: worst-case depth of randomized and distributional
  decision trees that may output `none` (abort) with bounded probability.

## Main results

* `randomizedComplexity_amplify_le`, `avgRandQueryComplexity_amplify_le`: exponential error
  reduction by plurality amplification.
* `randomizedComplexity_le_mul_log`: logarithmic amplification bound from constant error `1 / 3`
  to arbitrary error `ε`.
-/

public section
namespace CslibFrontier.Computability.QueryComplexity

open Cslib Convexity Finset
open scoped NNReal BigOperators

/-! ### Monadic, mixture, and product operations on `StdSimplex` -/

section SimplexOps

variable {α β γ : Type*}

/-- Monadic bind on finitely supported real probability distributions. -/
noncomputable def simplexBind (μ : StdSimplex ℝ α) (f : α → StdSimplex ℝ β) :
    StdSimplex ℝ β :=
  (μ.map f).join

/-- Weights of `simplexBind` expand as a finite weighted sum of inner weights. -/
theorem weights_simplexBind (μ : StdSimplex ℝ α) (f : α → StdSimplex ℝ β) :
    (simplexBind μ f).weights = μ.weights.sum fun a w => w • (f a).weights := by
  dsimp only [simplexBind, StdSimplex.join]
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun d => zero_smul ℝ d.weights)
      (fun d r₁ r₂ => add_smul r₁ r₂ d.weights)]

/-- Expectation of a real-valued function under `simplexBind`. -/
theorem sum_simplexBind (μ : StdSimplex ℝ α) (f : α → StdSimplex ℝ β) (g : β → ℝ) :
    ((simplexBind μ f).weights.sum fun b w => w * g b) =
      μ.weights.sum fun a w => w * ((f a).weights.sum fun b u => u * g b) := by
  rw [weights_simplexBind]
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Support characterization for `simplexBind`. -/
theorem mem_support_simplexBind_iff {μ : StdSimplex ℝ α} {f : α → StdSimplex ℝ β} {b : β} :
    b ∈ (simplexBind μ f).weights.support ↔
      ∃ a ∈ μ.weights.support, b ∈ (f a).weights.support := by
  classical
  rw [weights_simplexBind, Finsupp.mem_support_iff, Finsupp.sum_apply, Finsupp.sum]
  have hnn : ∀ a ∈ μ.weights.support, 0 ≤ (μ.weights a • (f a).weights) b := fun a _ =>
    mul_nonneg (μ.weights_nonneg a) ((f a).weights_nonneg b)
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hnn]
  push Not
  refine exists_congr fun a => and_congr_right fun ha => ?_
  have hwa : μ.weights a ≠ 0 := Finsupp.mem_support_iff.mp ha
  simp [Finsupp.smul_apply, smul_eq_mul, hwa, Finsupp.mem_support_iff]

/-- Expectation of a real-valued function under `StdSimplex.map`. -/
theorem sum_simplexMap (μ : StdSimplex ℝ α) (f : α → β) (g : β → ℝ) :
    ((μ.map f).weights.sum fun b w => w * g b) =
      μ.weights.sum fun a w => w * g (f a) := by
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]

/-- Uniform finitely supported distribution on a finite nonempty type. -/
noncomputable def uniformSimplex (γ : Type*) [Fintype γ] [Nonempty γ] :
    StdSimplex ℝ γ where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card γ : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Finset.card_univ, Fintype.card_ne_zero]

/-- Pointwise weights of `uniformSimplex`. -/
theorem weights_uniformSimplex {γ : Type*} [Fintype γ] [Nonempty γ] (x : γ) :
    (uniformSimplex γ).weights x = (Fintype.card γ : ℝ)⁻¹ := by
  simp [uniformSimplex]

/-- Convex combination of two distributions in `StdSimplex`. -/
noncomputable def mixSimplex {γ : Type*} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (p q : StdSimplex ℝ γ) : StdSimplex ℝ γ :=
  (StdSimplex.duple p q hs ht hst).join

/-- Pointwise weights of `mixSimplex`. -/
theorem weights_mixSimplex {γ : Type*} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (p q : StdSimplex ℝ γ) (x : γ) :
    (mixSimplex s t hs ht hst p q).weights x = s * p.weights x + t * q.weights x := by
  classical
  have hw : (mixSimplex s t hs ht hst p q).weights = s • p.weights + t • q.weights := by
    change (Finsupp.single p s + Finsupp.single q t).sum (fun d r => r • d.weights) = _
    rw [Finsupp.sum_add_index' (fun d => zero_smul ℝ d.weights)
        (fun d r₁ r₂ => add_smul r₁ r₂ d.weights),
      Finsupp.sum_single_index (zero_smul ℝ p.weights),
      Finsupp.sum_single_index (zero_smul ℝ q.weights)]
  simp [hw, smul_eq_mul]

/-- Expectation under `mixSimplex`. -/
theorem sum_mixSimplex {γ : Type*} (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q : StdSimplex ℝ γ) (g : γ → ℝ) :
    ((mixSimplex s t hs ht hst p q).weights.sum fun x w => w * g x) =
      s * (p.weights.sum fun x w => w * g x) + t * (q.weights.sum fun x w => w * g x) := by
  classical
  rw [Finsupp.sum_of_support_subset _ (s := p.weights.support ∪ q.weights.support)
    (fun x hx => by
      rw [Finsupp.mem_support_iff, weights_mixSimplex] at hx
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra hnot
      push Not at hnot
      exact hx (by simp [hnot.1, hnot.2])) _ (fun _ _ => zero_mul _)]
  simp_rw [weights_mixSimplex, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (∑ x ∈ p.weights.support ∪ q.weights.support, p.weights x * g x) =
      p.weights.sum fun x w => w * g x :=
    (Finsupp.sum_of_support_subset p.weights Finset.subset_union_left (fun x w => w * g x)
      (fun _ _ => zero_mul _)).symm
  have hq : (∑ x ∈ p.weights.support ∪ q.weights.support, q.weights x * g x) =
      q.weights.sum fun x w => w * g x :=
    (Finsupp.sum_of_support_subset q.weights Finset.subset_union_right (fun x w => w * g x)
      (fun _ _ => zero_mul _)).symm
  rw [hp, hq]

/-- Uniform distribution over a nonempty `Finset` in `StdSimplex`. -/
noncomputable def uniformFinsetSimplex {γ : Type*} (s : Finset γ) (hs : s.Nonempty) :
    StdSimplex ℝ γ := by
  classical
  exact
    { weights :=
        let w : γ → ℝ := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
        Finsupp.onFinset s w (fun a ha => by
          by_contra hnot
          exact ha (by simp [w, hnot]))
      nonneg := fun a => by
        simp only [Finsupp.onFinset_apply]
        split_ifs <;> positivity
      total := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ => rfl)]
        have hsum : ∑ a ∈ s, (if a ∈ s then (s.card : ℝ)⁻¹ else 0) = 1 := by
          rw [Finset.sum_congr rfl (g := fun _ => (s.card : ℝ)⁻¹) fun a ha => by simp [ha],
            Finset.sum_const, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs))]
        simpa [Finsupp.onFinset_apply] using hsum }

/-- Expectation under `uniformFinsetSimplex`. -/
theorem sum_uniformFinsetSimplex {γ : Type*} (s : Finset γ) (hs : s.Nonempty) (g : γ → ℝ) :
    ((uniformFinsetSimplex s hs).weights.sum fun a w => w * g a) =
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, g a := by
  classical
  rw [uniformFinsetSimplex]
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ => zero_mul _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => by simp [ha]

/-- Support of `uniformFinsetSimplex` equals `s`. -/
theorem support_uniformFinsetSimplex {γ : Type*} (s : Finset γ) (hs : s.Nonempty) :
    (uniformFinsetSimplex s hs).weights.support = s := by
  classical
  ext a
  simp only [uniformFinsetSimplex, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
  by_cases ha : a ∈ s
  · simp [ha, Finset.card_ne_zero.mpr hs]
  · simp [ha]

/-- Product of two finitely supported real probability distributions. -/
noncomputable def simplexProd (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) :
    StdSimplex ℝ (α × β) :=
  simplexBind μ fun a => ν.map (a, ·)

/-- Expectation under `simplexProd`. -/
theorem sum_simplexProd (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β) (g : α × β → ℝ) :
    ((simplexProd μ ν).weights.sum fun p w => w * g p) =
      μ.weights.sum fun a w => w * (ν.weights.sum fun b u => u * g (a, b)) := by
  rw [simplexProd, sum_simplexBind]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [sum_simplexMap]

/-- Support characterization for `simplexProd`. -/
theorem mem_support_simplexProd_iff {μ : StdSimplex ℝ α} {ν : StdSimplex ℝ β} {p : α × β} :
    p ∈ (simplexProd μ ν).weights.support ↔
      p.1 ∈ μ.weights.support ∧ p.2 ∈ ν.weights.support := by
  rw [simplexProd, mem_support_simplexBind_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨b, hb, heq⟩ := StdSimplex.exists_of_mem_support_map hp
    cases heq
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨p.1, ha, ?_⟩
    rcases p with ⟨a, b⟩
    have hinj : Function.Injective (fun x : β => (a, x)) := fun _ _ h => (Prod.mk.inj h).2
    rw [StdSimplex.weights_map, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply_of_injective hinj]
    exact Finsupp.mem_support_iff.mp hb

/-- Finite i.i.d. product of `k` independent draws from `μ`. -/
noncomputable def simplexIid (μ : StdSimplex ℝ α) : (k : ℕ) → StdSimplex ℝ (Fin k → α)
  | 0 => StdSimplex.single Fin.elim0
  | k + 1 => (simplexProd μ (simplexIid μ k)).map fun p => Fin.cons p.1 p.2

/-- Zero-length `simplexIid` is the point mass on `Fin.elim0`. -/
theorem simplexIid_zero (μ : StdSimplex ℝ α) :
    simplexIid μ 0 = StdSimplex.single Fin.elim0 := by
  rw [simplexIid]

/-- Recursive expansion of `simplexIid` on `k + 1`. -/
theorem simplexIid_succ (μ : StdSimplex ℝ α) (k : ℕ) :
    simplexIid μ (k + 1) = (simplexProd μ (simplexIid μ k)).map fun p => Fin.cons p.1 p.2 := by
  rw [simplexIid]

/-- Support characterization for `simplexIid`. -/
theorem mem_support_simplexIid_iff {μ : StdSimplex ℝ α} :
    ∀ {k : ℕ} {v : Fin k → α},
      v ∈ (simplexIid μ k).weights.support ↔ ∀ i, v i ∈ μ.weights.support
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    simp [simplexIid]
  | k + 1, v => by
    simp only [simplexIid]
    constructor
    · intro hv
      obtain ⟨⟨a, w⟩, hp, rfl⟩ := StdSimplex.exists_of_mem_support_map hv
      obtain ⟨ha, hw⟩ := mem_support_simplexProd_iff.mp hp
      have hrec := (mem_support_simplexIid_iff (μ := μ)).mp hw
      intro i
      induction i using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa using hrec j
    · intro hv
      have h0 : v 0 ∈ μ.weights.support := hv 0
      have htail : Fin.tail v ∈ (simplexIid μ k).weights.support :=
        (mem_support_simplexIid_iff (μ := μ)).mpr fun j => hv j.succ
      have hprod : (v 0, Fin.tail v) ∈ (simplexProd μ (simplexIid μ k)).weights.support :=
        mem_support_simplexProd_iff.mpr ⟨h0, htail⟩
      let g : α × (Fin k → α) → (Fin (k + 1) → α) := fun p => Fin.cons p.1 p.2
      have hinj : Function.Injective g := by
        intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ h
        have h1 : a₁ = a₂ := by simpa [g] using congrFun h 0
        have h2 : w₁ = w₂ := funext fun j => by simpa [g] using congrFun h j.succ
        exact Prod.ext h1 h2
      have hcons : g (v 0, Fin.tail v) = v := Fin.cons_self_tail v
      rw [← hcons, StdSimplex.weights_map, Finsupp.mem_support_iff]
      change Finsupp.mapDomain g (simplexProd μ (simplexIid μ k)).weights (g (v 0, Fin.tail v)) ≠ 0
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      exact Finsupp.mem_support_iff.mp hprod

/-- Convert a finitely supported `StdSimplex ℝ α` into a `PMF α`. -/
noncomputable def simplexToPMF (μ : StdSimplex ℝ α) : PMF α :=
  (PMF.ofFintype (fun a : μ.weights.support => ENNReal.ofReal (μ.weights a.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => μ.weights_nonneg a.1)]
    have hsum : (∑ a : μ.weights.support, μ.weights a.1) = 1 := by
      rw [Finset.sum_coe_sort μ.weights.support (fun a => μ.weights a)]
      exact μ.total
    rw [hsum, ENNReal.ofReal_one])).map Subtype.val

/-- Pointwise evaluation of `simplexToPMF`. -/
theorem simplexToPMF_apply (μ : StdSimplex ℝ α) (a : α) :
    simplexToPMF μ a = ENNReal.ofReal (μ.weights a) := by
  classical
  rw [simplexToPMF, PMF.map_apply]
  by_cases ha : a ∈ μ.weights.support
  · rw [tsum_eq_single ⟨a, ha⟩]
    · simp
    · rintro ⟨b, hb⟩ hne
      have : a ≠ b := fun h => hne (Subtype.ext h.symm)
      simp [this]
  · have hzero : μ.weights a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [hzero, ENNReal.ofReal_zero]
    have hterm : ∀ b : μ.weights.support,
        (if a = b.1 then ENNReal.ofReal (μ.weights b.1) else 0) = 0 := fun ⟨b, hb⟩ => by
      have : a ≠ b := fun h => ha (h ▸ hb)
      simp [this]
    simp [hterm]

/-- `simplexToPMF` commutes with `StdSimplex.map`. -/
theorem simplexToPMF_map (μ : StdSimplex ℝ α) (f : α → β) :
    simplexToPMF (μ.map f) = (simplexToPMF μ).map f := by
  classical
  ext b
  rw [simplexToPMF_apply, StdSimplex.weights_map, Finsupp.mapDomain_apply, PMF.map_apply]
  simp_rw [simplexToPMF_apply]
  rw [tsum_eq_sum (s := μ.weights.support) fun a ha => by
    have h0 : μ.weights a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [h0]]
  rw [Finsupp.sum, ENNReal.ofReal_sum_of_nonneg (fun a _ => by
    by_cases h : f a = b
    · simp [h, μ.weights_nonneg a]
    · simp [h])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h]

/-- `simplexToPMF` commutes with `simplexBind`. -/
theorem simplexToPMF_bind (μ : StdSimplex ℝ α) (f : α → StdSimplex ℝ β) :
    simplexToPMF (simplexBind μ f) = (simplexToPMF μ).bind fun a => simplexToPMF (f a) := by
  classical
  ext b
  rw [simplexToPMF_apply, weights_simplexBind, Finsupp.sum_apply, PMF.bind_apply]
  simp_rw [simplexToPMF_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := μ.weights.support) fun a ha => by
    have h0 : μ.weights a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [h0]]
  rw [Finsupp.sum, ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    mul_nonneg (μ.weights_nonneg a) ((f a).weights_nonneg b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (μ.weights_nonneg a)]

/-- `simplexToPMF` commutes with `simplexIid`. -/
theorem simplexToPMF_iid (μ : StdSimplex ℝ α) :
    ∀ k : ℕ, simplexToPMF (simplexIid μ k) = Probability.PMF.iid (simplexToPMF μ) k
  | 0 => by
    ext v
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    simp [simplexIid, simplexToPMF_apply, Probability.PMF.iid]
  | k + 1 => by
    classical
    rw [simplexIid, simplexToPMF_map, simplexProd, simplexToPMF_bind]
    simp_rw [simplexToPMF_map, simplexToPMF_iid μ k]
    ext v
    rw [Probability.PMF.iid_apply, PMF.map_apply]
    simp_rw [PMF.bind_apply]
    have hcons : ∀ p : α × (Fin k → α), (v = Fin.cons p.1 p.2) ↔ p = (v 0, Fin.tail v) := by
      intro ⟨a, w⟩
      constructor
      · intro h
        exact Prod.ext (by simpa using congrFun h.symm 0)
          (funext fun j => by simpa [Fin.tail] using congrFun h.symm j.succ)
      · rintro ⟨rfl, rfl⟩
        exact (Fin.cons_self_tail v).symm
    rw [tsum_eq_single (v 0, Fin.tail v)]
    · split_ifs with heq
      · rw [tsum_eq_single (v 0)]
        · rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
          · simp [Probability.PMF.iid_apply, Fin.prod_univ_succ, Fin.tail]
          · intro w hw
            have hne : (v 0, Fin.tail v) ≠ (v 0, w) := fun h => hw (Prod.mk.inj h).2.symm
            simp only [hne, ↓reduceIte]
        · intro a ha
          have h0 : ((Probability.PMF.iid (simplexToPMF μ) k).map (a, ·))
              (v 0, Fin.tail v) = 0 := by
            rw [PMF.map_apply]
            simp [ha.symm]
          simp [h0]
      · exact absurd (Fin.cons_self_tail v).symm heq
    · intro p hp
      have hne : v ≠ Fin.cons p.1 p.2 := fun h => hp ((hcons p).mp h)
      simp only [hne, ↓reduceIte]

/-- Outer-measure probability of a predicate under `simplexToPMF` equals the `StdSimplex` weighted
sum of its indicator. -/
theorem simplexToPMF_toOuterMeasure_toReal (μ : StdSimplex ℝ α) (P : α → Prop) [DecidablePred P] :
    ((simplexToPMF μ).toOuterMeasure {a | P a}).toReal =
      μ.weights.sum fun a w => w * if P a then 1 else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have htsum : (∑' a, ({a | P a} : Set α).indicator (simplexToPMF μ) a) =
      ENNReal.ofReal (μ.weights.sum fun a w => w * if P a then 1 else 0) := by
    rw [tsum_eq_sum (s := μ.weights.support) fun a ha => by
      have h0 : μ.weights a = 0 := Finsupp.notMem_support_iff.mp ha
      simp [Set.indicator, simplexToPMF_apply, h0]]
    rw [Finsupp.sum, ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg (μ.weights_nonneg a) (by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [Set.indicator, simplexToPMF_apply, h]
  rw [htsum, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (μ.weights_nonneg a) (by split_ifs <;> norm_num)

/-- Sum of `k` i.i.d. coordinate expectations under `simplexIid` equals `k` times
one expectation. -/
theorem sum_simplexIid_sum (μ : StdSimplex ℝ α) (g : α → ℝ) :
    ∀ k : ℕ,
      ((simplexIid μ k).weights.sum fun v w => w * ∑ i : Fin k, g (v i)) =
        (k : ℝ) * (μ.weights.sum fun a w => w * g a)
  | 0 => by simp [simplexIid]
  | k + 1 => by
    rw [simplexIid, sum_simplexMap, sum_simplexProd]
    have hsplit : ∀ a : α, ∀ v : Fin k → α,
        (∑ i : Fin (k + 1), g ((Fin.cons a v : Fin (k + 1) → α) i)) =
          g a + ∑ j : Fin k, g (v j) := fun a v => by
      rw [Fin.sum_univ_succ]
      rfl
    simp_rw [hsplit, mul_add]
    have hinner : ∀ a : α,
        ((simplexIid μ k).weights.sum fun v u => u * g a + u * ∑ j : Fin k, g (v j)) =
          g a + (k : ℝ) * (μ.weights.sum fun x w => w * g x) := fun a => by
      rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ x ∈ (simplexIid μ k).weights.support, (simplexIid μ k).weights x = 1 from
          (simplexIid μ k).total, one_mul]
      congr 1
      exact sum_simplexIid_sum μ g k
    simp_rw [hinner, mul_add]
    rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∑ x ∈ μ.weights.support, μ.weights x = 1 from μ.total, one_mul]
    simp only [Finsupp.sum]
    push_cast
    ring

/-- Independent product of a `Fin k`-indexed family of distributions. -/
noncomputable def simplexPiFin : {k : ℕ} → (Fin k → StdSimplex ℝ α) → StdSimplex ℝ (Fin k → α)
  | 0, _ => StdSimplex.single Fin.elim0
  | _ + 1, μs => (simplexProd (μs 0) (simplexPiFin (Fin.tail μs))).map fun p => Fin.cons p.1 p.2

/-- Support characterization for `simplexPiFin`. -/
theorem mem_support_simplexPiFin_iff :
    ∀ {k : ℕ} {μs : Fin k → StdSimplex ℝ α} {v : Fin k → α},
      v ∈ (simplexPiFin μs).weights.support ↔ ∀ i, v i ∈ (μs i).weights.support
  | 0, _, v => by
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    simp [simplexPiFin]
  | k + 1, μs, v => by
    simp only [simplexPiFin]
    constructor
    · intro hv
      obtain ⟨⟨a, w⟩, hp, rfl⟩ := StdSimplex.exists_of_mem_support_map hv
      obtain ⟨ha, hw⟩ := mem_support_simplexProd_iff.mp hp
      have hrec := (mem_support_simplexPiFin_iff (μs := Fin.tail μs)).mp hw
      intro i
      induction i using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa [Fin.tail] using hrec j
    · intro hv
      have hprod : (v 0, Fin.tail v) ∈
          (simplexProd (μs 0) (simplexPiFin (Fin.tail μs))).weights.support :=
        mem_support_simplexProd_iff.mpr
          ⟨hv 0, (mem_support_simplexPiFin_iff (μs := Fin.tail μs)).mpr fun j => hv j.succ⟩
      let g : α × (Fin k → α) → (Fin (k + 1) → α) := fun p => Fin.cons p.1 p.2
      have hinj : Function.Injective g := by
        intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ h
        exact Prod.ext (by simpa [g] using congrFun h 0)
          (funext fun j => by simpa [g] using congrFun h j.succ)
      have hcons : g (v 0, Fin.tail v) = v := Fin.cons_self_tail v
      rw [← hcons, StdSimplex.weights_map, Finsupp.mem_support_iff]
      change Finsupp.mapDomain g (simplexProd (μs 0) (simplexPiFin (Fin.tail μs))).weights
        (g (v 0, Fin.tail v)) ≠ 0
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      exact Finsupp.mem_support_iff.mp hprod

/-- Independent product of a `Fintype`-indexed family of distributions. -/
noncomputable def simplexPiFintype {α' γ : Type*} [Fintype α']
    (μs : α' → StdSimplex ℝ γ) : StdSimplex ℝ (α' → γ) :=
  let e := Fintype.equivFin α'
  (simplexPiFin fun i => μs (e.symm i)).map fun f a => f (e a)

/-- Support characterization for `simplexPiFintype`. -/
theorem mem_support_simplexPiFintype_iff {α' γ : Type*} [Fintype α']
    {μs : α' → StdSimplex ℝ γ} {f : α' → γ} :
    f ∈ (simplexPiFintype μs).weights.support ↔ ∀ a, f a ∈ (μs a).weights.support := by
  let e := Fintype.equivFin α'
  constructor
  · intro hf a
    obtain ⟨g, hg, rfl⟩ := StdSimplex.exists_of_mem_support_map hf
    have h := (mem_support_simplexPiFin_iff (μs := fun i => μs (e.symm i))).mp hg (e a)
    simpa using h
  · intro hf
    let g : Fin (Fintype.card α') → γ := fun i => f (e.symm i)
    have hg : g ∈ (simplexPiFin fun i => μs (e.symm i)).weights.support :=
      (mem_support_simplexPiFin_iff (μs := fun i => μs (e.symm i))).mpr fun i => hf (e.symm i)
    have hinj : Function.Injective (fun (h : Fin (Fintype.card α') → γ) (a : α') => h (e a)) := by
      intro h₁ h₂ heq
      funext i
      simpa using congrFun heq (e.symm i)
    have hfg : (fun a => g (e a)) = f := by funext a; simp [g]
    rw [simplexPiFintype, ← hfg, StdSimplex.weights_map, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply_of_injective hinj]
    exact Finsupp.mem_support_iff.mp hg

/-- Marginal expectation of a function of one coordinate under `simplexPiFintype`. -/
theorem sum_simplexPiFintype_eval {α' γ : Type*} [Fintype α']
    (μs : α' → StdSimplex ℝ γ) (a₀ : α') (h : γ → ℝ) :
    ((simplexPiFintype μs).weights.sum fun f w => w * h (f a₀)) =
      (μs a₀).weights.sum fun c w => w * h c := by
  let e := Fintype.equivFin α'
  rw [simplexPiFintype, sum_simplexMap]
  have hmarg : ∀ {k : ℕ} (νs : Fin k → StdSimplex ℝ γ) (i₀ : Fin k),
      ((simplexPiFin νs).weights.sum fun g w => w * h (g i₀)) =
        (νs i₀).weights.sum fun c w => w * h c := by
    intro k
    induction k with
    | zero => intro _ i₀; exact i₀.elim0
    | succ k ih =>
      intro νs i₀
      rw [simplexPiFin, sum_simplexMap, sum_simplexProd]
      induction i₀ using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only
        rw [Finsupp.sum, ← Finset.sum_mul,
          show ∑ x ∈ (simplexPiFin (Fin.tail νs)).weights.support,
            (simplexPiFin (Fin.tail νs)).weights x = 1 from (simplexPiFin (Fin.tail νs)).total,
          one_mul]
      | succ j =>
        simp only [Fin.cons_succ]
        have hinner : ∀ c : γ,
            ((simplexPiFin (Fin.tail νs)).weights.sum fun w u => u * h (w j)) =
              (νs j.succ).weights.sum fun d u => u * h d := fun _ => by
          simpa [Fin.tail] using ih (Fin.tail νs) j
        have hsum_eq :
            ((νs 0).weights.sum fun c w =>
              w * ((simplexPiFin (Fin.tail νs)).weights.sum fun u r => r * h (u j))) =
            (νs 0).weights.sum fun _ w =>
              w * ((νs j.succ).weights.sum fun d u => u * h d) :=
          Finset.sum_congr rfl fun c _ => by dsimp only; rw [hinner c]
        rw [hsum_eq, Finsupp.sum, ← Finset.sum_mul,
          show ∑ x ∈ (νs 0).weights.support, (νs 0).weights x = 1 from (νs 0).total, one_mul]
  simpa using hmarg (fun i => μs (e.symm i)) (e a₀)

/-- Union bound on `simplexIid`: probability that some coordinate fails `P i` is at most the sum
of coordinate failure probabilities. -/
theorem errorProb_forall_simplexIid_le (μ : StdSimplex ℝ α) :
    ∀ {k : ℕ} (P : Fin k → α → Prop),
      (simplexIid μ k).errorProb (fun v => ∀ i, P i (v i)) ≤
        ∑ i : Fin k, μ.errorProb (P i)
  | 0, _ => by
    rw [simplexIid, StdSimplex.errorProb_single_of_pos (fun i => i.elim0)]
    simp
  | k + 1, P => by
    classical
    rw [simplexIid, StdSimplex.errorProb_eq_sum, sum_simplexMap, sum_simplexProd]
    have hstep : ∀ a : α, ∀ w : Fin k → α,
        (if ∀ i : Fin (k + 1), P i ((Fin.cons a w : Fin (k + 1) → α) i) then (0 : ℝ) else 1) ≤
          (if P 0 a then 0 else 1) + (if ∀ j : Fin k, P j.succ (w j) then 0 else 1) := by
      intro a w
      by_cases h0 : P 0 a
      · by_cases ht : ∀ j : Fin k, P j.succ (w j)
        · have hall : ∀ i : Fin (k + 1), P i ((Fin.cons a w : Fin (k + 1) → α) i) := by
            intro i; induction i using Fin.cases with
            | zero => simpa using h0
            | succ j => simpa using ht j
          simp [h0, ht, hall]
        · simp [h0, ht]
          split_ifs <;> linarith
      · simp [h0]
        split_ifs <;> linarith
    calc (μ.weights.sum fun a wa => wa * ((simplexIid μ k).weights.sum fun w ww =>
            ww * if ∀ i : Fin (k + 1), P i ((Fin.cons a w : Fin (k + 1) → α) i) then
              (0 : ℝ) else 1))
        ≤ μ.weights.sum fun a wa => wa * ((simplexIid μ k).weights.sum fun w ww =>
            ww * ((if P 0 a then 0 else 1) +
              (if ∀ j : Fin k, P j.succ (w j) then 0 else 1))) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg a)
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hstep a w) ((simplexIid μ k).weights_nonneg w)
      _ = μ.errorProb (P 0) + (simplexIid μ k).errorProb (fun w => ∀ j, P j.succ (w j)) := by
          have hinner : ∀ a : α,
              ((simplexIid μ k).weights.sum fun w ww =>
                ww * ((if P 0 a then (0 : ℝ) else 1) +
                  (if ∀ j : Fin k, P j.succ (w j) then 0 else 1))) =
                (if P 0 a then 0 else 1) +
                  (simplexIid μ k).errorProb (fun w => ∀ j, P j.succ (w j)) := fun a => by
            simp_rw [mul_add]
            rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              show ∑ x ∈ (simplexIid μ k).weights.support, (simplexIid μ k).weights x = 1 from
                (simplexIid μ k).total, one_mul, StdSimplex.errorProb_eq_sum]
            rfl
          simp_rw [hinner, mul_add]
          rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            show ∑ x ∈ μ.weights.support, μ.weights x = 1 from μ.total, one_mul,
            StdSimplex.errorProb_eq_sum]
          rfl
      _ ≤ μ.errorProb (P 0) + ∑ j : Fin k, μ.errorProb (P j.succ) :=
          add_le_add le_rfl (errorProb_forall_simplexIid_le μ (fun j => P j.succ))
      _ = ∑ i : Fin (k + 1), μ.errorProb (P i) :=
          (Fin.sum_univ_succ fun i => StdSimplex.errorProb (P i) μ).symm

end SimplexOps

/-! ### Average-case randomized query complexity `R̄_ε(f)` -/

section AvgRandQueryComplexity

variable {ι β : Type*}

/-- Average-case `ε`-error randomized query complexity `R̄_ε(f)`: the infimum over all finitely
supported randomized decision trees `μ` computing `f` with error at most `ε` of the worst-case
expected query cost `sup_x E[cost(μ, x)]`. -/
noncomputable def avgRandQueryComplexity (ε : ℝ) (f : (ι → Bool) → β) : ℝ :=
  sInf {c : ℝ | ∃ μ : RandomizedDecisionTree ι β, μ.Computes ε f ∧ ∀ x, μ.expectedCost x ≤ c}

variable [Finite ι]

private theorem avgRandQueryComplexity_nonempty {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    {c : ℝ | ∃ μ : RandomizedDecisionTree ι β,
      μ.Computes ε f ∧ ∀ x, μ.expectedCost x ≤ c}.Nonempty := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact ⟨t.depth, StdSimplex.single t, RandomizedDecisionTree.computes_single ht hε,
    fun x => by simpa using t.cost_le_depth x⟩

omit [Finite ι] in
private theorem avgRandQueryComplexity_bddBelow (ε : ℝ) (f : (ι → Bool) → β) :
    BddBelow {c : ℝ | ∃ μ : RandomizedDecisionTree ι β,
      μ.Computes ε f ∧ ∀ x, μ.expectedCost x ≤ c} :=
  ⟨0, fun _ ⟨_, _, hc⟩ => RandomizedDecisionTree.expectedCost_nonneg.trans (hc fun _ => false)⟩

omit [Finite ι] in
/-- Any randomized decision tree computing `f` with error `ε` and expected cost at most `c`
upper-bounds `R̄_ε(f)` by `c`. -/
theorem avgRandQueryComplexity_le {ε c : ℝ} {f : (ι → Bool) → β}
    {μ : RandomizedDecisionTree ι β} (hμ : μ.Computes ε f) (hc : ∀ x, μ.expectedCost x ≤ c) :
    avgRandQueryComplexity ε f ≤ c :=
  csInf_le (avgRandQueryComplexity_bddBelow ε f) ⟨μ, hμ, hc⟩

/-- A lower bound valid for every `ε`-error randomized decision tree lower-bounds `R̄_ε(f)`. -/
theorem le_avgRandQueryComplexity {ε c : ℝ} {f : (ι → Bool) → β} (hε : 0 ≤ ε)
    (hc : ∀ (μ : RandomizedDecisionTree ι β) (d : ℝ),
      μ.Computes ε f → (∀ x, μ.expectedCost x ≤ d) → c ≤ d) :
    c ≤ avgRandQueryComplexity ε f :=
  le_csInf (avgRandQueryComplexity_nonempty hε f) fun _ ⟨μ, hμ, hd⟩ => hc μ _ hμ hd

/-- At zero error, `avgRandQueryComplexity 0 f` equals `QueryComplexity.zeroErrorComplexity`. -/
theorem avgRandQueryComplexity_zero_eq_zeroErrorComplexity (f : (ι → Bool) → β) :
    avgRandQueryComplexity 0 f = QueryComplexity.zeroErrorComplexity f :=
  le_antisymm
    (QueryComplexity.le_zeroErrorComplexity fun _ _ hμ hc => avgRandQueryComplexity_le hμ hc)
    (le_avgRandQueryComplexity le_rfl fun _ _ hμ hc =>
      QueryComplexity.zeroErrorComplexity_le hμ hc)

/-- `R̄_ε(f)` is nonnegative for `ε ≥ 0`. -/
theorem avgRandQueryComplexity_nonneg {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    0 ≤ avgRandQueryComplexity ε f :=
  le_avgRandQueryComplexity hε fun _ _ _ hc =>
    RandomizedDecisionTree.expectedCost_nonneg.trans (hc fun _ => false)

/-- Allowing larger error cannot increase average-case randomized query complexity. -/
theorem avgRandQueryComplexity_antitone {ε ε' : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ ε')
    (f : (ι → Bool) → β) :
    avgRandQueryComplexity ε' f ≤ avgRandQueryComplexity ε f :=
  le_avgRandQueryComplexity hε fun _ _ hμ hc => avgRandQueryComplexity_le (hμ.mono hle) hc

/-- Average-case randomized query complexity never exceeds worst-case randomized query complexity:
`R̄_ε(f) ≤ R_ε(f)`. -/
theorem avgRandQueryComplexity_le_randomizedComplexity (ε : ℝ≥0) (f : (ι → Bool) → β) :
    avgRandQueryComplexity ε f ≤ QueryComplexity.randomizedComplexity ε f := by
  obtain ⟨μ, hμ, hd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  exact avgRandQueryComplexity_le hμ fun x => by
    rw [← hd]
    exact μ.expectedCost_le_depth

omit [Finite ι] in
/-- Average-case complexity is at most the number of coordinates. -/
theorem avgRandQueryComplexity_le_card [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → β) :
    avgRandQueryComplexity ε f ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  exact avgRandQueryComplexity_le (RandomizedDecisionTree.computes_single ht hε) fun x => by
    have h1 : (t.cost x : ℝ) ≤ t.depth := Nat.cast_le.mpr (t.cost_le_depth x)
    have h2 : (t.depth : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hd
    simpa using h1.trans h2

end AvgRandQueryComplexity

/-! ### Decision tree sequencing and plurality amplification -/

section TreeSequencing

variable {ι β γ : Type*}

/-- Sequence a decision tree `t` with a continuation `k` depending on the leaf output of `t`. -/
def treeBind : DecisionTree ι β → (β → DecisionTree ι γ) → DecisionTree ι γ
  | .leaf b, k => k b
  | .node i t₀ t₁, k => .node i (treeBind t₀ k) (treeBind t₁ k)

/-- Evaluation of `treeBind`. -/
@[simp] theorem eval_treeBind (t : DecisionTree ι β) (k : β → DecisionTree ι γ) (x : ι → Bool) :
    (treeBind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => cases h : x i <;> simp [treeBind, h, ih₀, ih₁]

/-- Executed query cost of `treeBind` is the sum of the two stages. -/
@[simp] theorem cost_treeBind (t : DecisionTree ι β) (k : β → DecisionTree ι γ) (x : ι → Bool) :
    (treeBind t k).cost x = t.cost x + (k (t.eval x)).cost x := by
  induction t with
  | leaf b => simp [treeBind]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x i <;> simp [treeBind, h, ih₀, ih₁] <;> omega

/-- Structural depth of `treeBind`. -/
theorem depth_treeBind_le (t : DecisionTree ι β) (k : β → DecisionTree ι γ) {d : ℕ}
    (hk : ∀ b, (k b).depth ≤ d) : (treeBind t k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [treeBind] using hk b
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [treeBind, DecisionTree.depth_node]
    omega

/-- Run a finite family of decision trees `ts : Fin k → DecisionTree ι β` sequentially and combine
their outputs with `g`. -/
def treeRunAll : {k : ℕ} → (Fin k → DecisionTree ι β) → ((Fin k → β) → γ) → DecisionTree ι γ
  | 0, _, g => .leaf (g Fin.elim0)
  | _ + 1, ts, g => treeBind (ts 0) fun b => treeRunAll (Fin.tail ts) fun v => g (Fin.cons b v)

/-- Evaluation of `treeRunAll`. -/
@[simp] theorem eval_treeRunAll {k : ℕ} (ts : Fin k → DecisionTree ι β) (g : (Fin k → β) → γ)
    (x : ι → Bool) : (treeRunAll ts g).eval x = g fun i => (ts i).eval x := by
  induction k generalizing γ with
  | zero =>
    simp only [treeRunAll, DecisionTree.eval_leaf]
    congr 1 with i
    exact i.elim0
  | succ k ih =>
    rw [treeRunAll, eval_treeBind, ih]
    congr 1 with i
    induction i using Fin.cases <;> rfl

/-- Executed query cost of `treeRunAll` is the exact sum of the executed costs. -/
@[simp] theorem cost_treeRunAll {k : ℕ} (ts : Fin k → DecisionTree ι β) (g : (Fin k → β) → γ)
    (x : ι → Bool) : (treeRunAll ts g).cost x = ∑ i : Fin k, (ts i).cost x := by
  induction k generalizing γ with
  | zero => simp [treeRunAll]
  | succ k ih =>
    rw [treeRunAll, cost_treeBind, ih, Fin.sum_univ_succ]
    rfl

/-- Depth of `treeRunAll` is at most the sum of the depths. -/
theorem depth_treeRunAll_le_sum {k : ℕ} (ts : Fin k → DecisionTree ι β) (g : (Fin k → β) → γ) :
    (treeRunAll ts g).depth ≤ ∑ i : Fin k, (ts i).depth := by
  induction k generalizing γ with
  | zero => simp [treeRunAll]
  | succ k ih =>
    rw [treeRunAll, Fin.sum_univ_succ]
    exact depth_treeBind_le (ts 0) _ fun b => ih (Fin.tail ts) _

/-- Depth of `treeRunAll` when every tree has depth at most `d`. -/
theorem depth_treeRunAll_le {k d : ℕ} {ts : Fin k → DecisionTree ι β} {g : (Fin k → β) → γ}
    (hts : ∀ i, (ts i).depth ≤ d) : (treeRunAll ts g).depth ≤ k * d := by
  calc (treeRunAll ts g).depth ≤ ∑ i : Fin k, (ts i).depth := depth_treeRunAll_le_sum ts g
    _ ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hts i
    _ = k * d := by simp

/-- Strict-plurality combiner over any nonempty output type: returns the unique value occurring
strictly more than `k / 2` times if one exists, and `default` otherwise. -/
noncomputable def plurality [Inhabited β] {k : ℕ} (v : Fin k → β) : β := by
  classical
  exact if h : ∃ b : β, k / 2 < (Finset.univ.filter fun i => v i = b).card then
    h.choose
  else
    default

/-- If `plurality v ≠ b`, then at least `k - k / 2` coordinates of `v` differ from `b`. -/
theorem le_card_ne_of_plurality_ne [Inhabited β] [DecidableEq β] {k : ℕ} (v : Fin k → β) (b : β)
    (h : plurality v ≠ b) :
    k - k / 2 ≤ (Finset.univ.filter fun i => v i ≠ b).card := by
  classical
  have hle : (Finset.univ.filter fun i => v i = b).card ≤ k / 2 := by
    by_contra hgt
    push Not at hgt
    apply h
    unfold plurality
    split_ifs with h'
    · have hc := h'.choose_spec
      by_contra hne
      have hdisj : Disjoint (Finset.univ.filter fun i => v i = h'.choose)
          (Finset.univ.filter fun i => v i = b) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
      have hunion := Finset.card_le_univ
        ((Finset.univ.filter fun i => v i = h'.choose) ∪
          (Finset.univ.filter fun i => v i = b))
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hunion
      have hcard_eq : (Finset.univ.filter fun i => v i = h'.choose).card =
          (@Finset.filter _ (fun i => v i = h'.choose) (Classical.decPred _) Finset.univ).card := by
        congr 1; ext i; simp
      omega
    · exfalso
      apply h'
      refine ⟨b, ?_⟩
      convert hgt using 2
      ext i
      simp
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin k => v i = b)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  simp only [← ne_eq] at hpart
  omega

/-- Strict-plurality amplification of a randomized decision tree `μ` by `2 * r` independent runs. -/
noncomputable def amplifyTree [Inhabited β] (μ : RandomizedDecisionTree ι β) (r : ℕ) :
    RandomizedDecisionTree ι β :=
  (simplexIid μ (2 * r)).map fun ts => treeRunAll ts plurality

/-- Depth of `amplifyTree` is at most `2 * r * μ.depth`. -/
theorem depth_amplifyTree_le [Inhabited β] (μ : RandomizedDecisionTree ι β) (r : ℕ) :
    (amplifyTree μ r).depth ≤ 2 * r * μ.depth := by
  refine RandomizedDecisionTree.depth_le_iff.mpr fun t ht => ?_
  obtain ⟨ts, hts, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  have hsupp := (mem_support_simplexIid_iff (μ := μ)).mp hts
  exact depth_treeRunAll_le fun i => RandomizedDecisionTree.depth_le_depth (hsupp i)

/-- Expected query cost of `amplifyTree` is exactly `2 * r` times the expected cost of `μ`. -/
theorem expectedCost_amplifyTree [Inhabited β] (μ : RandomizedDecisionTree ι β) (r : ℕ)
    (x : ι → Bool) :
    (amplifyTree μ r).expectedCost x = (2 * r : ℝ) * μ.expectedCost x := by
  rw [amplifyTree, RandomizedDecisionTree.expectedCost_map]
  simp_rw [cost_treeRunAll, Nat.cast_sum]
  simpa [Nat.cast_mul, RandomizedDecisionTree.expectedCost_eq_sum] using
    sum_simplexIid_sum μ (fun t : DecisionTree ι β => (t.cost x : ℝ)) (2 * r)

/-- Error probability of `amplifyTree` drops to `(4 * ε * (1 - ε)) ^ r` for any `ε ≤ 1 / 2`. -/
theorem errorProb_amplifyTree_le [Inhabited β] {μ : RandomizedDecisionTree ι β}
    {f : (ι → Bool) → β} {ε : ℝ} (hμ : μ.Computes ε f) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (amplifyTree μ r).Computes ((4 * ε * (1 - ε)) ^ r) f := by
  classical
  intro x
  set e : DecisionTree ι β → Bool := fun t => decide (t.eval x ≠ f x)
  have he : (((simplexToPMF μ).map e) true).toReal ≤ ε := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : e ⁻¹' {true} = {t : DecisionTree ι β | t.eval x ≠ f x} := by
      ext t; simp [e]
    rw [hpre, simplexToPMF_toOuterMeasure_toReal]
    have herr := hμ x
    rw [RandomizedDecisionTree.errorProb_eq_sum] at herr
    refine le_trans (le_of_eq ?_) herr
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.eval x = f x <;> simp [h]
  have hiid := Probability.PMF.iid_card_ge_le he hε r
  refine le_trans ?_ hiid
  rw [RandomizedDecisionTree.errorProb_eq_sum, amplifyTree, sum_simplexMap]
  have hpmf : (simplexIid μ (2 * r)).weights.sum
      (fun ts w => w * if (treeRunAll ts plurality).eval x = f x then (0 : ℝ) else 1) =
      ((simplexToPMF (simplexIid μ (2 * r))).toOuterMeasure
        {ts | (treeRunAll ts plurality).eval x ≠ f x}).toReal := by
    rw [simplexToPMF_toOuterMeasure_toReal]
    refine Finset.sum_congr rfl fun ts _ => ?_
    by_cases h : (treeRunAll ts plurality).eval x = f x <;> simp [h]
  rw [hpmf, simplexToPMF_iid, Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply]
  refine Probability.PMF.toOuterMeasure_toReal_mono _ fun ts hts => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_treeRunAll] at hts ⊢
  have hcard := le_card_ne_of_plurality_ne (fun i => (ts i).eval x) (f x) hts
  have hsub : 2 * r - 2 * r / 2 = r := by omega
  rw [hsub] at hcard
  simpa [e] using hcard

/-- Worst-case plurality amplification: for `0 ≤ ε ≤ 1 / 2`,
`R_{(4 ε (1 - ε))^r}(f) ≤ 2 r · R_ε(f)`. -/
theorem randomizedComplexity_amplify_le [Finite ι] [Inhabited β] {ε : ℝ≥0}
    (hε : (ε : ℝ) ≤ 1 / 2) (r : ℕ) (f : (ι → Bool) → β) :
    QueryComplexity.randomizedComplexity ⟨(4 * ε * (1 - ε)) ^ r, by
      have h0 : 0 ≤ (ε : ℝ) := ε.coe_nonneg
      exact pow_nonneg (by nlinarith) r⟩ f ≤
      2 * r * QueryComplexity.randomizedComplexity ε f := by
  obtain ⟨μ, hμ, hd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  have hcomp := errorProb_amplifyTree_le hμ hε r
  exact (QueryComplexity.randomizedComplexity_le_depth hcomp).trans
    ((depth_amplifyTree_le μ r).trans_eq (by rw [hd]))

/-- Average-case plurality amplification: for `0 ≤ ε ≤ 1 / 2`,
`R̄_{(4 ε (1 - ε))^r}(f) ≤ 2 r · R̄_ε(f)`. -/
theorem avgRandQueryComplexity_amplify_le [Finite ι] [Inhabited β] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (r : ℕ) (f : (ι → Bool) → β) :
    avgRandQueryComplexity ((4 * ε * (1 - ε)) ^ r) f ≤
      (2 * r : ℝ) * avgRandQueryComplexity ε f := by
  have hgoal : ∀ c : ℝ,
      (∃ μ : RandomizedDecisionTree ι β, μ.Computes ε f ∧ ∀ x, μ.expectedCost x ≤ c) →
      avgRandQueryComplexity ((4 * ε * (1 - ε)) ^ r) f ≤ (2 * r : ℝ) * c := by
    rintro c ⟨μ, hμ, hc⟩
    refine avgRandQueryComplexity_le (errorProb_amplifyTree_le hμ hε r) fun x => ?_
    rw [expectedCost_amplifyTree]
    exact mul_le_mul_of_nonneg_left (hc x) (by positivity)
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
  · simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul]
    exact avgRandQueryComplexity_le (μ := StdSimplex.single (.leaf default))
      (fun x => RandomizedDecisionTree.errorProb_le_one) (fun x => by simp)
  · have hpos : (0 : ℝ) < 2 * r := by positivity
    rw [← div_le_iff₀' hpos]
    exact le_avgRandQueryComplexity hε0 fun μ c hμ hc =>
      (div_le_iff₀' hpos).mpr (hgoal c ⟨μ, hμ, hc⟩)

/-- Constant-factor average-case error reduction: for `0 ≤ ε ≤ 1 / 3`,
`R̄_{ε / 2880}(f) ≤ 200 · R̄_ε(f)`. -/
theorem avgRandQueryComplexity_div_le [Finite ι] [Inhabited β] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (f : (ι → Bool) → β) :
    avgRandQueryComplexity (ε / 2880) f ≤ 200 * avgRandQueryComplexity ε f := by
  have h100 : (4 * ε * (1 - ε)) ^ 100 ≤ ε / 2880 := by
    by_cases hsmall : ε ≤ 1 / 8
    · have hbase : 4 * ε * (1 - ε) ≤ 4 * ε := by nlinarith
      have h4 : 4 * ε ≤ 1 / 2 := by linarith
      calc (4 * ε * (1 - ε)) ^ 100 ≤ (4 * ε) ^ 100 :=
            pow_le_pow_left₀ (by nlinarith) hbase 100
        _ = (4 * ε) ^ 99 * (4 * ε) := by rw [pow_succ]
        _ ≤ (1 / 2 : ℝ) ^ 99 * (4 * ε) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h4 99) (by linarith)
        _ ≤ ε / 2880 := by norm_num; linarith
    · push Not at hsmall
      have hquad : 4 * ε * (1 - ε) ≤ 8 / 9 := by nlinarith
      calc (4 * ε * (1 - ε)) ^ 100 ≤ (8 / 9 : ℝ) ^ 100 :=
            pow_le_pow_left₀ (by nlinarith) hquad 100
        _ ≤ (1 / 8 : ℝ) / 2880 := by norm_num
        _ ≤ ε / 2880 := by linarith
  have hnn : 0 ≤ (4 * ε * (1 - ε)) ^ 100 := pow_nonneg (by nlinarith) 100
  calc avgRandQueryComplexity (ε / 2880) f
      ≤ avgRandQueryComplexity ((4 * ε * (1 - ε)) ^ 100) f :=
        avgRandQueryComplexity_antitone hnn h100 f
    _ ≤ (2 * (100 : ℕ) : ℝ) * avgRandQueryComplexity ε f :=
        avgRandQueryComplexity_amplify_le hε0 (by linarith) 100 f
    _ = 200 * avgRandQueryComplexity ε f := by norm_num

/-- Standard folklore success amplification (`eqn:separation-ub`):
for `0 < ε ≤ 1 / 3`, `R_ε(f) ≤ 18 · (log₂(1 / ε) + 1) · R_{1/3}(f)`. -/
theorem randomizedComplexity_le_mul_log [Finite ι] [Inhabited β] {ε : ℝ≥0}
    (hε0 : (0 : ℝ) < ε) (hε : (ε : ℝ) ≤ 1 / 3) (f : (ι → Bool) → β) :
    (QueryComplexity.randomizedComplexity ε f : ℝ) ≤
      18 * (Real.logb 2 (1 / (ε : ℝ)) + 1) *
        QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f := by
  let k : ℕ := Nat.ceil (Real.logb 2 (1 / (ε : ℝ)))
  let r : ℕ := 6 * (k + 1)
  have h89 : ((8 / 9 : ℝ) ^ 6) ≤ 1 / 2 := by norm_num
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 / (ε : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hε0]
    linarith
  have hk_ge : Real.logb 2 (1 / (ε : ℝ)) ≤ k := Nat.le_ceil _
  have hk_lt : (k : ℝ) < Real.logb 2 (1 / (ε : ℝ)) + 1 := Nat.ceil_lt_add_one hlog_nonneg
  have hpow : (8 / 9 : ℝ) ^ r ≤ ε := by
    calc (8 / 9 : ℝ) ^ (6 * (k + 1)) = ((8 / 9 : ℝ) ^ 6) ^ (k + 1) := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h89 (k + 1)
      _ ≤ (1 / 2 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      _ = ((2 : ℝ) ^ (k : ℝ))⁻¹ := by rw [one_div, inv_pow, Real.rpow_natCast]
      _ ≤ ((2 : ℝ) ^ Real.logb 2 (1 / (ε : ℝ)))⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
      _ = (1 / (ε : ℝ))⁻¹ := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = ε := by simp
  have h4 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) ^ r = (8 / 9 : ℝ) ^ r := by norm_num
  have hamp := randomizedComplexity_amplify_le (ε := ⟨1 / 3, by norm_num⟩)
    (by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num) r f
  have hanti : QueryComplexity.randomizedComplexity ε f ≤
      QueryComplexity.randomizedComplexity ⟨(4 * (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) ^ r, by
        positivity⟩ f :=
    QueryComplexity.randomizedComplexity_antitone (by
      change (4 * (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) ^ r ≤ ε
      linarith [h4, hpow])
  have hnat : QueryComplexity.randomizedComplexity ε f ≤
      2 * r * QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f :=
    hanti.trans hamp
  have hcast : (QueryComplexity.randomizedComplexity ε f : ℝ) ≤
      (2 * r : ℝ) * QueryComplexity.randomizedComplexity ⟨1 / 3, by norm_num⟩ f := by
    exact_mod_cast hnat
  have hr_le : (2 * r : ℝ) ≤ 18 * (Real.logb 2 (1 / (ε : ℝ)) + 1) := by
    have : (r : ℝ) = 6 * ((k : ℝ) + 1) := by push_cast [r]; ring
    have h1 : (1 : ℝ) ≤ Real.logb 2 (1 / (ε : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      rw [Real.rpow_one, le_div_iff₀ hε0]
      linarith
    linarith
  exact hcast.trans (mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg _))

end TreeSequencing

/-! ### Aborting decision trees (`R_{δ,ε}(f)` and `D^μ_{δ,ε}(f)`) -/

section AbortingTrees

variable {ι β : Type*}

/-- Probability that a randomized aborting decision tree outputs `none` (aborts) on `x`. -/
noncomputable def abortProb (μ : RandomizedDecisionTree ι (Option β)) (x : ι → Bool) : ℝ :=
  StdSimplex.errorProb (fun t : DecisionTree ι (Option β) => t.eval x ≠ none) μ

/-- Probability that a randomized aborting decision tree outputs a non-`none` wrong value on `x`. -/
noncomputable def abortErrProb (μ : RandomizedDecisionTree ι (Option β)) (f : (ι → Bool) → β)
    (x : ι → Bool) : ℝ :=
  StdSimplex.errorProb (fun t : DecisionTree ι (Option β) =>
    t.eval x = none ∨ t.eval x = some (f x)) μ

/-- Expansion of `abortProb` as a weighted sum. -/
theorem abortProb_eq_sum (μ : RandomizedDecisionTree ι (Option β)) (x : ι → Bool) :
    abortProb μ x = μ.weights.sum fun t w => w * if t.eval x = none then 1 else 0 := by
  classical
  rw [abortProb, StdSimplex.errorProb_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.eval x = none <;> simp [h]

/-- Expansion of `abortErrProb` as a weighted sum. -/
theorem abortErrProb_eq_sum [DecidableEq β] (μ : RandomizedDecisionTree ι (Option β))
    (f : (ι → Bool) → β) (x : ι → Bool) :
    abortErrProb μ f x =
      μ.weights.sum fun t w => w * if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then 1 else 0 := by
  rw [abortErrProb, StdSimplex.errorProb_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : t.eval x = none <;> by_cases h2 : t.eval x = some (f x) <;> simp [h1, h2]

/-- `abortProb` is nonnegative. -/
theorem abortProb_nonneg (μ : RandomizedDecisionTree ι (Option β)) (x : ι → Bool) :
    0 ≤ abortProb μ x :=
  StdSimplex.errorProb_nonneg

/-- `abortErrProb` is nonnegative. -/
theorem abortErrProb_nonneg (μ : RandomizedDecisionTree ι (Option β)) (f : (ι → Bool) → β)
    (x : ι → Bool) : 0 ≤ abortErrProb μ f x :=
  StdSimplex.errorProb_nonneg

/-- An aborting randomized decision tree `μ` computes `f` with abort probability at most `δ`
and error probability at most `ε`. -/
@[expose] def AbortComputes (μ : RandomizedDecisionTree ι (Option β)) (δ ε : ℝ)
    (f : (ι → Bool) → β) : Prop :=
  (∀ x, abortProb μ x ≤ δ) ∧ (∀ x, abortErrProb μ f x ≤ ε)

/-- Monotonicity of `AbortComputes` in `(δ, ε)`. -/
theorem AbortComputes.mono {μ : RandomizedDecisionTree ι (Option β)} {δ δ' ε ε' : ℝ}
    {f : (ι → Bool) → β} (h : AbortComputes μ δ ε f) (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    AbortComputes μ δ' ε' f :=
  ⟨fun x => (h.1 x).trans hδ, fun x => (h.2 x).trans hε⟩

/-- Worst-case `ε`-error, `δ`-abort randomized query complexity `R_{δ,ε}(f)`. -/
noncomputable def abortRandComplexity (δ ε : ℝ) (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ μ : RandomizedDecisionTree ι (Option β), AbortComputes μ δ ε f ∧ μ.depth ≤ d}

/-- Distributional abort probability of a deterministic aborting decision tree under `ν`. -/
noncomputable def distAbortProb (t : DecisionTree ι (Option β))
    (ν : StdSimplex ℝ (ι → Bool)) : ℝ :=
  StdSimplex.errorProb (fun x => t.eval x ≠ none) ν

/-- Distributional error probability (wrong non-abort output) of a deterministic aborting tree
under `ν`. -/
noncomputable def distAbortErrProb (t : DecisionTree ι (Option β))
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) : ℝ :=
  StdSimplex.errorProb (fun x => t.eval x = none ∨ t.eval x = some (f x)) ν

/-- Expansion of `distAbortProb` as a weighted sum. -/
theorem distAbortProb_eq_sum (t : DecisionTree ι (Option β)) (ν : StdSimplex ℝ (ι → Bool)) :
    distAbortProb t ν = ν.weights.sum fun x w => w * if t.eval x = none then 1 else 0 := by
  classical
  rw [distAbortProb, StdSimplex.errorProb_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : t.eval x = none <;> simp [h]

/-- Expansion of `distAbortErrProb` as a weighted sum. -/
theorem distAbortErrProb_eq_sum [DecidableEq β] (t : DecisionTree ι (Option β))
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    distAbortErrProb t ν f =
      ν.weights.sum fun x w => w * if t.eval x ≠ none ∧ t.eval x ≠ some (f x) then 1 else 0 := by
  rw [distAbortErrProb, StdSimplex.errorProb_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : t.eval x = none <;> by_cases h2 : t.eval x = some (f x) <;> simp [h1, h2]

/-- `distAbortProb` is nonnegative. -/
theorem distAbortProb_nonneg (t : DecisionTree ι (Option β)) (ν : StdSimplex ℝ (ι → Bool)) :
    0 ≤ distAbortProb t ν :=
  StdSimplex.errorProb_nonneg

/-- `distAbortErrProb` is nonnegative. -/
theorem distAbortErrProb_nonneg (t : DecisionTree ι (Option β)) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) : 0 ≤ distAbortErrProb t ν f :=
  StdSimplex.errorProb_nonneg

/-- `ε`-error, `δ`-abort distributional query complexity `D^ν_{δ,ε}(f)`. -/
noncomputable def abortDistComplexity (δ ε : ℝ) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ t : DecisionTree ι (Option β),
    distAbortProb t ν ≤ δ ∧ distAbortErrProb t ν f ≤ ε ∧ t.depth ≤ d}

section AbortingBasicAPI

variable [Finite ι]

private theorem exists_exact_abortTree (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι (Option β), ∀ x, t.eval x = some (f x) := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact ⟨t.map some, fun x => by simp [ht x]⟩

/-- Attainment of `abortRandComplexity` for `δ, ε ≥ 0`. -/
theorem exists_abortComputes_depth_eq {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (f : (ι → Bool) → β) :
    ∃ μ : RandomizedDecisionTree ι (Option β),
      AbortComputes μ δ ε f ∧ μ.depth = abortRandComplexity δ ε f := by
  classical
  obtain ⟨t, ht⟩ := exists_exact_abortTree f
  have hne : {d : ℕ | ∃ μ : RandomizedDecisionTree ι (Option β),
      AbortComputes μ δ ε f ∧ μ.depth ≤ d}.Nonempty := by
    refine ⟨t.depth, StdSimplex.single t, ⟨fun x => ?_, fun x => ?_⟩, by simp⟩
    · rw [abortProb_eq_sum]; simp [ht x, hδ]
    · rw [abortErrProb_eq_sum]; simp [ht x, hε]
  obtain ⟨μ, hμ, hd⟩ := Nat.sInf_mem hne
  exact ⟨μ, hμ, le_antisymm hd (Nat.sInf_le ⟨μ, hμ, le_rfl⟩)⟩

omit [Finite ι] in
/-- Upper bound on `abortRandComplexity` from a witnessing randomized aborting tree. -/
theorem abortRandComplexity_le_depth {δ ε : ℝ} {f : (ι → Bool) → β}
    {μ : RandomizedDecisionTree ι (Option β)} (hμ : AbortComputes μ δ ε f) :
    abortRandComplexity δ ε f ≤ μ.depth :=
  Nat.sInf_le ⟨μ, hμ, le_rfl⟩

/-- Monotonicity (antitonicity) of `abortRandComplexity` in `(δ, ε)`. -/
theorem abortRandComplexity_antitone {δ δ' ε ε' : ℝ} (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hδ : δ ≤ δ') (hε : ε ≤ ε') (f : (ι → Bool) → β) :
    abortRandComplexity δ' ε' f ≤ abortRandComplexity δ ε f := by
  obtain ⟨μ, hμ, hd⟩ := exists_abortComputes_depth_eq hδ0 hε0 f
  exact (abortRandComplexity_le_depth (hμ.mono hδ hε)).trans_eq hd

/-- Attainment of `abortDistComplexity` for `δ, ε ≥ 0`. -/
theorem exists_distAbort_depth_eq {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι (Option β),
      distAbortProb t ν ≤ δ ∧ distAbortErrProb t ν f ≤ ε ∧
        t.depth = abortDistComplexity δ ε ν f := by
  classical
  obtain ⟨t₀, ht₀⟩ := exists_exact_abortTree f
  have hne : {d : ℕ | ∃ t : DecisionTree ι (Option β),
      distAbortProb t ν ≤ δ ∧ distAbortErrProb t ν f ≤ ε ∧ t.depth ≤ d}.Nonempty := by
    refine ⟨t₀.depth, t₀, ?_, ?_, le_rfl⟩
    · rw [distAbortProb_eq_sum]; simpa [ht₀] using hδ
    · rw [distAbortErrProb_eq_sum]; simpa [ht₀] using hε
  obtain ⟨t, ha, he, hd⟩ := Nat.sInf_mem hne
  exact ⟨t, ha, he, le_antisymm hd (Nat.sInf_le ⟨t, ha, he, le_rfl⟩)⟩

omit [Finite ι] in
/-- Upper bound on `abortDistComplexity` from a deterministic aborting tree. -/
theorem abortDistComplexity_le_depth {δ ε : ℝ} {ν : StdSimplex ℝ (ι → Bool)}
    {f : (ι → Bool) → β} {t : DecisionTree ι (Option β)}
    (ha : distAbortProb t ν ≤ δ) (he : distAbortErrProb t ν f ≤ ε) :
    abortDistComplexity δ ε ν f ≤ t.depth :=
  Nat.sInf_le ⟨t, ha, he, le_rfl⟩

omit [Finite ι] in
/-- `abortDistComplexity` is bounded above by the number of coordinates. -/
theorem abortDistComplexity_le_card [Fintype ι] {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    abortDistComplexity δ ε ν f ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  have hmap : ∀ x, (t.map some).eval x = some (f x) := fun x => by simp [ht x]
  refine (abortDistComplexity_le_depth (t := t.map some) ?_ ?_).trans (by simp [hd])
  · rw [distAbortProb_eq_sum]; simpa [hmap] using hδ
  · rw [distAbortErrProb_eq_sum]; simpa [hmap] using hε

/-- Monotonicity (antitonicity) of `abortDistComplexity` in `(δ, ε)`. -/
theorem abortDistComplexity_antitone {δ δ' ε ε' : ℝ} (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hδ : δ ≤ δ') (hε : ε ≤ ε') (ν : StdSimplex ℝ (ι → Bool)) (f : (ι → Bool) → β) :
    abortDistComplexity δ' ε' ν f ≤ abortDistComplexity δ ε ν f := by
  obtain ⟨t, ha, he, hd⟩ := exists_distAbort_depth_eq hδ0 hε0 ν f
  exact (abortDistComplexity_le_depth (ha.trans hδ) (he.trans hε)).trans_eq hd

end AbortingBasicAPI

end AbortingTrees

end CslibFrontier.Computability.QueryComplexity
