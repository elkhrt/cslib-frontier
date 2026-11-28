module

public import CslibFrontier.Computability.DecisionTree.Switching
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli Random Restrictions, Switching Lemma, and Path Trees

Bernoulli random restrictions and decision-tree switching machinery on finite Boolean domains:

- Bernoulli random restrictions `R_p` (`bernoulliWeight`, `bernoulliProb`, `bernoulliExpect`) and
  their composition law `R_p ∘ R_q = R_{p * q}` (`bernoulliProb_compRestriction`).
- Counting-to-Bernoulli conversion relative to arbitrary base restrictions
  (`bernoulliProb_compRestriction_le_of_card_le`).
- Bernoulli switching lemma for bounded-width DNFs (`bernoulliSwitching_compRestriction_le`,
  `bernoulliSwitching_le`).
- Path trees (`IsPathTree`), tree restrictions (`restrictTree`, `bindTree`), and the read-once
  tree-restriction recurrence (`bernoulliProb_badOnTree_le`).
-/

public section

namespace CslibFrontier.DecisionTree

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL
open scoped BigOperators

/-! ### Bernoulli random restrictions `R_p` -/

/-- Single-coordinate weight of a Bernoulli `p`-random restriction: `p` for `none` (`*`),
`(1 - p) / 2` for `some false` or `some true`. -/
@[expose] noncomputable def bernoulliCoordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Probability weight of a partial assignment `ρ` under the Bernoulli random restriction
distribution `R_p`. -/
@[expose] noncomputable def bernoulliWeight {ι : Type*} [Fintype ι] (p : ℝ)
    (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, bernoulliCoordWeight p (ρ i)

/-- Probability of an event `P` under `ρ ~ R_p`. -/
@[expose] noncomputable def bernoulliProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (P : PartialAssignment ι → Prop) : ℝ :=
  ∑ ρ ∈ @Finset.filter _ P (Classical.decPred P) Finset.univ, bernoulliWeight p ρ

/-- Sum formula for `bernoulliProb`. -/
theorem bernoulliProb_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (P : PartialAssignment ι → Prop) :
    bernoulliProb p P =
      ∑ ρ ∈ @Finset.filter _ P (Classical.decPred P) Finset.univ, bernoulliWeight p ρ := rfl

/-- Expectation of a real function `g` under `ρ ~ R_p`. -/
@[expose] noncomputable def bernoulliExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (g : PartialAssignment ι → ℝ) : ℝ :=
  ∑ ρ : PartialAssignment ι, bernoulliWeight p ρ * g ρ

/-- Sum formula for `bernoulliExpect`. -/
theorem bernoulliExpect_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (g : PartialAssignment ι → ℝ) :
    bernoulliExpect p g = ∑ ρ : PartialAssignment ι, bernoulliWeight p ρ * g ρ := rfl

/-- Sequential composition of two restrictions: `ρ₁` fixes first, then `ρ₂` acts on coordinates
left free by `ρ₁`. -/
@[expose] def compRestriction {ι : Type*} (ρ₁ ρ₂ : PartialAssignment ι) : PartialAssignment ι :=
  fun i => (ρ₁ i).or (ρ₂ i)

theorem bernoulliCoordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) :
    0 ≤ bernoulliCoordWeight p o := by
  cases o <;> simp [bernoulliCoordWeight] <;> linarith

theorem sum_bernoulliCoordWeight (p : ℝ) :
    ∑ o : Option Bool, bernoulliCoordWeight p o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [bernoulliCoordWeight]
  ring

theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment ι) : 0 ≤ bernoulliWeight p ρ :=
  Finset.prod_nonneg fun i _ => bernoulliCoordWeight_nonneg hp0 hp1 (ρ i)

theorem sum_bernoulliWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ ρ : PartialAssignment ι, bernoulliWeight p ρ = 1 := by
  simp only [bernoulliWeight]
  rw [← Fintype.prod_sum fun (_ : ι) o => bernoulliCoordWeight p o]
  simp_rw [sum_bernoulliCoordWeight]
  simp

theorem bernoulliWeight_eq_pow {ι : Type*} [Fintype ι] (p : ℝ)
    (ρ : PartialAssignment ι) :
    bernoulliWeight p ρ =
      p ^ #ρ.free * ((1 - p) / 2) ^ (Fintype.card ι - #ρ.free) := by
  classical
  rw [bernoulliWeight]
  have hsplit : ∏ i : ι, bernoulliCoordWeight p (ρ i) =
      (∏ i ∈ ρ.free, bernoulliCoordWeight p (ρ i)) *
        (∏ i ∈ ρ.freeᶜ, bernoulliCoordWeight p (ρ i)) := by
    rw [Finset.prod_mul_prod_compl]
  rw [hsplit]
  have h1 : ∏ i ∈ ρ.free, bernoulliCoordWeight p (ρ i) = p ^ #ρ.free := by
    calc
      ∏ i ∈ ρ.free, bernoulliCoordWeight p (ρ i) = ∏ _i ∈ ρ.free, p := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [PartialAssignment.mem_free.mp hi]
        rfl
      _ = p ^ #ρ.free := Finset.prod_const p
  have h2 : ∏ i ∈ ρ.freeᶜ, bernoulliCoordWeight p (ρ i) =
      ((1 - p) / 2) ^ (Fintype.card ι - #ρ.free) := by
    calc
      ∏ i ∈ ρ.freeᶜ, bernoulliCoordWeight p (ρ i) = ∏ _i ∈ ρ.freeᶜ, ((1 - p) / 2) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : ρ i ≠ none := by simpa [PartialAssignment.mem_free] using hi
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hb]; rfl
      _ = ((1 - p) / 2) ^ #ρ.freeᶜ := Finset.prod_const _
      _ = ((1 - p) / 2) ^ (Fintype.card ι - #ρ.free) := by rw [Finset.card_compl]
  rw [h1, h2]

theorem bernoulliProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : PartialAssignment ι → Prop) : 0 ≤ bernoulliProb p P := by
  rw [bernoulliProb]
  exact Finset.sum_nonneg fun ρ _ => bernoulliWeight_nonneg hp0 hp1 ρ

theorem bernoulliProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : PartialAssignment ι → Prop) : bernoulliProb p P ≤ 1 := by
  rw [bernoulliProb, ← sum_bernoulliWeight (ι := ι) p]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (@Finset.filter_subset _ P (Classical.decPred P) Finset.univ) fun ρ _ _ =>
    bernoulliWeight_nonneg hp0 hp1 ρ

theorem bernoulliProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : PartialAssignment ι → Prop} (hPQ : ∀ ρ, P ρ → Q ρ) :
    bernoulliProb p P ≤ bernoulliProb p Q := by
  simp only [bernoulliProb]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ρ hρ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact hPQ ρ hρ)
    fun ρ _ _ => bernoulliWeight_nonneg hp0 hp1 ρ

theorem bernoulliProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : PartialAssignment ι → Prop) :
    bernoulliProb p (fun ρ => P ρ ∨ Q ρ) ≤ bernoulliProb p P + bernoulliProb p Q := by
  simp only [bernoulliProb, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  have hw := bernoulliWeight_nonneg hp0 hp1 ρ
  by_cases hP : P ρ <;> by_cases hQ : Q ρ <;> simp [hP, hQ]
  linarith

theorem bernoulliProb_false {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    bernoulliProb (ι := ι) p (fun _ => False) = 0 := by
  simp [bernoulliProb]

theorem compRestriction_fill {ι : Type*} (ρ₁ ρ₂ : PartialAssignment ι) (x : ι → Bool) :
    (compRestriction ρ₁ ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  cases h1 : ρ₁ i with
  | none => simp [compRestriction, PartialAssignment.fill, h1]
  | some b => simp [compRestriction, PartialAssignment.fill, h1]

theorem compRestriction_extends_left {ι : Type*} (ρ₁ ρ₂ : PartialAssignment ι) :
    (compRestriction ρ₁ ρ₂).Extends ρ₁ := by
  intro i b hi
  simp [compRestriction, hi]

theorem compRestriction_empty_left {ι : Type*} (ρ : PartialAssignment ι) :
    compRestriction PartialAssignment.empty ρ = ρ := by
  funext i; rfl

theorem compRestriction_assoc {ι : Type*} (ρ₁ ρ₂ ρ₃ : PartialAssignment ι) :
    compRestriction (compRestriction ρ₁ ρ₂) ρ₃ = compRestriction ρ₁ (compRestriction ρ₂ ρ₃) := by
  funext i; cases h1 : ρ₁ i <;> simp [compRestriction, h1]

/-- Exact single-coordinate composition law for `R_p ∘ R_q = R_{p * q}`. -/
private theorem sum_bernoulliCoordWeight_or (p q : ℝ) (o : Option Bool) :
    ∑ ab : Option Bool × Option Bool,
      (if ab.1.or ab.2 = o then bernoulliCoordWeight p ab.1 * bernoulliCoordWeight q ab.2
        else 0) = bernoulliCoordWeight (p * q) o := by
  rw [Fintype.sum_prod_type]
  cases o with
  | none =>
    rw [Fintype.sum_option]
    simp only [Option.none_or, Fintype.sum_option, Option.some_or, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    simp [bernoulliCoordWeight]
  | some b =>
    rw [Fintype.sum_option]
    have hnone : ∑ y : Option Bool,
        (if (none : Option Bool).or y = some b then
          bernoulliCoordWeight p none * bernoulliCoordWeight q y else 0) =
        p * ((1 - q) / 2) := by
      rw [Fintype.sum_option, Fintype.sum_bool]
      cases b <;> simp [bernoulliCoordWeight]
    have hsome : ∑ a : Bool, ∑ y : Option Bool,
        (if (some a).or y = some b then
          bernoulliCoordWeight p (some a) * bernoulliCoordWeight q y else 0) =
        (1 - p) / 2 := by
      rw [Fintype.sum_bool]
      have hterm (a : Bool) : ∑ y : Option Bool,
          (if (some a).or y = some b then
            bernoulliCoordWeight p (some a) * bernoulliCoordWeight q y else 0) =
          if a = b then (1 - p) / 2 else 0 := by
        by_cases hab : a = b
        · subst hab
          simp only [Option.some_or, ↓reduceIte, ← Finset.mul_sum, sum_bernoulliCoordWeight,
            mul_one]
          rfl
        · simp [hab]
      simp_rw [hterm]
      cases b <;> simp
    rw [hnone, hsome]
    simp only [bernoulliCoordWeight]
    ring

/-- **Composition of Bernoulli random restrictions**: drawing `ρ₁ ~ R_p` and independently
`ρ₂ ~ R_q` produces `compRestriction ρ₁ ρ₂ ~ R_{p * q}`. -/
theorem bernoulliExpect_compRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ℝ)
    (g : PartialAssignment ι → ℝ) :
    bernoulliExpect (p * q) g =
      ∑ ρ₁ : PartialAssignment ι, bernoulliWeight p ρ₁ *
        ∑ ρ₂ : PartialAssignment ι, bernoulliWeight q ρ₂ * g (compRestriction ρ₁ ρ₂) := by
  have hfiber (ρ : PartialAssignment ι) :
      ∑ ρ₁ : PartialAssignment ι, ∑ ρ₂ : PartialAssignment ι,
        (if compRestriction ρ₁ ρ₂ = ρ then bernoulliWeight p ρ₁ * bernoulliWeight q ρ₂ else 0) =
      bernoulliWeight (p * q) ρ := by
    let e : (PartialAssignment ι × PartialAssignment ι) ≃ (ι → Option Bool × Option Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    rw [← e.symm.sum_comp]
    have hrewrite : ∀ f : ι → Option Bool × Option Bool,
        (if compRestriction (e.symm f).1 (e.symm f).2 = ρ then
          bernoulliWeight p (e.symm f).1 * bernoulliWeight q (e.symm f).2 else 0) =
        ∏ i : ι, (if (f i).1.or (f i).2 = ρ i then
          bernoulliCoordWeight p (f i).1 * bernoulliCoordWeight q (f i).2 else 0) := by
      intro f
      have hcond : compRestriction (e.symm f).1 (e.symm f).2 = ρ ↔
          ∀ i : ι, (f i).1.or (f i).2 = ρ i := by
        simp only [funext_iff, compRestriction, e]; rfl
      by_cases hc : ∀ i : ι, (f i).1.or (f i).2 = ρ i
      · rw [ite_eq_left (hcond.mpr hc)]
        simp only [bernoulliWeight, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ite_eq_left (hc i)]; rfl
      · rw [ite_eq_right (mt hcond.mp hc)]
        obtain ⟨i, hi⟩ := not_forall.mp hc
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp_rw [hrewrite]
    rw [← Fintype.prod_sum fun (i : ι) (ab : Option Bool × Option Bool) =>
      if ab.1.or ab.2 = ρ i then bernoulliCoordWeight p ab.1 * bernoulliCoordWeight q ab.2 else 0]
    simp only [bernoulliWeight]
    exact Finset.prod_congr rfl fun i _ => sum_bernoulliCoordWeight_or p q (ρ i)
  calc
    bernoulliExpect (p * q) g
      = ∑ ρ : PartialAssignment ι,
          (∑ ρ₁ : PartialAssignment ι, ∑ ρ₂ : PartialAssignment ι,
            if compRestriction ρ₁ ρ₂ = ρ then bernoulliWeight p ρ₁ * bernoulliWeight q ρ₂ else 0) *
          g ρ := by
        simp only [bernoulliExpect, hfiber]
    _ = ∑ ρ : PartialAssignment ι, ∑ ρ₁ : PartialAssignment ι, ∑ ρ₂ : PartialAssignment ι,
          if compRestriction ρ₁ ρ₂ = ρ then
            bernoulliWeight p ρ₁ * (bernoulliWeight q ρ₂ * g ρ) else 0 := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ₁ _ => Finset.sum_congr rfl fun ρ₂ _ => ?_
        split_ifs <;> ring
    _ = ∑ ρ₁ : PartialAssignment ι, ∑ ρ₂ : PartialAssignment ι,
          ∑ ρ : PartialAssignment ι,
            if compRestriction ρ₁ ρ₂ = ρ then
              bernoulliWeight p ρ₁ * (bernoulliWeight q ρ₂ * g ρ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ₁ _ => Finset.sum_comm
    _ = ∑ ρ₁ : PartialAssignment ι, bernoulliWeight p ρ₁ *
          ∑ ρ₂ : PartialAssignment ι, bernoulliWeight q ρ₂ * g (compRestriction ρ₁ ρ₂) := by
        refine Finset.sum_congr rfl fun ρ₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ₂ _ => ?_
        simp

/-- Probability version of Bernoulli restriction composition: `R_{p * q} = R_p ∘ R_q`. -/
theorem bernoulliProb_compRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ℝ)
    (P : PartialAssignment ι → Prop) :
    bernoulliProb (p * q) P =
      ∑ ρ₁ : PartialAssignment ι, bernoulliWeight p ρ₁ *
        bernoulliProb q (fun ρ₂ => P (compRestriction ρ₁ ρ₂)) := by
  classical
  have h1 := bernoulliExpect_compRestriction p q (fun ρ => if P ρ then (1 : ℝ) else 0)
  have hlhs : bernoulliExpect (p * q) (fun ρ => if P ρ then (1 : ℝ) else 0) =
      bernoulliProb (p * q) P := by
    simp only [bernoulliExpect, bernoulliProb, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have hrhs (ρ₁ : PartialAssignment ι) :
      ∑ ρ₂ : PartialAssignment ι, bernoulliWeight q ρ₂ *
        (if P (compRestriction ρ₁ ρ₂) then (1 : ℝ) else 0) =
      bernoulliProb q (fun ρ₂ => P (compRestriction ρ₁ ρ₂)) := by
    simp only [bernoulliProb, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [← hlhs, h1]
  exact Finset.sum_congr rfl fun ρ₁ _ => by rw [hrhs ρ₁]

/-- For a fixed base restriction `π`, the pushforward of `ρ₂ ~ R_p` along `compRestriction π`
assigns exact weight `p ^ #θ.free * ((1 - p) / 2) ^ (#π.free - #θ.free)` to each extension `θ`
of `π`. -/
theorem sum_bernoulliWeight_compRestriction_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : PartialAssignment ι) (p : ℝ) (θ : PartialAssignment ι) (hθ : θ.Extends π) :
    ∑ ρ₂ : PartialAssignment ι with compRestriction π ρ₂ = θ, bernoulliWeight p ρ₂ =
      p ^ #θ.free * ((1 - p) / 2) ^ (#π.free - #θ.free) := by
  have hcond : ∀ ρ₂ : PartialAssignment ι,
      compRestriction π ρ₂ = θ ↔ ∀ i ∈ π.free, ρ₂ i = θ i := by
    intro ρ₂
    constructor
    · intro h i hi
      have h1 := congrFun h i
      simp only [compRestriction, PartialAssignment.mem_free.mp hi, Option.none_or] at h1
      exact h1
    · intro h
      funext i
      cases hπ : π i with
      | none =>
        simp only [compRestriction, hπ, Option.none_or]
        exact h i (PartialAssignment.mem_free.mpr hπ)
      | some b =>
        simp only [compRestriction, hπ, Option.some_or]
        exact (hθ i b hπ).symm
  rw [Finset.sum_filter]
  have hprod : ∀ ρ₂ : PartialAssignment ι,
      (if compRestriction π ρ₂ = θ then bernoulliWeight p ρ₂ else 0) =
      ∏ i : ι, if i ∈ π.free then
        (if ρ₂ i = θ i then bernoulliCoordWeight p (ρ₂ i) else 0)
      else bernoulliCoordWeight p (ρ₂ i) := by
    intro ρ₂
    by_cases hc : ∀ i ∈ π.free, ρ₂ i = θ i
    · rw [ite_eq_left ((hcond ρ₂).mpr hc), bernoulliWeight]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ π.free
      · simp [hi, hc i hi]
      · simp [hi]
    · rw [ite_eq_right (mt (hcond ρ₂).mp hc)]
      push Not at hc
      obtain ⟨i, hi, hne⟩ := hc
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : ι) (o : Option Bool) =>
    if i ∈ π.free then (if o = θ i then bernoulliCoordWeight p o else 0)
    else bernoulliCoordWeight p o]
  rw [← Finset.prod_mul_prod_compl π.free]
  have hcompl : ∏ i ∈ π.freeᶜ, ∑ o : Option Bool,
      (if i ∈ π.free then (if o = θ i then bernoulliCoordWeight p o else 0)
        else bernoulliCoordWeight p o) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ π.free := Finset.mem_compl.mp hi
    simp only [hni, ↓reduceIte, sum_bernoulliCoordWeight]
  rw [hcompl, mul_one]
  have hfree : ∏ i ∈ π.free, ∑ o : Option Bool,
      (if i ∈ π.free then (if o = θ i then bernoulliCoordWeight p o else 0)
        else bernoulliCoordWeight p o) =
      ∏ i ∈ π.free, bernoulliCoordWeight p (θ i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]
  rw [hfree]
  have hsub : θ.free ⊆ π.free := hθ.free_subset
  rw [← Finset.prod_sdiff hsub]
  have hA : ∏ i ∈ θ.free, bernoulliCoordWeight p (θ i) = p ^ #θ.free := by
    calc
      ∏ i ∈ θ.free, bernoulliCoordWeight p (θ i) = ∏ _i ∈ θ.free, p :=
        Finset.prod_congr rfl fun i hi => by rw [PartialAssignment.mem_free.mp hi]; rfl
      _ = p ^ #θ.free := Finset.prod_const p
  have hB : ∏ i ∈ π.free \ θ.free, bernoulliCoordWeight p (θ i) =
      ((1 - p) / 2) ^ (#π.free - #θ.free) := by
    calc
      ∏ i ∈ π.free \ θ.free, bernoulliCoordWeight p (θ i) =
          ∏ _i ∈ π.free \ θ.free, ((1 - p) / 2) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : θ i ≠ none := by
          simpa [PartialAssignment.mem_free] using (Finset.mem_sdiff.mp hi).2
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hb]; rfl
      _ = ((1 - p) / 2) ^ #(π.free \ θ.free) := Finset.prod_const _
      _ = ((1 - p) / 2) ^ (#π.free - #θ.free) := by rw [Finset.card_sdiff_of_subset hsub]
  rw [hA, hB, mul_comm]

/-- **Unified counting-to-Bernoulli conversion (relative to any base restriction `π`)**:
if `P` implies `#θ.free ≥ t` and at every level `ℓ ≥ t` the bad extensions in `π.extensions ℓ`
satisfy `#bad ≤ M * #(π.extensions (ℓ - t)) * B ^ t`, then for `0 ≤ p ≤ 1 / 2`,
`Pr_{ρ₂ ~ R_p}[P (compRestriction π ρ₂)] ≤ M * (4 * p * B) ^ t`. -/
theorem bernoulliProb_compRestriction_le_of_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : PartialAssignment ι) {p M B : ℝ} {t : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    (P : PartialAssignment ι → Prop)
    (hfree : ∀ θ : PartialAssignment ι, θ.Extends π → P θ → t ≤ #θ.free)
    (hcard : ∀ ℓ : ℕ, t ≤ ℓ →
      ((Finset.filter (fun θ => @decide (P θ) (Classical.propDecidable _) = true)
          (π.extensions ℓ)).card : ℝ) ≤
        M * ((π.extensions (ℓ - t)).card : ℝ) * B ^ t) :
    bernoulliProb p (fun ρ₂ => P (compRestriction π ρ₂)) ≤ M * (4 * p * B) ^ t := by
  classical
  have hp_le1 : p ≤ 1 := by linarith
  have h1p_pos : 0 < (1 - p) / 2 := by linarith
  -- Push the probability sum forward from `ρ₂` to `θ = compRestriction π ρ₂`, grouped by `#θ.free`.
  let m := #π.free
  have hpush : bernoulliProb p (fun ρ₂ => P (compRestriction π ρ₂)) =
      ∑ ℓ ∈ Finset.range (m + 1),
        ((Finset.filter P (π.extensions ℓ)).card : ℝ) *
          (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)) := by
    have hgrp : bernoulliProb p (fun ρ₂ => P (compRestriction π ρ₂)) =
        ∑ θ ∈ Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π ∧ P θ),
          ∑ ρ₂ : PartialAssignment ι with compRestriction π ρ₂ = θ, bernoulliWeight p ρ₂ := by
      rw [bernoulliProb]
      rw [← Finset.sum_fiberwise_of_maps_to (g := compRestriction π)
        (t := Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π ∧ P θ))]
      · refine Finset.sum_congr rfl fun θ hθ => ?_
        have hPθ : P θ := (Finset.mem_filter.mp hθ).2.2
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨h.symm ▸ hPθ, h⟩
      · intro ρ₂ hρ₂
        rw [Finset.mem_filter] at hρ₂ ⊢
        exact ⟨Finset.mem_univ _, compRestriction_extends_left π ρ₂, hρ₂.2⟩
    rw [hgrp]
    have hwt : ∑ θ ∈ Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π ∧ P θ),
        ∑ ρ₂ : PartialAssignment ι with compRestriction π ρ₂ = θ, bernoulliWeight p ρ₂ =
        ∑ θ ∈ Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π ∧ P θ),
          p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free) :=
      Finset.sum_congr rfl fun θ hθ =>
        sum_bernoulliWeight_compRestriction_eq π p θ (Finset.mem_filter.mp hθ).2.1
    rw [hwt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun θ : PartialAssignment ι => #θ.free)
      (t := Finset.range (m + 1))]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hfil : Finset.filter (fun θ : PartialAssignment ι => #θ.free = ℓ)
          (Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π ∧ P θ)) =
          Finset.filter P (π.extensions ℓ) := by
        ext θ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, PartialAssignment.mem_extensions]
        tauto
      rw [hfil]
      calc
        ∑ θ ∈ Finset.filter P (π.extensions ℓ), p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free)
          = ∑ _θ ∈ Finset.filter P (π.extensions ℓ), p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ) := by
            refine Finset.sum_congr rfl fun θ hθ => ?_
            have hℓ := (PartialAssignment.mem_extensions.mp (Finset.mem_filter.mp hθ).1).2
            rw [hℓ]
        _ = ((Finset.filter P (π.extensions ℓ)).card : ℝ) *
              (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    · intro θ hθ
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_filter.mp hθ).2.1.free_subset)
  -- The total weight of all extensions of `π` sums to `1`.
  have hsum_all : ∑ ℓ ∈ Finset.range (m + 1),
      ((π.extensions ℓ).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)) = 1 := by
    have h1 := sum_bernoulliWeight (ι := ι) p
    rw [← Finset.sum_fiberwise_of_maps_to (g := compRestriction π)
      (t := Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π))
      (fun ρ₂ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, compRestriction_extends_left π ρ₂⟩)]
      at h1
    have h2 : ∑ θ ∈ Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π),
        p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free) = 1 := by
      conv_rhs => rw [← h1]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [← sum_bernoulliWeight_compRestriction_eq π p θ (Finset.mem_filter.mp hθ).2]
    calc
      ∑ ℓ ∈ Finset.range (m + 1),
          ((π.extensions ℓ).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ))
        = ∑ ℓ ∈ Finset.range (m + 1),
            ∑ θ ∈ Finset.filter (fun θ : PartialAssignment ι => #θ.free = ℓ)
              (Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π)),
              p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hfil : Finset.filter (fun θ : PartialAssignment ι => #θ.free = ℓ)
              (Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π)) =
              π.extensions ℓ := by
            ext θ; simp [PartialAssignment.mem_extensions]
          rw [hfil]
          calc
            ((π.extensions ℓ).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ))
              = ∑ _θ ∈ π.extensions ℓ, p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ θ ∈ π.extensions ℓ, p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free) := by
                refine Finset.sum_congr rfl fun θ hθ => by
                  rw [(PartialAssignment.mem_extensions.mp hθ).2]
      _ = ∑ θ ∈ Finset.univ.filter (fun θ : PartialAssignment ι => θ.Extends π),
            p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free) := by
          exact Finset.sum_fiberwise_of_maps_to (g := fun θ : PartialAssignment ι => #θ.free)
            (t := Finset.range (m + 1)) (fun θ hθ =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le
                (Finset.card_le_card (PartialAssignment.Extends.free_subset
                  (Finset.mem_filter.mp hθ).2))))
            (fun θ => p ^ #θ.free * ((1 - p) / 2) ^ (m - #θ.free))
      _ = 1 := h2
  rw [hpush]
  -- Bound each term `ℓ ∈ range (m + 1)`: terms with `ℓ < t` vanish; terms with `t ≤ ℓ` shift.
  have hterm : ∀ ℓ ∈ Finset.range (m + 1),
      ((Finset.filter P (π.extensions ℓ)).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)) ≤
      if t ≤ ℓ then
        M * (4 * p * B) ^ t *
          (((π.extensions (ℓ - t)).card : ℝ) * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))))
      else 0 := by
    intro ℓ hℓm
    have hℓle : ℓ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓm)
    by_cases htℓ : t ≤ ℓ
    · rw [ite_eq_left htℓ]
      have hcard' : ((Finset.filter P (π.extensions ℓ)).card : ℝ) ≤
          M * ((π.extensions (ℓ - t)).card : ℝ) * B ^ t := by
        convert hcard ℓ htℓ using 3
        ext θ; simp
      have hpow_eq : p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ) =
          (p / ((1 - p) / 2)) ^ t * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))) := by
        have h1 : (ℓ - t) + t = ℓ := Nat.sub_add_cancel htℓ
        have h2 : (m - ℓ) + t = m - (ℓ - t) := by omega
        have hne : ((1 - p) / 2) ^ t ≠ 0 := pow_ne_zero t h1p_pos.ne'
        calc
          p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)
            = p ^ ((ℓ - t) + t) * ((1 - p) / 2) ^ (m - ℓ) := by rw [h1]
          _ = p ^ t * p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - ℓ) := by rw [pow_add]; ring
          _ = p ^ t / ((1 - p) / 2) ^ t * (p ^ (ℓ - t) *
                (((1 - p) / 2) ^ (m - ℓ) * ((1 - p) / 2) ^ t)) := by
              field_simp [hne]
          _ = (p / ((1 - p) / 2)) ^ t * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))) := by
              rw [← div_pow, ← pow_add, h2]
      have hratio : p / ((1 - p) / 2) ≤ 4 * p := by
        rw [div_le_iff₀ h1p_pos]
        nlinarith
      have hpow_le : (p / ((1 - p) / 2)) ^ t ≤ (4 * p) ^ t :=
        pow_le_pow_left₀ (div_nonneg hp0 h1p_pos.le) hratio t
      have hshift_nonneg : 0 ≤ ((π.extensions (ℓ - t)).card : ℝ) *
          (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))) := by positivity
      calc
        ((Finset.filter P (π.extensions ℓ)).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ))
          ≤ (M * ((π.extensions (ℓ - t)).card : ℝ) * B ^ t) *
              (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ)) :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = M * ((p / ((1 - p) / 2)) ^ t * B ^ t) *
              (((π.extensions (ℓ - t)).card : ℝ) *
                (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t)))) := by
            rw [hpow_eq]; ring
        _ ≤ M * ((4 * p) ^ t * B ^ t) *
              (((π.extensions (ℓ - t)).card : ℝ) *
                (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t)))) := by
            gcongr
        _ = M * (4 * p * B) ^ t *
              (((π.extensions (ℓ - t)).card : ℝ) *
                (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t)))) := by
            rw [← mul_pow]
    · rw [ite_eq_right htℓ]
      have hempty : Finset.filter P (π.extensions ℓ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro θ hθ hP
        obtain ⟨hext, hℓeq⟩ := PartialAssignment.mem_extensions.mp hθ
        exact htℓ (hℓeq ▸ hfree θ hext hP)
      simp [hempty]
  calc
    ∑ ℓ ∈ Finset.range (m + 1),
        ((Finset.filter P (π.extensions ℓ)).card : ℝ) * (p ^ ℓ * ((1 - p) / 2) ^ (m - ℓ))
      ≤ ∑ ℓ ∈ Finset.range (m + 1),
          if t ≤ ℓ then
            M * (4 * p * B) ^ t *
              (((π.extensions (ℓ - t)).card : ℝ) * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))))
          else 0 := Finset.sum_le_sum hterm
    _ = M * (4 * p * B) ^ t *
          ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ => t ≤ ℓ),
            ((π.extensions (ℓ - t)).card : ℝ) * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
    _ ≤ M * (4 * p * B) ^ t *
          ∑ k ∈ Finset.range (m + 1),
            ((π.extensions k).card : ℝ) * (p ^ k * ((1 - p) / 2) ^ (m - k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_img : ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ => t ≤ ℓ),
            ((π.extensions (ℓ - t)).card : ℝ) * (p ^ (ℓ - t) * ((1 - p) / 2) ^ (m - (ℓ - t))) =
            ∑ k ∈ ((Finset.range (m + 1)).filter (fun ℓ => t ≤ ℓ)).image (· - t),
              ((π.extensions k).card : ℝ) * (p ^ k * ((1 - p) / 2) ^ (m - k)) := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have hat := (Finset.mem_filter.mp ha).2
          have hbt := (Finset.mem_filter.mp hb).2
          omega
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
        intro k hk
        obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hk
        have hℓm := Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1
        exact Finset.mem_range.mpr (by omega)
    _ = M * (4 * p * B) ^ t := by rw [hsum_all, mul_one]

/-- Decision tree complexity of a restricted function is at most `#ρ.free`. -/
theorem complexity_comp_fill_le_card_free {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) (ρ : PartialAssignment ι) :
    DecisionTree.complexity (fun x => f (ρ.fill x)) ≤ #ρ.free := by
  classical
  refine DecisionTree.complexity_le_iff.mpr
    ⟨DecisionTree.queryAll (fun x => f (ρ.fill x)) ρ.free.toList (fun _ => false), ?_, ?_⟩
  · intro x
    rw [DecisionTree.eval_queryAll]
    congr 1
    funext i
    cases hρ : ρ i with
    | none =>
      have hi : i ∈ ρ.free.toList := Finset.mem_toList.mpr (PartialAssignment.mem_free.mpr hρ)
      simp [PartialAssignment.fill, hρ, hi]
    | some b =>
      simp [PartialAssignment.fill, hρ]
  · exact (DecisionTree.depth_queryAll_le _ _ _).trans (by simp)

/-- Relative Bernoulli switching bound for a width-`w` `Nodup` DNF starting from any base
restriction `π`, for `0 ≤ p ≤ 1 / 2`. -/
theorem bernoulliSwitching_compRestriction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} {w : ℕ} (hw : ∀ t ∈ F, t.length ≤ w) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (π : PartialAssignment ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s : ℕ) :
    bernoulliProb p (fun ρ₂ =>
        s ≤ DecisionTree.complexity (fun x => DNF.eval ((compRestriction π ρ₂).fill x) F)) ≤
      (16 * p * w) ^ s := by
  have h := bernoulliProb_compRestriction_le_of_card_le π hp0 hp1 zero_le_one
    (B := (4 * w : ℝ)) (by positivity)
    (fun θ => s ≤ DecisionTree.complexity (fun x => DNF.eval (θ.fill x) F))
    (fun θ _ hs => hs.trans (complexity_comp_fill_le_card_free (fun x => DNF.eval x F) θ))
    (fun ℓ _ => by
      have hc := DNF.card_switching_le hw hnd π ℓ s
      have heq : Finset.filter
          (fun θ => @decide (s ≤ DecisionTree.complexity fun x => DNF.eval (θ.fill x) F)
            (Classical.propDecidable _) = true) (π.extensions ℓ) =
          (π.extensions ℓ).filter (fun θ =>
            s ≤ DecisionTree.complexity fun x => DNF.eval (θ.fill x) F) := by
        ext θ; simp
      rw [heq, one_mul]
      exact_mod_cast hc)
  simpa [show (4 * p * (4 * (w : ℝ))) = 16 * p * w by ring] using h

/-- Bernoulli switching lemma for bounded-width DNFs: for any width-`w` DNF `F`
(with `Nodup` variable lists per term), any `0 ≤ δ ≤ 1`, and any `t : ℕ`,
`Pr_{ρ ~ R_δ}[DT_depth(F|_ρ) > t] ≤ (16 * δ * w) ^ t`. -/
theorem bernoulliSwitching_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : DNF ι} {w : ℕ} (hw : ∀ term ∈ F, term.length ≤ w)
    (hnd : ∀ term ∈ F, (term.map Prod.fst).Nodup)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    bernoulliProb δ (fun ρ =>
        t < DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F)) ≤
      (16 * δ * w) ^ t := by
  rcases eq_or_ne w 0 with rfl | hw0
  · -- Width `0` DNF is constant, so its decision tree complexity is `0` under every restriction.
    have hzero : ∀ ρ : PartialAssignment ι,
        ¬ (t < DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F)) := by
      intro ρ hlt
      have hc0 : DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ≤ 0 := by
        refine DecisionTree.complexity_le_iff.mpr
          ⟨DecisionTree.leaf (DNF.eval (fun _ => false) F), fun x => ?_, le_rfl⟩
        rw [DecisionTree.eval_leaf, Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
        refine ⟨fun ⟨u, hu, _⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, _⟩ => ⟨u, hu, ?_⟩⟩
        · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hw u hu))
          simp [hu0, Term.eval]
        · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hw u hu))
          simp [hu0, Term.eval]
      omega
    have hp : bernoulliProb δ (fun ρ =>
        t < DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F)) = 0 := by
      rw [bernoulliProb]
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      exact absurd ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hρ).2 (hzero ρ)
    rw [hp]
    positivity
  · by_cases hδhalf : δ ≤ 1 / 2
    · have h1 := bernoulliSwitching_compRestriction_le hw hnd PartialAssignment.empty hδ0 hδhalf t
      simp only [compRestriction_empty_left] at h1
      exact (bernoulliProb_mono hδ0 hδ1 fun ρ hρ => Nat.le_of_lt hρ).trans h1
    · push Not at hδhalf
      have hge1 : (1 : ℝ) ≤ 16 * δ * w := by
        have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw0
        nlinarith
      exact (bernoulliProb_le_one hδ0 hδ1 _).trans (one_le_pow₀ hge1)

/-! ### Path trees, tree restrictions, and the read-once Bernoulli recurrence -/

/-- Restrict a decision tree `T` by a partial assignment `ρ`: follow fixed branches and keep free
queries. -/
@[expose] def restrictTree {ι α : Type*} (ρ : PartialAssignment ι) :
    DecisionTree ι α → DecisionTree ι α
  | .leaf a => .leaf a
  | .node i t₀ t₁ =>
    match ρ i with
    | none => .node i (restrictTree ρ t₀) (restrictTree ρ t₁)
    | some false => restrictTree ρ t₀
    | some true => restrictTree ρ t₁

/-- Restricting a leaf returns the same leaf. -/
theorem restrictTree_leaf {ι α : Type*} (ρ : PartialAssignment ι) (a : α) :
    restrictTree ρ (.leaf a) = .leaf a := rfl

/-- Restricting a node follows `ρ i` when fixed and preserves the branch when free. -/
theorem restrictTree_node {ι α : Type*} (ρ : PartialAssignment ι) (i : ι)
    (t₀ t₁ : DecisionTree ι α) :
    restrictTree ρ (.node i t₀ t₁) =
      match ρ i with
      | none => .node i (restrictTree ρ t₀) (restrictTree ρ t₁)
      | some false => restrictTree ρ t₀
      | some true => restrictTree ρ t₁ := rfl

/-- Monadic leaf-substitution on decision trees. -/
@[expose] def bindTree {ι α β : Type*} :
    DecisionTree ι α → (α → DecisionTree ι β) → DecisionTree ι β
  | .leaf a, f => f a
  | .node i t₀ t₁, f => .node i (bindTree t₀ f) (bindTree t₁ f)

/-- Substituting at a leaf applies `f`. -/
theorem bindTree_leaf {ι α β : Type*} (a : α) (f : α → DecisionTree ι β) :
    bindTree (.leaf a) f = f a := rfl

/-- Substituting at a node recurses into both subtrees. -/
theorem bindTree_node {ι α β : Type*} (i : ι) (t₀ t₁ : DecisionTree ι α)
    (f : α → DecisionTree ι β) :
    bindTree (.node i t₀ t₁) f = .node i (bindTree t₀ f) (bindTree t₁ f) := rfl

/-- A predicate on partial assignments is independent of coordinates in `S`. -/
def IndepOn {ι : Type*} (S : Finset ι) (P : PartialAssignment ι → Prop) : Prop :=
  ∀ ρ ρ' : PartialAssignment ι, (∀ j ∉ S, ρ j = ρ' j) → (P ρ ↔ P ρ')

/-- Every leaf predicate `Bad a r` of `T` is independent of `S` together with all variables queried
on the root-to-leaf path, and no queried variable lies in `S` or repeats along a path. -/
def LeafIndep {ι α : Type*} [DecidableEq ι] (S : Finset ι) :
    DecisionTree ι α → (α → ℕ → PartialAssignment ι → Prop) → Prop
  | .leaf a, Bad => ∀ r, IndepOn S (Bad a r)
  | .node i t₀ t₁, Bad =>
    i ∉ S ∧ LeafIndep (insert i S) t₀ Bad ∧ LeafIndep (insert i S) t₁ Bad

/-- Inductive bad event on a tree `T` under a fresh restriction `ρ` with depth budget `r`:
each free query consumes `1` unit of budget and triggers if either branch fails at `r - 1`. -/
def BadOnTree {ι α : Type*} :
    DecisionTree ι α → (α → ℕ → PartialAssignment ι → Prop) → ℕ → PartialAssignment ι → Prop
  | .leaf a, Bad, r, ρ => Bad a r ρ
  | .node i t₀ t₁, Bad, r, ρ =>
    match ρ i with
    | some false => BadOnTree t₀ Bad r ρ
    | some true => BadOnTree t₁ Bad r ρ
    | none =>
      match r with
      | 0 => True
      | r' + 1 => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ

/-- Membership of a leaf value in a decision tree. -/
def MemLeaf {ι α : Type*} (a : α) : DecisionTree ι α → Prop
  | .leaf b => a = b
  | .node _ t₀ t₁ => MemLeaf a t₀ ∨ MemLeaf a t₁

theorem memLeaf_leaf {ι α : Type*} (a b : α) :
    MemLeaf a (.leaf b : DecisionTree ι α) ↔ a = b := Iff.rfl

theorem memLeaf_node {ι α : Type*} (a : α) (i : ι) (t₀ t₁ : DecisionTree ι α) :
    MemLeaf a (.node i t₀ t₁) ↔ MemLeaf a t₀ ∨ MemLeaf a t₁ := Iff.rfl

/-- A path tree starting from `ρ` queries only free variables along each branch and stores the
exact path partial assignment at every leaf. -/
inductive IsPathTree {ι : Type*} [DecidableEq ι] :
    PartialAssignment ι → DecisionTree ι (PartialAssignment ι) → Prop
  | leaf (ρ : PartialAssignment ι) : IsPathTree ρ (.leaf ρ)
  | node {ρ : PartialAssignment ι} {i : ι} {t₀ t₁ : DecisionTree ι (PartialAssignment ι)}
      (hi : ρ i = none)
      (h₀ : IsPathTree (Function.update ρ i (some false)) t₀)
      (h₁ : IsPathTree (Function.update ρ i (some true)) t₁) :
      IsPathTree ρ (.node i t₀ t₁)

theorem memLeaf_eval {ι α : Type*} (T : DecisionTree ι α) (x : ι → Bool) :
    MemLeaf (T.eval x) T := by
  induction T with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x i <;> simp [DecisionTree.eval, h, MemLeaf, ih₀, ih₁]

theorem eval_bindTree {ι α β : Type*} (T : DecisionTree ι α) (f : α → DecisionTree ι β)
    (x : ι → Bool) : (bindTree T f).eval x = (f (T.eval x)).eval x := by
  induction T with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases h : x i <;> simp [bindTree, DecisionTree.eval, h, ih₀, ih₁]

theorem memLeaf_bindTree_iff {ι α β : Type*} {T : DecisionTree ι α} {f : α → DecisionTree ι β}
    {b : β} : MemLeaf b (bindTree T f) ↔ ∃ a, MemLeaf a T ∧ MemLeaf b (f a) := by
  induction T with
  | leaf a => simp [bindTree, MemLeaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [bindTree, MemLeaf, ih₀, ih₁]
    constructor
    · rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩)
      · exact ⟨a, Or.inl ha, hb⟩
      · exact ⟨a, Or.inr ha, hb⟩
    · rintro ⟨a, ha | ha, hb⟩
      · exact Or.inl ⟨a, ha, hb⟩
      · exact Or.inr ⟨a, ha, hb⟩

theorem memLeaf_restrictTree {ι α : Type*} {ρ : PartialAssignment ι} {T : DecisionTree ι α}
    {a : α} (h : MemLeaf a (restrictTree ρ T)) : MemLeaf a T := by
  induction T with
  | leaf b => simpa [restrictTree, MemLeaf] using h
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTree] at h
    cases hρ : ρ i with
    | none =>
      rw [hρ] at h
      rcases h with h0 | h1
      · exact Or.inl (ih₀ h0)
      · exact Or.inr (ih₁ h1)
    | some b =>
      cases b <;> rw [hρ] at h
      · exact Or.inl (ih₀ h)
      · exact Or.inr (ih₁ h)

theorem depth_bindTree_restrictTree_imp_badOnTree {ι α β : Type*}
    (T : DecisionTree ι α) (leafTree : α → PartialAssignment ι → DecisionTree ι β)
    (ρ : PartialAssignment ι) (r : ℕ)
    (hr : r ≤ (bindTree (restrictTree ρ T) (fun a => leafTree a ρ)).depth) :
    BadOnTree T (fun a s ρ' => s ≤ (leafTree a ρ').depth) r ρ := by
  induction T generalizing r with
  | leaf a => simpa [restrictTree, bindTree, BadOnTree] using hr
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [BadOnTree]
    cases hρ : ρ i with
    | none =>
      cases r with
      | zero => trivial
      | succ r' =>
        simp only [restrictTree, hρ, bindTree, DecisionTree.depth_node] at hr
        rcases le_max_iff.mp (Nat.succ_le_succ_iff.mp hr) with h0 | h1
        · exact Or.inl (ih₀ r' h0)
        · exact Or.inr (ih₁ r' h1)
    | some b =>
      cases b
      · simp only [restrictTree, hρ] at hr
        exact ih₀ r hr
      · simp only [restrictTree, hρ] at hr
        exact ih₁ r hr

private theorem indepOn_of_subset {ι : Type*} {S₁ S₂ : Finset ι}
    {P : PartialAssignment ι → Prop} (hsub : S₁ ⊆ S₂) (h : IndepOn S₂ P) : IndepOn S₁ P :=
  fun ρ ρ' hagree => h ρ ρ' fun j hj => hagree j fun hj1 => hj (hsub hj1)

private theorem badOnTree_indepOn {ι α : Type*} [DecidableEq ι] {S : Finset ι}
    {T : DecisionTree ι α} {Bad : α → ℕ → PartialAssignment ι → Prop}
    (hL : LeafIndep S T Bad) (r : ℕ) : IndepOn S (BadOnTree T Bad r) := by
  induction T generalizing S r with
  | leaf a => exact hL r
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hiS, hL₀, hL₁⟩ := hL
    intro ρ ρ' hagree
    have hρi : ρ i = ρ' i := hagree i hiS
    simp only [BadOnTree, hρi]
    have hagree' : ∀ j ∉ insert i S, ρ j = ρ' j := fun j hj =>
      hagree j fun hjS => hj (Finset.mem_insert_of_mem hjS)
    cases ρ' i with
    | none =>
      cases r with
      | zero => exact Iff.rfl
      | succ r' => exact or_congr (ih₀ hL₀ r' ρ ρ' hagree') (ih₁ hL₁ r' ρ ρ' hagree')
    | some b =>
      cases b
      · exact ih₀ hL₀ r ρ ρ' hagree'
      · exact ih₁ hL₁ r ρ ρ' hagree'

/-- Product-splitting of a Bernoulli probability along a single coordinate `i` when the branch
predicates are independent of coordinate `i`. -/
private theorem bernoulliProb_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i : ι) (P₀ P₁ P₂ : PartialAssignment ι → Prop)
    (h₀ : IndepOn {i} P₀) (h₁ : IndepOn {i} P₁) (h₂ : IndepOn {i} P₂) :
    bernoulliProb p (fun ρ => match ρ i with
        | none => P₀ ρ | some false => P₁ ρ | some true => P₂ ρ) =
      p * bernoulliProb p P₀ + ((1 - p) / 2) * bernoulliProb p P₁ +
        ((1 - p) / 2) * bernoulliProb p P₂ := by
  classical
  have hcoord (Q : PartialAssignment ι → Prop) (hQ : IndepOn {i} Q) (o : Option Bool) :
      ∑ ρ : PartialAssignment ι with ρ i = o ∧ Q ρ, bernoulliWeight p ρ =
        bernoulliCoordWeight p o * bernoulliProb p Q := by
    have hslice (o' : Option Bool) :
        ∑ ρ : PartialAssignment ι with ρ i = o' ∧ Q ρ, bernoulliWeight p ρ =
          bernoulliCoordWeight p o' *
            ∑ ρ : PartialAssignment ι with ρ i = none ∧ Q ρ,
              ∏ j ∈ Finset.univ.erase i, bernoulliCoordWeight p (ρ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ρ => Function.update ρ i none)
        (fun ρ => Function.update ρ i o') ?_ ?_ ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨hρi, hQρ⟩ := (Finset.mem_filter.mp hρ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
        exact (hQ ρ (Function.update ρ i none) fun j hj => by
          have hji : j ≠ i := by simpa using hj
          simp [hji]).mp hQρ
      · intro ρ hρ
        obtain ⟨hρi, hQρ⟩ := (Finset.mem_filter.mp hρ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
        exact (hQ ρ (Function.update ρ i o') fun j hj => by
          have hji : j ≠ i := by simpa using hj
          simp [hji]).mp hQρ
      · intro ρ hρ
        have hρi := (Finset.mem_filter.mp hρ).2.1
        funext j; by_cases hj : j = i <;> simp [hj, hρi]
      · intro ρ hρ
        have hρi := (Finset.mem_filter.mp hρ).2.1
        funext j; by_cases hj : j = i <;> simp [hj, hρi]
      · intro ρ hρ
        have hρi := (Finset.mem_filter.mp hρ).2.1
        rw [bernoulliWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hρi]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
    have htot : bernoulliProb p Q =
        ∑ ρ : PartialAssignment ι with ρ i = none ∧ Q ρ,
          ∏ j ∈ Finset.univ.erase i, bernoulliCoordWeight p (ρ j) := by
      have hpart : bernoulliProb p Q =
          ∑ o' : Option Bool, ∑ ρ : PartialAssignment ι with ρ i = o' ∧ Q ρ,
            bernoulliWeight p ρ := by
        rw [bernoulliProb]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment ι => ρ i)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ; simp [and_comm]
      rw [hpart]
      simp_rw [hslice, ← Finset.sum_mul, sum_bernoulliCoordWeight, one_mul]
    rw [hslice o, ← htot]
  have hpart : bernoulliProb p (fun ρ => match ρ i with
      | none => P₀ ρ | some false => P₁ ρ | some true => P₂ ρ) =
      (∑ ρ : PartialAssignment ι with ρ i = none ∧ P₀ ρ, bernoulliWeight p ρ) +
      (∑ ρ : PartialAssignment ι with ρ i = some true ∧ P₂ ρ, bernoulliWeight p ρ) +
      (∑ ρ : PartialAssignment ι with ρ i = some false ∧ P₁ ρ, bernoulliWeight p ρ) := by
    rw [bernoulliProb]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment ι => ρ i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_option, Fintype.sum_bool, ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨by rw [h2]; exact h1, h2⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨by rw [h2]; exact h1, h2⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨by rw [h2]; exact h1, h2⟩
  rw [hpart, hcoord P₀ h₀ none, hcoord P₂ h₂ (some true), hcoord P₁ h₁ (some false)]
  simp only [bernoulliCoordWeight]
  ring

/-- **Read-once tree-restriction recurrence**: if a tree `T` has `LeafIndep S T Bad` and every leaf
satisfies `bernoulliProb p (Bad a r) ≤ c * α ^ r` (with `1 ≤ c`, `0 < α`, `0 ≤ p ≤ 1`), then
`bernoulliProb p (BadOnTree T Bad r) ≤ c * α ^ r * (1 + 2 * p / α) ^ T.depth`. -/
theorem bernoulliProb_badOnTree_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {T : DecisionTree ι α} {Bad : α → ℕ → PartialAssignment ι → Prop}
    {p c a0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc1 : 1 ≤ c) (ha0 : 0 < a0)
    (hL : LeafIndep S T Bad)
    (hleaf : ∀ a, MemLeaf a T → ∀ r, bernoulliProb p (Bad a r) ≤ c * a0 ^ r)
    (r : ℕ) :
    bernoulliProb p (BadOnTree T Bad r) ≤ c * a0 ^ r * (1 + 2 * p / a0) ^ T.depth := by
  have hbase : 1 ≤ 1 + 2 * p / a0 := by
    have : 0 ≤ 2 * p / a0 := by positivity
    linarith
  induction T generalizing S r with
  | leaf a =>
    simpa [BadOnTree, DecisionTree.depth_leaf] using hleaf a rfl r
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hiS, hL₀, hL₁⟩ := hL
    have hleaf₀ : ∀ a, MemLeaf a t₀ → ∀ s, bernoulliProb p (Bad a s) ≤ c * a0 ^ s :=
      fun a ha => hleaf a (Or.inl ha)
    have hleaf₁ : ∀ a, MemLeaf a t₁ → ∀ s, bernoulliProb p (Bad a s) ≤ c * a0 ^ s :=
      fun a ha => hleaf a (Or.inr ha)
    cases r with
    | zero =>
      calc
        bernoulliProb p (BadOnTree (.node i t₀ t₁) Bad 0)
          ≤ 1 := bernoulliProb_le_one hp0 hp1 _
        _ ≤ c * 1 * (1 + 2 * p / a0) ^ (DecisionTree.node i t₀ t₁).depth := by
            have hpow : 1 ≤ (1 + 2 * p / a0) ^ (DecisionTree.node i t₀ t₁).depth :=
              one_le_pow₀ hbase
            nlinarith
        _ = c * a0 ^ 0 * (1 + 2 * p / a0) ^ (DecisionTree.node i t₀ t₁).depth := by simp
    | succ r' =>
      have hi_sub : ({i} : Finset ι) ⊆ insert i S := Finset.singleton_subset_iff.mpr (by simp)
      have hind₀ : IndepOn {i} (BadOnTree t₀ Bad (r' + 1)) :=
        indepOn_of_subset hi_sub (badOnTree_indepOn hL₀ (r' + 1))
      have hind₁ : IndepOn {i} (BadOnTree t₁ Bad (r' + 1)) :=
        indepOn_of_subset hi_sub (badOnTree_indepOn hL₁ (r' + 1))
      have hindOr : IndepOn {i} (fun ρ => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ) := by
        intro ρ ρ' hagree
        exact or_congr
          (indepOn_of_subset hi_sub (badOnTree_indepOn hL₀ r') ρ ρ' hagree)
          (indepOn_of_subset hi_sub (badOnTree_indepOn hL₁ r') ρ ρ' hagree)
      have hsplit := bernoulliProb_split_coord p i
        (fun ρ => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ)
        (BadOnTree t₀ Bad (r' + 1)) (BadOnTree t₁ Bad (r' + 1)) hindOr hind₀ hind₁
      have hfun : BadOnTree (.node i t₀ t₁) Bad (r' + 1) = fun ρ => match ρ i with
          | none => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ
          | some false => BadOnTree t₀ Bad (r' + 1) ρ
          | some true => BadOnTree t₁ Bad (r' + 1) ρ := by
        funext ρ
        cases hρ : ρ i with
        | none => simp [BadOnTree, hρ]
        | some b => cases b <;> simp [BadOnTree, hρ]
      rw [hfun, hsplit]
      set D := max t₀.depth t₁.depth
      have hD0 : (1 + 2 * p / a0) ^ t₀.depth ≤ (1 + 2 * p / a0) ^ D :=
        pow_le_pow_right₀ hbase (le_max_left _ _)
      have hD1 : (1 + 2 * p / a0) ^ t₁.depth ≤ (1 + 2 * p / a0) ^ D :=
        pow_le_pow_right₀ hbase (le_max_right _ _)
      have hb0_s : bernoulliProb p (BadOnTree t₀ Bad (r' + 1)) ≤
          c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D :=
        (ih₀ hL₀ hleaf₀ (r' + 1)).trans (mul_le_mul_of_nonneg_left hD0 (by positivity))
      have hb1_s : bernoulliProb p (BadOnTree t₁ Bad (r' + 1)) ≤
          c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D :=
        (ih₁ hL₁ hleaf₁ (r' + 1)).trans (mul_le_mul_of_nonneg_left hD1 (by positivity))
      have hb0_r : bernoulliProb p (BadOnTree t₀ Bad r') ≤
          c * a0 ^ r' * (1 + 2 * p / a0) ^ D :=
        (ih₀ hL₀ hleaf₀ r').trans (mul_le_mul_of_nonneg_left hD0 (by positivity))
      have hb1_r : bernoulliProb p (BadOnTree t₁ Bad r') ≤
          c * a0 ^ r' * (1 + 2 * p / a0) ^ D :=
        (ih₁ hL₁ hleaf₁ r').trans (mul_le_mul_of_nonneg_left hD1 (by positivity))
      have hbor : bernoulliProb p (fun ρ => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ) ≤
          2 * (c * a0 ^ r' * (1 + 2 * p / a0) ^ D) := by
        linarith [bernoulliProb_or_le hp0 hp1 (BadOnTree t₀ Bad r') (BadOnTree t₁ Bad r')]
      have h1p0 : 0 ≤ (1 - p) / 2 := by linarith
      have hstep : p * bernoulliProb p (fun ρ => BadOnTree t₀ Bad r' ρ ∨ BadOnTree t₁ Bad r' ρ) +
          (1 - p) / 2 * bernoulliProb p (BadOnTree t₀ Bad (r' + 1)) +
          (1 - p) / 2 * bernoulliProb p (BadOnTree t₁ Bad (r' + 1)) ≤
          p * (2 * (c * a0 ^ r' * (1 + 2 * p / a0) ^ D)) +
          (1 - p) / 2 * (c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D) +
          (1 - p) / 2 * (c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D) := by
        gcongr
      have hfactor :
          p * (2 * (c * a0 ^ r' * (1 + 2 * p / a0) ^ D)) +
          (1 - p) / 2 * (c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D) +
          (1 - p) / 2 * (c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D) =
          c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D * ((1 - p) + 2 * p / a0) := by
        rw [pow_succ]
        field_simp [ha0.ne']
        ring
      have hle_rhs : c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D * ((1 - p) + 2 * p / a0) ≤
          c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ D * (1 + 2 * p / a0) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        _ ≤ _ := hstep
        _ = _ := hfactor
        _ ≤ _ := hle_rhs
        _ = c * a0 ^ (r' + 1) * (1 + 2 * p / a0) ^ (DecisionTree.node i t₀ t₁).depth := by
            rw [DecisionTree.depth_node, pow_succ]; ring

/-- Path trees satisfy `LeafIndep` for any leaf predicate depending on `ρ₂` only through
`compRestriction π ρ₂`. -/
theorem IsPathTree.leafIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : PartialAssignment ι} {T : DecisionTree ι (PartialAssignment ι)}
    (hT : IsPathTree ρ T) (P : PartialAssignment ι → ℕ → PartialAssignment ι → Prop) :
    LeafIndep ρ.support T (fun π r ρ₂ => P π r (compRestriction π ρ₂)) := by
  induction hT with
  | leaf ρ =>
    intro r ρ₂ ρ₂' hagree
    have heq : compRestriction ρ ρ₂ = compRestriction ρ ρ₂' := by
      funext j
      cases hρj : ρ j with
      | some b => simp [compRestriction, hρj]
      | none =>
        have hj : j ∉ ρ.support := by simp [PartialAssignment.mem_support, hρj]
        simp [compRestriction, hρj, hagree j hj]
    dsimp only
    rw [heq]
  | @node ρ i t₀ t₁ hi h₀ h₁ ih₀ ih₁ =>
    have hiS : i ∉ ρ.support := by simp [PartialAssignment.mem_support, hi]
    have hsup (b : Bool) :
        PartialAssignment.support (Function.update ρ i (some b)) = insert i ρ.support := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [PartialAssignment.mem_support, hj]
    refine ⟨hiS, ?_, ?_⟩
    · rwa [← hsup false]
    · rwa [← hsup true]

/-- Extending every leaf `π` of a path tree `T` (restricted by `ρ₂`) with a path tree starting from
`compRestriction π ρ₂` produces a path tree starting from `compRestriction ρ₁ ρ₂`. -/
theorem IsPathTree.bind_restrict {ι : Type*} [DecidableEq ι]
    {ρ₁ : PartialAssignment ι} {T : DecisionTree ι (PartialAssignment ι)}
    (hT : IsPathTree ρ₁ T) (ρ₂ : PartialAssignment ι)
    (leafTree : PartialAssignment ι → DecisionTree ι (PartialAssignment ι))
    (hleaf : ∀ π, MemLeaf π T → IsPathTree (compRestriction π ρ₂) (leafTree π)) :
    IsPathTree (compRestriction ρ₁ ρ₂) (bindTree (restrictTree ρ₂ T) leafTree) := by
  induction hT with
  | leaf ρ₁ =>
    simpa [restrictTree, bindTree] using hleaf ρ₁ rfl
  | @node ρ₁ i t₀ t₁ hi h₀ h₁ ih₀ ih₁ =>
    have hupd (b : Bool) :
        compRestriction (Function.update ρ₁ i (some b)) ρ₂ =
          Function.update (compRestriction ρ₁ ρ₂) i (some b) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [compRestriction]
      · simp [compRestriction, hj]
    cases hρ₂ : ρ₂ i with
    | none =>
      simp only [restrictTree, hρ₂, bindTree]
      refine IsPathTree.node (by simp [compRestriction, hi, hρ₂]) ?_ ?_
      · rw [← hupd false]
        exact ih₀ fun π hπ => hleaf π (Or.inl hπ)
      · rw [← hupd true]
        exact ih₁ fun π hπ => hleaf π (Or.inr hπ)
    | some b =>
      have hsame : compRestriction (Function.update ρ₁ i (some b)) ρ₂ = compRestriction ρ₁ ρ₂ := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [compRestriction, hi, hρ₂]
        · simp [compRestriction, hj]
      cases b
      · simp only [restrictTree, hρ₂]
        rw [← hsame]
        exact ih₀ fun π hπ => hleaf π (Or.inl hπ)
      · simp only [restrictTree, hρ₂]
        rw [← hsame]
        exact ih₁ fun π hπ => hleaf π (Or.inr hπ)

/-- Every leaf of a path tree extends the root assignment. -/
theorem IsPathTree.leaf_extends {ι : Type*} [DecidableEq ι]
    {ρ : PartialAssignment ι} {T : DecisionTree ι (PartialAssignment ι)}
    (hT : IsPathTree ρ T) {π : PartialAssignment ι} (hπ : MemLeaf π T) : π.Extends ρ := by
  induction hT with
  | leaf ρ =>
    have : π = ρ := hπ
    subst this; exact PartialAssignment.Extends.refl _
  | @node ρ i t₀ t₁ hi h₀ h₁ ih₀ ih₁ =>
    have hext (b : Bool) : PartialAssignment.Extends (Function.update ρ i (some b)) ρ := by
      intro j c hj
      have hji : j ≠ i := fun h => by subst h; simp [hi] at hj
      simp [hji, hj]
    rcases hπ with hπ0 | hπ1
    · exact (ih₀ hπ0).trans (hext false)
    · exact (ih₁ hπ1).trans (hext true)

/-- Evaluating a path tree on `x` yields an assignment agreeing with `x` and extending `ρ`, so
filling `x` from `T.eval x` equals `ρ.fill x`. -/
theorem IsPathTree.fill_eval {ι : Type*} [DecidableEq ι]
    {ρ : PartialAssignment ι} {T : DecisionTree ι (PartialAssignment ι)}
    (hT : IsPathTree ρ T) (x : ι → Bool) : (T.eval x).fill x = ρ.fill x := by
  induction hT with
  | leaf ρ => rfl
  | @node ρ i t₀ t₁ hi h₀ h₁ ih₀ ih₁ =>
    cases hx : x i
    · simp only [DecisionTree.eval_node, hx, Bool.cond_false, ih₀]
      funext j
      by_cases hj : j = i
      · subst hj; simp [PartialAssignment.fill, hi, hx]
      · simp [PartialAssignment.fill, hj]
    · simp only [DecisionTree.eval_node, hx, Bool.cond_true, ih₁]
      funext j
      by_cases hj : j = i
      · subst hj; simp [PartialAssignment.fill, hi, hx]
      · simp [PartialAssignment.fill, hj]


end CslibFrontier.DecisionTree
