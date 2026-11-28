module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Computability.DecisionTree.Restrict
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Random Restrictions and Håstad's Biased Switching Lemma

This module defines independent product random restrictions `R(p, q)` on Boolean partial
assignments, bounded-width CNF and DNF predicates (`IsTCNF`, `IsSDNF`), and proves Håstad's
inductive switching lemma for `k`-DNF and `k`-CNF formulas under both `q`-biased (`0 < q ≤ 1/2`)
and unbiased (`q = 1/2`) product restrictions with exact constant `5`.

## Main definitions

* `CslibFrontier.Computability.DecisionTree.IsTCNF`, `IsSDNF`: bounded-width CNF and DNF
  expressibility predicates for Boolean functions.
* `CslibFrontier.Computability.DecisionTree.coordWeight`, `restrictionWeight`, `restrictionProb`:
  product probability distribution `R(p, q)` over partial assignments.

## Main results

* `CslibFrontier.Computability.DecisionTree.biased_switching_lemma`: under `q`-biased
  `p`-restrictions (`0 < q ≤ 1/2`), a `k`-DNF retains decision-tree depth at least `t` with
  probability at most `(5 * p * k / (2 * q)) ^ t`.
* `CslibFrontier.Computability.DecisionTree.hastad_switching_lemma_dt_dnf`,
  `hastad_switching_lemma_dt_cnf`, `hastad_switching_lemma`: under unbiased `p`-restrictions
  `R(p, 1/2)`, a `t`-DNF or `t`-CNF retains decision-tree depth at least `s` (or fails to be an
  `s`-DNF) with probability at most `(5 * p * t) ^ s`.
* `CslibFrontier.Computability.DecisionTree.threshold_isSDNF`, `threshold_isTCNF`,
  `threshold_not_isTCNF_sub`: exact DNF width `k` and exact CNF width `n - k + 1` of the threshold
  function `Th_k^n`.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Bounded-width normal forms -/

/-- A Boolean function `f` on `ι` variables is a `t`-CNF if it is computed by a
conjunctive normal form formula whose clauses each have at most `t` literals. -/
@[expose] def IsTCNF {ι : Type*} (t : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ φ : CNF ι, (∀ c ∈ φ, c.length ≤ t) ∧ ∀ x, φ.eval x = f x

/-- A Boolean function `f` on `ι` variables is an `s`-DNF if it is computed by a
disjunctive normal form formula whose terms each have at most `s` literals. -/
@[expose] def IsSDNF {ι : Type*} (s : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ D : DNF ι, (∀ T ∈ D, T.length ≤ s) ∧ ∀ x, D.eval x = f x

/-- Monotonicity of `IsTCNF` in the width bound. -/
theorem IsTCNF.mono {ι : Type*} {t t' : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsTCNF t f) (h : t ≤ t') : IsTCNF t' f :=
  let ⟨φ, hφ, heval⟩ := hf
  ⟨φ, fun c hc => (hφ c hc).trans h, heval⟩

/-- Monotonicity of `IsSDNF` in the width bound. -/
theorem IsSDNF.mono {ι : Type*} {s s' : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsSDNF s f) (h : s ≤ s') : IsSDNF s' f :=
  let ⟨D, hD, heval⟩ := hf
  ⟨D, fun T hT => (hD T hT).trans h, heval⟩

/-- Negating a `t`-CNF yields a `t`-DNF by De Morgan duality. -/
theorem IsTCNF.not_isSDNF {ι : Type*} {t : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsTCNF t f) : IsSDNF t (fun x ↦ !f x) := by
  obtain ⟨φ, hφ, heval⟩ := hf
  refine ⟨φ.negate, fun T hT => ?_, fun x => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    simpa [Clause.negate] using hφ c hc
  · rw [CNF.eval_negate, heval]

/-- Negating an `s`-DNF yields an `s`-CNF by De Morgan duality. -/
theorem IsSDNF.not_isTCNF {ι : Type*} {s : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsSDNF s f) : IsTCNF s (fun x ↦ !f x) := by
  obtain ⟨D, hD, heval⟩ := hf
  refine ⟨D.negate, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hc
    simpa [Term.negate] using hD T hT
  · rw [DNF.eval_negate, heval]

/-- Every constant Boolean function is a `0`-CNF. -/
theorem isTCNF_const {ι : Type*} (b : Bool) : IsTCNF 0 (fun _ : ι → Bool ↦ b) := by
  cases b
  · exact ⟨[[]], fun c hc => by simp [List.mem_singleton.1 hc], fun _ => by simp [CNF.eval]⟩
  · exact ⟨[], fun _ hc => by simp at hc, fun _ => rfl⟩

/-- Every constant Boolean function is a `0`-DNF. -/
theorem isSDNF_const {ι : Type*} (b : Bool) : IsSDNF 0 (fun _ : ι → Bool ↦ b) := by
  have h := (isTCNF_const (ι := ι) (!b)).not_isSDNF
  simpa using h

/-! ### Random restrictions `R(p, q)` -/

/-- Single-coordinate probability weight for the random restriction `R(p, q)`:
`*` (`none`) has weight `p`, `0` (`some false`) has weight `(1 - p) * q`, and `1` (`some true`)
has weight `(1 - p) * (1 - q)`. -/
@[expose] def coordWeight (p q : ℝ) : Option Bool → ℝ
  | none => p
  | some false => (1 - p) * q
  | some true => (1 - p) * (1 - q)

/-- Coordinate weight of a free (`*`) position under `R(p, q)`. -/
theorem coordWeight_none (p q : ℝ) : coordWeight p q none = p := rfl

/-- Coordinate weight of a position fixed to `0` (`false`) under `R(p, q)`. -/
theorem coordWeight_some_false (p q : ℝ) : coordWeight p q (some false) = (1 - p) * q := rfl

/-- Coordinate weight of a position fixed to `1` (`true`) under `R(p, q)`. -/
theorem coordWeight_some_true (p q : ℝ) : coordWeight p q (some true) = (1 - p) * (1 - q) := rfl

/-- Product probability weight of a restriction `ρ : PartialAssignment ι` under `R(p, q)`. -/
@[expose] def restrictionWeight {ι : Type*} [Fintype ι] (p q : ℝ)
    (ρ : PartialAssignment ι) : ℝ :=
  ∏ i, coordWeight p q (ρ i)

/-- Product characterization of `restrictionWeight`. -/
theorem restrictionWeight_eq_prod {ι : Type*} [Fintype ι] (p q : ℝ) (ρ : PartialAssignment ι) :
    restrictionWeight p q ρ = ∏ i, coordWeight p q (ρ i) := rfl

/-- Probability of an event `E` on restrictions under `R(p, q)`. -/
@[expose] noncomputable def restrictionProb {ι : Type*} [Fintype ι] (p q : ℝ)
    (E : PartialAssignment ι → Prop) : ℝ := by
  classical
  exact ∑ ρ with E ρ, restrictionWeight p q ρ

/-- Single-coordinate weights are nonnegative for `p, q ∈ [0, 1]`. -/
theorem coordWeight_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (o : Option Bool) : 0 ≤ coordWeight p q o := by
  cases o with
  | none => exact hp0
  | some b =>
    cases b <;> dsimp [coordWeight] <;> nlinarith

/-- Single-coordinate weights sum to `1`. -/
theorem sum_coordWeight (p q : ℝ) : ∑ o : Option Bool, coordWeight p q o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [coordWeight]
  ring

/-- Product restriction weights are nonnegative for `p, q ∈ [0, 1]`. -/
theorem restrictionWeight_nonneg {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : PartialAssignment ι) : 0 ≤ restrictionWeight p q ρ :=
  Finset.prod_nonneg fun i _ => coordWeight_nonneg hp0 hp1 hq0 hq1 (ρ i)

/-- The `R(p, q)` weights over all partial assignments sum to `1`. -/
theorem sum_restrictionWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ℝ) :
    ∑ ρ : PartialAssignment ι, restrictionWeight p q ρ = 1 := by
  simp only [restrictionWeight]
  rw [← Fintype.prod_sum (fun (_ : ι) (o : Option Bool) => coordWeight p q o)]
  exact Finset.prod_eq_one fun _ _ => sum_coordWeight p q

/-- Express `restrictionProb` as a full sum with an indicator, independent of `Fintype`/`Decidable`
instances. -/
theorem restrictionProb_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ℝ)
    (E : PartialAssignment ι → Prop) [DecidablePred E] :
    restrictionProb p q E =
      ∑ ρ : PartialAssignment ι, if E ρ then restrictionWeight p q ρ else 0 := by
  unfold restrictionProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr ?_ fun ρ _ => by by_cases h : E ρ <;> simp [h]
  exact congrArg (@Finset.univ (PartialAssignment ι)) (Subsingleton.elim _ _)

/-- The probability of the universal event under `R(p, q)` is `1`. -/
theorem restrictionProb_true {ι : Type*} [Fintype ι] (p q : ℝ) :
    restrictionProb (ι := ι) p q (fun _ => True) = 1 := by
  classical
  simp only [restrictionProb, filter_true]
  exact sum_restrictionWeight (ι := ι) p q

/-- The probability of any event under `R(p, q)` is nonnegative for `p, q ∈ [0, 1]`. -/
theorem restrictionProb_nonneg {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (E : PartialAssignment ι → Prop) : 0 ≤ restrictionProb p q E := by
  classical
  exact Finset.sum_nonneg fun ρ _ => restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ

/-- Monotonicity of `restrictionProb` under implication for `p, q ∈ [0, 1]`. -/
theorem restrictionProb_mono {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {E F : PartialAssignment ι → Prop} (h : ∀ ρ, E ρ → F ρ) :
    restrictionProb p q E ≤ restrictionProb p q F := by
  classical
  unfold restrictionProb
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ρ hρ => mem_filter.2 ⟨mem_univ _, h ρ (mem_filter.1 hρ).2⟩)
    (fun ρ _ _ => restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ)

/-- Every event has `R(p, q)`-probability at most `1`. -/
theorem restrictionProb_le_one {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (E : PartialAssignment ι → Prop) : restrictionProb p q E ≤ 1 :=
  (restrictionProb_mono hp0 hp1 hq0 hq1 fun _ _ => trivial).trans_eq (restrictionProb_true p q)

/-- Marginal distribution of a single coordinate under `R(p, q)`. -/
theorem restrictionProb_coord_eq {ι : Type*} [Fintype ι]
    (p q : ℝ) (i : ι) (o : Option Bool) :
    restrictionProb p q (fun ρ : PartialAssignment ι => ρ i = o) = coordWeight p q o := by
  classical
  rw [restrictionProb_eq_sum]
  let e := Equiv.piSplitAt i (fun _ : ι => Option Bool)
  rw [← Fintype.sum_equiv e.symm
    (fun z => if e.symm z i = o then restrictionWeight p q (e.symm z) else 0)
    (fun ρ => if ρ i = o then restrictionWeight p q ρ else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  have hterm (x : Option Bool) (y : {j // j ≠ i} → Option Bool) :
      (if e.symm (x, y) i = o then restrictionWeight p q (e.symm (x, y)) else 0) =
        (if x = o then coordWeight p q x else 0) *
          restrictionWeight p q y := by
    have hleft : e.symm (x, y) i = x := by simp [e, Equiv.piSplitAt]
    have hright : (fun j : {j // j ≠ i} => e.symm (x, y) j) = y := by
      funext j; simp [e, Equiv.piSplitAt, j.property]
    rw [hleft]
    split_ifs with h
    · rw [restrictionWeight, Fintype.prod_eq_mul_prod_subtype_ne _ i, hleft]
      congr 1
      simpa [restrictionWeight] using congrArg (fun f : {j // j ≠ i} → Option Bool =>
        ∏ j, coordWeight p q (f j)) hright
    · simp
  simp_rw [hterm, ← Finset.mul_sum, sum_restrictionWeight (ι := {j // j ≠ i}), mul_one]
  rw [Finset.sum_ite_eq']
  simp

/-- Marginal probability `P[ρ(x_i) = *] = p`. -/
theorem restrictionProb_coord_none {ι : Type*} [Fintype ι]
    (p q : ℝ) (i : ι) :
    restrictionProb p q (fun ρ : PartialAssignment ι => ρ i = none) = p :=
  restrictionProb_coord_eq p q i none

/-- Marginal probability `P[ρ(x_i) = 0] = (1 - p) * q`. -/
theorem restrictionProb_coord_false {ι : Type*} [Fintype ι]
    (p q : ℝ) (i : ι) :
    restrictionProb p q (fun ρ : PartialAssignment ι => ρ i = some false) = (1 - p) * q :=
  restrictionProb_coord_eq p q i (some false)

/-- Marginal probability `P[ρ(x_i) = 1] = (1 - p) * (1 - q)`. -/
theorem restrictionProb_coord_true {ι : Type*} [Fintype ι]
    (p q : ℝ) (i : ι) :
    restrictionProb p q (fun ρ : PartialAssignment ι => ρ i = some true) = (1 - p) * (1 - q) :=
  restrictionProb_coord_eq p q i (some true)


/-! ### Helper definitions and algebraic bounds for Håstad's inductive proof -/

/-- Override a partial assignment `ρ` by `τ` on the coordinates in `V`. -/
private def override {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (τ ρ : PartialAssignment ι) : PartialAssignment ι :=
  fun i => if i ∈ V then τ i else ρ i

private theorem override_extends {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (τ : PartialAssignment ι) {ρ ρ' : PartialAssignment ι} (h : ρ'.Extends ρ) :
    (override V τ ρ').Extends (override V τ ρ) := by
  intro i b hi
  simp only [override] at hi ⊢
  by_cases hiv : i ∈ V
  · simpa [hiv] using hi
  · simp only [hiv, ↓reduceIte] at hi ⊢
    exact h i b hi

/-- Conditioning a product restriction probability on fixing the coordinates in `V` to `τ` factors
out `∏ i ∈ V, coordWeight p q (τ i)`. -/
private theorem restrictionProb_eq_on_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (V : Finset ι) (τ : PartialAssignment ι) (P : PartialAssignment ι → Prop) :
    restrictionProb p q (fun ρ => (∀ i ∈ V, ρ i = τ i) ∧ P ρ) =
      (∏ i ∈ V, coordWeight p q (τ i)) *
        restrictionProb p q (fun ρ => P (override V τ ρ)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ V) (fun _ => Option Bool)
  let τ₁ : {i // i ∈ V} → Option Bool := fun i => τ i.1
  let w₁ : ({i // i ∈ V} → Option Bool) → ℝ := fun f => ∏ i, coordWeight p q (f i)
  let w₂ : ({i // i ∉ V} → Option Bool) → ℝ := fun f => ∏ i, coordWeight p q (f i)
  have hw (z : ({i // i ∈ V} → Option Bool) × ({i // i ∉ V} → Option Bool)) :
      restrictionWeight p q (e.symm z) = w₁ z.1 * w₂ z.2 := by
    have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ V)
      (fun i => coordWeight p q (e.symm z i))
    rw [restrictionWeight_eq_prod, ← hsplit]
    dsimp only [w₁, w₂]
    congr 1
    · refine Finset.prod_congr (by ext x; simp) fun i _ => ?_
      exact congrArg (coordWeight p q) (congrFun (congrArg Prod.fst (e.apply_symm_apply z)) i)
    · refine Finset.prod_congr (by ext x; simp) fun i _ => ?_
      exact congrArg (coordWeight p q) (congrFun (congrArg Prod.snd (e.apply_symm_apply z)) i)
  have hover (z : ({i // i ∈ V} → Option Bool) × ({i // i ∉ V} → Option Bool)) :
      override V τ (e.symm z) = e.symm (τ₁, z.2) := by
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (if i.1 ∈ V then τ i.1 else e.symm z i.1) = τ i.1
      simp [i.2]
    · change (if i.1 ∈ V then τ i.1 else e.symm z i.1) = z.2 i
      simp only [i.2, ↓reduceIte]
      exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) i
  have hcond (z : ({i // i ∈ V} → Option Bool) × ({i // i ∉ V} → Option Bool)) :
      (∀ i ∈ V, e.symm z i = τ i) ↔ z.1 = τ₁ := by
    constructor
    · intro h
      funext i
      have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply z)) i
      exact h1.symm.trans (h i.1 i.2)
    · intro h i hi
      have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply z)) ⟨i, hi⟩
      exact h1.trans (congrFun h ⟨i, hi⟩)
  have hsum_w₁ : ∑ f : {i // i ∈ V} → Option Bool, w₁ f = 1 := by
    simpa [w₁, restrictionWeight_eq_prod] using sum_restrictionWeight (ι := {i // i ∈ V}) p q
  have hwτ : w₁ τ₁ = ∏ i ∈ V, coordWeight p q (τ i) := by
    simp only [w₁, τ₁]
    exact Finset.prod_coe_sort V (fun i => coordWeight p q (τ i))
  have hlhs : restrictionProb p q (fun ρ => (∀ i ∈ V, ρ i = τ i) ∧ P ρ) =
      w₁ τ₁ * ∑ z₂ : {i // i ∉ V} → Option Bool,
        if P (e.symm (τ₁, z₂)) then w₂ z₂ else 0 := by
    rw [restrictionProb_eq_sum, ← Fintype.sum_equiv e.symm
      (fun z => if (∀ i ∈ V, e.symm z i = τ i) ∧ P (e.symm z)
        then restrictionWeight p q (e.symm z) else 0)
      (fun ρ => if (∀ i ∈ V, ρ i = τ i) ∧ P ρ then restrictionWeight p q ρ else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hstep (z₁ : {i // i ∈ V} → Option Bool) (z₂ : {i // i ∉ V} → Option Bool) :
        (if (∀ i ∈ V, e.symm (z₁, z₂) i = τ i) ∧ P (e.symm (z₁, z₂))
          then restrictionWeight p q (e.symm (z₁, z₂)) else 0) =
          (if z₁ = τ₁ then w₁ z₁ else 0) *
            (if P (e.symm (τ₁, z₂)) then w₂ z₂ else 0) := by
      by_cases hz : z₁ = τ₁
      · subst hz
        have hfor : ∀ i ∈ V, e.symm (τ₁, z₂) i = τ i := (hcond (τ₁, z₂)).2 rfl
        by_cases hP : P (e.symm (τ₁, z₂))
        · rw [ite_eq_left_iff.2 fun h => (h ⟨hfor, hP⟩).elim,
            ite_eq_left_iff.2 fun h => (h rfl).elim,
            ite_eq_left_iff.2 fun h => (h hP).elim, hw]
        · simp [hP]
      · have hnot : ¬ ∀ i ∈ V, e.symm (z₁, z₂) i = τ i := fun h => hz ((hcond (z₁, z₂)).1 h)
        simp [hnot, hz]
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq']
    simp
  have hrhs : restrictionProb p q (fun ρ => P (override V τ ρ)) =
      ∑ z₂ : {i // i ∉ V} → Option Bool,
        if P (e.symm (τ₁, z₂)) then w₂ z₂ else 0 := by
    rw [restrictionProb_eq_sum, ← Fintype.sum_equiv e.symm
      (fun z => if P (override V τ (e.symm z)) then restrictionWeight p q (e.symm z) else 0)
      (fun ρ => if P (override V τ ρ) then restrictionWeight p q ρ else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hstep (z₁ : {i // i ∈ V} → Option Bool) (z₂ : {i // i ∉ V} → Option Bool) :
        (if P (override V τ (e.symm (z₁, z₂)))
          then restrictionWeight p q (e.symm (z₁, z₂)) else 0) =
          w₁ z₁ * (if P (e.symm (τ₁, z₂)) then w₂ z₂ else 0) := by
      rw [hover, hw]
      split_ifs <;> simp
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, hsum_w₁, one_mul]
  rw [hlhs, hrhs, hwτ]

/-- Restrict a DNF on the variables in `V` using a total Boolean assignment `a`. -/
private def dnfRestrictConst {ι : Type*} [DecidableEq ι] (V : Finset ι) (a : ι → Bool)
    (F : DNF ι) : DNF ι :=
  (F.filter fun T => decide (∀ l ∈ T, l.1 ∈ V → a l.1 = l.2)).map fun T =>
    T.filter fun l => decide (l.1 ∉ V)

private theorem length_dnfRestrictConst_le {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (a : ι → Bool) (F : DNF ι) : (dnfRestrictConst V a F).length ≤ F.length := by
  simpa [dnfRestrictConst] using List.length_filter_le _ F

private theorem term_length_dnfRestrictConst_le {ι : Type*} [DecidableEq ι] {t : ℕ}
    (V : Finset ι) (a : ι → Bool) {F : DNF ι} (hF : ∀ T ∈ F, T.length ≤ t) :
    ∀ T ∈ dnfRestrictConst V a F, T.length ≤ t := by
  intro T hT
  obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
  exact (List.length_filter_le _ T₀).trans (hF T₀ (List.mem_filter.1 hT₀).1)

private theorem eval_dnfRestrictConst {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (a : ι → Bool) (F : DNF ι) (ρ : PartialAssignment ι) (x : ι → Bool) :
    DNF.eval (ρ.fill x) (dnfRestrictConst V a F) =
      DNF.eval ((override V (fun i => some (a i)) ρ).fill x) F := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  have hfill (i : ι) : (override V (fun j => some (a j)) ρ).fill x i =
      if i ∈ V then a i else ρ.fill x i := by
    by_cases hi : i ∈ V
    · simp only [hi, ↓reduceIte]
      exact PartialAssignment.fill_of_eq_some (by simp [override, hi]) x
    · simp only [hi, ↓reduceIte]
      cases hρ : ρ i with
      | none =>
        rw [PartialAssignment.fill_of_eq_none hρ,
          PartialAssignment.fill_of_eq_none (by simp [override, hi, hρ])]
      | some b =>
        rw [PartialAssignment.fill_of_eq_some hρ,
          PartialAssignment.fill_of_eq_some (b := b) (by simp [override, hi, hρ])]
  constructor
  · rintro ⟨T, hT, hTe⟩
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
    obtain ⟨hT₀F, hT₀V⟩ := List.mem_filter.1 hT₀
    rw [decide_eq_true_iff] at hT₀V
    refine ⟨T₀, hT₀F, (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
    rw [hfill]
    by_cases hlV : l.1 ∈ V
    · simp only [hlV, ↓reduceIte]; exact hT₀V l hl hlV
    · simp only [hlV, ↓reduceIte]
      exact (Term.eval_eq_true_iff _ _).1 hTe l (List.mem_filter.2 ⟨hl, decide_eq_true hlV⟩)
  · rintro ⟨T₀, hT₀F, hT₀e⟩
    rw [Term.eval_eq_true_iff] at hT₀e
    have hV : ∀ l ∈ T₀, l.1 ∈ V → a l.1 = l.2 := fun l hl hlV => by
      simpa [hfill, hlV] using hT₀e l hl
    refine ⟨T₀.filter fun l => decide (l.1 ∉ V),
      List.mem_map.2 ⟨T₀, List.mem_filter.2 ⟨hT₀F, decide_eq_true hV⟩, rfl⟩,
      (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
    obtain ⟨hlT₀, hlV⟩ := List.mem_filter.1 hl
    rw [decide_eq_true_iff] at hlV
    simpa [hfill, hlV] using hT₀e l hlT₀

/-- Binomial sum identity over the powerset: `∑ S ∈ A.powerset, x ^ #S = (1 + x) ^ #A`. -/
private theorem sum_powerset_pow_card {ι : Type*} (A : Finset ι) (x : ℝ) :
    ∑ S ∈ A.powerset, x ^ #S = (1 + x) ^ #A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha, pow_succ]
    · rw [Finset.sum_image, ih]
      · have hcongr : ∑ S ∈ A.powerset, x ^ #(insert a S) = x * ∑ S ∈ A.powerset, x ^ #S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ']
        rw [hcongr, ih]; ring
      · intro S hS T hT hST
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.1 hT h)
        have := congrArg (fun U => U.erase a) hST
        simpa [Finset.erase_insert haS, Finset.erase_insert haT] using this
    · rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
      exact ha (Finset.mem_powerset.1 hS (Finset.mem_insert_self a T))

/-- `(1 + 2r)^a - (1 + r)^a` is monotone in `a` for `r ≥ 0`. -/
private theorem pow_two_mul_sub_pow_mono {r : ℝ} (hr : 0 ≤ r) {a b : ℕ} (hab : a ≤ b) :
    (1 + 2 * r) ^ a - (1 + r) ^ a ≤ (1 + 2 * r) ^ b - (1 + r) ^ b := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    have hpow : (1 + r) ^ k ≤ (1 + 2 * r) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hmul : (1 + r) ^ k * r ≤ (1 + 2 * r) ^ k * r := mul_le_mul_of_nonneg_right hpow hr
    have hnonneg : 0 ≤ (1 + 2 * r) ^ k * r := mul_nonneg (pow_nonneg (by linarith) k) hr
    rw [pow_succ, pow_succ]
    linarith

/-- Key exponential inequality for Håstad's constant `5`: `exp (2u) ≤ 2 + u` for `0 ≤ u ≤ 4/9`. -/
private theorem exp_two_mul_le_two_add {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 4 / 9) :
    Real.exp (2 * u) ≤ 2 + u := by
  have hexp89 : Real.exp (8 / 9 : ℝ) ≤ 22 / 9 := by
    have hpow : Real.exp (8 / 9 : ℝ) ^ 9 ≤ (22 / 9 : ℝ) ^ 9 := by
      rw [← Real.exp_nat_mul]
      have h8 : ((9 : ℕ) : ℝ) * (8 / 9) = (8 : ℕ) * (1 : ℝ) := by norm_num
      rw [h8, Real.exp_nat_mul]
      have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 8 < (22 / 9 : ℝ) ^ 9 by norm_num]
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 hpow
  set lam : ℝ := (9 / 4 : ℝ) * u
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by simp only [lam]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (8 / 9 : ℝ))
    (sub_nonneg.2 hlam1) hlam0 (sub_add_cancel 1 lam)
  have harg : (1 - lam) * 0 + lam * (8 / 9 : ℝ) = 2 * u := by simp only [lam]; ring
  simp only [smul_eq_mul, harg, Real.exp_zero] at hconv
  have h2 : (1 - lam) * 1 + lam * Real.exp (8 / 9) ≤ (1 - lam) * 2 + lam * (22 / 9) := by
    nlinarith
  have h3 : (1 - lam) * 2 + lam * (22 / 9) = 2 + u := by simp only [lam]; ring
  linarith

/-- Core algebraic inequality powering Håstad's constant `5` for both unbiased (`q = 1/2`) and
biased (`q ≤ 1/2`) switching lemmas. -/
private theorem hastad_algebra_le_one {t : ℕ} (ht : 1 ≤ t) {p m : ℝ}
    (hp0 : 0 < p) (hm0 : 0 < m) (hm : m ≤ 1 / 2) (hpmt : 5 * p * t ≤ 2 * m) :
    let α := 5 * p * t / (2 * m)
    let r := p / ((1 - p) * m * α)
    (1 + 2 * r) ^ t - (1 + r) ^ t ≤ 1 := by
  intro α r
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp15 : p ≤ 1 / 5 := by nlinarith
  have h1p : 0 < 1 - p := by linarith
  have hα : 0 < α := by positivity
  have hr_eq : r = 2 / (5 * (1 - p) * t) := by
    simp only [r, α]
    field_simp
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [Nat.cast_one, mul_one] at hr_eq ⊢
    rw [pow_one, pow_one, hr_eq]
    have : 2 / (5 * (1 - p)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have hp10 : p ≤ 1 / 10 := by nlinarith
    have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
    set u : ℝ := (t : ℝ) * r
    have hu_eq : u = 2 / (5 * (1 - p)) := by
      simp only [u, hr_eq]
      field_simp
    have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
    have hu49 : u ≤ 4 / 9 := by
      rw [hu_eq, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hupper : (1 + 2 * r) ^ t ≤ Real.exp (2 * u) := by
      calc (1 + 2 * r) ^ t ≤ Real.exp (2 * r) ^ t :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * r)]) t
        _ = Real.exp ((t : ℝ) * (2 * r)) := (Real.exp_nat_mul (2 * r) t).symm
        _ = Real.exp (2 * u) := by simp only [u]; ring_nf
    have hlower : 1 + u ≤ (1 + r) ^ t := by
      simpa only [u] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r) t
    linarith [exp_two_mul_le_two_add hu0 hu49]

/-- A total assignment satisfying every literal of a consistent term `T`. -/
private def termSatisfying {ι : Type*} [DecidableEq ι] (T : Term ι) (i : ι) : Bool :=
  (T.lookup i).getD false

private theorem termSatisfying_of_mem {ι : Type*} [DecidableEq ι] (T : Term ι)
    (hcons : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁.1 = l₂.1 → l₁.2 = l₂.2) :
    ∀ l ∈ T, termSatisfying T l.1 = l.2 := by
  intro l hl
  have hlookup : T.lookup l.1 = some l.2 := by
    induction T with
    | nil => simp at hl
    | cons a rest ihT =>
      rcases List.mem_cons.1 hl with rfl | hl'
      · simp [List.lookup]
      · simp only [List.lookup]
        by_cases ha : (l.1 == a.1) = true
        · have heqa : l.1 = a.1 := beq_iff_eq.1 ha
          rw [ha]
          exact congrArg some
            (hcons a List.mem_cons_self l (List.mem_cons_of_mem _ hl') heqa.symm)
        · have haf : (l.1 == a.1) = false := Bool.eq_false_iff.2 ha
          rw [haf]
          exact ihT (fun a' ha' b' hb' =>
            hcons a' (List.mem_cons_of_mem _ ha') b' (List.mem_cons_of_mem _ hb')) hl'
  simp [termSatisfying, hlookup]

/-- A partial assignment `ρ` falsifies term `T` if some literal of `T` is fixed to its opposite. -/
private def termFalsifiedBy {ι : Type*} (T : Term ι) (ρ : PartialAssignment ι) : Prop :=
  ∃ l ∈ T, ρ l.1 = some (!l.2)

private theorem termFalsifiedBy_mono {ι : Type*} {T : Term ι} {ρ ρ' : PartialAssignment ι}
    (h : termFalsifiedBy T ρ) (he : ρ'.Extends ρ) : termFalsifiedBy T ρ' :=
  let ⟨l, hl, hρ⟩ := h; ⟨l, hl, he l.1 (!l.2) hρ⟩

private theorem termEval_fill_of_falsifiedBy {ι : Type*} {T : Term ι} {ρ : PartialAssignment ι}
    (h : termFalsifiedBy T ρ) (x : ι → Bool) : T.eval (ρ.fill x) = false := by
  obtain ⟨l, hl, hρ⟩ := h
  rw [Bool.eq_false_iff, ne_eq, Term.eval_eq_true_iff]
  intro hall
  have he := hall l hl
  rw [PartialAssignment.fill_of_eq_some hρ] at he
  cases l.2 <;> simp at he

/-- Grafting step for Håstad's inductive proof: if `T₁ :: F'` has decision tree complexity `≥ s`
under `override V₁ ρ_S ρ` (where `S ⊆ V₁` is nonempty with `#S < s`), then some falsifying
assignment `π` to `S` leaves `F'` with decision tree complexity `≥ s - #S`. -/
private theorem exists_falsifying_branch_dt_ge {ι : Type*} [Finite ι] [DecidableEq ι]
    {T₁ : Term ι} {F' : DNF ι} {s : ℕ}
    (σ : ι → Bool) (hσ : ∀ l ∈ T₁, σ l.1 = l.2)
    {S : Finset ι} (hSV : S ⊆ (T₁.map Prod.fst).toFinset) (hSs : #S < s)
    (ρ : PartialAssignment ι)
    (hdt : s ≤ DecisionTree.complexity fun x =>
      DNF.eval ((override (T₁.map Prod.fst).toFinset
        (fun i => if i ∈ S then none else some (σ i)) ρ).fill x) (T₁ :: F')) :
    ∃ π : {i // i ∈ S} → Bool,
      (∃ i : {i // i ∈ S}, π i ≠ σ i.1) ∧
      s - #S ≤ DecisionTree.complexity fun x =>
        DNF.eval (ρ.fill x) (dnfRestrictConst (T₁.map Prod.fst).toFinset
          (fun i => if h : i ∈ S then π ⟨i, h⟩ else σ i) F') := by
  classical
  set V₁ : Finset ι := (T₁.map Prod.fst).toFinset
  set ρS : PartialAssignment ι := fun i => if i ∈ S then none else some (σ i)
  by_contra hno
  push Not at hno
  have htr : ∀ π : {i // i ∈ S} → Bool, (∃ i : {i // i ∈ S}, π i ≠ σ i.1) →
      ∃ tr : DecisionTree ι Bool,
        tr.Computes (fun x =>
          DNF.eval ((override V₁ (fun i =>
            some (if h : i ∈ S then π ⟨i, h⟩ else σ i)) ρ).fill x) F') ∧
        tr.depth ≤ s - #S - 1 := by
    intro π hπ
    have hlt := hno π hπ
    obtain ⟨tr, hcomp, hdep⟩ := DecisionTree.exists_computes_depth_eq_complexity
      (fun x => DNF.eval (ρ.fill x) (dnfRestrictConst V₁
        (fun i => if h : i ∈ S then π ⟨i, h⟩ else σ i) F'))
    refine ⟨tr, fun x => (hcomp x).trans (eval_dnfRestrictConst V₁ _ F' ρ x), by omega⟩
  let branch (a : ι → Bool) : DecisionTree ι Bool :=
    if h : ∃ i : {i // i ∈ S}, a i.1 ≠ σ i.1 then
      (htr (fun i => a i.1) h).choose
    else DecisionTree.leaf true
  let T : DecisionTree ι Bool := DecisionTree.graft S.toList branch (fun _ => false)
  have hT_depth : T.depth ≤ s - 1 := by
    have hbd : ∀ a, (branch a).depth ≤ s - #S - 1 := by
      intro a
      dsimp only [branch]
      split_ifs with h
      · exact (htr (fun i => a i.1) h).choose_spec.2
      · simp
    calc T.depth ≤ S.toList.length + (s - #S - 1) := DecisionTree.depth_graft_le _ _ _ hbd
      _ = #S + (s - #S - 1) := by simp
      _ = s - 1 := by omega
  have hT_comp : T.Computes (fun x => DNF.eval ((override V₁ ρS ρ).fill x) (T₁ :: F')) := by
    intro x
    rw [DecisionTree.eval_graft]
    set a : ι → Bool := fun j => if j ∈ S.toList then x j else false
    have ha (i : {i // i ∈ S}) : a i.1 = x i.1 := by simp [a, i.2]
    dsimp only [branch]
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      have htr_comp := (htr (fun i => a i.1) ⟨i₀, hi₀⟩).choose_spec.1 x
      rw [htr_comp]
      have hfill_eq : (override V₁ (fun i => some (if h : i ∈ S then a i else σ i)) ρ).fill x =
          (override V₁ ρS ρ).fill x := by
        funext j
        by_cases hjV : j ∈ V₁
        · by_cases hjS : j ∈ S
          · rw [PartialAssignment.fill_of_eq_some (b := a j) (by simp [override, hjV, hjS]),
              PartialAssignment.fill_of_eq_none (by simp [override, ρS, hjV, hjS])]
            exact ha ⟨j, hjS⟩
          · rw [PartialAssignment.fill_of_eq_some (b := σ j) (by simp [override, hjV, hjS]),
              PartialAssignment.fill_of_eq_some (b := σ j) (by simp [override, ρS, hjV, hjS])]
        · cases hρj : ρ j with
          | none =>
            rw [PartialAssignment.fill_of_eq_none (by simp [override, hjV, hρj]),
              PartialAssignment.fill_of_eq_none (by simp [override, hjV, hρj])]
          | some b =>
            rw [PartialAssignment.fill_of_eq_some (b := b) (by simp [override, hjV, hρj]),
              PartialAssignment.fill_of_eq_some (b := b) (by simp [override, hjV, hρj])]
      dsimp only
      rw [hfill_eq, DNF.eval_cons]
      have hT₁_false : T₁.eval ((override V₁ ρS ρ).fill x) = false := by
        rw [Bool.eq_false_iff, ne_eq, Term.eval_eq_true_iff]
        intro hall
        have hi₀V : i₀.1 ∈ V₁ := hSV i₀.2
        obtain ⟨l, hlT₁, hli₀⟩ := List.mem_map.1 (List.mem_toFinset.1 hi₀V)
        have hlval : l.2 = σ i₀.1 := by rw [← hli₀]; exact (hσ l hlT₁).symm
        have heval := hall l hlT₁
        rw [hli₀, PartialAssignment.fill_of_eq_none (by simp [override, ρS, hi₀V, i₀.2]),
          hlval, ← ha i₀] at heval
        exact hi₀ heval
      rw [hT₁_false, Bool.false_or]
    · push Not at h
      rw [DecisionTree.eval_leaf, DNF.eval_cons]
      have hT₁_true : T₁.eval ((override V₁ ρS ρ).fill x) = true := by
        rw [Term.eval_eq_true_iff]
        intro l hl
        have hlV : l.1 ∈ V₁ := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
        by_cases hlS : l.1 ∈ S
        · rw [PartialAssignment.fill_of_eq_none (by simp [override, ρS, hlV, hlS])]
          rw [← ha ⟨l.1, hlS⟩, h ⟨l.1, hlS⟩, hσ l hl]
        · rw [PartialAssignment.fill_of_eq_some (b := σ l.1) (by simp [override, ρS, hlV, hlS]),
            hσ l hl]
      rw [hT₁_true, Bool.true_or]
  have hle := (DecisionTree.complexity_le_depth hT_comp).trans hT_depth
  omega

/-- **Håstad's inductive switching lemma** under any product distribution `R(p, q)` with
`m = min q (1 - q) > 0` and any `Extends`-closed conditioning event `E`. -/
private theorem hastad_inductive_dnf {ι : Type*} [Fintype ι]
    {t : ℕ} {p q m : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hm0 : 0 < m) (hmq : m ≤ q) (hm1q : m ≤ 1 - q) :
    ∀ (N : ℕ) (F : DNF ι), F.length ≤ N → (∀ T ∈ F, T.length ≤ t) →
      ∀ (s : ℕ) (E : PartialAssignment ι → Prop),
        (∀ ρ ρ', ρ'.Extends ρ → E ρ → E ρ') →
        restrictionProb p q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ∧ E ρ) ≤
          (5 * p * t / (2 * m)) ^ s * restrictionProb p q E := by
  classical
  intro N
  induction N with
  | zero =>
    intro F hlen _ s E _
    obtain rfl : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [pow_zero, one_mul]
      exact restrictionProb_mono hp0 hp1 hq0 hq1 fun _ h => h.2
    · have hzero : restrictionProb p q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) ([] : DNF ι)) ∧ E ρ) = 0 := by
        rw [restrictionProb_eq_sum]
        refine Finset.sum_eq_zero fun ρ _ => ?_
        split_ifs with hρ
        · exfalso
          have h0 : DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) ([] : DNF ι)) = 0 :=
            DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
          omega
        · rfl
      rw [hzero]
      exact mul_nonneg (by positivity) (restrictionProb_nonneg hp0 hp1 hq0 hq1 E)
  | succ N ih =>
    intro F hlen hwidth s E hE
    set α : ℝ := 5 * p * t / (2 * m)
    have hα0 : 0 ≤ α := by positivity
    -- Trivial cases: `s = 0`, `α ≥ 1`, `p = 0`, `t = 0`, or `F = []`
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [pow_zero, one_mul]
      exact restrictionProb_mono hp0 hp1 hq0 hq1 fun _ h => h.2
    by_cases hα1 : 1 ≤ α
    · calc restrictionProb p q _ ≤ restrictionProb p q E :=
            restrictionProb_mono hp0 hp1 hq0 hq1 fun _ h => h.2
        _ ≤ α ^ s * restrictionProb p q E :=
            le_mul_of_one_le_left (restrictionProb_nonneg hp0 hp1 hq0 hq1 E) (one_le_pow₀ hα1)
    push Not at hα1
    rcases eq_or_lt_of_le hp0 with rfl | hppos
    · have hzero : restrictionProb 0 q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ∧ E ρ) = 0 := by
        rw [restrictionProb_eq_sum]
        refine Finset.sum_eq_zero fun ρ _ => ?_
        split_ifs with hρ
        · by_cases hfree : ∃ i, ρ i = none
          · obtain ⟨i, hi⟩ := hfree
            rw [restrictionWeight_eq_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, coordWeight_none])
          · push Not at hfree
            exfalso
            have hconst : Function.IsConst (fun x => DNF.eval (ρ.fill x) F) := by
              intro x y
              dsimp only
              have hfeq : ρ.fill x = ρ.fill y := funext fun i => by
                obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hfree i)
                rw [PartialAssignment.fill_of_eq_some hb, PartialAssignment.fill_of_eq_some hb]
              rw [hfeq]
            have hdt := hρ.1
            rw [DecisionTree.complexity_eq_zero_iff.2 hconst] at hdt
            omega
        · rfl
      rw [hzero]
      exact mul_nonneg (by positivity) (restrictionProb_nonneg le_rfl hp1 hq0 hq1 E)
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hconst (ρ : PartialAssignment ι) :
          Function.IsConst (fun x => DNF.eval (ρ.fill x) F) := by
        intro x y
        suffices ∀ T ∈ F, T.eval (ρ.fill x) = T.eval (ρ.fill y) by
          rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
          exact exists_congr fun T => and_congr_right fun hT => by rw [this T hT]
        intro T hT
        obtain rfl : T = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hwidth T hT))
        rfl
      have hzero : restrictionProb p q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ∧ E ρ) = 0 := by
        rw [restrictionProb_eq_sum]
        refine Finset.sum_eq_zero fun ρ _ => ?_
        split_ifs with hρ
        · exfalso
          have hdt := hρ.1
          rw [DecisionTree.complexity_eq_zero_iff.2 (hconst ρ)] at hdt
          omega
        · rfl
      rw [hzero]
      exact mul_nonneg (by positivity) (restrictionProb_nonneg hp0 hp1 hq0 hq1 E)
    cases F with
    | nil =>
      exact ih [] (Nat.zero_le N) (fun _ h => by simp at h) s E hE
    | cons T₁ F' =>
      have hF'_len : F'.length ≤ N := by simp only [List.length_cons] at hlen; omega
      have hF'_w : ∀ T ∈ F', T.length ≤ t := fun T hT => hwidth T (List.mem_cons_of_mem _ hT)
      -- If `T₁` is contradictory, drop it and apply IH directly to `F'`.
      by_cases hcons : ∀ l₁ ∈ T₁, ∀ l₂ ∈ T₁, l₁.1 = l₂.1 → l₁.2 = l₂.2
      swap
      · push Not at hcons
        obtain ⟨l₁, hl₁, l₂, hl₂, heq1, hne2⟩ := hcons
        have hT₁_false (x : ι → Bool) : T₁.eval x = false := by
          rw [Bool.eq_false_iff, ne_eq, Term.eval_eq_true_iff]
          intro hall
          exact hne2 ((hall l₁ hl₁).symm.trans (heq1 ▸ hall l₂ hl₂))
        have heval (ρ : PartialAssignment ι) :
            (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) = (fun x => DNF.eval (ρ.fill x) F') :=
          funext fun x => by simp [DNF.eval_cons, hT₁_false]
        simpa only [heval] using ih F' hF'_len hF'_w s E hE
      -- `T₁` is consistent; partition `E` into `termFalsifiedBy T₁ ρ` and its complement.
      set V₁ : Finset ι := (T₁.map Prod.fst).toFinset
      have hV₁_le : #V₁ ≤ t :=
        (List.toFinset_card_le _).trans
          ((List.length_map _).le.trans (hwidth T₁ List.mem_cons_self))
      set σ : ι → Bool := termSatisfying T₁
      have hσ : ∀ l ∈ T₁, σ l.1 = l.2 := termSatisfying_of_mem T₁ hcons
      have hsplit_E : restrictionProb p q E =
          restrictionProb p q (fun ρ => termFalsifiedBy T₁ ρ ∧ E ρ) +
          restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
        rw [restrictionProb_eq_sum, restrictionProb_eq_sum, restrictionProb_eq_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases h1 : termFalsifiedBy T₁ ρ <;> by_cases h2 : E ρ <;> simp [h1, h2]
      have hsplit_lhs :
          restrictionProb p q (fun ρ =>
            s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧ E ρ) =
          restrictionProb p q (fun ρ =>
            s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
              (termFalsifiedBy T₁ ρ ∧ E ρ)) +
          restrictionProb p q (fun ρ =>
            s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
              (¬ termFalsifiedBy T₁ ρ ∧ E ρ)) := by
        rw [restrictionProb_eq_sum, restrictionProb_eq_sum, restrictionProb_eq_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases h0 : s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) <;>
          by_cases h1 : termFalsifiedBy T₁ ρ <;> by_cases h2 : E ρ <;> simp [h1, h2]
      -- Part A: `termFalsifiedBy T₁ ρ`
      have hPartA : restrictionProb p q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
            (termFalsifiedBy T₁ ρ ∧ E ρ)) ≤
          α ^ s * restrictionProb p q (fun ρ => termFalsifiedBy T₁ ρ ∧ E ρ) := by
        have heqA : restrictionProb p q (fun ρ =>
            s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
              (termFalsifiedBy T₁ ρ ∧ E ρ)) =
            restrictionProb p q (fun ρ =>
              s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F') ∧
                (termFalsifiedBy T₁ ρ ∧ E ρ)) := by
          rw [restrictionProb_eq_sum, restrictionProb_eq_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hfals : termFalsifiedBy T₁ ρ
          · have hfeq : (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) =
                fun x => DNF.eval (ρ.fill x) F' :=
              funext fun x => by simp [DNF.eval_cons, termEval_fill_of_falsifiedBy hfals x]
            rw [hfeq]
          · simp [hfals]
        rw [heqA]
        exact ih F' hF'_len hF'_w s (fun ρ => termFalsifiedBy T₁ ρ ∧ E ρ)
          (fun ρ ρ' h ⟨hf, he⟩ => ⟨termFalsifiedBy_mono hf h, hE ρ ρ' h he⟩)
      -- Part B: `¬ termFalsifiedBy T₁ ρ`, partitioned by `S = ρ.free ∩ V₁ ⊆ V₁`
      have hPartB : restrictionProb p q (fun ρ =>
          s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
            (¬ termFalsifiedBy T₁ ρ ∧ E ρ)) ≤
          α ^ s * restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
        have hm12 : m ≤ 1 / 2 := by linarith
        have hpmt : 5 * p * t ≤ 2 * m := by
          have : 5 * p * t / (2 * m) < 1 := hα1
          rw [div_lt_one (by positivity)] at this
          exact this.le
        have h1p : 0 < 1 - p := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast htpos
          nlinarith
        -- Decompose the LHS of Part B over nonempty `S ∈ V₁.powerset`
        let ρS (S : Finset ι) : PartialAssignment ι :=
          fun i => if i ∈ S then none else some (σ i)
        have hnotFals_iff (ρ : PartialAssignment ι) :
            ¬ termFalsifiedBy T₁ ρ ↔ ∀ i ∈ V₁, ρ i = ρS (ρ.free ∩ V₁) i := by
          constructor
          · intro hnf i hiV
            simp only [ρS, Finset.mem_inter, PartialAssignment.mem_free, hiV, and_true]
            cases hρi : ρ i with
            | none => simp
            | some b =>
              simp only [Option.some_ne_none, ↓reduceIte, Option.some.injEq]
              obtain ⟨l, hlT₁, hli⟩ := List.mem_map.1 (List.mem_toFinset.1 hiV)
              by_contra hne
              apply hnf
              refine ⟨l, hlT₁, ?_⟩
              rw [hli, hρi]
              have hbl : b = !l.2 := by
                have hσl := hσ l hlT₁
                rw [hli] at hσl
                cases hb : b <;> cases hl2 : l.2 <;> simp_all
              rw [hbl]
          · intro hall ⟨l, hlT₁, hρl⟩
            have hlV : l.1 ∈ V₁ := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlT₁, rfl⟩)
            have h := hall l.1 hlV
            simp only [ρS, Finset.mem_inter, PartialAssignment.mem_free, hlV, and_true, hρl,
              Option.some_ne_none, ↓reduceIte, Option.some.injEq] at h
            have := hσ l hlT₁
            cases l.2 <;> simp_all
        have hdecomp : restrictionProb p q (fun ρ =>
            s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
              (¬ termFalsifiedBy T₁ ρ ∧ E ρ)) ≤
            ∑ S ∈ V₁.powerset with S.Nonempty,
              restrictionProb p q (fun ρ =>
                (∀ i ∈ V₁, ρ i = ρS S i) ∧
                  (s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
                    E ρ)) := by
          simp_rw [restrictionProb_eq_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun ρ _ => ?_
          split_ifs with hρ
          · obtain ⟨hdt, hnf, hEρ⟩ := hρ
            set S := ρ.free ∩ V₁
            have hSsub : S ⊆ V₁ := Finset.inter_subset_right
            have hSmatch : ∀ i ∈ V₁, ρ i = ρS S i := (hnotFals_iff ρ).1 hnf
            have hSne : S.Nonempty := by
              by_contra hSemp
              rw [Finset.not_nonempty_iff_eq_empty] at hSemp
              have hT₁_true (x : ι → Bool) : T₁.eval (ρ.fill x) = true := by
                rw [Term.eval_eq_true_iff]
                intro l hl
                have hlV : l.1 ∈ V₁ := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
                have h := hSmatch l.1 hlV
                simp only [ρS, hSemp, Finset.notMem_empty, ↓reduceIte] at h
                rw [PartialAssignment.fill_of_eq_some h, hσ l hl]
              have hconst : Function.IsConst (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) :=
                fun x y => by simp [DNF.eval_cons, hT₁_true]
              rw [DecisionTree.complexity_eq_zero_iff.2 hconst] at hdt
              omega
            have hmem : S ∈ V₁.powerset.filter Finset.Nonempty :=
              Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSsub, hSne⟩
            have hsingle := Finset.single_le_sum (f := fun T : Finset ι =>
                if (∀ i ∈ V₁, ρ i = ρS T i) ∧
                    (s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧ E ρ)
                then restrictionWeight p q ρ else 0)
              (fun _ _ => by
                split_ifs
                · exact restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ
                · exact le_rfl) hmem
            have hval : (if (∀ i ∈ V₁, ρ i = ρS S i) ∧
                (s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧ E ρ)
                then restrictionWeight p q ρ else 0) = restrictionWeight p q ρ :=
              ite_eq_left_iff.2 fun h => (h ⟨hSmatch, hdt, hEρ⟩).elim
            exact hval.symm.le.trans hsingle
          · exact Finset.sum_nonneg fun _ _ => by
              split_ifs
              · exact restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ
              · exact le_rfl
        -- Bound each `S`-term by `(p / ((1 - p) * m)) ^ #S * (2^#S - 1) * (α^s / α^#S) * Pr[...]`
        have hS_bound : ∀ S ∈ V₁.powerset.filter Finset.Nonempty,
            restrictionProb p q (fun ρ =>
              (∀ i ∈ V₁, ρ i = ρS S i) ∧
                (s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧ E ρ)) ≤
              (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) *
                restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
          intro S hS
          obtain ⟨hSsub, hSne⟩ := Finset.mem_filter.1 hS
          rw [Finset.mem_powerset] at hSsub
          rw [restrictionProb_eq_on_finset p q V₁ (ρS S)]
          set E' : PartialAssignment ι → Prop := fun ρ => E (override V₁ (ρS S) ρ)
          have hE' : ∀ ρ ρ', ρ'.Extends ρ → E' ρ → E' ρ' :=
            fun ρ ρ' h => hE _ _ (override_extends V₁ (ρS S) h)
          -- Step 1: weight ratio between `ρS S` and `fun i => some (σ i)` on `V₁`
          have hwt_ratio : ∏ i ∈ V₁, coordWeight p q (ρS S i) ≤
              (p / ((1 - p) * m)) ^ #S * ∏ i ∈ V₁, coordWeight p q (some (σ i)) := by
            have hpoint (i : ι) (hi : i ∈ V₁) :
                coordWeight p q (ρS S i) ≤
                  (if i ∈ S then p / ((1 - p) * m) else 1) *
                    coordWeight p q (some (σ i)) := by
              by_cases hiS : i ∈ S
              · simp only [ρS, hiS, ↓reduceIte, coordWeight_none]
                have hcw : (1 - p) * m ≤ coordWeight p q (some (σ i)) := by
                  cases σ i <;>
                    simp only [coordWeight_some_false, coordWeight_some_true] <;> nlinarith
                have hpos : 0 < (1 - p) * m := by positivity
                calc p = p / ((1 - p) * m) * ((1 - p) * m) := by field_simp
                  _ ≤ p / ((1 - p) * m) * coordWeight p q (some (σ i)) :=
                      mul_le_mul_of_nonneg_left hcw (by positivity)
              · simp [ρS, hiS]
            calc ∏ i ∈ V₁, coordWeight p q (ρS S i)
                ≤ ∏ i ∈ V₁, ((if i ∈ S then p / ((1 - p) * m) else 1) *
                    coordWeight p q (some (σ i))) := by
                  gcongr with i hi
                  · intro j _; exact coordWeight_nonneg hp0 hp1 hq0 hq1 _
                  · exact hpoint i hi
              _ = (∏ i ∈ V₁, if i ∈ S then p / ((1 - p) * m) else 1) *
                    ∏ i ∈ V₁, coordWeight p q (some (σ i)) := Finset.prod_mul_distrib
              _ = (p / ((1 - p) * m)) ^ #S * ∏ i ∈ V₁, coordWeight p q (some (σ i)) := by
                  congr 1
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
                  congr 1
                  have hfilt : V₁.filter (· ∈ S) = S := by
                    ext i; simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
                  rw [hfilt]
          -- Step 2: `(∏_{V₁} w(σ)) * Pr[E'] ≤ Pr[¬termFalsifiedBy T₁ ∧ E]`
          have hdenom : (∏ i ∈ V₁, coordWeight p q (some (σ i))) * restrictionProb p q E' ≤
              restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
            have hE'_le : restrictionProb p q E' ≤
                restrictionProb p q (fun ρ => E (override V₁ (fun i => some (σ i)) ρ)) := by
              refine restrictionProb_mono hp0 hp1 hq0 hq1 fun ρ hρ => hE _ _ (fun i b hi => ?_) hρ
              simp only [override] at hi ⊢
              by_cases hiV : i ∈ V₁
              · simp only [hiV, ↓reduceIte, ρS] at hi ⊢
                by_cases hiS : i ∈ S
                · simp [hiS] at hi
                · simpa [hiS] using hi
              · simpa [hiV] using hi
            calc (∏ i ∈ V₁, coordWeight p q (some (σ i))) * restrictionProb p q E'
                ≤ (∏ i ∈ V₁, coordWeight p q (some (σ i))) *
                    restrictionProb p q (fun ρ => E (override V₁ (fun i => some (σ i)) ρ)) :=
                  mul_le_mul_of_nonneg_left hE'_le
                    (Finset.prod_nonneg fun i _ => coordWeight_nonneg hp0 hp1 hq0 hq1 _)
              _ = restrictionProb p q (fun ρ => (∀ i ∈ V₁, ρ i = some (σ i)) ∧ E ρ) :=
                  (restrictionProb_eq_on_finset p q V₁ (fun i => some (σ i)) E).symm
              _ ≤ restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
                  refine restrictionProb_mono hp0 hp1 hq0 hq1 fun ρ ⟨hmatch, hEρ⟩ => ⟨?_, hEρ⟩
                  rintro ⟨l, hlT₁, hρl⟩
                  have hlV : l.1 ∈ V₁ := List.mem_toFinset.2 (List.mem_map.2 ⟨l, hlT₁, rfl⟩)
                  have hm := hmatch l.1 hlV
                  rw [hρl, Option.some.injEq, hσ l hlT₁] at hm
                  cases l.2 <;> simp at hm
          -- Step 3: bound restricted probability by `(2^#S - 1) * (α^s / α^#S) * Pr[E']`
          have hinner : restrictionProb p q (fun ρ =>
              s ≤ DecisionTree.complexity (fun x =>
                DNF.eval ((override V₁ (ρS S) ρ).fill x) (T₁ :: F')) ∧ E' ρ) ≤
              ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) * restrictionProb p q E' := by
            have hαpos : 0 < α := by positivity
            have hS1 : 1 ≤ #S := Finset.card_pos.2 hSne
            have h2S : (1 : ℝ) ≤ (2 : ℝ) ^ #S - 1 := by
              have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ #S := pow_le_pow_right₀ (by norm_num) hS1
              linarith
            by_cases hSs : #S < s
            · -- Union bound over the `2^#S - 1` falsifying assignments `π` to `S`
              set Fals : Finset ({i // i ∈ S} → Bool) :=
                Finset.univ.filter fun π => ∃ i : {i // i ∈ S}, π i ≠ σ i.1
              have hFals_card : (#Fals : ℝ) = (2 : ℝ) ^ #S - 1 := by
                have hcompl : Fals = Finset.univ.erase (fun i : {i // i ∈ S} => σ i.1) := by
                  ext π
                  simp only [Fals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                    ne_eq, funext_iff, not_forall, and_true]
                rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
                have h1 : 1 ≤ 2 ^ #S := Nat.one_le_two_pow
                rw [Nat.cast_sub h1]
                push_cast
                rfl
              have hunion : restrictionProb p q (fun ρ =>
                  s ≤ DecisionTree.complexity (fun x =>
                    DNF.eval ((override V₁ (ρS S) ρ).fill x) (T₁ :: F')) ∧ E' ρ) ≤
                  ∑ π ∈ Fals, restrictionProb p q (fun ρ =>
                    s - #S ≤ DecisionTree.complexity (fun x =>
                      DNF.eval (ρ.fill x) (dnfRestrictConst V₁
                        (fun i => if h : i ∈ S then π ⟨i, h⟩ else σ i) F')) ∧
                      E' ρ) := by
                simp_rw [restrictionProb_eq_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun ρ _ => ?_
                split_ifs with hρ
                · obtain ⟨hdt, hE'ρ⟩ := hρ
                  obtain ⟨π, hπf, hπdt⟩ := exists_falsifying_branch_dt_ge σ hσ hSsub hSs ρ hdt
                  have hmem : π ∈ Fals := Finset.mem_filter.2 ⟨Finset.mem_univ _, hπf⟩
                  have hsingle := Finset.single_le_sum (f := fun π' : {i // i ∈ S} → Bool =>
                      if s - #S ≤ DecisionTree.complexity (fun x =>
                          DNF.eval (ρ.fill x) (dnfRestrictConst V₁
                            (fun i => if h : i ∈ S then π' ⟨i, h⟩ else σ i) F')) ∧ E' ρ
                      then restrictionWeight p q ρ else 0)
                    (fun _ _ => by
                      split_ifs
                      · exact restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ
                      · exact le_rfl) hmem
                  have hval : (if s - #S ≤ DecisionTree.complexity (fun x =>
                      DNF.eval (ρ.fill x) (dnfRestrictConst V₁
                        (fun i => if h : i ∈ S then π ⟨i, h⟩ else σ i) F')) ∧ E' ρ
                      then restrictionWeight p q ρ else 0) = restrictionWeight p q ρ :=
                    ite_eq_left_iff.2 fun h => (h ⟨hπdt, hE'ρ⟩).elim
                  exact hval.symm.le.trans hsingle
                · exact Finset.sum_nonneg fun _ _ => by
                    split_ifs
                    · exact restrictionWeight_nonneg hp0 hp1 hq0 hq1 ρ
                    · exact le_rfl
              have hαpow : α ^ (s - #S) = α ^ s / α ^ #S := by
                rw [eq_div_iff (pow_ne_zero #S hαpos.ne'), ← pow_add, Nat.sub_add_cancel hSs.le]
              calc restrictionProb p q _ ≤ ∑ π ∈ Fals,
                      restrictionProb p q (fun ρ =>
                        s - #S ≤ DecisionTree.complexity (fun x =>
                          DNF.eval (ρ.fill x) (dnfRestrictConst V₁
                            (fun i => if h : i ∈ S then π ⟨i, h⟩ else σ i) F')) ∧
                          E' ρ) := hunion
                _ ≤ ∑ _π ∈ Fals, (α ^ (s - #S) * restrictionProb p q E') :=
                    Finset.sum_le_sum fun π _ =>
                      ih _ ((length_dnfRestrictConst_le _ _ _).trans hF'_len)
                        (term_length_dnfRestrictConst_le _ _ hF'_w) (s - #S) E' hE'
                _ = (#Fals : ℝ) * (α ^ (s - #S) * restrictionProb p q E') := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) * restrictionProb p q E' := by
                    rw [hFals_card, hαpow]; ring
            · -- `#S ≥ s`: `1 ≤ α^s / α^#S` since `0 < α < 1`, and `1 ≤ 2^#S - 1`
              have hsS : s ≤ #S := Nat.le_of_not_lt hSs
              have hdiv1 : 1 ≤ α ^ s / α ^ #S := by
                rw [one_le_div (pow_pos hαpos #S)]
                exact pow_le_pow_of_le_one hαpos.le hα1.le hsS
              have hcoef : 1 ≤ ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) :=
                one_le_mul_of_one_le_of_one_le h2S hdiv1
              calc restrictionProb p q _ ≤ restrictionProb p q E' :=
                    restrictionProb_mono hp0 hp1 hq0 hq1 fun _ h => h.2
                _ ≤ ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) * restrictionProb p q E' :=
                    le_mul_of_one_le_left (restrictionProb_nonneg hp0 hp1 hq0 hq1 E') hcoef
          calc (∏ i ∈ V₁, coordWeight p q (ρS S i)) *
                restrictionProb p q (fun ρ =>
                  s ≤ DecisionTree.complexity (fun x =>
                    DNF.eval ((override V₁ (ρS S) ρ).fill x) (T₁ :: F')) ∧ E' ρ)
              ≤ ((p / ((1 - p) * m)) ^ #S * ∏ i ∈ V₁, coordWeight p q (some (σ i))) *
                  (((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) * restrictionProb p q E') :=
                mul_le_mul hwt_ratio hinner
                  (restrictionProb_nonneg hp0 hp1 hq0 hq1 _)
                  (mul_nonneg (by positivity)
                    (Finset.prod_nonneg fun i _ => coordWeight_nonneg hp0 hp1 hq0 hq1 _))
            _ = (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) *
                  ((∏ i ∈ V₁, coordWeight p q (some (σ i))) * restrictionProb p q E') := by ring
            _ ≤ (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) *
                  restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
                have h2S : 0 ≤ (2 : ℝ) ^ #S - 1 := by
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ #S := one_le_pow₀ (by norm_num)
                  linarith
                exact mul_le_mul_of_nonneg_left hdenom (by positivity)
        -- Sum over nonempty `S ⊆ V₁` and apply `hastad_algebra_le_one`
        set r : ℝ := p / ((1 - p) * m * α)
        have hr0 : 0 ≤ r := by positivity
        have hsum_eq : ∑ S ∈ V₁.powerset with S.Nonempty,
            (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) =
            α ^ s * ((1 + 2 * r) ^ #V₁ - (1 + r) ^ #V₁) := by
          have hterm (S : Finset ι) :
              (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) =
                α ^ s * ((2 * r) ^ #S - r ^ #S) := by
            have hαne : α ≠ 0 := by positivity
            have h1pne : 1 - p ≠ 0 := h1p.ne'
            have hmne : m ≠ 0 := hm0.ne'
            have hr_eq : p / ((1 - p) * m) = r * α := by
              simp only [r]
              field_simp [hαne, h1pne, hmne]
            rw [hr_eq, mul_pow, mul_pow]
            field_simp [hαne]
          have hfull : ∑ S ∈ V₁.powerset with S.Nonempty, ((2 * r) ^ #S - r ^ #S) =
              ∑ S ∈ V₁.powerset, ((2 * r) ^ #S - r ^ #S) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : S.Nonempty
            · simp [hS]
            · rw [Finset.not_nonempty_iff_eq_empty] at hS
              simp [hS]
          calc ∑ S ∈ V₁.powerset with S.Nonempty,
                (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S)
              = ∑ S ∈ V₁.powerset with S.Nonempty, α ^ s * ((2 * r) ^ #S - r ^ #S) :=
                Finset.sum_congr rfl fun S _ => hterm S
            _ = α ^ s * ∑ S ∈ V₁.powerset with S.Nonempty, ((2 * r) ^ #S - r ^ #S) := by
                rw [← Finset.mul_sum]
            _ = α ^ s * ∑ S ∈ V₁.powerset, ((2 * r) ^ #S - r ^ #S) := by rw [hfull]
            _ = α ^ s * ((1 + 2 * r) ^ #V₁ - (1 + r) ^ #V₁) := by
                rw [Finset.sum_sub_distrib, sum_powerset_pow_card, sum_powerset_pow_card]
        have halg : (1 + 2 * r) ^ #V₁ - (1 + r) ^ #V₁ ≤ 1 :=
          (pow_two_mul_sub_pow_mono hr0 hV₁_le).trans
            (hastad_algebra_le_one htpos hppos hm0 hm12 hpmt)
        calc restrictionProb p q (fun ρ =>
              s ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) (T₁ :: F')) ∧
                (¬ termFalsifiedBy T₁ ρ ∧ E ρ))
            ≤ ∑ S ∈ V₁.powerset with S.Nonempty,
                (p / ((1 - p) * m)) ^ #S * ((2 : ℝ) ^ #S - 1) * (α ^ s / α ^ #S) *
                  restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) :=
              hdecomp.trans (Finset.sum_le_sum hS_bound)
          _ = (α ^ s * ((1 + 2 * r) ^ #V₁ - (1 + r) ^ #V₁)) *
                restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by
              rw [← Finset.sum_mul, hsum_eq]
          _ ≤ (α ^ s * 1) * restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left halg (by positivity))
                (restrictionProb_nonneg hp0 hp1 hq0 hq1 _)
          _ = α ^ s * restrictionProb p q (fun ρ => ¬ termFalsifiedBy T₁ ρ ∧ E ρ) := by rw [mul_one]
      rw [hsplit_lhs, hsplit_E, mul_add]
      exact add_le_add hPartA hPartB

/-! ### Biased and Unbiased Håstad Switching Lemmas -/

/-- **`q`-biased `p`-restriction switching lemma**: under the `q`-biased
`p`-restriction `R_{p, q}` (`*` w.p. `p`, `1` w.p. `(1 - p) q`, `0` w.p. `(1 - p)(1 - q)`, which
is `restrictionProb p (1 - q)`), for `0 ≤ p ≤ 1`, `0 < q ≤ 1/2`, and any `k`-DNF `f`,
`Pr[DT_depth(f|_ρ) ≥ t] ≤ (5 p k / (2 q)) ^ t`. -/
theorem biased_switching_lemma {ι : Type*} [Fintype ι]
    {k t : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    {f : (ι → Bool) → Bool} (hf : IsSDNF k f) :
    restrictionProb p (1 - q) (fun ρ =>
      t ≤ DecisionTree.complexity (fun x => f (ρ.fill x))) ≤
      (5 * p * k / (2 * q)) ^ t := by
  classical
  obtain ⟨F, hFk, hFe⟩ := hf
  have heq : (fun ρ : PartialAssignment ι =>
      t ≤ DecisionTree.complexity (fun x => f (ρ.fill x))) =
      fun ρ => t ≤ DecisionTree.complexity (fun x => DNF.eval (ρ.fill x) F) ∧ True := by
    funext ρ
    simp only [and_true]
    have hfun : (fun x => DNF.eval (ρ.fill x) F) = fun x => f (ρ.fill x) := funext fun x => hFe _
    rw [hfun]
  rw [heq]
  have h := hastad_inductive_dnf (q := 1 - q) hp0 hp1 (by linarith) (by linarith) hq0 (by linarith)
    (by linarith) F.length F le_rfl hFk t (fun _ => True) (fun _ _ _ _ => trivial)
  simpa only [restrictionProb_true, mul_one] using h

/-- **Håstad's Switching Lemma (decision-tree depth form)**: for any `t`-DNF
or `t`-CNF `f` and `p ∈ [0, 1]`, under `ρ ∈ R(p, 1/2)`,
`Pr[DT_depth(f|_ρ) ≥ s] ≤ (5 p t) ^ s`. -/
theorem hastad_switching_lemma_dt_dnf {ι : Type*} [Fintype ι]
    {t s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → Bool} (hf : IsSDNF t f) :
    restrictionProb p (1 / 2) (fun ρ =>
      s ≤ DecisionTree.complexity (fun x => f (ρ.fill x))) ≤
      (5 * p * t) ^ s := by
  have h := biased_switching_lemma (t := s) hp0 hp1 (q := 1 / 2) (by norm_num) le_rfl hf
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h5 : 5 * p * (t : ℝ) / (2 * (1 / 2)) = 5 * p * t := by ring
  rwa [h12, h5] at h

/-- **Håstad's Switching Lemma (decision-tree depth form for `t`-CNF)**: for any `t`-CNF `f` and
`p ∈ [0, 1]`, under `ρ ∈ R(p, 1/2)`, `Pr[DT_depth(f|_ρ) ≥ s] ≤ (5 p t) ^ s`. -/
theorem hastad_switching_lemma_dt_cnf {ι : Type*} [Fintype ι]
    {t s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → Bool} (hf : IsTCNF t f) :
    restrictionProb p (1 / 2) (fun ρ =>
      s ≤ DecisionTree.complexity (fun x => f (ρ.fill x))) ≤
      (5 * p * t) ^ s := by
  have h := hastad_switching_lemma_dt_dnf hp0 hp1 hf.not_isSDNF (s := s)
  have heq : (fun ρ : PartialAssignment ι =>
      s ≤ DecisionTree.complexity (fun x => !f (ρ.fill x))) =
      fun ρ => s ≤ DecisionTree.complexity (fun x => f (ρ.fill x)) := by
    funext ρ
    rw [DecisionTree.complexity_not]
  rwa [heq] at h

/-- **Håstad's Switching Lemma**: let `f` be a Boolean function
expressible as a `t`-CNF; then for every `s : ℕ` (in particular `s ≥ 1`) and `p ∈ [0, 1]`,
`Pr_{ρ ∈ R(p, 1/2)}[f|_ρ is not an s-DNF] ≤ (5 p t) ^ s`. -/
theorem hastad_switching_lemma {ι : Type*} [Fintype ι]
    {t s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → Bool} (hf : IsTCNF t f) :
    restrictionProb p (1 / 2) (fun ρ => ¬ IsSDNF s (fun x => f (ρ.fill x))) ≤
      (5 * p * t) ^ s := by
  classical
  refine (restrictionProb_mono hp0 hp1 (by norm_num) (by norm_num) fun ρ hbad => ?_).trans
    (hastad_switching_lemma_dt_cnf hp0 hp1 hf (s := s))
  by_contra hlt
  push Not at hlt
  obtain ⟨tr, htr, hdep⟩ := DecisionTree.exists_computes_depth_eq_complexity
    (fun x => f (ρ.fill x))
  exact hbad ⟨tr.toDNF, fun T hT => (DecisionTree.length_le_depth_of_mem_toDNF hT).trans
    (by omega), fun x => (DecisionTree.eval_toDNF tr x).trans (htr x)⟩

/-! ### Threshold function DNF/CNF width -/

/-- The threshold function `Th_k^n` is a `k`-DNF. -/
theorem threshold_isSDNF (n k : ℕ) : IsSDNF k (threshold n k) := by
  classical
  let D : DNF (Fin n) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).toList.map fun S =>
      S.toList.map fun i => (i, true)
  refine ⟨D, fun T hT => ?_, fun x => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
    have hcard := (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hS)).2
    simp [hcard]
  · rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, threshold_eq_true_iff]
    constructor
    · rintro ⟨T, hT, hTe⟩
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
      have hcard := (Finset.mem_powersetCard.1 (Finset.mem_toList.1 hS)).2
      rw [Term.eval_eq_true_iff] at hTe
      have hsub : S ⊆ Finset.univ.filter fun i => x i = true := by
        intro i hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        exact hTe (i, true) (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩)
      rw [← hcard]
      exact Finset.card_le_card hsub
    · intro hwt
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hwt
      refine ⟨S.toList.map fun i => (i, true),
        List.mem_map.2 ⟨S, Finset.mem_toList.2
          (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hScard⟩), rfl⟩,
        (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      exact (Finset.mem_filter.1 (hSsub (Finset.mem_toList.1 hi))).2

/-- The threshold function `Th_k^n` is an `(n - k + 1)`-CNF for `k ≤ n`. -/
theorem threshold_isTCNF {n k : ℕ} (hkn : k ≤ n) :
    IsTCNF (n - k + 1) (threshold n k) := by
  classical
  have hneg : (fun x : BitString n => !threshold n k x) =
      fun x => threshold n (n - k + 1) (fun i => !x i) := by
    funext x
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, threshold_eq_true_iff,
      threshold_eq_true_iff, weight_not, Fintype.card_fin]
    have hle := weight_le_length x
    omega
  obtain ⟨D, hDw, hDe⟩ := threshold_isSDNF n (n - k + 1)
  let φ : CNF (Fin n) := D.map fun T => T.map fun l => (l.1, l.2)
  refine ⟨φ, fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hc
    simpa using hDw T hT
  · have h1 := congrFun hneg x
    have h2 : DNF.eval (fun i => !x i) D = !threshold n k x := (hDe _).trans h1.symm
    have h3 : CNF.eval x φ = !DNF.eval (fun i => !x i) D := by
      rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, CNF.eval_eq_true_iff,
        DNF.eval_eq_true_iff]
      push Not
      constructor
      · intro h T hT
        rw [ne_eq, Term.eval_eq_true_iff]
        push Not
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ _).1
          (h _ (List.mem_map.2 ⟨T, hT, rfl⟩))
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        refine ⟨l', hl', ?_⟩
        cases hxl : x l'.1 <;> cases hl2 : l'.2 <;> simp_all
      · intro h c hc
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hc
        have hTf := h T hT
        rw [ne_eq, Term.eval_eq_true_iff] at hTf
        push Not at hTf
        obtain ⟨l, hl, hne⟩ := hTf
        refine (Clause.eval_eq_true_iff _ _).2 ⟨(l.1, l.2),
          List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
        cases hxl : x l.1 <;> cases hl2 : l.2 <;> simp_all
    rw [h3, h2, Bool.not_not]

/-- For every `1 ≤ k ≤ n`, the threshold function `Th_k^n` cannot be written as an
`(n - k)`-CNF (its exact minimum CNF width is `n - k + 1`). -/
theorem threshold_not_isTCNF_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ¬ IsTCNF (n - k) (threshold n k) := by
  classical
  rintro ⟨φ, hφw, hφe⟩
  -- Pick an input `x₀` of weight `k - 1` (so `Th_k^n(x₀) = false`)
  obtain ⟨S₀, -, hS₀card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k - 1) (by simp; omega)
  let x₀ : BitString n := fun i => decide (i ∈ S₀)
  have hx₀_wt : weight x₀ = k - 1 := by
    simp only [weight, x₀, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hS₀card
  have hx₀_false : CNF.eval x₀ φ = false := by
    rw [hφe, Bool.eq_false_iff, ne_eq, threshold_eq_true_iff, hx₀_wt]; omega
  -- Some clause `c ∈ φ` is falsified by `x₀`
  have ⟨c, hcφ, hcx₀⟩ : ∃ c ∈ φ, c.eval x₀ = false := by
    by_contra hall
    push Not at hall
    have : CNF.eval x₀ φ = true := (CNF.eval_eq_true_iff _ _).2 fun c hc =>
      Bool.eq_true_of_not_eq_false (hall c hc)
    rw [hx₀_false] at this
    exact Bool.noConfusion this
  -- Every variable `i ∉ S₀` (there are `n - k + 1` of them) must appear in `c`; otherwise
  -- flipping `x₀` at `i` raises weight to `k` while keeping `c` false!
  have hsub : S₀ᶜ ⊆ (c.map Prod.fst).toFinset := by
    intro i hi
    by_contra hic
    let x₁ : BitString n := Function.update x₀ i true
    have hcx₁ : c.eval x₁ = false := by
      rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
      rintro ⟨l, hl, hle⟩
      have hli : l.1 ≠ i := fun h => hic (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, h⟩))
      simp only [x₁, Function.update_of_ne hli] at hle
      have htrue : c.eval x₀ = true := (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, hle⟩
      rw [hcx₀] at htrue
      exact Bool.noConfusion htrue
    have hφx₁ : CNF.eval x₁ φ = false := by
      rw [Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff]
      intro hall
      have := hall c hcφ
      rw [hcx₁] at this
      exact Bool.noConfusion this
    have hx₁_wt : weight x₁ = k := by
      have hiS₀ : i ∉ S₀ := Finset.mem_compl.1 hi
      have hfilt : Finset.univ.filter (fun j => x₁ j = true) = insert i S₀ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, x₁, x₀]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [weight, hfilt, Finset.card_insert_of_notMem hiS₀, hS₀card]
      omega
    have hth : threshold n k x₁ = true := threshold_eq_true_iff.2 hx₁_wt.ge
    rw [hφe, hth] at hφx₁
    exact Bool.noConfusion hφx₁
  have hcard_le : n - (k - 1) ≤ c.length := by
    calc n - (k - 1) = #S₀ᶜ := by rw [Finset.card_compl, Fintype.card_fin, hS₀card]
      _ ≤ #(c.map Prod.fst).toFinset := Finset.card_le_card hsub
      _ ≤ (c.map Prod.fst).length := List.toFinset_card_le _
      _ = c.length := List.length_map _
  have := hφw c hcφ
  omega


end CslibFrontier.Computability.DecisionTree
