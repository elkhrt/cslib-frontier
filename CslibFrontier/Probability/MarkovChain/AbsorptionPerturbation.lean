module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Matrix-Tree Theorem and Markov Absorption Perturbation

This module proves the directed Matrix-Tree Theorem and Cramer's rule forest expansion for
absorbing finite-state Markov chains, and derives the Dwork–Stockmeyer multiplicative perturbation
bound on absorption probabilities.

## Main definitions

* `CslibFrontier.Probability.MarkovChain.stepFun`: extension of a functional graph `f : V → V ⊕ A`
  to `V ⊕ A` with absorbing states `A`.
* `CslibFrontier.Probability.MarkovChain.IsAcyclic`: predicate that every transient vertex reaches
  `A`.
* `CslibFrontier.Probability.MarkovChain.EndsAt`: predicate that a vertex reaches a specific `a :
  A`.
* `CslibFrontier.Probability.MarkovChain.absorbProbAt`: `t`-step absorption probability.
* `CslibFrontier.Probability.MarkovChain.absorbProb`: limiting absorption probability `⨆ t`.
* `CslibFrontier.Probability.MarkovChain.CanReachAbs`: positive-probability reachability of `A`.

## Main results

* `CslibFrontier.Probability.MarkovChain.det_one_sub_eq_sum_forests`: the Directed Matrix-Tree
  Theorem: `det (1 - Q) = ∑ f ∈ acyclic, ∏ u, P u (f u)`.
* `CslibFrontier.Probability.MarkovChain.det_updateCol_eq_sum_forests_to`: Cramer's rule forest
  expansion for `det ((1 - Q).updateCol u₀ (fun u => P u (Sum.inr a₀)))`.
* `CslibFrontier.Probability.MarkovChain.absorbProb_eq_ratio`: when every state in `V` can reach
  `A`,
  `absorbProb P u a = (∑ f ∈ acyclicTo u a, w(f)) / (∑ f ∈ acyclic, w(f))`.
-/

public section

namespace CslibFrontier.Probability.MarkovChain

open scoped BigOperators
open Matrix Finset

variable {V A : Type*}

/-- Extend a functional graph `f : V → V ⊕ A` to `V ⊕ A` by fixing absorbing states `A`. -/
def stepFun (f : V → V ⊕ A) : V ⊕ A → V ⊕ A
  | Sum.inl v => f v
  | Sum.inr a => Sum.inr a

/-- A functional graph `f : V → V ⊕ A` is acyclic (a spanning forest rooted in `A`) if every
vertex in `V` reaches `A` in finitely many steps. -/
def IsAcyclic (f : V → V ⊕ A) : Prop :=
  ∀ v : V, ∃ k : ℕ, ((stepFun f)^[k] (Sum.inl v)).isRight

/-- `EndsAt f v a` holds if iterating `stepFun f` from `v` reaches absorbing state `a`. -/
def EndsAt (f : V → V ⊕ A) (v : V) (a : A) : Prop :=
  ∃ k : ℕ, (stepFun f)^[k] (Sum.inl v) = Sum.inr a

/-- Edge-weight product of a functional graph `f : V → V ⊕ A` under kernel `P`. -/
@[expose] def forestWeight (P : V → V ⊕ A → ℝ) [Fintype V] (f : V → V ⊕ A) : ℝ :=
  ∏ u : V, P u (f u)

/-- Finite-horizon `t`-step absorption probability from `u` into `a`. -/
@[expose] def absorbProbAt [Fintype V] (P : V → V ⊕ A → ℝ) : ℕ → V → A → ℝ
  | 0, _, _ => 0
  | t + 1, u, a => P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProbAt P t v a

/-- Limiting absorption probability `⨆ t, absorbProbAt P t u a`. -/
@[expose] noncomputable def absorbProb [Fintype V] (P : V → V ⊕ A → ℝ) (u : V) (a : A) : ℝ :=
  ⨆ t : ℕ, absorbProbAt P t u a

/-- Reachability of an absorbing state via positive-probability edges. -/
@[expose] def CanReachAbs (P : V → V ⊕ A → ℝ) (u : V) : Prop :=
  ∃ v : V, Relation.ReflTransGen (fun x y => 0 < P x (Sum.inl y)) u v ∧
    ∃ a : A, 0 < P v (Sum.inr a)

theorem absorbProbAt_nonneg [Fintype V] {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (t : ℕ) (u : V) (a : A) : 0 ≤ absorbProbAt P t u a := by
  induction t generalizing u with
  | zero => exact le_rfl
  | succ t ih =>
    exact add_nonneg (hnn u (Sum.inr a))
      (Finset.sum_nonneg fun v _ => mul_nonneg (hnn u (Sum.inl v)) (ih v))

theorem absorbProbAt_mono [Fintype V] {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (u : V) (a : A) : Monotone (fun t => absorbProbAt P t u a) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t generalizing u with
  | zero =>
    simp only [absorbProbAt]
    exact add_nonneg (hnn u (Sum.inr a))
      (Finset.sum_nonneg fun v _ => mul_nonneg (hnn u (Sum.inl v)) le_rfl)
  | succ t ih =>
    simp only [absorbProbAt]
    gcongr with v
    · exact hnn u (Sum.inl v)
    · exact ih v

theorem absorbProbAt_le_one [Fintype V] [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1)
    (t : ℕ) (u : V) (a : A) : absorbProbAt P t u a ≤ 1 := by
  induction t generalizing u with
  | zero => simp [absorbProbAt]
  | succ t ih =>
    simp only [absorbProbAt]
    calc
      P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProbAt P t v a
        ≤ P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * 1 := by
          gcongr with v
          · exact hnn u (Sum.inl v)
          · exact ih v
      _ = P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) := by simp
      _ ≤ (∑ b : A, P u (Sum.inr b)) + ∑ v : V, P u (Sum.inl v) := by
          gcongr
          exact Finset.single_le_sum (fun b _ => hnn u (Sum.inr b)) (Finset.mem_univ a)
      _ = ∑ x : V ⊕ A, P u x := by
          rw [Fintype.sum_sum_type, add_comm]
      _ ≤ 1 := hrow u

theorem absorbProb_nonneg [Fintype V] [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1) (u : V) (a : A) :
    0 ≤ absorbProb P u a :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr fun t => absorbProbAt_le_one hnn hrow t u a⟩ 0
    (absorbProbAt_nonneg hnn 0 u a)

theorem absorbProb_le_one [Fintype V] [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1) (u : V) (a : A) :
    absorbProb P u a ≤ 1 :=
  ciSup_le fun t => absorbProbAt_le_one hnn hrow t u a

/-- Limiting absorption probabilities satisfy the harmonic equation
`x u = P u (Sum.inr a) + ∑ v, P u (Sum.inl v) * x v`. -/
theorem absorbProb_eq_add_sum [Fintype V] [Fintype A] {P : V → V ⊕ A → ℝ}
    (hnn : ∀ u x, 0 ≤ P u x) (hrow : ∀ u, ∑ x : V ⊕ A, P u x ≤ 1) (u : V) (a : A) :
    absorbProb P u a = P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProb P v a := by
  have hbdd : ∀ v, BddAbove (Set.range fun t => absorbProbAt P t v a) := fun v =>
    ⟨1, Set.forall_mem_range.mpr fun t => absorbProbAt_le_one hnn hrow t v a⟩
  have htend : ∀ v, Filter.Tendsto (fun t => absorbProbAt P t v a) Filter.atTop
      (nhds (absorbProb P v a)) := fun v =>
    tendsto_atTop_ciSup (absorbProbAt_mono hnn v a) (hbdd v)
  have hlim_lhs : Filter.Tendsto (fun t => absorbProbAt P (t + 1) u a) Filter.atTop
      (nhds (absorbProb P u a)) :=
    (htend u).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_rhs : Filter.Tendsto
      (fun t => P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProbAt P t v a)
      Filter.atTop (nhds (P u (Sum.inr a) + ∑ v : V, P u (Sum.inl v) * absorbProb P v a)) := by
    classical
    have hsum_tend : ∀ S : Finset V, Filter.Tendsto
        (fun t => ∑ v ∈ S, P u (Sum.inl v) * absorbProbAt P t v a)
        Filter.atTop (nhds (∑ v ∈ S, P u (Sum.inl v) * absorbProb P v a)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert v S hv ih =>
        simp_rw [Finset.sum_insert hv]
        exact (tendsto_const_nhds.mul (htend v)).add ih
    exact tendsto_const_nhds.add (hsum_tend Finset.univ)
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Cycle cancellation and Directed Matrix-Tree Theorem -/

private theorem stepFun_iterate_right (f : V → V ⊕ A) (k : ℕ) (a : A) :
    (stepFun f)^[k] (Sum.inr a) = Sum.inr a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem exists_cycle_of_not_isAcyclic [Finite V] [DecidableEq V] {f : V → V ⊕ A}
    (hnoloop : ∀ v : V, f v ≠ Sum.inl v) (hnot : ¬ IsAcyclic f) :
    ∃ (l : List V), l.Nodup ∧ 2 ≤ l.length ∧
      (∀ v ∈ l, f v = Sum.inl (l.formPerm v)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  unfold IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀⟩ := hnot
  have hleft : ∀ k : ℕ, ∃ v : V, (stepFun f)^[k] (Sum.inl v₀) = Sum.inl v := by
    intro k
    cases h : (stepFun f)^[k] (Sum.inl v₀) with
    | inl v => exact ⟨v, rfl⟩
    | inr a =>
      have := hv₀ k
      simp [h] at this
  choose orb horb using hleft
  have horb_step : ∀ k : ℕ, f (orb k) = Sum.inl (orb (k + 1)) := by
    intro k
    have h1 := horb (k + 1)
    rw [Function.iterate_succ_apply', horb k] at h1
    exact h1
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, orb i = orb (i + d) := by
    have hnotinj : ¬ Function.Injective (fun j : Fin (Fintype.card V + 1) => orb j.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by rwa [Nat.add_sub_cancel' (le_of_lt hlt)]⟩
    · exact ⟨a.val - b.val, by omega, b.val, by rwa [Nat.add_sub_cancel' (le_of_lt hgt), eq_comm]⟩
  let d := Nat.find hex_rep
  have hd_spec : 0 < d ∧ ∃ i : ℕ, orb i = orb (i + d) := Nat.find_spec hex_rep
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨i₀, hi₀⟩ := hd_spec.2
  have hd_min : ∀ d', 0 < d' → d' < d → ∀ i, orb i ≠ orb (i + d') := by
    intro d' hd' hlt i heq
    exact Nat.find_min hex_rep hlt ⟨hd', i, heq⟩
  have hd_ge_two : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hi₀
    have hstep := horb_step i₀
    rw [← hi₀] at hstep
    exact hnoloop (orb i₀) hstep
  let l : List V := List.ofFn (fun j : Fin d => orb (i₀ + j.val))
  have hlen : l.length = d := List.length_ofFn
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [l, List.getElem_ofFn] at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdiff : 0 < b.val - a.val := by omega
      have hdiff_lt : b.val - a.val < d := by omega
      have hadd : i₀ + a.val + (b.val - a.val) = i₀ + b.val := by omega
      exact hd_min (b.val - a.val) hdiff hdiff_lt (i₀ + a.val) (by rwa [hadd])
    · have hdiff : 0 < a.val - b.val := by omega
      have hdiff_lt : a.val - b.val < d := by omega
      have hadd : i₀ + b.val + (a.val - b.val) = i₀ + a.val := by omega
      exact hd_min (a.val - b.val) hdiff hdiff_lt (i₀ + b.val) (by rwa [hadd, eq_comm])
  refine ⟨l, hnodup, by omega, ?_⟩
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hj' : j < d := by simpa [hlen] using hj
  have hget : l[j]'hj = orb (i₀ + j) := by simp [l]
  have hperm := List.formPerm_apply_getElem l hnodup j hj
  rw [hget] at hperm ⊢
  rw [hperm]
  by_cases hlast : j + 1 < d
  · have hmod : (j + 1) % l.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [l, List.getElem_ofFn, hmod]
    simpa [Nat.add_assoc] using horb_step (i₀ + j)
  · have hjlast : j + 1 = d := by omega
    have hmod : (j + 1) % l.length = 0 := by rw [hlen, hjlast, Nat.mod_self]
    simp only [l, List.getElem_ofFn, hmod, add_zero]
    rw [hi₀, show i₀ + d = i₀ + j + 1 from by omega]
    exact horb_step (i₀ + j)

private theorem formPerm_mem_iff [DecidableEq V] {l : List V} (hnodup : l.Nodup) {v : V} :
    l.formPerm v ∈ l ↔ v ∈ l := by
  constructor
  · intro hv; by_contra hnot; rw [List.formPerm_apply_of_notMem hnot] at hv; exact hnot hv
  · intro hv; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.formPerm_apply_getElem l hnodup j hj]; exact List.getElem_mem _

private theorem formPerm_ne_self_of_mem [DecidableEq V] {l : List V} (hnodup : l.Nodup)
    (hlen : 2 ≤ l.length) {v : V} (hv : v ∈ l) : l.formPerm v ≠ v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [List.formPerm_apply_getElem l hnodup j hj]
  intro heq
  have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨(j + 1) % l.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨j, hj⟩) heq
  have hval : (j + 1) % l.length = j := congrArg Fin.val hinj
  by_cases hlast : j + 1 < l.length
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have hj1 : j + 1 = l.length := by omega
    rw [hj1, Nat.mod_self] at hval; omega

private theorem perm_sign_mul_neg_one_pow_support_cycle [Fintype V] [DecidableEq V]
    {τ σ : Equiv.Perm V} (hτ : τ.IsCycle) (hdisj : τ.Disjoint σ) :
    ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) * (-1 : ℝ) ^ (τ * σ).support.card =
      -(((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card) := by
  have hsupp : (τ * σ).support = τ.support ∪ σ.support :=
    Equiv.Perm.Disjoint.support_mul hdisj
  have hdisj_supp : Disjoint τ.support σ.support :=
    Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj
  have hcard : (τ * σ).support.card = τ.support.card + σ.support.card := by
    rw [hsupp, Finset.card_union_of_disjoint hdisj_supp]
  have hsign_τ : (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ (τ.support.card - 1) := by
    rw [hτ.sign]
    have h2 := hτ.two_le_card_support
    have h1 : (-1 : ℤ) ^ τ.support.card = (-1 : ℤ) ^ (τ.support.card - 1) * (-1) := by
      conv_lhs => rw [show τ.support.card = (τ.support.card - 1) + 1 by omega, pow_succ]
    rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, h1]
    ring
  have h2le := hτ.two_le_card_support
  rw [map_mul, Units.val_mul, Int.cast_mul, hsign_τ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    hcard, pow_add]
  have hpow : (-1 : ℝ) ^ (τ.support.card - 1) * (-1 : ℝ) ^ τ.support.card = -1 := by
    rw [← pow_add]
    have heven : τ.support.card - 1 + τ.support.card = 2 * (τ.support.card - 1) + 1 := by omega
    rw [heven, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (τ.support.card - 1) * (Equiv.Perm.sign σ : ℤ) *
        ((-1 : ℝ) ^ τ.support.card * (-1 : ℝ) ^ σ.support.card)
      = ((-1 : ℝ) ^ (τ.support.card - 1) * (-1 : ℝ) ^ τ.support.card) *
          ((Equiv.Perm.sign σ : ℤ) * (-1 : ℝ) ^ σ.support.card) := by ring
    _ = -((Equiv.Perm.sign σ : ℤ) * (-1 : ℝ) ^ σ.support.card) := by
      rw [hpow]; ring

private theorem compat_cycle_or_fix [DecidableEq V] {f : V → V ⊕ A}
    {l : List V} (hnodup : l.Nodup) (hlen : 2 ≤ l.length)
    (hl : ∀ v ∈ l, f v = Sum.inl (l.formPerm v))
    {σ : Equiv.Perm V} (hcompat : ∀ u ∈ l, σ u ≠ u → f u = Sum.inl (σ u)) :
    (∀ v ∈ l, σ v = v) ∨ (∀ v ∈ l, σ v = l.formPerm v) := by
  by_cases h1 : ∀ v ∈ l, σ v = v
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨v₀, hv₀, hne₀⟩ := h1
    have hstep : ∀ v ∈ l, σ v ≠ v → σ v = l.formPerm v := by
      intro v hv hne
      exact Sum.inl.inj ((hcompat v hv hne).symm.trans (hl v hv))
    have hnext : ∀ v ∈ l, σ v = l.formPerm v → σ (l.formPerm v) = l.formPerm (l.formPerm v) := by
      intro v hv hEq
      have hmem : l.formPerm v ∈ l := (formPerm_mem_iff hnodup).mpr hv
      have hne_v : l.formPerm v ≠ v := formPerm_ne_self_of_mem hnodup hlen hv
      by_cases hfix : σ (l.formPerm v) = l.formPerm v
      · exact absurd (σ.injective (hEq.trans hfix.symm)) (Ne.symm hne_v)
      · exact hstep _ hmem hfix
    have hiter : ∀ k : ℕ, σ ((l.formPerm)^[k] v₀) = l.formPerm ((l.formPerm)^[k] v₀) := by
      intro k
      induction k with
      | zero => exact hstep v₀ hv₀ hne₀
      | succ k ih =>
        have hmem_k : (l.formPerm)^[k] v₀ ∈ l := by
          clear ih
          induction k with
          | zero => exact hv₀
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact (formPerm_mem_iff hnodup).mpr ihk
        rw [Function.iterate_succ_apply']
        exact hnext _ hmem_k ih
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hv₀
    have hiter_get : ∀ k : ℕ, (l.formPerm)^[k] (l[j₀]'hj₀) =
        l[(j₀ + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
      intro k
      induction k with
      | zero => simp [Nat.mod_eq_of_lt hj₀]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, List.formPerm_apply_getElem l hnodup]
        congr 1
        rw [Nat.mod_add_mod, Nat.add_assoc]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    let k : ℕ := (j + l.length - j₀) % l.length
    have hmod : (j₀ + k) % l.length = j := by
      dsimp only [k]
      rw [Nat.add_mod_mod, show j₀ + (j + l.length - j₀) = j + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have heq_v : (l.formPerm)^[k] (l[j₀]'hj₀) = l[j]'hj := by
      rw [hiter_get k]; simp [hmod]
    rw [← heq_v]
    exact hiter k

private theorem sum_compat_cycle_zero_gen [Fintype V] [DecidableEq V] {f : V → V ⊕ A}
    {l : List V} (hnodup : l.Nodup) (hlen : 2 ≤ l.length)
    (hl : ∀ v ∈ l, f v = Sum.inl (l.formPerm v))
    {R : Equiv.Perm V → Prop} [DecidablePred R]
    (hR_compat : ∀ σ, R σ → ∀ u ∈ l, σ u ≠ u → f u = Sum.inl (σ u))
    (hR_mul : ∀ σ, R σ → (∀ v ∈ l, σ v = v) → R (l.formPerm * σ))
    (hR_inv : ∀ σ, R σ → (∀ v ∈ l, σ v = l.formPerm v) → R (l.formPerm⁻¹ * σ))
    {s : Equiv.Perm V → ℝ}
    (hs : ∀ σ, l.formPerm.Disjoint σ → s (l.formPerm * σ) = -(s σ)) :
    ∑ σ : Equiv.Perm V with R σ, s σ = 0 := by
  let τ := l.formPerm
  have hτ_supp : ∀ v, v ∈ τ.support ↔ v ∈ l := by
    intro v
    rw [Equiv.Perm.mem_support]
    constructor
    · intro hne; by_contra hnot; exact hne (List.formPerm_apply_of_notMem hnot)
    · exact formPerm_ne_self_of_mem hnodup hlen
  let S : Finset (Equiv.Perm V) := Finset.univ.filter R
  let S₀ : Finset (Equiv.Perm V) := S.filter (fun σ => ∀ v ∈ l, σ v = v)
  let S₁ : Finset (Equiv.Perm V) := S.filter (fun σ => ∀ v ∈ l, σ v = τ v)
  have hS_eq : S = S₀ ∪ S₁ := by
    ext σ
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hσ
      rcases compat_cycle_or_fix hnodup hlen hl
          (hR_compat σ (Finset.mem_filter.mp hσ).2) with h0 | h1
      · exact Or.inl ⟨hσ, h0⟩
      · exact Or.inr ⟨hσ, h1⟩
    · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ
  have hdisj_S : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro σ h0 h1
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l (by intro hn; simp [hn] at hlen)
    have e0 := (Finset.mem_filter.mp h0).2 v hv
    have e1 := (Finset.mem_filter.mp h1).2 v hv
    exact formPerm_ne_self_of_mem hnodup hlen hv (e1.symm.trans e0)
  rw [show (∑ σ : Equiv.Perm V with R σ, s σ) = ∑ σ ∈ S, s σ from rfl,
    hS_eq, Finset.sum_union hdisj_S]
  have hbij : ∑ σ ∈ S₁, s σ = ∑ σ ∈ S₀, -(s σ) := by
    refine Finset.sum_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hRσ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have h1 := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_inv σ hRσ h1⟩, ?_⟩
      intro v hv
      simp [Equiv.Perm.mul_apply, h1 v hv]
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro σ hσ
      have hRσ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have h0 := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_mul σ hRσ h0⟩, ?_⟩, by simp⟩
      intro v hv
      rw [Equiv.Perm.mul_apply, h0 v hv]
    · intro σ hσ
      have h0 : ∀ v ∈ l, (τ⁻¹ * σ) v = v := by
        intro v hv
        simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2 v hv]
      have hdisj_τσ : τ.Disjoint (τ⁻¹ * σ) := by
        rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
        intro v hv1 hv2
        rw [hτ_supp] at hv1
        exact (Equiv.Perm.mem_support.mp hv2) (h0 v hv1)
      have heq := hs (τ⁻¹ * σ) hdisj_τσ
      have hmul : τ * (τ⁻¹ * σ) = σ := mul_inv_cancel_left τ σ
      rwa [hmul] at heq
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private theorem compat_isAcyclic_eq_one {f : V → V ⊕ A}
    (hacyc : IsAcyclic f) {σ : Equiv.Perm V}
    (hcompat : ∀ u : V, σ u ≠ u → f u = Sum.inl (σ u)) : σ = 1 := by
  ext u
  by_contra hne
  have horb : ∀ k : ℕ, (stepFun f)^[k] (Sum.inl u) = Sum.inl ((σ^[k]) u) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hnek : σ ((σ^[k]) u) ≠ (σ^[k]) u := by
        intro heq
        have hc : (σ^[k]) (σ u) = (σ^[k]) u := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', heq]
        exact hne ((σ.injective.iterate k) hc)
      exact hcompat _ hnek
  obtain ⟨k, hk⟩ := hacyc u
  rw [horb k] at hk
  simp at hk

/-- **Directed Matrix-Tree Theorem** for Markov chains: for any row-stochastic kernel
`P : V → V ⊕ A → ℝ` with `Q u v = P u (Sum.inl v)`,
`det (1 - Q) = ∑ f ∈ acyclic, ∏ u, P u (f u)`. -/
theorem det_one_sub_eq_sum_forests [Fintype V] [Fintype A] [DecidableEq V]
    (P : V → V ⊕ A → ℝ) (hrow : ∀ u : V, ∑ x : V ⊕ A, P u x = 1) :
    (1 - Matrix.of (fun u v : V => P u (Sum.inl v))).det =
      open scoped Classical in
      ∑ f : V → V ⊕ A with IsAcyclic f, forestWeight P f := by
  classical
  let L : Matrix V V ℝ := 1 - Matrix.of (fun u v : V => P u (Sum.inl v))
  have hdiag : ∀ u : V, L u u = ∑ x ∈ Finset.univ.erase (Sum.inl u : V ⊕ A), P u x := by
    intro u
    simp only [L, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
    have := Finset.add_sum_erase Finset.univ (fun x : V ⊕ A => P u x) (Finset.mem_univ (Sum.inl u))
    linarith [hrow u]
  have hoff : ∀ u v : V, u ≠ v → L u v = -P u (Sum.inl v) := fun u v huv => by
    simp [L, Matrix.sub_apply, Matrix.one_apply_ne huv]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm V,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ u : V, L u (σ u)) =
        ∑ f : V → V ⊕ A with (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card * forestWeight P f := by
    intro σ
    let S_u (u : V) : Finset (V ⊕ A) :=
      if σ u = u then Finset.univ.erase (Sum.inl u) else {Sum.inl (σ u)}
    have hprod_eq :
        ∏ u : V, L u (σ u) =
          ∏ u : V, ∑ x : V ⊕ A,
            if x ∈ S_u u then (if σ u = u then (1 : ℝ) else -1) * P u x else 0 := by
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      by_cases h : σ u = u
      · simp only [S_u, h, ↓reduceIte, one_mul]; exact hdiag u
      · simp only [S_u, h, ↓reduceIte, Finset.sum_singleton, neg_one_mul]
        exact hoff u (σ u) (Ne.symm h)
    rw [hprod_eq, Fintype.prod_sum, Finset.mul_sum]
    have hterm : ∀ f : V → V ⊕ A,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ u : V, if f u ∈ S_u u then (if σ u = u then (1 : ℝ) else -1) * P u (f u) else 0) =
          if (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) then
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card * forestWeight P f
          else 0 := by
      intro f
      have hiff : (∀ u, f u ∈ S_u u) ↔
          (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) := by
        constructor
        · intro hf
          refine ⟨fun u => ?_, fun u hu => ?_⟩
          · have hfu := hf u
            by_cases h : σ u = u
            · simp only [S_u, h, ↓reduceIte, Finset.mem_erase] at hfu; exact hfu.1
            · simp only [S_u, h, ↓reduceIte, Finset.mem_singleton] at hfu
              rw [hfu]; exact fun he => h (Sum.inl.inj he)
          · simpa [S_u, hu] using hf u
        · rintro ⟨h1, h2⟩ u
          by_cases h : σ u = u
          · simp only [S_u, h, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]; exact h1 u
          · simp only [S_u, h, ↓reduceIte, Finset.mem_singleton]; exact h2 u h
      by_cases hmem : ∀ u, f u ∈ S_u u
      · have hmem' : (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) := hiff.mp hmem
        split_ifs
        have hprod1 :
            (∏ u : V, if f u ∈ S_u u then (if σ u = u then (1 : ℝ) else -1) * P u (f u) else 0) =
            ∏ u : V, (if σ u = u then (1 : ℝ) else -1) * P u (f u) :=
          Finset.prod_congr rfl fun u _ => by simp [hmem u]
        rw [hprod1, Finset.prod_mul_distrib]
        have hneg : ∏ u : V, (if σ u = u then (1 : ℝ) else -1) = (-1 : ℝ) ^ σ.support.card := by
          have hfilt : σ.support = Finset.univ.filter (fun u => σ u ≠ u) := by
            ext u; simp [Equiv.Perm.mem_support]
          rw [hfilt, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        rw [hneg]; unfold forestWeight; ring
      · have hnot' : ¬ ((∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u))) :=
          mt hiff.mpr hmem
        simp only [hnot', ↓reduceIte]
        push Not at hmem
        obtain ⟨u₀, hu₀⟩ := hmem
        rw [Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀]), mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_filter]
  have hstep1 :
      (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ u : V, Lᵀ (σ u) u) =
      ∑ σ : Equiv.Perm V, ∑ f : V → V ⊕ A,
        if (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card * forestWeight P f
        else 0 :=
    Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, zsmul_eq_mul, show (∏ u : V, Lᵀ (σ u) u) = ∏ u : V, L u (σ u) from rfl,
        hexpand σ, Finset.sum_filter]
  change (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ u : V, Lᵀ (σ u) u) = _
  rw [hstep1, Finset.sum_comm]
  have hgroup :
      (∑ f : V → V ⊕ A, ∑ σ : Equiv.Perm V,
        if (∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card * forestWeight P f
        else 0) =
      ∑ f : V → V ⊕ A,
        if IsAcyclic f then forestWeight P f else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hnoloop : ∀ u, f u ≠ Sum.inl u
    · have hrew : ∀ σ : Equiv.Perm V,
          ((∀ u, f u ≠ Sum.inl u) ∧ (∀ u, σ u ≠ u → f u = Sum.inl (σ u))) ↔
            (∀ u, σ u ≠ u → f u = Sum.inl (σ u)) := fun _ => and_iff_right hnoloop
      simp_rw [hrew]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      by_cases hacyc : IsAcyclic f
      · simp only [hacyc, ↓reduceIte]
        have huniq :
            Finset.univ.filter (fun σ : Equiv.Perm V => ∀ u, σ u ≠ u → f u = Sum.inl (σ u)) =
            {1} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact compat_isAcyclic_eq_one hacyc
          · rintro rfl u hu; exact absurd rfl hu
        rw [huniq]
        simp
      · simp only [hacyc, ↓reduceIte]
        obtain ⟨l, hnodup, hlen, hl⟩ := exists_cycle_of_not_isAcyclic hnoloop hacyc
        have hzero := sum_compat_cycle_zero_gen (A := A) hnodup hlen hl
          (R := fun σ => ∀ u, σ u ≠ u → f u = Sum.inl (σ u))
          (s := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ σ.support.card)
          (fun σ hR u _ hu => hR u hu)
          (fun σ hR h0 u hu => by
            by_cases hmem : u ∈ l
            · rw [Equiv.Perm.mul_apply, h0 u hmem]; exact hl u hmem
            · have hσu : σ u ∉ l := fun hm => hmem (σ.injective (h0 (σ u) hm) ▸ hm)
              rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hσu] at hu ⊢
              exact hR u hu)
          (fun σ hR h1 u hu => by
            by_cases hmem : u ∈ l
            · exfalso; apply hu; simp [Equiv.Perm.mul_apply, h1 u hmem]
            · have hσu : σ u ∉ l := by
                intro hm
                have hpre := h1 (l.formPerm⁻¹ (σ u))
                  ((formPerm_mem_iff hnodup).mp (by simpa using hm))
                have heq : σ (l.formPerm⁻¹ (σ u)) = σ u := by rw [hpre]; simp
                have := (Equiv.Perm.inv_eq_iff_eq).mp (σ.injective heq)
                rw [List.formPerm_apply_of_notMem hmem] at this
                exact hmem (this ▸ hm)
              have hinv : l.formPerm⁻¹ (σ u) = σ u :=
                (Equiv.Perm.inv_eq_iff_eq).mpr (List.formPerm_apply_of_notMem hσu).symm
              rw [Equiv.Perm.mul_apply, hinv] at hu ⊢
              exact hR u hu)
          (fun σ hdisj => perm_sign_mul_neg_one_pow_support_cycle
            (List.isCycle_formPerm hnodup hlen) hdisj)
        rw [hzero, zero_mul]
    · have hnotacyc : ¬ IsAcyclic f := by
        push Not at hnoloop
        obtain ⟨u, hu⟩ := hnoloop
        intro hacyc
        have hfix : ∀ k, (stepFun f)^[k] (Sum.inl u) = Sum.inl u := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hu
        obtain ⟨k, hk⟩ := hacyc u
        rw [hfix k] at hk
        simp at hk
      simp [hnoloop, hnotacyc]
  rw [hgroup, ← Finset.sum_filter]

private theorem compat_orbit_eq_path [Finite V] {f : V → V ⊕ A}
    {u₀ : V} {a₀ : A} {σ : Equiv.Perm V}
    (hC1 : ∀ u, σ u = u₀ → f u = Sum.inr a₀)
    (hC2 : ∀ u, σ u ≠ u → σ u ≠ u₀ → f u = Sum.inl (σ u)) :
    ∃ r : ℕ, 0 < r ∧ (σ^[r]) u₀ = u₀ ∧
      (∀ t, 0 < t → t < r → (σ^[t]) u₀ ≠ u₀) ∧
      (∀ t < r, (stepFun f)^[t] (Sum.inl u₀) = Sum.inl ((σ^[t]) u₀)) ∧
      (stepFun f)^[r] (Sum.inl u₀) = Sum.inr a₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hper : ∃ r : ℕ, 0 < r ∧ (σ^[r]) u₀ = u₀ :=
    ⟨orderOf σ, orderOf_pos σ, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let r := Nat.find hper
  have hr_pos : 0 < r := (Nat.find_spec hper).1
  have hr_eq : (σ^[r]) u₀ = u₀ := (Nat.find_spec hper).2
  have hr_min : ∀ t, 0 < t → t < r → (σ^[t]) u₀ ≠ u₀ := fun t ht hlt heq =>
    Nat.find_min hper hlt ⟨ht, heq⟩
  have hpath : ∀ t < r, (stepFun f)^[t] (Sum.inl u₀) = Sum.inl ((σ^[t]) u₀) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      have hne_u0 : σ ((σ^[t]) u₀) ≠ u₀ := by
        rw [← Function.iterate_succ_apply' σ t u₀]
        exact hr_min (t + 1) (by omega) ht
      have hne_self : σ ((σ^[t]) u₀) ≠ (σ^[t]) u₀ := by
        intro heq
        have hc : (σ^[t]) (σ u₀) = (σ^[t]) u₀ := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', heq]
        have h1 := (σ.injective.iterate t) hc
        exact hr_min 1 (by omega) (by omega) (by simpa using h1)
      exact hC2 _ hne_self hne_u0
  refine ⟨r, hr_pos, hr_eq, hr_min, hpath, ?_⟩
  rw [show r = (r - 1) + 1 from by omega, Function.iterate_succ_apply', hpath (r - 1) (by omega)]
  exact hC1 _ (by
    rw [← Function.iterate_succ_apply' σ (r - 1) u₀, Nat.succ_eq_add_one,
      show r - 1 + 1 = r from by omega]
    exact hr_eq)

/-- Cramer's rule forest expansion: replacing column `u₀` of `1 - Q` by `fun u => P u (Sum.inr a₀)`
gives the sum of weights of acyclic forests whose path from `u₀` ends at `a₀`. -/
theorem det_updateCol_eq_sum_forests_to [Fintype V] [Fintype A] [DecidableEq V]
    (P : V → V ⊕ A → ℝ) (hrow : ∀ u : V, ∑ x : V ⊕ A, P u x = 1) (u₀ : V) (a₀ : A) :
    ((1 - Matrix.of (fun u v : V => P u (Sum.inl v))).updateCol u₀
        (fun u => P u (Sum.inr a₀))).det =
      open scoped Classical in
      ∑ f : V → V ⊕ A with IsAcyclic f ∧ EndsAt f u₀ a₀, forestWeight P f := by
  classical
  let L : Matrix V V ℝ := 1 - Matrix.of (fun u v : V => P u (Sum.inl v))
  let M : Matrix V V ℝ := L.updateCol u₀ (fun u => P u (Sum.inr a₀))
  have hdiag : ∀ u : V, L u u = ∑ x ∈ Finset.univ.erase (Sum.inl u : V ⊕ A), P u x := by
    intro u
    simp only [L, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
    have := Finset.add_sum_erase Finset.univ (fun x : V ⊕ A => P u x) (Finset.mem_univ (Sum.inl u))
    linarith [hrow u]
  have hoff : ∀ u v : V, u ≠ v → L u v = -P u (Sum.inl v) := fun u v huv => by
    simp [L, Matrix.sub_apply, Matrix.one_apply_ne huv]
  let Compat (f : V → V ⊕ A) (σ : Equiv.Perm V) : Prop :=
    (∀ u, σ u = u₀ → f u = Sum.inr a₀) ∧
    (∀ u, σ u ≠ u → σ u ≠ u₀ → f u = Sum.inl (σ u))
  let negCount (σ : Equiv.Perm V) : ℕ :=
    (Finset.univ.filter (fun u : V => σ u ≠ u ∧ σ u ≠ u₀)).card
  let sgnM (σ : Equiv.Perm V) : ℝ :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ negCount σ
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm V,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ u : V, M u (σ u)) =
        ∑ f : V → V ⊕ A with (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ,
          sgnM σ * forestWeight P f := by
    intro σ
    let S_u (u : V) : Finset (V ⊕ A) :=
      if σ u = u₀ then {Sum.inr a₀}
      else if σ u = u then Finset.univ.erase (Sum.inl u)
      else {Sum.inl (σ u)}
    have hprod_eq :
        ∏ u : V, M u (σ u) =
          ∏ u : V, ∑ x : V ⊕ A, if x ∈ S_u u then
            (if σ u ≠ u ∧ σ u ≠ u₀ then (-1 : ℝ) else 1) * P u x else 0 := by
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      by_cases hu0 : σ u = u₀
      · simp only [M, S_u, Matrix.updateCol_apply, hu0, ↓reduceIte, Finset.sum_singleton]; simp
      · simp only [M, S_u, Matrix.updateCol_apply, hu0, ↓reduceIte, ne_eq, not_false_eq_true,
        and_true]
        by_cases h : σ u = u
        · simp only [h, ↓reduceIte, not_true_eq_false, one_mul]; exact hdiag u
        · simp only [h, ↓reduceIte, not_false_eq_true, Finset.sum_singleton, neg_one_mul]
          exact hoff u (σ u) (Ne.symm h)
    rw [hprod_eq, Fintype.prod_sum, Finset.mul_sum]
    have hterm : ∀ f : V → V ⊕ A,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ u : V, if f u ∈ S_u u then
              (if σ u ≠ u ∧ σ u ≠ u₀ then (-1 : ℝ) else 1) * P u (f u) else 0) =
          if (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ then sgnM σ * forestWeight P f else 0 := by
      intro f
      have hiff : (∀ u, f u ∈ S_u u) ↔ (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ := by
        constructor
        · intro hf
          refine ⟨fun u => ?_, fun u hu0 => ?_, fun u hu hu0 => ?_⟩
          · have hfu := hf u
            by_cases hu0 : σ u = u₀
            · simp only [S_u, hu0, ↓reduceIte, Finset.mem_singleton] at hfu; rw [hfu]; simp
            · simp only [S_u, hu0, ↓reduceIte] at hfu
              by_cases h : σ u = u
              · simp only [h, ↓reduceIte, Finset.mem_erase] at hfu; exact hfu.1
              · simp only [h, ↓reduceIte, Finset.mem_singleton] at hfu
                rw [hfu]; exact fun he => h (Sum.inl.inj he)
          · simpa [S_u, hu0] using hf u
          · simpa [S_u, hu, hu0] using hf u
        · rintro ⟨h1, hC1, hC2⟩ u
          by_cases hu0 : σ u = u₀
          · simp only [S_u, hu0, ↓reduceIte, Finset.mem_singleton]; exact hC1 u hu0
          · simp only [S_u, hu0, ↓reduceIte]
            by_cases h : σ u = u
            · simp only [h, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]; exact h1 u
            · simp only [h, ↓reduceIte, Finset.mem_singleton]; exact hC2 u h hu0
      by_cases hmem : ∀ u, f u ∈ S_u u
      · have hmem' : (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ := hiff.mp hmem
        split_ifs
        have hprod1 : (∏ u : V, if f u ∈ S_u u then
            (if σ u ≠ u ∧ σ u ≠ u₀ then (-1 : ℝ) else 1) * P u (f u) else 0) =
            ∏ u : V, (if σ u ≠ u ∧ σ u ≠ u₀ then (-1 : ℝ) else 1) * P u (f u) :=
          Finset.prod_congr rfl fun u _ => by simp [hmem u]
        rw [hprod1, Finset.prod_mul_distrib]
        have hneg : ∏ u : V, (if σ u ≠ u ∧ σ u ≠ u₀ then (-1 : ℝ) else 1) =
            (-1 : ℝ) ^ negCount σ := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rw [hneg]; unfold forestWeight sgnM; ring
      · have hnot' : ¬ ((∀ u, f u ≠ Sum.inl u) ∧ Compat f σ) := mt hiff.mpr hmem
        simp only [hnot', ↓reduceIte]
        push Not at hmem
        obtain ⟨u₁, hu₁⟩ := hmem
        rw [Finset.prod_eq_zero (Finset.mem_univ u₁) (by simp [hu₁]), mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_filter]
  have hstep1 :
      (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ u : V, Mᵀ (σ u) u) =
      ∑ σ : Equiv.Perm V, ∑ f : V → V ⊕ A,
        if (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ then sgnM σ * forestWeight P f else 0 :=
    Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, zsmul_eq_mul, show (∏ u : V, Mᵀ (σ u) u) = ∏ u : V, M u (σ u) from rfl,
        hexpand σ, Finset.sum_filter]
  change (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ u : V, Mᵀ (σ u) u) = _
  rw [hstep1, Finset.sum_comm]
  have hgroup :
      (∑ f : V → V ⊕ A, ∑ σ : Equiv.Perm V,
        if (∀ u, f u ≠ Sum.inl u) ∧ Compat f σ then sgnM σ * forestWeight P f else 0) =
      ∑ f : V → V ⊕ A, if IsAcyclic f ∧ EndsAt f u₀ a₀ then forestWeight P f else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hnoloop : ∀ u, f u ≠ Sum.inl u
    · have hrew : ∀ σ : Equiv.Perm V,
          ((∀ u, f u ≠ Sum.inl u) ∧ Compat f σ) ↔ Compat f σ := fun _ => and_iff_right hnoloop
      simp_rw [hrew]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      by_cases hacyc : IsAcyclic f
      · by_cases hend : EndsAt f u₀ a₀
        · simp only [hacyc, hend, and_self, ↓reduceIte]
          have hex_k : ∃ k : ℕ, (stepFun f)^[k] (Sum.inl u₀) = Sum.inr a₀ := hend
          let k₀ := Nat.find hex_k
          have hk₀_spec : (stepFun f)^[k₀] (Sum.inl u₀) = Sum.inr a₀ := Nat.find_spec hex_k
          have hk₀_pos : 0 < k₀ := by
            by_contra h0; have hk0 : k₀ = 0 := by omega
            rw [hk0] at hk₀_spec; simp at hk₀_spec
          have hk₀_left : ∀ j < k₀, ∃ v : V, (stepFun f)^[j] (Sum.inl u₀) = Sum.inl v := by
            intro j hj
            cases h : (stepFun f)^[j] (Sum.inl u₀) with
            | inl v => exact ⟨v, rfl⟩
            | inr a =>
              exfalso
              have hfin : (stepFun f)^[k₀] (Sum.inl u₀) = Sum.inr a := by
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hj)
                rw [hd, add_comm, Function.iterate_add_apply, h, stepFun_iterate_right]
              exact Nat.find_min hex_k hj ((Sum.inr.inj (hfin.symm.trans hk₀_spec)) ▸ h)
          choose path hpath using hk₀_left
          have hpath_step : ∀ (j : ℕ) (hj : j + 1 < k₀),
              f (path j (by omega)) = Sum.inl (path (j + 1) hj) := by
            intro j hj
            have h1 := hpath (j + 1) hj
            rw [Function.iterate_succ_apply', hpath j (by omega)] at h1
            exact h1
          have hpath_last : f (path (k₀ - 1) (by omega)) = Sum.inr a₀ := by
            have h1 := hk₀_spec
            rw [show k₀ = (k₀ - 1) + 1 from by omega, Function.iterate_succ_apply',
              hpath (k₀ - 1) (by omega)] at h1
            exact h1
          have hpath_inj : ∀ j₁ (h₁ : j₁ < k₀) j₂ (h₂ : j₂ < k₀),
              path j₁ h₁ = path j₂ h₂ → j₁ = j₂ := by
            intro j₁ h₁ j₂ h₂ heq
            by_contra hne
            wlog hlt : j₁ < j₂ generalizing j₁ j₂
            · exact this j₂ h₂ j₁ h₁ heq.symm (Ne.symm hne) (by omega)
            have hloop : ∀ m : ℕ,
                (stepFun f)^[j₁ + m * (j₂ - j₁)] (Sum.inl u₀) = Sum.inl (path j₁ h₁) := by
              intro m
              induction m with
              | zero => simpa using hpath j₁ h₁
              | succ m ihm =>
                rw [show j₁ + (m + 1) * (j₂ - j₁) = (j₂ - j₁) + (j₁ + m * (j₂ - j₁)) from by ring,
                  Function.iterate_add_apply, ihm, ← hpath j₁ h₁, ← Function.iterate_add_apply,
                  show j₂ - j₁ + j₁ = j₂ from by omega, hpath j₂ h₂, ← heq, hpath j₁ h₁]
            have hge_k0 : k₀ ≤ j₁ + k₀ * (j₂ - j₁) := by
              have : 1 ≤ j₂ - j₁ := by omega
              nlinarith
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge_k0
            have hright : (stepFun f)^[j₁ + k₀ * (j₂ - j₁)] (Sum.inl u₀) = Sum.inr a₀ := by
              rw [hd, add_comm, Function.iterate_add_apply, hk₀_spec, stepFun_iterate_right]
            rw [hloop k₀] at hright
            simp at hright
          let p : List V := List.ofFn (fun j : Fin k₀ => path j.val j.isLt)
          have hp_len : p.length = k₀ := List.length_ofFn
          have hp_nodup : p.Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro a b hab
            simp only [p, List.getElem_ofFn] at hab
            exact Fin.ext (hpath_inj a.val (by omega) b.val (by omega) hab)
          let σ₀ : Equiv.Perm V := p.formPerm
          have hform_len1 : p.length ≤ 1 → σ₀ = 1 := by
            intro hlen1
            cases hp : p with
            | nil => simp [σ₀, hp]
            | cons x xs =>
              cases xs with
              | nil => simp [σ₀, hp]
              | cons _ _ => simp [hp] at hlen1
          have hpath0 : path 0 hk₀_pos = u₀ := (Sum.inl.inj (hpath 0 hk₀_pos)).symm
          have hσ₀_on : ∀ (j : ℕ) (hj : j < k₀),
              σ₀ (path j hj) = path ((j + 1) % k₀) (Nat.mod_lt _ hk₀_pos) := by
            intro j hj
            by_cases hk1 : k₀ = 1
            · have hj0 : j = 0 := by omega
              subst hj0
              have hσ1 : σ₀ = 1 := hform_len1 (by omega)
              simp [hσ1, hk1]
            · have hj' : j < p.length := by omega
              have hget : p[j]'hj' = path j hj := by simp [p]
              have hperm := List.formPerm_apply_getElem p hp_nodup j hj'
              rw [hget] at hperm
              rw [hperm]
              simp [p, hp_len]
          have hσ₀_compat : Compat f σ₀ := by
            by_cases hk1 : k₀ = 1
            · have hσ1 : σ₀ = 1 := hform_len1 (by omega)
              refine ⟨?_, ?_⟩
              · intro u hu; rw [hσ1] at hu
                simp only [Equiv.Perm.coe_one, id_eq] at hu; subst hu
                simpa [hk1, hpath0] using hpath_last
              · intro u hu; rw [hσ1] at hu; exact absurd rfl hu
            · refine ⟨?_, ?_⟩
              · intro u hu
                have hmem : u ∈ p := by
                  by_contra hnot
                  have hfix := List.formPerm_apply_of_notMem hnot
                  rw [hfix] at hu; subst hu
                  exact hnot (hpath0 ▸ List.mem_ofFn.mpr ⟨⟨0, hk₀_pos⟩, rfl⟩)
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
                have hj' : j < k₀ := by omega
                have hget : p[j]'hj = path j hj' := by simp [p]
                rw [hget] at hu ⊢
                rw [hσ₀_on j hj', ← hpath0] at hu
                have hmod_eq := hpath_inj _ _ 0 hk₀_pos hu
                have hj_last : j = k₀ - 1 := by
                  by_cases hlt : j + 1 < k₀
                  · rw [Nat.mod_eq_of_lt hlt] at hmod_eq; omega
                  · omega
                subst hj_last; exact hpath_last
              · intro u hne hu0
                have hmem : u ∈ p := by
                  by_contra hnot; exact hne (List.formPerm_apply_of_notMem hnot)
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
                have hj' : j < k₀ := by omega
                have hget : p[j]'hj = path j hj' := by simp [p]
                rw [hget] at hu0 ⊢
                rw [hσ₀_on j hj']
                have hj_lt : j + 1 < k₀ := by
                  by_contra hge
                  have hlast : j + 1 = k₀ := by omega
                  have hmod : (j + 1) % k₀ = 0 := by rw [hlast, Nat.mod_self]
                  apply hu0; rw [hσ₀_on j hj']; simpa [hmod] using hpath0
                simp only [Nat.mod_eq_of_lt hj_lt]; exact hpath_step j hj_lt
          have hσ_uniq : ∀ σ : Equiv.Perm V, Compat f σ → σ = σ₀ := by
            intro σ hC
            obtain ⟨r, hr_pos, hr_eq, hr_min, hforw, hforw_r⟩ := compat_orbit_eq_path hC.1 hC.2
            have hr_eq_k0 : r = k₀ := by
              have hle1 : k₀ ≤ r := Nat.find_min' hex_k hforw_r
              have hle2 : r ≤ k₀ := by
                by_contra hgt
                have hlt : k₀ < r := by omega
                have := hforw k₀ hlt
                rw [hk₀_spec] at this
                simp at this
              omega
            subst hr_eq_k0
            have hforw_path : ∀ j (hj : j < k₀), (σ^[j]) u₀ = path j hj := fun j hj =>
              Sum.inl.inj ((hforw j hj).symm.trans (hpath j hj))
            ext u
            by_cases hmem : u ∈ p
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
              have hj' : j < k₀ := by omega
              have hget : p[j]'hj = path j hj' := by simp [p]
              rw [hget, hσ₀_on j hj', ← hforw_path j hj',
                ← Function.iterate_succ_apply' σ j u₀, Nat.succ_eq_add_one]
              by_cases hlt : j + 1 < k₀
              · simp only [Nat.mod_eq_of_lt hlt, hforw_path (j + 1) hlt]
              · have hlast : j + 1 = k₀ := by omega
                simp only [hlast, Nat.mod_self, hr_eq, hpath0]
            · rw [List.formPerm_apply_of_notMem hmem]
              by_contra hne
              -- Forward orbit of `u` under `σ` never hits `p`, contradicting `hacyc u`.
              have horb_not : ∀ m : ℕ, (σ^[m]) u ∉ p ∧
                (stepFun f)^[m] (Sum.inl u) = Sum.inl ((σ^[m]) u) := by
                intro m
                induction m with
                | zero => exact ⟨hmem, rfl⟩
                | succ m ihm =>
                  have hne_u0 : σ ((σ^[m]) u) ≠ u₀ := by
                    intro heq
                    have hpre : (σ^[m]) u = path (k₀ - 1) (by omega) := by
                      apply σ.injective
                      rw [heq, ← hforw_path (k₀ - 1) (by omega),
                        ← Function.iterate_succ_apply' σ (k₀ - 1) u₀, Nat.succ_eq_add_one,
                        show k₀ - 1 + 1 = k₀ from by omega, hr_eq]
                    exact ihm.1 (hpre ▸ List.mem_ofFn.mpr ⟨⟨k₀ - 1, by omega⟩, rfl⟩)
                  have hne_self : σ ((σ^[m]) u) ≠ (σ^[m]) u := by
                    intro heq
                    have hc : (σ^[m]) (σ u) = (σ^[m]) u := by
                      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', heq]
                    exact hne ((σ.injective.iterate m) hc)
                  have hmem_succ : (σ^[m + 1]) u ∉ p := by
                    intro hm'
                    obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hm'
                    have hj' : j < k₀ := by omega
                    have hget : p[j]'hj = path j hj' := by simp [p]
                    rw [hget] at heqj
                    by_cases hj0 : j = 0
                    · subst hj0; rw [hpath0] at heqj
                      exact hne_u0 (by simpa [Function.iterate_succ_apply'] using heqj.symm)
                    · have hprev : (σ^[m]) u = path (j - 1) (by omega) := by
                        apply σ.injective
                        rw [← Function.iterate_succ_apply' σ m u, Nat.succ_eq_add_one, ← heqj,
                          ← hforw_path (j - 1) (by omega),
                          ← Function.iterate_succ_apply' σ (j - 1) u₀, Nat.succ_eq_add_one,
                          show j - 1 + 1 = j from by omega, hforw_path j hj']
                      exact ihm.1 (hprev ▸ List.mem_ofFn.mpr ⟨⟨j - 1, by omega⟩, rfl⟩)
                  refine ⟨hmem_succ, ?_⟩
                  rw [Function.iterate_succ_apply', ihm.2, Function.iterate_succ_apply']
                  exact hC.2 _ hne_self hne_u0
              obtain ⟨m, hm⟩ := hacyc u
              rw [(horb_not m).2] at hm
              simp at hm
          have huniq_set : Finset.univ.filter (Compat f) = {σ₀} := by
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨hσ_uniq σ, fun h => h ▸ hσ₀_compat⟩
          rw [huniq_set, Finset.sum_singleton]
          have hsgn : sgnM σ₀ = 1 := by
            by_cases hk1 : k₀ = 1
            · have hσ1 : σ₀ = 1 := hform_len1 (by omega)
              simp [sgnM, negCount, hσ1]
            · have hp_ge2 : 2 ≤ p.length := by omega
              have hcyc : σ₀.IsCycle := List.isCycle_formPerm hp_nodup hp_ge2
              have hsupp_card : σ₀.support.card = k₀ := by
                have hsupp_eq : σ₀.support = p.toFinset := by
                  ext v
                  rw [Equiv.Perm.mem_support, List.mem_toFinset]
                  exact ⟨fun hne => by by_contra hn; exact hne (List.formPerm_apply_of_notMem hn),
                    formPerm_ne_self_of_mem hp_nodup hp_ge2⟩
                rw [hsupp_eq, List.toFinset_card_of_nodup hp_nodup, hp_len]
              have hsign : (Equiv.Perm.sign σ₀ : ℤ) = (-1 : ℤ) ^ (k₀ - 1) := by
                rw [hcyc.sign, hsupp_card]
                have h1 : (-1 : ℤ) ^ k₀ = (-1 : ℤ) ^ (k₀ - 1) * (-1) := by
                  conv_lhs => rw [show k₀ = (k₀ - 1) + 1 from by omega, pow_succ]
                rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, h1]
                ring
              have hneg : negCount σ₀ = k₀ - 1 := by
                have hu0_mem : σ₀⁻¹ u₀ ∈ σ₀.support := by
                  rw [Equiv.Perm.mem_support]
                  intro heq
                  have hfix : σ₀ u₀ = u₀ := by
                    have h1 := congrArg σ₀ heq; simpa using h1
                  exact formPerm_ne_self_of_mem hp_nodup hp_ge2
                    (hpath0 ▸ List.mem_ofFn.mpr ⟨⟨0, hk₀_pos⟩, rfl⟩) hfix
                have hfilt : Finset.univ.filter (fun u : V => σ₀ u ≠ u ∧ σ₀ u ≠ u₀) =
                    σ₀.support.erase (σ₀⁻¹ u₀) := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                    Equiv.Perm.mem_support, ne_eq]
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨fun he => h2 (by rw [he]; simp), h1⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h2, fun he => h1 ((Equiv.Perm.eq_inv_iff_eq).mpr he)⟩
                change (Finset.univ.filter _).card = k₀ - 1
                rw [hfilt, Finset.card_erase_of_mem hu0_mem, hsupp_card]
              simp only [sgnM, hsign, hneg, Int.cast_pow, Int.cast_neg, Int.cast_one]
              rw [← pow_add, show k₀ - 1 + (k₀ - 1) = 2 * (k₀ - 1) from by omega, pow_mul]
              norm_num
          rw [hsgn, one_mul]
        · simp only [hacyc, hend, and_false, ↓reduceIte]
          have hempty : Finset.univ.filter (Compat f) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro σ _ hC
            obtain ⟨r, -, -, -, -, hr⟩ := compat_orbit_eq_path hC.1 hC.2
            exact hend ⟨r, hr⟩
          rw [hempty, Finset.sum_empty, zero_mul]
      · simp only [hacyc, false_and, ↓reduceIte]
        obtain ⟨l, hnodup, hlen, hl⟩ := exists_cycle_of_not_isAcyclic hnoloop hacyc
        by_cases hu0_mem : u₀ ∈ l
        · -- If `u₀ ∈ l`, no `σ` satisfies `Compat f σ` because `stepFun f` stays in `l`.
          have hempty : Finset.univ.filter (Compat f) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro σ _ hC
            obtain ⟨r, -, -, -, -, hr⟩ := compat_orbit_eq_path hC.1 hC.2
            have hstay : ∀ k, ∃ v ∈ l, (stepFun f)^[k] (Sum.inl u₀) = Sum.inl v := by
              intro k
              induction k with
              | zero => exact ⟨u₀, hu0_mem, rfl⟩
              | succ k ih =>
                obtain ⟨v, hv, hvk⟩ := ih
                refine ⟨l.formPerm v, (formPerm_mem_iff hnodup).mpr hv, ?_⟩
                rw [Function.iterate_succ_apply', hvk]
                exact hl v hv
            obtain ⟨v, -, hvr⟩ := hstay r
            rw [hr] at hvr
            simp at hvr
          rw [hempty, Finset.sum_empty, zero_mul]
        · -- `u₀ ∉ l`: apply `sum_compat_cycle_zero_gen`.
          have hl_no_u0 : ∀ v ∈ l, ∀ σ, Compat f σ → σ v ≠ u₀ := by
            intro v hv σ hC heq
            have := hC.1 v heq
            rw [hl v hv] at this; simp at this
          have hzero := sum_compat_cycle_zero_gen (A := A) hnodup hlen hl
            (R := Compat f) (s := sgnM)
            (fun σ hC u hu hne => hC.2 u hne (hl_no_u0 u hu σ hC))
            (fun σ hC h0 => by
              refine ⟨fun u hu => ?_, fun u hne hu0 => ?_⟩
              · by_cases hmem : u ∈ l
                · rw [Equiv.Perm.mul_apply, h0 u hmem] at hu
                  have hmem' : l.formPerm u ∈ l := (formPerm_mem_iff hnodup).mpr hmem
                  exact absurd (hu ▸ hmem') hu0_mem
                · have hσu : σ u ∉ l := fun hm => hmem (σ.injective (h0 (σ u) hm) ▸ hm)
                  rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hσu] at hu
                  exact hC.1 u hu
              · by_cases hmem : u ∈ l
                · rw [Equiv.Perm.mul_apply, h0 u hmem]; exact hl u hmem
                · have hσu : σ u ∉ l := fun hm => hmem (σ.injective (h0 (σ u) hm) ▸ hm)
                  rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hσu] at hne hu0 ⊢
                  exact hC.2 u hne hu0)
            (fun σ hC h1 => by
              refine ⟨fun u hu => ?_, fun u hne hu0 => ?_⟩
              · by_cases hmem : u ∈ l
                · have hu' : u = u₀ := by simpa [Equiv.Perm.mul_apply, h1 u hmem] using hu
                  exact absurd (hu' ▸ hmem) hu0_mem
                · have hσu : σ u ∉ l := by
                    intro hm
                    have hpre := h1 (l.formPerm⁻¹ (σ u))
                      ((formPerm_mem_iff hnodup).mp (by simpa using hm))
                    have heq : σ (l.formPerm⁻¹ (σ u)) = σ u := by rw [hpre]; simp
                    have := (Equiv.Perm.inv_eq_iff_eq).mp (σ.injective heq)
                    rw [List.formPerm_apply_of_notMem hmem] at this
                    exact hmem (this ▸ hm)
                  have hinv : l.formPerm⁻¹ (σ u) = σ u :=
                    (Equiv.Perm.inv_eq_iff_eq).mpr (List.formPerm_apply_of_notMem hσu).symm
                  rw [Equiv.Perm.mul_apply, hinv] at hu
                  exact hC.1 u hu
              · by_cases hmem : u ∈ l
                · exfalso; apply hne; simp [Equiv.Perm.mul_apply, h1 u hmem]
                · have hσu : σ u ∉ l := by
                    intro hm
                    have hpre := h1 (l.formPerm⁻¹ (σ u))
                      ((formPerm_mem_iff hnodup).mp (by simpa using hm))
                    have heq : σ (l.formPerm⁻¹ (σ u)) = σ u := by rw [hpre]; simp
                    have := (Equiv.Perm.inv_eq_iff_eq).mp (σ.injective heq)
                    rw [List.formPerm_apply_of_notMem hmem] at this
                    exact hmem (this ▸ hm)
                  have hinv : l.formPerm⁻¹ (σ u) = σ u :=
                    (Equiv.Perm.inv_eq_iff_eq).mpr (List.formPerm_apply_of_notMem hσu).symm
                  rw [Equiv.Perm.mul_apply, hinv] at hne hu0 ⊢
                  exact hC.2 u hne hu0)
            (fun σ hdisj => by
              have hcyc : l.formPerm.IsCycle := List.isCycle_formPerm hnodup hlen
              have hτ_supp : ∀ v, v ∈ l.formPerm.support ↔ v ∈ l := fun v => by
                rw [Equiv.Perm.mem_support]
                exact ⟨fun hn => by by_contra h; exact hn (List.formPerm_apply_of_notMem h),
                  formPerm_ne_self_of_mem hnodup hlen⟩
              have hnc : negCount (l.formPerm * σ) = l.formPerm.support.card + negCount σ := by
                have hdisj_s : Disjoint l.formPerm.support σ.support :=
                  Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj
                have hset : Finset.univ.filter (fun u : V => (l.formPerm * σ) u ≠ u ∧
                  (l.formPerm * σ) u ≠ u₀) =
                    l.formPerm.support ∪ Finset.univ.filter (fun u : V => σ u ≠ u ∧ σ u ≠ u₀) := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                    Equiv.Perm.mem_support, ne_eq]
                  by_cases hmem : u ∈ l
                  · have hσu : σ u = u := by
                      by_contra hne
                      exact Finset.disjoint_left.mp hdisj_s ((hτ_supp u).mpr hmem)
                        (Equiv.Perm.mem_support.mpr hne)
                    have hne1 : l.formPerm u ≠ u := formPerm_ne_self_of_mem hnodup hlen hmem
                    have hne2 : l.formPerm u ≠ u₀ := fun he =>
                      hu0_mem (he ▸ (formPerm_mem_iff hnodup).mpr hmem)
                    simp [Equiv.Perm.mul_apply, hσu, hne1, hne2]
                  · have hσu_not : σ u ∉ l := by
                      intro hm
                      have hne : σ u ≠ u := fun he => hmem (he ▸ hm)
                      exact Finset.disjoint_left.mp hdisj_s ((hτ_supp (σ u)).mpr hm)
                        (Equiv.Perm.mem_support.mpr (by intro he; exact hne (σ.injective he)))
                    simp [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hσu_not,
                      List.formPerm_apply_of_notMem hmem]
                have hdisj_f : Disjoint l.formPerm.support
                    (Finset.univ.filter (fun u : V => σ u ≠ u ∧ σ u ≠ u₀)) :=
                  Finset.disjoint_left.mpr fun u hu1 hu2 =>
                    Finset.disjoint_left.mp hdisj_s hu1
                      (Equiv.Perm.mem_support.mpr (Finset.mem_filter.mp hu2).2.1)
                change (Finset.univ.filter _).card = _
                rw [hset, Finset.card_union_of_disjoint hdisj_f]
              have hsign_τ : (Equiv.Perm.sign l.formPerm : ℤ) =
                (-1 : ℤ) ^ (l.formPerm.support.card - 1) := by
                rw [hcyc.sign]
                have h2 := hcyc.two_le_card_support
                have h1 : (-1 : ℤ) ^ l.formPerm.support.card =
                  (-1 : ℤ) ^ (l.formPerm.support.card - 1) * (-1) := by
                  conv_lhs => rw [show l.formPerm.support.card =
                    (l.formPerm.support.card - 1) + 1 from by omega, pow_succ]
                rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, h1]
                ring
              have h2 := hcyc.two_le_card_support
              have hpow : (-1 : ℝ) ^ (l.formPerm.support.card -
                1) * (-1 : ℝ) ^ l.formPerm.support.card = -1 := by
                rw [← pow_add, show l.formPerm.support.card - 1 + l.formPerm.support.card =
                  2 * (l.formPerm.support.card - 1) + 1 from by omega, pow_add, pow_mul]
                norm_num
              change ((Equiv.Perm.sign (l.formPerm * σ) : ℤ)
                : ℝ) * (-1 : ℝ) ^ negCount (l.formPerm * σ) =
                -(((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ negCount σ)
              rw [map_mul, Units.val_mul, Int.cast_mul, hsign_τ, Int.cast_pow,
                Int.cast_neg, Int.cast_one, hnc, pow_add]
              calc
                (-1 : ℝ) ^ (l.formPerm.support.card - 1) * (Equiv.Perm.sign σ : ℤ) *
                    ((-1 : ℝ) ^ l.formPerm.support.card * (-1 : ℝ) ^ negCount σ)
                  = ((-1 : ℝ) ^ (l.formPerm.support.card -
                    1) * (-1 : ℝ) ^ l.formPerm.support.card) *
                      ((Equiv.Perm.sign σ : ℤ) * (-1 : ℝ) ^ negCount σ) := by ring
                _ = -((Equiv.Perm.sign σ : ℤ) * (-1 : ℝ) ^ negCount σ) := by rw [hpow]; ring)
          rw [hzero, zero_mul]
    · have hnotacyc : ¬ IsAcyclic f := by
        push Not at hnoloop
        obtain ⟨u, hu⟩ := hnoloop
        intro hacyc
        have hfix : ∀ k, (stepFun f)^[k] (Sum.inl u) = Sum.inl u := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hu
        obtain ⟨k, hk⟩ := hacyc u
        rw [hfix k] at hk; simp at hk
      simp [hnoloop, hnotacyc]
  rw [hgroup, ← Finset.sum_filter]

/-! ### Positivity, ratio formula, and Dwork–Stockmeyer perturbation -/

/-- If every transient state can reach `A` via positive-probability edges,
then `det (1 - Q) > 0`. -/
theorem det_one_sub_pos [Fintype V] [Fintype A] [DecidableEq V]
    {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (hrow : ∀ u : V, ∑ x : V ⊕ A, P u x = 1)
    (hreach : ∀ u : V, CanReachAbs P u) :
    0 < (1 - Matrix.of (fun u v : V => P u (Sum.inl v))).det := by
  classical
  rw [det_one_sub_eq_sum_forests P hrow]
  -- Construct a positive-weight acyclic forest using shortest-path distance to `A`.
  have hdist_simple : ∀ u : V, ∃ k : ℕ, ∃ path : Fin (k + 1) → V, path 0 = u ∧
      (∀ i : Fin k, 0 < P (path i.castSucc) (Sum.inl (path i.succ))) ∧
      ∃ a : A, 0 < P (path (Fin.last k)) (Sum.inr a) := by
    intro u
    obtain ⟨v, hrv, a, ha⟩ := hreach u
    induction hrv using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, fun _ => v, rfl, fun i => Fin.elim0 i, a, ha⟩
    | @head x y hxy _ ih =>
      obtain ⟨k, path, hp0, hstep, a', ha'⟩ := ih
      refine ⟨k + 1, Fin.cons x path, rfl, ?_, a', by
        rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ]; exact ha'⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [hp0] using hxy
      · intro j; simpa using hstep j
  let dist (u : V) : ℕ := Nat.find (hdist_simple u)
  have hchoice : ∀ u : V, ∃ x : V ⊕ A, 0 < P u x ∧
      match x with
      | Sum.inl v => dist v < dist u
      | Sum.inr _ => True := by
    intro u
    let d := dist u
    have hd_spec : ∃ path : Fin (d + 1) → V, path 0 = u ∧
        (∀ i : Fin d, 0 < P (path i.castSucc) (Sum.inl (path i.succ))) ∧
        ∃ a : A, 0 < P (path (Fin.last d)) (Sum.inr a) := Nat.find_spec (hdist_simple u)
    obtain ⟨path, hp0, hstep, a, ha⟩ := hd_spec
    by_cases h0 : d = 0
    · refine ⟨Sum.inr a, ?_, trivial⟩
      have hlast : path (Fin.last d) = u := by
        rw [show Fin.last d = 0 from Fin.ext (by simp [h0]), hp0]
      rwa [← hlast]
    · have hpos : 0 < d := Nat.pos_of_ne_zero h0
      let v := path ⟨1, by omega⟩
      have hstep0 : 0 < P u (Sum.inl v) := by
        have := hstep ⟨0, hpos⟩
        simpa [hp0, v] using this
      have hdv : dist v ≤ d - 1 := by
        refine Nat.find_min' (hdist_simple v) ?_
        refine ⟨fun j => path ⟨j.val + 1, by omega⟩, rfl, ?_, a, ?_⟩
        · intro j
          have := hstep ⟨j.val + 1, by omega⟩
          simpa using this
        · have heq : (⟨(d - 1) + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := by
            ext; dsimp [Fin.last]; omega
          simpa [heq] using ha
      exact ⟨Sum.inl v, hstep0, by dsimp only [d] at hdv ⊢; omega⟩
  choose f hf_pos hf_dec using hchoice
  have hf_acyc : IsAcyclic f := by
    intro u
    suffices ∀ d : ℕ, ∀ v : V, dist v = d → ∃ k, ((stepFun f)^[k] (Sum.inl v)).isRight from
      this (dist u) u rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv
      cases hfv : f v with
      | inr a =>
        exact ⟨1, by simp [stepFun, hfv]⟩
      | inl w =>
        have hlt : dist w < d := by
          have := hf_dec v; rw [hfv, hv] at this; exact this
        obtain ⟨k, hk⟩ := ih (dist w) hlt w rfl
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, stepFun, hfv]; exact hk⟩
  have hmem : f ∈ Finset.univ.filter (IsAcyclic (A := A)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_acyc⟩
  have hpos_w : 0 < forestWeight P f := Finset.prod_pos fun u _ => hf_pos u
  exact lt_of_lt_of_le hpos_w (Finset.single_le_sum
    (fun g _ => Finset.prod_nonneg fun u _ => hnn u (g u)) hmem)

/-- Ratio formula for absorption probabilities when every state can reach `A`. -/
theorem absorbProb_eq_ratio [Fintype V] [Fintype A] [DecidableEq V]
    {P : V → V ⊕ A → ℝ} (hnn : ∀ u x, 0 ≤ P u x)
    (hrow : ∀ u : V, ∑ x : V ⊕ A, P u x = 1)
    (hreach : ∀ u : V, CanReachAbs P u) (u₀ : V) (a₀ : A) :
    absorbProb P u₀ a₀ =
      open scoped Classical in
      (∑ f : V → V ⊕ A with IsAcyclic f ∧ EndsAt f u₀ a₀, forestWeight P f) /
        (∑ f : V → V ⊕ A with IsAcyclic f, forestWeight P f) := by
  classical
  let L : Matrix V V ℝ := 1 - Matrix.of (fun u v : V => P u (Sum.inl v))
  let x : V → ℝ := fun u => absorbProb P u a₀
  let r : V → ℝ := fun u => P u (Sum.inr a₀)
  have hLx : L *ᵥ x = r := by
    ext u
    simp only [L, x, r, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have heq := absorbProb_eq_add_sum hnn (fun v => le_of_eq (hrow v)) u a₀
    linarith
  have hdet_pos : 0 < L.det := det_one_sub_pos hnn hrow hreach
  have hcramer : L.det • x = L.cramer r := by
    rw [← hLx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hu0 : L.det * x u₀ = (L.updateCol u₀ r).det := by
    have := congrFun hcramer u₀
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using this
  have hratio : x u₀ = (L.updateCol u₀ r).det / L.det :=
    eq_div_of_mul_eq (ne_of_gt hdet_pos) (by linarith)
  dsimp only [x] at hratio
  rw [hratio, det_one_sub_eq_sum_forests P hrow, det_updateCol_eq_sum_forests_to P hrow u₀ a₀]

end CslibFrontier.Probability.MarkovChain
