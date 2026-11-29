module

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional Stability from Mutual Information Bounds

This module proves finite-distribution information-theoretic inequalities and permutation stability
bounds for channels with bounded mutual information:

## Main definitions

* `klBits`: Kullback–Leibler divergence in bits for finite distributions.
* `joinTuple`: Concatenation of a `(k + 1)`-tuple and a `k`-tuple into a `(2k + 1)`-tuple.
* `evalPerm`, `evalPermSingle`, `evalPermSingleInsert`, `evalPermPair`, `evalPermPairInsert`:
  Randomly permuted channel evaluations on i.i.d. and single-element-inserted inputs.
* `IsDistStable`: Two-distribution permutation stability predicate.

## Main results

* `dist_le_sqrt_log_two_div_two_mul_klBits`: Pinsker's inequality in bits.
* `one_sub_dist_ge_half_rpow_neg_klBits`: Bretagnolle–Huber inequality in bits.
* `mutualInfo_bind_pair_eq_sum_klBits`: Mutual information as expected KL divergence.
* `mutualInfo_markov_left_le` and `sum_mutualInfo_coord_le_mutualInfo_pi`: Data processing and
  independent coordinate subadditivity of mutual information.
* `singleDistStable_of_mutualInfo_le`: Single-distribution permutation stability bound from
  mutual information.
* `isDistStable_of_mutualInfo_le`: Two-distribution permutation stability bound for channels on
  `(2k + 1)`-tuples with bounded mutual information.
-/

public section

namespace CslibFrontier.Probability.MutualInformation

open Cslib Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### KL divergence in bits and Bretagnolle–Huber inequality -/

/-- KL divergence `D_KL(p ‖ q)` in bits for finite distributions `p, q : PMF α`. -/
@[expose] noncomputable def klBits {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal)

/-- KL divergence in bits equals KL divergence in nats divided by `Real.log 2`. -/
theorem klBits_eq_sum_log_div_log_two {α : Type*} [Fintype α] (p q : PMF α) :
    klBits p q = (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 := by
  simp only [klBits, Real.logb, mul_div_assoc, Finset.sum_div]

/-- KL divergence in bits is nonnegative when `p.support ⊆ q.support`. -/
theorem klBits_nonneg {α : Type*} [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ klBits p q := by
  rw [klBits_eq_sum_log_div_log_two]
  exact div_nonneg (PMF.sum_mul_log_div_nonneg h) (Real.log_pos (by norm_num)).le

/-- Pinsker's inequality in bits: `dist p q ≤ √((ln 2 / 2) * klBits p q)`. -/
theorem dist_le_sqrt_log_two_div_two_mul_klBits {α : Type*} [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt (Real.log 2 / 2 * klBits p q) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := PMF.two_mul_dist_sq_le_sum_mul_log_div h
  have hsq : dist p q ^ 2 ≤ Real.log 2 / 2 * klBits p q := by
    rw [klBits_eq_sum_log_div_log_two]
    have heq : Real.log 2 / 2 *
        ((∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2) =
        (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 := by
      field_simp [hlog2.ne']
    rw [heq]
    linarith
  calc dist p q = Real.sqrt (dist p q ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (Real.log 2 / 2 * klBits p q) := Real.sqrt_le_sqrt hsq

/-- **Bretagnolle–Huber inequality (in bits)**: for finite distributions `p, q` with
`p.support ⊆ q.support`, `1 - dist p q ≥ (1 / 2) * 2 ^ (-klBits p q)`. -/
theorem one_sub_dist_ge_half_rpow_neg_klBits {α : Type*} [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-klBits p q) ≤ 1 - dist p q := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal)
  have hB_sq_le : B ^ 2 ≤ 2 * (1 - dist p q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : α => Real.sqrt (min (p a).toReal (q a).toReal))
      (fun a : α => Real.sqrt (max (p a).toReal (q a).toReal))
    have hprod : ∀ a : α,
        Real.sqrt (min (p a).toReal (q a).toReal) * Real.sqrt (max (p a).toReal (q a).toReal) =
          Real.sqrt ((p a).toReal * (q a).toReal) := by
      intro a
      rw [← Real.sqrt_mul (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg), min_mul_max]
    have hsq1 : ∑ a : α, (Real.sqrt (min (p a).toReal (q a).toReal)) ^ 2 = 1 - dist p q := by
      simp_rw [Real.sq_sqrt (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact PMF.sum_min_toReal p q
    have hsq2 : ∑ a : α, (Real.sqrt (max (p a).toReal (q a).toReal)) ^ 2 = 1 + dist p q := by
      simp_rw [Real.sq_sqrt (le_max_of_le_left ENNReal.toReal_nonneg)]
      exact PMF.sum_max_toReal p q
    simp_rw [hprod] at hcs
    rw [hsq1, hsq2] at hcs
    have h1 : 1 - dist p q ≥ 0 := sub_nonneg.mpr (PMF.dist_le_one p q)
    have h2 : 1 + dist p q ≤ 2 := by linarith [PMF.dist_le_one p q]
    calc B ^ 2 ≤ (1 - dist p q) * (1 + dist p q) := hcs
      _ ≤ (1 - dist p q) * 2 := mul_le_mul_of_nonneg_left h2 h1
      _ = 2 * (1 - dist p q) := mul_comm _ _
  let S : Finset α := Finset.univ.filter fun a => p a ≠ 0
  have hS_sum : ∑ a ∈ S, (p a).toReal = 1 := by
    rw [← PMF.sum_toReal p]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    simp [ha]
  have hjensen := convexOn_exp.map_sum_le (t := S)
    (w := fun a => (p a).toReal)
    (p := fun a => Real.log (Real.sqrt ((q a).toReal / (p a).toReal)))
    (fun _ _ => ENNReal.toReal_nonneg) hS_sum (fun _ _ => Set.mem_univ _)
  have hLHS : ∑ a ∈ S, (p a).toReal * Real.log (Real.sqrt ((q a).toReal / (p a).toReal)) =
      -(klBits p q * Real.log 2) / 2 := by
    rw [klBits_eq_sum_log_div_log_two, div_mul_cancel₀ _ hlog2.ne']
    have hklS : ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) =
        ∑ a ∈ S, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      simp [ha]
    rw [hklS, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hqa : q a ≠ 0 := (PMF.mem_support_iff q a).mp (h ((PMF.mem_support_iff p a).mpr ha))
    have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
    rw [Real.log_sqrt (div_pos hq_pos hp_pos).le, Real.log_div hq_pos.ne' hp_pos.ne',
      Real.log_div hp_pos.ne' hq_pos.ne']
    ring
  have hRHS : ∑ a ∈ S, (p a).toReal *
      Real.exp (Real.log (Real.sqrt ((q a).toReal / (p a).toReal))) ≤ B := by
    have hterm : ∑ a ∈ S, (p a).toReal *
        Real.exp (Real.log (Real.sqrt ((q a).toReal / (p a).toReal))) =
        ∑ a ∈ S, Real.sqrt ((p a).toReal * (q a).toReal) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hqa : q a ≠ 0 := (PMF.mem_support_iff q a).mp (h ((PMF.mem_support_iff p a).mpr ha))
      have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos ha (p.apply_ne_top a)
      have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      rw [Real.exp_log (Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)),
        Real.sqrt_div hq_pos.le, Real.sqrt_mul hp_pos.le]
      field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
      exact (Real.sq_sqrt hp_pos.le).symm
    rw [hterm]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Real.sqrt_nonneg _
  have hB_ge : Real.exp (-(klBits p q * Real.log 2) / 2) ≤ B := by
    simpa only [smul_eq_mul, hLHS] using hjensen.trans hRHS
  have hpow : (2 : ℝ) ^ (-klBits p q) ≤ B ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.exp (Real.log 2 * -klBits p q) =
        (Real.exp (-(klBits p q * Real.log 2) / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hB_ge 2
  linarith

/-! ### Mutual information = expected KL divergence, DPI, and coordinate subadditivity -/

private theorem mutualInfo_eq_sum_logb {α β : Type*} [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    PMF.mutualInfo joint =
      ∑ p : α × β, (joint p).toReal *
        Real.logb 2 ((joint p).toReal /
          ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal)) := by
  classical
  have hmi : PMF.mutualInfo joint =
      PMF.entropy (joint.map Prod.fst) + PMF.entropy (joint.map Prod.snd) - PMF.entropy joint := by
    have h1 := PMF.mutualInfo_map joint Prod.fst Prod.snd
    have hid : (joint.map fun ω => (ω.1, ω.2)) = joint := PMF.map_id joint
    rw [hid] at h1
    exact h1
  rw [hmi]
  have hterm : ∀ p : α × β,
      (joint p).toReal *
        Real.logb 2 ((joint p).toReal /
          ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal)) =
      (joint p).toReal * Real.logb 2 (joint p).toReal -
      (joint p).toReal * Real.logb 2 (joint.map Prod.fst p.1).toReal -
      (joint p).toReal * Real.logb 2 (joint.map Prod.snd p.2).toReal := by
    intro p
    by_cases hp : joint p = 0
    · simp [hp]
    · have hp_pos : 0 < (joint p).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top joint p)
      have h1_ne : joint.map Prod.fst p.1 ≠ 0 := by
        intro h0
        have hmem : p.1 ∈ (joint.map Prod.fst).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨p, (PMF.mem_support_iff _ _).mpr hp, rfl⟩
        exact (PMF.mem_support_iff _ _).mp hmem h0
      have h2_ne : joint.map Prod.snd p.2 ≠ 0 := by
        intro h0
        have hmem : p.2 ∈ (joint.map Prod.snd).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨p, (PMF.mem_support_iff _ _).mpr hp, rfl⟩
        exact (PMF.mem_support_iff _ _).mp hmem h0
      have h1_pos : 0 < (joint.map Prod.fst p.1).toReal :=
        ENNReal.toReal_pos h1_ne (PMF.apply_ne_top _ _)
      have h2_pos : 0 < (joint.map Prod.snd p.2).toReal :=
        ENNReal.toReal_pos h2_ne (PMF.apply_ne_top _ _)
      rw [Real.logb_div hp_pos.ne' (mul_pos h1_pos h2_pos).ne',
        Real.logb_mul h1_pos.ne' h2_pos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hH_joint : PMF.entropy joint =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint p).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp [PMF.surprisal, Finset.sum_neg_distrib]
  have hH_fst : PMF.entropy (joint.map Prod.fst) =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint.map Prod.fst p.1).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp only [PMF.surprisal, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PMF.map_apply]
    have hts : (∑' x : α × β, if a = x.1 then joint x else 0) =
        ∑ b : β, joint (a, b) := by
      rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp
    rw [hts, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hH_snd : PMF.entropy (joint.map Prod.snd) =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint.map Prod.snd p.2).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp only [PMF.surprisal, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PMF.map_apply]
    have hts : (∑' x : α × β, if b = x.2 then joint x else 0) =
        ∑ a : α, joint (a, b) := by
      rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type_right, Finset.sum_comm]
      simp
    rw [hts, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  rw [hH_fst, hH_snd, hH_joint]
  ring

/-- For a finite input distribution `X` and channel `K`, the mutual information `I(X; K(X))`
equals the expectation `E_{x ← X}[D_KL(K(x) ‖ X.bind K)]` in bits. -/
theorem mutualInfo_bind_pair_eq_sum_klBits {α β : Type*} [Fintype α] [Fintype β]
    (X : PMF α) (K : α → PMF β) :
    PMF.mutualInfo (X.bind fun x => (K x).map (x, ·)) =
      ∑ x : α, (X x).toReal * klBits (K x) (X.bind K) := by
  classical
  let J : PMF (α × β) := X.bind fun x => (K x).map (x, ·)
  have hJ_apply : ∀ a b, J (a, b) = X a * K a b := by
    intro a b
    dsimp only [J]
    rw [PMF.bind_apply]
    trans ∑' x : α, X x * if a = x then K a b else 0
    · refine tsum_congr fun x => ?_
      congr 1
      rw [PMF.map_apply]
      by_cases hax : a = x
      · subst hax
        simp only [Prod.mk.injEq, true_and, ↓reduceIte]
        rw [tsum_eq_single b (fun y hy => by simp [Ne.symm hy])]
        simp
      · simp [hax]
    · rw [tsum_eq_single a (fun x hx => by simp [Ne.symm hx])]
      simp
  have hJ_fst : J.map Prod.fst = X := by
    dsimp only [J]
    rw [PMF.map_bind]
    have hcon : ∀ a : α, ((K a).map (a, ·)).map Prod.fst = PMF.pure a := fun a => by
      rw [PMF.map_comp]
      exact PMF.map_const (K a) a
    simp_rw [hcon]
    exact PMF.bind_pure X
  have hJ_snd : J.map Prod.snd = X.bind K := by
    dsimp only [J]
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    exact PMF.map_id (K a)
  rw [mutualInfo_eq_sum_logb, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [klBits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hJ_apply, hJ_fst, hJ_snd, ENNReal.toReal_mul]
  by_cases hXa : (X a).toReal = 0
  · simp [hXa]
  · have hdiv : (X a).toReal * (K a b).toReal / ((X a).toReal * ((X.bind K) b).toReal) =
        (K a b).toReal / ((X.bind K) b).toReal := mul_div_mul_left _ _ hXa
    rw [hdiv, mul_assoc]

/-- Support inclusion for channel outputs: if `x ∈ X.support`, then
`(K x).support ⊆ (X.bind K).support`. -/
theorem support_subset_bind_of_mem_support {α β : Type*} {X : PMF α} {K : α → PMF β}
    {x : α} (hx : x ∈ X.support) : (K x).support ⊆ (X.bind K).support := by
  intro y hy
  exact (PMF.mem_support_bind_iff X K y).mpr ⟨x, hx, hy⟩

/-- **Data processing inequality (left)**: if `X → Y → Z` is a Markov chain where `Y = f(X, R)`
and `Z = K(Y)` (independent of `X` given `Y`), then `I(X; Z) ≤ I(Y; Z)`. -/
theorem mutualInfo_markov_left_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (XY : PMF (α × β)) (K : β → PMF γ) :
    PMF.mutualInfo (XY.bind fun ab => (K ab.2).map (ab.1, ·)) ≤
      PMF.mutualInfo ((XY.map Prod.snd).bind fun b => (K b).map (b, ·)) := by
  classical
  let ν : PMF (α × β × γ) := XY.bind fun ab => (K ab.2).map (ab.1, ab.2, ·)
  have h_apply : ∀ a b c, ν (a, b, c) = XY (a, b) * K b c := by
    intro a b c
    dsimp only [ν]
    rw [PMF.bind_apply]
    trans ∑' p : α × β, XY p * if (a, b) = p then K b c else 0
    · refine tsum_congr fun p => ?_
      congr 1
      rw [PMF.map_apply]
      rcases p with ⟨a', b'⟩
      by_cases hab : (a, b) = (a', b')
      · cases hab
        simp only [Prod.mk.injEq, true_and, ↓reduceIte]
        rw [tsum_eq_single c (fun z hz => by simp [Ne.symm hz])]
        simp
      · have hne : ∀ z : γ, ¬(a, b, c) = (a', b', z) := fun z h =>
          hab (Prod.ext (congrArg (fun t : α × β × γ => t.1) h)
            (congrArg (fun t : α × β × γ => t.2.1) h))
        simp [hab, hne]
    · rw [tsum_eq_single (a, b) (fun p hp => by simp [Ne.symm hp])]
      simp
  have h1 : ν.map (fun t => (t.1, t.2.2)) = XY.bind fun ab => (K ab.2).map (ab.1, ·) := by
    simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h2 : ν.map (fun t => (t.2.1, t.2.2)) =
      (XY.map Prod.snd).bind fun b => (K b).map (b, ·) := by
    simp only [ν, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hchain1 :=
    PMF.mutualInfo_map_prodMk_eq_add ν (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
  have hchain2 :=
    PMF.mutualInfo_map_prodMk_eq_add ν (fun t => t.2.1) (fun t => t.1) (fun t => t.2.2)
  have hswap := PMF.mutualInfo_map_swap_left ν (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
  have hzero : PMF.condMutualInfo (ν.map fun t => (t.2.1, t.1, t.2.2)) = 0 := by
    refine PMF.condMutualInfo_eq_zero_of_apply_eq_mul _ (fun b a => XY (a, b)) (fun b c => K b c)
      fun b a c => ?_
    let e : α × β × γ ≃ β × α × γ :=
      ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2),
        fun _ => rfl, fun _ => rfl⟩
    change (ν.map e) (b, a, c) = XY (a, b) * K b c
    rw [PMF.map_equiv_apply]
    exact h_apply a b c
  have hnn := PMF.condMutualInfo_nonneg (ν.map fun t => (t.1, t.2.1, t.2.2))
  rw [← h1, ← h2]
  linarith

/-- **Independent coordinate subadditivity of mutual information**: if `X = (X_1, …, X_m)` has
independent coordinates (`PMF.pi D`) and `Z = K(X)`, then `∑ i, I(X_i; Z) ≤ I(X; Z)`. -/
theorem sum_mutualInfo_coord_le_mutualInfo_pi {m : ℕ} {α β : Type*} [Finite α] [Finite β]
    (D : Fin m → PMF α) (K : (Fin m → α) → PMF β) :
    ∑ i : Fin m, PMF.mutualInfo ((PMF.pi D).bind fun xs => (K xs).map (xs i, ·)) ≤
      PMF.mutualInfo ((PMF.pi D).bind fun xs => (K xs).map (xs, ·)) := by
  classical
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact PMF.mutualInfo_nonneg _
  | succ m' ih =>
    let ν : PMF ((Fin (m' + 1) → α) × β) := (PMF.pi D).bind fun xs => (K xs).map (xs, ·)
    let head : (Fin (m' + 1) → α) × β → α := fun p => p.1 0
    let tail : (Fin (m' + 1) → α) × β → (Fin m' → α) := fun p i => p.1 i.succ
    let out : (Fin (m' + 1) → α) × β → β := Prod.snd
    have hsplit : PMF.mutualInfo ν =
        PMF.mutualInfo (ν.map fun p => (head p, out p)) +
        PMF.condMutualInfo (ν.map fun p => (head p, tail p, out p)) := by
      have h1 := PMF.mutualInfo_map_prodMk_eq_add ν head tail out
      have heq : PMF.mutualInfo (ν.map fun p => ((head p, tail p), out p)) = PMF.mutualInfo ν := by
        let splitFn : (Fin (m' + 1) → α) → α × (Fin m' → α) := fun v => (v 0, fun i => v i.succ)
        have hsplit_inj : Function.Injective splitFn := fun v w h => by
          ext i
          refine Fin.cases ?_ ?_ i
          · exact congrArg Prod.fst h
          · intro j; exact congrFun (congrArg Prod.snd h) j
        have hpair_inj : Function.Injective (fun p : (Fin (m' + 1) → α) × β =>
            ((head p, tail p), out p)) := fun p q h =>
          Prod.ext (hsplit_inj (congrArg (fun t : (α × (Fin m' → α)) × β => t.1) h))
            (congrArg (fun t : (α × (Fin m' → α)) × β => t.2) h)
        have h1' : PMF.mutualInfo (ν.map fun p => (Prod.fst p, Prod.snd p)) = PMF.mutualInfo ν := by
          have : (fun p : (Fin (m' + 1) → α) × β => (p.1, p.2)) = id := funext fun ⟨_, _⟩ => rfl
          rw [this, PMF.map_id]
        rw [← h1', PMF.mutualInfo_map, PMF.mutualInfo_map]
        have he1 : PMF.entropy (ν.map fun p => (head p, tail p)) = PMF.entropy (ν.map Prod.fst) :=
          PMF.entropy_map_eq_of_comp ν (e := splitFn) hsplit_inj (fun _ _ => rfl)
        have he2 : PMF.entropy (ν.map fun p => ((head p, tail p), out p)) =
            PMF.entropy (ν.map fun p => (p.1, p.2)) := by
          rw [PMF.entropy_map_of_injective ν hpair_inj,
            show (fun p : (Fin (m' + 1) → α) × β => (p.1, p.2)) = id from funext fun ⟨_, _⟩ => rfl,
            PMF.map_id]
        rw [he1, he2]
      rw [← heq]
      exact h1
    -- Since `head` and `tail` are independent, `I(tail; out) ≤ I(tail; out | head)`.
    have hindep : PMF.mutualInfo (ν.map fun p => (tail p, out p)) ≤
        PMF.condMutualInfo (ν.map fun p => (head p, tail p, out p)) := by
      have hL1 := PMF.mutualInfo_map_prodMk_eq_add ν head out tail
      have hL2 := PMF.mutualInfo_map_prodMk_eq_add ν out head tail
      have hLswap := PMF.mutualInfo_map_swap_left ν head out tail
      have hTH : PMF.mutualInfo (ν.map fun p => (head p, tail p)) = 0 := by
        have hht : ν.map (fun p => (head p, tail p)) =
            (D 0).bind fun a => (PMF.pi (fun i : Fin m' => D i.succ)).map (a, ·) := by
          have hfst : ν.map Prod.fst = PMF.pi D := by
            dsimp only [ν]
            rw [PMF.map_bind]
            have hcon : ∀ a : Fin (m' + 1) → α, ((K a).map (a, ·)).map Prod.fst = PMF.pure a :=
              fun a => by rw [PMF.map_comp]; exact PMF.map_const (K a) a
            simp_rw [hcon]
            exact PMF.bind_pure _
          have hcomp : ν.map (fun p => (head p, tail p)) =
              (ν.map Prod.fst).map (fun v => (v 0, fun i : Fin m' => v i.succ)) := by
            rw [PMF.map_comp]; rfl
          rw [hcomp, hfst, PMF.pi_fin_succ_dep]
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
        rw [hht]
        exact PMF.mutualInfo_bind_map_prodMk _ _
      have hsym1 : PMF.mutualInfo (ν.map fun p => (tail p, out p)) =
          PMF.mutualInfo (ν.map fun p => (out p, tail p)) := by
        rw [← PMF.mutualInfo_map_swap, PMF.map_comp]; rfl
      have hsym2 : PMF.condMutualInfo (ν.map fun p => (head p, out p, tail p)) =
          PMF.condMutualInfo (ν.map fun p => (head p, tail p, out p)) :=
        PMF.condMutualInfo_map_swap ν head out tail
      have hnn := PMF.condMutualInfo_nonneg (ν.map fun p => (out p, head p, tail p))
      linarith
    let K' : (Fin m' → α) → PMF β := fun w => (D 0).bind fun a => K (Fin.cons a w)
    have htail_dist : ν.map (fun p => (tail p, out p)) =
        (PMF.pi (fun i : Fin m' => D i.succ)).bind fun w => (K' w).map (w, ·) := by
      simp only [ν, K', PMF.pi_fin_succ_dep, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
        PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm]
      simp only [tail, out, Fin.cons_succ]
    have hcoord_eq : ∀ i : Fin m',
        ((PMF.pi D).bind fun xs => (K xs).map (xs i.succ, ·)) =
          ((PMF.pi (fun j : Fin m' => D j.succ)).bind fun w => (K' w).map (w i, ·)) := by
      intro i
      simp only [K', PMF.pi_fin_succ_dep, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      rw [PMF.bind_comm]
      simp only [Fin.cons_succ]
    have hhead_eq : ν.map (fun p => (head p, out p)) =
        (PMF.pi D).bind fun xs => (K xs).map (xs 0, ·) := by
      simp only [ν, PMF.map_bind, PMF.map_comp, Function.comp_def, head, out]
    rw [Fin.sum_univ_succ]
    have hih := ih (fun i => D i.succ) K'
    rw [← htail_dist] at hih
    simp_rw [hcoord_eq]
    rw [← hhead_eq]
    change PMF.mutualInfo (ν.map fun p => (head p, out p)) +
        ∑ x : Fin m',
          PMF.mutualInfo ((PMF.pi fun j => D j.succ).bind fun w => (K' w).map (w x, ·)) ≤
        PMF.mutualInfo ν
    linarith

/-! ### Permuted channel evaluations and single-distribution stability (Drucker) -/

/-- Randomly permuted evaluation of a channel `F : (Fin m → α) → PMF β` on a tuple `xs`. -/
@[expose] noncomputable def evalPerm {m : ℕ} {α β : Type*} (F : (Fin m → α) → PMF β)
    (xs : Fin m → α) : PMF β :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun π => F (xs ∘ π)

/-- `F(D^m)`: draw `m` i.i.d. inputs from `D` and evaluate `F` under a random permutation. -/
@[expose] noncomputable def evalPermSingle {m : ℕ} {α β : Type*} (F : (Fin m → α) → PMF β)
    (D : PMF α) : PMF β :=
  (PMF.iid D m).bind (evalPerm F)

/-- `F(D^k, x)`: insert `x` along with `k` i.i.d. draws from `D`, randomly permuted, into `F`. -/
@[expose] noncomputable def evalPermSingleInsert {k : ℕ} {α β : Type*}
    (F : (Fin (k + 1) → α) → PMF β) (D : PMF α) (x : α) : PMF β :=
  (PMF.iid D k).bind fun xs => evalPerm F (Fin.cons x xs)

/-- `evalPerm F` is invariant under pre-composing `xs` with any permutation `σ`. -/
theorem evalPerm_comp_perm {m : ℕ} {α β : Type*} (F : (Fin m → α) → PMF β)
    (xs : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    evalPerm F (xs ∘ σ) = evalPerm F xs := by
  unfold evalPerm
  have hbij : (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map (fun π => σ * π) =
      PMF.uniformOfFintype (Equiv.Perm (Fin m)) :=
    PMF.uniformOfFintype_map_equiv (Equiv.mulLeft σ)
  conv_rhs => rw [← hbij]
  rw [PMF.bind_map]
  rfl

/-- `evalPerm F` preserves `t`-lossiness: if `F` is `t`-lossy on all finite input laws, so is
`evalPerm F`. -/
theorem mutualInfo_evalPerm_le {m : ℕ} {α β : Type*} [Finite α] [Finite β]
    (F : (Fin m → α) → PMF β) {t : ℝ}
    (hloss : ∀ X : PMF (Fin m → α), PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·)) ≤ t)
    (X : PMF (Fin m → α)) :
    PMF.mutualInfo (X.bind fun xs => (evalPerm F xs).map (xs, ·)) ≤ t := by
  let XY : PMF ((Fin m → α) × (Fin m → α)) :=
    X.bind fun xs =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
        (fun π : Equiv.Perm (Fin m) => (xs, xs ∘ π))
  have heq : (X.bind fun xs => (evalPerm F xs).map (xs, ·)) =
      XY.bind fun ab => (F ab.2).map (ab.1, ·) := by
    simp only [XY, evalPerm, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  rw [heq]
  exact (mutualInfo_markov_left_le XY F).trans (hloss (XY.map Prod.snd))

/-- **single-distribution stability (sharp)** (Drucker): any `t`-lossy channel
`F : (Fin (k + 1) → α) → PMF β` satisfies
`E_{x ← D}[Δ(F(D^k, x); F(D^{k+1}))] ≤ min(√((ln 2 / 2) * t / (k + 1)), 1 - 2^(-t/(k+1) - 1))`.
-/
theorem singleDistStable_of_mutualInfo_le {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (k + 1) → α) → PMF β) {t : ℝ}
    (hloss : ∀ X : PMF (Fin (k + 1) → α),
      PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·)) ≤ t)
    (D : PMF α) :
    ∑ x : α, (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D) ≤
      min (Real.sqrt (Real.log 2 / 2 * (t / (k + 1 : ℝ))))
        (1 - (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 1)) := by
  classical
  let X : PMF (Fin (k + 1) → α) := PMF.iid D (k + 1)
  have hcoord_symm : ∀ i : Fin (k + 1),
      (X.bind fun xs => (evalPerm F xs).map (xs i, ·)) =
        D.bind fun x => (evalPermSingleInsert F D x).map (x, ·) := by
    intro i
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
    have hX_perm : X.map (fun xs j => xs (σ j)) = X := by
      simpa only [X, PMF.iid_eq_pi] using PMF.pi_map_comp_equiv D σ
    conv_lhs => rw [← hX_perm]
    rw [PMF.bind_map]
    have hcomp : ∀ xs : Fin (k + 1) → α,
        (evalPerm F (fun j => xs (σ j))).map (xs (σ i), ·) = (evalPerm F xs).map (xs 0, ·) := by
      intro xs
      simp only [σ, Equiv.swap_apply_right]
      rw [show (fun j => xs (Equiv.swap 0 i j)) = xs ∘ Equiv.swap 0 i from rfl,
        evalPerm_comp_perm]
    simp_rw [Function.comp_def, hcomp]
    simp only [X, PMF.iid_eq_pi, PMF.pi_fin_succ, evalPermSingleInsert, PMF.bind_bind,
      PMF.bind_map, PMF.map_bind, Function.comp_def, Fin.cons_zero]
  have hmi_sum := sum_mutualInfo_coord_le_mutualInfo_pi (fun _ : Fin (k + 1) => D) (evalPerm F)
  have hmi_total : PMF.mutualInfo (X.bind fun xs => (evalPerm F xs).map (xs, ·)) ≤ t :=
    mutualInfo_evalPerm_le F hloss X
  have hmi_coord : PMF.mutualInfo (D.bind fun x => (evalPermSingleInsert F D x).map (x, ·)) ≤
      t / (k + 1 : ℝ) := by
    have hsum_eq : ∑ i : Fin (k + 1),
        PMF.mutualInfo (X.bind fun xs => (evalPerm F xs).map (xs i, ·)) =
        (k + 1 : ℝ) * PMF.mutualInfo (D.bind fun x => (evalPermSingleInsert F D x).map (x, ·)) := by
      simp_rw [hcoord_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hmi_sum' : ∑ i : Fin (k + 1),
        PMF.mutualInfo (X.bind fun xs => (evalPerm F xs).map (xs i, ·)) ≤
        PMF.mutualInfo (X.bind fun xs => (evalPerm F xs).map (xs, ·)) := by
      simpa only [X, PMF.iid_eq_pi] using hmi_sum
    have hmul : (k + 1 : ℝ) *
        PMF.mutualInfo (D.bind fun x => (evalPermSingleInsert F D x).map (x, ·)) ≤ t := by
      linarith
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    exact (le_div_iff₀' hk_pos).mpr hmul
  have hmarg : D.bind (evalPermSingleInsert F D) = evalPermSingle F D := by
    unfold evalPermSingle evalPermSingleInsert
    simp only [PMF.iid_eq_pi, PMF.pi_fin_succ, PMF.bind_bind, PMF.bind_map]
    rfl
  have hkl_exp : ∑ x : α, (D x).toReal *
      klBits (evalPermSingleInsert F D x) (evalPermSingle F D) ≤ t / (k + 1 : ℝ) := by
    rw [← hmarg, ← mutualInfo_bind_pair_eq_sum_klBits]
    exact hmi_coord
  have hD_sum : ∑ x : α, (D x).toReal = 1 := PMF.sum_toReal D
  refine le_min ?_ ?_
  · -- Bound 1: Pinsker + Cauchy–Schwarz.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : α => Real.sqrt (D x).toReal)
      (fun x : α => Real.sqrt (D x).toReal *
        dist (evalPermSingleInsert F D x) (evalPermSingle F D))
    have hL : (∑ x : α, Real.sqrt (D x).toReal *
        (Real.sqrt (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D))) =
        ∑ x : α, (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hR1 : ∑ x : α, (Real.sqrt (D x).toReal) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      exact hD_sum
    have hR2 : ∑ x : α, (Real.sqrt (D x).toReal *
        dist (evalPermSingleInsert F D x) (evalPermSingle F D)) ^ 2 ≤
        Real.log 2 / 2 * (t / (k + 1 : ℝ)) := by
      calc ∑ x : α, (Real.sqrt (D x).toReal *
              dist (evalPermSingleInsert F D x) (evalPermSingle F D)) ^ 2
          = ∑ x : α, (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ ∑ x : α, (D x).toReal *
              (Real.log 2 / 2 * klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : D x = 0
            · simp [hx]
            · have hsupp : (evalPermSingleInsert F D x).support ⊆ (evalPermSingle F D).support := by
                rw [← hmarg]
                exact support_subset_bind_of_mem_support ((PMF.mem_support_iff D x).mpr hx)
              have hp := dist_le_sqrt_log_two_div_two_mul_klBits hsupp
              have hsq : dist (evalPermSingleInsert F D x) (evalPermSingle F D) ^ 2 ≤
                  Real.log 2 / 2 * klBits (evalPermSingleInsert F D x) (evalPermSingle F D) := by
                have hkl_nn : 0 ≤ Real.log 2 / 2 *
                    klBits (evalPermSingleInsert F D x) (evalPermSingle F D) :=
                  mul_nonneg (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))
                    (klBits_nonneg hsupp)
                calc dist _ _ ^ 2
                    ≤ (Real.sqrt (Real.log 2 / 2 * klBits _ _)) ^ 2 :=
                      pow_le_pow_left₀ dist_nonneg hp 2
                  _ = Real.log 2 / 2 * klBits _ _ := Real.sq_sqrt hkl_nn
              exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        _ = Real.log 2 / 2 * ∑ x : α, (D x).toReal *
              klBits (evalPermSingleInsert F D x) (evalPermSingle F D) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ Real.log 2 / 2 * (t / (k + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hkl_exp
              (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))
    rw [hL, hR1, one_mul] at hcs
    have hsum_nn : 0 ≤ ∑ x : α, (D x).toReal *
        dist (evalPermSingleInsert F D x) (evalPermSingle F D) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg dist_nonneg
    calc ∑ x : α, (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D)
        = Real.sqrt ((∑ x : α, (D x).toReal *
            dist (evalPermSingleInsert F D x) (evalPermSingle F D)) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (Real.log 2 / 2 * (t / (k + 1 : ℝ))) :=
          Real.sqrt_le_sqrt (hcs.trans hR2)
  · -- Bound 2: Bretagnolle–Huber + Jensen on `exp`.
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbh : ∑ x : α, (D x).toReal *
        ((1 / 2 : ℝ) * Real.exp (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) *
          Real.log 2)) ≤
        1 - ∑ x : α, (D x).toReal *
          dist (evalPermSingleInsert F D x) (evalPermSingle F D) := by
      have h1sub : 1 - ∑ x : α, (D x).toReal *
          dist (evalPermSingleInsert F D x) (evalPermSingle F D) =
          ∑ x : α, (D x).toReal *
            (1 - dist (evalPermSingleInsert F D x) (evalPermSingle F D)) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hD_sum]
      rw [h1sub]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : D x = 0
      · simp [hx]
      · have hsupp : (evalPermSingleInsert F D x).support ⊆ (evalPermSingle F D).support := by
          rw [← hmarg]
          exact support_subset_bind_of_mem_support ((PMF.mem_support_iff D x).mpr hx)
        have hstep := one_sub_dist_ge_half_rpow_neg_klBits hsupp
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)] at hstep
        exact mul_le_mul_of_nonneg_left hstep ENNReal.toReal_nonneg
    have hjensen := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun x : α => (D x).toReal)
      (p := fun x : α => -(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) * Real.log 2)
      (fun _ _ => ENNReal.toReal_nonneg) hD_sum (fun _ _ => Set.mem_univ _)
    have harg : -(t / (k + 1 : ℝ)) * Real.log 2 ≤
        ∑ x : α, (D x).toReal *
          (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) * Real.log 2) := by
      have heq : ∑ x : α, (D x).toReal *
          (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) * Real.log 2) =
          -(∑ x : α, (D x).toReal *
            klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) * Real.log 2 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq]
      nlinarith
    have hhalf : (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 1) =
        (1 / 2 : ℝ) * Real.exp (-(t / (k + 1 : ℝ)) * Real.log 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
      ring
    have hlow : (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 1) ≤
        ∑ x : α, (D x).toReal *
          ((1 / 2 : ℝ) * Real.exp (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) *
            Real.log 2)) := by
      rw [hhalf]
      have hfactor : ∑ x : α, (D x).toReal *
          ((1 / 2 : ℝ) * Real.exp (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) *
            Real.log 2)) =
          (1 / 2 : ℝ) * ∑ x : α, (D x).toReal *
            Real.exp (-(klBits (evalPermSingleInsert F D x) (evalPermSingle F D)) *
              Real.log 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg).trans ?_) (by norm_num)
      simpa only [smul_eq_mul] using hjensen
    linarith

/-- **single-distribution stability** (verbatim paper bound,): follows immediately from the
sharper `singleDistStable_of_mutualInfo_le`.
-/
theorem proposition39 {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (k + 1) → α) → PMF β) {t : ℝ}
    (hloss : ∀ X : PMF (Fin (k + 1) → α),
      PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·)) ≤ t)
    (D : PMF α) :
    ∑ x : α, (D x).toReal * dist (evalPermSingleInsert F D x) (evalPermSingle F D) ≤
      min (Real.sqrt (Real.log 2 / 2 * ((t + 1) / (k + 1 : ℝ))))
        (1 - (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 3)) := by
  refine (singleDistStable_of_mutualInfo_le F hloss D).trans (min_le_min ?_ ?_)
  · apply Real.sqrt_le_sqrt
    gcongr
    linarith
  · apply sub_le_sub_left
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### Two-distribution stability: distributional stability and two-distribution stability (+
literal counterexample) -/

/-- Concatenate a `(k + 1)`-tuple and a `k`-tuple into a `(2k + 1)`-tuple. -/
@[expose] def joinTuple {k : ℕ} {α : Type*} (xs : Fin (k + 1) → α) (ys : Fin k → α) :
    Fin (2 * k + 1) → α :=
  fun i => if h : i.val < k + 1 then xs ⟨i.val, h⟩ else ys ⟨i.val - (k + 1), by omega⟩

/-- `F(D_0^{k+1}, D_1^k)`: draw `k + 1` samples from `D_0`, `k` samples from `D_1`, randomly
permute all `2k + 1` inputs, and evaluate `F`. -/
@[expose] noncomputable def evalPermPair {k : ℕ} {α β : Type*}
    (F : (Fin (2 * k + 1) → α) → PMF β) (D₀ D₁ : PMF α) : PMF β :=
  (PMF.iid D₀ (k + 1)).bind fun xs =>
    (PMF.iid D₁ k).bind fun ys =>
      evalPerm F (joinTuple xs ys)

/-- `F(D_0^k, D_1^k, x)`: insert `x` together with `k` draws from `D_0` and `k` draws from `D_1`,
randomly permuted, into `F`. -/
@[expose] noncomputable def evalPermPairInsert {k : ℕ} {α β : Type*}
    (F : (Fin (2 * k + 1) → α) → PMF β) (D₀ D₁ : PMF α) (x : α) : PMF β :=
  (PMF.iid D₀ k).bind fun xs =>
    (PMF.iid D₁ k).bind fun ys =>
      evalPerm F (joinTuple (Fin.cons x xs) ys)

/-- Two-distribution permutation stability: a channel `F` on `m = 2k + 1` inputs is
`δ`-stable over `(D₀, D₁)` if `E_{x ← D₀}[Δ(F(D₀^k, D₁^k, x); F(D₀^{k+1}, D₁^k))] ≤ δ`. -/
@[expose] def IsDistStable {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (2 * k + 1) → α) → PMF β) (D₀ D₁ : PMF α) (δ : ℝ) : Prop :=
  ∑ x : α, (D₀ x).toReal * dist (evalPermPairInsert F D₀ D₁ x) (evalPermPair F D₀ D₁) ≤ δ

/-- Two-distribution permutation stability from bounded mutual information: for `m = 2k + 1`, any
channel `F` with mutual information at most `t` is `δ`-stable over every pair `(D₀, D₁)` with
`δ = min(√((t * ln 2) / (m + 1)), 1 - 2^(-(2t / (m + 1)) - 1))`. -/
theorem isDistStable_of_mutualInfo_le {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (2 * k + 1) → α) → PMF β) {t : ℝ}
    (hloss : ∀ X : PMF (Fin (2 * k + 1) → α),
      PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·)) ≤ t)
    (D₀ D₁ : PMF α) :
    IsDistStable F D₀ D₁
      (min (Real.sqrt (t * Real.log 2 / ((2 * k + 1 : ℝ) + 1)))
        (1 - (2 : ℝ) ^ (-(2 * t / ((2 * k + 1 : ℝ) + 1)) - 1))) := by
  classical
  let G : Equiv.Perm (Fin (2 * k + 1)) → (Fin (k + 1) → α) → PMF β :=
    fun π xs => (PMF.iid D₁ k).bind fun ys => F (joinTuple xs ys ∘ π)
  have hG_loss : ∀ π : Equiv.Perm (Fin (2 * k + 1)),
      ∀ X : PMF (Fin (k + 1) → α),
        PMF.mutualInfo (X.bind fun xs => (G π xs).map (xs, ·)) ≤ t := by
    intro π X
    let XY : PMF ((Fin (k + 1) → α) × (Fin (2 * k + 1) → α)) :=
      X.bind fun xs => (PMF.iid D₁ k).map fun ys => (xs, joinTuple xs ys ∘ π)
    have heq : (X.bind fun xs => (G π xs).map (xs, ·)) =
        XY.bind fun ab => (F ab.2).map (ab.1, ·) := by
      simp only [XY, G, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
    rw [heq]
    exact (mutualInfo_markov_left_le XY F).trans (hloss (XY.map Prod.snd))
  have havg_eval : ∀ xs : Fin (k + 1) → α,
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind (fun π => evalPerm (G π) xs) =
        (PMF.iid D₁ k).bind fun ys => evalPerm F (joinTuple xs ys) := by
    intro xs
    simp only [evalPerm, G]
    rw [PMF.bind_comm]
    calc (PMF.uniformOfFintype (Equiv.Perm (Fin (k + 1)))).bind (fun σ =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
              (PMF.iid D₁ k).bind fun ys => F (joinTuple (xs ∘ σ) ys ∘ π))
        = (PMF.uniformOfFintype (Equiv.Perm (Fin (k + 1)))).bind (fun σ =>
            (PMF.iid D₁ k).bind fun ys =>
              (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
                F (joinTuple (xs ∘ σ) ys ∘ π)) := by
          congr 1; funext σ; exact PMF.bind_comm _ _ _
      _ = (PMF.uniformOfFintype (Equiv.Perm (Fin (k + 1)))).bind (fun σ =>
            (PMF.iid D₁ k).bind fun ys =>
              (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
                F (joinTuple xs ys ∘ π)) := by
          congr 1; funext σ; congr 1; funext ys
          let σHat : Equiv.Perm (Fin (2 * k + 1)) :=
            { toFun := fun i =>
                if h : i.val < k + 1 then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i
              invFun := fun i =>
                if h : i.val < k + 1 then ⟨(σ.symm ⟨i.val, h⟩).val, by omega⟩ else i
              left_inv := fun i => by
                by_cases h : i.val < k + 1
                · simp [h, (σ ⟨i.val, h⟩).isLt]
                · simp [h]
              right_inv := fun i => by
                by_cases h : i.val < k + 1
                · simp [h, (σ.symm ⟨i.val, h⟩).isLt]
                · simp [h] }
          have hjoin : joinTuple (xs ∘ σ) ys = joinTuple xs ys ∘ σHat := by
            funext i
            by_cases h : i.val < k + 1
            · have hlt : (σ ⟨i.val, h⟩).val < k + 1 := (σ ⟨i.val, h⟩).isLt
              simp only [joinTuple, σHat, Function.comp_apply, Equiv.coe_fn_mk, h, hlt, ↓reduceDIte]
            · simp only [joinTuple, σHat, Function.comp_apply, Equiv.coe_fn_mk, h, ↓reduceDIte]
          rw [hjoin]
          exact evalPerm_comp_perm F (joinTuple xs ys) σHat
      _ = (PMF.iid D₁ k).bind fun ys =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
              F (joinTuple xs ys ∘ π) := PMF.bind_const _ _
  have hpair_eq : evalPermPair F D₀ D₁ =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind
        fun π => evalPermSingle (G π) D₀ := by
    simp only [evalPermPair, evalPermSingle]
    conv_rhs => rw [PMF.bind_comm]
    congr 1; funext xs
    exact (havg_eval xs).symm
  have hinsert_eq : ∀ x : α, evalPermPairInsert F D₀ D₁ x =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind
        fun π => evalPermSingleInsert (G π) D₀ x := by
    intro x
    simp only [evalPermPairInsert, evalPermSingleInsert]
    conv_rhs => rw [PMF.bind_comm]
    congr 1; funext xs
    exact (havg_eval (Fin.cons x xs)).symm
  have hdist_le : ∀ x : α,
      dist (evalPermPairInsert F D₀ D₁ x) (evalPermPair F D₀ D₁) ≤
        ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))) π).toReal *
            dist (evalPermSingleInsert (G π) D₀ x) (evalPermSingle (G π) D₀) := by
    intro x
    rw [hinsert_eq x, hpair_eq]
    have h1 := PMF.dist_map_le
      ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
        (evalPermSingleInsert (G π) D₀ x).map (π, ·))
      ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))).bind fun π =>
        (evalPermSingle (G π) D₀).map (π, ·))
      Prod.snd
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun y : β => y) = id from rfl, PMF.map_id] at h1
    rw [PMF.dist_bind_pair] at h1
    exact h1
  unfold IsDistStable
  calc ∑ x : α, (D₀ x).toReal * dist (evalPermPairInsert F D₀ D₁ x) (evalPermPair F D₀ D₁)
      ≤ ∑ x : α, (D₀ x).toReal *
          ∑ π : Equiv.Perm (Fin (2 * k + 1)),
            ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))) π).toReal *
              dist (evalPermSingleInsert (G π) D₀ x) (evalPermSingle (G π) D₀) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdist_le x) ENNReal.toReal_nonneg
    _ = ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))) π).toReal *
            ∑ x : α, (D₀ x).toReal *
              dist (evalPermSingleInsert (G π) D₀ x) (evalPermSingle (G π) D₀) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ π : Equiv.Perm (Fin (2 * k + 1)),
          ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * k + 1)))) π).toReal *
            min (Real.sqrt (Real.log 2 / 2 * (t / (k + 1 : ℝ))))
              (1 - (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 1)) :=
        Finset.sum_le_sum fun π _ =>
          mul_le_mul_of_nonneg_left (singleDistStable_of_mutualInfo_le (G π) (hG_loss π) D₀)
            ENNReal.toReal_nonneg
    _ = min (Real.sqrt (Real.log 2 / 2 * (t / (k + 1 : ℝ))))
          (1 - (2 : ℝ) ^ (-(t / (k + 1 : ℝ)) - 1)) := by
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    _ = min (Real.sqrt (t * Real.log 2 / ((2 * k + 1 : ℝ) + 1)))
          (1 - (2 : ℝ) ^ (-(2 * t / ((2 * k + 1 : ℝ) + 1)) - 1)) := by
        have hk : (k + 1 : ℝ) ≠ 0 := by positivity
        have h1 : Real.log 2 / 2 * (t / (k + 1 : ℝ)) =
            t * Real.log 2 / ((2 * k + 1 : ℝ) + 1) := by field_simp; ring
        have h2 : t / (k + 1 : ℝ) = 2 * t / ((2 * k + 1 : ℝ) + 1) := by field_simp; ring
        rw [h1, h2]

end CslibFrontier.Probability.MutualInformation
