/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I.i.d. Random Restrictions, Switching Lemma, and Decision-Tree Coin Bounds

This module develops the i.i.d. random-restriction version of Håstad's switching lemma
from the counting lemma in `CslibFrontier.Computability.DecisionTree.Switching`, together
with decision-tree pruning and coin-problem distinguishing upper bounds:

* `restrictCoordPMF`, `iidRestrictPMF`: i.i.d. `p`-random restrictions on
  `PartialAssignment (Fin n)`.
* `composeAssign`, `iidRestrictPMF_bind_compose`: composing independent `p₁` and `p₂` random
  restrictions yields a `p₁ * p₂` random restriction.
* `iidRestrictPMF_bind_fill`: filling an i.i.d. `p`-random restriction with `BSC_q` noise
  yields `BSC_{(1-p)/2 + p q}` noise.
* `iid_switching_le`: for a `k`-DNF `F` with distinct variables per term,
  `Pr_{ρ ~ R_p}[DT(F|_ρ) ≥ s] ≤ (8 p k / (1 - p))^s`.
* `pruneTree`: pruning repeated queries along root-to-leaf paths.
* `bsc_distinguish_decisionTree_le`: a decision tree of depth `d` distinguishes
  `BSC_{1/2 - γ}` from `BSC_{1/2}` with advantage at most `d * γ`.
* `coin_distinguish_le_of_iidRestrict`: coupling bound reducing coin-distinguishing
  advantage to decision-tree collapse under i.i.d. random restrictions.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Cslib.BitString Cslib.Logic.PL Finset
open scoped unitInterval

private theorem pmf_bind_apply_toReal {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b)

private theorem pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  · intro a _; split_ifs <;> simp [PMF.apply_ne_top]

/-! ### I.i.d. random restrictions -/

private noncomputable def restrictCoordWeight (p : I) : Option Bool → ENNReal
  | none => ENNReal.ofReal (p : ℝ)
  | some _ => ENNReal.ofReal ((1 - (p : ℝ)) / 2)

private theorem restrictCoordWeight_sum (p : I) :
    ∑ o : Option Bool, restrictCoordWeight p o = 1 := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [Fintype.sum_option, Fintype.sum_bool]
  dsimp [restrictCoordWeight]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hp0 (by positivity)]
  norm_num

/-- Single-coordinate distribution of an i.i.d. `p`-random restriction: leaves the coordinate
free (`none`) with probability `p`, and fixes it to `false` or `true` with probability
`(1 - p) / 2` each. -/
noncomputable def restrictCoordPMF (p : I) : PMF (Option Bool) :=
  PMF.ofFintype (restrictCoordWeight p) (restrictCoordWeight_sum p)

@[simp] theorem restrictCoordPMF_none (p : I) :
    (restrictCoordPMF p none).toReal = (p : ℝ) := by
  simp [restrictCoordPMF, restrictCoordWeight, ENNReal.toReal_ofReal p.2.1]

@[simp] theorem restrictCoordPMF_some (p : I) (b : Bool) :
    (restrictCoordPMF p (some b)).toReal = (1 - (p : ℝ)) / 2 := by
  have h : 0 ≤ (1 - (p : ℝ)) / 2 := by linarith [p.2.2]
  simp [restrictCoordPMF, restrictCoordWeight, ENNReal.toReal_ofReal h]

/-- The i.i.d. `p`-random restriction distribution `R_p` on `PartialAssignment (Fin n)`. -/
noncomputable def iidRestrictPMF (n : ℕ) (p : I) : PMF (PartialAssignment (Fin n)) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n => restrictCoordPMF p)

/-- Mass of a single partial assignment `ρ` under `iidRestrictPMF n p`. -/
theorem iidRestrictPMF_apply_toReal (n : ℕ) (p : I) (ρ : PartialAssignment (Fin n)) :
    (iidRestrictPMF n p ρ).toReal =
      (p : ℝ) ^ (#ρ.free) * ((1 - (p : ℝ)) / 2) ^ (n - #ρ.free) := by
  rw [iidRestrictPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hsplit : (∏ i : Fin n, (restrictCoordPMF p (ρ i)).toReal) =
      (∏ i ∈ ρ.free, (restrictCoordPMF p (ρ i)).toReal) *
        (∏ i ∈ ρ.freeᶜ, (restrictCoordPMF p (ρ i)).toReal) :=
    (Finset.prod_mul_prod_compl ρ.free _).symm
  rw [hsplit]
  have h1 : ∏ i ∈ ρ.free, (restrictCoordPMF p (ρ i)).toReal = (p : ℝ) ^ (#ρ.free) := by
    calc ∏ i ∈ ρ.free, (restrictCoordPMF p (ρ i)).toReal
        = ∏ _i ∈ ρ.free, (p : ℝ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [PartialAssignment.mem_free.1 hi, restrictCoordPMF_none]
      _ = (p : ℝ) ^ (#ρ.free) := Finset.prod_const _
  have h2 : ∏ i ∈ ρ.freeᶜ, (restrictCoordPMF p (ρ i)).toReal =
      ((1 - (p : ℝ)) / 2) ^ (n - #ρ.free) := by
    have hcard : #ρ.freeᶜ = n - #ρ.free := by
      rw [Finset.card_compl, Fintype.card_fin]
    calc ∏ i ∈ ρ.freeᶜ, (restrictCoordPMF p (ρ i)).toReal
        = ∏ _i ∈ ρ.freeᶜ, ((1 - (p : ℝ)) / 2) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : ρ i ≠ none := by simpa [PartialAssignment.mem_free] using hi
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
          rw [hb, restrictCoordPMF_some]
      _ = ((1 - (p : ℝ)) / 2) ^ (#ρ.freeᶜ) := Finset.prod_const _
      _ = ((1 - (p : ℝ)) / 2) ^ (n - #ρ.free) := by rw [hcard]
  rw [h1, h2]

/-- Sequential composition of partial assignments: `composeAssign ρ₁ ρ₂` keeps `ρ₁` where
it is fixed, and delegates free coordinates of `ρ₁` to `ρ₂`. -/
def composeAssign {ι : Type*} (ρ₁ ρ₂ : PartialAssignment ι) : PartialAssignment ι :=
  fun i => (ρ₁ i).or (ρ₂ i)

@[simp] theorem fill_composeAssign {ι : Type*} (ρ₁ ρ₂ : PartialAssignment ι) (x : ι → Bool) :
    (composeAssign ρ₁ ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  cases h : ρ₁ i <;> simp [composeAssign, PartialAssignment.fill, h]

/-- Composing two independent i.i.d. random restrictions `R_{p₁}` and `R_{p₂}`
yields `R_{p₁ p₂}`. -/
theorem iidRestrictPMF_bind_compose (n : ℕ) (p₁ p₂ : I) :
    (iidRestrictPMF n p₁).bind
      (fun ρ₁ => (iidRestrictPMF n p₂).map (fun ρ₂ => composeAssign ρ₁ ρ₂)) =
      iidRestrictPMF n (p₁ * p₂) := by
  have hcoord : (restrictCoordPMF p₁).bind
      (fun o₁ => (restrictCoordPMF p₂).map (fun o₂ => o₁.or o₂)) =
      restrictCoordPMF (p₁ * p₂) := by
    ext o
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal, Fintype.sum_option, Fintype.sum_bool]
    cases o with
    | none =>
      simp [restrictCoordPMF_none]
    | some b =>
      cases b <;>
        simp only [restrictCoordPMF_none, restrictCoordPMF_some, Option.or_self, reduceCtorEq,
          ↓reduceIte, Option.or_some, Option.getD_none, Option.some.injEq, Bool.false_eq_true,
          Bool.true_eq_false, zero_add, Option.or_none, Option.getD_some, add_zero, mul_zero,
          add_halves, add_sub_cancel, mul_one, Set.Icc.coe_mul] <;>
        · change _ = (1 - (p₁ : ℝ) * (p₂ : ℝ)) / 2
          ring
  have hmap (ρ₁ : PartialAssignment (Fin n)) :
      (iidRestrictPMF n p₂).map (fun ρ₂ => composeAssign ρ₁ ρ₂) =
        Cslib.Probability.PMF.pi fun i =>
          (restrictCoordPMF p₂).map (fun o₂ => (ρ₁ i).or o₂) :=
    (Cslib.Probability.PMF.pi_map (fun _ => restrictCoordPMF p₂)
      (fun i o₂ => (ρ₁ i).or o₂)).symm
  simp_rw [hmap, iidRestrictPMF]
  rw [← Cslib.Probability.PMF.pi_bind (fun _ => restrictCoordPMF p₁)
    (fun _ o₁ => (restrictCoordPMF p₂).map (fun o₂ => o₁.or o₂))]
  exact congrArg Cslib.Probability.PMF.pi (funext fun _ => hcoord)

/-- Filling an i.i.d. `p`-random restriction with `BSC_q` noise produces `BSC_{(1-p)/2 + p q}`
noise. -/
theorem iidRestrictPMF_bind_fill (n : ℕ) (p q : I) :
    (iidRestrictPMF n p).bind
        (fun ρ => (Cslib.BitString.bscNoise (ι := Fin n) q).map (fun x => ρ.fill x)) =
      Cslib.BitString.bscNoise (ι := Fin n) ⟨(1 - (p : ℝ)) / 2 + (p : ℝ) * (q : ℝ),
        by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2],
        by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩ := by
  let r : I := ⟨(1 - (p : ℝ)) / 2 + (p : ℝ) * (q : ℝ),
    by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2],
    by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩
  have hcoord : (restrictCoordPMF p).bind
      (fun o => (Cslib.Probability.PMF.coin q).map (fun x => o.getD x)) =
      Cslib.Probability.PMF.coin r := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal, Fintype.sum_option, Fintype.sum_bool,
      Option.getD_none, Option.getD_some]
    cases b <;>
      simp [restrictCoordPMF_none, restrictCoordPMF_some,
        Cslib.Probability.PMF.coin_apply_toReal] <;>
      · dsimp [r]; ring
  rw [Cslib.BitString.bscNoise_eq_pi, Cslib.BitString.bscNoise_eq_pi]
  have hmap (ρ : PartialAssignment (Fin n)) :
      (Cslib.Probability.PMF.pi fun _ : Fin n => Cslib.Probability.PMF.coin q).map
          (fun x => ρ.fill x) =
        Cslib.Probability.PMF.pi fun i =>
          (Cslib.Probability.PMF.coin q).map (fun x => (ρ i).getD x) :=
    (Cslib.Probability.PMF.pi_map (fun _ => Cslib.Probability.PMF.coin q)
      (fun i x => (ρ i).getD x)).symm
  simp_rw [hmap, iidRestrictPMF]
  rw [← Cslib.Probability.PMF.pi_bind (fun _ => restrictCoordPMF p)
    (fun _ o => (Cslib.Probability.PMF.coin q).map (fun x => o.getD x))]
  exact congrArg Cslib.Probability.PMF.pi (funext fun _ => hcoord)

/-! ### I.i.d. Håstad switching lemma -/

private theorem complexity_comp_fill_le_card_free {n : ℕ}
    (f : BitString n → Bool) (ρ : PartialAssignment (Fin n)) :
    DecisionTree.complexity (fun x => f (ρ.fill x)) ≤ #ρ.free := by
  let t := DecisionTree.queryAll (fun x => f (ρ.fill x)) ρ.free.toList (fun _ => false)
  have ht : t.Computes (fun x => f (ρ.fill x)) := fun x => by
    simp only [t, DecisionTree.eval_queryAll]
    refine PartialAssignment.dependsOn_comp_fill_free f ρ ?_
    intro i hi
    have hi' : i ∈ ρ.free.toList := Finset.mem_toList.2 hi
    simp [hi']
  exact (DecisionTree.complexity_le_depth ht).trans
    ((DecisionTree.depth_queryAll_le _ _ _).trans_eq (by simp))

/-- **I.i.d. Håstad Switching Lemma**: if every term of `F : DNF (Fin n)` has length at most `k`
and distinct variables, then under `R_p` (`p < 1`), the probability that `F|_ρ` has decision tree
complexity at least `s` is at most `(8 p k / (1 - p)) ^ s`. -/
theorem iid_switching_le {n k s : ℕ} (F : DNF (Fin n))
    (hk : ∀ t ∈ F, t.length ≤ k) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (p : I) (hp : (p : ℝ) < 1) :
    ((iidRestrictPMF n p).toOuterMeasure
      {ρ | s ≤ DecisionTree.complexity fun x => DNF.eval (ρ.fill x) F}).toReal ≤
      (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s := by
  classical
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have h1p : (0 : ℝ) < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p2 : (0 : ℝ) ≤ (1 - (p : ℝ)) / 2 := by positivity
  let bad (ρ : PartialAssignment (Fin n)) : Prop :=
    s ≤ DecisionTree.complexity fun x => DNF.eval (ρ.fill x) F
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  have hsum_eq : (∑ ρ : PartialAssignment (Fin n),
      if bad ρ then (iidRestrictPMF n p ρ).toReal else 0) =
      ∑ ℓ ∈ Finset.range (n + 1),
        (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) *
          (#((PartialAssignment.empty.extensions ℓ).filter bad) : ℝ) := by
    have hfib : (∑ ρ : PartialAssignment (Fin n),
        if bad ρ then (iidRestrictPMF n p ρ).toReal else 0) =
        ∑ ℓ ∈ Finset.range (n + 1),
          ∑ ρ ∈ (PartialAssignment.empty (ι := Fin n)).extensions ℓ,
            if bad ρ then (iidRestrictPMF n p ρ).toReal else 0 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun ρ _ => by simp
        ext ρ
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
          PartialAssignment.mem_extensions, PartialAssignment.extends_empty, true_and,
          true_iff]
        exact ⟨#ρ.free, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
          rfl⟩
      · intro ℓ₁ _ ℓ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ρ h1 h2
        rw [PartialAssignment.mem_extensions] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    change (∑ ρ, if bad ρ then (iidRestrictPMF n p ρ).toReal else 0) = _
    rw [hfib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hterm : ∑ ρ ∈ (PartialAssignment.empty (ι := Fin n)).extensions ℓ,
        (if bad ρ then (iidRestrictPMF n p ρ).toReal else 0) =
        ∑ ρ ∈ (PartialAssignment.empty (ι := Fin n)).extensions ℓ,
          if bad ρ then (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) else 0 := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [PartialAssignment.mem_extensions] at hρ
      rw [iidRestrictPMF_apply_toReal, hρ.2]
    rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine le_trans (b := ∑ ℓ ∈ Finset.range (n + 1),
      (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) *
        (#((PartialAssignment.empty.extensions ℓ).filter bad) : ℝ))
    (le_of_eq ((Finset.sum_congr rfl fun ρ _ => by congr).trans hsum_eq)) ?_
  have hle_sum : (∑ ℓ ∈ Finset.range (n + 1),
      (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) *
        (#((PartialAssignment.empty.extensions ℓ).filter bad) : ℝ)) ≤
      ∑ ℓ ∈ Finset.range (n + 1),
        if s ≤ ℓ then
          (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
            ((n.choose (ℓ - s) : ℝ) * (p : ℝ) ^ (ℓ - s) * (1 - (p : ℝ)) ^ (n - (ℓ - s)))
        else 0 := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
    split_ifs with hsℓ
    · have hsw := DNF.card_switching_le hk hnd (PartialAssignment.empty (ι := Fin n)) ℓ s
      have hcard_ext : #((PartialAssignment.empty (ι := Fin n)).extensions (ℓ - s)) =
          n.choose (ℓ - s) * 2 ^ (n - (ℓ - s)) := by
        rw [PartialAssignment.card_extensions, PartialAssignment.free_empty, Finset.card_univ,
          Fintype.card_fin]
      have hswR : (#((PartialAssignment.empty (ι := Fin n)).extensions ℓ |>.filter bad) : ℝ) ≤
          (n.choose (ℓ - s) : ℝ) * 2 ^ (n - (ℓ - s)) * (4 * (k : ℝ)) ^ s := by
        exact_mod_cast hsw.trans_eq (by rw [hcard_ext])
      calc (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) *
            (#((PartialAssignment.empty (ι := Fin n)).extensions ℓ |>.filter bad) : ℝ)
          ≤ (p : ℝ) ^ ℓ * ((1 - (p : ℝ)) / 2) ^ (n - ℓ) *
              ((n.choose (ℓ - s) : ℝ) * 2 ^ (n - (ℓ - s)) * (4 * (k : ℝ)) ^ s) := by gcongr
        _ = (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
              ((n.choose (ℓ - s) : ℝ) * (p : ℝ) ^ (ℓ - s) * (1 - (p : ℝ)) ^ (n - (ℓ - s))) := by
            have hℓ_split : ℓ = s + (ℓ - s) := (Nat.add_sub_cancel' hsℓ).symm
            have hn_sub : n - (ℓ - s) = (n - ℓ) + s := by omega
            have hpow_p : (p : ℝ) ^ ℓ = (p : ℝ) ^ s * (p : ℝ) ^ (ℓ - s) :=
              (congrArg ((p : ℝ) ^ ·) hℓ_split).trans (pow_add _ _ _)
            have hpow_2 : (2 : ℝ) ^ (n - (ℓ - s)) = (2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ s := by
              rw [hn_sub, pow_add]
            have hpow_1p : (1 - (p : ℝ)) ^ (n - (ℓ - s)) =
                (1 - (p : ℝ)) ^ (n - ℓ) * (1 - (p : ℝ)) ^ s := by
              rw [hn_sub, pow_add]
            have h8pow : (8 : ℝ) ^ s = (2 : ℝ) ^ s * (4 : ℝ) ^ s := by
              rw [← mul_pow]; norm_num
            simp only [div_pow, mul_pow]
            rw [h8pow, hpow_p, hpow_2, hpow_1p]
            have h2ne : (2 : ℝ) ^ (n - ℓ) ≠ 0 := by positivity
            have h1pne : (1 - (p : ℝ)) ^ s ≠ 0 := by positivity
            field_simp
    · have h0 : #((PartialAssignment.empty (ι := Fin n)).extensions ℓ |>.filter bad) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ hρ hbad
        rw [PartialAssignment.mem_extensions] at hρ
        have hcomp := complexity_comp_fill_le_card_free (fun x => DNF.eval x F) ρ
        have : s ≤ #ρ.free := hbad.trans hcomp
        omega
      simp [h0]
  refine hle_sum.trans ?_
  have hsum_bin : (∑ ℓ ∈ Finset.range (n + 1),
      if s ≤ ℓ then
        (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
          ((n.choose (ℓ - s) : ℝ) * (p : ℝ) ^ (ℓ - s) * (1 - (p : ℝ)) ^ (n - (ℓ - s)))
      else 0) ≤
      (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) := by
    rw [Finset.mul_sum]
    have hle_shift : (∑ ℓ ∈ Finset.range (n + 1),
        if s ≤ ℓ then
          (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
            ((n.choose (ℓ - s) : ℝ) * (p : ℝ) ^ (ℓ - s) * (1 - (p : ℝ)) ^ (n - (ℓ - s)))
        else 0) =
        ∑ m ∈ Finset.range (n + 1) with m + s ≤ n,
          (8 * (p : ℝ) * k / (1 - (p : ℝ))) ^ s *
            ((n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ℓ _ => ℓ - s) (fun ℓ hℓ => ?_) (fun ℓ₁ h₁ ℓ₂ h₂ h => ?_)
        (fun m hm => ?_) (fun ℓ _ => rfl)
      · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hℓ ⊢
        omega
      · simp only [Finset.mem_filter] at h₁ h₂
        omega
      · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hm
        exact ⟨m + s, by simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]; omega,
          Nat.add_sub_cancel m s⟩
    rw [hle_shift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun m _ _ => by positivity
  refine hsum_bin.trans_eq ?_
  have hbinom : ∑ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) = 1 := by
    have := (add_pow (p : ℝ) (1 - (p : ℝ)) n).symm
    simp only [add_sub_cancel, one_pow] at this
    refine (Finset.sum_congr rfl fun m _ => ?_).trans this
    ring
  rw [hbinom, mul_one]

/-! ### Pruning decision trees and bounding coin-problem distinguishing advantage -/

private def pruneAux {ι β : Type*} [DecidableEq ι] (seen : ι → Option Bool) :
    DecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    match seen i with
    | some false => pruneAux seen t₀
    | some true => pruneAux seen t₁
    | none => .node i (pruneAux (Function.update seen i (some false)) t₀)
        (pruneAux (Function.update seen i (some true)) t₁)

/-- Prune repeated coordinate queries along every root-to-leaf path of a decision tree. -/
def pruneTree {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) : DecisionTree ι β :=
  pruneAux (fun _ => none) t

private inductive NoRepeat {ι β : Type*} [DecidableEq ι] : Finset ι → DecisionTree ι β → Prop
  | leaf (S : Finset ι) (b : β) : NoRepeat S (.leaf b)
  | node {S : Finset ι} {i : ι} {t₀ t₁ : DecisionTree ι β} :
      i ∉ S → NoRepeat (insert i S) t₀ → NoRepeat (insert i S) t₁ →
      NoRepeat S (.node i t₀ t₁)

private theorem eval_pruneAux {ι β : Type*} [DecidableEq ι] (seen : ι → Option Bool)
    (t : DecisionTree ι β) (x : ι → Bool) (h : ∀ i b, seen i = some b → x i = b) :
    (pruneAux seen t).eval x = t.eval x := by
  induction t generalizing seen with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux, DecisionTree.eval_node]
    cases hs : seen i with
    | some b =>
      have hx : x i = b := h i b hs
      cases b
      · simp only [hx, Bool.cond_false]
        exact ih₀ seen h
      · simp only [hx, Bool.cond_true]
        exact ih₁ seen h
    | none =>
      simp only [DecisionTree.eval_node]
      cases hx : x i
      · exact ih₀ _ fun j b hj => by
          by_cases hji : j = i
          · subst hji; simp_all
          · exact h j b (by simpa [Function.update_of_ne hji] using hj)
      · exact ih₁ _ fun j b hj => by
          by_cases hji : j = i
          · subst hji; simp_all
          · exact h j b (by simpa [Function.update_of_ne hji] using hj)

theorem eval_pruneTree {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    (pruneTree t).eval x = t.eval x :=
  eval_pruneAux _ t x fun _ _ h => by simp at h

private theorem depth_pruneAux_le {ι β : Type*} [DecidableEq ι] (seen : ι → Option Bool)
    (t : DecisionTree ι β) : (pruneAux seen t).depth ≤ t.depth := by
  induction t generalizing seen with
  | leaf b => simp [pruneAux]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux, DecisionTree.depth_node]
    cases seen i with
    | some b =>
      cases b
      · exact (ih₀ seen).trans (by omega)
      · exact (ih₁ seen).trans (by omega)
    | none =>
      have h0 := ih₀ (Function.update seen i (some false))
      have h1 := ih₁ (Function.update seen i (some true))
      simp only [DecisionTree.depth_node]
      omega

theorem depth_pruneTree_le {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) :
    (pruneTree t).depth ≤ t.depth :=
  depth_pruneAux_le _ t

private theorem noRepeat_pruneAux {ι β : Type*} [DecidableEq ι] (S : Finset ι)
    (seen : ι → Option Bool) (hS : ∀ i, i ∈ S ↔ (seen i).isSome) (t : DecisionTree ι β) :
    NoRepeat S (pruneAux seen t) := by
  induction t generalizing S seen with
  | leaf b => exact NoRepeat.leaf S b
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pruneAux]
    cases hs : seen i with
    | some b =>
      cases b
      · exact ih₀ S seen hS
      · exact ih₁ S seen hS
    | none =>
      refine NoRepeat.node (fun hi => by simp [hS, hs] at hi) ?_ ?_
      · refine ih₀ (insert i S) (Function.update seen i (some false)) fun j => ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hS j]
      · refine ih₁ (insert i S) (Function.update seen i (some true)) fun j => ?_
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hS j]

private theorem noRepeat_pruneTree {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) :
    NoRepeat ∅ (pruneTree t) :=
  noRepeat_pruneAux ∅ _ (fun _ => by simp) t

private theorem eval_eq_of_noRepeat {ι β : Type*} [DecidableEq ι] {S : Finset ι}
    {t : DecisionTree ι β} (ht : NoRepeat S t) {x y : ι → Bool} (h : ∀ j, j ∉ S → x j = y j) :
    t.eval x = t.eval y := by
  induction ht with
  | leaf _ b => rfl
  | node hi h₀ h₁ ih₀ ih₁ =>
    rename_i S' i' t₀ t₁
    have hxi : x i' = y i' := h i' hi
    simp only [DecisionTree.eval_node, hxi]
    cases y i'
    · exact ih₀ fun j hj => h j fun hjS => hj (Finset.mem_insert_of_mem hjS)
    · exact ih₁ fun j hj => h j fun hjS => hj (Finset.mem_insert_of_mem hjS)

private theorem bernoulliAverage_cond_update {n : ℕ} (p : ℝ) (i : Fin n)
    (f₀ f₁ : BitString n → ℝ)
    (hf₀ : ∀ x : BitString n, f₀ (Function.update x i true) = f₀ x)
    (hf₁ : ∀ x : BitString n, f₁ (Function.update x i false) = f₁ x) :
    bernoulliAverage p (fun x => cond (x i) (f₁ x) (f₀ x)) =
      (1 - p) * bernoulliAverage p f₀ + p * bernoulliAverage p f₁ := by
  have hsplit (g : BitString n → ℝ) (hb : Bool)
      (hg : ∀ x : BitString n, g (Function.update x i (!hb)) = g x) :
      (∑ x : BitString n with x i = hb, bernoulliWeight p x * g x) =
        (if hb then p else 1 - p) * bernoulliAverage p g := by
    let F0 : Finset (BitString n) := Finset.univ.filter fun x => x i = false
    let F1 : Finset (BitString n) := Finset.univ.filter fun x => x i = true
    have hpart : ∀ h : BitString n → ℝ,
        ∑ x : BitString n, bernoulliWeight p x * h x =
          (∑ x ∈ F0, bernoulliWeight p x * h x) + (∑ x ∈ F1, bernoulliWeight p x * h x) := by
      intro h
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BitString n => x i = false)]
      congr 1
      refine Finset.sum_congr (by ext x; simp [F1]) fun _ _ => rfl
    have hprod_off (x : BitString n) (c : Bool) :
        bernoulliWeight p (Function.update x i c) =
          (if c then p else 1 - p) *
            ∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p := by
      rw [bernoulliWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hbijection (c : Bool) (fc : BitString n → ℝ)
        (hfc : ∀ x, fc (Function.update x i (!c)) = fc x) :
        (∑ x : BitString n with x i = c, bernoulliWeight p x * fc x) =
          (if c then p else 1 - p) *
            ∑ x ∈ F0, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * fc x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
      · intro x _; simp [F0]
      · intro x₁ hx₁ x₂ hx₂ heq
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          rw [hx₁, hx₂]
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro y hy
        refine ⟨Function.update y i c, by simp, ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact (Finset.mem_filter.1 hy).2.symm
        · simp [Function.update_of_ne hj]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hx' : Function.update x i c = x := by
          ext j; by_cases hj : j = i <;> simp [hj, hx]
        have h1 : bernoulliWeight p x =
            (if c then p else 1 - p) *
              ∏ j ∈ Finset.univ.erase i, if (Function.update x i false) j then p else 1 - p := by
          conv_lhs => rw [← hx', hprod_off x c]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : fc x = fc (Function.update x i false) := by
          cases c
          · rw [← hx']
            simp [(hfc (Function.update x i false)).symm]
          · exact (hfc x).symm
        rw [h1, h2]
        ring
    have hsum_full : bernoulliAverage p g =
        ∑ x ∈ F0, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * g x := by
      unfold bernoulliAverage
      rw [hpart]
      have h0 : ∑ x ∈ F0, bernoulliWeight p x * g x =
          (1 - p) * ∑ x ∈ F0, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * g x := by
        simpa [F0] using hbijection false g (fun x => by
          cases hb
          · exact hg x
          · have h1 := hg (Function.update x i true)
            simp only [Bool.not_true, Function.update_idem] at h1
            have h2 := hg x
            simp only [Bool.not_true] at h2
            simp only [Bool.not_false]
            rw [← h1, h2])
      have h1 : ∑ x ∈ F1, bernoulliWeight p x * g x =
          p * ∑ x ∈ F0, (∏ j ∈ Finset.univ.erase i, if x j then p else 1 - p) * g x := by
        simpa [F1] using hbijection true g (fun x => by
          cases hb
          · have h1 := hg (Function.update x i false)
            simp only [Bool.not_false, Function.update_idem] at h1
            have h2 := hg x
            simp only [Bool.not_false] at h2
            simp only [Bool.not_true]
            rw [← h1, h2]
          · exact hg x)
      rw [h0, h1]
      ring
    rw [hsum_full]
    exact hbijection hb g hg
  have hsplit_all : bernoulliAverage p (fun x => cond (x i) (f₁ x) (f₀ x)) =
      (∑ x : BitString n with x i = false, bernoulliWeight p x * f₀ x) +
        (∑ x : BitString n with x i = true, bernoulliWeight p x * f₁ x) := by
    unfold bernoulliAverage
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BitString n => x i = false)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [(Finset.mem_filter.1 hx).2]
    · have hfilt : (Finset.univ.filter fun x : BitString n => ¬x i = false) =
          Finset.univ.filter fun x : BitString n => x i = true := by
        ext x; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [(Finset.mem_filter.1 hx).2]
  rw [hsplit_all, hsplit f₀ false (by simpa using hf₀), hsplit f₁ true (by simpa using hf₁)]
  simp

private theorem abs_bernoulliAverage_sub_le_of_noRepeat {n : ℕ} {S : Finset (Fin n)}
    {t : DecisionTree (Fin n) Bool} (ht : NoRepeat S t) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    |bernoulliAverage (1 / 2 - γ) (fun x => if t.eval x = true then 1 else 0) -
      bernoulliAverage (1 / 2) (fun x => if t.eval x = true then 1 else 0)| ≤
      (t.depth : ℝ) * γ := by
  induction ht with
  | leaf _ b =>
    cases b <;>
      simp [bernoulliAverage_const]
  | node hi h₀ h₁ ih₀ ih₁ =>
    rename_i S' i' t₀ t₁
    have hf₀_ind : ∀ x : BitString n,
        (fun y => if t₀.eval y = true then (1 : ℝ) else 0) (Function.update x i' true) =
          (if t₀.eval x = true then 1 else 0) := fun x => by
      have hev : t₀.eval (Function.update x i' true) = t₀.eval x :=
        eval_eq_of_noRepeat h₀ fun j hj => by
          have hji : j ≠ i' := fun h => hj (h ▸ Finset.mem_insert_self i' S')
          simp [Function.update_of_ne hji]
      simp [hev]
    have hf₁_ind : ∀ x : BitString n,
        (fun y => if t₁.eval y = true then (1 : ℝ) else 0) (Function.update x i' false) =
          (if t₁.eval x = true then 1 else 0) := fun x => by
      have hev : t₁.eval (Function.update x i' false) = t₁.eval x :=
        eval_eq_of_noRepeat h₁ fun j hj => by
          have hji : j ≠ i' := fun h => hj (h ▸ Finset.mem_insert_self i' S')
          simp [Function.update_of_ne hji]
      simp [hev]
    have hfun : (fun x => if (DecisionTree.node i' t₀ t₁).eval x = true then (1 : ℝ) else 0) =
        fun x => cond (x i') (if t₁.eval x = true then 1 else 0)
          (if t₀.eval x = true then 1 else 0) := by
      funext x; cases hxi : x i' <;> simp [hxi]
    rw [hfun, bernoulliAverage_cond_update (1 / 2 - γ) i' _ _ hf₀_ind hf₁_ind,
      bernoulliAverage_cond_update (1 / 2) i' _ _ hf₀_ind hf₁_ind]
    set a₀ := bernoulliAverage (1 / 2 - γ) fun x => if t₀.eval x = true then (1 : ℝ) else 0
    set a₁ := bernoulliAverage (1 / 2 - γ) fun x => if t₁.eval x = true then (1 : ℝ) else 0
    set b₀ := bernoulliAverage (1 / 2) fun x => if t₀.eval x = true then (1 : ℝ) else 0
    set b₁ := bernoulliAverage (1 / 2) fun x => if t₁.eval x = true then (1 : ℝ) else 0
    have ha₀_nonneg : 0 ≤ a₀ := by
      simpa [a₀, bernoulliAverage_const] using bernoulliAverage_mono (by linarith) (by linarith)
        (f := fun _ => 0) fun x => by split_ifs <;> norm_num
    have ha₀_le_one : a₀ ≤ 1 := by
      simpa [a₀, bernoulliAverage_const] using bernoulliAverage_mono (by linarith) (by linarith)
        (g := fun _ => 1) fun x => by split_ifs <;> norm_num
    have ha₁_nonneg : 0 ≤ a₁ := by
      simpa [a₁, bernoulliAverage_const] using bernoulliAverage_mono (by linarith) (by linarith)
        (f := fun _ => 0) fun x => by split_ifs <;> norm_num
    have ha₁_le_one : a₁ ≤ 1 := by
      simpa [a₁, bernoulliAverage_const] using bernoulliAverage_mono (by linarith) (by linarith)
        (g := fun _ => 1) fun x => by split_ifs <;> norm_num
    have hadiff : |a₀ - a₁| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hsplit : (1 - (1 / 2 - γ)) * a₀ + (1 / 2 - γ) * a₁ - ((1 - 1 / 2) * b₀ + (1 / 2) * b₁) =
        γ * (a₀ - a₁) + (1 / 2) * (a₀ - b₀) + (1 / 2) * (a₁ - b₁) := by ring
    rw [hsplit]
    have htri : |γ * (a₀ - a₁) + (1 / 2) * (a₀ - b₀) + (1 / 2) * (a₁ - b₁)| ≤
        |γ * (a₀ - a₁)| + |(1 / 2) * (a₀ - b₀)| + |(1 / 2) * (a₁ - b₁)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hterm1 : |γ * (a₀ - a₁)| ≤ γ := by
      rw [abs_mul, abs_of_nonneg hγ0]
      nlinarith
    have hterm2 : |(1 / 2) * (a₀ - b₀)| ≤ (1 / 2) * ((t₀.depth : ℝ) * γ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [ih₀]
    have hterm3 : |(1 / 2) * (a₁ - b₁)| ≤ (1 / 2) * ((t₁.depth : ℝ) * γ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith [ih₁]
    have hd : ((DecisionTree.node i' t₀ t₁).depth : ℝ) = (max t₀.depth t₁.depth : ℕ) + 1 := by
      simp [DecisionTree.depth_node]
    rw [hd]
    have hmax0 : (t₀.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) := by exact_mod_cast le_max_left _ _
    have hmax1 : (t₁.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) := by exact_mod_cast le_max_right _ _
    nlinarith

/-- A decision tree of depth `d` distinguishes `BSC_{1/2 - γ}` from `BSC_{1/2}` with advantage
at most `d * γ`. -/
theorem bsc_distinguish_decisionTree_le {n : ℕ} (t : DecisionTree (Fin n) Bool) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) :
    |((Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2 - γ, by linarith, by linarith⟩).toOuterMeasure
        {x | t.eval x = true}).toReal -
      ((Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2, by norm_num⟩).toOuterMeasure
        {x | t.eval x = true}).toReal| ≤ (t.depth : ℝ) * γ := by
  have hprob (p : I) :
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | t.eval x = true}).toReal =
        bernoulliAverage (p : ℝ) (fun x => if (pruneTree t).eval x = true then 1 else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, bernoulliAverage]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Cslib.BitString.bscNoise_apply_toReal, eval_pruneTree]
    simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    congr
  rw [hprob, hprob]
  exact (abs_bernoulliAverage_sub_le_of_noRepeat (noRepeat_pruneTree t) hγ0 hγ1).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast depth_pruneTree_le t) hγ0)

/-! ### Coin-problem bounds via i.i.d. random restrictions -/

/-- Coupling coin-distinguishing bound: if `f : BitString n → Bool` collapses under `R_p` to a
decision tree of depth `< d` with failure probability at most `η`, and `2 γ ≤ p`, then `f`
distinguishes `BSC_{1/2 - γ}` from `BSC_{1/2}` with advantage at most `η + d * (γ / p)`. -/
theorem coin_distinguish_le_of_iidRestrict {n d : ℕ} (f : BitString n → Bool)
    (p : I) (hp : 0 < (p : ℝ)) {η γ : ℝ} (hγ0 : 0 ≤ γ) (hγp : 2 * γ ≤ (p : ℝ))
    (hsh : ((iidRestrictPMF n p).toOuterMeasure
      {ρ | d ≤ DecisionTree.complexity fun x => f (ρ.fill x)}).toReal ≤ η) :
    |((Cslib.BitString.bscNoise (ι := Fin n)
        ⟨1 / 2 - γ, by linarith [p.2.2], by linarith⟩).toOuterMeasure {z | f z = true}).toReal -
      ((Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2, by norm_num⟩).toOuterMeasure
        {z | f z = true}).toReal| ≤ η + (d : ℝ) * (γ / (p : ℝ)) := by
  classical
  let q : I := ⟨1 / 2 - γ / (p : ℝ),
    by
      have hdiv : γ / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp).2 (by linarith)
      linarith,
    by
      have hdiv : 0 ≤ γ / (p : ℝ) := div_nonneg hγ0 hp.le
      linarith⟩
  let qHalf : I := ⟨1 / 2, by norm_num⟩
  have hc1 : Cslib.BitString.bscNoise (ι := Fin n) ⟨1 / 2 - γ, by linarith [p.2.2], by linarith⟩ =
      (iidRestrictPMF n p).bind
        (fun ρ => (Cslib.BitString.bscNoise (ι := Fin n) q).map (fun x => ρ.fill x)) := by
    rw [iidRestrictPMF_bind_fill]
    congr 1
    ext
    dsimp [q]
    field_simp
    ring
  have hc2 : Cslib.BitString.bscNoise (ι := Fin n) qHalf =
      (iidRestrictPMF n p).bind
        (fun ρ => (Cslib.BitString.bscNoise (ι := Fin n) qHalf).map (fun x => ρ.fill x)) := by
    rw [iidRestrictPMF_bind_fill]
    congr 1
    ext
    dsimp [qHalf]
    ring
  have havg (r : I) :
      (((iidRestrictPMF n p).bind
          (fun ρ => (Cslib.BitString.bscNoise (ι := Fin n) r).map
            (fun x => ρ.fill x))).toOuterMeasure
          {z | f z = true}).toReal =
        ∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
          ((Cslib.BitString.bscNoise (ι := Fin n) r).toOuterMeasure
            {x | f (ρ.fill x) = true}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [pmf_bind_apply_toReal, pmf_map_apply_toReal, Set.mem_ofPred_eq]
    have hswap : (∑ z : BitString n, if f z = true then
        ∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
          ∑ x : BitString n,
            (if z = ρ.fill x then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0)
        else 0) =
        ∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
          ∑ x : BitString n,
            if f (ρ.fill x) = true
            then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0 := by
      have hm1 (ρ : PartialAssignment (Fin n)) (z : BitString n) :
          (if f z = true then (iidRestrictPMF n p ρ).toReal *
            ∑ x : BitString n,
              (if z = ρ.fill x then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0)
          else 0) =
          (iidRestrictPMF n p ρ).toReal *
            ∑ x : BitString n, (if z = ρ.fill x then
              (if f (ρ.fill x) = true
              then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0) else 0) := by
        by_cases hfz : f z = true
        · simp only [hfz, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hz : z = ρ.fill x
          · have hfx : f (ρ.fill x) = true := hz ▸ hfz
            simp [hz, hfx]
          · simp [hz]
        · have hfzf : f z = false := Bool.eq_false_iff.2 hfz
          simp only [hfzf, Bool.false_eq_true, ↓reduceIte]
          symm
          rw [mul_eq_zero]
          right
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hz : z = ρ.fill x
          · have hfx : f (ρ.fill x) = false := hz ▸ hfzf
            simp [hz, hfx]
          · simp [hz]
      calc (∑ z : BitString n, if f z = true then
            ∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
              ∑ x : BitString n,
                (if z = ρ.fill x then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0)
            else 0)
          = ∑ z : BitString n, ∑ ρ : PartialAssignment (Fin n),
              if f z = true then (iidRestrictPMF n p ρ).toReal *
                ∑ x : BitString n,
                  (if z = ρ.fill x then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0)
              else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            split_ifs <;> simp
        _ = ∑ ρ : PartialAssignment (Fin n), ∑ z : BitString n,
              (iidRestrictPMF n p ρ).toReal *
                ∑ x : BitString n, (if z = ρ.fill x then
                  (if f (ρ.fill x) = true
                  then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun z _ => hm1 ρ z
        _ = ∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
              ∑ x : BitString n, if f (ρ.fill x) = true
                then (Cslib.BitString.bscNoise (ι := Fin n) r x).toReal else 0 := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun x _ => by simp
    convert hswap using 2 with ρ
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.mem_ofPred_eq]
    congr
  rw [hc1, hc2, havg q, havg qHalf, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ρ : PartialAssignment (Fin n),
      |(iidRestrictPMF n p ρ).toReal *
          ((Cslib.BitString.bscNoise (ι := Fin n) q).toOuterMeasure
            {x | f (ρ.fill x) = true}).toReal -
        (iidRestrictPMF n p ρ).toReal *
          ((Cslib.BitString.bscNoise (ι := Fin n) qHalf).toOuterMeasure
            {x | f (ρ.fill x) = true}).toReal| ≤
      (iidRestrictPMF n p ρ).toReal *
        (if d ≤ DecisionTree.complexity fun x => f (ρ.fill x)
        then 1 else (d : ℝ) * (γ / (p : ℝ))) := by
    intro ρ
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hdeep
    · have h01 : ((Cslib.BitString.bscNoise (ι := Fin n) q).toOuterMeasure
          {x | f (ρ.fill x) = true}).toReal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
      have h02 : ((Cslib.BitString.bscNoise (ι := Fin n) qHalf).toOuterMeasure
          {x | f (ρ.fill x) = true}).toReal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
      exact abs_sub_le_iff.2 ⟨by linarith [h01.2, h02.1], by linarith [h01.1, h02.2]⟩
    · have hlt : DecisionTree.complexity (fun x => f (ρ.fill x)) < d := Nat.lt_of_not_le hdeep
      obtain ⟨t, ht, hdt⟩ := DecisionTree.exists_computes_depth_eq_complexity
        (fun x => f (ρ.fill x))
      have hset : {x | f (ρ.fill x) = true} = {x | t.eval x = true} := by
        ext x; simp [ht x]
      rw [hset]
      have hdt' : (t.depth : ℝ) ≤ d := by exact_mod_cast (hdt.trans_lt hlt).le
      have hdist := bsc_distinguish_decisionTree_le t (γ := γ / (p : ℝ))
        (div_nonneg hγ0 hp.le) ((div_le_iff₀ hp).2 (by linarith))
      exact hdist.trans (mul_le_mul_of_nonneg_right hdt' (div_nonneg hγ0 hp.le))
  refine (Finset.sum_le_sum fun ρ _ => hterm ρ).trans ?_
  have hsplit : (∑ ρ : PartialAssignment (Fin n), (iidRestrictPMF n p ρ).toReal *
      if d ≤ DecisionTree.complexity fun x => f (ρ.fill x)
      then 1 else (d : ℝ) * (γ / (p : ℝ))) ≤
      (∑ ρ : PartialAssignment (Fin n),
        if d ≤ DecisionTree.complexity fun x => f (ρ.fill x)
        then (iidRestrictPMF n p ρ).toReal else 0) +
      (∑ ρ : PartialAssignment (Fin n),
        (iidRestrictPMF n p ρ).toReal * ((d : ℝ) * (γ / (p : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ρ _ => ?_
    split_ifs <;> nlinarith [ENNReal.toReal_nonneg (a := iidRestrictPMF n p ρ),
      mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (div_nonneg hγ0 hp.le)]
  refine hsplit.trans ?_
  have hsh' : (∑ ρ : PartialAssignment (Fin n),
      if d ≤ DecisionTree.complexity fun x => f (ρ.fill x)
      then (iidRestrictPMF n p ρ).toReal else 0) ≤ η := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hsh
    refine le_of_eq_of_le (Finset.sum_congr rfl fun ρ _ => ?_) hsh
    simp only [Set.mem_ofPred_eq]
    congr
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  linarith

end CslibFrontier.Computability.DecisionTree
