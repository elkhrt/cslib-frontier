/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.CorrelatedSampling.SharedSeed
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.PMF.ToReal

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic KL/Hellinger Bounds and Pseudo-Distribution Correlated Sampling

This module develops discrete Shannon entropy and Kullback-Leibler divergence utilities in nats and
bits (`klDivNats`, `klDivBits`, `mutualInfo`, `condMutualInfo`), mutual-information chain rules and
KL divergence characterizations, squared Hellinger bounds in terms of KL divergence
(`two_mul_hellingerSq_le_klDivBits`), KL-to-high-probability and bounded-expectation transfer
inequalities, and shared-seed correlated sampling (`pseudoCorrelatedSampling`) for finite
pseudo-distributions (`PseudoDist`).
-/

public section

namespace CslibFrontier.Probability.HellingerKL

open Finset MeasureTheory InformationTheory ProbabilityTheory Cslib.Probability.PMF
  Cslib.Probability.CorrelatedSampling
open scoped ENNReal unitInterval Cslib.Probability.PMF

section EntropyAndKL

variable {α β γ : Type*}

/-- Shannon entropy `H[X]` in bits (`Cslib.Probability.PMF.entropy`). -/
@[expose] noncomputable def shannonEntropy [Finite α] (p : PMF α) : ℝ :=
  entropy p

/-- Conditional Shannon entropy `H[X | Y]` of a joint law `(Y, X)` in
bits (`Cslib.Probability.PMF.conditionalEntropy`). -/
@[expose] noncomputable def condEntropy [Finite α] [Finite β] (joint : PMF (β × α)) : ℝ :=
  conditionalEntropy joint

/-- Mutual information `I[X ; Y] = H[X] - H[X | Y]` in bits for a
joint distribution `(X, Y)`. -/
@[expose] noncomputable def mutualInfo [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  shannonEntropy (joint.map Prod.fst) - conditionalEntropy (joint.map Prod.swap)

theorem mutualInfo_eq_entropy_sub_condEntropy [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
  unfold mutualInfo shannonEntropy conditionalEntropy
  have hfst : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hswap : entropy (joint.map Prod.swap) = entropy joint :=
    entropy_map_of_injective joint Prod.swap_injective
  rw [hfst, hswap]
  ring

theorem mutualInfo_nonneg [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ mutualInfo joint := by
  rw [mutualInfo_eq_entropy_sub_condEntropy]
  exact sub_nonneg.mpr (entropy_le_entropy_map_fst_add_entropy_map_snd joint)

/-- Conditional mutual information `I[X ; Y | Z] = H[X | Z] - H[X | Y, Z]`
for a joint distribution `(X, Y, Z)`. -/
@[expose] noncomputable def condMutualInfo [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) : ℝ :=
  condEntropy (joint.map fun p => (p.2.2, p.1)) -
    condEntropy (joint.map fun p => ((p.2.1, p.2.2), p.1))

/-- Kullback–Leibler divergence `D_KL(P ‖ Q)` in nats. -/
@[expose] noncomputable def klDivNats [MeasurableSpace α] (p q : PMF α) : ℝ :=
  (klDiv p.toMeasure q.toMeasure).toReal

/-- Kullback–Leibler divergence `D_KL(P ‖ Q)` in bits (`÷ log 2`). -/
@[expose] noncomputable def klDivBits [MeasurableSpace α] (p q : PMF α) : ℝ :=
  klDivNats p q / Real.log 2

theorem klDivNats_nonneg [MeasurableSpace α] (p q : PMF α) : 0 ≤ klDivNats p q :=
  ENNReal.toReal_nonneg

theorem klDivBits_nonneg [MeasurableSpace α] (p q : PMF α) : 0 ≤ klDivBits p q :=
  div_nonneg (klDivNats_nonneg p q) (Real.log_nonneg (by norm_num))

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

theorem klDivNats_le_klDivBits [MeasurableSpace α] (p q : PMF α) : klDivNats p q ≤ klDivBits p q :=
  le_div_self (klDivNats_nonneg p q) log_two_pos log_two_lt_one.le

theorem klDivNats_eq_sum [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    klDivNats p q = ∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) :=
  toReal_klDiv_toMeasure h

theorem klDivBits_eq_sum [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    klDivBits p q =
      (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 := by
  unfold klDivBits klDivNats
  rw [toReal_klDiv_toMeasure h]

/-- `I[X ; Y] = E_{x ~ X}[ D_KL(Y|_{X=x} ‖ Y) ]` (in bits). -/
theorem mutualInfo_eq_expect_klDivBits [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (joint : PMF (α × β)) :
    mutualInfo joint =
      ∑ x : α, ((joint.map Prod.fst) x).toReal *
        klDivBits (conditionalSnd joint x) (joint.map Prod.snd) := by
  let := Fintype.ofFinite β
  have hmarg : ∀ x : α,
      ((joint.map Prod.fst) x).toReal ≠ 0 →
        (conditionalSnd joint x).support ⊆ (joint.map Prod.snd).support := by
    intro x hx b hb
    have hx_supp : x ∈ (joint.map Prod.fst).support := by
      rw [PMF.mem_support_iff]
      intro h0
      exact hx (by simp [h0])
    have hjb : (x, b) ∈ joint.support := (mem_support_conditionalSnd_iff joint x hx_supp b).mp hb
    rw [PMF.mem_support_iff, PMF.map_apply]
    have hjb' : joint (x, b) ≠ 0 := (PMF.mem_support_iff joint (x, b)).mp hjb
    intro hsum0
    exact absurd ((tsum_eq_zero_iff).mp hsum0 (x, b)) (by simp [hjb'])
  rw [mutualInfo_eq_entropy_sub_condEntropy,
    entropy_map_fst_add_entropy_map_snd_sub_entropy joint,
    ← toMeasure_bind_pair, toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint)]
  have hsum_rew :
      (∑ pair : α × β, (joint pair).toReal * Real.log ((joint pair).toReal /
        (((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) pair).toReal)) =
      ∑ x : α, ((joint.map Prod.fst) x).toReal *
        ∑ b : β, (conditionalSnd joint x b).toReal *
          Real.log ((conditionalSnd joint x b).toReal / ((joint.map Prod.snd) b).toReal) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ((joint.map Prod.fst) x).toReal = 0
    · have hzero : ∀ b : β, (joint (x, b)).toReal = 0 := fun b => by
        have hle := apply_le_map_fst joint x b
        have h0 : joint (x, b) = 0 := by
          have hx0 : (joint.map Prod.fst) x = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp hx |>.resolve_right (PMF.apply_ne_top _ _)
          exact le_antisymm (hx0 ▸ hle) bot_le
        simp [h0]
      rw [hx, zero_mul]
      exact Finset.sum_eq_zero fun b _ => by simp [hzero b]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hjb : (joint (x, b)).toReal =
          ((joint.map Prod.fst) x).toReal * (conditionalSnd joint x b).toReal := by
        rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
      by_cases hb : (conditionalSnd joint x b).toReal = 0
      · simp [hjb, hb]
      · have hy0 : ((joint.map Prod.snd) b).toReal ≠ 0 := by
          have hbs : b ∈ (conditionalSnd joint x).support := by
            rw [PMF.mem_support_iff]
            intro h0
            exact hb (by simp [h0])
          have hmem := hmarg x hx hbs
          rw [PMF.mem_support_iff] at hmem
          intro h0
          exact hmem ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
        have hratio : (joint (x, b)).toReal /
            (((joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)) (x, b)).toReal =
            (conditionalSnd joint x b).toReal / ((joint.map Prod.snd) b).toReal := by
          rw [bind_map_prodMk_apply, ENNReal.toReal_mul, hjb]
          field_simp [hx, hy0]
        rw [hratio, hjb, mul_assoc]
  rw [hsum_rew, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ((joint.map Prod.fst) x).toReal = 0
  · rw [hx, zero_mul, zero_div, zero_mul]
  · rw [klDivBits_eq_sum (hmarg x hx), mul_div_assoc]

/-- Prefix projection for chain rule. -/
@[expose] def prefixFn {β : Type*} (k : ℕ) (y : ℕ → β) : (Fin k → β) :=
  fun i => y i.val

/-- Chain rule for mutual information: `I[X ; (Y₀, ..., Y_{n-1})] = ∑ i, I[X ; Y_i | Y_{<i}]`. -/
theorem mutualInfo_chain_rule {α β : Type*} [Finite α] [Finite β] (n : ℕ)
    (joint : PMF (α × (ℕ → β))) :
    mutualInfo (joint.map fun p => (p.1, fun i : Fin n => p.2 i.val)) =
      ∑ i : Fin n, condMutualInfo (joint.map fun p => (p.1, p.2 i.val, prefixFn i.val p.2)) := by
  have hterm : ∀ i : Fin n,
      condMutualInfo (joint.map fun p => (p.1, p.2 i.val, prefixFn i.val p.2)) =
        condEntropy (joint.map fun p => (prefixFn i.val p.2, p.1)) -
          condEntropy (joint.map fun p => (prefixFn (i.val + 1) p.2, p.1)) := by
    intro i
    unfold condMutualInfo condEntropy
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    let e : (β × (Fin i.val → β)) ≃ (Fin (i.val + 1) → β) :=
      { toFun := fun pair j => if hj : j.val < i.val then pair.2 ⟨j.val, hj⟩ else pair.1
        invFun := fun f => (f ⟨i.val, Nat.lt_succ_self _⟩, fun j => f ⟨j.val, by omega⟩)
        left_inv := fun ⟨b, rest⟩ => Prod.ext (by simp) (funext fun j => by simp [j.isLt])
        right_inv := fun f => by
          ext j
          dsimp
          split_ifs with h
          · rfl
          · exact congrArg f (Fin.ext (by dsimp; have := j.isLt; omega)) }
    have hbij : (joint.map fun p : α × (ℕ → β) => ((p.2 i.val, prefixFn i.val p.2), p.1)).map
          (fun pair => (e pair.1, pair.2)) =
        joint.map (fun p : α × (ℕ → β) => (prefixFn (i.val + 1) p.2, p.1)) := by
      rw [PMF.map_comp]
      refine congrArg (fun f => joint.map f) (funext fun p => ?_)
      ext j
      · dsimp [e, prefixFn]
        split_ifs with h
        · rfl
        · have : j.val = i.val := by omega
          simp [this]
      · rfl
    have he1 : entropy (joint.map (fun p => (prefixFn (i.val + 1) p.2, p.1))) =
        entropy (joint.map fun p => ((p.2 i.val, prefixFn i.val p.2), p.1)) := by
      rw [← hbij]
      exact entropy_map_of_injective _ (Equiv.prodCongrLeft (fun _ => e)).injective
    have he2 : entropy ((joint.map (fun p => (prefixFn (i.val + 1) p.2, p.1))).map Prod.fst) =
        entropy ((joint.map fun p => ((p.2 i.val, prefixFn i.val p.2), p.1)).map Prod.fst) := by
      have hmap : ((joint.map fun p : α × (ℕ → β) =>
            ((p.2 i.val, prefixFn i.val p.2), p.1)).map Prod.fst).map e =
          (joint.map fun p : α × (ℕ → β) => (prefixFn (i.val + 1) p.2, p.1)).map Prod.fst := by
        rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
        refine congrArg (fun f => joint.map f) (funext fun p => ?_)
        ext j
        dsimp [e, prefixFn]
        split_ifs with h
        · rfl
        · have : j.val = i.val := by omega
          simp [this]
      rw [← hmap]
      exact entropy_map_of_injective _ e.injective
    unfold conditionalEntropy
    simp only [Function.comp_def] at he1 he2 ⊢
    rw [he1, he2]
  have hsum_range :
      (∑ i : Fin n, condMutualInfo (joint.map fun p => (p.1, p.2 i.val, prefixFn i.val p.2))) =
        ∑ i ∈ Finset.range n,
          (condEntropy (joint.map fun p => (prefixFn i p.2, p.1)) -
            condEntropy (joint.map fun p => (prefixFn (i + 1) p.2, p.1))) := by
    calc (∑ i : Fin n, condMutualInfo (joint.map fun p => (p.1, p.2 i.val, prefixFn i.val p.2)))
        = ∑ i : Fin n, (condEntropy (joint.map fun p => (prefixFn i.val p.2, p.1)) -
            condEntropy (joint.map fun p => (prefixFn (i.val + 1) p.2, p.1))) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ i ∈ Finset.range n,
            (condEntropy (joint.map fun p => (prefixFn i p.2, p.1)) -
              condEntropy (joint.map fun p => (prefixFn (i + 1) p.2, p.1))) :=
          Fin.sum_univ_eq_sum_range (fun k =>
            condEntropy (joint.map fun p => (prefixFn k p.2, p.1)) -
              condEntropy (joint.map fun p => (prefixFn (k + 1) p.2, p.1))) n
  rw [hsum_range]
  have htel : ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
        (condEntropy (joint.map fun p => (prefixFn i p.2, p.1)) -
          condEntropy (joint.map fun p => (prefixFn (i + 1) p.2, p.1)))) =
      condEntropy (joint.map fun p => (prefixFn 0 p.2, p.1)) -
        condEntropy (joint.map fun p => (prefixFn m p.2, p.1)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel n]
  have h0 : condEntropy (joint.map fun p => (prefixFn 0 p.2, p.1)) =
      shannonEntropy ((joint.map fun p => (p.1, fun i : Fin n => p.2 i.val)).map Prod.fst) := by
    unfold condEntropy shannonEntropy conditionalEntropy
    have hsub : Subsingleton (Fin 0 → β) := inferInstance
    let e0 : (Fin 0 → β) × α ≃ α :=
      { toFun := Prod.snd
        invFun := fun a => (fun i => Fin.elim0 i, a)
        left_inv := fun ⟨f, _⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
        right_inv := fun _ => rfl }
    have h1 : entropy (joint.map fun p => (prefixFn 0 p.2, p.1)) =
        entropy ((joint.map fun p => (p.1, fun i : Fin n => p.2 i.val)).map Prod.fst) := by
      have hm : (joint.map fun p => (prefixFn 0 p.2, p.1)).map e0 =
          (joint.map fun p => (p.1, fun i : Fin n => p.2 i.val)).map Prod.fst := by
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [← hm]
      exact (entropy_map_of_injective _ e0.injective).symm
    have h2 : entropy ((joint.map fun p => (prefixFn 0 p.2, p.1)).map Prod.fst) = 0 :=
      entropy_eq_zero_of_subsingleton_support _ fun x _ y _ => Subsingleton.elim x y
    rw [h1, h2, sub_zero]
  have hn : condEntropy (joint.map fun p => (prefixFn n p.2, p.1)) =
      conditionalEntropy ((joint.map fun p => (p.1,
        fun i : Fin n => p.2 i.val)).map Prod.swap) := by
    unfold condEntropy
    rw [PMF.map_comp]
    rfl
  rw [h0, hn]
  rfl

/-- `I[X ; Y | Z] ≤ I[X ; (Y, Z)]`. -/
theorem condMutualInfo_le_mutualInfo [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) :
    condMutualInfo joint ≤ mutualInfo (joint.map fun p => (p.1, (p.2.1, p.2.2))) := by
  unfold condMutualInfo condEntropy mutualInfo shannonEntropy
  have h1 : (joint.map fun p => (p.2.2, p.1)).map Prod.snd =
      (joint.map fun p => (p.1, (p.2.1, p.2.2))).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have h2 : conditionalEntropy (joint.map fun p => (p.2.2, p.1)) ≤
      entropy ((joint.map fun p => (p.2.2, p.1)).map Prod.snd) :=
    conditionalEntropy_le_entropy_map_snd _
  have h3 : (joint.map fun p : α × β × γ => ((p.2.1, p.2.2), p.1)) =
      (joint.map fun p : α × β × γ => (p.1, (p.2.1, p.2.2))).map Prod.swap := by
    rw [PMF.map_comp]; rfl
  rw [h1] at h2
  rw [h3]
  linarith

end EntropyAndKL

section PseudoDistances

/-- A pseudo-distribution over a finite domain `Ω` is a nonnegative map
`Ω → [0, ∞)`. -/
structure PseudoDist (Ω : Type*) where
  /-- Nonnegative weight assigned to each domain element. -/
  val : Ω → ℝ
  /-- Pointwise nonnegativity. -/
  nonneg : ∀ w : Ω, 0 ≤ val w

instance {Ω : Type*} : CoeFun (PseudoDist Ω) (fun _ => Ω → ℝ) := ⟨PseudoDist.val⟩

@[ext]
theorem PseudoDist.ext {Ω : Type*} {p q : PseudoDist Ω} (h : ∀ w, p w = q w) : p = q := by
  cases p; cases q; congr 1; exact funext h

/-- Coerce a discrete probability distribution `PMF Ω` to a `PseudoDist Ω`. -/
@[expose] noncomputable def pmfToPseudoDist {Ω : Type*} (p : PMF Ω) : PseudoDist Ω where
  val w := (p w).toReal
  nonneg _ := ENNReal.toReal_nonneg

/-- Total mass `∑ w, P(w)` of a pseudo-distribution on a finite domain. -/
@[expose] noncomputable def pseudoMass {Ω : Type*} [Fintype Ω] (p : PseudoDist Ω) : ℝ :=
  ∑ w : Ω, p w

theorem pseudoMass_pmf {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    pseudoMass (pmfToPseudoDist p) = 1 :=
  sum_toReal p

/-- Normalization of a pseudo-distribution with positive total mass to a `PMF Ω`. -/
@[expose] noncomputable def normalizePseudo {Ω : Type*} [Fintype Ω] (p : PseudoDist Ω)
    (hp : 0 < pseudoMass p) : PMF Ω :=
  PMF.ofFintype (fun w => ENNReal.ofReal (p w / pseudoMass p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => div_nonneg (p.nonneg w) hp.le),
      ← Finset.sum_div]
    change ENNReal.ofReal (pseudoMass p / pseudoMass p) = 1
    rw [div_self hp.ne', ENNReal.ofReal_one])

/-- Statistical (total variation) distance `SD(P, Q) = (1/2) ∑ |P(w) - Q(w)|`
between pseudo-distributions. -/
@[expose] noncomputable def pseudoSD {Ω : Type*} [Fintype Ω] (p q : PseudoDist Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ w : Ω, |p w - q w|

theorem pseudoSD_nonneg {Ω : Type*} [Fintype Ω] (p q : PseudoDist Ω) :
    0 ≤ pseudoSD p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem pseudoSD_comm {Ω : Type*} [Fintype Ω] (p q : PseudoDist Ω) :
    pseudoSD p q = pseudoSD q p := by
  simp only [pseudoSD, abs_sub_comm]

theorem pseudoSD_pmf_eq_dist {Ω : Type*} [Fintype Ω] (p q : PMF Ω) :
    pseudoSD (pmfToPseudoDist p) (pmfToPseudoDist q) = dist p q := by
  rw [pseudoSD, dist_eq]
  change (1 / 2 : ℝ) * ∑ w : Ω, |(p w).toReal - (q w).toReal| =
    (∑ a : Ω, |(p a).toReal - (q a).toReal|) / 2
  ring

/-- Squared Hellinger distance
`Hellinger(P, Q)² = (1/2) ∑ (√P(w) - √Q(w))²` for pseudo-distributions. -/
@[expose] noncomputable def pseudoHellingerSq {Ω : Type*} [Fintype Ω]
    (p q : PseudoDist Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ w : Ω, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2

/-- Hellinger distance `Hellinger(P, Q) = √(Hellinger(P, Q)²)`. -/
@[expose] noncomputable def pseudoHellinger {Ω : Type*} [Fintype Ω]
    (p q : PseudoDist Ω) : ℝ :=
  Real.sqrt (pseudoHellingerSq p q)

theorem pseudoHellingerSq_nonneg {Ω : Type*} [Fintype Ω] (p q : PseudoDist Ω) :
    0 ≤ pseudoHellingerSq p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pseudoHellingerSq_pmf_eq {Ω : Type*} [Fintype Ω] (p q : PMF Ω) :
    pseudoHellingerSq (pmfToPseudoDist p) (pmfToPseudoDist q) = hellingerSq p q := by
  rw [pseudoHellingerSq, hellingerSq_eq_sum]
  change (1 / 2 : ℝ) * ∑ w : Ω, (Real.sqrt (p w).toReal - Real.sqrt (q w).toReal) ^ 2 =
    (∑ a : Ω, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2
  ring

theorem pseudoHellingerSq_le_add_mass {Ω : Type*} [Fintype Ω] (p q : PseudoDist Ω) :
    pseudoHellingerSq p q ≤ (pseudoMass p + pseudoMass q) / 2 := by
  rw [pseudoHellingerSq, pseudoMass, pseudoMass]
  have hpt : ∀ w : Ω, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2 ≤ p w + q w := fun w => by
    have h1 := Real.mul_self_sqrt (p.nonneg w)
    have h2 := Real.mul_self_sqrt (q.nonneg w)
    have h3 : 0 ≤ Real.sqrt (p w) * Real.sqrt (q w) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  calc (1 / 2 : ℝ) * ∑ w : Ω, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ w : Ω, (p w + q w) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by norm_num)
    _ = ((∑ w : Ω, p w) + ∑ w : Ω, q w) / 2 := by rw [Finset.sum_add_distrib]; ring

end PseudoDistances

section HellingerKLAndHighProb

variable {Ω : Type*}

/-- Hellinger-KL comparison (nats): For any distributions `X, Y, Z` on a finite domain with
`Z.support ⊆ X.support ∩ Y.support`, `2 * hellingerSq X Y ≤ D_KL_nats(Z ‖ X) + D_KL_nats(Z ‖ Y)`. -/
theorem two_mul_hellingerSq_le_klDivNats [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (X Y Z : PMF Ω) :
    2 * ENNReal.ofReal (hellingerSq X Y) ≤
      klDiv Z.toMeasure X.toMeasure + klDiv Z.toMeasure Y.toMeasure := by
  let := Fintype.ofFinite Ω
  by_cases hZX : Z.support ⊆ X.support
  · by_cases hZY : Z.support ⊆ Y.support
    · have hXne : klDiv Z.toMeasure X.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hZX
      have hYne : klDiv Z.toMeasure Y.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hZY
      rw [← ENNReal.ofReal_toReal hXne, ← ENNReal.ofReal_toReal hYne,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      change 2 * hellingerSq X Y ≤ klDivNats Z X + klDivNats Z Y
      let c : ℝ := bhattacharyya X Y
      have hc_pos : 0 < c := by
        rcases lt_or_eq_of_le (bhattacharyya_nonneg X Y) with hpos | h0
        · exact hpos
        · exfalso
          have hdisj := (bhattacharyya_eq_zero_iff X Y).mp h0.symm
          obtain ⟨z₀, hz₀⟩ := Z.support_nonempty
          exact (Set.disjoint_left.mp hdisj) (hZX hz₀) (hZY hz₀)
      have hc_le : c ≤ 1 := bhattacharyya_le_one X Y
      have hsum_c : ∑ w : Ω, Real.sqrt ((X w).toReal * (Y w).toReal) = c :=
        (bhattacharyya_eq_sum X Y).symm
      let q : PMF Ω :=
        PMF.ofFintype (fun w => ENNReal.ofReal (Real.sqrt ((X w).toReal * (Y w).toReal) / c)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => div_nonneg (Real.sqrt_nonneg _) hc_pos.le),
          ← Finset.sum_div, hsum_c, div_self hc_pos.ne', ENNReal.ofReal_one])
      have hZq : Z.support ⊆ q.support := by
        intro w hw
        have hwX : (X w).toReal ≠ 0 := by
          have := hZX hw
          rw [PMF.mem_support_iff] at this
          exact fun h0 => this ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
            (PMF.apply_ne_top _ _))
        have hwY : (Y w).toReal ≠ 0 := by
          have := hZY hw
          rw [PMF.mem_support_iff] at this
          exact fun h0 => this ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
            (PMF.apply_ne_top _ _))
        have hpos : 0 < Real.sqrt ((X w).toReal * (Y w).toReal) / c :=
          div_pos (Real.sqrt_pos.mpr (mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hwX))
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hwY)))) hc_pos
        rw [PMF.mem_support_iff]
        change ENNReal.ofReal (Real.sqrt ((X w).toReal * (Y w).toReal) / c) ≠ 0
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        exact not_le_of_gt hpos
      have hterm : ∀ w : Ω,
          (Z w).toReal * Real.log ((Z w).toReal / (X w).toReal) +
            (Z w).toReal * Real.log ((Z w).toReal / (Y w).toReal) =
          2 * ((Z w).toReal * Real.log ((Z w).toReal / (q w).toReal)) -
            2 * ((Z w).toReal * Real.log c) := by
        intro w
        by_cases hz : Z w = 0
        · simp [hz]
        have hzw : w ∈ Z.support := (PMF.mem_support_iff Z w).mpr hz
        have hzp : (Z w).toReal ≠ 0 := fun h0 =>
          hz ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
        have hxp : (X w).toReal ≠ 0 := fun h0 =>
          (hZX hzw) ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
        have hyp : (Y w).toReal ≠ 0 := fun h0 =>
          (hZY hzw) ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
        have hqval : (q w).toReal = Real.sqrt ((X w).toReal * (Y w).toReal) / c := by
          change (ENNReal.ofReal (Real.sqrt ((X w).toReal * (Y w).toReal) / c)).toReal = _
          exact ENNReal.toReal_ofReal (div_nonneg (Real.sqrt_nonneg _) hc_pos.le)
        have hqp : (q w).toReal ≠ 0 := fun h0 =>
          (hZq hzw) ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
        have hsq : ((X w).toReal * (Y w).toReal) = (c * (q w).toReal) ^ 2 := by
          rw [hqval, mul_div_cancel₀ _ hc_pos.ne',
            Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        have hlog : Real.log ((Z w).toReal / (X w).toReal) +
          Real.log ((Z w).toReal / (Y w).toReal) =
            2 * Real.log ((Z w).toReal / (q w).toReal) - 2 * Real.log c := by
          rw [← Real.log_mul (div_ne_zero hzp hxp) (div_ne_zero hzp hyp)]
          have hdiv : ((Z w).toReal / (X w).toReal) * ((Z w).toReal / (Y w).toReal) =
              ((Z w).toReal / (q w).toReal) ^ 2 / c ^ 2 := by
            rw [div_mul_div_comm, hsq, div_pow]
            field_simp [hxp, hyp, hc_pos.ne', hqp]
          rw [hdiv, Real.log_div (pow_ne_zero 2 (div_ne_zero hzp hqp)) (pow_ne_zero 2 hc_pos.ne'),
            Real.log_pow, Real.log_pow]
          push_cast; ring
        calc (Z w).toReal * Real.log ((Z w).toReal / (X w).toReal) +
              (Z w).toReal * Real.log ((Z w).toReal / (Y w).toReal)
            = (Z w).toReal * (Real.log ((Z w).toReal / (X w).toReal) +
                Real.log ((Z w).toReal / (Y w).toReal)) := (mul_add _ _ _).symm
          _ = 2 * ((Z w).toReal * Real.log ((Z w).toReal / (q w).toReal)) -
                2 * ((Z w).toReal * Real.log c) := by rw [hlog]; ring
      have hkl_sum : klDivNats Z X + klDivNats Z Y =
          2 * (∑ w : Ω, (Z w).toReal * Real.log ((Z w).toReal / (q w).toReal)) -
            2 * Real.log c := by
        rw [klDivNats_eq_sum hZX, klDivNats_eq_sum hZY, ← Finset.sum_add_distrib]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal,
          one_mul]
      have hgibb := sum_mul_log_div_nonneg hZq
      have hlogc : 1 - c ≤ -Real.log c := by linarith [Real.log_le_sub_one_of_pos hc_pos]
      have hhs : hellingerSq X Y = 1 - c := hellingerSq_eq_one_sub_bhattacharyya X Y
      linarith
    · have htop : klDiv Z.toMeasure Y.toMeasure = ⊤ := by
        by_contra hne
        exact hZY (klDiv_toMeasure_ne_top_iff.mp hne)
      rw [htop, add_top]; exact le_top
  · have htop : klDiv Z.toMeasure X.toMeasure = ⊤ := by
      by_contra hne
      exact hZX (klDiv_toMeasure_ne_top_iff.mp hne)
    rw [htop, top_add]; exact le_top

/-- Hellinger-KL comparison (bits): `2 * hellingerSq X Y ≤ klDivBits Z X + klDivBits Z Y` when
`Z.support ⊆ X.support ∩ Y.support`. -/
theorem two_mul_hellingerSq_le_klDivBits [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {X Y Z : PMF Ω}
    (hZX : Z.support ⊆ X.support) (hZY : Z.support ⊆ Y.support) :
    2 * hellingerSq X Y ≤ klDivBits Z X + klDivBits Z Y := by
  let := Fintype.ofFinite Ω
  have h1 := two_mul_hellingerSq_le_klDivNats X Y Z
  have hXne : klDiv Z.toMeasure X.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hZX
  have hYne : klDiv Z.toMeasure Y.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hZY
  have h2 : 2 * hellingerSq X Y ≤ klDivNats Z X + klDivNats Z Y := by
    rw [← ENNReal.ofReal_toReal hXne, ← ENNReal.ofReal_toReal hYne,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at h1
    by_cases hneg : 0 ≤ hellingerSq X Y
    · exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp h1
    · linarith [hellingerSq_nonneg X Y]
  linarith [klDivNats_le_klDivBits Z X, klDivNats_le_klDivBits Z Y]

private lemma log_ten_lt_three : Real.log 10 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by
    gcongr; exact Real.exp_one_gt_d9.le
  have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [show (10 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]

private lemma two_lt_log_ten : 2 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by
    gcongr; exact Real.exp_one_lt_d9.le
  have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [show (2.7182818286 : ℝ) ^ 2 < 10 by norm_num]

private noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)])

private lemma bernoulliPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp0]

private lemma bernoulliPMF_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma bernoulliPMF_mem_support_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    true ∈ (bernoulliPMF p hp0 hp1).support ↔ 0 < p := by
  rw [PMF.mem_support_iff]
  simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le]

private lemma bernoulliPMF_mem_support_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    false ∈ (bernoulliPMF p hp0 hp1).support ↔ p < 1 := by
  rw [PMF.mem_support_iff]
  simp only [bernoulliPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, ne_eq,
    ENNReal.ofReal_eq_zero, not_le, sub_nonpos]

private lemma binary_kl_ge_left {p q η : ℝ} (hη : 0 < η) (hη100 : η ≤ 1 / 100)
    (hp : 1 - η ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1 - 10 * η)
    (hsupp : (bernoulliPMF p (by linarith) hp1).support ⊆
      (bernoulliPMF q hq0 (by linarith)).support) :
    η < klDivNats (bernoulliPMF p (by linarith) hp1) (bernoulliPMF q hq0 (by linarith)) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by
    have hmem : true ∈ (bernoulliPMF p (by linarith) hp1).support :=
      (bernoulliPMF_mem_support_true _ _).mpr hp_pos
    exact (bernoulliPMF_mem_support_true _ _).mp (hsupp hmem)
  have h1q_pos : 0 < 1 - q := by linarith
  let p0 : ℝ := 1 - η
  let q0 : ℝ := 1 - 10 * η
  have hp0_pos : 0 < p0 := by dsimp [p0]; linarith
  have hp0_lt1 : p0 < 1 := by dsimp [p0]; linarith
  have hq0_pos : 0 < q0 := by dsimp [q0]; linarith
  have h1q0_pos : 0 < 1 - q0 := by dsimp [q0]; linarith
  have h1p0_pos : 0 < 1 - p0 := by dsimp [p0]; linarith
  rw [klDivNats_eq_sum hsupp, Fintype.sum_bool, bernoulliPMF_apply_true, bernoulliPMF_apply_true,
    bernoulliPMF_apply_false, bernoulliPMF_apply_false]
  -- Step 1: decreasing in q on (0, p]
  have hstep_q : p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0)) ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have hlog : Real.log (1 / q0) ≤ Real.log (1 / q) :=
        Real.log_le_log (div_pos one_pos hq0_pos) (div_le_div_of_nonneg_left zero_le_one hq_pos hq)
      simpa using hlog
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq1)
      have hdiff_t : p * Real.log (p / q) - p * Real.log (p / q0) = p * Real.log (q0 / q) := by
        rw [← mul_sub, ← Real.log_div (div_pos hp_pos hq_pos).ne' (div_pos hp_pos hq0_pos).ne']
        congr 2; field_simp [hq_pos.ne', hq0_pos.ne', hp_pos.ne']
      have hdiff_f : (1 - p) * Real.log ((1 - p) / (1 - q)) -
            (1 - p) * Real.log ((1 - p) / (1 - q0)) =
          (1 - p) * Real.log ((1 - q0) / (1 - q)) := by
        rw [← mul_sub, ← Real.log_div (div_pos h1p_pos h1q_pos).ne' (div_pos h1p_pos h1q0_pos).ne']
        congr 2; field_simp [h1q_pos.ne', h1q0_pos.ne', h1p_pos.ne']
      have h1 : 1 - q / q0 ≤ Real.log (q0 / q) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hq0_pos hq_pos)
      have h2 : 1 - (1 - q) / (1 - q0) ≤ Real.log ((1 - q0) / (1 - q)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos h1q0_pos h1q_pos)
      have hcomb : 0 ≤ p * (1 - q / q0) + (1 - p) * (1 - (1 - q) / (1 - q0)) := by
        have hid : p * (1 - q / q0) + (1 - p) * (1 - (1 - q) / (1 - q0)) =
            (q0 - q) * (p / q0 - (1 - p) / (1 - q0)) := by
          field_simp [hq0_pos.ne', h1q0_pos.ne']; ring
        rw [hid]
        have hgap : 0 ≤ q0 - q := sub_nonneg.mpr hq
        have hfrac : 0 ≤ p / q0 - (1 - p) / (1 - q0) := by
          rw [sub_nonneg, div_le_div_iff₀ h1q0_pos hq0_pos]
          nlinarith [show q0 ≤ p by dsimp [q0]; linarith]
        exact mul_nonneg hgap hfrac
      linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ p),
        mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)]
  -- Step 2: increasing in p on [p0, 1]
  have hstep_p : p0 * Real.log (p0 / q0) + (1 - p0) * Real.log ((1 - p0) / (1 - q0)) ≤
      p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0)) := by
    let P : PMF Bool := bernoulliPMF p (by linarith) hp1
    let P0 : PMF Bool := bernoulliPMF p0 hp0_pos.le (by dsimp [p0]; linarith)
    have hsupp_P : P.support ⊆ P0.support := fun b _ => by
      cases b
      · exact (bernoulliPMF_mem_support_false _ _).mpr hp0_lt1
      · exact (bernoulliPMF_mem_support_true _ _).mpr hp0_pos
    have hgibb := sum_mul_log_div_nonneg hsupp_P
    rw [Fintype.sum_bool, bernoulliPMF_apply_true, bernoulliPMF_apply_true,
      bernoulliPMF_apply_false, bernoulliPMF_apply_false] at hgibb
    have hid : (p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0))) -
        (p0 * Real.log (p0 / q0) + (1 - p0) * Real.log ((1 - p0) / (1 - q0))) -
        (p * Real.log (p / p0) + (1 - p) * Real.log ((1 - p) / (1 - p0))) =
        (p - p0) * Real.log ((p0 * (1 - q0)) / (q0 * (1 - p0))) := by
      by_cases hp_eq1 : p = 1
      · subst hp_eq1
        simp only [sub_self, zero_mul, add_zero]
        rw [Real.log_div (mul_pos hp0_pos h1q0_pos).ne' (mul_pos hq0_pos h1p0_pos).ne',
          Real.log_div one_pos.ne' hq0_pos.ne',
          Real.log_div hp0_pos.ne' hq0_pos.ne',
          Real.log_div h1p0_pos.ne' h1q0_pos.ne',
          Real.log_div one_pos.ne' hp0_pos.ne',
          Real.log_mul hp0_pos.ne' h1q0_pos.ne',
          Real.log_mul hq0_pos.ne' h1p0_pos.ne',
          Real.log_one]
        ring
      · have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq1)
        rw [Real.log_div (mul_pos hp0_pos h1q0_pos).ne' (mul_pos hq0_pos h1p0_pos).ne',
          Real.log_mul hp0_pos.ne' h1q0_pos.ne', Real.log_mul hq0_pos.ne' h1p0_pos.ne',
          Real.log_div hp_pos.ne' hq0_pos.ne', Real.log_div h1p_pos.ne' h1q0_pos.ne',
          Real.log_div hp0_pos.ne' hq0_pos.ne', Real.log_div h1p0_pos.ne' h1q0_pos.ne',
          Real.log_div hp_pos.ne' hp0_pos.ne', Real.log_div h1p_pos.ne' h1p0_pos.ne']
        ring
    have hlog_ge : 0 ≤ Real.log ((p0 * (1 - q0)) / (q0 * (1 - p0))) := by
      apply Real.log_nonneg
      rw [one_le_div (mul_pos hq0_pos h1p0_pos)]
      dsimp [p0, q0]; nlinarith
    have hdiff_p : 0 ≤ p - p0 := sub_nonneg.mpr hp
    nlinarith [mul_nonneg hdiff_p hlog_ge]
  -- Step 3: evaluate concrete `(1 - η, 1 - 10η)` bound using `1 - x⁻¹ ≤ log x` & `log 10 < 3`
  have h1 : 9 * η ≤ p0 * Real.log (p0 / q0) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp0_pos hq0_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp0_pos.le
    have heq : p0 * (1 - (p0 / q0)⁻¹) = p0 - q0 := by field_simp [hp0_pos.ne', hq0_pos.ne']
    rw [heq] at hmul
    dsimp [p0, q0] at hmul ⊢
    linarith
  have h2 : -3 * η < (1 - p0) * Real.log ((1 - p0) / (1 - q0)) := by
    have hdiv : (1 - p0) / (1 - q0) = (10 : ℝ)⁻¹ := by
      dsimp [p0, q0]; field_simp [hη.ne']; ring
    rw [hdiv, Real.log_inv]
    have h1p0 : 1 - p0 = η := by dsimp [p0]; ring
    rw [h1p0]
    nlinarith [log_ten_lt_three]
  linarith

private lemma binary_kl_ge_right {p q η : ℝ} (hη : 0 < η) (hη100 : η ≤ 1 / 100)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 - 10 * η) (hq : 1 - η ≤ q) (hq1 : q ≤ 1)
    (hsupp : (bernoulliPMF p hp0 (by linarith)).support ⊆
      (bernoulliPMF q (by linarith) hq1).support) :
    η < klDivNats (bernoulliPMF p hp0 (by linarith)) (bernoulliPMF q (by linarith) hq1) := by
  have hq_pos : 0 < q := by linarith
  let p0 : ℝ := 1 - 10 * η
  let q0 : ℝ := 1 - η
  have hp0_pos : 0 < p0 := by dsimp [p0]; linarith
  have hp0_lt1 : p0 < 1 := by dsimp [p0]; linarith
  have hq0_pos : 0 < q0 := by dsimp [q0]; linarith
  have h1p0_pos : 0 < 1 - p0 := by dsimp [p0]; linarith
  have h1q0_pos : 0 < 1 - q0 := by dsimp [q0]; linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1q_pos : 0 < 1 - q := by
    have hmem : false ∈ (bernoulliPMF p hp0 (by linarith)).support :=
      (bernoulliPMF_mem_support_false _ _).mpr (by linarith)
    have hq_lt1 := (bernoulliPMF_mem_support_false _ _).mp (hsupp hmem)
    linarith
  rw [klDivNats_eq_sum hsupp, Fintype.sum_bool, bernoulliPMF_apply_true, bernoulliPMF_apply_true,
    bernoulliPMF_apply_false, bernoulliPMF_apply_false]
  -- Step 1: increasing in q on [p, 1)
  have hstep_q : p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0)) ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp_zero : p = 0
    · subst hp_zero
      have hlog : Real.log (1 / (1 - q0)) ≤ Real.log (1 / (1 - q)) :=
        Real.log_le_log (div_pos one_pos h1q0_pos)
          (div_le_div_of_nonneg_left zero_le_one h1q_pos (by linarith))
      simpa using hlog
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      have hdiff_t : p * Real.log (p / q) - p * Real.log (p / q0) = p * Real.log (q0 / q) := by
        rw [← mul_sub, ← Real.log_div (div_pos hp_pos hq_pos).ne' (div_pos hp_pos hq0_pos).ne']
        congr 2; field_simp [hq_pos.ne', hq0_pos.ne', hp_pos.ne']
      have hdiff_f : (1 - p) * Real.log ((1 - p) / (1 - q)) -
            (1 - p) * Real.log ((1 - p) / (1 - q0)) =
          (1 - p) * Real.log ((1 - q0) / (1 - q)) := by
        rw [← mul_sub, ← Real.log_div (div_pos h1p_pos h1q_pos).ne' (div_pos h1p_pos h1q0_pos).ne']
        congr 2; field_simp [h1q_pos.ne', h1q0_pos.ne', h1p_pos.ne']
      have h1 : 1 - q / q0 ≤ Real.log (q0 / q) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hq0_pos hq_pos)
      have h2 : 1 - (1 - q) / (1 - q0) ≤ Real.log ((1 - q0) / (1 - q)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos h1q0_pos h1q_pos)
      have hcomb : 0 ≤ p * (1 - q / q0) + (1 - p) * (1 - (1 - q) / (1 - q0)) := by
        have hid : p * (1 - q / q0) + (1 - p) * (1 - (1 - q) / (1 - q0)) =
            (q - q0) * ((1 - p) / (1 - q0) - p / q0) := by
          field_simp [hq0_pos.ne', h1q0_pos.ne']; ring
        rw [hid]
        have hgap : 0 ≤ q - q0 := sub_nonneg.mpr hq
        have hfrac : 0 ≤ (1 - p) / (1 - q0) - p / q0 := by
          rw [sub_nonneg, div_le_div_iff₀ hq0_pos h1q0_pos]
          nlinarith [show p ≤ q0 by dsimp [q0]; linarith]
        exact mul_nonneg hgap hfrac
      linarith [mul_le_mul_of_nonneg_left h1 hp0, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤
        1 - p)]
  -- Step 2: decreasing in p on [0, p0]
  have hstep_p : p0 * Real.log (p0 / q0) + (1 - p0) * Real.log ((1 - p0) / (1 - q0)) ≤
      p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0)) := by
    let P : PMF Bool := bernoulliPMF p hp0 (by linarith)
    let P0 : PMF Bool := bernoulliPMF p0 hp0_pos.le (by dsimp [p0]; linarith)
    have hsupp_P : P.support ⊆ P0.support := fun b _ => by
      cases b
      · exact (bernoulliPMF_mem_support_false _ _).mpr hp0_lt1
      · exact (bernoulliPMF_mem_support_true _ _).mpr hp0_pos
    have hgibb := sum_mul_log_div_nonneg hsupp_P
    rw [Fintype.sum_bool, bernoulliPMF_apply_true, bernoulliPMF_apply_true,
      bernoulliPMF_apply_false, bernoulliPMF_apply_false] at hgibb
    have hid : (p * Real.log (p / q0) + (1 - p) * Real.log ((1 - p) / (1 - q0))) -
        (p0 * Real.log (p0 / q0) + (1 - p0) * Real.log ((1 - p0) / (1 - q0))) -
        (p * Real.log (p / p0) + (1 - p) * Real.log ((1 - p) / (1 - p0))) =
        (p0 - p) * Real.log ((q0 * (1 - p0)) / (p0 * (1 - q0))) := by
      by_cases hp_zero : p = 0
      · subst hp_zero
        simp only [zero_mul, sub_zero, zero_add, zero_div, Real.log_zero]
        rw [Real.log_div (mul_pos hq0_pos h1p0_pos).ne' (mul_pos hp0_pos h1q0_pos).ne',
          Real.log_div one_pos.ne' h1q0_pos.ne',
          Real.log_div hp0_pos.ne' hq0_pos.ne',
          Real.log_div h1p0_pos.ne' h1q0_pos.ne',
          Real.log_div one_pos.ne' h1p0_pos.ne',
          Real.log_mul hq0_pos.ne' h1p0_pos.ne',
          Real.log_mul hp0_pos.ne' h1q0_pos.ne',
          Real.log_one]
        ring
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
        rw [Real.log_div (mul_pos hq0_pos h1p0_pos).ne' (mul_pos hp0_pos h1q0_pos).ne',
          Real.log_mul hq0_pos.ne' h1p0_pos.ne', Real.log_mul hp0_pos.ne' h1q0_pos.ne',
          Real.log_div hp_pos.ne' hq0_pos.ne', Real.log_div h1p_pos.ne' h1q0_pos.ne',
          Real.log_div hp0_pos.ne' hq0_pos.ne', Real.log_div h1p0_pos.ne' h1q0_pos.ne',
          Real.log_div hp_pos.ne' hp0_pos.ne', Real.log_div h1p_pos.ne' h1p0_pos.ne']
        ring
    have hlog_ge : 0 ≤ Real.log ((q0 * (1 - p0)) / (p0 * (1 - q0))) := by
      apply Real.log_nonneg
      rw [one_le_div (mul_pos hp0_pos h1q0_pos)]
      dsimp [p0, q0]; nlinarith
    have hdiff_p : 0 ≤ p0 - p := sub_nonneg.mpr hp
    nlinarith [mul_nonneg hdiff_p hlog_ge]
  -- Step 3: concrete `(1 - 10η, 1 - η)` bound using `1 - x⁻¹ ≤ log x` & `2 < log 10`
  have h1 : -9 * η ≤ p0 * Real.log (p0 / q0) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp0_pos hq0_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp0_pos.le
    have heq : p0 * (1 - (p0 / q0)⁻¹) = p0 - q0 := by field_simp [hp0_pos.ne', hq0_pos.ne']
    rw [heq] at hmul
    dsimp [p0, q0] at hmul ⊢
    linarith
  have h2 : 20 * η < (1 - p0) * Real.log ((1 - p0) / (1 - q0)) := by
    have hdiv : (1 - p0) / (1 - q0) = 10 := by
      dsimp [p0, q0]; field_simp [hη.ne']; ring
    rw [hdiv]
    have h1p0 : 1 - p0 = 10 * η := by dsimp [p0]; ring
    rw [h1p0]
    nlinarith [two_lt_log_ten]
  linarith

open scoped Classical in
private lemma map_decide_mem_eq_bernoulliPMF {Ω : Type*} [Finite Ω] (P : PMF Ω) (S : Finset Ω)
    {p : ℝ} (hp : p = ∑ w ∈ S, (P w).toReal) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    P.map (fun w => decide (w ∈ S)) = bernoulliPMF p hp0 hp1 := by
  let := Fintype.ofFinite Ω
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  cases b
  · have hcomp : ∑ w ∈ Sᶜ, (P w).toReal = 1 - p := by
      have hadd := Finset.sum_add_sum_compl S (fun w : Ω => (P w).toReal)
      rw [sum_toReal] at hadd; linarith
    rw [bernoulliPMF_apply_false, ← hcomp, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    trans ∑ x : Ω, if x ∈ Sᶜ then (P x).toReal else 0
    · exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · rw [bernoulliPMF_apply_true, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]), hp]
    trans ∑ x : Ω, if x ∈ S then (P x).toReal else 0
    · exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [hx]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- KL high-probability transfer (forward): if `D_KL(P ‖ Q) ≤ η ≤ 1 / 100` (in bits, with
`supp P ⊆ supp Q`) and
`P(S) ≥ 1 - η`, then `Q(S) ≥ 1 - 10 * η`. -/
theorem klDiv_high_prob_left [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {S : Finset Ω} {η : ℝ}
    (hη : η ≤ 1 / 100) (hkl : klDivBits P Q ≤ η)
    (hP : 1 - η ≤ ∑ w ∈ S, (P w).toReal) :
    1 - 10 * η ≤ ∑ w ∈ S, (Q w).toReal := by
  classical
  let := Fintype.ofFinite Ω
  have hη_nn : 0 ≤ η := (klDivBits_nonneg P Q).trans hkl
  by_contra hlt
  push Not at hlt
  let p : ℝ := ∑ w ∈ S, (P w).toReal
  let q : ℝ := ∑ w ∈ S, (Q w).toReal
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ w : Ω, (P w).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal P
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ w : Ω, (Q w).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal Q
  have hPmap := map_decide_mem_eq_bernoulliPMF P S rfl hp0 hp1
  have hQmap := map_decide_mem_eq_bernoulliPMF Q S rfl hq0 hq1
  have hdproc := klDiv_toMeasure_map_le P Q (fun w => decide (w ∈ S))
  rw [hPmap, hQmap] at hdproc
  have hkl_top : klDiv P.toMeasure Q.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hsupp
  have hkl_nat : klDivNats P Q ≤ η := (klDivNats_le_klDivBits P Q).trans hkl
  have hd_nat : klDiv (bernoulliPMF p hp0 hp1).toMeasure (bernoulliPMF q hq0 hq1).toMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top hkl_top hdproc
  have hsupp_ber := klDiv_toMeasure_ne_top_iff.mp hd_nat
  have hle : klDivNats (bernoulliPMF p hp0 hp1) (bernoulliPMF q hq0 hq1) ≤ klDivNats P Q :=
    ENNReal.toReal_mono hkl_top hdproc
  rcases eq_or_lt_of_le hη_nn with rfl | hη_pos
  · have hp_eq : p = 1 := le_antisymm hp1 (by linarith)
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have hq_pos : 0 < q := by
      have hmem : true ∈ (bernoulliPMF p hp0 hp1).support :=
        (bernoulliPMF_mem_support_true _ _).mpr (by linarith)
      exact (bernoulliPMF_mem_support_true _ _).mp (hsupp_ber hmem)
    have hkl_pos : 0 < klDivNats (bernoulliPMF p hp0 hp1) (bernoulliPMF q hq0 hq1) := by
      rw [klDivNats_eq_sum hsupp_ber, Fintype.sum_bool, bernoulliPMF_apply_true,
        bernoulliPMF_apply_true, bernoulliPMF_apply_false, bernoulliPMF_apply_false, hp_eq]
      simp only [sub_self, zero_mul, add_zero, one_mul, one_div]
      rw [Real.log_inv, neg_pos]
      exact Real.log_neg hq_pos hq_lt
    linarith
  · have hgt := binary_kl_ge_left hη_pos hη hP hp1 hq0 hlt.le hsupp_ber
    linarith

/-- KL high-probability transfer (reverse): if `D_KL(P ‖ Q) ≤ η ≤ 1 / 100` (in bits, with
`supp P ⊆ supp Q`) and
`Q(S) ≥ 1 - η`, then `P(S) ≥ 1 - 10 * η`. -/
theorem klDiv_high_prob_right [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {S : Finset Ω} {η : ℝ}
    (hη : η ≤ 1 / 100) (hkl : klDivBits P Q ≤ η)
    (hQ : 1 - η ≤ ∑ w ∈ S, (Q w).toReal) :
    1 - 10 * η ≤ ∑ w ∈ S, (P w).toReal := by
  classical
  let := Fintype.ofFinite Ω
  have hη_nn : 0 ≤ η := (klDivBits_nonneg P Q).trans hkl
  by_contra hlt
  push Not at hlt
  let p : ℝ := ∑ w ∈ S, (P w).toReal
  let q : ℝ := ∑ w ∈ S, (Q w).toReal
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ w : Ω, (P w).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal P
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ w : Ω, (Q w).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal Q
  have hPmap := map_decide_mem_eq_bernoulliPMF P S rfl hp0 hp1
  have hQmap := map_decide_mem_eq_bernoulliPMF Q S rfl hq0 hq1
  have hdproc := klDiv_toMeasure_map_le P Q (fun w => decide (w ∈ S))
  rw [hPmap, hQmap] at hdproc
  have hkl_top : klDiv P.toMeasure Q.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hsupp
  have hkl_nat : klDivNats P Q ≤ η := (klDivNats_le_klDivBits P Q).trans hkl
  have hd_nat : klDiv (bernoulliPMF p hp0 hp1).toMeasure (bernoulliPMF q hq0 hq1).toMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top hkl_top hdproc
  have hsupp_ber := klDiv_toMeasure_ne_top_iff.mp hd_nat
  have hle : klDivNats (bernoulliPMF p hp0 hp1) (bernoulliPMF q hq0 hq1) ≤ klDivNats P Q :=
    ENNReal.toReal_mono hkl_top hdproc
  rcases eq_or_lt_of_le hη_nn with rfl | hη_pos
  · have hq_eq : q = 1 := le_antisymm hq1 (by linarith)
    have hp_lt : p < 1 := by dsimp [p]; linarith
    have hmem : false ∈ (bernoulliPMF p hp0 hp1).support :=
      (bernoulliPMF_mem_support_false _ _).mpr hp_lt
    have hq_lt1 := (bernoulliPMF_mem_support_false _ _).mp (hsupp_ber hmem)
    linarith
  · have hgt := binary_kl_ge_right hη_pos hη hp0 hlt.le hQ hq1 hsupp_ber
    linarith

private lemma kernel_prod_apply [Finite Ω] (X : PMF Ω) (K : Ω → PMF Bool) (w : Ω) (b : Bool) :
    (X.bind fun a => (K a).map (a, ·)) (w, b) = X w * K w b := by
  classical
  let := Fintype.ofFinite Ω
  rw [PMF.bind_apply, tsum_fintype]
  have hsingle : ∀ a : Ω, X a * ((K a).map (a, ·)) (w, b) =
      if a = w then X w * K w b else 0 := fun a => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    by_cases haw : a = w
    · subst haw
      cases b <;> simp
    · have hne : ∀ t : Bool, (w, b) ≠ (a, t) := fun t h => haw (congrArg Prod.fst h).symm
      simp only [haw, hne true, hne false, ↓reduceIte, add_zero, mul_zero]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma support_bind_subset [Finite Ω] {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support)
    (K : Ω → PMF Bool) : (P.bind K).support ⊆ (Q.bind K).support := by
  let := Fintype.ofFinite Ω
  intro b hb
  rw [PMF.mem_support_iff, PMF.bind_apply, tsum_fintype] at hb ⊢
  intro h0
  apply hb
  rw [Finset.sum_eq_zero_iff] at h0 ⊢
  intro w hw
  rcases mul_eq_zero.mp (h0 w hw) with hQw | hKb
  · have hPw : P w = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff Q w).mp (hsupp ((PMF.mem_support_iff P w).mpr hne)) hQw
    simp [hPw]
  · simp [hKb]

private lemma klDiv_bind_kernel_le [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) (K : Ω → PMF Bool) :
    klDiv (P.bind K).toMeasure (Q.bind K).toMeasure ≤ klDiv P.toMeasure Q.toMeasure := by
  let := Fintype.ofFinite Ω
  let jP : PMF (Ω × Bool) := P.bind (fun w => (K w).map (w, ·))
  let jQ : PMF (Ω × Bool) := Q.bind (fun w => (K w).map (w, ·))
  have hmP : jP.map Prod.snd = P.bind K := by
    dsimp [jP]
    rw [PMF.map_bind]
    congr 1
    funext w
    rw [PMF.map_comp]
    exact PMF.map_id (K w)
  have hmQ : jQ.map Prod.snd = Q.bind K := by
    dsimp [jQ]
    rw [PMF.map_bind]
    congr 1
    funext w
    rw [PMF.map_comp]
    exact PMF.map_id (K w)
  have hdp := klDiv_toMeasure_map_le jP jQ Prod.snd
  rw [hmP, hmQ] at hdp
  have hjP_app : ∀ w b, jP (w, b) = P w * K w b := fun w b => kernel_prod_apply P K w b
  have hjQ_app : ∀ w b, jQ (w, b) = Q w * K w b := fun w b => kernel_prod_apply Q K w b
  have hjsupp : jP.support ⊆ jQ.support := by
    intro ⟨w, b⟩ hb
    rw [PMF.mem_support_iff] at hb ⊢
    rw [hjP_app] at hb
    rw [hjQ_app]
    rw [mul_ne_zero_iff] at hb ⊢
    exact ⟨(PMF.mem_support_iff Q w).mp (hsupp ((PMF.mem_support_iff P w).mpr hb.1)), hb.2⟩
  have heq : klDiv jP.toMeasure jQ.toMeasure = klDiv P.toMeasure Q.toMeasure := by
    rw [klDiv_toMeasure_eq_ofReal hjsupp, klDiv_toMeasure_eq_ofReal hsupp]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P w = 0
    · simp [hjP_app, hw]
    · have hqw : Q w ≠ 0 :=
        (PMF.mem_support_iff Q w).mp (hsupp ((PMF.mem_support_iff P w).mpr hw))
      have hpw' : (P w).toReal ≠ 0 := fun h0 =>
        hw ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
      have hqw' : (Q w).toReal ≠ 0 := fun h0 =>
        hqw ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
      have hterm : ∀ b : Bool,
          (jP (w, b)).toReal * Real.log ((jP (w, b)).toReal / (jQ (w, b)).toReal) =
            (K w b).toReal * ((P w).toReal * Real.log ((P w).toReal / (Q w).toReal)) := fun b => by
        rw [hjP_app, hjQ_app]
        by_cases hkb : K w b = 0
        · simp [hkb]
        · have hkb' : (K w b).toReal ≠ 0 := fun h0 =>
            hkb ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _))
          simp only [ENNReal.toReal_mul]
          rw [show ((P w).toReal * (K w b).toReal) / ((Q w).toReal * (K w b).toReal) =
              (P w).toReal / (Q w).toReal by field_simp [hqw', hkb']]
          ring
      simp_rw [hterm, ← Finset.sum_mul, sum_toReal, one_mul]
  exact hdp.trans_eq heq

/-- KL `[0, 1]`-valued expectation transfer (forward): for `f : Ω → [0, 1]` and
`D_KL(P ‖ Q) ≤ η ≤ 1 / 100` (in bits),
if `E_P[f] ≥ 1 - η` then `E_Q[f] ≥ 1 - 10 * η`. -/
theorem klDiv_unitInterval_expect_left [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {f : Ω → ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1) {η : ℝ} (hη : η ≤ 1 / 100)
    (hkl : klDivBits P Q ≤ η) (hEP : 1 - η ≤ ∑ w, (P w).toReal * f w) :
    1 - 10 * η ≤ ∑ w, (Q w).toReal * f w := by
  let K : Ω → PMF Bool := fun w => bernoulliPMF (f w) (hf0 w) (hf1 w)
  have hkl' : klDivBits (P.bind K) (Q.bind K) ≤ η := by
    have hle : klDiv (P.bind K).toMeasure (Q.bind K).toMeasure ≤ klDiv P.toMeasure Q.toMeasure :=
      klDiv_bind_kernel_le hsupp K
    have hne : klDiv P.toMeasure Q.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hsupp
    unfold klDivBits klDivNats at hkl ⊢
    exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono hne hle) log_two_pos.le).trans hkl
  have hEP' : 1 - η ≤ ∑ b ∈ ({true} : Finset Bool), ((P.bind K) b).toReal := by
    simp only [Finset.sum_singleton, bind_apply_toReal]
    refine hEP.trans_eq ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [bernoulliPMF_apply_true]
  have hEQ' := klDiv_high_prob_left (support_bind_subset hsupp K) (S := {true}) hη hkl' hEP'
  simp only [Finset.sum_singleton, bind_apply_toReal] at hEQ'
  refine hEQ'.trans_eq ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [bernoulliPMF_apply_true]

/-- KL `[0, 1]`-valued expectation transfer (reverse): for `f : Ω → [0, 1]` and
`D_KL(P ‖ Q) ≤ η ≤ 1 / 100` (in bits),
if `E_Q[f] ≥ 1 - η` then `E_P[f] ≥ 1 - 10 * η`. -/
theorem klDiv_unitInterval_expect_right [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {f : Ω → ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1) {η : ℝ} (hη : η ≤ 1 / 100)
    (hkl : klDivBits P Q ≤ η) (hEQ : 1 - η ≤ ∑ w, (Q w).toReal * f w) :
    1 - 10 * η ≤ ∑ w, (P w).toReal * f w := by
  let K : Ω → PMF Bool := fun w => bernoulliPMF (f w) (hf0 w) (hf1 w)
  have hkl' : klDivBits (P.bind K) (Q.bind K) ≤ η := by
    have hle : klDiv (P.bind K).toMeasure (Q.bind K).toMeasure ≤ klDiv P.toMeasure Q.toMeasure :=
      klDiv_bind_kernel_le hsupp K
    have hne : klDiv P.toMeasure Q.toMeasure ≠ ⊤ := klDiv_toMeasure_ne_top_iff.mpr hsupp
    unfold klDivBits klDivNats at hkl ⊢
    exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono hne hle) log_two_pos.le).trans hkl
  have hEQ' : 1 - η ≤ ∑ b ∈ ({true} : Finset Bool), ((Q.bind K) b).toReal := by
    simp only [Finset.sum_singleton, bind_apply_toReal]
    refine hEQ.trans_eq ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [bernoulliPMF_apply_true]
  have hEP' := klDiv_high_prob_right (support_bind_subset hsupp K) (S := {true}) hη hkl' hEQ'
  simp only [Finset.sum_singleton, bind_apply_toReal] at hEP'
  refine hEP'.trans_eq ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [bernoulliPMF_apply_true]

/-- KL `[0, 2]`-valued bounded expectation transfer (forward): for `f : Ω → [0, 2]` and
`D_KL(P ‖ Q) ≤ η ≤ 1 / 100`, if `E_P[f] ≤ η`
then `E_Q[f] ≤ 20 * η`. -/
theorem klDiv_bdd_expect_left [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {f : Ω → ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hf2 : ∀ w, f w ≤ 2) {η : ℝ} (hη : η ≤ 1 / 100)
    (hkl : klDivBits P Q ≤ η) (hEP : ∑ w, (P w).toReal * f w ≤ η) :
    ∑ w, (Q w).toReal * f w ≤ 20 * η := by
  have hη_nn : 0 ≤ η := (klDivBits_nonneg P Q).trans hkl
  let g : Ω → ℝ := fun w => 1 - f w / 2
  have hg0 : ∀ w, 0 ≤ g w := fun w => by dsimp [g]; linarith [hf2 w]
  have hg1 : ∀ w, g w ≤ 1 := fun w => by dsimp [g]; linarith [hf0 w]
  have hEPg : 1 - η ≤ ∑ w, (P w).toReal * g w := by
    have hsum : ∑ w, (P w).toReal * g w = 1 - (∑ w, (P w).toReal * f w) / 2 := by
      simp only [g, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal, mul_div_assoc',
        ← Finset.sum_div]
    linarith
  have hEQg := klDiv_unitInterval_expect_left hsupp hg0 hg1 hη hkl hEPg
  have hsumQ : ∑ w, (Q w).toReal * g w = 1 - (∑ w, (Q w).toReal * f w) / 2 := by
    simp only [g, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal, mul_div_assoc',
      ← Finset.sum_div]
  linarith

/-- KL `[0, 2]`-valued bounded expectation transfer (reverse): for `f : Ω → [0, 2]` and
`D_KL(P ‖ Q) ≤ η ≤ 1 / 100`, if `E_Q[f] ≤ η`
then `E_P[f] ≤ 20 * η`. -/
theorem klDiv_bdd_expect_right [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} (hsupp : P.support ⊆ Q.support) {f : Ω → ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hf2 : ∀ w, f w ≤ 2) {η : ℝ} (hη : η ≤ 1 / 100)
    (hkl : klDivBits P Q ≤ η) (hEQ : ∑ w, (Q w).toReal * f w ≤ η) :
    ∑ w, (P w).toReal * f w ≤ 20 * η := by
  have hη_nn : 0 ≤ η := (klDivBits_nonneg P Q).trans hkl
  let g : Ω → ℝ := fun w => 1 - f w / 2
  have hg0 : ∀ w, 0 ≤ g w := fun w => by dsimp [g]; linarith [hf2 w]
  have hg1 : ∀ w, g w ≤ 1 := fun w => by dsimp [g]; linarith [hf0 w]
  have hEQg : 1 - η ≤ ∑ w, (Q w).toReal * g w := by
    have hsum : ∑ w, (Q w).toReal * g w = 1 - (∑ w, (Q w).toReal * f w) / 2 := by
      simp only [g, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal, mul_div_assoc',
        ← Finset.sum_div]
    linarith
  have hEPg := klDiv_unitInterval_expect_right hsupp hg0 hg1 hη hkl hEQg
  have hsumP : ∑ w, (P w).toReal * g w = 1 - (∑ w, (P w).toReal * f w) / 2 := by
    simp only [g, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal, mul_div_assoc',
      ← Finset.sum_div]
  linarith

end HellingerKLAndHighProb

section CorrelatedSampling

open scoped ENNReal unitInterval

/-- Exposed uniform seed point measure on `Ω × [0, 1]` matching `CslibFrontier` `seedPoint`. -/
@[expose] noncomputable def pseudoSeedPoint (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] : Measure (Ω × I) :=
  (uniformOfFintype Ω).toMeasure.prod volume

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] :
    IsProbabilityMeasure (pseudoSeedPoint Ω) := by
  unfold pseudoSeedPoint
  infer_instance

/-- Exposed shared i.i.d. seed sequence measure `ℕ → Ω × [0, 1]`. -/
@[expose] noncomputable def pseudoSeed (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] : Measure (ℕ → Ω × I) :=
  Measure.infinitePi fun _ => pseudoSeedPoint Ω

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (pseudoSeed Ω) := by
  unfold pseudoSeed
  infer_instance

/-- Exposed under-graph acceptance region `{ (x, u) ∈ Ω × [0, 1] | u < t x }`. -/
@[expose] def pseudoUnderGraph {Ω : Type*} (t : Ω → ℝ) : Set (Ω × I) :=
  {p | (p.2 : ℝ) < t p.1}

private lemma measurableSet_pseudoUnderGraph {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (t : Ω → ℝ) : MeasurableSet (pseudoUnderGraph t) :=
  measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    ((measurable_of_countable t).comp measurable_fst)

private lemma pseudoSeedPoint_pseudoUnderGraph {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {t : Ω → ℝ} (h0 : ∀ w, 0 ≤ t w) (h1 : ∀ w, t w ≤ 1) :
    pseudoSeedPoint Ω (pseudoUnderGraph t) =
      (∑ w, ENNReal.ofReal (t w)) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [pseudoSeedPoint, Measure.prod_apply (measurableSet_pseudoUnderGraph t), lintegral_fintype,
    sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hslice : Prod.mk s ⁻¹' pseudoUnderGraph t = Set.Iio (⟨t s, h0 s, h1 s⟩ : I) := by
    ext u
    simp [pseudoUnderGraph, ← Subtype.coe_lt_coe]
  rw [hslice, unitInterval.volume_Iio,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), uniformOfFintype_apply]

/-- Rescaled acceptance threshold `P̃(w) / (1 + ε)` in `[0, 1]` for correlated sampling of a
pseudo-distribution `P̃ ≤ (1 + ε) P`. -/
@[expose] noncomputable def pseudoSample {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (ε : ℝ) (Ptilde : PseudoDist Ω) (ω : ℕ → Ω × I) : Ω :=
  (firstHit (pseudoUnderGraph fun w => Ptilde w / (1 + ε)) (Classical.arbitrary Ω, 0) ω).1

/-- Total mass of a pseudo-distribution lower-bounded by `(1 - ε) P` with `ε < 1/2` is positive. -/
theorem pseudoMass_pos_of_lower {Ω : Type*} [Fintype Ω] {P : PMF Ω}
    {Ptilde : PseudoDist Ω} {ε : ℝ} (hε : ε < 1 / 2)
    (hP_lo : ∀ w, (1 - ε) * (P w).toReal ≤ Ptilde w) :
    0 < pseudoMass Ptilde := by
  have hle : 1 - ε ≤ pseudoMass Ptilde := by
    calc 1 - ε = (1 - ε) * ∑ w : Ω, (P w).toReal := by rw [sum_toReal, mul_one]
      _ = ∑ w : Ω, (1 - ε) * (P w).toReal := Finset.mul_sum _ _ _
      _ ≤ ∑ w : Ω, Ptilde w := Finset.sum_le_sum fun w _ => hP_lo w
      _ = pseudoMass Ptilde := rfl
  linarith

/-- Shared-seed correlated sampling for pseudo-distributions `P̃, Q̃` satisfying
`(1 - ε) P ≤ P̃ ≤ (1 + ε) P` and `(1 - ε) Q ≤ Q̃ ≤ (1 + ε) Q` (`0 < ε < 1/2`), with
`SD(P̃, Q̃) ≤ η`: each party's output is distributed as the normalized pseudo-distribution and
their outputs disagree with probability at most `4 * η`. -/
theorem pseudoCorrelatedSampling {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P Q : PMF Ω} {Ptilde Qtilde : PseudoDist Ω} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hSD : pseudoSD Ptilde Qtilde ≤ η)
    (hP_lo : ∀ w, (1 - ε) * (P w).toReal ≤ Ptilde w)
    (hP_hi : ∀ w, Ptilde w ≤ (1 + ε) * (P w).toReal)
    (hQ_lo : ∀ w, (1 - ε) * (Q w).toReal ≤ Qtilde w)
    (hQ_hi : ∀ w, Qtilde w ≤ (1 + ε) * (Q w).toReal) :
    let hPm : 0 < pseudoMass Ptilde := pseudoMass_pos_of_lower hε hP_lo
    let hQm : 0 < pseudoMass Qtilde := pseudoMass_pos_of_lower hε hQ_lo
    (pseudoSeed Ω).map (pseudoSample ε Ptilde) = (normalizePseudo Ptilde hPm).toMeasure ∧
    (pseudoSeed Ω).map (pseudoSample ε Qtilde) = (normalizePseudo Qtilde hQm).toMeasure ∧
    (pseudoSeed Ω).real {ω | pseudoSample ε Ptilde ω ≠ pseudoSample ε Qtilde ω} ≤ 4 * η := by
  intro hPm hQm
  have h1e_pos : 0 < 1 + ε := by linarith
  let tP : Ω → ℝ := fun w => Ptilde w / (1 + ε)
  let tQ : Ω → ℝ := fun w => Qtilde w / (1 + ε)
  have htP0 : ∀ w, 0 ≤ tP w := fun w => div_nonneg (Ptilde.nonneg w) h1e_pos.le
  have htP1 : ∀ w, tP w ≤ 1 := fun w => by
    have h1 := div_le_div_of_nonneg_right (hP_hi w) h1e_pos.le
    rw [mul_div_cancel_left₀ _ h1e_pos.ne'] at h1
    exact h1.trans (toReal_apply_le_one P w)
  have htQ0 : ∀ w, 0 ≤ tQ w := fun w => div_nonneg (Qtilde.nonneg w) h1e_pos.le
  have htQ1 : ∀ w, tQ w ≤ 1 := fun w => by
    have h1 := div_le_div_of_nonneg_right (hQ_hi w) h1e_pos.le
    rw [mul_div_cancel_left₀ _ h1e_pos.ne'] at h1
    exact h1.trans (toReal_apply_le_one Q w)
  have hseedP_ne0 : pseudoSeedPoint Ω (pseudoUnderGraph tP) ≠ 0 := by
    rw [pseudoSeedPoint_pseudoUnderGraph htP0 htP1, mul_ne_zero_iff]
    refine ⟨?_, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)⟩
    intro hsum0
    rw [Finset.sum_eq_zero_iff] at hsum0
    have hmt : ∀ w : Ω, Ptilde w = 0 := fun w => by
      have hw := ENNReal.ofReal_eq_zero.mp (hsum0 w (Finset.mem_univ w))
      have : tP w = 0 := le_antisymm hw (htP0 w)
      exact (div_eq_zero_iff.mp this).resolve_right h1e_pos.ne'
    have hm0 : pseudoMass Ptilde = 0 := Finset.sum_eq_zero fun w _ => hmt w
    linarith
  have hseedQ_ne0 : pseudoSeedPoint Ω (pseudoUnderGraph tQ) ≠ 0 := by
    rw [pseudoSeedPoint_pseudoUnderGraph htQ0 htQ1, mul_ne_zero_iff]
    refine ⟨?_, ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)⟩
    intro hsum0
    rw [Finset.sum_eq_zero_iff] at hsum0
    have hmt : ∀ w : Ω, Qtilde w = 0 := fun w => by
      have hw := ENNReal.ofReal_eq_zero.mp (hsum0 w (Finset.mem_univ w))
      have : tQ w = 0 := le_antisymm hw (htQ0 w)
      exact (div_eq_zero_iff.mp this).resolve_right h1e_pos.ne'
    have hm0 : pseudoMass Qtilde = 0 := Finset.sum_eq_zero fun w _ => hmt w
    linarith
  have hmarg : ∀ (Xtilde : PseudoDist Ω) (hXm : 0 < pseudoMass Xtilde)
      (tX : Ω → ℝ) (htX : ∀ w, tX w = Xtilde w / (1 + ε))
      (htX0 : ∀ w, 0 ≤ tX w) (htX1 : ∀ w, tX w ≤ 1)
      (hseedX : pseudoSeedPoint Ω (pseudoUnderGraph tX) ≠ 0),
      (pseudoSeed Ω).map (fun ω => (firstHit (pseudoUnderGraph tX)
        (Classical.arbitrary Ω, 0) ω).1) =
        (normalizePseudo Xtilde hXm).toMeasure := fun Xtilde hXm tX htX htX0 htX1 hseedX => by
    refine Measure.ext_of_singleton fun w => ?_
    change ((pseudoSeed Ω).map (Prod.fst ∘ firstHit (pseudoUnderGraph tX)
      (Classical.arbitrary Ω, 0))) {w} = _
    unfold pseudoSeed
    rw [← Measure.map_map measurable_fst
        (measurable_firstHit (measurableSet_pseudoUnderGraph tX) _),
      map_firstHit _ (measurableSet_pseudoUnderGraph tX) hseedX,
      Measure.map_apply measurable_fst (measurableSet_singleton w),
      cond_apply (measurableSet_pseudoUnderGraph tX),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
    classical
    have hslice : pseudoUnderGraph tX ∩ Prod.fst ⁻¹' {w} =
        pseudoUnderGraph fun x => if x = w then tX x else 0 := by
      ext ⟨x, u⟩
      by_cases hx : x = w
      · simp [pseudoUnderGraph, hx]
      · simpa [pseudoUnderGraph, hx] using u.2.1
    rw [hslice, pseudoSeedPoint_pseudoUnderGraph htX0 htX1,
      pseudoSeedPoint_pseudoUnderGraph (fun x => by split_ifs <;> simp [htX0])
        (fun x => by split_ifs <;> simp [htX1])]
    have hcard : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hcard_top : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmass_eq : ∑ x : Ω, ENNReal.ofReal (tX x) =
        ENNReal.ofReal (pseudoMass Xtilde / (1 + ε)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => htX0 x), pseudoMass]
      simp_rw [htX, Finset.sum_div]
    rw [hmass_eq, Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, normalizePseudo, PMF.ofFintype_apply]
    have hnum_pos : 0 < pseudoMass Xtilde / (1 + ε) := div_pos hXm h1e_pos
    have hden_ne0 : ENNReal.ofReal (pseudoMass Xtilde / (1 + ε)) * (Fintype.card Ω : ℝ≥0∞)⁻¹ ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hnum_pos).ne' (ENNReal.inv_ne_zero.mpr hcard_top)
    have hlhs_top :
        (ENNReal.ofReal (pseudoMass Xtilde / (1 + ε)) * (Fintype.card Ω : ℝ≥0∞)⁻¹)⁻¹ *
          (ENNReal.ofReal (tX w) * (Fintype.card Ω : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hden_ne0)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hcard))
    refine (ENNReal.toReal_eq_toReal_iff' hlhs_top ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnum_pos.le,
      ENNReal.toReal_ofReal (htX0 w), ENNReal.toReal_ofReal (div_nonneg (Xtilde.2 w) hXm.le),
      htX w]
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hXm.ne', h1e_pos.ne', hcard_pos.ne']
  refine ⟨hmarg Ptilde hPm tP (fun _ => rfl) htP0 htP1 hseedP_ne0,
    hmarg Qtilde hQm tQ (fun _ => rfl) htQ0 htQ1 hseedQ_ne0, ?_⟩
  -- Disagreement bound
  let d : Ω × I := (Classical.arbitrary Ω, 0)
  let tU : Ω → ℝ := fun w => max (tP w) (tQ w)
  let tM : Ω → ℝ := fun w => min (tP w) (tQ w)
  let U : Set (Ω × I) := pseudoUnderGraph tU
  let M : Set (Ω × I) := pseudoUnderGraph tM
  have hPU : pseudoUnderGraph tP ⊆ U := fun p (h : (p.2 : ℝ) < tP p.1) =>
    lt_of_lt_of_le h (le_max_left _ _)
  have hQU : pseudoUnderGraph tQ ⊆ U := fun p (h : (p.2 : ℝ) < tQ p.1) =>
    lt_of_lt_of_le h (le_max_right _ _)
  have hMP : M ⊆ pseudoUnderGraph tP := fun p (h : (p.2 : ℝ) < tM p.1) =>
    lt_of_lt_of_le h (min_le_left _ _)
  have hMQ : M ⊆ pseudoUnderGraph tQ := fun p (h : (p.2 : ℝ) < tM p.1) =>
    lt_of_lt_of_le h (min_le_right _ _)
  have hMU : M ⊆ U := hMP.trans hPU
  have hsub : {ω | pseudoSample ε Ptilde ω ≠ pseudoSample ε Qtilde ω} ⊆
      firstHit U d ⁻¹' Mᶜ := by
    refine fun ω hne hM => hne ?_
    change (firstHit (pseudoUnderGraph tP) d ω).1 = (firstHit (pseudoUnderGraph tQ) d ω).1
    by_cases h : ∃ n, ω n ∈ U
    · rw [firstHit_eq_of_subset hPU h (hMP hM), firstHit_eq_of_subset hQU h (hMQ hM)]
    · push Not at h
      rw [firstHit_of_forall_notMem fun n hn => h n (hPU hn),
        firstHit_of_forall_notMem fun n hn => h n (hQU hn)]
  have hU0 : pseudoSeedPoint Ω U ≠ 0 := fun h => hseedP_ne0 (measure_mono_null hPU h)
  have hprob : (pseudoSeed Ω).real (firstHit U d ⁻¹' Mᶜ) =
      ((pseudoSeedPoint Ω).real U - (pseudoSeedPoint Ω).real M) /
        (pseudoSeedPoint Ω).real U := by
    rw [measureReal_def,
      ← Measure.map_apply (measurable_firstHit (measurableSet_pseudoUnderGraph tU) d)
        (measurableSet_pseudoUnderGraph tM).compl]
    unfold pseudoSeed
    rw [map_firstHit _ (measurableSet_pseudoUnderGraph tU) hU0,
      cond_apply (measurableSet_pseudoUnderGraph tU),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Set.sdiff_eq,
      ← measureReal_def, ← measureReal_def,
      measureReal_sdiff hMU (measurableSet_pseudoUnderGraph tM), div_eq_inv_mul]
  have hU_real : (pseudoSeedPoint Ω).real U = (∑ w : Ω, tU w) / Fintype.card Ω := by
    rw [measureReal_def,
      pseudoSeedPoint_pseudoUnderGraph (fun w => le_max_of_le_left (htP0 w))
        (fun w => max_le (htP1 w) (htQ1 w)), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
    refine congrArg (· * _) (Finset.sum_congr rfl fun w _ => ?_)
    exact ENNReal.toReal_ofReal (le_max_of_le_left (htP0 w))
  have hM_real : (pseudoSeedPoint Ω).real M = (∑ w : Ω, tM w) / Fintype.card Ω := by
    rw [measureReal_def,
      pseudoSeedPoint_pseudoUnderGraph (fun w => le_min (htP0 w) (htQ0 w))
        (fun w => min_le_of_left_le (htP1 w)), ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
    refine congrArg (· * _) (Finset.sum_congr rfl fun w _ => ?_)
    exact ENNReal.toReal_ofReal (le_min (htP0 w) (htQ0 w))
  have hnum : (∑ w : Ω, tU w) - (∑ w : Ω, tM w) ≤ (2 * η) / (1 + ε) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ w : Ω, tU w - tM w = |Ptilde w - Qtilde w| / (1 + ε) := fun w => by
      dsimp [tU, tM]
      rw [max_sub_min_eq_abs, abs_sub_comm]
      dsimp [tP, tQ]
      rw [← sub_div, abs_div, abs_of_pos h1e_pos]
    simp_rw [hpt, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ h1e_pos.le
    have h2 : ∑ w : Ω, |Ptilde w - Qtilde w| = 2 * pseudoSD Ptilde Qtilde := by
      rw [pseudoSD]; ring
    linarith
  have hden : (1 - ε) / (1 + ε) ≤ ∑ w : Ω, tU w := by
    calc (1 - ε) / (1 + ε)
        = (∑ w : Ω, (1 - ε) * (P w).toReal) / (1 + ε) := by
          rw [← Finset.mul_sum, sum_toReal, mul_one]
      _ ≤ (∑ w : Ω, Ptilde w) / (1 + ε) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hP_lo w) h1e_pos.le
      _ = ∑ w : Ω, tP w := Finset.sum_div _ _ _
      _ ≤ ∑ w : Ω, tU w := Finset.sum_le_sum fun w _ => le_max_left _ _
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hη0 : 0 ≤ η := (pseudoSD_nonneg Ptilde Qtilde).trans hSD
  refine (measureReal_mono hsub).trans ?_
  rw [hprob, hU_real, hM_real, ← sub_div, div_div_div_cancel_right₀ hcard_pos.ne']
  have hU_pos : 0 < ∑ w : Ω, tU w :=
    lt_of_lt_of_le (div_pos (by linarith) h1e_pos) hden
  calc ((∑ w : Ω, tU w) - ∑ w : Ω, tM w) / ∑ w : Ω, tU w
      ≤ ((2 * η) / (1 + ε)) / ((1 - ε) / (1 + ε)) :=
        div_le_div₀ (by positivity) hnum (div_pos (by linarith) h1e_pos) hden
    _ = (2 * η) / (1 - ε) := div_div_div_cancel_right₀ h1e_pos.ne' _ _
    _ ≤ 4 * η := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

end CorrelatedSampling

end CslibFrontier.Probability.HellingerKL
