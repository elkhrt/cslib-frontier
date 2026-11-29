module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Entropy Inequalities: Subadditivity, Data Processing, and Generalized Fano

This module extends `CslibFrontier.Probability.Entropy` and
`CslibFrontier.Probability.MutualInformation` with standard finite-support information-theoretic
inequalities in base-2 bits:

- Base-2 binary entropy `binaryEntropy`, its equality with Bernoulli Shannon entropy, concavity on
  `[0, 1]`, and monotonicity on `[0, 1 / 2]`.
- `d`-variable subadditivity of Shannon entropy: `H(X_1, ..., X_d) ≤ ∑_i H(X_i)`.
- Finite Markov chains `IsMarkovChain` (defined by `I(X; Z | Y) = 0`), kernel construction
  `isMarkovChain_of_kernel`, and the Data Processing Inequality `I(X; Z) ≤ I(X; Y)`.
- Generalized Fano / Hamming-distance entropy bound: if `𝔼_W[d_H(W, v)] ≤ ε * k` for
  `0 ≤ ε ≤ 1 / 2`, then `H(W) ≤ k * H_2(ε)`.

## Main definitions

- `CslibFrontier.Probability.binaryEntropy`: base-2 binary entropy `H_2(p)`.
- `CslibFrontier.Probability.IsMarkovChain`: Markov-chain predicate `X → Y → Z` on finite joint
  PMFs.

## Main results

- `CslibFrontier.Probability.entropy_subadditivity`: `d`-variable entropy subadditivity.
- `CslibFrontier.Probability.data_processing_inequality`: `I(X; Z) ≤ I(X; Y)` for `X → Y → Z`.
- `CslibFrontier.Probability.generalized_fano`: Hamming-distance upper bound on bit-string entropy.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.Probability Finset
open scoped BigOperators

/-- Base-2 binary entropy function `H_2(p) = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Base-2 binary entropy agrees with the Shannon entropy of a Bernoulli distribution. -/
theorem entropy_bool_eq_binaryEntropy (q : PMF Bool) :
    PMF.entropy q = binaryEntropy (q true).toReal := by
  rw [PMF.entropy_eq_sum, binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 1
  have hsum : (q false).toReal + (q true).toReal = 1 := by
    have := PMF.sum_toReal q
    simpa [Fintype.sum_bool, add_comm] using this
  have hfalse : (q false).toReal = 1 - (q true).toReal := by linarith
  simp [hfalse]

/-- Base-2 binary entropy is concave on `[0, 1]`. -/
theorem concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog : 0 ≤ (Real.log 2)⁻¹ := by positivity
  have hfun : binaryEntropy = fun x => (Real.log 2)⁻¹ • Real.binEntropy x := by
    ext x
    simp [binaryEntropy, div_eq_mul_inv, mul_comm]
  rw [hfun]
  exact Real.strictConcave_binEntropy.concaveOn.smul hlog

/-- Base-2 binary entropy is monotone on `[0, 1 / 2]`. -/
theorem monotoneOn_binaryEntropy_Icc_half :
    MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  have hmono : Real.binEntropy x ≤ Real.binEntropy y := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (Real.binEntropy_strictMonoOn (by simpa [one_div] using hx)
        (by simpa [one_div] using hy) hlt).le
  exact div_le_div_of_nonneg_right hmono (Real.log_nonneg (by norm_num))

/-- `d`-variable subadditivity of Shannon entropy: `H(X_1, ..., X_d) ≤ ∑_i H(X_i)`. -/
theorem entropy_subadditivity :
    ∀ {d : ℕ} {X : Fin d → Type*} [∀ i, Finite (X i)] (p : PMF (∀ i, X i)),
      PMF.entropy p ≤ ∑ i : Fin d, PMF.entropy (p.map fun x => x i)
  | 0, _, _, p => by
      have hsub : p.support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
      simp [PMF.entropy_eq_zero_of_subsingleton_support p hsub]
  | d + 1, X, _, p => by
      let e : (∀ i : Fin (d + 1), X i) ≃ X 0 × (∀ i : Fin d, X i.succ) :=
        ⟨fun x => (x 0, fun i => x i.succ),
         fun q => Fin.cons q.1 q.2,
         fun x => Fin.cons_self_tail x,
         fun ⟨a, b⟩ => Prod.ext (Fin.cons_zero a b) (Fin.tail_cons a b)⟩
      have heq : PMF.entropy p = PMF.entropy (p.map e) :=
        (PMF.entropy_map_of_injective p e.injective).symm
      have hpair := PMF.entropy_le_entropy_map_fst_add_entropy_map_snd (p.map e)
      have hfst : (p.map e).map Prod.fst = p.map (fun x => x 0) := by
        rw [PMF.map_comp]; rfl
      have hsnd : (p.map e).map Prod.snd = p.map (fun x => fun i : Fin d => x i.succ) := by
        rw [PMF.map_comp]; rfl
      have ih := entropy_subadditivity (p := p.map fun x (i : Fin d) => x i.succ)
      have hmaps : ∀ i : Fin d,
          (p.map fun x (j : Fin d) => x j.succ).map (fun y => y i) = p.map (fun x => x i.succ) :=
        fun i => by rw [PMF.map_comp]; rfl
      simp only [hmaps] at ih
      rw [heq, Fin.sum_univ_succ]
      rw [hfst, hsnd] at hpair
      linarith

/-- Symmetry of mutual information: `I(B; A) = I(A; B)`. -/
theorem mutualInfo_swap {α β : Type*} [Finite α] [Finite β] (q : PMF (α × β)) :
    PMF.mutualInfo (q.map Prod.swap) = PMF.mutualInfo q := by
  have h1 : q.map Prod.swap = q.map fun x => (x.2, x.1) := rfl
  have h2 : q = q.map fun x => (x.1, x.2) := (PMF.map_id q).symm
  conv_lhs => rw [h1, PMF.mutualInfo_map]
  conv_rhs => rw [h2, PMF.mutualInfo_map]
  have he : PMF.entropy (q.map fun x => (x.2, x.1)) = PMF.entropy (q.map fun x => (x.1, x.2)) :=
    PMF.entropy_map_eq_of_comp q (e := Prod.swap) Prod.swap_injective fun _ _ => rfl
  rw [he]
  ring

/-- Finite random variables `(X, Y, Z)` form a Markov chain `X → Y → Z` when `I(X; Z | Y) = 0`. -/
def IsMarkovChain {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) : Prop :=
  PMF.condMutualInfo (joint.map fun t => (t.2.1, t.1, t.2.2)) = 0

/-- Sampling `(X, Y)` from `pXY` and `Z` from a Markov kernel `K : β → PMF γ` depending only on
`Y` produces a Markov chain `X → Y → Z`. -/
theorem isMarkovChain_of_kernel {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (pXY : PMF (α × β)) (K : β → PMF γ) :
    IsMarkovChain (pXY.bind fun xy => (K xy.2).map fun z => (xy.1, xy.2, z)) := by
  classical
  let joint := pXY.bind fun xy => (K xy.2).map fun z => (xy.1, xy.2, z)
  have hmap : joint.map (fun t => (t.2.1, t.1, t.2.2)) =
      pXY.bind fun xy => (K xy.2).map fun z => (xy.2, xy.1, z) := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    rfl
  rw [IsMarkovChain, hmap]
  refine PMF.condMutualInfo_eq_zero_of_apply_eq_mul _ (fun y x => pXY (x, y)) (fun y z => K y z) ?_
  intro y x z
  rw [PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [Ne.symm hz']
  · rintro ⟨x', y'⟩ hne
    have hne' : ∀ z', (y, x, z) ≠ (y', x', z') := fun z' heq => by
      simp only [Prod.mk.injEq] at heq
      exact hne (Prod.ext heq.2.1.symm heq.1.symm)
    simp [PMF.map_apply, hne']

/-- Data Processing Inequality: if `(X, Y, Z)` form a Markov chain `X → Y → Z`, then
`I(X; Z) ≤ I(X; Y)`. -/
theorem data_processing_inequality {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) (h : IsMarkovChain joint) :
    PMF.mutualInfo (joint.map fun t => (t.1, t.2.2)) ≤
      PMF.mutualInfo (joint.map fun t => (t.1, t.2.1)) := by
  have h1 := PMF.mutualInfo_map_prodMk_eq_add joint (fun t => t.2.1) (fun t => t.2.2)
    (fun t => t.1)
  have h2 := PMF.mutualInfo_map_prodMk_eq_add joint (fun t => t.2.2) (fun t => t.2.1)
    (fun t => t.1)
  have hswap := PMF.mutualInfo_map_swap_left joint (fun t => t.2.1) (fun t => t.2.2)
    (fun t => t.1)
  have hXY : PMF.mutualInfo (joint.map fun t => (t.2.1, t.1)) =
      PMF.mutualInfo (joint.map fun t => (t.1, t.2.1)) := by
    simpa [PMF.map_comp, Function.comp_def] using
      mutualInfo_swap (joint.map fun t => (t.1, t.2.1))
  have hXZ : PMF.mutualInfo (joint.map fun t => (t.2.2, t.1)) =
      PMF.mutualInfo (joint.map fun t => (t.1, t.2.2)) := by
    simpa [PMF.map_comp, Function.comp_def] using
      mutualInfo_swap (joint.map fun t => (t.1, t.2.2))
  have hcm1 : PMF.condMutualInfo (joint.map fun t => (t.2.1, t.2.2, t.1)) = 0 := by
    have hsw : PMF.condMutualInfo (joint.map fun t => (t.2.1, t.2.2, t.1)) =
        PMF.condMutualInfo (joint.map fun t => (t.2.1, t.1, t.2.2)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
      have e : PMF.entropy (joint.map fun t => (t.2.1, t.2.2, t.1)) =
          PMF.entropy (joint.map fun t => (t.2.1, t.1, t.2.2)) :=
        PMF.entropy_map_eq_of_comp joint (e := Prod.map id Prod.swap)
          (Function.injective_id.prodMap Prod.swap_injective) (fun _ _ => rfl)
      linarith
    rw [hsw]
    exact h
  have hcm2 : 0 ≤ PMF.condMutualInfo (joint.map fun t => (t.2.2, t.2.1, t.1)) :=
    PMF.condMutualInfo_nonneg _
  rw [hXY, hcm1, add_zero] at h1
  rw [hXZ] at h2
  linarith

/-- Generalized Fano / Hamming-distance entropy bound: if a distribution `W` on `{0, 1}^k` has
expected Hamming distance at most `ε * k` from a reference string `v` with `0 ≤ ε ≤ 1 / 2`, then
`H(W) ≤ k * H_2(ε)`. -/
theorem generalized_fano {k : ℕ} (W : PMF (BitString k)) (v : BitString k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hdist : ∑ w : BitString k, (W w).toReal * (hammingDist w v : ℝ) ≤ ε * k) :
    PMF.entropy W ≤ k * binaryEntropy ε := by
  by_cases hk : k = 0
  · subst hk
    have hsub : W.support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
    simp [PMF.entropy_eq_zero_of_subsingleton_support W hsub]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let p (i : Fin k) : ℝ := ((W.map fun w => decide (w i ≠ v i)) true).toReal
  have hp_mem (i : Fin k) : p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩
  have hcoord (i : Fin k) : PMF.entropy (W.map fun w => w i) = binaryEntropy (p i) := by
    let e : Bool ≃ Bool :=
      { toFun := fun b => decide (b ≠ v i)
        invFun := fun b => xor b (v i)
        left_inv := fun b => by cases b <;> cases v i <;> rfl
        right_inv := fun b => by cases b <;> cases v i <;> rfl }
    have hmap : (W.map fun w => w i).map e = W.map fun w => decide (w i ≠ v i) := by
      rw [PMF.map_comp]; rfl
    have heq : PMF.entropy (W.map fun w => w i) =
        PMF.entropy (W.map fun w => decide (w i ≠ v i)) := by
      rw [← hmap, PMF.entropy_map_of_injective _ e.injective]
    rw [heq, entropy_bool_eq_binaryEntropy]
  have hsum_p : ∑ i : Fin k, p i = ∑ w : BitString k, (W w).toReal * (hammingDist w v : ℝ) := by
    have hp_eq (i : Fin k) :
        p i = ∑ w : BitString k, (W w).toReal * (if w i ≠ v i then (1 : ℝ) else 0) := by
      dsimp only [p]
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun w _ => by split_ifs <;> simp [PMF.apply_ne_top W w]]
      refine sum_congr rfl fun w _ => ?_
      by_cases hne : w i ≠ v i <;> simp [hne]
    simp_rw [hp_eq]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [hammingDist, Finset.sum_boole]
  have hjensen := concaveOn_binaryEntropy.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin k => (k : ℝ)⁻¹) (p := p)
    (fun _ _ => by positivity) (by simp [hkpos.ne']) (fun i _ => hp_mem i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have havg_nonneg : 0 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, p i :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hp_mem i).1)
  have havg_le : (k : ℝ)⁻¹ * ∑ i : Fin k, p i ≤ ε := by
    rw [hsum_p, inv_mul_le_iff₀ hkpos, mul_comm]
    exact hdist
  have hmono : binaryEntropy ((k : ℝ)⁻¹ * ∑ i : Fin k, p i) ≤ binaryEntropy ε :=
    monotoneOn_binaryEntropy_Icc_half ⟨havg_nonneg, havg_le.trans hεhalf⟩ ⟨hε0, hεhalf⟩ havg_le
  have hsub := entropy_subadditivity W
  simp_rw [hcoord] at hsub
  have hmul : ∑ i : Fin k, binaryEntropy (p i) ≤ k * binaryEntropy ε := by
    have h1 := hjensen.trans hmono
    rwa [inv_mul_le_iff₀ hkpos] at h1
  exact hsub.trans hmul

end CslibFrontier.Probability

end
