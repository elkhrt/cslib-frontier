/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Tribes
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Forster
public import CslibFrontier.Computability.Communication.PaturiSimon
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Threshold Degree, Sign-Rank, Discrepancy, and Forster's Spectral Lower Bound

This module develops the mathematical theory connecting polynomial threshold functions,
threshold degree, sign-rank of `{±1}`-matrices, combinatorial discrepancy under product and
general distributions, Forster's spectral lower bound, and resulting lower bounds for
communication protocols and constant-depth circuits with a real-weighted threshold top gate.

## Main definitions

* `Cslib.BitString.thresholdDegree`: the threshold degree `deg_±(f)` of a Boolean function, the
  least degree of a nowhere-vanishing real polynomial sign-representing `f`.
* `Cslib.BitString.blockWeightLayer`, `Cslib.BitString.blockLayerAverage`: multi-block Hamming
  weight layers and layer averages on partitioned Boolean cubes.
* `Cslib.Communication.IsSignMatrix`, `Cslib.Communication.matrixSignRank`: `{±1}`-matrices and
  their real sign-rank `rank_±(M)`.
* `Cslib.Communication.prodPMF`, `Cslib.Communication.weightedSignMatrix`,
  `Cslib.Communication.weightedGeneralSignMatrix`: product distributions and weighted sign
  matrices for spectral discrepancy bounds.
* `Cslib.Circuits.Boolean.AndOrGate`: unbounded fan-in conjunctions and disjunctions of literals
  over a two-party input partition.
* `Cslib.Circuits.Boolean.ThrCircuit`, `Cslib.Circuits.Boolean.ThrAC0`: circuits with an
  arbitrary-real-weight linear threshold top gate, and the class `THR ∘ AC⁰`.

## Main results

* `Cslib.BitString.isPTF_iff_exists_mvPolynomial`: equivalence of `IsPTF` with multivariate
  real polynomials of bounded total degree.
* `Cslib.BitString.lt_thresholdDegree_iff_exists_orthogonal_pmf`: linear-programming duality
  characterization of threshold degree via distributions orthogonal to all low-degree functions.
* `Cslib.BitString.thresholdDegree_parityOn`, `Cslib.BitString.thresholdDegree_parity`,
  `Cslib.BitString.thresholdDegree_dotProduct`: exact threshold degrees of parity and inner
  product.
* `Cslib.BitString.exists_natDegree_le_eval_eq_blockLayerAverage`,
  `Cslib.BitString.thresholdDegree_tribes_eq`: multi-block symmetrization along polynomial weight
  trajectories and the exact threshold degree `m` of `Tribes_{w,m}` for `(2m - 1)² ≤ w`.
* `Cslib.Communication.sqrt_card_mul_card_div_opNorm_le_matrixSignRank`,
  `Cslib.Communication.opNorm_of_isHadamard`,
  `Cslib.Communication.sqrt_card_le_matrixSignRank_of_isHadamard`,
  `Cslib.Communication.sqrt_two_pow_le_matrixSignRank_dotProduct`: Forster's spectral sign-rank
  lower bound `rank_±(M) ≥ √(N₁ N₂) / ‖M‖_op` for `{±1}`-matrices, exact spectral norm `√N` for
  Hadamard matrices, and exponential sign-rank lower bounds for Hadamard and inner-product
  matrices.
* `Cslib.Communication.signRank_le_card_le_thresholdDegree`,
  `Cslib.Communication.sqrt_card_div_opNorm_le_card_le_thresholdDegree`: sign-rank upper bounds
  from threshold degree and spectral lower bounds on threshold degree.
* `Cslib.Communication.discrepancy_prodPMF_le_opNorm_weightedSignMatrix`,
  `Cslib.Communication.discrepancy_prodPMF_le_sqrt_mul_opNorm`,
  `Cslib.Communication.discrepancy_le_opNorm_weightedGeneralSignMatrix_mul_sqrt_card`: spectral
  discrepancy bounds under product and general distributions.
* `Cslib.Communication.PrivateCoin.sqrt_card_mul_card_div_opNorm_le_two_pow_depth`,
  `Cslib.Communication.PrivateCoin.uppComplexityFun_le_log_card_le_thresholdDegree_add_two`,
  `Cslib.Communication.PublicCoin.two_mul_le_two_pow_mul_opNorm_weightedSignMatrix`: unbounded-error
  and bounded-error communication bounds from spectral norms, product discrepancy, and threshold
  degree.
* `Cslib.Circuits.Boolean.signRank_le_one_add_sum_rank_of_ltf`,
  `Cslib.Circuits.Boolean.two_pow_le_add_one_sq_of_ltf_andOr_dotProduct`: sign-rank and Forster
  exponential lower bounds for unbounded-weight `THR ∘ {AND, OR}` and `THR` over low-rank
  subfunctions.
* `Cslib.Circuits.Boolean.margin_le_weighted_discrepancy_of_protocols`,
  `Cslib.Circuits.Boolean.one_le_mul_discrepancy_of_threshold_protocols`: discriminator-discrepancy
  lower bounds under arbitrary distributions for weighted and unweighted threshold gates over
  communication protocols.
* `Cslib.Circuits.Boolean.AC0_ssubset_ThrAC0`,
  `Cslib.Circuits.Boolean.exists_partialAssignment_thresholdDegree_lt_of_thrAC0`,
  `Cslib.Circuits.Boolean.two_pow_le_size_of_thrAC0_parity`,
  `Cslib.Circuits.Boolean.parity_notMem_ThrAC0`,
  `Cslib.Circuits.Boolean.not_TC0_subset_ThrAC0`,
  `Cslib.Circuits.Boolean.two_pow_le_size_add_one_of_thrAC0_dotProduct`,
  `Cslib.Circuits.Boolean.dotProductLang_notMem_ThrAC0`: strict separation `AC⁰ ⊊ THR ∘ AC⁰`,
  random-restriction collapse of `THR ∘ AC⁰` to low threshold degree, and exponential lower bounds
  for `THR ∘ AC⁰` circuits computing parity and inner product.
-/

public section

open Finset Matrix Polynomial
open scoped BigOperators

/-! ### : Threshold degree, polynomial sign-representations, and LP duality -/

namespace Cslib.BitString

section ThresholdDegreeAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Being a polynomial threshold function of degree at most `k` is equivalent to being
sign-represented by a function in `lowDegree ℝ ι k`. -/
theorem isPTF_iff_exists_mem_lowDegree {k : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF k f ↔ ∃ p ∈ lowDegree ℝ ι k, ∀ x, 0 < signVal (f x) * p x := by
  rw [isPTF_iff]
  exact exists_congr fun p => and_congr_left fun _ => mem_lowDegree_iff_fourierCoeff_eq_zero.symm

omit [Fintype ι] [DecidableEq ι] in
private theorem aeval_bitVal_eq_eval_bitPoint (p : MvPolynomial ι ℝ) (x : ι → Bool) :
    (MvPolynomial.aeval fun i (y : ι → Bool) => bitVal ℝ (y i)) p x =
      MvPolynomial.eval (bitPoint x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih, bitPoint]

/-- Being a polynomial threshold function of degree at most `k` is equivalent to being
sign-represented by a multivariate real polynomial of total degree at most `k`. -/
theorem isPTF_iff_exists_mvPolynomial {k : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF k f ↔ ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x : ι → Bool, 0 < signVal (f x) * MvPolynomial.eval (bitPoint x) p := by
  rw [isPTF_iff_exists_mem_lowDegree, lowDegree_eq_map_restrictTotalDegree]
  constructor
  · rintro ⟨g, ⟨p, hp, rfl⟩, hpos⟩
    refine ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp, fun x => ?_⟩
    rw [← aeval_bitVal_eq_eval_bitPoint p x]
    exact hpos x
  · rintro ⟨p, hp, hpos⟩
    refine ⟨(MvPolynomial.aeval fun i (y : ι → Bool) => bitVal ℝ (y i)).toLinearMap p,
      ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hp, rfl⟩, fun x => ?_⟩
    change 0 < signVal (f x) * (MvPolynomial.aeval fun i (y : ι → Bool) => bitVal ℝ (y i)) p x
    rw [aeval_bitVal_eq_eval_bitPoint p x]
    exact hpos x

/-- The *threshold degree* `deg_±(f)` of a Boolean function `f : (ι → Bool) → Bool`: the least
natural number `k` such that `f` is sign-represented by a nowhere-vanishing real polynomial of
degree at most `k`. -/
noncomputable def thresholdDegree (f : (ι → Bool) → Bool) : ℕ :=
  sInf {k : ℕ | IsPTF k f}

/-- Every Boolean function is a PTF of degree at most its threshold degree. -/
theorem isPTF_thresholdDegree (f : (ι → Bool) → Bool) : IsPTF (thresholdDegree f) f :=
  Nat.sInf_mem (s := {k : ℕ | IsPTF k f}) ⟨Fintype.card ι, isPTF_card f⟩

/-- `thresholdDegree f ≤ k` if and only if `f` is a PTF of degree at most `k`. -/
theorem thresholdDegree_le_iff {k : ℕ} {f : (ι → Bool) → Bool} :
    thresholdDegree f ≤ k ↔ IsPTF k f :=
  ⟨fun h => (isPTF_thresholdDegree f).mono h, fun h => Nat.sInf_le h⟩

/-- `k ≤ thresholdDegree f` if and only if every PTF representation of `f` has degree at least
`k`. -/
theorem le_thresholdDegree_iff {k : ℕ} {f : (ι → Bool) → Bool} :
    k ≤ thresholdDegree f ↔ ∀ d, IsPTF d f → k ≤ d :=
  ⟨fun hk _ hd => hk.trans (thresholdDegree_le_iff.2 hd),
    fun h => h (thresholdDegree f) (isPTF_thresholdDegree f)⟩

/-- `d < thresholdDegree f` if and only if `f` is not a PTF of degree at most `d`. -/
theorem lt_thresholdDegree_iff {d : ℕ} {f : (ι → Bool) → Bool} :
    d < thresholdDegree f ↔ ¬ IsPTF d f := by
  rw [← not_le, thresholdDegree_le_iff]

/-- The threshold degree is at most the number of variables. -/
theorem thresholdDegree_le_card (f : (ι → Bool) → Bool) :
    thresholdDegree f ≤ Fintype.card ι :=
  thresholdDegree_le_iff.2 (isPTF_card f)

/-- Negating a Boolean function preserves its threshold degree. -/
@[simp] theorem thresholdDegree_not (f : (ι → Bool) → Bool) :
    thresholdDegree (fun x => !f x) = thresholdDegree f := by
  refine le_antisymm ?_ ?_
  · exact thresholdDegree_le_iff.2 (isPTF_thresholdDegree f).not
  · have h := (isPTF_thresholdDegree (fun x => !f x)).not
    simpa only [Bool.not_not] using thresholdDegree_le_iff.2 h

/-- The threshold degree is at most the exact real polynomial degree. -/
theorem thresholdDegree_le_totalDegree (f : (ι → Bool) → Bool) :
    thresholdDegree f ≤ totalDegree (fun x => signVal (f x)) := by
  refine thresholdDegree_le_iff.2 (isPTF_iff_exists_mem_lowDegree.2 ?_)
  exact ⟨fun x => signVal (f x), mem_lowDegree_totalDegree _, fun x => by
    rw [signVal_mul_self]; exact one_pos⟩

/-- A Boolean function has threshold degree `0` if and only if it is constant. -/
theorem thresholdDegree_eq_zero_iff {f : (ι → Bool) → Bool} :
    thresholdDegree f = 0 ↔ ∃ c : Bool, ∀ x, f x = c := by
  rw [← Nat.le_zero, thresholdDegree_le_iff, isPTF_iff_exists_mem_lowDegree]
  constructor
  · rintro ⟨p, hp, hpos⟩
    have hconst : ∀ x y, p x = p y := by
      have h0 : ∀ S : Finset ι, 0 < #S → fourierCoeff p S = 0 :=
        mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp
      intro x y
      rw [← sum_fourierCoeff_mul_chi p x, ← sum_fourierCoeff_mul_chi p y]
      refine sum_congr rfl fun S _ => ?_
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp
      · rw [h0 S (card_pos.2 hS), zero_mul, zero_mul]
    refine ⟨f (fun _ => false), fun x => ?_⟩
    by_contra hne
    have h1 := hpos x
    have h2 := hpos (fun _ => false)
    rw [hconst x (fun _ => false)] at h1
    cases hfx : f x <;> cases hf0 : f (fun _ => false) <;>
      simp_all [signVal] <;> linarith
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => signVal c, const_mem_lowDegree 0 (signVal c), fun x => ?_⟩
    rw [hc x, signVal_mul_self]
    exact one_pos

/-- Every unweighted threshold function has threshold degree at most `1`. -/
theorem thresholdDegree_threshold_le_one (n j : ℕ) : thresholdDegree (threshold n j) ≤ 1 :=
  thresholdDegree_le_iff.2 (isPTF_one_threshold n j)

/-- Every literal has threshold degree at most `1`. -/
theorem thresholdDegree_xor_le_one (b : Bool) (i : ι) :
    thresholdDegree (fun x : ι → Bool => b ^^ x i) ≤ 1 :=
  thresholdDegree_le_iff.2 (isPTF_one_xor b i)

/-- Precomposing with a map whose coordinates each have degree at most `1` preserves `IsPTF`. -/
theorem IsPTF.comp_of_degree_one {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    {f : (ι → Bool) → Bool} (hf : IsPTF k f) {φ : (κ → Bool) → ι → Bool}
    (hφ : ∀ i, (fun y => bitVal ℝ (φ y i)) ∈ lowDegree ℝ κ 1) :
    IsPTF k (fun y => f (φ y)) := by
  obtain ⟨p, hp, hpos⟩ := isPTF_iff_exists_mem_lowDegree.1 hf
  exact isPTF_iff_exists_mem_lowDegree.2
    ⟨fun y => p (φ y), comp_mem_lowDegree hφ hp, fun y => hpos (φ y)⟩

/-- Applying a partial assignment preserves `IsPTF k`. -/
theorem IsPTF.comp_fill {k : ℕ} {f : (ι → Bool) → Bool} (hf : IsPTF k f)
    (ρ : PartialAssignment ι) : IsPTF k (fun x => f (ρ.fill x)) := by
  refine hf.comp_of_degree_one fun i => ?_
  cases hρ : ρ i with
  | none =>
    simpa only [PartialAssignment.fill_of_eq_none hρ] using bitVal_mem_lowDegree (R := ℝ) i
  | some b =>
    simpa only [PartialAssignment.fill_of_eq_some hρ] using const_mem_lowDegree 1 (bitVal ℝ b)

/-- Applying a partial assignment does not increase threshold degree. -/
theorem thresholdDegree_comp_fill_le (f : (ι → Bool) → Bool) (ρ : PartialAssignment ι) :
    thresholdDegree (fun x => f (ρ.fill x)) ≤ thresholdDegree f :=
  thresholdDegree_le_iff.2 ((isPTF_thresholdDegree f).comp_fill ρ)

/-- Negating and identifying variables does not increase threshold degree. -/
theorem thresholdDegree_comp_add_comp_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : (ι → Bool) → Bool) (z : ι → Bool) (π : ι → κ) :
    thresholdDegree (fun w : κ → Bool => f (z + fun i => w (π i))) ≤ thresholdDegree f :=
  thresholdDegree_le_iff.2 ((isPTF_thresholdDegree f).comp_add_comp z π)

/-! #### LP duality for threshold degree -/

/-- **Linear-programming duality for threshold degree**: `d < thresholdDegree f` if and only if
there exists a probability distribution `μ` on the Boolean cube under which `signVal ∘ f` is
orthogonal to every real function of degree at most `d`. -/
theorem lt_thresholdDegree_iff_exists_orthogonal_pmf {d : ℕ} {f : (ι → Bool) → Bool} :
    d < thresholdDegree f ↔
      ∃ μ : PMF (ι → Bool),
        ∀ g ∈ lowDegree ℝ ι d, ∑ x, (μ x).toReal * signVal (f x) * g x = 0 := by
  rw [lt_thresholdDegree_iff, isPTF_iff_exists_mem_lowDegree]
  constructor
  · intro hno
    let I := {S : Finset ι // #S ≤ d}
    let A : Matrix (ι → Bool) I ℝ := Matrix.of fun x S => -(signVal (f x) * chi ℝ S.1 x)
    let b : (ι → Bool) → ℝ := fun _ => -1
    have hinfeas : ¬ ∃ c : I → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      refine hno ⟨fun x => ∑ S : I, c S * chi ℝ S.1 x, ?_, fun x => ?_⟩
      · have heq : (fun x => ∑ S : I, c S * chi ℝ S.1 x) =
            ∑ S : I, c S • chi ℝ S.1 := funext fun x => by simp [Finset.sum_apply]
        rw [heq]
        exact Submodule.sum_mem _ fun S _ =>
          Submodule.smul_mem _ _ (lowDegree_mono S.2 (chi_mem_lowDegree S.1))
      · have hcx := hc x
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply] at hcx
        have hsum : ∑ S : I, -(signVal (f x) * chi ℝ S.1 x) * c S =
            -(signVal (f x) * ∑ S : I, c S * chi ℝ S.1 x) := by
          rw [mul_sum, ← sum_neg_distrib]
          exact sum_congr rfl fun S _ => by ring
        rw [hsum] at hcx
        linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
    set Z : ℝ := ∑ x, y x with hZ_def
    have hZpos : 0 < Z := by
      have hb : y ⬝ᵥ b = -Z := by
        simp only [dotProduct, b, mul_neg, mul_one, sum_neg_distrib, hZ_def]
      linarith
    have hy_div_nn (x : ι → Bool) : 0 ≤ y x / Z := div_nonneg (hy0 x) hZpos.le
    let μ : PMF (ι → Bool) := PMF.ofFintype (fun x => ENNReal.ofReal (y x / Z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hy_div_nn x), ← sum_div,
        div_self hZpos.ne', ENNReal.ofReal_one])
    have hμ_toReal (x : ι → Bool) : (μ x).toReal = y x / Z := by
      simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hy_div_nn x)]
    refine ⟨μ, fun g hg => ?_⟩
    have hχ : ∀ S : Finset ι, #S ≤ d →
        ∑ x, (μ x).toReal * signVal (f x) * chi ℝ S x = 0 := by
      intro S hS
      have hrow := congrFun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hrow
      have h0 : ∑ x, y x * signVal (f x) * chi ℝ S x = 0 := by
        have hneg : ∑ x, y x * -(signVal (f x) * chi ℝ S x) =
            -(∑ x, y x * signVal (f x) * chi ℝ S x) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun x _ => by ring
        linarith
      calc ∑ x, (μ x).toReal * signVal (f x) * chi ℝ S x
          = (∑ x, y x * signVal (f x) * chi ℝ S x) / Z := by
            rw [sum_div]
            exact sum_congr rfl fun x _ => by rw [hμ_toReal x]; ring
        _ = 0 := by rw [h0, zero_div]
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [lowDegree_eq_signSpan] at hg
    induction hg using Submodule.span_induction with
    | mem g' hg' =>
      obtain ⟨S, hS, rfl⟩ := hg'
      exact hχ S hS
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
    | smul r g' _ ih =>
      have heq : ∑ x, (μ x).toReal * signVal (f x) * (r • g') x =
          r * ∑ x, (μ x).toReal * signVal (f x) * g' x := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, ih, mul_zero]
  · rintro ⟨μ, hμ⟩ ⟨p, hp, hpos⟩
    have hzero := hμ p hp
    have hsum1 : ∑ x, (μ x).toReal = 1 := Probability.PMF.sum_toReal μ
    have hex : ∃ x₀ : ι → Bool, 0 < (μ x₀).toReal := by
      by_contra hall
      push Not at hall
      have hle : ∑ x, (μ x).toReal ≤ 0 := sum_nonpos fun x _ => hall x
      linarith
    obtain ⟨x₀, hx₀⟩ := hex
    have hgt : 0 < ∑ x, (μ x).toReal * signVal (f x) * p x :=
      sum_pos' (fun x _ => by
        rw [mul_assoc]
        exact mul_nonneg ENNReal.toReal_nonneg (hpos x).le)
        ⟨x₀, mem_univ x₀, by rw [mul_assoc]; exact mul_pos hx₀ (hpos x₀)⟩
    linarith

/-- Lower-bound criterion from LP duality: any distribution `μ` making `signVal ∘ f` orthogonal
to all characters of size at most `d` forces `d + 1 ≤ thresholdDegree f`. -/
theorem succ_le_thresholdDegree_of_orthogonal_pmf {d : ℕ} {f : (ι → Bool) → Bool}
    (μ : PMF (ι → Bool))
    (hμ : ∀ S : Finset ι, #S ≤ d → ∑ x, (μ x).toReal * signVal (f x) * chi ℝ S x = 0) :
    d + 1 ≤ thresholdDegree f := by
  refine Nat.succ_le_of_lt (lt_thresholdDegree_iff_exists_orthogonal_pmf.2 ⟨μ, fun g hg => ?_⟩)
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [lowDegree_eq_signSpan] at hg
  induction hg using Submodule.span_induction with
  | mem g' hg' =>
    obtain ⟨S, hS, rfl⟩ := hg'
    exact hμ S hS
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
  | smul r g' _ ih =>
    have heq : ∑ x, (μ x).toReal * signVal (f x) * (r • g') x =
        r * ∑ x, (μ x).toReal * signVal (f x) * g' x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, ih, mul_zero]

/-! #### Exact threshold degree of parity and inner product -/

/-- **Threshold degree of parity on a subset**: `parityOn S` has threshold degree exactly `#S`. -/
theorem thresholdDegree_parityOn (S : Finset ι) : thresholdDegree (parityOn S) = #S := by
  refine le_antisymm ?_ ?_
  · refine thresholdDegree_le_iff.2 (isPTF_iff_exists_mem_lowDegree.2 ⟨chi ℝ S,
      chi_mem_lowDegree S, fun x => ?_⟩)
    rw [← chi_eq_signVal_parityOn, mul_self_pos]
    exact fun h => by
      have := chi_mul_chi (R := ℝ) S S x
      rw [symmDiff_self, Finset.bot_eq_empty, chi_empty, h, mul_zero] at this
      exact one_ne_zero this.symm
  · rcases Nat.eq_zero_or_pos #S with h0 | hpos
    · omega
    · have hlt : #S - 1 + 1 ≤ thresholdDegree (parityOn S) := by
        refine succ_le_thresholdDegree_of_orthogonal_pmf
          (Probability.PMF.uniformOfFintype (ι → Bool)) fun T hT => ?_
        have hne : S ≠ T := fun h => by subst h; omega
        have hsum : ∑ x : ι → Bool, signVal (parityOn S x) * chi ℝ T x = 0 := by
          have hexp : 𝔼 x : ι → Bool, chi ℝ S x * chi ℝ T x = 0 := by
            rw [expect_chi_mul_chi, ite_eq_right_iff.2 fun h => absurd h hne]
          simp only [expect_eq_sum_div_card, card_univ] at hexp
          have hcard : ((Fintype.card (ι → Bool) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 Fintype.card_ne_zero
          rw [div_eq_zero_iff] at hexp
          simpa only [← chi_eq_signVal_parityOn] using hexp.resolve_right hcard
        simp only [Probability.PMF.uniformOfFintype_apply, mul_assoc, ← mul_sum, hsum, mul_zero]
      omega

/-- **Threshold degree of parity**: `parity n` has threshold degree exactly `n`. -/
theorem thresholdDegree_parity (n : ℕ) : thresholdDegree (parity n) = n := by
  simpa [parity] using thresholdDegree_parityOn (univ : Finset (Fin n))

/-- Restricting `parity n` by a partial assignment `ρ` yields a function of threshold degree
equal to `#ρ.free`. -/
theorem thresholdDegree_parity_fill {n : ℕ} (ρ : PartialAssignment (Fin n)) :
    thresholdDegree (fun x => parity n (ρ.fill x)) = #ρ.free := by
  set c : Bool := parityOn ρ.support (ρ.fill fun _ => false)
  have hfun : (fun x => parity n (ρ.fill x)) = fun x => c ^^ parityOn ρ.free x := by
    funext x
    have hdisj : Disjoint ρ.free ρ.support := by
      rw [disjoint_left]
      intro i hi hs
      have h1 : ρ i = none := PartialAssignment.mem_free.1 hi
      have h2 : (ρ i).isSome = true := PartialAssignment.mem_support.1 hs
      simp [h1] at h2
    have hunion : ρ.free ∪ ρ.support = univ := by
      ext i
      simp only [mem_union, PartialAssignment.mem_free, PartialAssignment.mem_support, mem_univ,
        iff_true]
      cases ρ i <;> simp
    have hpar : parity n (ρ.fill x) =
        (parityOn ρ.free (ρ.fill x) ^^ parityOn ρ.support (ρ.fill x)) := by
      rw [parity, ← hunion, parityOn_union hdisj]
    have hfree : parityOn ρ.free (ρ.fill x) = parityOn ρ.free x :=
      parityOn_congr fun i hi =>
        PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 hi) x
    have hsupp : parityOn ρ.support (ρ.fill x) = c := by
      refine parityOn_congr fun i hi => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (PartialAssignment.mem_support.1 hi)
      rw [PartialAssignment.fill_of_eq_some hb, PartialAssignment.fill_of_eq_some hb]
    rw [hpar, hfree, hsupp, Bool.xor_comm]
  rw [hfun]
  cases c
  · simpa using thresholdDegree_parityOn ρ.free
  · simpa [Bool.true_xor] using (thresholdDegree_not (parityOn ρ.free)).trans
      (thresholdDegree_parityOn ρ.free)

/-- **Exact threshold degree of the inner product**: `fstBits z ⬝ᵥ sndBits z` on `2n` bits has
threshold degree exactly `n`. -/
theorem thresholdDegree_dotProduct (n : ℕ) :
    thresholdDegree (fun z : BitString (n + n) => fstBits z ⬝ᵥ sndBits z) = n := by
  refine le_antisymm ?_ ?_
  · refine thresholdDegree_le_iff.2 (isPTF_iff_exists_mem_lowDegree.2 ?_)
    refine ⟨fun z => ∏ i : Fin n,
        ((3 / 2 : ℝ) - bitVal ℝ (fstBits z i) - bitVal ℝ (sndBits z i)), ?_, fun z => ?_⟩
    · have hprod : (fun z : BitString (n + n) => ∏ i : Fin n,
          ((3 / 2 : ℝ) - bitVal ℝ (fstBits z i) - bitVal ℝ (sndBits z i))) =
          ∏ i : Fin n, fun z : BitString (n + n) =>
            (3 / 2 : ℝ) - bitVal ℝ (fstBits z i) - bitVal ℝ (sndBits z i) :=
        funext fun z => by simp [Finset.prod_apply]
      rw [hprod]
      have hfac (i : Fin n) :
          (fun z : BitString (n + n) =>
            (3 / 2 : ℝ) - bitVal ℝ (fstBits z i) - bitVal ℝ (sndBits z i)) ∈
          lowDegree ℝ (Fin (n + n)) 1 := by
        have h1 : (fun z : BitString (n + n) => bitVal ℝ (fstBits z i)) ∈
            lowDegree ℝ (Fin (n + n)) 1 := bitVal_mem_lowDegree (Fin.castAdd n i)
        have h2 : (fun z : BitString (n + n) => bitVal ℝ (sndBits z i)) ∈
            lowDegree ℝ (Fin (n + n)) 1 := bitVal_mem_lowDegree (Fin.natAdd n i)
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (const_mem_lowDegree 1 (3 / 2 : ℝ)) h1) h2
      simpa using prod_mem_lowDegree (univ : Finset (Fin n)) (a := 1) (fun i _ => hfac i)
    · rw [dotProduct, signVal_sum, ← prod_mul_distrib]
      refine prod_pos fun i _ => ?_
      cases fstBits z i <;> cases sndBits z i <;> norm_num [Bool.mul_eq_and]
  · have hpar : (fun x : BitString n =>
        fstBits (Fin.append x (fun _ : Fin n => true)) ⬝ᵥ
          sndBits (Fin.append x (fun _ : Fin n => true))) =
        parity n := by
      funext x
      rw [fstBits_append, sndBits_append, dotProduct, parity, parityOn_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [Bool.mul_eq_and]
    have hle : thresholdDegree (parity n) ≤
        thresholdDegree (fun z : BitString (n + n) => fstBits z ⬝ᵥ sndBits z) := by
      rw [← hpar]
      refine thresholdDegree_le_iff.2 ((isPTF_thresholdDegree _).comp_of_degree_one fun i => ?_)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using bitVal_mem_lowDegree (R := ℝ) j
      · simpa only [Fin.append_right] using const_mem_lowDegree 1 (bitVal ℝ true)
    rwa [thresholdDegree_parity] at hle

/-! #### Multi-block symmetrization and exact threshold degree of Tribes -/

/-- The inputs in `BitString (m * w)` whose `j`-th block has Hamming weight `k j` for every
block `j : Fin m`. -/
def blockWeightLayer (m w : ℕ) (k : Fin m → ℕ) : Finset (BitString (m * w)) :=
  univ.filter fun x => ∀ j : Fin m, weight (block x j) = k j

/-- The average of `f : BitString (m * w) → ℝ` over the multi-block weight layer `k`. -/
noncomputable def blockLayerAverage {m w : ℕ} (f : BitString (m * w) → ℝ)
    (k : Fin m → ℕ) : ℝ :=
  𝔼 x ∈ blockWeightLayer m w k, f x

/-- The block weight layer `blockWeightLayer m w k` is nonempty whenever `k j ≤ w` for every `j`. -/
theorem blockWeightLayer_nonempty {m w : ℕ} {k : Fin m → ℕ} (hk : ∀ j, k j ≤ w) :
    (blockWeightLayer m w k).Nonempty := by
  have hsingle (j : Fin m) : ∃ y : BitString w, weight y = k j := by
    have hpos : 0 < #{y : BitString w | weight y = k j} := by
      rw [card_filter_weight_eq, Fintype.card_fin]
      exact Nat.choose_pos (hk j)
    obtain ⟨y, hy⟩ := card_pos.1 hpos
    exact ⟨y, (mem_filter.1 hy).2⟩
  choose y hy using hsingle
  refine ⟨blocksEquiv.symm y, mem_filter.2 ⟨mem_univ _, fun j => ?_⟩⟩
  rw [block_blocksEquiv_symm, hy j]

/-- The average of a monomial over a multi-block weight layer factors as the product of the
single-block layer averages. -/
private theorem blockLayerAverage_monomial {m w : ℕ} (S : Finset (Fin (m * w)))
    (k : Fin m → ℕ) :
    blockLayerAverage (monomial ℝ S) k =
      ∏ j : Fin m, layerAverage (monomial ℝ (univ.filter fun i : Fin w =>
        finProdFinEquiv (j, i) ∈ S)) (k j) := by
  let SPart (j : Fin m) : Finset (Fin w) :=
    univ.filter fun i : Fin w => finProdFinEquiv (j, i) ∈ S
  let L (j : Fin m) : Finset (BitString w) := univ.filter fun y => weight y = k j
  have hmon (x : BitString (m * w)) :
      monomial ℝ S x = ∏ j : Fin m, monomial ℝ (SPart j) (block x j) := by
    have hS : S = univ.filter (· ∈ S) := by ext; simp
    simp only [monomial]
    conv_lhs => rw [hS]
    rw [prod_filter, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    simp only [SPart, block_apply, prod_filter]
  have hbij : blockWeightLayer m w k =
      (Fintype.piFinset L).map blocksEquiv.symm.toEmbedding := by
    ext x
    simp only [blockWeightLayer, L, mem_filter, mem_univ, true_and, mem_map,
      Fintype.mem_piFinset, Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨block x, fun j => hx j, blocksEquiv_symm_block x⟩
    · rintro ⟨z, hz, rfl⟩ j
      simpa only [block_blocksEquiv_symm] using hz j
  have hsum : ∑ x ∈ blockWeightLayer m w k, monomial ℝ S x =
      ∏ j : Fin m, ∑ y ∈ L j, monomial ℝ (SPart j) y := by
    rw [hbij, sum_map]
    simp only [Equiv.toEmbedding_apply]
    have hrew : ∑ z ∈ Fintype.piFinset L, monomial ℝ S (blocksEquiv.symm z) =
        ∑ z ∈ Fintype.piFinset L, ∏ j : Fin m, monomial ℝ (SPart j) (z j) := by
      refine sum_congr rfl fun z _ => ?_
      rw [hmon, block_blocksEquiv_symm]
    rw [hrew]
    let ePi : {z // z ∈ Fintype.piFinset L} ≃ (∀ j : Fin m, L j) :=
      { toFun := fun z j => ⟨z.1 j, (Fintype.mem_piFinset.1 z.2) j⟩
        invFun := fun z => ⟨fun j => (z j).1, Fintype.mem_piFinset.2 fun j => (z j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← sum_coe_sort (Fintype.piFinset L), Fintype.sum_equiv ePi
      (fun z => ∏ j : Fin m, monomial ℝ (SPart j) (z.1 j))
      (fun z => ∏ j : Fin m, monomial ℝ (SPart j) (z j).1) (fun _ => rfl),
      ← Fintype.prod_sum (fun j (y : L j) => monomial ℝ (SPart j) y.1)]
    exact prod_congr rfl fun j _ => sum_coe_sort (L j) _
  have hcard : (#(blockWeightLayer m w k) : ℝ) = ∏ j : Fin m, (#(L j) : ℝ) := by
    rw [hbij, card_map, Fintype.card_piFinset, Nat.cast_prod]
  rw [blockLayerAverage, expect_eq_sum_div_card, hsum, hcard, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [layerAverage, expect_eq_sum_div_card]

/-- **Multi-block symmetrization along polynomial weight curves**: if `f : BitString (m * w) → ℝ`
has degree at most `d`, and `P : Fin m → ℝ[X]` is a family of univariate polynomials each of
degree at most `r`, then there exists a univariate polynomial `q : ℝ[X]` of degree at most `r * d`
that matches `blockLayerAverage f k` at every real `t` where `P j` evaluates to `k j ≤ w`. -/
theorem exists_natDegree_le_eval_eq_blockLayerAverage {m w d r : ℕ}
    {f : BitString (m * w) → ℝ} (hf : f ∈ lowDegree ℝ (Fin (m * w)) d)
    (P : Fin m → ℝ[X]) (hP : ∀ j, (P j).natDegree ≤ r) :
    ∃ q : ℝ[X], q.natDegree ≤ r * d ∧
      ∀ (t : ℝ) (k : Fin m → ℕ), (∀ j, k j ≤ w) → (∀ j, (P j).eval t = (k j : ℝ)) →
        q.eval t = blockLayerAverage f k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    let SPart (j : Fin m) : Finset (Fin w) :=
      univ.filter fun i : Fin w => finProdFinEquiv (j, i) ∈ S
    have hcard_sum : ∑ j : Fin m, #(SPart j) = #S := by
      have h1 : #S = #{p : Fin m × Fin w | finProdFinEquiv p ∈ S} := by
        refine (card_nbij' (fun x => finProdFinEquiv.symm x) (fun p => finProdFinEquiv p)
          (fun x hx => by
            rw [mem_coe, mem_filter]
            exact ⟨mem_univ _, (finProdFinEquiv.apply_symm_apply x).symm ▸ hx⟩)
          (fun p hp => (mem_filter.1 hp).2)
          (fun x _ => finProdFinEquiv.apply_symm_apply x)
          (fun p _ => finProdFinEquiv.symm_apply_apply p))
      rw [h1, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [SPart, card_filter]
    let qj (j : Fin m) : ℝ[X] :=
      (C (((#(SPart j)).factorial * w.choose #(SPart j) : ℕ) : ℝ)⁻¹ *
        descPochhammer ℝ #(SPart j)).comp (P j)
    refine ⟨∏ j : Fin m, qj j, ?_, fun t k hk hPt => ?_⟩
    · refine (natDegree_prod_le _ _).trans ?_
      calc ∑ j : Fin m, (qj j).natDegree
          ≤ ∑ j : Fin m, #(SPart j) * r := sum_le_sum fun j _ => by
            refine (natDegree_comp_le).trans ?_
            have hdeg : (C (((#(SPart j)).factorial * w.choose #(SPart j) : ℕ) : ℝ)⁻¹ *
                descPochhammer ℝ #(SPart j)).natDegree ≤ #(SPart j) :=
              (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree _ _).le
            exact Nat.mul_le_mul hdeg (hP j)
        _ = (∑ j : Fin m, #(SPart j)) * r := (sum_mul ..).symm
        _ = #S * r := by rw [hcard_sum]
        _ ≤ r * d := by rw [mul_comm]; exact Nat.mul_le_mul_left r hS
    · rw [blockLayerAverage_monomial S k, eval_prod]
      refine prod_congr rfl fun j _ => ?_
      rw [eval_comp, hPt j, layerAverage_monomial (SPart j) (by simpa using hk j),
        eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Fintype.card_fin]
      have hfac : ((#(SPart j)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      push_cast
      field_simp
  | zero =>
    refine ⟨0, by simp, fun _ k _ _ => ?_⟩
    simp [blockLayerAverage]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁, he₁⟩ := ih₁
    obtain ⟨q₂, hq₂, he₂⟩ := ih₂
    refine ⟨q₁ + q₂, natDegree_add_le_of_degree_le hq₁ hq₂, fun t k hk hPt => ?_⟩
    rw [eval_add, he₁ t k hk hPt, he₂ t k hk hPt, blockLayerAverage, blockLayerAverage,
      blockLayerAverage, ← expect_add_distrib]
    rfl
  | smul c g _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨C c * q, (natDegree_C_mul_le _ _).trans hq, fun t k hk hPt => ?_⟩
    rw [eval_mul, eval_C, he t k hk hPt, blockLayerAverage, blockLayerAverage, mul_expect]
    rfl

/-- Upper bound on the threshold degree of `Tribes_{w,m}`: `deg_±(Tribes_{w,m}) ≤ m`. -/
theorem thresholdDegree_tribes_le (w m : ℕ) : thresholdDegree (tribes w m) ≤ m := by
  refine thresholdDegree_le_iff.2 (isPTF_iff_exists_mem_lowDegree.2 ?_)
  refine ⟨fun x => (∏ j : Fin m, ((w : ℝ) - (weight (block x j) : ℝ))) - 1 / 2, ?_, fun x => ?_⟩
  · have hprod : (fun x : BitString (m * w) =>
        ∏ j : Fin m, ((w : ℝ) - (weight (block x j) : ℝ))) =
        ∏ j : Fin m, fun x : BitString (m * w) => (w : ℝ) - (weight (block x j) : ℝ) :=
      funext fun x => by simp [Finset.prod_apply]
    have hsub : (fun x : BitString (m * w) =>
        (∏ j : Fin m, ((w : ℝ) - (weight (block x j) : ℝ))) - 1 / 2) =
        (∏ j : Fin m, fun x : BitString (m * w) => (w : ℝ) - (weight (block x j) : ℝ)) -
          fun _ => (1 / 2 : ℝ) := by
      funext x; simp [Finset.prod_apply]
    rw [hsub]
    refine Submodule.sub_mem _ ?_ (const_mem_lowDegree m (1 / 2 : ℝ))
    have hfac (j : Fin m) :
        (fun x : BitString (m * w) => (w : ℝ) - (weight (block x j) : ℝ)) ∈
        lowDegree ℝ (Fin (m * w)) 1 := by
      have hw : (fun x : BitString (m * w) => (weight (block x j) : ℝ)) ∈
          lowDegree ℝ (Fin (m * w)) 1 :=
        comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (finProdFinEquiv (j, i)))
          weight_mem_lowDegree
      exact Submodule.sub_mem _ (const_mem_lowDegree 1 (w : ℝ)) hw
    simpa using prod_mem_lowDegree (univ : Finset (Fin m)) (a := 1) (fun j _ => hfac j)
  · by_cases ht : tribes w m x = true
    · obtain ⟨j, hj⟩ := tribes_eq_true_iff.1 ht
      have hwj : weight (block x j) = w := by
        have hfilt : (univ.filter fun i : Fin w => block x j i = true) = univ :=
          filter_true_of_mem fun i _ => hj i
        rw [weight, hfilt, card_univ, Fintype.card_fin]
      have hzero : ∏ j' : Fin m, ((w : ℝ) - (weight (block x j') : ℝ)) = 0 :=
        prod_eq_zero (mem_univ j) (by simp [hwj])
      dsimp only
      rw [ht, signVal_true, hzero]
      norm_num
    · have hlt (j : Fin m) : weight (block x j) + 1 ≤ w := by
        have hnot : ¬ ∀ i : Fin w, x (finProdFinEquiv (j, i)) = true := fun h =>
          ht (tribes_eq_true_iff.2 ⟨j, h⟩)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        have hlt_card : #{i' : Fin w | block x j i' = true} < # (univ : Finset (Fin w)) :=
          card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun heq => by
            have hmem : i ∈ univ.filter (fun i' : Fin w => block x j i' = true) := by
              rw [heq]; exact mem_univ i
            exact hi (mem_filter.1 hmem).2⟩)
        have hwf : weight (block x j) < w := by simpa [weight] using hlt_card
        omega
      have hge : (1 : ℝ) ≤ ∏ j : Fin m, ((w : ℝ) - (weight (block x j) : ℝ)) := by
        have hfac (j : Fin m) : (1 : ℝ) ≤ (w : ℝ) - (weight (block x j) : ℝ) := by
          have : (weight (block x j) : ℝ) + 1 ≤ w := by exact_mod_cast hlt j
          linarith
        have hind : ∀ s : Finset (Fin m),
            (1 : ℝ) ≤ ∏ j ∈ s, ((w : ℝ) - (weight (block x j) : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [prod_insert ha]
            nlinarith [hfac a]
        exact hind univ
      have hf : tribes w m x = false := Bool.eq_false_iff.2 ht
      dsimp only
      rw [hf, signVal_false]
      linarith

/-- Lower bound on the threshold degree of `Tribes_{w,m}`: whenever `(2 * m - 1) ^ 2 ≤ w`,
every real PTF sign-representing `tribes w m` has degree at least `m`. -/
theorem le_thresholdDegree_tribes {w m : ℕ} (hw : (2 * m - 1) ^ 2 ≤ w) :
    m ≤ thresholdDegree (tribes w m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  set d := thresholdDegree (tribes w m)
  obtain ⟨p, hp, hpos⟩ := isPTF_iff_exists_mem_lowDegree.1 (isPTF_thresholdDegree (tribes w m))
  let P (j : Fin m) : ℝ[X] := C (w : ℝ) - (X - C (2 * (j.1 : ℝ) + 2)) ^ 2
  have hPdeg (j : Fin m) : (P j).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_pow_le).trans ?_
    have hlin : (X - C (2 * (j.1 : ℝ) + 2)).natDegree ≤ 1 := by
      rw [natDegree_X_sub_C]
    omega
  obtain ⟨q, hqdeg, hqeval⟩ := exists_natDegree_le_eval_eq_blockLayerAverage hp P hPdeg
  let kVec (u : ℕ) (j : Fin m) : ℕ :=
    w - (Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ))) ^ 2
  have hdiff_le (u : ℕ) (hu : u ≤ 2 * m) (j : Fin m) :
      Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ)) ≤ 2 * m - 1 := by
    have hj : j.1 + 1 ≤ m := j.2
    omega
  have hsq_le (u : ℕ) (hu : u ≤ 2 * m) (j : Fin m) :
      (Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ))) ^ 2 ≤ w :=
    (Nat.pow_le_pow_left (hdiff_le u hu j) 2).trans hw
  have hk_le (u : ℕ) (j : Fin m) : kVec u j ≤ w := Nat.sub_le _ _
  have hPeval (u : ℕ) (hu : u ≤ 2 * m) (j : Fin m) :
      (P j).eval ((u + 1 : ℕ) : ℝ) = (kVec u j : ℝ) := by
    simp only [P, eval_sub, eval_C, eval_pow, eval_X, kVec]
    rw [Nat.cast_sub (hsq_le u hu j)]
    congr 1
    have hsq : (((Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ)) : ℕ) : ℝ)) ^ 2 =
        (((u + 1 : ℕ) : ℝ) - (2 * (j.1 : ℝ) + 2)) ^ 2 := by
      have habs : ((Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ)) : ℕ) : ℝ) =
          |(((u + 1 : ℕ) : ℝ) - (2 * (j.1 : ℝ) + 2))| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        push_cast
        rfl
      rw [habs, sq_abs]
    rw [Nat.cast_pow, hsq]
  have heval_pos (u : ℕ) (hu : u ≤ 2 * m) (heven : Even u) :
      0 < q.eval ((u + 1 : ℕ) : ℝ) := by
    rw [hqeval _ (kVec u) (hk_le u) (hPeval u hu), blockLayerAverage]
    refine expect_pos (fun x hx => ?_) (blockWeightLayer_nonempty (hk_le u))
    have hxw := (mem_filter.1 hx).2
    have hfalse : tribes w m x = false := by
      rw [Bool.eq_false_iff]
      intro ht
      obtain ⟨j, hj⟩ := tribes_eq_true_iff.1 ht
      have hwj : weight (block x j) = w := by
        have hfilt : (univ.filter fun i : Fin w => block x j i = true) = univ :=
          filter_true_of_mem fun i _ => hj i
        rw [weight, hfilt, card_univ, Fintype.card_fin]
      have hk_eq : kVec u j = w := (hxw j).symm.trans hwj
      have hsq0 : (Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ))) ^ 2 = 0 := by
        have := hsq_le u hu j
        simp only [kVec] at hk_eq
        omega
      have habs0 : Int.natAbs ((u + 1 : ℤ) - (2 * j.1 + 2 : ℤ)) = 0 := by
        nlinarith
      obtain ⟨a, rfl⟩ := heven
      omega
    simpa [hfalse] using hpos x
  have heval_neg (u : ℕ) (hu : u ≤ 2 * m) (hodd : Odd u) :
      q.eval ((u + 1 : ℕ) : ℝ) < 0 := by
    rw [hqeval _ (kVec u) (hk_le u) (hPeval u hu), blockLayerAverage]
    have hneg_all : ∀ x ∈ blockWeightLayer m w (kVec u), p x < 0 := by
      intro x hx
      have hxw := (mem_filter.1 hx).2
      obtain ⟨a, rfl⟩ := hodd
      have ham : a < m := by omega
      let j₀ : Fin m := ⟨a, ham⟩
      have hkj₀ : kVec (2 * a + 1) j₀ = w := by
        dsimp only [kVec, j₀]
        have hz : ((2 * a + 1 : ℕ) + 1 : ℤ) - (2 * (a : ℕ) + 2 : ℤ) = 0 := by omega
        rw [hz]
        simp
      have hwj₀ : weight (block x j₀) = w := (hxw j₀).trans hkj₀
      have hall_true : ∀ i : Fin w, x (finProdFinEquiv (j₀, i)) = true := by
        have hfilt : (univ.filter fun i : Fin w => block x j₀ i = true) = univ :=
          (card_eq_iff_eq_univ _).1 (by simpa [weight] using hwj₀)
        intro i
        have hi : i ∈ univ.filter (fun i' : Fin w => block x j₀ i' = true) := by
          rw [hfilt]; exact mem_univ i
        exact (mem_filter.1 hi).2
      have htrue : tribes w m x = true := tribes_eq_true_iff.2 ⟨j₀, hall_true⟩
      have hp' := hpos x
      rw [htrue, signVal_true] at hp'
      linarith
    have hne := blockWeightLayer_nonempty (hk_le u)
    have hlt_zero : 𝔼 x ∈ blockWeightLayer m w (kVec u), (-p x) > 0 :=
      expect_pos (fun x hx => neg_pos.2 (hneg_all x hx)) hne
    rw [expect_neg_distrib] at hlt_zero
    linarith
  have hq0 : q ≠ 0 := fun h0 => by
    have hp0 := heval_pos 0 (Nat.zero_le _) ⟨0, rfl⟩
    simp [h0] at hp0
  have hroot (r : Fin (2 * m)) :
      ∃ z ∈ Set.Ioo ((r.1 + 1 : ℕ) : ℝ) ((r.1 + 2 : ℕ) : ℝ), q.eval z = 0 := by
    have hle : ((r.1 + 1 : ℕ) : ℝ) ≤ ((r.1 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    rcases Nat.even_or_odd r.1 with hev | hod
    · have ha : 0 < q.eval ((r.1 + 1 : ℕ) : ℝ) := heval_pos r.1 (by omega) hev
      have hb : q.eval ((r.1 + 2 : ℕ) : ℝ) < 0 :=
        heval_neg (r.1 + 1) (by omega) (hev.add_one)
      have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval ((r.1 + 2 : ℕ) : ℝ)) (q.eval ((r.1 + 1 : ℕ) : ℝ)) :=
        ⟨hb, ha⟩
      exact intermediate_value_Ioo' hle q.continuous.continuousOn hmem
    · have ha : q.eval ((r.1 + 1 : ℕ) : ℝ) < 0 := heval_neg r.1 (by omega) hod
      have hb : 0 < q.eval ((r.1 + 2 : ℕ) : ℝ) :=
        heval_pos (r.1 + 1) (by omega) (hod.add_one)
      have hmem : (0 : ℝ) ∈ Set.Ioo (q.eval ((r.1 + 1 : ℕ) : ℝ)) (q.eval ((r.1 + 2 : ℕ) : ℝ)) :=
        ⟨ha, hb⟩
      exact intermediate_value_Ioo hle q.continuous.continuousOn hmem
  choose z hzIoo hz0 using hroot
  have hz_inj : Function.Injective z := by
    intro r₁ r₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : z r₁ < ((r₁.1 + 2 : ℕ) : ℝ) := (hzIoo r₁).2
      have h2 : ((r₂.1 + 1 : ℕ) : ℝ) < z r₂ := (hzIoo r₂).1
      have h12 : ((r₁.1 + 2 : ℕ) : ℝ) ≤ ((r₂.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    · have h1 : z r₂ < ((r₂.1 + 2 : ℕ) : ℝ) := (hzIoo r₂).2
      have h2 : ((r₁.1 + 1 : ℕ) : ℝ) < z r₁ := (hzIoo r₁).1
      have h21 : ((r₂.1 + 2 : ℕ) : ℝ) ≤ ((r₁.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
  have hsub : univ.image z ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := mem_image.1 hx
    exact Multiset.mem_toFinset.2 ((mem_roots hq0).2 (hz0 r))
  have hcard : 2 * m ≤ q.natDegree := by
    calc 2 * m = (univ : Finset (Fin (2 * m))).card := by simp
      _ = (univ.image z).card := (card_image_of_injective _ hz_inj).symm
      _ ≤ q.roots.toFinset.card := card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := card_roots' q
  omega

/-- **Exact threshold degree of `Tribes_{w,m}`**: for every `m` and every `w ≥ (2m - 1)²`,
the depth-2 DNF `tribes w m` on `m * w` bits has threshold degree exactly `m`. -/
theorem thresholdDegree_tribes_eq {w m : ℕ} (hw : (2 * m - 1) ^ 2 ≤ w) :
    thresholdDegree (tribes w m) = m :=
  le_antisymm (thresholdDegree_tribes_le w m) (le_thresholdDegree_tribes hw)

end ThresholdDegreeAPI

end Cslib.BitString

/-! ### : Sign-rank of `{±1}`-matrices, Forster's bound, and threshold degree -/

namespace Cslib.Communication

open BitString

section MatrixSignRank

variable {X Y : Type*}

/-- A real matrix `M` is a `{±1}` sign matrix when every entry is `1` or `-1`. -/
@[expose] def IsSignMatrix (M : Matrix X Y ℝ) : Prop :=
  ∀ x y, M x y = 1 ∨ M x y = -1

/-- The sign matrix of any Boolean function is a `{±1}`-matrix. -/
theorem isSignMatrix_signMatrix (f : X → Y → Bool) : IsSignMatrix (signMatrix ℝ f) := by
  intro x y
  rw [signMatrix_apply]
  cases f x y <;> simp

/-- Every `{±1}`-matrix equals `signMatrix ℝ` of its negative-entry indicator. -/
theorem signMatrix_decide_lt_zero {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signMatrix ℝ (fun x y => decide (M x y < 0)) = M := by
  ext x y
  rw [signMatrix_apply]
  rcases hM x y with h | h <;> simp [h]

/-- The real *sign-rank* `rank_±(M)` of a matrix `M : Matrix X Y ℝ`: the least rank of a real
matrix `A` whose entries strictly agree in sign with `M` (`0 < M x y * A x y`). -/
noncomputable def matrixSignRank [Fintype Y] (M : Matrix X Y ℝ) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix X Y ℝ, (∀ x y, 0 < M x y * A x y) ∧ A.rank = r}

/-- On `signMatrix ℝ f`, `matrixSignRank` coincides with `signRank f`. -/
@[simp] theorem matrixSignRank_signMatrix [Fintype Y] (f : X → Y → Bool) :
    matrixSignRank (signMatrix ℝ f) = signRank f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hr⟩ := exists_signRepresents_rank_eq f
    exact Nat.sInf_le ⟨A, hA, hr⟩
  · obtain ⟨A, hA, hr⟩ := Nat.sInf_mem
      (s := {r : ℕ | ∃ A : Matrix X Y ℝ, (∀ x y, 0 < signMatrix ℝ f x y * A x y) ∧ A.rank = r})
      ⟨_, signMatrix ℝ f, signRepresents_signMatrix f, rfl⟩
    exact (signRank_le_rank hA).trans_eq hr

/-- On any `{±1}`-matrix `M`, `matrixSignRank M` equals `signRank` of its sign pattern. -/
theorem matrixSignRank_eq_signRank [Fintype Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    matrixSignRank M = signRank (fun x y => decide (M x y < 0)) := by
  rw [← matrixSignRank_signMatrix, signMatrix_decide_lt_zero hM]

open scoped Matrix.Norms.L2Operator in
/-- Every nonempty `{±1}`-matrix has Euclidean operator norm at least `1`. -/
theorem one_le_opNorm_of_isSignMatrix [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    1 ≤ ‖M‖ := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h := Matrix.abs_sum_mul_le_l2_opNorm M
    (fun x => if x = x₀ then 1 else 0) (fun y => if y = y₀ then 1 else 0)
  have hnorm : |M x₀ y₀| = 1 := by rcases hM x₀ y₀ with h1 | h1 <;> simp [h1]
  simpa [ite_mul, mul_ite, hnorm] using h

open scoped Matrix.Norms.L2Operator in
/-- **Forster's spectral lower bound for `{±1}`-matrices (division-free form)**:
`√(|X| |Y|) ≤ ‖M‖_op · rank_±(M)`. -/
theorem sqrt_card_mul_card_le_opNorm_mul_matrixSignRank [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    √((Fintype.card X : ℝ) * Fintype.card Y) ≤ ‖M‖ * matrixSignRank M := by
  have h := sqrt_card_mul_card_le_l2_opNorm_mul_signRank (fun x y => decide (M x y < 0))
  rwa [signMatrix_decide_lt_zero hM, ← matrixSignRank_eq_signRank hM] at h

open scoped Matrix.Norms.L2Operator in
/-- **Forster's spectral lower bound for `{±1}`-matrices**:
`√(|X| |Y|) / ‖M‖_op ≤ rank_±(M)` for every `{±1}`-matrix `M` on nonempty finite index sets. -/
theorem sqrt_card_mul_card_div_opNorm_le_matrixSignRank [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    √((Fintype.card X : ℝ) * Fintype.card Y) / ‖M‖ ≤ matrixSignRank M :=
  (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_opNorm_of_isSignMatrix hM))).2
    ((sqrt_card_mul_card_le_opNorm_mul_matrixSignRank hM).trans_eq (mul_comm _ _))

/-- Every real Hadamard matrix is a `{±1}`-matrix. -/
theorem isSignMatrix_of_isHadamard [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}
    (hH : H.IsHadamard) : IsSignMatrix H := by
  intro x y
  have hu := hH.apply_mem x y
  rw [Unitary.mem_iff] at hu
  have hsq : H x y * H x y = 1 := by simpa using hu.1
  exact mul_self_eq_one_iff.1 hsq

open scoped Matrix.Norms.L2Operator in
/-- **Spectral norm of a real Hadamard matrix**: an `N × N` real Hadamard matrix has Euclidean
operator norm exactly `√N`. -/
theorem opNorm_of_isHadamard [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}
    (hH : H.IsHadamard) : ‖H‖ = √(Fintype.card X : ℝ) := by
  have hHH : Hᵀ * H = (Fintype.card X : ℝ) • 1 :=
    conjTranspose_eq_transpose_of_trivial H ▸ hH.conjTranspose_mul
  have hmulVec_norm (v : EuclideanSpace ℝ X) :
      ‖Matrix.toEuclideanLin H v‖ = √(Fintype.card X : ℝ) * ‖v‖ := by
    have hsq : ‖Matrix.toEuclideanLin H v‖ ^ 2 = (√(Fintype.card X : ℝ) * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        EuclideanSpace.real_norm_sq_eq]
      have hdot : ∑ x, ((Matrix.toEuclideanLin H v).ofLp x) ^ 2 =
          (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp) := by
        simp only [dotProduct, sq]
        rfl
      rw [hdot, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hHH, smul_mulVec,
        one_mulVec, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin H v),
      mul_nonneg (Real.sqrt_nonneg (Fintype.card X : ℝ)) (norm_nonneg v)]
  rw [Matrix.l2_opNorm_def]
  change ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖ = √(Fintype.card X : ℝ)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    exact (hmulVec_norm v).le
  · rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · simp
    · let e : EuclideanSpace ℝ X := EuclideanSpace.single x₀ 1
      have he1 : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have hle := (Matrix.toEuclideanLin H).toContinuousLinearMap.le_opNorm e
      have hval : ‖(Matrix.toEuclideanLin H).toContinuousLinearMap e‖ = √(Fintype.card X : ℝ) := by
        change ‖Matrix.toEuclideanLin H e‖ = √(Fintype.card X : ℝ)
        rw [hmulVec_norm e, he1, mul_one]
      rw [he1, mul_one, hval] at hle
      exact hle

/-- **Forster's lower bound for Hadamard matrices**: every `N × N` real Hadamard matrix has
sign-rank at least `√N`. -/
theorem sqrt_card_le_matrixSignRank_of_isHadamard [Fintype X] [DecidableEq X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    √(Fintype.card X : ℝ) ≤ matrixSignRank H := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · simp
  · open Matrix.Norms.L2Operator in
    have h := sqrt_card_mul_card_div_opNorm_le_matrixSignRank (isSignMatrix_of_isHadamard hH)
    rw [opNorm_of_isHadamard hH, Real.sqrt_mul (Nat.cast_nonneg _),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'] at h
    exact h

/-- **Forster's lower bound for the inner-product matrix**: the Sylvester–Hadamard matrix of the
inner product modulo two on `n` bits has sign-rank at least `√(2 ^ n)`. -/
theorem sqrt_two_pow_le_matrixSignRank_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] :
    √((2 : ℝ) ^ Fintype.card ι) ≤
      matrixSignRank (signMatrix ℝ fun x y : ι → Bool => x ⬝ᵥ y) := by
  have h := sqrt_card_le_matrixSignRank_of_isHadamard
    (isHadamard_signMatrix_dotProduct ℝ (ι := ι))
  simpa only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using h

end MatrixSignRank

/-! #### Sign-rank upper bounds from PTFs and threshold degree -/

section PTFToSignRank

/-- A character `chi ℝ S` on `ι ⊕ κ` factors into a product of a character on `ι` and a
character on `κ`. -/
private theorem chi_sum_elim {ι κ : Type*} (S : Finset (ι ⊕ κ)) (x : ι → Bool) (y : κ → Bool) :
    chi ℝ S (Sum.elim x y) =
      chi ℝ (S.preimage Sum.inl Sum.inl_injective.injOn) x *
        chi ℝ (S.preimage Sum.inr Sum.inr_injective.injOn) y := by
  classical
  have hpart : S = (S.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl ∪
      (S.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr := by
    ext z
    cases z <;> simp
  have hdisj : Disjoint ((S.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl)
      ((S.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr) := by
    rw [disjoint_left]
    rintro z hz₁ hz₂
    obtain ⟨_, _, rfl⟩ := mem_image.1 hz₁
    obtain ⟨_, _, h⟩ := mem_image.1 hz₂
    cases h
  conv_lhs => rw [hpart]
  simp only [chi, prod_union hdisj, prod_image (fun _ _ _ _ h => Sum.inl_injective h),
    prod_image (fun _ _ _ _ h => Sum.inr_injective h), Sum.elim_inl, Sum.elim_inr]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **PTF sparsity bounds sign-rank**: if `f : (ι ⊕ κ → Bool) → Bool` is a PTF over a family
`T` of monomials, then the two-party sign-rank of `f` is at most `#T`. -/
theorem signRank_le_card_of_isPTFOn {T : Finset (Finset (ι ⊕ κ))}
    {f : (ι ⊕ κ → Bool) → Bool} (hf : IsPTFOn T f) :
    signRank (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y)) ≤ #T := by
  obtain ⟨p, hpT, hpos⟩ := hf
  let U : Matrix (ι → Bool) T ℝ := Matrix.of fun x S =>
    fourierCoeff p S.1 * chi ℝ (S.1.preimage Sum.inl Sum.inl_injective.injOn) x
  let V : Matrix T (κ → Bool) ℝ := Matrix.of fun S y =>
    chi ℝ (S.1.preimage Sum.inr Sum.inr_injective.injOn) y
  have hUV : ∀ x y, (U * V) x y = p (Sum.elim x y) := by
    intro x y
    rw [← sum_fourierCoeff_mul_chi p (Sum.elim x y)]
    have hsub : ∑ S : Finset (ι ⊕ κ), fourierCoeff p S * chi ℝ S (Sum.elim x y) =
        ∑ S ∈ T, fourierCoeff p S * chi ℝ S (Sum.elim x y) :=
      (sum_subset (subset_univ T) fun S _ hS => by rw [hpT S hS, zero_mul]).symm
    rw [hsub, ← sum_coe_sort T]
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, chi_sum_elim]
    exact sum_congr rfl fun S _ => by ring
  have hsign : SignRepresents (U * V) (fun x y => f (Sum.elim x y)) := fun x y => by
    rw [hUV x y, signMatrix_apply_eq_signVal]
    exact hpos (Sum.elim x y)
  simpa using signRank_le_card_of_mul hsign

/-- **Threshold degree bounds sign-rank**: grouping Fourier characters of degree at most `d` by
their left-player support yields a factorization of dimension `#{S : Finset ι | #S ≤ d}`. -/
theorem signRank_le_card_le_thresholdDegree (f : (ι ⊕ κ → Bool) → Bool) :
    signRank (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y)) ≤
      #{S : Finset ι | #S ≤ thresholdDegree f} := by
  set d := thresholdDegree f
  obtain ⟨p, hpT, hpos⟩ := isPTF_thresholdDegree f
  let L : Finset (Finset ι) := univ.filter fun S => #S ≤ d
  let U : Matrix (ι → Bool) L ℝ := Matrix.of fun x S => chi ℝ S.1 x
  let V : Matrix L (κ → Bool) ℝ := Matrix.of fun S y =>
    ∑ T : Finset κ, fourierCoeff p (S.1.image Sum.inl ∪ T.image Sum.inr) * chi ℝ T y
  have hUV : ∀ x y, (U * V) x y = p (Sum.elim x y) := by
    intro x y
    let splitEquiv : Finset (ι ⊕ κ) ≃ Finset ι × Finset κ :=
      { toFun := fun W => (W.preimage Sum.inl Sum.inl_injective.injOn,
          W.preimage Sum.inr Sum.inr_injective.injOn)
        invFun := fun P => P.1.image Sum.inl ∪ P.2.image Sum.inr
        left_inv := fun W => by ext z; cases z <;> simp
        right_inv := fun P => by
          ext i <;> simp }
    rw [← sum_fourierCoeff_mul_chi p (Sum.elim x y)]
    rw [Fintype.sum_equiv splitEquiv
      (fun W => fourierCoeff p W * chi ℝ W (Sum.elim x y))
      (fun P => fourierCoeff p (P.1.image Sum.inl ∪ P.2.image Sum.inr) *
        (chi ℝ P.1 x * chi ℝ P.2 y))
      (fun W => by
        have hinv : splitEquiv.symm (splitEquiv W) = W := splitEquiv.symm_apply_apply W
        dsimp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at hinv ⊢
        rw [hinv, chi_sum_elim])]
    rw [Fintype.sum_prod_type]
    have hLsub : ∑ S : Finset ι, ∑ T : Finset κ,
        fourierCoeff p (S.image Sum.inl ∪ T.image Sum.inr) * (chi ℝ S x * chi ℝ T y) =
        ∑ S ∈ L, ∑ T : Finset κ,
        fourierCoeff p (S.image Sum.inl ∪ T.image Sum.inr) * (chi ℝ S x * chi ℝ T y) := by
      refine (sum_subset (subset_univ L) fun S _ hSL => ?_).symm
      refine sum_eq_zero fun T _ => ?_
      have hgt : d < #(S.image Sum.inl ∪ T.image Sum.inr) := by
        have hnot : ¬ #S ≤ d := fun h => hSL (mem_filter.2 ⟨mem_univ _, h⟩)
        have hle : #S ≤ #(S.image Sum.inl ∪ T.image Sum.inr) := by
          calc #S = #(S.image Sum.inl) := (card_image_of_injective S Sum.inl_injective).symm
            _ ≤ #(S.image Sum.inl ∪ T.image Sum.inr) := card_le_card subset_union_left
        omega
      have hnotmem : S.image Sum.inl ∪ T.image Sum.inr ∉
          ({W : Finset (ι ⊕ κ) | #W ≤ d} : Finset _) := by
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [hpT _ hnotmem, zero_mul]
    rw [hLsub, ← sum_coe_sort L]
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  have hsign : SignRepresents (U * V) (fun x y => f (Sum.elim x y)) := fun x y => by
    rw [hUV x y, signMatrix_apply_eq_signVal]
    exact hpos (Sum.elim x y)
  exact (signRank_le_card_of_mul hsign).trans_eq (Fintype.card_coe L)

/-- Polynomial upper bound on sign-rank in terms of threshold degree:
`signRank f ≤ (|ι| + 1) ^ deg_±(f)`. -/
theorem signRank_le_pow_thresholdDegree (f : (ι ⊕ κ → Bool) → Bool) :
    signRank (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y)) ≤
      (Fintype.card ι + 1) ^ thresholdDegree f :=
  (signRank_le_card_le_thresholdDegree f).trans
    (card_filter_card_le_le_pow (thresholdDegree f))

/-- On `BitString (a + b)`, the two-party sign-rank across `(fstBits, sndBits)` is bounded by the
number of subsets of `Fin a` of size at most `thresholdDegree f`. -/
theorem signRank_append_le_card_le_thresholdDegree {a b : ℕ} (f : BitString (a + b) → Bool) :
    signRank (fun (x : BitString a) (y : BitString b) => f (Fin.append x y)) ≤
      #{S : Finset (Fin a) | #S ≤ thresholdDegree f} := by
  let g : (Fin a ⊕ Fin b → Bool) → Bool := fun z =>
    f (Fin.append (fun i => z (.inl i)) (fun j => z (.inr j)))
  have hdeg : thresholdDegree g ≤ thresholdDegree f := by
    refine thresholdDegree_le_iff.2 ((isPTF_thresholdDegree f).comp_of_degree_one fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using bitVal_mem_lowDegree (R := ℝ) (Sum.inl j)
    · simpa only [Fin.append_right] using bitVal_mem_lowDegree (R := ℝ) (Sum.inr j)
  have hsr : signRank (fun x y => g (Sum.elim x y)) =
      signRank (fun x y => f (Fin.append x y)) := by
    congr 1
  rw [← hsr]
  exact (signRank_le_card_le_thresholdDegree g).trans
    (card_le_card fun S hS => mem_filter.2 ⟨mem_univ S, (mem_filter.1 hS).2.trans hdeg⟩)

open scoped Matrix.Norms.L2Operator in
/-- **Spectral lower bound on threshold degree**: combining Forster's theorem with the PTF-to-
sign-rank upper bound shows `√(2 ^ |ι| * 2 ^ |κ|) / ‖M_f‖_op ≤ #{S ⊆ ι | #S ≤ deg_±(f)}`. -/
theorem sqrt_card_div_opNorm_le_card_le_thresholdDegree (f : (ι ⊕ κ → Bool) → Bool) :
    √((2 : ℝ) ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card κ) /
      ‖signMatrix ℝ (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y))‖ ≤
        #{S : Finset ι | #S ≤ thresholdDegree f} := by
  have hfor := sqrt_card_mul_card_div_opNorm_le_matrixSignRank
    (isSignMatrix_signMatrix (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y)))
  rw [matrixSignRank_signMatrix] at hfor
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hfor
  exact hfor.trans (by exact_mod_cast signRank_le_card_le_thresholdDegree f)

end PTFToSignRank

/-! ### : Combinatorial discrepancy under product and general distributions -/

section ProductAndGeneralDiscrepancy

variable {X Y : Type*}

/-- The independent product distribution `μX × μY` on `X × Y`. -/
noncomputable def prodPMF (μX : PMF X) (μY : PMF Y) : PMF (X × Y) :=
  μX.bind fun x => μY.map fun y => (x, y)

/-- Point masses of `prodPMF μX μY` factor as `μX x * μY y`. -/
@[simp] theorem prodPMF_apply (μX : PMF X) (μY : PMF Y) (x : X) (y : Y) :
    prodPMF μX μY (x, y) = μX x * μY y := by
  classical
  rw [prodPMF, PMF.bind_apply]
  rw [tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [hy'.symm]
  · intro x' hx'
    have h0 : (μY.map fun y' => (x', y')) (x, y) = 0 := by
      simp [PMF.map_apply, hx'.symm]
    rw [h0, mul_zero]

/-- Real point masses of `prodPMF μX μY` factor as `(μX x).toReal * (μY y).toReal`. -/
@[simp] theorem prodPMF_apply_toReal (μX : PMF X) (μY : PMF Y) (x : X) (y : Y) :
    (prodPMF μX μY (x, y)).toReal = (μX x).toReal * (μY y).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_mul]

/-- The product of uniform distributions on finite nonempty types is the uniform distribution on
the product. -/
theorem prodPMF_uniformOfFintype [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    prodPMF (Probability.PMF.uniformOfFintype X) (Probability.PMF.uniformOfFintype Y) =
      Probability.PMF.uniformOfFintype (X × Y) := by
  ext ⟨x, y⟩
  simp [prodPMF_apply, Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    ENNReal.mul_inv]

/-- The `(μX, μY)`-weighted sign matrix of `f`, with entries
`√(μX x) * signVal (f x y) * √(μY y)`. -/
noncomputable def weightedSignMatrix (μX : PMF X) (μY : PMF Y) (f : X → Y → Bool) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => √(μX x).toReal * signVal (f x y) * √(μY y).toReal

/-- The general `ν`-weighted sign matrix of `f`, with entries `ν(x, y) * signVal (f x y)`. -/
noncomputable def weightedGeneralSignMatrix (ν : PMF (X × Y)) (f : X → Y → Bool) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => (ν (x, y)).toReal * signVal (f x y)

open scoped Matrix.Norms.L2Operator in
/-- **Dimension-free spectral discrepancy bound for product distributions**: for every pair of
distributions `μX` on `X` and `μY` on `Y`,
`discrepancy (prodPMF μX μY) f ≤ ‖weightedSignMatrix μX μY f‖_op`. -/
theorem discrepancy_prodPMF_le_opNorm_weightedSignMatrix [Fintype X] [Fintype Y] [DecidableEq Y]
    (μX : PMF X) (μY : PMF Y) (f : X → Y → Bool) :
    discrepancy (prodPMF μX μY) f ≤ ‖weightedSignMatrix μX μY f‖ := by
  classical
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (prodPMF μX μY) f
  rw [← hAB]
  let p : X → ℝ := fun x => if x ∈ A then √(μX x).toReal else 0
  let q : Y → ℝ := fun y => if y ∈ B then √(μY y).toReal else 0
  have heq : ∑ x ∈ A, ∑ y ∈ B, (prodPMF μX μY (x, y)).toReal * signVal (f x y) =
      ∑ x, ∑ y, p x * weightedSignMatrix μX μY f x y * q y := by
    symm
    calc ∑ x, ∑ y, p x * weightedSignMatrix μX μY f x y * q y
        = ∑ x ∈ A, ∑ y, p x * weightedSignMatrix μX μY f x y * q y :=
          (sum_subset (subset_univ A) fun x _ hx =>
            sum_eq_zero fun y _ => by simp [p, hx]).symm
      _ = ∑ x ∈ A, ∑ y ∈ B, p x * weightedSignMatrix μX μY f x y * q y :=
          sum_congr rfl fun x _ => (sum_subset (subset_univ B) fun y _ hy => by
            simp [q, hy]).symm
      _ = ∑ x ∈ A, ∑ y ∈ B, (prodPMF μX μY (x, y)).toReal * signVal (f x y) := by
          refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
          simp only [p, q, hx, hy, ↓reduceIte, weightedSignMatrix, Matrix.of_apply,
            prodPMF_apply_toReal]
          have hxr := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := μX x))
          have hyr := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := μY y))
          calc √(μX x).toReal * (√(μX x).toReal * signVal (f x y) * √(μY y).toReal) *
                  √(μY y).toReal
              = (√(μX x).toReal * √(μX x).toReal) * (√(μY y).toReal * √(μY y).toReal) *
                  signVal (f x y) := by ring
            _ = (μX x).toReal * (μY y).toReal * signVal (f x y) := by rw [hxr, hyr]
  have hp_le : ∑ x, p x ^ 2 ≤ 1 := by
    calc ∑ x, p x ^ 2 = ∑ x ∈ A, (μX x).toReal := by
          simp only [p, ite_pow, zero_pow two_ne_zero, Real.sq_sqrt ENNReal.toReal_nonneg,
            sum_ite_mem, univ_inter]
      _ ≤ ∑ x, (μX x).toReal := sum_le_sum_of_subset_of_nonneg (subset_univ A)
          fun _ _ _ => ENNReal.toReal_nonneg
      _ = 1 := Probability.PMF.sum_toReal μX
  have hq_le : ∑ y, q y ^ 2 ≤ 1 := by
    calc ∑ y, q y ^ 2 = ∑ y ∈ B, (μY y).toReal := by
          simp only [q, ite_pow, zero_pow two_ne_zero, Real.sq_sqrt ENNReal.toReal_nonneg,
            sum_ite_mem, univ_inter]
      _ ≤ ∑ y, (μY y).toReal := sum_le_sum_of_subset_of_nonneg (subset_univ B)
          fun _ _ _ => ENNReal.toReal_nonneg
      _ = 1 := Probability.PMF.sum_toReal μY
  rw [heq]
  calc |∑ x, ∑ y, p x * weightedSignMatrix μX μY f x y * q y|
      ≤ ‖weightedSignMatrix μX μY f‖ * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) :=
        Matrix.abs_sum_mul_le_l2_opNorm _ p q
    _ ≤ ‖weightedSignMatrix μX μY f‖ * √1 * √1 := by
        gcongr
    _ = ‖weightedSignMatrix μX μY f‖ := by simp

open scoped Matrix.Norms.L2Operator in
/-- **Bounded-density spectral discrepancy bound for product distributions**: if `(μX x).toReal ≤ a`
and `(μY y).toReal ≤ b`, then `discrepancy (prodPMF μX μY) f ≤ √(a * b) * ‖signMatrix ℝ f‖_op`. -/
theorem discrepancy_prodPMF_le_sqrt_mul_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    (μX : PMF X) (μY : PMF Y) (f : X → Y → Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμX : ∀ x, (μX x).toReal ≤ a) (hμY : ∀ y, (μY y).toReal ≤ b) :
    discrepancy (prodPMF μX μY) f ≤ √(a * b) * ‖signMatrix ℝ f‖ := by
  classical
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (prodPMF μX μY) f
  rw [← hAB]
  let p : X → ℝ := fun x => if x ∈ A then (μX x).toReal else 0
  let q : Y → ℝ := fun y => if y ∈ B then (μY y).toReal else 0
  have heq : ∑ x ∈ A, ∑ y ∈ B, (prodPMF μX μY (x, y)).toReal * signVal (f x y) =
      ∑ x, ∑ y, p x * signMatrix ℝ f x y * q y := by
    symm
    calc ∑ x, ∑ y, p x * signMatrix ℝ f x y * q y
        = ∑ x ∈ A, ∑ y, p x * signMatrix ℝ f x y * q y :=
          (sum_subset (subset_univ A) fun x _ hx =>
            sum_eq_zero fun y _ => by simp [p, hx]).symm
      _ = ∑ x ∈ A, ∑ y ∈ B, p x * signMatrix ℝ f x y * q y :=
          sum_congr rfl fun x _ => (sum_subset (subset_univ B) fun y _ hy => by
            simp [q, hy]).symm
      _ = ∑ x ∈ A, ∑ y ∈ B, (prodPMF μX μY (x, y)).toReal * signVal (f x y) := by
          refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
          simp only [p, q, hx, hy, ↓reduceIte, prodPMF_apply_toReal, signMatrix_apply_eq_signVal]
          ring
  have hp_le : ∑ x, p x ^ 2 ≤ a := by
    calc ∑ x, p x ^ 2 = ∑ x ∈ A, (μX x).toReal ^ 2 := by
          simp only [p, ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
      _ ≤ ∑ x ∈ A, a * (μX x).toReal := sum_le_sum fun x _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hμX x) ENNReal.toReal_nonneg
      _ = a * ∑ x ∈ A, (μX x).toReal := (mul_sum ..).symm
      _ ≤ a * ∑ x, (μX x).toReal := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => ENNReal.toReal_nonneg) ha
      _ = a := by rw [Probability.PMF.sum_toReal μX, mul_one]
  have hq_le : ∑ y, q y ^ 2 ≤ b := by
    calc ∑ y, q y ^ 2 = ∑ y ∈ B, (μY y).toReal ^ 2 := by
          simp only [q, ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
      _ ≤ ∑ y ∈ B, b * (μY y).toReal := sum_le_sum fun y _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hμY y) ENNReal.toReal_nonneg
      _ = b * ∑ y ∈ B, (μY y).toReal := (mul_sum ..).symm
      _ ≤ b * ∑ y, (μY y).toReal := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => ENNReal.toReal_nonneg) hb
      _ = b := by rw [Probability.PMF.sum_toReal μY, mul_one]
  rw [heq]
  calc |∑ x, ∑ y, p x * signMatrix ℝ f x y * q y|
      ≤ ‖signMatrix ℝ f‖ * √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) :=
        Matrix.abs_sum_mul_le_l2_opNorm _ p q
    _ ≤ ‖signMatrix ℝ f‖ * √a * √b := by gcongr
    _ = √(a * b) * ‖signMatrix ℝ f‖ := by rw [Real.sqrt_mul ha]; ring

open scoped Matrix.Norms.L2Operator in
/-- **Spectral discrepancy bound for general distributions**: for any distribution `ν` on `X × Y`,
`discrepancy ν f ≤ ‖weightedGeneralSignMatrix ν f‖_op * √(|X| * |Y|)`. -/
theorem discrepancy_le_opNorm_weightedGeneralSignMatrix_mul_sqrt_card
    [Fintype X] [Fintype Y] [DecidableEq Y] (ν : PMF (X × Y)) (f : X → Y → Bool) :
    discrepancy ν f ≤
      ‖weightedGeneralSignMatrix ν f‖ * √((Fintype.card X : ℝ) * Fintype.card Y) := by
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν f
  rw [← hAB]
  calc |∑ x ∈ A, ∑ y ∈ B, (ν (x, y)).toReal * signVal (f x y)|
      ≤ ‖weightedGeneralSignMatrix ν f‖ * √(A.card : ℝ) * √(B.card : ℝ) :=
        Matrix.abs_sum_sum_le_l2_opNorm (weightedGeneralSignMatrix ν f) A B
    _ ≤ ‖weightedGeneralSignMatrix ν f‖ * √(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ) := by
        gcongr <;> exact_mod_cast card_le_univ _
    _ = ‖weightedGeneralSignMatrix ν f‖ * √((Fintype.card X : ℝ) * Fintype.card Y) := by
        rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]

/-! #### Communication protocol bounds from Forster, discrepancy, and threshold degree -/

open scoped Matrix.Norms.L2Operator in
/-- **Spectral lower bound for unbounded-error private-coin protocols**: any private-coin protocol
computing `f` with unbounded error sends `d` bits satisfying
`√(|X| |Y|) / ‖signMatrix ℝ f‖_op ≤ 2 ^ d`. -/
theorem PrivateCoin.sqrt_card_mul_card_div_opNorm_le_two_pow_depth
    [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {a b : ℕ} {f : X → Y → Bool} (P : PrivateCoin a b X Y Bool)
    (hP : P.SolvesUnbounded (fun x y z => f x y = z) Set.univ Set.univ) :
    √((Fintype.card X : ℝ) * Fintype.card Y) / ‖signMatrix ℝ f‖ ≤ (2 : ℝ) ^ P.depth := by
  have hfor := sqrt_card_mul_card_div_opNorm_le_matrixSignRank (isSignMatrix_signMatrix f)
  rw [matrixSignRank_signMatrix] at hfor
  have hsr : signRank f ≤ 2 ^ P.depth :=
    (PrivateCoin.signRank_le_leafCount P hP).trans (Protocol.leafCount_le_two_pow_depth P)
  exact hfor.trans (by exact_mod_cast hsr)

/-- **Upper bound on unbounded-error communication from threshold degree**:
`UPP(f) ≤ ⌊log₂ #{S ⊆ ι | #S ≤ deg_±(f)}⌋ + 2`. -/
theorem PrivateCoin.uppComplexityFun_le_log_card_le_thresholdDegree_add_two
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι ⊕ κ → Bool) → Bool) :
    PrivateCoin.uppComplexityFun (fun (x : ι → Bool) (y : κ → Bool) => f (Sum.elim x y)) ≤
      Nat.log 2 #{S : Finset ι | #S ≤ thresholdDegree f} + 2 := by
  refine (PrivateCoin.uppComplexityFun_le_log_signRank_add_two _).trans ?_
  exact_mod_cast Nat.add_le_add_right
    (Nat.log_mono_right (signRank_le_card_le_thresholdDegree f)) 2

open scoped Matrix.Norms.L2Operator in
/-- **Product-distribution spectral lower bound for public-coin protocols**: any public-coin
protocol computing `f` with error at most `1/2 - γ` and sending at most `c` bits satisfies
`2 γ ≤ 2 ^ c * ‖weightedSignMatrix μX μY f‖_op` for every product distribution `μX × μY`. -/
theorem PublicCoin.two_mul_le_two_pow_mul_opNorm_weightedSignMatrix
    [Fintype X] [Fintype Y] [DecidableEq Y] {f : X → Y → Bool} {γ : ℝ} {c : ℕ}
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) (μX : PMF X) (μY : PMF Y) :
    2 * γ ≤ 2 ^ c * ‖weightedSignMatrix μX μY f‖ :=
  (PublicCoin.two_mul_le_two_pow_mul_discrepancy h (prodPMF μX μY)).trans
    (mul_le_mul_of_nonneg_left
      (discrepancy_prodPMF_le_opNorm_weightedSignMatrix μX μY f) (by positivity))

open scoped Matrix.Norms.L2Operator in
/-- **Bounded-density product-distribution lower bound for public-coin protocols**: if
`(μX x).toReal ≤ a` and `(μY y).toReal ≤ b`, then any public-coin protocol with error `1/2 - γ`
and cost `c` satisfies `2 γ ≤ 2 ^ c * √(a * b) * ‖signMatrix ℝ f‖_op`. -/
theorem PublicCoin.two_mul_le_two_pow_mul_sqrt_density_opNorm
    [Fintype X] [Fintype Y] [DecidableEq Y] {f : X → Y → Bool} {γ a b : ℝ} {c : ℕ}
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) (μX : PMF X) (μY : PMF Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμX : ∀ x, (μX x).toReal ≤ a) (hμY : ∀ y, (μY y).toReal ≤ b) :
    2 * γ ≤ 2 ^ c * (√(a * b) * ‖signMatrix ℝ f‖) :=
  (PublicCoin.two_mul_le_two_pow_mul_discrepancy h (prodPMF μX μY)).trans
    (mul_le_mul_of_nonneg_left
      (discrepancy_prodPMF_le_sqrt_mul_opNorm μX μY f ha hb hμX hμY) (by positivity))

end ProductAndGeneralDiscrepancy

end Cslib.Communication

/-! ### : Lower bounds for `THR ∘ AC⁰` and threshold-top circuits -/

namespace Cslib.Circuits.Boolean

open BitString Communication

/-- On any finite domain, a weak threshold predicate `decide (θ ≤ S x)` admits a strict constant
shift `c` such that `0 < signVal (decide (θ ≤ S x)) * (c - S x)` everywhere. -/
theorem exists_strict_threshold_shift {α : Type*} [Finite α] (S : α → ℝ) (θ : ℝ) :
    ∃ c : ℝ, ∀ x : α, 0 < signVal (decide (θ ≤ S x)) * (c - S x) := by
  classical
  have := Fintype.ofFinite α
  let B : Finset α := univ.filter fun x => S x < θ
  by_cases hB : B.Nonempty
  · set M : ℝ := B.sup' hB S
    have hMlt : M < θ := (Finset.sup'_lt_iff hB).2 fun x hx => (mem_filter.1 hx).2
    refine ⟨(M + θ) / 2, fun x => ?_⟩
    by_cases hx : θ ≤ S x
    · simp only [hx, decide_true, signVal_true]
      linarith
    · have hxlt : S x < θ := not_le.1 hx
      have hxle : S x ≤ M := Finset.le_sup' S (mem_filter.2 ⟨mem_univ x, hxlt⟩)
      simp only [hx, decide_false, signVal_false]
      linarith
  · refine ⟨θ - 1, fun x => ?_⟩
    have hx : θ ≤ S x := by
      by_contra hlt
      exact hB ⟨x, mem_filter.2 ⟨mem_univ x, not_le.1 hlt⟩⟩
    simp only [hx, decide_true, signVal_true]
    linarith

/-! #### Sign-rank and Forster lower bounds for unbounded-weight `THR` gates -/

section ThrSignRank

private theorem rank_sum_le {ι X Y : Type*} [Fintype Y] (s : Finset ι)
    (A : ι → Matrix X Y ℝ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Sign-rank bound for an unbounded-weight linear threshold gate**: if `f : X → Y → Bool` is
computed by a real-weighted threshold gate over `s` subfunctions `g j`, then
`signRank f ≤ 1 + ∑ j, rank(communicationMatrix ℝ (g j))`. -/
theorem signRank_le_one_add_sum_rank_of_ltf {X Y : Type*} [Finite X] [Fintype Y]
    {s : ℕ} {f : X → Y → Bool}
    (g : Fin s → X → Y → Bool) (w : Fin s → ℝ) (θ : ℝ)
    (hf : ∀ x y, f x y = WeightedThreshold.ltfEval w θ fun j => g j x y) :
    signRank f ≤ 1 + ∑ j : Fin s, (communicationMatrix ℝ (g j)).rank := by
  obtain ⟨c, hc⟩ := exists_strict_threshold_shift
    (fun p : X × Y => ∑ j : Fin s, w j * ((g j p.1 p.2).toNat : ℝ)) θ
  let C : Matrix X Y ℝ := Matrix.of fun _ _ => c
  let M : Matrix X Y ℝ := C - ∑ j : Fin s, w j • communicationMatrix ℝ (g j)
  have hM_apply (x : X) (y : Y) :
      M x y = c - ∑ j : Fin s, w j * ((g j x y).toNat : ℝ) := by
    simp only [M, C, Matrix.sub_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      communicationMatrix_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    cases g j x y <;> simp
  have hsign : SignRepresents M f := fun x y => by
    rw [signMatrix_apply_eq_signVal, hM_apply x y, hf x y]
    exact hc (x, y)
  have hC_rank : C.rank ≤ 1 := by
    have hCeq : C = Matrix.vecMulVec (fun _ : X => c) (fun _ : Y => 1) := by
      ext x y; simp [C, Matrix.vecMulVec]
    rw [hCeq]
    exact Matrix.rank_vecMulVec_le _ _
  have hsum_rank : (∑ j : Fin s, w j • communicationMatrix ℝ (g j)).rank ≤
      ∑ j : Fin s, (communicationMatrix ℝ (g j)).rank := by
    refine (rank_sum_le univ (fun j => w j • communicationMatrix ℝ (g j))).trans ?_
    exact sum_le_sum fun j _ => Matrix.rank_smul_le (w j) _
  have hM_rank : M.rank ≤ 1 + ∑ j : Fin s, (communicationMatrix ℝ (g j)).rank := by
    rw [show M = C + -(∑ j : Fin s, w j • communicationMatrix ℝ (g j)) from sub_eq_add_neg _ _]
    refine (Matrix.rank_add_le _ _).trans ?_
    rw [Matrix.rank_neg]
    exact Nat.add_le_add hC_rank hsum_rank
  exact (signRank_le_rank hsign).trans hM_rank

open scoped Matrix.Norms.L2Operator in
/-- **Forster spectral lower bound for an unbounded-weight `THR` gate over low-rank subfunctions**:
`√(|X| |Y|) / ‖signMatrix ℝ f‖_op ≤ 1 + ∑ j, rank(communicationMatrix ℝ (g j))`. -/
theorem sqrt_card_mul_card_div_opNorm_le_one_add_sum_rank_of_ltf {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {s : ℕ} {f : X → Y → Bool}
    (g : Fin s → X → Y → Bool) (w : Fin s → ℝ) (θ : ℝ)
    (hf : ∀ x y, f x y = WeightedThreshold.ltfEval w θ fun j => g j x y) :
    √((Fintype.card X : ℝ) * Fintype.card Y) / ‖signMatrix ℝ f‖ ≤
      1 + ∑ j : Fin s, ((communicationMatrix ℝ (g j)).rank : ℝ) := by
  have hfor := sqrt_card_mul_card_div_opNorm_le_matrixSignRank (isSignMatrix_signMatrix f)
  rw [matrixSignRank_signMatrix] at hfor
  exact hfor.trans (by exact_mod_cast signRank_le_one_add_sum_rank_of_ltf g w θ hf)

/-- **Sign-rank bound for an unbounded-weight `THR` gate over deterministic communication
protocols**: `signRank f ≤ 1 + ∑ j, 2 ^ (p j).depth`. -/
theorem signRank_le_one_add_sum_two_pow_depth_of_ltf_protocols {X Y : Type*}
    [Finite X] [Fintype Y] {s : ℕ} {f : X → Y → Bool}
    (p : Fin s → Protocol X Y Bool) (w : Fin s → ℝ) (θ : ℝ)
    (hf : ∀ x y, f x y = WeightedThreshold.ltfEval w θ fun j => (p j).run x y) :
    signRank f ≤ 1 + ∑ j : Fin s, 2 ^ (p j).depth := by
  refine (signRank_le_one_add_sum_rank_of_ltf (fun j x y => (p j).run x y) w θ hf).trans ?_
  refine Nat.add_le_add_left (sum_le_sum fun j _ => ?_) 1
  exact ((p j).rank_communicationMatrix_le rfl).trans
    ((card_filter_le _ _).trans (by
      simpa only [card_univ, Fintype.card_fin] using (p j).leafCount_le_two_pow_depth))

/-- An unbounded fan-in conjunction or disjunction of literals over a two-party input domain
`ι ⊕ κ`: positive and negative literal sets for each player, together with a Boolean flag
indicating disjunction (`true`) vs. conjunction (`false`). -/
structure AndOrGate (ι κ : Type*) where
  /-- Whether the gate is a disjunction (`true`) or a conjunction (`false`). -/
  isOr : Bool
  /-- Left-player positive literals. -/
  posLeft : Finset ι
  /-- Left-player negative literals. -/
  negLeft : Finset ι
  /-- Right-player positive literals. -/
  posRight : Finset κ
  /-- Right-player negative literals. -/
  negRight : Finset κ

/-- Evaluate an `AndOrGate` on two-party Boolean inputs `(x, y)`. -/
@[expose] def AndOrGate.eval {ι κ : Type*} (G : AndOrGate ι κ) (x : ι → Bool) (y : κ → Bool) :
    Bool :=
  if G.isOr then
    decide ((∃ i ∈ G.posLeft, x i = true) ∨ (∃ i ∈ G.negLeft, x i = false) ∨
      (∃ j ∈ G.posRight, y j = true) ∨ (∃ j ∈ G.negRight, y j = false))
  else
    decide ((∀ i ∈ G.posLeft, x i = true) ∧ (∀ i ∈ G.negLeft, x i = false) ∧
      (∀ j ∈ G.posRight, y j = true) ∧ (∀ j ∈ G.negRight, y j = false))

/-- **Sign-rank of depth-2 `THR ∘ {AND, OR}` circuits**: an unbounded-real-weight threshold gate
over `s` unbounded-fan-in `AND`/`OR` gates of literals has sign-rank at most `s + 1`. -/
theorem signRank_le_add_one_of_ltf_andOr {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {s : ℕ} {f : (ι → Bool) → (κ → Bool) → Bool} (G : Fin s → AndOrGate ι κ)
    (w : Fin s → ℝ) (θ : ℝ)
    (hf : ∀ x y, f x y = WeightedThreshold.ltfEval w θ fun j => (G j).eval x y) :
    signRank f ≤ s + 1 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := exists_strict_threshold_shift
    (fun p : (ι → Bool) × (κ → Bool) => ∑ j : Fin s, w j * (((G j).eval p.1 p.2).toNat : ℝ)) θ
  let aL (j : Fin s) (x : ι → Bool) : ℝ :=
    if (G j).isOr then
      if (∀ i ∈ (G j).posLeft, x i = false) ∧ (∀ i ∈ (G j).negLeft, x i = true) then 1 else 0
    else
      if (∀ i ∈ (G j).posLeft, x i = true) ∧ (∀ i ∈ (G j).negLeft, x i = false) then 1 else 0
  let bR (j : Fin s) (y : κ → Bool) : ℝ :=
    if (G j).isOr then
      if (∀ i ∈ (G j).posRight, y i = false) ∧ (∀ i ∈ (G j).negRight, y i = true) then 1 else 0
    else
      if (∀ i ∈ (G j).posRight, y i = true) ∧ (∀ i ∈ (G j).negRight, y i = false) then 1 else 0
  have hgate (j : Fin s) (x : ι → Bool) (y : κ → Bool) :
      (((G j).eval x y).toNat : ℝ) =
        if (G j).isOr then 1 - aL j x * bR j y else aL j x * bR j y := by
    cases hOr : (G j).isOr
    · have hev_iff : (G j).eval x y = true ↔
          ((∀ i ∈ (G j).posLeft, x i = true) ∧ (∀ i ∈ (G j).negLeft, x i = false)) ∧
          ((∀ i ∈ (G j).posRight, y i = true) ∧ (∀ i ∈ (G j).negRight, y i = false)) := by
        simp [AndOrGate.eval, hOr, and_assoc]
      simp only [aL, bR, hOr, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2 h2
      · simp [hev_iff.2 ⟨h1, h2⟩]
      · simp [Bool.eq_false_iff.2 fun h => h2 (hev_iff.1 h).2]
      · simp [Bool.eq_false_iff.2 fun h => h1 (hev_iff.1 h).1]
      · simp [Bool.eq_false_iff.2 fun h => h1 (hev_iff.1 h).1]
    · have hev_iff : (G j).eval x y = false ↔
          ((∀ i ∈ (G j).posLeft, x i = false) ∧ (∀ i ∈ (G j).negLeft, x i = true)) ∧
          ((∀ i ∈ (G j).posRight, y i = false) ∧ (∀ i ∈ (G j).negRight, y i = true)) := by
        rw [Bool.eq_false_iff]
        simp [AndOrGate.eval, hOr, not_or, Bool.not_eq_true, Bool.not_eq_false, and_assoc]
      simp only [aL, bR, hOr, ↓reduceIte]
      split_ifs with h1 h2 h2
      · simp [hev_iff.2 ⟨h1, h2⟩]
      · simp [Bool.eq_true_of_not_eq_false fun h => h2 (hev_iff.1 h).2]
      · simp [Bool.eq_true_of_not_eq_false fun h => h1 (hev_iff.1 h).1]
      · simp [Bool.eq_true_of_not_eq_false fun h => h1 (hev_iff.1 h).1]
  let c' : ℝ := c - ∑ j : Fin s, if (G j).isOr then w j else 0
  let U : Matrix (ι → Bool) (Option (Fin s)) ℝ := Matrix.of fun x o =>
    match o with
    | none => c'
    | some j => (if (G j).isOr then w j else -w j) * aL j x
  let V : Matrix (Option (Fin s)) (κ → Bool) ℝ := Matrix.of fun o y =>
    match o with
    | none => 1
    | some j => bR j y
  have hUV (x : ι → Bool) (y : κ → Bool) :
      (U * V) x y = c - ∑ j : Fin s, w j * (((G j).eval x y).toNat : ℝ) := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [U, V, Matrix.of_apply, mul_one, c']
    have hsplit : ∑ j : Fin s, w j * (((G j).eval x y).toNat : ℝ) =
        (∑ j : Fin s, if (G j).isOr then w j else 0) -
          ∑ j : Fin s, (if (G j).isOr then w j else -w j) * aL j x * bR j y := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hgate j x y]
      cases (G j).isOr <;> simp <;> ring
    linarith
  have hsign : SignRepresents (U * V) f := fun x y => by
    rw [signMatrix_apply_eq_signVal, hUV x y, hf x y]
    exact hc (x, y)
  simpa [Fintype.card_option, Fintype.card_fin] using signRank_le_card_of_mul hsign

/-- **Forster exponential lower bound for unbounded-weight `THR ∘ {AND, OR}` computing inner
product**: any depth-2 real-weighted threshold gate over `s` unbounded-fan-in `AND`/`OR` gates
computing `x ⬝ᵥ y` on `n` pairs of bits satisfies `2 ^ n ≤ (s + 1) ^ 2`. -/
theorem two_pow_le_add_one_sq_of_ltf_andOr_dotProduct {ι : Type*} [Fintype ι]
    {s : ℕ} (G : Fin s → AndOrGate ι ι) (w : Fin s → ℝ) (θ : ℝ)
    (hf : ∀ x y : ι → Bool, (x ⬝ᵥ y) = WeightedThreshold.ltfEval w θ fun j => (G j).eval x y) :
    2 ^ Fintype.card ι ≤ (s + 1) ^ 2 := by
  classical
  exact (two_pow_card_le_signRank_dotProduct_sq (ι := ι)).trans
    (Nat.pow_le_pow_left (signRank_le_add_one_of_ltf_andOr G w θ hf) 2)

end ThrSignRank

/-! #### Discriminator-discrepancy lower bounds under arbitrary distributions -/

section DiscrepancyThresholdBounds

/-- **Weighted discriminator-discrepancy bound**: if `f : X → Y → Bool` is sign-represented with
pointwise margin `γ` by `b + ∑ j, w j * signVal ((p j).run x y)` over communication protocols
`p j`, then for EVERY distribution `ν : PMF (X × Y)`,
`γ ≤ (|b| + ∑ j, |w j| * (p j).leafCount) * discrepancy ν f`. -/
theorem margin_le_weighted_discrepancy_of_protocols {X Y : Type*} [Finite X] [Finite Y]
    {s : ℕ} (ν : PMF (X × Y))
    {f : X → Y → Bool} (p : Fin s → Protocol X Y Bool) (w : Fin s → ℝ) (b γ : ℝ)
    (hmargin : ∀ x y, γ ≤ signVal (f x y) * (b + ∑ j : Fin s, w j * signVal ((p j).run x y))) :
    γ ≤ (|b| + ∑ j : Fin s, |w j| * ((p j).leafCount : ℝ)) * discrepancy ν f := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hconst : |∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y)| ≤ discrepancy ν f :=
    abs_sum_le_discrepancy ν f univ univ
  have h1 : γ = ∑ x, ∑ y, (ν (x, y)).toReal * γ := by
    rw [← Fintype.sum_prod_type', ← sum_mul, Probability.PMF.sum_toReal ν, one_mul]
  calc γ = ∑ x, ∑ y, (ν (x, y)).toReal * γ := h1
    _ ≤ ∑ x, ∑ y, (ν (x, y)).toReal *
          (signVal (f x y) * (b + ∑ j : Fin s, w j * signVal ((p j).run x y))) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hmargin x y) ENNReal.toReal_nonneg
    _ = b * (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y)) +
          ∑ j : Fin s, w j *
            (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y) * signVal ((p j).run x y)) := by
        simp only [mul_add, mul_sum, sum_add_distrib]
        congr 1
        · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        · trans ∑ x, ∑ j : Fin s, ∑ y,
              (ν (x, y)).toReal * (signVal (f x y) * (w j * signVal ((p j).run x y)))
          · exact sum_congr rfl fun x _ => sum_comm
          · rw [sum_comm]
            exact sum_congr rfl fun j _ => sum_congr rfl fun x _ =>
              sum_congr rfl fun y _ => by ring
    _ ≤ |b| * discrepancy ν f +
          ∑ j : Fin s, |w j| * ((p j).leafCount * discrepancy ν f) := by
        refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
        · calc b * (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y))
              ≤ |b * (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y))| := le_abs_self _
            _ = |b| * |∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y)| := abs_mul _ _
            _ ≤ |b| * discrepancy ν f := mul_le_mul_of_nonneg_left hconst (abs_nonneg _)
        · calc w j * (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y) * signVal ((p j).run x y))
              ≤ |w j * (∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y) *
                  signVal ((p j).run x y))| := le_abs_self _
            _ = |w j| * |∑ x, ∑ y, (ν (x, y)).toReal * signVal (f x y) *
                  signVal ((p j).run x y)| := abs_mul _ _
            _ ≤ |w j| * ((p j).leafCount * discrepancy ν f) :=
                mul_le_mul_of_nonneg_left ((p j).abs_sum_mul_signVal_le ν f) (abs_nonneg _)
    _ = (|b| + ∑ j : Fin s, |w j| * ((p j).leafCount : ℝ)) * discrepancy ν f := by
        rw [add_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun j _ => by ring

/-- **Discrepancy lower bound for unweighted threshold (`MAJ`, `Th^s_k`) over protocols**:
if `f x y = threshold s k (fun j => (p j).run x y)` where each protocol `p j` has depth at most
`c`, then for every distribution `ν : PMF (X × Y)`,
`1 ≤ ((s + 1) + s * 2 ^ c) * discrepancy ν f`. -/
theorem one_le_mul_discrepancy_of_threshold_protocols {X Y : Type*} [Finite X] [Finite Y]
    {s k c : ℕ} (ν : PMF (X × Y))
    {f : X → Y → Bool} (p : Fin s → Protocol X Y Bool)
    (hdepth : ∀ j, (p j).depth ≤ c)
    (hf : ∀ x y, f x y = threshold s k fun j => (p j).run x y) :
    1 ≤ ((s + 1 : ℝ) + s * 2 ^ c) * discrepancy ν f := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  by_cases hk : s + 1 < k
  · have hfalse (x : X) (y : Y) : f x y = false :=
      (hf x y).trans (threshold_eq_false_of_lt (by omega) _)
    have hdisc1 : 1 ≤ discrepancy ν f := by
      have h := abs_sum_le_discrepancy ν f univ univ
      simp only [hfalse, signVal_false, mul_one, ← Fintype.sum_prod_type',
        Probability.PMF.sum_toReal ν, abs_one] at h
      exact h
    have hs2 : (0 : ℝ) ≤ (s : ℝ) * 2 ^ c := by positivity
    have hcoeff : (1 : ℝ) ≤ (s + 1 : ℝ) + s * 2 ^ c := by
      linarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith [discrepancy_nonneg (ν := ν) (f := f)]
  · set b : ℝ := 2 * (k : ℝ) - 1 - s
    have hb : |b| ≤ s + 1 := by
      rw [abs_le]
      have hkR : (k : ℝ) ≤ s + 1 := by exact_mod_cast (not_lt.1 hk)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmargin (x : X) (y : Y) :
        1 ≤ signVal (f x y) * (b + ∑ j : Fin s, (1 : ℝ) * signVal ((p j).run x y)) := by
      simp only [one_mul, sum_signVal_eq_sub_two_mul_weight, hf x y, threshold_apply]
      by_cases hle : k ≤ weight fun j => (p j).run x y
      · have hleR : (k : ℝ) ≤ weight fun j => (p j).run x y := by exact_mod_cast hle
        simp only [hle, decide_true, signVal_true, b]
        linarith
      · have hgtR : (weight fun j => (p j).run x y : ℝ) + 1 ≤ k := by
          exact_mod_cast (by omega : weight (fun j => (p j).run x y) + 1 ≤ k)
        simp only [hle, decide_false, signVal_false, b]
        linarith
    have hbound := margin_le_weighted_discrepancy_of_protocols ν p (fun _ => 1) b 1 hmargin
    have hsum_le : ∑ j : Fin s, |(1 : ℝ)| * ((p j).leafCount : ℝ) ≤ s * 2 ^ c := by
      calc ∑ j : Fin s, |(1 : ℝ)| * ((p j).leafCount : ℝ)
          = ∑ j : Fin s, ((p j).leafCount : ℝ) := by simp
        _ ≤ ∑ _j : Fin s, (2 : ℝ) ^ c := sum_le_sum fun j _ => by
            exact_mod_cast ((p j).leafCount_le_two_pow_depth.trans
              (Nat.pow_le_pow_right (by norm_num) (hdepth j)))
        _ = s * 2 ^ c := by simp
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) discrepancy_nonneg)

/-- **Discrepancy lower bound for `MAJ ∘ Protocol` computing inner product**: if `threshold s k`
over `s` protocols of depth at most `c` computes `x ⬝ᵥ y` on `n`-bit strings, then
`2 ^ n ≤ ((s + 1) + s * 2 ^ c) ^ 2`. -/
theorem two_pow_le_sq_of_threshold_protocols_dotProduct {n s k c : ℕ}
    (p : Fin s → Protocol (BitString n) (BitString n) Bool)
    (hdepth : ∀ j, (p j).depth ≤ c)
    (hf : ∀ x y : BitString n, (x ⬝ᵥ y) = threshold s k fun j => (p j).run x y) :
    (2 : ℝ) ^ n ≤ ((s + 1 : ℝ) + s * 2 ^ c) ^ 2 := by
  have h1 := one_le_mul_discrepancy_of_threshold_protocols
    (Probability.PMF.uniformOfFintype (BitString n × BitString n)) p hdepth hf
  have hsq := pow_le_pow_left₀ zero_le_one h1 2
  have hd := discrepancy_dotProduct_sq_mul_two_pow_le n
  rw [one_pow, mul_pow] at hsq
  have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc (2 : ℝ) ^ n = 1 * 2 ^ n := (one_mul _).symm
    _ ≤ (((s + 1 : ℝ) + s * 2 ^ c) ^ 2 *
          discrepancy (Probability.PMF.uniformOfFintype (BitString n × BitString n))
            (fun x y => x ⬝ᵥ y) ^ 2) * 2 ^ n :=
        mul_le_mul_of_nonneg_right hsq h2n
    _ = ((s + 1 : ℝ) + s * 2 ^ c) ^ 2 *
          (discrepancy (Probability.PMF.uniformOfFintype (BitString n × BitString n))
            (fun x y => x ⬝ᵥ y) ^ 2 * 2 ^ n) := by ring
    _ ≤ ((s + 1 : ℝ) + s * 2 ^ c) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = ((s + 1 : ℝ) + s * 2 ^ c) ^ 2 := mul_one _

end DiscrepancyThresholdBounds

/-! #### `THR ∘ AC⁰` circuits and exponential lower bounds -/

section ThrAC0

/-- A circuit over signature `σ` topped by a single arbitrary-real-weight linear threshold gate:
the underlying `m`-output circuit evaluates `m` Boolean subfunctions and the top gate evaluates
`WeightedThreshold.ltfEval weight threshold` on those outputs. -/
structure ThrCircuit (σ : Signature) (n m : ℕ) where
  /-- The underlying `m`-output circuit. -/
  circuit : Circuit σ n m
  /-- Real weight of each subcircuit output wire. -/
  weight : Fin m → ℝ
  /-- Threshold cutoff of the top gate. -/
  threshold : ℝ

/-- Evaluate a `ThrCircuit` under interpretation `I` on input `x`. -/
@[expose] noncomputable def ThrCircuit.eval {σ : Signature} {n m : ℕ}
    (T : ThrCircuit σ n m) (I : Interpretation σ Bool) (x : BitString n) : Bool :=
  WeightedThreshold.ltfEval T.weight T.threshold (T.circuit.eval I x)

/-- **`THR ∘ AC⁰`**: the languages over `Bool` decided at every input length by an arbitrary-real-
weight linear threshold gate on top of a polynomial-size, constant-depth unbounded fan-in Boolean
circuit (`Unbounded.interpretation`). -/
def ThrAC0 : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ (m : ℕ) (T : ThrCircuit Unbounded.signature n m),
      (∀ x, T.eval Unbounded.interpretation x = L.slice n x) ∧
      T.circuit.depth ≤ d ∧ T.circuit.size ≤ s n}

/-- **`AC⁰ ⊆ THR ∘ AC⁰`**: every `AC⁰` circuit is simulated by a top threshold gate of fan-in `1`,
weight `1`, and threshold `1`. -/
theorem AC0_subset_ThrAC0 : AC0 ⊆ ThrAC0 := by
  intro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨C, hcomp, hdepth, hsize⟩ := hC n
  refine ⟨1, ⟨C, fun _ => 1, 1⟩, fun x => ?_, hdepth, hsize⟩
  have hev : C.eval Unbounded.interpretation x 0 = L.slice n x := congrFun (hcomp x) 0
  simp only [ThrCircuit.eval, WeightedThreshold.ltfEval, Fin.sum_univ_one, one_mul, hev]
  cases L.slice n x <;> norm_num

/-- **Majority is in `THR ∘ AC⁰`**: a single top threshold gate directly reading the `n` input
wires computes `majority n` with `0` bottom gates and depth `0`. -/
theorem majority_mem_ThrAC0 : Language.ofSlices majority ∈ ThrAC0 := by
  refine ⟨0, fun _ => 0, by fun_prop, fun n => ?_⟩
  let C : Circuit Unbounded.signature n n := ⟨Program.empty, Wire.input⟩
  have hCdepth : C.depth ≤ 0 := (Circuit.depth_le_iff C).2 fun j => by
    simp [C, Circuit.outputDepths]
  refine ⟨n, ⟨C, fun _ => 1, ((n + 1) / 2 : ℕ)⟩, fun x => ?_, hCdepth, by simp [C]⟩
  rw [Language.slice_ofSlices, ThrCircuit.eval, WeightedThreshold.ltfEval, majority,
    threshold_apply]
  have heval (j : Fin n) : C.eval Unbounded.interpretation x j = x j := rfl
  simp only [heval, one_mul, ← Nat.cast_sum, ← weight_eq_sum_toNat, Nat.cast_le]

/-- **`AC⁰ ⊊ THR ∘ AC⁰`**: `AC⁰` is strictly contained in `THR ∘ AC⁰`. -/
theorem AC0_ssubset_ThrAC0 : AC0 ⊂ ThrAC0 :=
  (Set.ssubset_iff_of_subset AC0_subset_ThrAC0).2 ⟨_, majority_mem_ThrAC0, majority_notMem_AC0⟩

/-- **Random-restriction collapse of `THR ∘ AC⁰` to low threshold degree**: if an `AC⁰` circuit
with a real-weighted threshold top gate has depth `d`, size strictly below `2 ^ s` (`s ≥ 2`), and
`s * (16 * s + 1) ^ d ≤ n`, then there exists a partial assignment `ρ` leaving
`n / (16 * s + 1) ^ d` bits free such that the restricted function has threshold degree strictly
below `s` (independently of the fan-in and weight magnitudes of the top gate). -/
theorem exists_partialAssignment_thresholdDegree_lt_of_thrAC0 {n m s : ℕ}
    (T : ThrCircuit Unbounded.signature n m) (hs : 2 ≤ s)
    (hn : s * (16 * s + 1) ^ T.circuit.depth ≤ n) (hsize : T.circuit.size < 2 ^ s) :
    ∃ ρ : PartialAssignment (Fin n),
      #ρ.free = n / (16 * s + 1) ^ T.circuit.depth ∧
      thresholdDegree (fun x => T.eval Unbounded.interpretation (ρ.fill x)) < s := by
  set ℓ := n / (16 * s + 1) ^ T.circuit.depth
  have h := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
    (p := T.circuit.program) hs hn T.circuit.depth le_rfl
  have hW : 0 < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (by positivity)
  have hlt : #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
      ∃ k, T.circuit.program.depths k ≤ T.circuit.depth ∧
        ¬ Shallow s ρ fun x => T.circuit.program.eval Unbounded.interpretation x k} <
      #(PartialAssignment.withFree (Fin n) ℓ) :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) (h.trans_lt
      (Nat.mul_lt_mul_of_pos_right ((card_filter_le _ _).trans_lt (by simpa using hsize)) hW))
  obtain ⟨ρ, hρ, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hgate_shallow (k : Fin T.circuit.size) (hk : T.circuit.program.depths k ≤ T.circuit.depth) :
      Shallow s ρ fun x => T.circuit.program.eval Unbounded.interpretation x k :=
    by_contra fun hdeep => hgood (mem_filter.2 ⟨hρ, k, hk, hdeep⟩)
  have hout_shallow (j : Fin m) :
      Shallow s ρ fun x => T.circuit.eval Unbounded.interpretation x j := by
    cases hw : T.circuit.outputs j with
    | input i =>
      simpa only [Circuit.eval, Function.comp_apply, hw, Program.trace_input] using
        shallow_proj hs ρ i
    | gate k =>
      have hk : T.circuit.program.depths k ≤ T.circuit.depth := by
        simpa only [Circuit.outputDepths, Function.comp_apply, hw,
          Program.wireDepths_gateWire] using T.circuit.outputDepths_le_depth j
      have heq : (fun x => T.circuit.eval Unbounded.interpretation x j) =
          fun x => T.circuit.program.eval Unbounded.interpretation x k := by
        funext x
        simp only [Circuit.eval, Function.comp_apply, hw]
        rfl
      rw [heq]
      exact hgate_shallow k hk
  have hout_low (j : Fin m) :
      (fun x : BitString n =>
        ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ)) ∈
      lowDegree ℝ (Fin n) (s - 1) := by
    obtain ⟨t, ht, htd⟩ := (hout_shallow j).exists_tree
    have hfun : (fun x : BitString n =>
        ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ)) =
        fun x => ((t.eval x).toNat : ℝ) := funext fun x => by rw [ht x]
    rw [hfun]
    exact lowDegree_mono (by omega)
      (DecisionTree.comp_eval_mem_lowDegree (fun b : Bool => (b.toNat : ℝ)) t)
  obtain ⟨c, hc⟩ := exists_strict_threshold_shift
    (fun x : BitString n =>
      ∑ j : Fin m, T.weight j * ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ))
    T.threshold
  have hP_low : (fun x : BitString n => c - ∑ j : Fin m, T.weight j *
      ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ)) ∈
      lowDegree ℝ (Fin n) (s - 1) := by
    have hsum_mem : (fun x : BitString n => ∑ j : Fin m, T.weight j *
        ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ)) ∈
        lowDegree ℝ (Fin n) (s - 1) := by
      have heq : (fun x : BitString n => ∑ j : Fin m, T.weight j *
          ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ)) =
          ∑ j : Fin m, T.weight j • fun x : BitString n =>
            ((T.circuit.eval Unbounded.interpretation (ρ.fill x) j).toNat : ℝ) :=
        funext fun x => by simp [Finset.sum_apply]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hout_low j)
    exact Submodule.sub_mem _ (const_mem_lowDegree (s - 1) c) hsum_mem
  have hdeg_le : thresholdDegree (fun x => T.eval Unbounded.interpretation (ρ.fill x)) ≤ s - 1 :=
    thresholdDegree_le_iff.2 (isPTF_iff_exists_mem_lowDegree.2 ⟨_, hP_low, hc⟩)
  exact ⟨ρ, PartialAssignment.mem_withFree.1 hρ, by omega⟩

/-- **Exponential lower bound for `THR ∘ AC⁰` computing parity**: any `THR ∘ AC⁰` circuit of depth
`d` computing `parity n` has at least `2 ^ s` gates for every `s ≥ 2` with
`s * (16 * s + 1) ^ d ≤ n`. -/
theorem two_pow_le_size_of_thrAC0_parity {n m s : ℕ}
    (T : ThrCircuit Unbounded.signature n m)
    (hT : ∀ x, T.eval Unbounded.interpretation x = parity n x)
    (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ T.circuit.depth ≤ n) :
    2 ^ s ≤ T.circuit.size := by
  by_contra! hsize
  obtain ⟨ρ, hfree, hdeg⟩ := exists_partialAssignment_thresholdDegree_lt_of_thrAC0 T hs hn hsize
  have hfun : (fun x => T.eval Unbounded.interpretation (ρ.fill x)) =
      fun x => parity n (ρ.fill x) := funext fun x => hT (ρ.fill x)
  rw [hfun, thresholdDegree_parity_fill, hfree] at hdeg
  have hsle : s ≤ n / (16 * s + 1) ^ T.circuit.depth :=
    Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn
  omega

/-- **Parity is not in `THR ∘ AC⁰`**. -/
theorem parity_notMem_ThrAC0 : Language.ofSlices parity ∉ ThrAC0 := by
  intro h
  obtain ⟨d, size, hsize, hT⟩ := h
  have hpoly : PolynomiallyBounded fun s => size (s * (16 * s + 1) ^ d) :=
    hsize.comp (by fun_prop)
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨m, T, hTeval, hTdepth, hTsize⟩ := hT (s * (16 * s + 1) ^ d)
  have hcomp : ∀ x, T.eval Unbounded.interpretation x = parity (s * (16 * s + 1) ^ d) x := by
    intro x
    simpa only [Language.slice_ofSlices] using hTeval x
  have hlb := two_pow_le_size_of_thrAC0_parity T hcomp hs
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hTdepth))
  omega

/-- **`TC⁰ ⊈ THR ∘ AC⁰`**: parity belongs to `TC⁰` but not to `THR ∘ AC⁰`. -/
theorem not_TC0_subset_ThrAC0 : ¬ TC0 ⊆ ThrAC0 :=
  fun h => parity_notMem_ThrAC0 (h parity_mem_TC0)

/-- The language whose `k`-th slice computes the inner product modulo two of the first `k / 2`
bits and the next `k / 2` bits. On even lengths `2n` this is `fstBits z ⬝ᵥ sndBits z`. -/
def dotProductLang : Language Bool :=
  Language.ofSlices fun k (z : BitString k) =>
    ∑ i : Fin (k / 2), z ⟨i.1, by omega⟩ * z ⟨i.1 + k / 2, by omega⟩

/-- On even lengths `n + n`, `dotProductLang.slice (n + n)` is `fstBits z ⬝ᵥ sndBits z`. -/
theorem slice_dotProductLang_add (n : ℕ) (z : BitString (n + n)) :
    dotProductLang.slice (n + n) z = fstBits z ⬝ᵥ sndBits z := by
  rw [dotProductLang, Language.slice_ofSlices, dotProduct]
  have hdiv : (n + n) / 2 = n := by omega
  refine Fintype.sum_equiv (finCongr hdiv) _ _ fun i => ?_
  simp only [finCongr_apply, fstBits, sndBits]
  congr 2
  ext
  simp [hdiv, add_comm]

/-- **Exponential lower bound for `THR ∘ AC⁰` computing inner product**: any `THR ∘ AC⁰` circuit
of depth `d` computing `fstBits z ⬝ᵥ sndBits z` on `2n` bits has `2 ^ s ≤ size + 1` for every
`s ≥ 2` with `s * (16 * s + 1) ^ (d + 1) ≤ n`. -/
theorem two_pow_le_size_add_one_of_thrAC0_dotProduct {n m s : ℕ}
    (T : ThrCircuit Unbounded.signature (n + n) m)
    (hT : ∀ z, T.eval Unbounded.interpretation z = fstBits z ⬝ᵥ sndBits z)
    (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ (T.circuit.depth + 1) ≤ n) :
    2 ^ s ≤ T.circuit.size + 1 := by
  let oneTrue : Program Unbounded.signature n 1 :=
    Program.empty.gate ⟨Unbounded.Op.and 0, Fin.elim0⟩
  let sub : Circuit Unbounded.signature n (n + n) :=
    ⟨oneTrue, Fin.addCases Wire.input (fun _ => Wire.gate 0)⟩
  have hsub_eval (x : BitString n) :
      sub.eval Unbounded.interpretation x = Fin.append x (fun _ => true) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [sub, Circuit.eval, oneTrue]
    · simp only [sub, Circuit.eval, Function.comp_apply, Fin.addCases_right, Fin.append_right]
      change oneTrue.eval Unbounded.interpretation x 0 = true
      rfl
  let T' : ThrCircuit Unbounded.signature n m :=
    ⟨T.circuit.comp sub, T.weight, T.threshold⟩
  have hT'_eval (x : BitString n) : T'.eval Unbounded.interpretation x = parity n x := by
    have h1 : T'.eval Unbounded.interpretation x =
        T.eval Unbounded.interpretation (Fin.append x (fun _ => true)) := by
      simp [T', ThrCircuit.eval, Circuit.eval_comp, hsub_eval]
    rw [h1, hT, fstBits_append, sndBits_append, dotProduct, parity, parityOn_eq_sum]
    exact sum_congr rfl fun i _ => by simp [Bool.mul_eq_and]
  have hsub_depth : sub.depth ≤ 1 := sub.depth_le_size
  have hT'_depth : T'.circuit.depth ≤ T.circuit.depth + 1 := by
    have hc : T'.circuit.depth ≤ T.circuit.depth + sub.depth := Circuit.depth_comp_le T.circuit sub
    omega
  have hT'_size : T'.circuit.size = T.circuit.size + 1 := by
    simp only [T', Circuit.size_comp, sub, oneTrue]
    omega
  have hlb := two_pow_le_size_of_thrAC0_parity T' hT'_eval hs
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hT'_depth)).trans hn)
  omega

/-- **Inner product is not in `THR ∘ AC⁰`**. -/
theorem dotProductLang_notMem_ThrAC0 : dotProductLang ∉ ThrAC0 := by
  intro h
  obtain ⟨d, size, hsize, hT⟩ := h
  have hpoly : PolynomiallyBounded fun s => size (2 * (s * (16 * s + 1) ^ (d + 1))) + 1 :=
    (hsize.comp (by fun_prop)).add (by fun_prop)
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 2)).exists
  set N := s * (16 * s + 1) ^ (d + 1)
  obtain ⟨m, T, hTeval, hTdepth, hTsize⟩ := hT (N + N)
  have hcomp : ∀ z : BitString (N + N),
      T.eval Unbounded.interpretation z = fstBits z ⬝ᵥ sndBits z := by
    intro z
    rw [hTeval z, slice_dotProductLang_add]
  have hlb := two_pow_le_size_add_one_of_thrAC0_dotProduct T hcomp hs
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hTdepth 1)))
  have h2N : N + N = 2 * N := by omega
  have hTsize' : T.circuit.size ≤ size (2 * N) := by
    simpa only [h2N] using hTsize
  omega

end ThrAC0

/-! #### Non-vacuity and concrete instances -/

section ConcreteWitnesses

/-- **Depth-2 `AC⁰` circuits with `Ω(N^{1/3})` threshold degree**: for every `m`,
`tribesCircuit (4 * m ^ 2) m` is a depth-`≤ 2` unbounded fan-in circuit of size `m + 1` on
`m * (4 * m ^ 2)` bits whose computed function has threshold degree exactly `m`. -/
theorem tribesCircuit_thresholdDegree_eq (m : ℕ) :
    (tribesCircuit (4 * m ^ 2) m).depth ≤ 2 ∧
    (tribesCircuit (4 * m ^ 2) m).size = m + 1 ∧
    thresholdDegree (fun x => (tribesCircuit (4 * m ^ 2) m).eval Unbounded.interpretation x 0) =
      m := by
  refine ⟨depth_tribesCircuit_le, size_tribesCircuit, ?_⟩
  have heq : (fun x => (tribesCircuit (4 * m ^ 2) m).eval Unbounded.interpretation x 0) =
      tribes (4 * m ^ 2) m := funext eval_tribesCircuit
  rw [heq]
  refine thresholdDegree_tribes_eq ?_
  have hle : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
  calc (2 * m - 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 4 * m ^ 2 := by ring

/-- Concrete threshold degree of `parity 3`. -/
theorem thresholdDegree_parity_three : thresholdDegree (parity 3) = 3 :=
  thresholdDegree_parity 3

/-- Concrete threshold degree of `Tribes_{9, 2}` on `18` bits. -/
theorem thresholdDegree_tribes_nine_two : thresholdDegree (tribes 9 2) = 2 :=
  thresholdDegree_tribes_eq (by decide)

/-- Concrete sign-rank lower bound on the `4 × 4` Sylvester–Hadamard inner-product matrix:
`2 ≤ rank_±(IP₂)`. -/
theorem two_le_matrixSignRank_dotProduct_two :
    (2 : ℝ) ≤ matrixSignRank (signMatrix ℝ fun x y : BitString 2 => x ⬝ᵥ y) := by
  have h := sqrt_two_pow_le_matrixSignRank_dotProduct (ι := Fin 2)
  have hsqrt : √((2 : ℝ) ^ Fintype.card (Fin 2)) = 2 := by
    rw [Fintype.card_fin, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  rwa [hsqrt] at h

end ConcreteWitnesses

end Cslib.Circuits.Boolean

end
