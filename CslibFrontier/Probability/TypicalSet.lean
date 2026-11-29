module

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.EntropyConcentration
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical sets, asymptotic equipartition properties, and entropy splitting

This module formalizes the weak and strong Asymptotic Equipartition Properties (AEP) for finite
probability mass functions, together with an entropy splitting bound and additivity of Shannon
entropy for finite product distributions.

Given a distribution `p : PMF α` on a finite alphabet `α` and a block length `M : ℕ`:
* The weakly typical set `typicalSet p M ε` consists of length-`M` sequences whose product
  probability lies in `[2 ^ (-M (H(p) + ε)), 2 ^ (-M (H(p) - ε))]`.
* The strongly typical set `stronglyTypicalSet p M ε` consists of length-`M` sequences whose
  empirical symbol frequencies lie within `ε / |α|` of `p` (with zero count on unsupported
  symbols).

Both concentration bounds are proved unconditionally from Hoeffding's inequality for finite
product PMFs (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`).

## Main definitions

* `CslibFrontier.Probability.typicalSet`: the weakly typical set of length-`M` sequences.
* `CslibFrontier.Probability.empiricalCount`: number of occurrences of a symbol in a sequence.
* `CslibFrontier.Probability.stronglyTypicalSet`: the strongly typical set of length-`M` sequences.
* `CslibFrontier.Probability.strongAEPDelta`: explicit linear deviation parameter for strong
  typicality.

## Main results

* `CslibFrontier.Probability.card_typicalSet_le`, `weakAEP_converges_in_prob`,
  `prob_typicalSet_ge`, `card_typicalSet_ge`: weak AEP probability and cardinality bounds.
* `CslibFrontier.Probability.strongAEP_prob_compl_le`, `prob_stronglyTypicalSet_ge`,
  `prob_bounds_of_mem_stronglyTypicalSet`, `card_stronglyTypicalSet_bounds`: strong AEP
  probability, pointwise mass, and cardinality bounds.
* `CslibFrontier.Probability.entropy_le_logb_card_add_tail_mul_logb_card_add_one`: entropy
  splitting inequality bounding `H(q)` by `log₂ |B| + W · log₂ |Ω| + 1`.
* `CslibFrontier.Probability.entropy_pi`: Shannon entropy of a finite product PMF is the sum of
  its component entropies.
-/

public section

namespace CslibFrontier.Probability

open Finset
open Cslib.Probability.PMF
open scoped BigOperators

section Helpers

/-- Exponential decay helper: for any `c > 0` and `η > 0`, `exp (-c * M) ≤ η` for all
sufficiently large `M : ℕ`. -/
private theorem exists_exp_neg_mul_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Real.exp (-(c * M)) ≤ η := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 0 (Real.log η⁻¹ / c))
  refine ⟨M₀, fun M hM => ?_⟩
  have hM' : Real.log η⁻¹ / c < (M : ℝ) :=
    (le_max_right 0 _).trans_lt (hM₀.trans_le (Nat.cast_le.2 hM))
  have h1 : Real.log η⁻¹ < c * M := by
    have := mul_lt_mul_of_pos_left hM' hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have h2 : -(c * M) < Real.log η := by
    rw [Real.log_inv] at h1
    linarith
  calc Real.exp (-(c * M))
      ≤ Real.exp (Real.log η) := Real.exp_le_exp.2 h2.le
    _ = η := Real.exp_log hη

/-- Converting the outer measure of a finset under a PMF to a finite sum of real masses. -/
theorem toOuterMeasure_coe_finset_toReal {α : Type*} (q : PMF α) (s : Finset α) :
    (q.toOuterMeasure (s : Set α)).toReal = ∑ a ∈ s, (q a).toReal := by
  have h1 : q.toOuterMeasure (s : Set α) = ∑ a ∈ s, q a := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := s)]
    · refine sum_congr rfl fun a ha => ?_
      simp [Set.indicator_of_mem ha]
    · intro a ha
      exact Set.indicator_of_notMem ha _
  rw [h1, ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top q a)]

end Helpers

section WeakAEP

variable {α : Type*} [Fintype α]

/-- The weakly typical set of length-`M` sequences for a finite distribution `p` with tolerance
`ε`. -/
noncomputable def typicalSet (p : PMF α) (M : ℕ) (ε : ℝ) : Finset (Fin M → α) :=
  by
    classical
    exact univ.filter fun ω =>
      (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) ≤ (pi (fun _ : Fin M => p) ω).toReal ∧
      (pi (fun _ : Fin M => p) ω).toReal ≤ (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε)))

/-- Membership characterization for `typicalSet`. -/
theorem mem_typicalSet_iff (p : PMF α) (M : ℕ) (ε : ℝ) (ω : Fin M → α) :
    ω ∈ typicalSet p M ε ↔
      (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) ≤ (pi (fun _ : Fin M => p) ω).toReal ∧
      (pi (fun _ : Fin M => p) ω).toReal ≤ (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε))) := by
  classical
  simp [typicalSet]

/-- Upper bound on the cardinality of the weakly typical set:
`|typicalSet p M ε| ≤ 2 ^ (M * (H(p) + ε))`. -/
theorem card_typicalSet_le (p : PMF α) (M : ℕ) (ε : ℝ) :
    (#(typicalSet p M ε) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * (entropy p + ε)) := by
  classical
  set P := pi (fun _ : Fin M => p)
  have hsum_le : ∑ ω ∈ typicalSet p M ε, (P ω).toReal ≤ 1 := by
    calc ∑ ω ∈ typicalSet p M ε, (P ω).toReal
        ≤ ∑ ω : Fin M → α, (P ω).toReal :=
          sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := sum_toReal P
  have hsum_ge : (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) ≤
      ∑ ω ∈ typicalSet p M ε, (P ω).toReal := by
    calc (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε)))
        = ∑ _ω ∈ typicalSet p M ε, (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ typicalSet p M ε, (P ω).toReal :=
          sum_le_sum fun ω hω => (mem_filter.1 hω).2.1
  have h1 : (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) ≤ 1 :=
    hsum_ge.trans hsum_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) * (entropy p + ε)) := Real.rpow_pos_of_pos two_pos _
  calc (#(typicalSet p M ε) : ℝ)
      = (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + ε))) *
          (2 : ℝ) ^ ((M : ℝ) * (entropy p + ε)) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ ((M : ℝ) * (entropy p + ε)) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
    _ = (2 : ℝ) ^ ((M : ℝ) * (entropy p + ε)) := one_mul _

/-- Weak AEP convergence in probability: for every `ε > 0` and `η > 0`, for all sufficiently
large `M`, the probability of lying outside `typicalSet p M ε` is at most `η`. -/
theorem weakAEP_converges_in_prob (p : PMF α) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((pi (fun _ : Fin M => p)).toOuterMeasure
        ((typicalSet p M ε : Set (Fin M → α))ᶜ)).toReal ≤ η := by
  classical
  set B : ℝ := 1 + ∑ a : α, if a ∈ p.support then surprisal p a else 0
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ a : α, if a ∈ p.support then surprisal p a else 0 :=
      sum_nonneg fun a _ => ite_nonneg (surprisal_nonneg p a) le_rfl
    linarith
  have hscore_bdd : ∀ a ∈ p.support, surprisal p a ∈ Set.Icc 0 B := fun a ha => by
    refine ⟨surprisal_nonneg p a, ?_⟩
    have hle : surprisal p a ≤ ∑ b : α, if b ∈ p.support then surprisal p b else 0 := by
      have hsingle := single_le_sum (f := fun b => if b ∈ p.support then surprisal p b else 0)
        (fun b _ => ite_nonneg (surprisal_nonneg p b) le_rfl) (mem_univ a)
      simpa [ha] using hsingle
    linarith
  have hc : 0 < 2 * ε ^ 2 / B ^ 2 := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_exp_neg_mul_le hc (half_pos hη)
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM_ge : M ≥ M₀ := le_trans (le_max_left _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hM)
  set P := pi (fun _ : Fin M => p)
  have hsub : P.toOuterMeasure ((typicalSet p M ε : Set (Fin M → α))ᶜ) ≤
      P.toOuterMeasure {ω | (M : ℝ) * ε ≤
        |(∑ r : Fin M, surprisal p (ω r)) -
          ∑ _r : Fin M, ∑ a : α, (p a).toReal * surprisal p a|} := by
    refine P.toOuterMeasure_mono fun ω ⟨hnot, hsupp⟩ => ?_
    simp only [Set.mem_ofPred_eq, ← entropy_eq_sum_surprisal, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← surprisal_pi (fun _ : Fin M => p) ω hsupp]
    by_contra hlt
    push Not at hlt
    have hmem : ω ∈ typicalSet p M ε := by
      simp only [typicalSet, mem_filter, mem_univ, true_and]
      have hbounds := abs_lt.1 hlt
      constructor
      · exact (surprisal_le_iff_mass_ge P ω hsupp).1 (by linarith)
      · exact (le_surprisal_iff_mass_le P hsupp).1 (by linarith)
    exact hnot hmem
  have hhoeff := pi_sum_abs_sub_mean_ge (fun _ : Fin M => p) (fun _ a => surprisal p a)
    hB_pos.le (fun _ a ha => hscore_bdd a ha) (by positivity : 0 ≤ (M : ℝ) * ε)
  have hexp_eq : -2 * ((M : ℝ) * ε) ^ 2 / ((Fintype.card (Fin M) : ℝ) * B ^ 2) =
      -(2 * ε ^ 2 / B ^ 2 * (M : ℝ)) := by
    simp only [Fintype.card_fin]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    field_simp [hMne, hB_pos.ne']
  calc (P.toOuterMeasure ((typicalSet p M ε : Set (Fin M → α))ᶜ)).toReal
      ≤ (P.toOuterMeasure {ω | (M : ℝ) * ε ≤
          |(∑ r : Fin M, surprisal p (ω r)) -
            ∑ _r : Fin M, ∑ a : α, (p a).toReal * surprisal p a|}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hsub
    _ ≤ 2 * Real.exp (-2 * ((M : ℝ) * ε) ^ 2 / ((Fintype.card (Fin M) : ℝ) * B ^ 2)) := hhoeff
    _ = 2 * Real.exp (-(2 * ε ^ 2 / B ^ 2 * (M : ℝ))) := by rw [hexp_eq]
    _ ≤ 2 * (η / 2) := mul_le_mul_of_nonneg_left (hM₀ M hM_ge) (by norm_num)
    _ = η := by ring

/-- Weak AEP probability lower bound: for `ε > 0` and sufficiently large `M`,
`Pr[ω ∈ typicalSet p M ε] ≥ 1 - ε`. -/
theorem prob_typicalSet_ge (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      1 - ε ≤ ((pi (fun _ : Fin M => p)).toOuterMeasure
        (typicalSet p M ε : Set (Fin M → α))).toReal := by
  obtain ⟨M₀, hM₀⟩ := weakAEP_converges_in_prob p hε hε
  refine ⟨M₀, fun M hM => ?_⟩
  have hcompl := hM₀ M hM
  have htot := toOuterMeasure_toReal_add_compl (pi (fun _ : Fin M => p))
    (typicalSet p M ε : Set (Fin M → α))
  linarith

/-- Weak AEP cardinality lower bound: for `ε > 0` and sufficiently large `M`,
`|typicalSet p M ε| ≥ (1 - ε) * 2 ^ (M * (H(p) - ε))`. -/
theorem card_typicalSet_ge (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (1 - ε) * (2 : ℝ) ^ ((M : ℝ) * (entropy p - ε)) ≤ #(typicalSet p M ε) := by
  classical
  obtain ⟨M₀, hM₀⟩ := prob_typicalSet_ge p hε
  refine ⟨M₀, fun M hM => ?_⟩
  set P := pi (fun _ : Fin M => p)
  have hprob : 1 - ε ≤ ∑ ω ∈ typicalSet p M ε, (P ω).toReal := by
    rw [← toOuterMeasure_coe_finset_toReal]
    exact hM₀ M hM
  have hupper : ∑ ω ∈ typicalSet p M ε, (P ω).toReal ≤
      (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε))) := by
    calc ∑ ω ∈ typicalSet p M ε, (P ω).toReal
        ≤ ∑ _ω ∈ typicalSet p M ε, (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε))) :=
          sum_le_sum fun ω hω => (mem_filter.1 hω).2.2
      _ = (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε))) := by
          rw [sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) * (entropy p - ε)) := Real.rpow_pos_of_pos two_pos _
  calc (1 - ε) * (2 : ℝ) ^ ((M : ℝ) * (entropy p - ε))
      ≤ (#(typicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - ε))) *
          (2 : ℝ) ^ ((M : ℝ) * (entropy p - ε)) :=
        mul_le_mul_of_nonneg_right (hprob.trans hupper) hpos.le
    _ = (#(typicalSet p M ε) : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]

end WeakAEP

section StrongAEP

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of occurrences of symbol `a` in sequence `ρ : Fin M → α`. -/
def empiricalCount {M : ℕ} (a : α) (ρ : Fin M → α) : ℕ :=
  #{r : Fin M | ρ r = a}

omit [Fintype α] in
/-- Equational characterization of `empiricalCount`. -/
theorem empiricalCount_eq_card {M : ℕ} (a : α) (ρ : Fin M → α) :
    empiricalCount a ρ = #{r : Fin M | ρ r = a} := by rfl

/-- The strongly typical set of length-`M` sequences for a finite distribution `p` with tolerance
`ε`. -/
noncomputable def stronglyTypicalSet (p : PMF α) (M : ℕ) (ε : ℝ) : Finset (Fin M → α) :=
  by
    classical
    exact univ.filter fun ρ =>
      (∀ a : α, p a = 0 → empiricalCount a ρ = 0) ∧
      (∀ a : α, p a ≠ 0 →
        |(empiricalCount a ρ : ℝ) / M - (p a).toReal| ≤ ε / Fintype.card α)

/-- Membership characterization for `stronglyTypicalSet`. -/
theorem mem_stronglyTypicalSet_iff (p : PMF α) (M : ℕ) (ε : ℝ) (ρ : Fin M → α) :
    ρ ∈ stronglyTypicalSet p M ε ↔
      (∀ a : α, p a = 0 → empiricalCount a ρ = 0) ∧
      (∀ a : α, p a ≠ 0 →
        |(empiricalCount a ρ : ℝ) / M - (p a).toReal| ≤ ε / Fintype.card α) := by
  classical
  simp [stronglyTypicalSet]

omit [DecidableEq α] in
/-- Explicit linear deviation function for strong typicality: strictly positive for `ε > 0` and
converging linearly to `0` as `ε → 0`. -/
noncomputable def strongAEPDelta (p : PMF α) (ε : ℝ) : ℝ :=
  by
    classical
    exact ε * (1 + (∑ a : α, if a ∈ p.support then surprisal p a else 0) / Fintype.card α)

omit [DecidableEq α] in
/-- Positivity of `strongAEPDelta` when `ε > 0`. -/
theorem strongAEPDelta_pos (p : PMF α) {ε : ℝ} (hε : 0 < ε) : 0 < strongAEPDelta p ε := by
  classical
  have hnn : 0 ≤ (∑ a : α, if a ∈ p.support then surprisal p a else 0) / Fintype.card α :=
    div_nonneg (sum_nonneg fun a _ => ite_nonneg (surprisal_nonneg p a) le_rfl)
      (Nat.cast_nonneg _)
  have hdef : strongAEPDelta p ε =
      ε * (1 + (∑ a : α, if a ∈ p.support then surprisal p a else 0) / Fintype.card α) := by
    simp only [strongAEPDelta]
  rw [hdef]
  nlinarith

/-- Product mass of a sequence grouped by empirical symbol counts. -/
theorem pi_toReal_eq_prod_pow_empiricalCount (p : PMF α) (M : ℕ) (ρ : Fin M → α) :
    (pi (fun _ : Fin M => p) ρ).toReal = ∏ a : α, (p a).toReal ^ empiricalCount a ρ := by
  rw [pi_apply, ENNReal.toReal_prod]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set α)
      (fun a : α => univ.filter fun r : Fin M => ρ r = a) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r ha hb
    exact hab (((mem_filter.1 ha).2).symm.trans (mem_filter.1 hb).2)
  have hu : (univ : Finset α).biUnion (fun a => univ.filter fun r : Fin M => ρ r = a) = univ := by
    ext r
    simp
  calc ∏ r : Fin M, (p (ρ r)).toReal
      = ∏ r ∈ (univ : Finset α).biUnion (fun a => univ.filter fun r : Fin M => ρ r = a),
          (p (ρ r)).toReal := by rw [hu]
    _ = ∏ a : α, ∏ r ∈ univ.filter (fun r : Fin M => ρ r = a), (p (ρ r)).toReal :=
        Finset.prod_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)
    _ = ∏ a : α, (p a).toReal ^ empiricalCount a ρ := by
        refine prod_congr rfl fun a _ => ?_
        calc ∏ r ∈ univ.filter (fun r : Fin M => ρ r = a), (p (ρ r)).toReal
            = ∏ _r ∈ univ.filter (fun r : Fin M => ρ r = a), (p a).toReal :=
              prod_congr rfl fun r hr => by rw [(mem_filter.1 hr).2]
          _ = (p a).toReal ^ empiricalCount a ρ := by
              rw [prod_const, empiricalCount]

/-- Strong AEP tail probability bound: for every `ε > 0` and `η > 0`, for all sufficiently large
`M`, the probability of lying outside `stronglyTypicalSet p M ε` is at most `η`. -/
theorem strongAEP_prob_compl_le (p : PMF α) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ((pi (fun _ : Fin M => p)).toOuterMeasure
        ((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ)).toReal ≤ η := by
  classical
  have hne : Nonempty α := ⟨p.support_nonempty.choose⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  set γ : ℝ := ε / Fintype.card α
  have hγ : 0 < γ := div_pos hε hcard_pos
  have hc : 0 < 2 * γ ^ 2 := by positivity
  obtain ⟨M₀, hM₀⟩ :=
    exists_exp_neg_mul_le hc (div_pos hη (by positivity : (0 : ℝ) < 2 * Fintype.card α))
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM_ge : M ≥ M₀ := le_trans (le_max_left _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hM)
  have hM_cast : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
  set P := pi (fun _ : Fin M => p)
  let Bad (a : α) : Set (Fin M → α) :=
    {ρ | (M : ℝ) * γ ≤
      |(∑ r : Fin M, if ρ r = a then (1 : ℝ) else 0) -
        ∑ _r : Fin M, ∑ b : α, (p b).toReal * (if b = a then (1 : ℝ) else 0)|}
  have hBad_bound (a : α) : (P.toOuterMeasure (Bad a)).toReal ≤
      2 * Real.exp (-(2 * γ ^ 2 * (M : ℝ))) := by
    have h := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin M => p)
      (fun _ b => if b = a then (1 : ℝ) else 0)
      (fun _ b _ => by split_ifs <;> simp) hγ.le
    simpa only [Bad, Fintype.card_fin, show -2 * (M : ℝ) * γ ^ 2 = -(2 * γ ^ 2 * (M : ℝ)) by ring]
      using h
  have hcover : ((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ) ∩ P.support ⊆
      ⋃ a : α, Bad a := by
    intro ρ ⟨hnot, hsupp⟩
    have hzero : ∀ a : α, p a = 0 → empiricalCount a ρ = 0 := by
      intro a ha
      rw [empiricalCount, card_eq_zero, filter_eq_empty_iff]
      intro r _ hEq
      have hr := (mem_support_pi_iff (fun _ : Fin M => p) ρ).1 hsupp r
      rw [hEq, PMF.mem_support_iff] at hr
      exact hr ha
    have hfail : ∃ a : α, p a ≠ 0 ∧ γ < |(empiricalCount a ρ : ℝ) / M - (p a).toReal| := by
      by_contra hall
      push Not at hall
      exact hnot (mem_filter.2 ⟨mem_univ _, hzero, hall⟩)
    obtain ⟨a, _, ha⟩ := hfail
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    simp only [Bad, Set.mem_ofPred_eq]
    have hmean : ∑ _r : Fin M, ∑ b : α, (p b).toReal * (if b = a then (1 : ℝ) else 0) =
        (M : ℝ) * (p a).toReal := by
      simp [mul_ite, sum_const, nsmul_eq_mul]
    have hcnt : ∑ r : Fin M, (if ρ r = a then (1 : ℝ) else 0) = (empiricalCount a ρ : ℝ) := by
      simp [empiricalCount, sum_boole]
    rw [hmean, hcnt]
    have hmul := mul_le_mul_of_nonneg_left ha.le hM_cast.le
    have habs : (M : ℝ) * |(empiricalCount a ρ : ℝ) / M - (p a).toReal| =
        |(empiricalCount a ρ : ℝ) - (M : ℝ) * (p a).toReal| := by
      calc (M : ℝ) * |(empiricalCount a ρ : ℝ) / M - (p a).toReal|
          = |(M : ℝ)| * |(empiricalCount a ρ : ℝ) / M - (p a).toReal| := by
            rw [abs_of_pos hM_cast]
        _ = |(M : ℝ) * ((empiricalCount a ρ : ℝ) / M - (p a).toReal)| := (abs_mul _ _).symm
        _ = |(empiricalCount a ρ : ℝ) - (M : ℝ) * (p a).toReal| := by
            rw [mul_sub, mul_div_cancel₀ _ hM_cast.ne']
    linarith
  have hmeas : P.toOuterMeasure ((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ) ≤
      ∑ a : α, P.toOuterMeasure (Bad a) := by
    calc P.toOuterMeasure ((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ)
        = P.toOuterMeasure (((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ) ∩ P.support) :=
          P.toOuterMeasure_apply_eq_of_inter_support_eq (by ext x; simp)
      _ ≤ P.toOuterMeasure (⋃ a : α, Bad a) := P.toOuterMeasure.mono hcover
      _ ≤ ∑' a : α, P.toOuterMeasure (Bad a) := MeasureTheory.measure_iUnion_le _
      _ = ∑ a : α, P.toOuterMeasure (Bad a) := tsum_fintype _
  calc (P.toOuterMeasure ((stronglyTypicalSet p M ε : Set (Fin M → α))ᶜ)).toReal
      ≤ (∑ a : α, P.toOuterMeasure (Bad a)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun a _ => toOuterMeasure_ne_top _ _) hmeas
    _ = ∑ a : α, (P.toOuterMeasure (Bad a)).toReal :=
        ENNReal.toReal_sum fun a _ => toOuterMeasure_ne_top _ _
    _ ≤ ∑ _a : α, 2 * Real.exp (-(2 * γ ^ 2 * (M : ℝ))) := sum_le_sum fun a _ => hBad_bound a
    _ = Fintype.card α * (2 * Real.exp (-(2 * γ ^ 2 * (M : ℝ)))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card α * (2 * (η / (2 * Fintype.card α))) := by
        gcongr
        exact hM₀ M hM_ge
    _ = η := by field_simp [hcard_pos.ne']

/-- Strong AEP probability lower bound: for `ε > 0` and sufficiently large `M`,
`Pr[ρ ∈ stronglyTypicalSet p M ε] ≥ 1 - ε`. -/
theorem prob_stronglyTypicalSet_ge (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      1 - ε ≤ ((pi (fun _ : Fin M => p)).toOuterMeasure
        (stronglyTypicalSet p M ε : Set (Fin M → α))).toReal := by
  obtain ⟨M₀, hM₀⟩ := strongAEP_prob_compl_le p hε hε
  refine ⟨M₀, fun M hM => ?_⟩
  have hcompl := hM₀ M hM
  have htot := toOuterMeasure_toReal_add_compl (pi (fun _ : Fin M => p))
    (stronglyTypicalSet p M ε : Set (Fin M → α))
  linarith

/-- Strong AEP pointwise probability bounds: every strongly typical sequence satisfies
`2 ^ (-M * (H(p) + δ)) ≤ P(ρ) ≤ 2 ^ (-M * (H(p) - δ))`. -/
theorem prob_bounds_of_mem_stronglyTypicalSet (p : PMF α) {M : ℕ} (hM : 0 < M) {ε : ℝ}
    (hε : 0 < ε) {ρ : Fin M → α} (hρ : ρ ∈ stronglyTypicalSet p M ε) :
    (2 : ℝ) ^ (-((M : ℝ) * (entropy p + strongAEPDelta p ε))) ≤
      (pi (fun _ : Fin M => p) ρ).toReal ∧
    (pi (fun _ : Fin M => p) ρ).toReal ≤
      (2 : ℝ) ^ (-((M : ℝ) * (entropy p - strongAEPDelta p ε))) := by
  classical
  obtain ⟨-, hzero, hdev⟩ := mem_filter.1 hρ
  set P := pi (fun _ : Fin M => p)
  have hsupp : ρ ∈ P.support := by
    rw [mem_support_pi_iff]
    intro r
    rw [PMF.mem_support_iff]
    intro hp0
    have hcnt := hzero (ρ r) hp0
    have hpos : 0 < empiricalCount (ρ r) ρ :=
      card_pos.2 ⟨r, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    omega
  have hsurp : surprisal P ρ = ∑ a : α, if a ∈ p.support then
      (empiricalCount a ρ : ℝ) * surprisal p a else 0 := by
    rw [surprisal_pi (fun _ : Fin M => p) ρ hsupp]
    have hsum_part : ∑ r : Fin M, surprisal p (ρ r) =
        ∑ a : α, (empiricalCount a ρ : ℝ) * surprisal p a := by
      have hu : (univ : Finset α).biUnion (fun a => univ.filter fun r : Fin M => ρ r = a) =
          univ := by ext r; simp
      have hdisj : ∀ a ∈ (univ : Finset α), ∀ b ∈ (univ : Finset α), a ≠ b →
          Disjoint (univ.filter fun r : Fin M => ρ r = a)
            (univ.filter fun r : Fin M => ρ r = b) := fun a _ b _ hab => by
        rw [Finset.disjoint_left]
        intro r ha hb
        exact hab (((mem_filter.1 ha).2).symm.trans (mem_filter.1 hb).2)
      calc ∑ r : Fin M, surprisal p (ρ r)
          = ∑ r ∈ (univ : Finset α).biUnion (fun a => univ.filter fun r : Fin M => ρ r = a),
              surprisal p (ρ r) := by rw [hu]
        _ = ∑ a : α, ∑ r ∈ univ.filter (fun r : Fin M => ρ r = a), surprisal p (ρ r) :=
            Finset.sum_biUnion hdisj
        _ = ∑ a : α, (empiricalCount a ρ : ℝ) * surprisal p a := by
            refine sum_congr rfl fun a _ => ?_
            rw [sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2], sum_const, nsmul_eq_mul,
              empiricalCount]
    rw [hsum_part]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [hzero a ha]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hdelta_eq : strongAEPDelta p ε =
      ε * (1 + (∑ a : α, if a ∈ p.support then surprisal p a else 0) / Fintype.card α) := by
    simp only [strongAEPDelta]
  have hdiff : |surprisal P ρ - (M : ℝ) * entropy p| ≤ (M : ℝ) * strongAEPDelta p ε := by
    have hent_eq : (M : ℝ) * entropy p =
        ∑ a : α, if a ∈ p.support then (M : ℝ) * (p a).toReal * surprisal p a else 0 := by
      rw [entropy_eq_sum_surprisal, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · ring
      · rw [PMF.mem_support_iff, not_not] at ha
        simp [ha]
    rw [hsurp, hent_eq, ← sum_sub_distrib]
    calc |∑ a : α, ((if a ∈ p.support then (empiricalCount a ρ : ℝ) * surprisal p a else 0) -
            (if a ∈ p.support then (M : ℝ) * (p a).toReal * surprisal p a else 0))|
        ≤ ∑ a : α, |(if a ∈ p.support then (empiricalCount a ρ : ℝ) * surprisal p a else 0) -
            (if a ∈ p.support then (M : ℝ) * (p a).toReal * surprisal p a else 0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, if a ∈ p.support then
            ((M : ℝ) * (ε / Fintype.card α)) * surprisal p a else 0 := by
          refine sum_le_sum fun a _ => ?_
          split_ifs with ha
          · rw [← sub_mul, abs_mul, abs_of_nonneg (surprisal_nonneg p a)]
            have hda := hdev a ((PMF.mem_support_iff p a).1 ha)
            have hmul : |(empiricalCount a ρ : ℝ) - (M : ℝ) * (p a).toReal| ≤
                (M : ℝ) * (ε / Fintype.card α) := by
              have h1 := mul_le_mul_of_nonneg_left hda hM_pos.le
              have habs : (M : ℝ) * |(empiricalCount a ρ : ℝ) / M - (p a).toReal| =
                  |(empiricalCount a ρ : ℝ) - (M : ℝ) * (p a).toReal| := by
                calc (M : ℝ) * |(empiricalCount a ρ : ℝ) / M - (p a).toReal|
                    = |(M : ℝ)| * |(empiricalCount a ρ : ℝ) / M - (p a).toReal| := by
                      rw [abs_of_pos hM_pos]
                  _ = |(M : ℝ) * ((empiricalCount a ρ : ℝ) / M - (p a).toReal)| :=
                      (abs_mul _ _).symm
                  _ = |(empiricalCount a ρ : ℝ) - (M : ℝ) * (p a).toReal| := by
                      rw [mul_sub, mul_div_cancel₀ _ hM_pos.ne']
              linarith
            exact mul_le_mul_of_nonneg_right hmul (surprisal_nonneg p a)
          · simp
      _ = (M : ℝ) * (ε / Fintype.card α) *
            ∑ a : α, if a ∈ p.support then surprisal p a else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => by split_ifs <;> ring
      _ ≤ (M : ℝ) * strongAEPDelta p ε := by
          rw [hdelta_eq]
          have hle : (M : ℝ) * (ε / Fintype.card α) *
                (∑ a : α, if a ∈ p.support then surprisal p a else 0) =
              (M : ℝ) * (ε * ((∑ a : α, if a ∈ p.support then surprisal p a else 0) /
                Fintype.card α)) := by ring
          rw [hle]
          nlinarith
  have hbounds := abs_le.1 hdiff
  constructor
  · exact (surprisal_le_iff_mass_ge P ρ hsupp).1 (by linarith)
  · exact (le_surprisal_iff_mass_le P hsupp).1 (by linarith)

/-- Strong AEP cardinality bounds: for `ε > 0` and all sufficiently large `M`,
`(1 - ε) * 2 ^ (M * (H(p) - δ)) ≤ |stronglyTypicalSet p M ε| ≤ 2 ^ (M * (H(p) + δ))`. -/
theorem card_stronglyTypicalSet_bounds (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (1 - ε) * (2 : ℝ) ^ ((M : ℝ) * (entropy p - strongAEPDelta p ε)) ≤
        #(stronglyTypicalSet p M ε) ∧
      (#(stronglyTypicalSet p M ε) : ℝ) ≤
        (2 : ℝ) ^ ((M : ℝ) * (entropy p + strongAEPDelta p ε)) := by
  classical
  obtain ⟨M₀, hM₀⟩ := prob_stronglyTypicalSet_ge p hε
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM_ge : M ≥ M₀ := le_trans (le_max_left _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hM)
  set P := pi (fun _ : Fin M => p)
  set δ := strongAEPDelta p ε
  have hprob_ge : 1 - ε ≤ ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal := by
    rw [← toOuterMeasure_coe_finset_toReal]
    exact hM₀ M hM_ge
  have hprob_le : ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal P)
  constructor
  · have hup : ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal ≤
        (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - δ))) := by
      calc ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal
          ≤ ∑ _ρ ∈ stronglyTypicalSet p M ε, (2 : ℝ) ^ (-((M : ℝ) * (entropy p - δ))) :=
            sum_le_sum fun ρ hρ => (prob_bounds_of_mem_stronglyTypicalSet p hM_pos hε hρ).2
        _ = (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - δ))) := by
            rw [sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) * (entropy p - δ)) := Real.rpow_pos_of_pos two_pos _
    calc (1 - ε) * (2 : ℝ) ^ ((M : ℝ) * (entropy p - δ))
        ≤ (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p - δ))) *
            (2 : ℝ) ^ ((M : ℝ) * (entropy p - δ)) :=
          mul_le_mul_of_nonneg_right (hprob_ge.trans hup) hpos.le
      _ = (#(stronglyTypicalSet p M ε) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  · have hlo : (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + δ))) ≤
        ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal := by
      calc (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + δ)))
          = ∑ _ρ ∈ stronglyTypicalSet p M ε, (2 : ℝ) ^ (-((M : ℝ) * (entropy p + δ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ ρ ∈ stronglyTypicalSet p M ε, (P ρ).toReal :=
            sum_le_sum fun ρ hρ => (prob_bounds_of_mem_stronglyTypicalSet p hM_pos hε hρ).1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) * (entropy p + δ)) := Real.rpow_pos_of_pos two_pos _
    calc (#(stronglyTypicalSet p M ε) : ℝ)
        = (#(stronglyTypicalSet p M ε) : ℝ) * (2 : ℝ) ^ (-((M : ℝ) * (entropy p + δ))) *
            (2 : ℝ) ^ ((M : ℝ) * (entropy p + δ)) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ 1 * (2 : ℝ) ^ ((M : ℝ) * (entropy p + δ)) :=
          mul_le_mul_of_nonneg_right (hlo.trans hprob_le) hpos.le
      _ = (2 : ℝ) ^ ((M : ℝ) * (entropy p + δ)) := one_mul _

end StrongAEP

section EntropySplitting

/-- Jensen bound on a subset: `∑_{a ∈ S} negMulLog (w a) ≤ negMulLog (∑ w) + (∑ w) * log |S|`. -/
private theorem sum_negMulLog_le {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∑ a ∈ S, Real.negMulLog (w a) ≤
      Real.negMulLog (∑ a ∈ S, w a) + (∑ a ∈ S, w a) * Real.log #S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcard : (0 : ℝ) < #S := Nat.cast_pos.2 hne.card_pos
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => (#S : ℝ)⁻¹) (p := w) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) (fun a ha => hw a ha)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] at hmul
  set s := ∑ a ∈ S, w a
  have hs_nn : 0 ≤ s := sum_nonneg hw
  refine hmul.trans_eq ?_
  rcases hs_nn.eq_or_lt with hs0 | hspos
  · simp [← hs0]
  · simp only [Real.negMulLog]
    rw [Real.log_mul (inv_ne_zero hcard.ne') hspos.ne', Real.log_inv]
    field_simp [hcard.ne']
    ring

/-- Binary entropy in nats is at most `log 2`. -/
private theorem negMulLog_add_negMulLog_sub_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.negMulLog w + Real.negMulLog (1 - w) ≤ Real.log 2 := by
  have hj := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hw0)
    (Set.mem_Ici.2 (by linarith : 0 ≤ 1 - w))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have hmid : (1 / 2 : ℝ) * w + 1 / 2 * (1 - w) = (2 : ℝ)⁻¹ := by ring
  have hhalf : Real.negMulLog (2 : ℝ)⁻¹ = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  rw [hmid, hhalf] at hj
  linarith

/-- Entropy splitting inequality: for any finite PMF `q` and nonempty subset `B`, with tail
weight `W = ∑_{a ∉ B} q(a)`, we have `H(q) ≤ log₂ |B| + W · log₂ |Ω| + 1`. -/
theorem entropy_le_logb_card_add_tail_mul_logb_card_add_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : PMF Ω) (B : Finset Ω) (hB : B.Nonempty) :
    entropy q ≤
      Real.logb 2 #B + (∑ a ∈ Bᶜ, (q a).toReal) * Real.logb 2 (Fintype.card Ω) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set W := ∑ a ∈ Bᶜ, (q a).toReal
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsumB : ∑ a ∈ B, (q a).toReal = 1 - W := by
    have h := sum_add_sum_compl B (fun a => (q a).toReal)
    rw [sum_toReal q] at h
    linarith
  have hW1 : W ≤ 1 := by
    have hnn : 0 ≤ ∑ a ∈ B, (q a).toReal := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith
  have h1 := sum_negMulLog_le B (fun a => (q a).toReal) (fun _ _ => ENNReal.toReal_nonneg)
  have h2 := sum_negMulLog_le Bᶜ (fun a => (q a).toReal) (fun _ _ => ENNReal.toReal_nonneg)
  rw [hsumB] at h1
  have htot : ∑ a : Ω, Real.negMulLog (q a).toReal ≤
      Real.log 2 + (1 - W) * Real.log #B + W * Real.log #Bᶜ := by
    rw [← sum_add_sum_compl B (fun a => Real.negMulLog (q a).toReal)]
    linarith [negMulLog_add_negMulLog_sub_le hW0 hW1]
  have hlogB_nn : 0 ≤ Real.log #B := Real.log_nonneg (Nat.one_le_cast.2 hB.card_pos)
  have hlogBc_le : W * Real.log #Bᶜ ≤ W * Real.log (Fintype.card Ω) := by
    rcases Bᶜ.eq_empty_or_nonempty with hBc | hBc
    · simp [W, hBc]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.2 hBc.card_pos) (Nat.cast_le.2 (card_le_univ _))) hW0
  have h1mW : (1 - W) * Real.log #B ≤ Real.log #B := by nlinarith
  rw [entropy_eq_sum, Real.logb, Real.logb]
  rw [div_le_iff₀ hlog2]
  have hcomb : ∑ a : Ω, Real.negMulLog (q a).toReal ≤
      Real.log #B + W * Real.log (Fintype.card Ω) + Real.log 2 := by linarith
  calc ∑ a : Ω, Real.negMulLog (q a).toReal
      ≤ Real.log #B + W * Real.log (Fintype.card Ω) + Real.log 2 := hcomb
    _ = (Real.log #B / Real.log 2 + W * (Real.log (Fintype.card Ω) / Real.log 2) + 1) *
          Real.log 2 := by field_simp [hlog2.ne']

/-- Shannon entropy of a finite product PMF `pi p` is the sum of the component entropies. -/
theorem entropy_pi {κ : Type*} [Fintype κ] {β : κ → Type*} [∀ k, Finite (β k)]
    (p : ∀ k, PMF (β k)) :
    entropy (pi p) = ∑ k : κ, entropy (p k) := by
  classical
  let (k : κ) := Fintype.ofFinite (β k)
  rw [entropy_eq_sum_surprisal]
  have hsupp : ∑ ω : ∀ k, β k, (pi p ω).toReal * surprisal (pi p) ω =
      ∑ ω : ∀ k, β k, (pi p ω).toReal * ∑ k : κ, surprisal (p k) (ω k) := by
    refine sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ (pi p).support
    · rw [surprisal_pi p ω hω]
    · rw [((pi p).apply_eq_zero_iff ω).2 hω, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [hsupp, sum_pi_mul_sum]
  refine sum_congr rfl fun k _ => (entropy_eq_sum_surprisal (p k)).symm

end EntropySplitting

end CslibFrontier.Probability
