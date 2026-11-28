module

public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# KL-Divergence Shearer Inequality and Read-k Chernoff Bounds

This module proves the Kullback–Leibler divergence form of Shearer's lemma relative to a product
distribution and derives exponential concentration inequalities for read-`k` families of Boolean
functions of independent discrete random variables, under standard Lean axioms.

Given a product distribution `Q = Cslib.Probability.PMF.pi q` on a finite product space
`∀ j : ι, α j` and any distribution `P` with `P.support ⊆ Q.support`, if a finite family of
coordinate subsets `S : I → Finset ι` covers each coordinate `j : ι` at most `k` times, then

`∑ i, D(P_{S i} ‖ Q_{S i}) ≤ k * D(P ‖ Q)`.

For a read-`k` family of Boolean functions `X : I → (∀ j, α j) → Bool` where each `X i` depends
only on the coordinates in `S i`, conditioning `Q` on a tail event `E`, applying KL-Shearer,
data processing for KL divergence, and Jensen's inequality for `Cslib.Probability.binaryKL` yields
binary-KL, multiplicative, and additive tail bounds scaling with `1 / k` in the exponent.

## Main definitions

* `CslibFrontier.Probability.IsReadKFamily`: predicate stating that a family of functions of a
  tuple depends on coordinate subsets covering each input coordinate at most `k` times.

## Main results

* `CslibFrontier.Probability.sum_klSum_map_restrict_le_mul_klSum`: finite-sum KL-divergence
  Shearer inequality relative to a product distribution.
* `CslibFrontier.Probability.sum_klDiv_map_restrict_le_mul_klDiv`: KL-divergence Shearer
  inequality in terms of `InformationTheory.klDiv`.
* `CslibFrontier.Probability.card_mul_binaryKL_le_mul_log_inv_of_isReadKFamily`: core
  information-theoretic bound relating event probability to average marginal bias.
* `CslibFrontier.Probability.readK_lower_tail_binaryKL`: sharp binary-KL lower tail bound for a
  read-`k` family of Boolean random variables.
* `CslibFrontier.Probability.readK_lower_tail`: multiplicative read-`k` Chernoff lower tail
  bound `exp (-(δ ^ 2 * p * |I|) / (2 * k))`.
* `CslibFrontier.Probability.readK_lower_tail_add`,
  `CslibFrontier.Probability.readK_upper_tail_add`: additive Hoeffding-type lower and upper tail
  bounds `exp (-(2 * ε ^ 2 * |I|) / k)` for read-`k` families.
-/

public section

namespace CslibFrontier.Probability

open Finset InformationTheory MeasureTheory Cslib.Probability
open scoped BigOperators ENNReal

section KLShearer

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- Restriction of a product distribution `pi q` to a subset `s` of coordinates is the product
distribution on `↥s`. -/
private theorem pi_map_restrict [∀ j, Finite (α j)] (q : ∀ j, PMF (α j)) (s : Finset ι) :
    (Cslib.Probability.PMF.pi q).map s.restrict =
      Cslib.Probability.PMF.pi (fun j : ↥s => q j.1) := by
  classical
  let _ (j : ι) := Fintype.ofFinite (α j)
  ext y
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
  let e : (∀ j : ι, α j) ≃ (∀ j : ↥s, α j.1) × (∀ j : ↥sᶜ, α j.1) :=
    { toFun := fun x => (s.restrict x, sᶜ.restrict x)
      invFun := fun p j =>
        if hj : j ∈ s then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
      left_inv := fun x => by
        funext j
        by_cases hj : j ∈ s <;> simp [hj]
      right_inv := fun ⟨y₁, y₂⟩ => by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hj' : j ∉ s := Finset.mem_compl.mp hj
          simp [hj'] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · calc
      _ = ∑ y₂ : (∀ j : ↥sᶜ, α j.1),
            (∏ j : ↥s, q j.1 (y j)) * (∏ j : ↥sᶜ, q j.1 (y₂ j)) := by
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          have hres : s.restrict (e.symm (y, y₂)) = y :=
            funext fun ⟨j, hj⟩ => by simp [e, hj]
          rw [hres, ite_eq_left rfl, Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_prod_compl s]
          congr 1
          · rw [← Finset.prod_coe_sort s]
            exact Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [e, hj]
          · rw [← Finset.prod_coe_sort sᶜ]
            refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
            have hj' : j ∉ s := Finset.mem_compl.mp hj
            simp [e, hj']
      _ = (∏ j : ↥s, q j.1 (y j)) *
            ∑ y₂ : (∀ j : ↥sᶜ, α j.1), ∏ j : ↥sᶜ, q j.1 (y₂ j) := (Finset.mul_sum ..).symm
      _ = ∏ j : ↥s, q j.1 (y j) := by
          have hsum_compl :
              ∑ y₂ : (∀ j : ↥sᶜ, α j.1), ∏ j : ↥sᶜ, q j.1 (y₂ j) = 1 := by
            rw [← Fintype.prod_sum (fun (j : ↥sᶜ) (a : α j.1) => q j.1 a)]
            refine Finset.prod_eq_one fun j _ => ?_
            simpa only [tsum_fintype] using (q j.1).tsum_coe
          rw [hsum_compl, mul_one]
  · intro y₁ _ hy₁
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    have hres : s.restrict (e.symm (y₁, y₂)) = y₁ :=
      funext fun ⟨j, hj⟩ => by simp [e, hj]
    rw [hres, ite_eq_right (Ne.symm hy₁)]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Finite-sum KL divergence of `P.map s.restrict` from `(pi q).map s.restrict` decomposes as
sum of coordinate cross-entropies minus `(log 2) * entropy (P.map s.restrict)`. -/
private theorem sum_mul_log_div_map_restrict_eq [DecidableEq ι] [∀ j, Fintype (α j)]
    (P : PMF (∀ j, α j)) (q : ∀ j, PMF (α j))
    (hsupp : P.support ⊆ (Cslib.Probability.PMF.pi q).support) (s : Finset ι) :
    ∑ y, ((P.map s.restrict) y).toReal *
        Real.log (((P.map s.restrict) y).toReal /
          (((Cslib.Probability.PMF.pi q).map s.restrict) y).toReal) =
      (∑ j ∈ s, ∑ x, (P x).toReal * (-Real.log (q j (x j)).toReal)) -
        Real.log 2 * Cslib.Probability.PMF.entropy (P.map s.restrict) := by
  have hQ := pi_map_restrict q s
  rw [hQ]
  have hterm (y : ∀ j : ↥s, α j.1) :
      ((P.map s.restrict) y).toReal *
          Real.log (((P.map s.restrict) y).toReal /
            (Cslib.Probability.PMF.pi (fun j : ↥s => q j.1) y).toReal) =
        -Real.negMulLog ((P.map s.restrict) y).toReal +
          ((P.map s.restrict) y).toReal *
            ∑ j : ↥s, (-Real.log (q j.1 (y j)).toReal) := by
    by_cases hy : (P.map s.restrict) y = 0
    · simp [hy, Real.negMulLog]
    · have hy_supp : y ∈ (P.map s.restrict).support := (PMF.mem_support_iff _ _).mpr hy
      rw [PMF.support_map] at hy_supp
      obtain ⟨x, hx, rfl⟩ := hy_supp
      have hqx : ∀ j : ι, q j (x j) ≠ 0 := fun j =>
        (PMF.mem_support_iff _ _).mp
          ((Cslib.Probability.PMF.mem_support_pi_iff q x).mp (hsupp hx) j)
      have hqx_r : ∀ j : ↥s, (q j.1 (s.restrict x j)).toReal ≠ 0 := fun j =>
        ENNReal.toReal_ne_zero.mpr ⟨hqx j.1, PMF.apply_ne_top _ _⟩
      have hPy_r : ((P.map s.restrict) (s.restrict x)).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hy, PMF.apply_ne_top _ _⟩
      have hprod_r :
          (Cslib.Probability.PMF.pi (fun j : ↥s => q j.1) (s.restrict x)).toReal =
            ∏ j : ↥s, (q j.1 (s.restrict x j)).toReal := by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      rw [hprod_r, Real.log_div hPy_r (Finset.prod_ne_zero_iff.mpr fun j _ => hqx_r j),
        Real.log_prod fun j _ => hqx_r j, Real.negMulLog, Finset.sum_neg_distrib]
      ring
  have hsum_eq :
      ∑ y, ((P.map s.restrict) y).toReal *
          Real.log (((P.map s.restrict) y).toReal /
            (Cslib.Probability.PMF.pi (fun j : ↥s => q j.1) y).toReal) =
        -(∑ y, Real.negMulLog ((P.map s.restrict) y).toReal) +
          ∑ y, ((P.map s.restrict) y).toReal *
            ∑ j : ↥s, (-Real.log (q j.1 (y j)).toReal) := by
    rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hent :
      Real.log 2 * Cslib.Probability.PMF.entropy (P.map s.restrict) =
        ∑ y, Real.negMulLog ((P.map s.restrict) y).toReal := by
    rw [Cslib.Probability.PMF.entropy_eq_sum,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hcross :
      ∑ y, ((P.map s.restrict) y).toReal *
          ∑ j : ↥s, (-Real.log (q j.1 (y j)).toReal) =
        ∑ j ∈ s, ∑ x, (P x).toReal * (-Real.log (q j (x j)).toReal) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Cslib.Probability.PMF.sum_map_mul P s.restrict
      (fun y => -Real.log (q j.1 (y j)).toReal)
  rw [hsum_eq, hent, hcross]
  ring

/-- **KL-divergence Shearer inequality (finite-sum form)**: if `P.support ⊆ (pi q).support` and
each coordinate `j : ι` belongs to at most `k` subsets among `{S i | i : I}`, then the sum of
marginal KL divergences on `S i` is at most `k` times the KL divergence of `P` from `pi q`. -/
theorem sum_klSum_map_restrict_le_mul_klSum
    [DecidableEq ι] [∀ j, Fintype (α j)] {I : Type*} [Fintype I]
    (P : PMF (∀ j, α j)) (q : ∀ j, PMF (α j))
    (hsupp : P.support ⊆ (Cslib.Probability.PMF.pi q).support)
    (S : I → Finset ι) {k : ℕ}
    (hk : ∀ j : ι, #{i : I | j ∈ S i} ≤ k) :
    ∑ i : I, ∑ y, ((P.map (S i).restrict) y).toReal *
        Real.log (((P.map (S i).restrict) y).toReal /
          (((Cslib.Probability.PMF.pi q).map (S i).restrict) y).toReal) ≤
      (k : ℝ) * ∑ x, (P x).toReal *
        Real.log ((P x).toReal / (Cslib.Probability.PMF.pi q x).toReal) := by
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c (j : ι) : ℝ := ∑ x, (P x).toReal * (-Real.log (q j (x j)).toReal)
  let h (s : Finset ι) (j : ι) : ℝ :=
    Cslib.Probability.PMF.conditionalEntropy
      (P.map fun x => ((s.filter (· < j)).restrict x, x j))
  let d (j : ι) : ℝ := c j - Real.log 2 * h Finset.univ j
  have hd_nonneg (j : ι) : 0 ≤ d j := by
    have hsupp_j : (P.map fun x => x j).support ⊆ (q j).support := by
      intro a ha
      rw [PMF.support_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact (Cslib.Probability.PMF.mem_support_pi_iff q x).mp (hsupp hx) j
    have hgibbs := Cslib.Probability.PMF.sum_mul_log_div_nonneg hsupp_j
    have hsingle :
        ∑ a, ((P.map fun x => x j) a).toReal *
            Real.log (((P.map fun x => x j) a).toReal / (q j a).toReal) =
          c j - Real.log 2 * Cslib.Probability.PMF.entropy (P.map fun x => x j) := by
      have hterm (a : α j) :
          ((P.map fun x => x j) a).toReal *
              Real.log (((P.map fun x => x j) a).toReal / (q j a).toReal) =
            -Real.negMulLog ((P.map fun x => x j) a).toReal +
              ((P.map fun x => x j) a).toReal * (-Real.log (q j a).toReal) := by
        by_cases ha : (P.map fun x => x j) a = 0
        · simp [ha, Real.negMulLog]
        · have ha_r : ((P.map fun x => x j) a).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨ha, PMF.apply_ne_top _ _⟩
          have hqa : q j a ≠ 0 :=
            (PMF.mem_support_iff _ _).mp (hsupp_j ((PMF.mem_support_iff _ _).mpr ha))
          have hqa_r : (q j a).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨hqa, PMF.apply_ne_top _ _⟩
          rw [Real.log_div ha_r hqa_r, Real.negMulLog]
          ring
      have hsum_s :
          ∑ a, ((P.map fun x => x j) a).toReal *
              Real.log (((P.map fun x => x j) a).toReal / (q j a).toReal) =
            -(∑ a, Real.negMulLog ((P.map fun x => x j) a).toReal) +
              ∑ a, ((P.map fun x => x j) a).toReal * (-Real.log (q j a).toReal) := by
        rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
      have hent :
          Real.log 2 * Cslib.Probability.PMF.entropy (P.map fun x => x j) =
            ∑ a, Real.negMulLog ((P.map fun x => x j) a).toReal := by
        rw [Cslib.Probability.PMF.entropy_eq_sum, mul_div_cancel₀ _ hlog2.ne']
      have hcross :
          ∑ a, ((P.map fun x => x j) a).toReal * (-Real.log (q j a).toReal) = c j :=
        Cslib.Probability.PMF.sum_map_mul P (fun x => x j)
          (fun a => -Real.log (q j a).toReal)
      rw [hsum_s, hent, hcross]
      ring
    have hcond : h Finset.univ j ≤ Cslib.Probability.PMF.entropy (P.map fun x => x j) := by
      have hle := Cslib.Probability.PMF.conditionalEntropy_le_entropy_map_snd
        (P.map fun x => ((Finset.univ.filter (· < j)).restrict x, x j))
      rwa [PMF.map_comp] at hle
    have hmul :
        Real.log 2 * h Finset.univ j ≤
          Real.log 2 * Cslib.Probability.PMF.entropy (P.map fun x => x j) :=
      mul_le_mul_of_nonneg_left hcond hlog2.le
    dsimp only [d]
    linarith
  have hkl_univ :
      ∑ x, (P x).toReal * Real.log ((P x).toReal / (Cslib.Probability.PMF.pi q x).toReal) =
        ∑ j : ι, d j := by
    have hres := sum_mul_log_div_map_restrict_eq P q hsupp Finset.univ
    have heq :
        ∑ y, ((P.map (Finset.univ : Finset ι).restrict) y).toReal *
            Real.log (((P.map (Finset.univ : Finset ι).restrict) y).toReal /
              (((Cslib.Probability.PMF.pi q).map (Finset.univ : Finset ι).restrict) y).toReal) =
          ∑ x, (P x).toReal * Real.log ((P x).toReal / (Cslib.Probability.PMF.pi q x).toReal) := by
      let e : (∀ j : ι, α j) ≃ (∀ j : ↥(Finset.univ : Finset ι), α j.1) :=
        { toFun := Finset.univ.restrict
          invFun := fun y j => y ⟨j, Finset.mem_univ j⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((P.map e) (e x)).toReal *
          Real.log (((P.map e) (e x)).toReal /
            (((Cslib.Probability.PMF.pi q).map e) (e x)).toReal) = _
      rw [Cslib.Probability.PMF.map_apply_of_injective P e.injective x,
        Cslib.Probability.PMF.map_apply_of_injective _ e.injective x]
    rw [← heq, hres, Cslib.Probability.PMF.entropy_map_restrict_eq_sum]
    simp only [d, c, h, Finset.mul_sum, Finset.sum_sub_distrib]
  have hkl_sub (i : I) :
      ∑ y, ((P.map (S i).restrict) y).toReal *
          Real.log (((P.map (S i).restrict) y).toReal /
            (((Cslib.Probability.PMF.pi q).map (S i).restrict) y).toReal) ≤
        ∑ j ∈ S i, d j := by
    rw [sum_mul_log_div_map_restrict_eq P q hsupp (S i),
      Cslib.Probability.PMF.entropy_map_restrict_eq_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcond : h Finset.univ j ≤ h (S i) j :=
      Cslib.Probability.PMF.conditionalEntropy_map_restrict_le P
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) j
    have hmul := mul_le_mul_of_nonneg_left hcond hlog2.le
    dsimp only [d]
    linarith
  calc
    ∑ i : I, ∑ y, ((P.map (S i).restrict) y).toReal *
        Real.log (((P.map (S i).restrict) y).toReal /
          (((Cslib.Probability.PMF.pi q).map (S i).restrict) y).toReal)
      ≤ ∑ i : I, ∑ j ∈ S i, d j := Finset.sum_le_sum fun i _ => hkl_sub i
    _ = ∑ j : ι, (#{i : I | j ∈ S i} : ℝ) * d j := by
        rw [Finset.sum_comm' (t' := Finset.univ)
          (s' := fun j => Finset.univ.filter fun i => j ∈ S i) (by simp)]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : ι, (k : ℝ) * d j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (hd_nonneg j)
    _ = (k : ℝ) * ∑ j : ι, d j := (Finset.mul_sum ..).symm
    _ = (k : ℝ) * ∑ x, (P x).toReal *
          Real.log ((P x).toReal / (Cslib.Probability.PMF.pi q x).toReal) := by
        rw [hkl_univ]

/-- **KL-divergence Shearer inequality** (in terms of `InformationTheory.klDiv`): if `P` is a
distribution on a finite product space whose support lies in that of `pi q`, and subsets
`S : I → Finset ι` cover each coordinate at most `k` times, then
`∑ i, (klDiv (P_{S i}) ((pi q)_{S i})).toReal ≤ k * (klDiv P (pi q)).toReal`. -/
theorem sum_klDiv_map_restrict_le_mul_klDiv
    [DecidableEq ι] [∀ j, Finite (α j)] {I : Type*} [Fintype I]
    [∀ j, MeasurableSpace (α j)] [∀ j, MeasurableSingletonClass (α j)]
    (P : PMF (∀ j, α j)) (q : ∀ j, PMF (α j))
    (hsupp : P.support ⊆ (Cslib.Probability.PMF.pi q).support)
    (S : I → Finset ι) {k : ℕ}
    (hk : ∀ j : ι, #{i : I | j ∈ S i} ≤ k) :
    ∑ i : I, (klDiv (P.map (S i).restrict).toMeasure
        ((Cslib.Probability.PMF.pi q).map (S i).restrict).toMeasure).toReal ≤
      (k : ℝ) * (klDiv P.toMeasure (Cslib.Probability.PMF.pi q).toMeasure).toReal := by
  let _ (j : ι) := Fintype.ofFinite (α j)
  have hsupp_i (i : I) :
      (P.map (S i).restrict).support ⊆
        ((Cslib.Probability.PMF.pi q).map (S i).restrict).support := by
    intro y hy
    rw [PMF.support_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hsupp hx, rfl⟩
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp]
  have hsum_eq :
      ∑ i : I, (klDiv (P.map (S i).restrict).toMeasure
          ((Cslib.Probability.PMF.pi q).map (S i).restrict).toMeasure).toReal =
        ∑ i : I, ∑ y, ((P.map (S i).restrict) y).toReal *
          Real.log (((P.map (S i).restrict) y).toReal /
            (((Cslib.Probability.PMF.pi q).map (S i).restrict) y).toReal) :=
    Finset.sum_congr rfl fun i _ =>
      Cslib.Probability.PMF.toReal_klDiv_toMeasure (hsupp_i i)
  rw [hsum_eq]
  exact sum_klSum_map_restrict_le_mul_klSum P q hsupp S hk

end KLShearer

section ReadK

/-- A family of functions `X : I → (∀ j : ι, α j) → β` is a **read-`k` family** if there exist
coordinate subsets `S : I → Finset ι` such that each `X i` depends only on the coordinates in
`S i`, and every coordinate `j : ι` appears in at most `k` subsets `S i`. -/
def IsReadKFamily {I ι : Type*} {α : ι → Type*} {β : Type*}
    (k : ℕ) (X : I → (∀ j : ι, α j) → β) : Prop :=
  ∃ S : I → Finset ι,
    (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
    (∀ j : ι, ∀ T : Finset I, (∀ i ∈ T, j ∈ S i) → T.card ≤ k)

/-- Characterization of `IsReadKFamily` on a finite index set in terms of filter cardinalities. -/
theorem isReadKFamily_iff_card_filter {I ι : Type*} [Fintype I] [DecidableEq ι]
    {α : ι → Type*} {β : Type*} (k : ℕ) (X : I → (∀ j : ι, α j) → β) :
    IsReadKFamily k X ↔
      ∃ S : I → Finset ι,
        (∀ i x y, (∀ j ∈ S i, x j = y j) → X i x = X i y) ∧
        (∀ j : ι, #{i : I | j ∈ S i} ≤ k) := by
  constructor
  · rintro ⟨S, hdep, hread⟩
    exact ⟨S, hdep, fun j => hread j _ fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨S, hdep, hread⟩
    refine ⟨S, hdep, fun j T hT => ?_⟩
    calc T.card
        ≤ #{i : I | j ∈ S i} :=
          Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hT i hi⟩
      _ ≤ k := hread j

/-- Monotonicity of `IsReadKFamily` in the read bound `k`. -/
theorem IsReadKFamily.mono {I ι : Type*} {α : ι → Type*} {β : Type*}
    {k₁ k₂ : ℕ} {X : I → (∀ j : ι, α j) → β}
    (h : IsReadKFamily k₁ X) (hle : k₁ ≤ k₂) : IsReadKFamily k₂ X := by
  obtain ⟨S, hdep, hread⟩ := h
  exact ⟨S, hdep, fun j T hT => (hread j T hT).trans hle⟩

/-- Post-composing each function in a read-`k` family with an arbitrary map preserves the read-`k`
property. -/
theorem IsReadKFamily.comp {I ι : Type*} {α : ι → Type*} {β γ : Type*}
    {k : ℕ} {X : I → (∀ j : ι, α j) → β}
    (h : IsReadKFamily k X) (g : I → β → γ) :
    IsReadKFamily k (fun i x => g i (X i x)) := by
  obtain ⟨S, hdep, hread⟩ := h
  exact ⟨S, fun i x y hxy => congrArg (g i) (hdep i x y hxy), hread⟩

/-- Restricting a read-`k` family to a subset of indices via an injection preserves the read-`k`
property. -/
theorem IsReadKFamily.reindex {I I' ι : Type*} {α : ι → Type*} {β : Type*}
    {k : ℕ} {X : I → (∀ j : ι, α j) → β}
    (h : IsReadKFamily k X) {e : I' → I} (he : Function.Injective e) :
    IsReadKFamily k (fun i' => X (e i')) := by
  classical
  obtain ⟨S, hdep, hread⟩ := h
  refine ⟨fun i' => S (e i'), fun i' x y hxy => hdep (e i') x y hxy, fun j T hT => ?_⟩
  rw [← Finset.card_image_of_injective T he]
  refine hread j (T.image e) fun i hi => ?_
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
  exact hT i' hi'

private theorem klSum_bool_eq_binaryKL {r s : PMF Bool} (hsupp : r.support ⊆ s.support) :
    ∑ b : Bool, (r b).toReal * Real.log ((r b).toReal / (s b).toReal) =
      binaryKL (r true).toReal (s true).toReal := by
  have hr_sum : (r true).toReal + (r false).toReal = 1 := by
    simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal r
  have hs_sum : (s true).toReal + (s false).toReal = 1 := by
    simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal s
  have hr_false : (r false).toReal = 1 - (r true).toReal := by linarith
  have hs_false : (s false).toReal = 1 - (s true).toReal := by linarith
  have hs_nn : 0 ≤ (s true).toReal := ENNReal.toReal_nonneg
  have hs_le : (s true).toReal ≤ 1 := by
    have : 0 ≤ (s false).toReal := ENNReal.toReal_nonneg
    linarith
  rcases hs_nn.eq_or_lt with hs0 | hs0
  · have hst : s true = 0 := by
      have h0 : (s true).toReal = 0 := hs0.symm
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)
    have hrt : r true = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff s true).mp (hsupp ((PMF.mem_support_iff r true).mpr hne)) hst
    have hrt_r : (r true).toReal = 0 := by simp [hrt]
    have hrf_r : (r false).toReal = 1 := by linarith
    have hsf_r : (s false).toReal = 1 := by linarith
    rw [Fintype.sum_bool, ← hs0, hrt_r, hrf_r, hsf_r]
    simp [binaryKL_self]
  rcases hs_le.eq_or_lt with hs1 | hs1
  · have hsf_r : (s false).toReal = 0 := by linarith
    have hsf : s false = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hsf_r |>.resolve_right (PMF.apply_ne_top _ _)
    have hrf : r false = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff s false).mp (hsupp ((PMF.mem_support_iff r false).mpr hne)) hsf
    have hrf_r : (r false).toReal = 0 := by simp [hrf]
    have hrt_r : (r true).toReal = 1 := by linarith
    rw [Fintype.sum_bool, hs1, hrt_r, hrf_r, hsf_r]
    simp [binaryKL_self]
  rw [binaryKL_eq_mul_log hs0 hs1, Fintype.sum_bool, hr_false, hs_false]

variable {I ι : Type*} [Fintype I] [Fintype ι] {α : ι → Type*}

/-- **Core information-theoretic inequality for read-`k` families**: for any supported event `E`
under `Q = pi q` and any nonempty read-`k` family of Boolean functions `X : I → (∀ j, α j) → Bool`,
`|I| * binaryKL qBar pBar ≤ k * log (1 / Pr_Q[E])`, where `qBar` and `pBar` are the average
probabilities of `X i = true` under `Q.filter E` and `Q`, respectively. -/
theorem card_mul_binaryKL_le_mul_log_inv_of_isReadKFamily
    [∀ j, Finite (α j)] [Nonempty I]
    (q : ∀ j, PMF (α j)) {k : ℕ}
    (X : I → (∀ j : ι, α j) → Bool) (hX : IsReadKFamily k X)
    (E : Set (∀ j : ι, α j))
    (hE : ∃ x ∈ E, x ∈ (Cslib.Probability.PMF.pi q).support) :
    let Q := Cslib.Probability.PMF.pi q
    let P := Q.filter E hE
    let qBar := (∑ i : I, ((P.map (X i)) true).toReal) / Fintype.card I
    let pBar := (∑ i : I, ((Q.map (X i)) true).toReal) / Fintype.card I
    (Fintype.card I : ℝ) * binaryKL qBar pBar ≤
      (k : ℝ) * Real.log (1 / (Q.toOuterMeasure E).toReal) := by
  classical
  let _ (j : ι) := Fintype.ofFinite (α j)
  let Q := Cslib.Probability.PMF.pi q
  let P := Q.filter E hE
  obtain ⟨S, hdep, hread⟩ := (isReadKFamily_iff_card_filter k X).mp hX
  have hsupp : P.support ⊆ Q.support := by
    rw [PMF.support_filter]
    exact Set.inter_subset_right
  have hx₀ : ∀ j : ι, α j := fun j => ((q j).support_nonempty).choose
  let g (i : I) (y : ∀ j : ↥(S i), α j.1) : Bool :=
    X i (fun j => if hj : j ∈ S i then y ⟨j, hj⟩ else hx₀ j)
  have hg (i : I) (x : ∀ j, α j) : g i ((S i).restrict x) = X i x :=
    hdep i _ _ fun j hj => by simp [hj]
  have hmap_eq (R : PMF (∀ j, α j)) (i : I) :
      R.map (X i) = (R.map (S i).restrict).map (g i) := by
    rw [PMF.map_comp]
    exact congrArg (R.map) (funext fun x => (hg i x).symm)
  have hsupp_res (i : I) :
      (P.map (S i).restrict).support ⊆ (Q.map (S i).restrict).support := by
    intro y hy
    rw [PMF.support_map] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hsupp hx, rfl⟩
  have hsupp_X (i : I) : (P.map (X i)).support ⊆ (Q.map (X i)).support := by
    intro b hb
    rw [PMF.support_map] at hb ⊢
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨x, hsupp hx, rfl⟩
  have hdp (i : I) :
      binaryKL ((P.map (X i)) true).toReal ((Q.map (X i)) true).toReal ≤
        ∑ y, ((P.map (S i).restrict) y).toReal *
          Real.log (((P.map (S i).restrict) y).toReal /
            ((Q.map (S i).restrict) y).toReal) := by
    let : MeasurableSpace (∀ j : ↥(S i), α j.1) := ⊤
    let : MeasurableSingletonClass (∀ j : ↥(S i), α j.1) := ⟨fun _ => trivial⟩
    have hle := Cslib.Probability.PMF.klDiv_toMeasure_map_le
      (P.map (S i).restrict) (Q.map (S i).restrict) (g i)
    rw [← hmap_eq P i, ← hmap_eq Q i] at hle
    have hfin := Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr (hsupp_res i)
    have htoReal := ENNReal.toReal_mono hfin hle
    rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure (hsupp_X i),
      Cslib.Probability.PMF.toReal_klDiv_toMeasure (hsupp_res i),
      klSum_bool_eq_binaryKL (hsupp_X i)] at htoReal
    exact htoReal
  have hshearer := sum_klSum_map_restrict_le_mul_klSum P q hsupp S hread
  rw [Cslib.Probability.PMF.sum_mul_log_div_filter Q E hE] at hshearer
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let μ : Measure I := (PMF.uniformOfFintype I).toMeasure
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hint_eq (f : I → ℝ) :
      ∫ i, f i ∂μ = (∑ i : I, f i) / Fintype.card I := by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, inv_mul_eq_div, Finset.sum_div]
  have hqi_mem (i : I) : ((P.map (X i)) true).toReal ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hsum := Cslib.Probability.PMF.sum_toReal (P.map (X i))
    rw [Fintype.sum_bool] at hsum
    linarith [ENNReal.toReal_nonneg (a := (P.map (X i)) false)]
  have hpi_mem (i : I) : ((Q.map (X i)) true).toReal ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hsum := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
    rw [Fintype.sum_bool] at hsum
    linarith [ENNReal.toReal_nonneg (a := (Q.map (X i)) false)]
  have h0 (i : I) (hp0 : ((Q.map (X i)) true).toReal = 0) :
      ((P.map (X i)) true).toReal = 0 := by
    have hqt : (Q.map (X i)) true = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (PMF.apply_ne_top _ _)
    have hpt : (P.map (X i)) true = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff _ _).mp (hsupp_X i ((PMF.mem_support_iff _ _).mpr hne)) hqt
    simp [hpt]
  have h1 (i : I) (hp1 : ((Q.map (X i)) true).toReal = 1) :
      ((P.map (X i)) true).toReal = 1 := by
    have hsumQ := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
    have hsumP := Cslib.Probability.PMF.sum_toReal (P.map (X i))
    rw [Fintype.sum_bool] at hsumQ hsumP
    have hqf_r : ((Q.map (X i)) false).toReal = 0 := by linarith
    have hqf : (Q.map (X i)) false = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hqf_r |>.resolve_right (PMF.apply_ne_top _ _)
    have hpf : (P.map (X i)) false = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff _ _).mp (hsupp_X i ((PMF.mem_support_iff _ _).mpr hne)) hqf
    have hpf_r : ((P.map (X i)) false).toReal = 0 := by simp [hpf]
    linarith
  have hjensen := binaryKL_integral_le_integral (μ := μ)
    hqi_mem hpi_mem h0 h1
    (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
    Integrable.of_finite
  rw [hint_eq, hint_eq, hint_eq] at hjensen
  have hmul_jensen :
      (Fintype.card I : ℝ) *
        binaryKL ((∑ i : I, ((P.map (X i)) true).toReal) / Fintype.card I)
          ((∑ i : I, ((Q.map (X i)) true).toReal) / Fintype.card I) ≤
        ∑ i : I, binaryKL ((P.map (X i)) true).toReal ((Q.map (X i)) true).toReal := by
    have h' := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
    rwa [mul_div_cancel₀ _ hcard_pos.ne'] at h'
  exact hmul_jensen.trans ((Finset.sum_le_sum fun i _ => hdp i).trans hshearer)

private theorem sum_map_true_eq_expect_indicator [DecidableEq ι] [∀ j, Fintype (α j)]
    (R : PMF (∀ j, α j)) (X : I → (∀ j, α j) → Bool) :
    ∑ i : I, ((R.map (X i)) true).toReal =
      ∑ x, (R x).toReal * ∑ i : I, (if X i x then (1 : ℝ) else 0) := by
  have hcoord (i : I) :
      ((R.map (X i)) true).toReal =
        ∑ x, (R x).toReal * (if X i x then (1 : ℝ) else 0) := by
    have h := Cslib.Probability.PMF.sum_map_mul R (X i) (fun b => if b then (1 : ℝ) else 0)
    simpa [Fintype.sum_bool] using h
  simp_rw [hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem binaryKL_anti_left {q₁ q₂ p : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂p : q₂ ≤ p) (hp0 : 0 < p) (hp1 : p < 1) :
    binaryKL q₂ p ≤ binaryKL q₁ p := by
  rcases hq₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hq₂p with rfl | hq₂_lt
  · rw [binaryKL_self]
    exact binaryKL_nonneg ⟨hq₁, hq₁₂.trans (hq₂p.trans hp1.le)⟩ ⟨hp0.le, hp1.le⟩
  have hconv := convexOn_binaryKL (p := p) ⟨hp0.le, hp1.le⟩
  have hdenom : 0 < p - q₁ := by linarith
  set t : ℝ := (q₂ - q₁) / (p - q₁)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdenom.le
  have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  have hcomb : (1 - t) • q₁ + t • p = q₂ := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hle := hconv.2 ⟨hq₁, hq₁₂.trans (hq₂p.trans hp1.le)⟩ ⟨hp0.le, hp1.le⟩
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  dsimp only at hle
  rw [hcomb, binaryKL_self] at hle
  simp only [smul_eq_mul, mul_zero, add_zero] at hle
  have hnn : 0 ≤ binaryKL q₁ p :=
    binaryKL_nonneg ⟨hq₁, hq₁₂.trans (hq₂p.trans hp1.le)⟩ ⟨hp0.le, hp1.le⟩
  nlinarith

private theorem binaryKL_mono_right {q p₁ p₂ : ℝ}
    (hq0 : 0 ≤ q) (hqp₁ : q ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂1 : p₂ < 1) :
    binaryKL q p₁ ≤ binaryKL q p₂ := by
  rcases hqp₁.eq_or_lt with rfl | hqp₁_lt
  · rw [binaryKL_self]
    exact binaryKL_nonneg ⟨hq0, (hp₁₂.trans hp₂1.le)⟩ ⟨hq0.trans hp₁₂, hp₂1.le⟩
  have hp₁0 : 0 < p₁ := hq0.trans_lt hqp₁_lt
  have hp₂0 : 0 < p₂ := hp₁0.trans_le hp₁₂
  have hp₁1 : p₁ < 1 := hp₁₂.trans_lt hp₂1
  have hsub : binaryKL q p₂ - binaryKL q p₁ =
      q * Real.log (p₁ / p₂) + (1 - q) * Real.log ((1 - p₁) / (1 - p₂)) := by
    rw [binaryKL_eq_mul_log hp₁0 hp₁1, binaryKL_eq_mul_log hp₂0 hp₂1]
    have hq_term :
        q * Real.log (q / p₂) - q * Real.log (q / p₁) = q * Real.log (p₁ / p₂) := by
      rcases hq0.eq_or_lt with rfl | hqpos
      · simp
      · rw [Real.log_div hqpos.ne' hp₂0.ne', Real.log_div hqpos.ne' hp₁0.ne',
          Real.log_div hp₁0.ne' hp₂0.ne']
        ring
    have h1q_pos : 0 < 1 - q := by linarith
    have h1p1_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁1
    have h1p2_pos : 0 < 1 - p₂ := sub_pos.mpr hp₂1
    have h1q_term :
        (1 - q) * Real.log ((1 - q) / (1 - p₂)) - (1 - q) * Real.log ((1 - q) / (1 - p₁)) =
          (1 - q) * Real.log ((1 - p₁) / (1 - p₂)) := by
      rw [Real.log_div h1q_pos.ne' h1p2_pos.ne', Real.log_div h1q_pos.ne' h1p1_pos.ne',
        Real.log_div h1p1_pos.ne' h1p2_pos.ne']
      ring
    linarith
  have h1p2_pos : 0 < 1 - p₂ := sub_pos.mpr hp₂1
  have h1p1_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁1
  have hlog1 : 1 - p₂ / p₁ ≤ Real.log (p₁ / p₂) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp₂0 hp₁0)
    rw [Real.log_div hp₂0.ne' hp₁0.ne'] at h
    rw [Real.log_div hp₁0.ne' hp₂0.ne']
    linarith
  have hlog2 : 1 - (1 - p₂) / (1 - p₁) ≤ Real.log ((1 - p₁) / (1 - p₂)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1p2_pos h1p1_pos)
    rw [Real.log_div h1p2_pos.ne' h1p1_pos.ne'] at h
    rw [Real.log_div h1p1_pos.ne' h1p2_pos.ne']
    linarith
  have hcomb :
      q * (1 - p₂ / p₁) + (1 - q) * (1 - (1 - p₂) / (1 - p₁)) =
        (p₂ - p₁) * (p₁ - q) / (p₁ * (1 - p₁)) := by
    field_simp
    ring
  have hnn : 0 ≤ (p₂ - p₁) * (p₁ - q) / (p₁ * (1 - p₁)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hp₁₂) (sub_nonneg.mpr hqp₁))
      (mul_nonneg hp₁0.le h1p1_pos.le)
  have hle1 := mul_le_mul_of_nonneg_left hlog1 hq0
  have hle2 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 1 - q by linarith)
  linarith

private theorem sum_indicator_eq_card_of_forall_prob_one
    [∀ j, Finite (α j)] (q : ∀ j, PMF (α j)) (X : I → (∀ j : ι, α j) → Bool)
    (hall : ∀ i : I, (((Cslib.Probability.PMF.pi q).map (X i)) true).toReal = 1)
    {x : ∀ j : ι, α j} (hxQ : x ∈ (Cslib.Probability.PMF.pi q).support) :
    ∑ i : I, (if X i x then (1 : ℝ) else 0) = Fintype.card I := by
  have hXi (i : I) : X i x = true := by
    have hsumQ := Cslib.Probability.PMF.sum_toReal ((Cslib.Probability.PMF.pi q).map (X i))
    rw [Fintype.sum_bool, hall i] at hsumQ
    have hqf_r : (((Cslib.Probability.PMF.pi q).map (X i)) false).toReal = 0 := by linarith
    have hqf : ((Cslib.Probability.PMF.pi q).map (X i)) false = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hqf_r |>.resolve_right (PMF.apply_ne_top _ _)
    cases hval : X i x
    · exfalso
      have hmem : false ∈ ((Cslib.Probability.PMF.pi q).map (X i)).support := by
        rw [PMF.support_map]
        exact ⟨x, hxQ, hval⟩
      exact (PMF.mem_support_iff _ _).mp hmem hqf
    · rfl
  simp [hXi]

/-- **Sharp binary-KL lower tail bound for read-`k` families**: if `X : I → (∀ j, α j) → Bool`
is a read-`k` family (`k ≥ 1`) whose marginal probabilities satisfy `p ≤ Pr[X i = true]` for all
`i`, then for any `0 ≤ r ≤ p < 1`,
`Pr[∑ i, 𝟙(X i) ≤ r * |I|] ≤ exp (-(|I| * binaryKL r p) / k)`. -/
theorem readK_lower_tail_binaryKL
    [∀ j, Finite (α j)]
    (q : ∀ j, PMF (α j)) {k : ℕ} (hk : 1 ≤ k)
    (X : I → (∀ j : ι, α j) → Bool) (hX : IsReadKFamily k X)
    {p r : ℝ} (hr0 : 0 ≤ r) (hrp : r ≤ p) (hp1 : p < 1)
    (hmean : ∀ i : I, p ≤ (((Cslib.Probability.PMF.pi q).map (X i)) true).toReal) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
        {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ r * Fintype.card I}).toReal ≤
      Real.exp (-((Fintype.card I : ℝ) * binaryKL r p / k)) := by
  classical
  let _ (j : ι) := Fintype.ofFinite (α j)
  set Q := Cslib.Probability.PMF.pi q
  set E : Set (∀ j : ι, α j) :=
    {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ r * Fintype.card I}
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · calc (Q.toOuterMeasure E).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q E
      _ = Real.exp (-((Fintype.card I : ℝ) * binaryKL r p / k)) := by
          simp [Fintype.card_eq_zero]
  by_cases hE : ∃ x ∈ E, x ∈ Q.support
  · set P := Q.filter E hE
    have hcore := card_mul_binaryKL_le_mul_log_inv_of_isReadKFamily q X hX E hE
    dsimp only at hcore
    set qBar := (∑ i : I, ((P.map (X i)) true).toReal) / Fintype.card I
    set pBar := (∑ i : I, ((Q.map (X i)) true).toReal) / Fintype.card I
    have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    have hqBar_nn : 0 ≤ qBar :=
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hcard_pos.le
    have hqBar_le : qBar ≤ r := by
      rw [div_le_iff₀ hcard_pos, sum_map_true_eq_expect_indicator]
      refine (Finset.sum_le_sum fun x _ => ?_).trans_eq
        (by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal P, one_mul])
      by_cases hx : x ∈ P.support
      · have hxE : x ∈ E := by
          rw [PMF.support_filter] at hx
          exact hx.1
        exact mul_le_mul_of_nonneg_left hxE ENNReal.toReal_nonneg
      · simp [(PMF.apply_eq_zero_iff P x).mpr hx]
    have hpBar_ge : p ≤ pBar := by
      rw [le_div_iff₀ hcard_pos]
      calc p * Fintype.card I
          = ∑ _i : I, p := by simp [mul_comm]
        _ ≤ ∑ i : I, ((Q.map (X i)) true).toReal := Finset.sum_le_sum fun i _ => hmean i
    have hpBar_le : pBar ≤ 1 := by
      rw [div_le_one hcard_pos]
      calc ∑ i : I, ((Q.map (X i)) true).toReal
          ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
            rw [Fintype.sum_bool] at hs
            linarith [ENNReal.toReal_nonneg (a := (Q.map (X i)) false)]
        _ = Fintype.card I := by simp
    rcases hpBar_le.eq_or_lt with hpBar1 | hpBar_lt
    · exfalso
      obtain ⟨x, hxE, hxQ⟩ := hE
      have hall : ∀ i : I, ((Q.map (X i)) true).toReal = 1 := by
        have hsum_eq : ∑ i : I, (1 - ((Q.map (X i)) true).toReal) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have h := congrArg (· * (Fintype.card I : ℝ)) hpBar1
          rw [div_mul_cancel₀ _ hcard_pos.ne', one_mul] at h
          linarith
        have hnn : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ 1 - ((Q.map (X i)) true).toReal := by
          intro i _
          have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
          rw [Fintype.sum_bool] at hs
          linarith [ENNReal.toReal_nonneg (a := (Q.map (X i)) false)]
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq i (Finset.mem_univ i)
        linarith
      have hsum_x := sum_indicator_eq_card_of_forall_prob_one q X hall hxQ
      have hxE' : ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ r * Fintype.card I := hxE
      rw [hsum_x] at hxE'
      have hr1 : r < 1 := hrp.trans_lt hp1
      nlinarith
    · have hkl_le : binaryKL r p ≤ binaryKL qBar pBar := by
        rcases eq_or_lt_of_le (hr0.trans hrp) with hp0 | hp0
        · have hr_zero : r = 0 := le_antisymm (hrp.trans hp0.symm.le) hr0
          have hpBar0 : 0 ≤ pBar := (hr0.trans hrp).trans hpBar_ge
          rw [hr_zero, ← hp0, binaryKL_self]
          exact binaryKL_nonneg ⟨hqBar_nn, hqBar_le.trans (hrp.trans hp1.le)⟩
            ⟨hpBar0, hpBar_lt.le⟩
        · exact (binaryKL_anti_left hqBar_nn hqBar_le hrp hp0 hp1).trans
            (binaryKL_mono_right hqBar_nn (hqBar_le.trans hrp) hpBar_ge hpBar_lt)
      have hprob_pos : 0 < (Q.toOuterMeasure E).toReal :=
        (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Q E).mpr hE
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
      have hlog_bound :
          (Fintype.card I : ℝ) * binaryKL r p ≤
            (k : ℝ) * Real.log (1 / (Q.toOuterMeasure E).toReal) :=
        (mul_le_mul_of_nonneg_left hkl_le hcard_pos.le).trans hcore
      have hlog_neg :
          Real.log (Q.toOuterMeasure E).toReal ≤
            -((Fintype.card I : ℝ) * binaryKL r p / k) := by
        rw [one_div, Real.log_inv] at hlog_bound
        rw [le_neg, div_le_iff₀ hk_pos]
        linarith
      calc (Q.toOuterMeasure E).toReal
          = Real.exp (Real.log (Q.toOuterMeasure E).toReal) := (Real.exp_log hprob_pos).symm
        _ ≤ Real.exp (-((Fintype.card I : ℝ) * binaryKL r p / k)) :=
            Real.exp_le_exp.mpr hlog_neg
  · have hzero : (Q.toOuterMeasure E).toReal = 0 := by
      have hle : (Q.toOuterMeasure E).toReal ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hE ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Q E).mp hpos)
      exact le_antisymm hle ENNReal.toReal_nonneg
    rw [hzero]
    exact (Real.exp_pos _).le

/-- **Multiplicative read-`k` Chernoff lower tail bound**: if `X : I → (∀ j, α j) → Bool` is a
read-`k` family (`k ≥ 1`) with `p ≤ Pr[X i = true]` for all `i`, then for any `δ ∈ [0, 1]`,
`Pr[∑ i, 𝟙(X i) ≤ (1 - δ) * p * |I|] ≤ exp (-(δ ^ 2 * p * |I|) / (2 * k))`. -/
theorem readK_lower_tail
    [∀ j, Finite (α j)]
    (q : ∀ j, PMF (α j)) {k : ℕ} (hk : 1 ≤ k)
    (X : I → (∀ j : ι, α j) → Bool) (hX : IsReadKFamily k X)
    {p δ : ℝ} (hp0 : 0 ≤ p) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmean : ∀ i : I, p ≤ (((Cslib.Probability.PMF.pi q).map (X i)) true).toReal) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
        {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (1 - δ) * p * Fintype.card I}).toReal ≤
      Real.exp (-(δ ^ 2 * p * Fintype.card I / (2 * k))) := by
  classical
  set Q := Cslib.Probability.PMF.pi q
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · calc (Q.toOuterMeasure _).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q _
      _ = Real.exp (-(δ ^ 2 * p * Fintype.card I / (2 * k))) := by simp [Fintype.card_eq_zero]
  rcases hp0.eq_or_lt with rfl | hp_pos
  · calc (Q.toOuterMeasure _).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q _
      _ = Real.exp (-(δ ^ 2 * 0 * Fintype.card I / (2 * k))) := by simp
  have hp_le_one : p ≤ 1 := by
    obtain ⟨i₀⟩ := hNonempty
    have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i₀))
    rw [Fintype.sum_bool] at hs
    linarith [hmean i₀, ENNReal.toReal_nonneg (a := (Q.map (X i₀)) false)]
  rcases hp_le_one.eq_or_lt with rfl | hp1
  · rcases hδ0.eq_or_lt with rfl | hδ_pos
    · calc (Q.toOuterMeasure _).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q _
        _ = Real.exp (-(0 ^ 2 * 1 * Fintype.card I / (2 * k))) := by simp
    · set E : Set (∀ j : ι, α j) :=
        {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (1 - δ) * 1 * Fintype.card I}
      have hno : ¬ ∃ x ∈ E, x ∈ Q.support := by
        rintro ⟨x, hxE, hxQ⟩
        have hall (i : I) : ((Q.map (X i)) true).toReal = 1 := by
          have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
          rw [Fintype.sum_bool] at hs
          linarith [hmean i, ENNReal.toReal_nonneg (a := (Q.map (X i)) false)]
        have hsum_x := sum_indicator_eq_card_of_forall_prob_one q X hall hxQ
        have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
        have hxE' : ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (1 - δ) * 1 * Fintype.card I := hxE
        rw [hsum_x] at hxE'
        nlinarith
      have hzero : (Q.toOuterMeasure E).toReal = 0 := by
        have hle : (Q.toOuterMeasure E).toReal ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact hno ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Q E).mp hpos)
        exact le_antisymm hle ENNReal.toReal_nonneg
      rw [hzero]
      exact (Real.exp_pos _).le
  have hr0 : 0 ≤ (1 - δ) * p := mul_nonneg (sub_nonneg.mpr hδ1) hp_pos.le
  have hrp : (1 - δ) * p ≤ p := by nlinarith
  have hbin := readK_lower_tail_binaryKL q hk X hX hr0 hrp hp1 hmean
  refine hbin.trans (Real.exp_le_exp.mpr ?_)
  have hbern := sub_sq_div_two_mul_le_binaryKL hr0 hrp hp_pos hp1
  have hsimp : (p - (1 - δ) * p) ^ 2 / (2 * p) = δ ^ 2 * p / 2 := by
    field_simp
    ring
  rw [hsimp] at hbern
  have hcard_nn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [neg_le_neg_iff]
  calc δ ^ 2 * p * Fintype.card I / (2 * k)
      = (Fintype.card I : ℝ) * (δ ^ 2 * p / 2) / k := by ring
    _ ≤ (Fintype.card I : ℝ) * binaryKL ((1 - δ) * p) p / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbern hcard_nn) hk_pos.le

/-- **Additive Hoeffding-type lower tail bound for read-`k` families**: if
`X : I → (∀ j, α j) → Bool` is a read-`k` family (`k ≥ 1`) with `p ≤ Pr[X i = true]` for all `i`,
then for any `ε ≥ 0` with `ε ≤ p`,
`Pr[∑ i, 𝟙(X i) ≤ (p - ε) * |I|] ≤ exp (-(2 * ε ^ 2 * |I|) / k)`. -/
theorem readK_lower_tail_add
    [∀ j, Finite (α j)]
    (q : ∀ j, PMF (α j)) {k : ℕ} (hk : 1 ≤ k)
    (X : I → (∀ j : ι, α j) → Bool) (hX : IsReadKFamily k X)
    {p ε : ℝ} (hε0 : 0 ≤ ε) (hεp : ε ≤ p)
    (hmean : ∀ i : I, p ≤ (((Cslib.Probability.PMF.pi q).map (X i)) true).toReal) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
        {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (p - ε) * Fintype.card I}).toReal ≤
      Real.exp (-(2 * ε ^ 2 * Fintype.card I / k)) := by
  classical
  set Q := Cslib.Probability.PMF.pi q
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · calc (Q.toOuterMeasure _).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q _
      _ = Real.exp (-(2 * ε ^ 2 * Fintype.card I / k)) := by simp [Fintype.card_eq_zero]
  rcases hε0.eq_or_lt with rfl | hε_pos
  · calc (Q.toOuterMeasure _).toReal ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one Q _
      _ = Real.exp (-(2 * 0 ^ 2 * Fintype.card I / k)) := by simp
  have hp_pos : 0 < p := hε_pos.trans_le hεp
  have hp_le_one : p ≤ 1 := by
    obtain ⟨i₀⟩ := hNonempty
    have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i₀))
    rw [Fintype.sum_bool] at hs
    linarith [hmean i₀, ENNReal.toReal_nonneg (a := (Q.map (X i₀)) false)]
  rcases hp_le_one.eq_or_lt with rfl | hp1
  · set E : Set (∀ j : ι, α j) :=
      {x | ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (1 - ε) * Fintype.card I}
    have hno : ¬ ∃ x ∈ E, x ∈ Q.support := by
      rintro ⟨x, hxE, hxQ⟩
      have hall (i : I) : ((Q.map (X i)) true).toReal = 1 := by
        have hs := Cslib.Probability.PMF.sum_toReal (Q.map (X i))
        rw [Fintype.sum_bool] at hs
        linarith [hmean i, ENNReal.toReal_nonneg (a := (Q.map (X i)) false)]
      have hsum_x := sum_indicator_eq_card_of_forall_prob_one q X hall hxQ
      have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
      have hxE' : ∑ i : I, (if X i x then (1 : ℝ) else 0) ≤ (1 - ε) * Fintype.card I := hxE
      rw [hsum_x] at hxE'
      nlinarith
    have hzero : (Q.toOuterMeasure E).toReal = 0 := by
      have hle : (Q.toOuterMeasure E).toReal ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hno ((Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Q E).mp hpos)
      exact le_antisymm hle ENNReal.toReal_nonneg
    rw [hzero]
    exact (Real.exp_pos _).le
  have hr0 : 0 ≤ p - ε := sub_nonneg.mpr hεp
  have hrp : p - ε ≤ p := by linarith
  have hbin := readK_lower_tail_binaryKL q hk X hX hr0 hrp hp1 hmean
  refine hbin.trans (Real.exp_le_exp.mpr ?_)
  have hpinsker :=
    two_mul_sq_le_binaryKL (q := p - ε) (p := p) ⟨hr0, hrp.trans hp1.le⟩ hp_pos hp1
  have hsq : (p - ε - p) ^ 2 = ε ^ 2 := by ring
  rw [hsq] at hpinsker
  have hcard_nn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [neg_le_neg_iff]
  calc 2 * ε ^ 2 * Fintype.card I / k
      = (Fintype.card I : ℝ) * (2 * ε ^ 2) / k := by ring
    _ ≤ (Fintype.card I : ℝ) * binaryKL (p - ε) p / k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpinsker hcard_nn) hk_pos.le

/-- **Additive Hoeffding-type upper tail bound for read-`k` families**: if
`X : I → (∀ j, α j) → Bool` is a read-`k` family (`k ≥ 1`) with `Pr[X i = true] ≤ p` for all `i`,
then for any `ε ≥ 0` with `p + ε ≤ 1`,
`Pr[∑ i, 𝟙(X i) ≥ (p + ε) * |I|] ≤ exp (-(2 * ε ^ 2 * |I|) / k)`. -/
theorem readK_upper_tail_add
    [∀ j, Finite (α j)]
    (q : ∀ j, PMF (α j)) {k : ℕ} (hk : 1 ≤ k)
    (X : I → (∀ j : ι, α j) → Bool) (hX : IsReadKFamily k X)
    {p ε : ℝ} (hε0 : 0 ≤ ε) (hpε : p + ε ≤ 1)
    (hmean : ∀ i : I, (((Cslib.Probability.PMF.pi q).map (X i)) true).toReal ≤ p) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
        {x | (p + ε) * Fintype.card I ≤ ∑ i : I, (if X i x then (1 : ℝ) else 0)}).toReal ≤
      Real.exp (-(2 * ε ^ 2 * Fintype.card I / k)) := by
  classical
  let X' : I → (∀ j : ι, α j) → Bool := fun i x => !(X i x)
  have hX' : IsReadKFamily k X' := hX.comp (fun _ b => !b)
  have hmean' (i : I) :
      1 - p ≤ (((Cslib.Probability.PMF.pi q).map (X' i)) true).toReal := by
    have hmap : ((Cslib.Probability.PMF.pi q).map (X' i)) true =
        ((Cslib.Probability.PMF.pi q).map (X i)) false := by
      have hcomp :
          (Cslib.Probability.PMF.pi q).map (X' i) =
            ((Cslib.Probability.PMF.pi q).map (X i)).map Bool.not := by
        rw [PMF.map_comp]
        rfl
      rw [hcomp]
      let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
      exact Cslib.Probability.PMF.map_equiv_apply
        ((Cslib.Probability.PMF.pi q).map (X i)) eNot true
    rw [hmap]
    have hs := Cslib.Probability.PMF.sum_toReal ((Cslib.Probability.PMF.pi q).map (X i))
    rw [Fintype.sum_bool] at hs
    linarith [hmean i]
  have hset :
      {x | (p + ε) * Fintype.card I ≤ ∑ i : I, (if X i x then (1 : ℝ) else 0)} =
        {x | ∑ i : I, (if X' i x then (1 : ℝ) else 0) ≤ (1 - p - ε) * Fintype.card I} := by
    ext x
    simp only [Set.mem_ofPred_eq, X']
    have hsum :
        (∑ i : I, (if !(X i x) then (1 : ℝ) else 0)) +
          (∑ i : I, (if X i x then (1 : ℝ) else 0)) = Fintype.card I := by
      rw [← Finset.sum_add_distrib]
      have hpt (i : I) :
          (if !(X i x) then (1 : ℝ) else 0) + (if X i x then (1 : ℝ) else 0) = 1 := by
        cases X i x <;> norm_num
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact readK_lower_tail_add q hk X' hX' hε0 (by linarith) hmean'

end ReadK

end CslibFrontier.Probability
