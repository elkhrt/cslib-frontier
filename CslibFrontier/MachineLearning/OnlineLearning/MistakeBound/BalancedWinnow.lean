module

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Winnow and Expanded-Winnow in the Mistake-Bound Model

This module formalizes generic **Balanced Winnow** and its signed-monomial instantiation
**Expanded-Winnow** in the realizable online mistake-bound learning framework.

Given any finite feature index type `ι` and bounded feature map `φ : α → ι → ℝ` satisfying
`∀ x i, |φ x i| ≤ 1`, Balanced Winnow maintains positive weights initialized to `1` and applies
multiplicative updates `w i ↦ w i * (1 + η * signVal y * φ x i)` on mistakes. Whenever a
probability distribution `u : ι → ℝ` separates the example sequence with margin `γ ∈ (0, 1]`,
choosing learning rate `η = γ / 4` yields the relative-potential mistake bound
`8 * log |ι| / γ^2` (`mistakes_balancedWinnow_le`).

Instantiating Balanced Winnow on the `2 * ∑_{j ≤ d} C(n, j) ≤ 2 * (n + 1)^d` signed multilinear
monomial features of degree at most `d` (`MonomialFeature n d`) yields Expanded-Winnow
(`expandedWinnow`), which learns any concept class on a domain `S ⊆ {0, 1}^n` representable by
integer polynomial threshold functions of degree at most `d` and `ℓ₁`-weight at most `W ≥ 1` with
mistake bound at most `⌊8 * W^2 * (d * log (n + 1) + log 2)⌋` (`expandedWinnow_mistakeBound`).

## Main definitions

* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.bwScore`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.bwPredict`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.bwStep`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.bwWeight`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.balancedWinnow`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.MonomialFeature`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.monomialFeatureMap`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.expandedWinnow`

## Main results

* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.mistakes_balancedWinnow_le`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.card_monomialFeature_le`
* `CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.expandedWinnow_mistakeBound`
-/

public section

namespace CslibFrontier.MachineLearning.OnlineLearning.MistakeBound

open Cslib Cslib.BitString Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)
open Finset

/-! ### Generic Balanced Winnow -/

section BalancedWinnow

variable {α ι : Type*} [Fintype ι]

/-- Linear score `∑ i, w i * φ x i` of Balanced Winnow. -/
noncomputable def bwScore (φ : α → ι → ℝ) (w : ι → ℝ) (x : α) : ℝ :=
  ∑ i : ι, w i * φ x i

/-- Balanced Winnow prediction: predicts `false` (sign `+1`) iff score `> 0`, and `true`
(sign `-1`) iff score `≤ 0`. -/
noncomputable def bwPredict (φ : α → ι → ℝ) (w : ι → ℝ) (x : α) : Bool :=
  decide (bwScore φ w x ≤ 0)

/-- Multiplicative linear update step of Balanced Winnow: keeps `w` if the prediction is correct,
and otherwise updates `w i ↦ w i * (1 + η * signVal y * φ x i)`. -/
noncomputable def bwStep (φ : α → ι → ℝ) (η : ℝ) (w : ι → ℝ) (p : α × Bool) : ι → ℝ :=
  if bwPredict φ w p.1 = p.2 then w
  else fun i => w i * (1 + η * signVal p.2 * φ p.1 i)

/-- Balanced Winnow weights after history `h`, starting from all ones. -/
noncomputable def bwWeight (φ : α → ι → ℝ) (η : ℝ) (h : List (α × Bool)) : ι → ℝ :=
  h.foldl (bwStep φ η) fun _ => 1

/-- Balanced Winnow as a deterministic `OnlineLearner α Bool`. -/
noncomputable def balancedWinnow (φ : α → ι → ℝ) (η : ℝ) : OnlineLearner α Bool :=
  fun h x => bwPredict φ (bwWeight φ η h) x

private theorem bwWeight_append_singleton (φ : α → ι → ℝ) (η : ℝ) (h : List (α × Bool))
    (p : α × Bool) :
    bwWeight φ η (h ++ [p]) = bwStep φ η (bwWeight φ η h) p := by
  simp [bwWeight, List.foldl_append]

private theorem log_one_add_ge_sub_two_sq {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
  have h1t : (1 / 2 : ℝ) ≤ 1 + t := by linarith
  have hpos : 0 < 1 + t := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hge : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := by linarith
  have hdiff : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      field_simp [hpos.ne']
      ring
    rw [heq, le_div_iff₀ hpos]
    nlinarith
  exact hdiff.trans hge

private theorem bwStep_pos {φ : α → ι → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hφ : ∀ x i, |φ x i| ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (p : α × Bool) (i : ι) :
    0 < bwStep φ η w p i := by
  unfold bwStep
  split_ifs
  · exact hw i
  · have hmul : |η * signVal p.2 * φ p.1 i| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
      exact (mul_le_of_le_one_right hη0 (hφ p.1 i)).trans hη
    have hfac : 0 < 1 + η * signVal p.2 * φ p.1 i := by linarith [(abs_le.mp hmul).1]
    exact mul_pos (hw i) hfac

private theorem bwWeight_pos {φ : α → ι → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hφ : ∀ x i, |φ x i| ≤ 1) (h : List (α × Bool)) (i : ι) :
    0 < bwWeight φ η h i := by
  induction h using List.reverseRecOn generalizing i with
  | nil => simp [bwWeight]
  | append_singleton h p ih =>
    rw [bwWeight_append_singleton]
    exact bwStep_pos hη0 hη hφ ih p i

private theorem signVal_mul_bwScore_nonpos_of_mistake {φ : α → ι → ℝ} {w : ι → ℝ} {x : α}
    {y : Bool} (hmis : bwPredict φ w x ≠ y) :
    signVal y * bwScore φ w x ≤ 0 := by
  unfold bwPredict at hmis
  cases y with
  | false =>
    simp only [signVal_false, one_mul]
    by_contra hgt
    push Not at hgt
    have : decide (bwScore φ w x ≤ 0) = false := decide_eq_false (not_le.mpr hgt)
    exact hmis this
  | true =>
    simp only [signVal_true, neg_one_mul]
    by_contra hgt
    push Not at hgt
    have : decide (bwScore φ w x ≤ 0) = true := decide_eq_true (by linarith)
    exact hmis this

private theorem bw_invariant [Nonempty ι] {φ : α → ι → ℝ} {η γ : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) (hφ : ∀ x i, |φ x i| ≤ 1)
    {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : ι, u i = 1)
    (h S : List (α × Bool)) (hmargin : ∀ p ∈ S, γ ≤ signVal p.2 * ∑ i : ι, u i * φ p.1 i) :
    Real.log (∑ i : ι, bwWeight φ η (h ++ S) i) -
      ∑ i : ι, u i * Real.log (bwWeight φ η (h ++ S) i) ≤
    (Real.log (∑ i : ι, bwWeight φ η h i) - ∑ i : ι, u i * Real.log (bwWeight φ η h i)) -
      (mistakesFrom (balancedWinnow φ η) h S : ℝ) * (η * γ - 2 * η ^ 2) := by
  induction S generalizing h with
  | nil => simp
  | cons p S ih =>
    obtain ⟨x, y⟩ := p
    have ih' := ih (h ++ [(x, y)]) (fun q hq => hmargin q (List.mem_cons_of_mem _ hq))
    have hm := hmargin (x, y) List.mem_cons_self
    rw [show h ++ (x, y) :: S = (h ++ [(x, y)]) ++ S by simp]
    rw [mistakesFrom_cons]
    rw [bwWeight_append_singleton] at ih'
    set w := bwWeight φ η h
    have hw : ∀ i, 0 < w i := bwWeight_pos hη0 hη hφ h
    have hsum_pos : 0 < ∑ i : ι, w i :=
      Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    by_cases hc : bwPredict φ w x = y
    · have hstep : bwStep φ η w (x, y) = w := by simp [bwStep, hc]
      rw [hstep] at ih'
      have hpred : balancedWinnow φ η h x = y := hc
      simpa [hpred] using ih'
    · have hpred : balancedWinnow φ η h x ≠ y := hc
      have hstep : bwStep φ η w (x, y) = fun i => w i * (1 + η * signVal y * φ x i) := by
        simp [bwStep, hc]
      rw [hstep] at ih'
      have hsum_le : ∑ i : ι, w i * (1 + η * signVal y * φ x i) ≤ ∑ i : ι, w i := by
        have hrew : ∑ i : ι, w i * (1 + η * signVal y * φ x i) =
            (∑ i : ι, w i) + η * (signVal y * bwScore φ w x) := by
          unfold bwScore
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        have hmis := signVal_mul_bwScore_nonpos_of_mistake hc
        nlinarith
      have hsum'_pos : 0 < ∑ i : ι, w i * (1 + η * signVal y * φ x i) :=
        Finset.sum_pos (fun i _ => by
          have := bwStep_pos hη0 hη hφ hw (x, y) i
          simpa [hstep] using this) Finset.univ_nonempty
      have hlog_sum : Real.log (∑ i : ι, w i * (1 + η * signVal y * φ x i)) ≤
          Real.log (∑ i : ι, w i) := Real.log_le_log hsum'_pos hsum_le
      have hlog_u : ∑ i : ι, u i * Real.log (w i) + (η * γ - 2 * η ^ 2) ≤
          ∑ i : ι, u i * Real.log (w i * (1 + η * signVal y * φ x i)) := by
        have hsplit : ∑ i : ι, u i * Real.log (w i * (1 + η * signVal y * φ x i)) =
            (∑ i : ι, u i * Real.log (w i)) +
              ∑ i : ι, u i * Real.log (1 + η * signVal y * φ x i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfac : 0 < 1 + η * signVal y * φ x i := by
            have hmul : |η * signVal y * φ x i| ≤ 1 / 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
              exact (mul_le_of_le_one_right hη0 (hφ x i)).trans hη
            linarith [(abs_le.mp hmul).1]
          rw [Real.log_mul (hw i).ne' hfac.ne', mul_add]
        rw [hsplit]
        have hterm : ∑ i : ι, u i * (η * signVal y * φ x i - 2 * η ^ 2) ≤
            ∑ i : ι, u i * Real.log (1 + η * signVal y * φ x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
          set t := η * signVal y * φ x i
          have ht_abs : |t| ≤ 1 / 2 := by
            simp only [t, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
            exact (mul_le_of_le_one_right hη0 (hφ x i)).trans hη
          have hlog := log_one_add_ge_sub_two_sq (abs_le.mp ht_abs).1
          have ht_sq : t ^ 2 ≤ η ^ 2 := by
            have habs_t : |t| ≤ η := by
              simp only [t, abs_mul, abs_of_nonneg hη0, abs_signVal, mul_one]
              exact mul_le_of_le_one_right hη0 (hφ x i)
            rw [← sq_abs t]
            exact pow_le_pow_left₀ (abs_nonneg t) habs_t 2
          linarith
        have hlin : ∑ i : ι, u i * (η * signVal y * φ x i - 2 * η ^ 2) =
            η * (signVal y * ∑ i : ι, u i * φ x i) - 2 * η ^ 2 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu1, one_mul]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hmarg : η * γ ≤ η * (signVal y * ∑ i : ι, u i * φ x i) :=
          mul_le_mul_of_nonneg_left hm hη0
        linarith
      simp only [hpred, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith

/-- Balanced Winnow mistake bound: if a probability vector `u` over `ι` separates every example
`(x, y) ∈ S` with margin `γ ∈ (0, 1]` under bounded features `|φ x i| ≤ 1`, then Balanced Winnow
with learning rate `η = γ / 4` makes at most `8 * log |ι| / γ^2` mistakes on `S`. -/
theorem mistakes_balancedWinnow_le [Nonempty ι] {φ : α → ι → ℝ} {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hφ : ∀ x i, |φ x i| ≤ 1)
    {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i : ι, u i = 1)
    (S : List (α × Bool)) (hmargin : ∀ p ∈ S, γ ≤ signVal p.2 * ∑ i : ι, u i * φ p.1 i) :
    (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) ≤ 8 * Real.log (Fintype.card ι) / γ ^ 2 := by
  have hη0 : 0 ≤ γ / 4 := by linarith
  have hη : γ / 4 ≤ 1 / 2 := by linarith
  have hinv := bw_invariant hη0 hη hφ hu0 hu1 [] S hmargin
  simp only [List.nil_append] at hinv
  have hinit : Real.log (∑ i : ι, bwWeight φ (γ / 4) [] i) -
      ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) [] i) = Real.log (Fintype.card ι) := by
    simp [bwWeight]
  rw [hinit] at hinv
  have hpot_nn : 0 ≤ Real.log (∑ i : ι, bwWeight φ (γ / 4) S i) -
      ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i) := by
    have hw : ∀ i, 0 < bwWeight φ (γ / 4) S i := bwWeight_pos hη0 hη hφ S
    have hsum_le : ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i) ≤
        Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by
      calc ∑ i : ι, u i * Real.log (bwWeight φ (γ / 4) S i)
          ≤ ∑ i : ι, u i * Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hu0 i)
            refine Real.log_le_log (hw i) ?_
            exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
        _ = (∑ i : ι, u i) * Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := (Finset.sum_mul ..).symm
        _ = Real.log (∑ j : ι, bwWeight φ (γ / 4) S j) := by rw [hu1, one_mul]
    linarith
  have hrate : (γ / 4) * γ - 2 * (γ / 4) ^ 2 = γ ^ 2 / 8 := by ring
  rw [hrate] at hinv
  change (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) ≤ _
  rw [le_div_iff₀ (by positivity)]
  have h1 : (mistakes (balancedWinnow φ (γ / 4)) S : ℝ) * (γ ^ 2 / 8) ≤
      Real.log (Fintype.card ι) := by
    change (mistakesFrom (balancedWinnow φ (γ / 4)) [] S : ℝ) * (γ ^ 2 / 8) ≤ _
    linarith
  linarith

end BalancedWinnow

/-! ### Expanded-Winnow on Bounded-Degree Integer Polynomial Threshold Functions -/

/-- The signed multilinear monomial feature index type of degree at most `d` on `n` variables:
positive (`inl A`) and negative (`inr A`) copies of each coordinate subset `A ⊆ Fin n` of size
at most `d`. -/
abbrev MonomialFeature (n d : ℕ) :=
  {A : Finset (Fin n) // A.card ≤ d} ⊕ {A : Finset (Fin n) // A.card ≤ d}

/-- `MonomialFeature n d` is always nonempty (the empty monomial has size `0 ≤ d`). -/
instance instNonemptyMonomialFeature (n d : ℕ) : Nonempty (MonomialFeature n d) :=
  ⟨Sum.inl ⟨∅, by simp⟩⟩

/-- There are at most `2 * (n + 1)^d` signed multilinear monomial features of degree at most `d`.
-/
theorem card_monomialFeature_le (n d : ℕ) :
    Fintype.card (MonomialFeature n d) ≤ 2 * (n + 1) ^ d := by
  classical
  rw [Fintype.card_sum, ← two_mul]
  refine Nat.mul_le_mul_left 2 ?_
  have hcard : Fintype.card {A : Finset (Fin n) // A.card ≤ d} =
      #{A : Finset (Fin n) | #A ≤ d} := by
    rw [Fintype.card_subtype]
  rw [hcard]
  simpa using Cslib.BitString.card_filter_card_le_le_pow (ι := Fin n) d

/-- Signed monomial feature map evaluating degree-`≤ d` multilinear monomials with both signs. -/
noncomputable def monomialFeatureMap (n d : ℕ) (x : BitString n) :
    MonomialFeature n d → ℝ
  | Sum.inl A => Cslib.BitString.monomial ℝ A.1 x
  | Sum.inr A => -Cslib.BitString.monomial ℝ A.1 x

theorem abs_monomialFeatureMap_le_one (n d : ℕ) (x : BitString n) (j : MonomialFeature n d) :
    |monomialFeatureMap n d x j| ≤ 1 := by
  cases j with
  | inl A =>
    simp only [monomialFeatureMap, Cslib.BitString.monomial_apply]
    split_ifs <;> norm_num
  | inr A =>
    simp only [monomialFeatureMap, abs_neg, Cslib.BitString.monomial_apply]
    split_ifs <;> norm_num

/-- Expanded-Winnow on an arbitrary domain `S ⊆ {0, 1}^n` for degree-`d`, weight-`W` integer
polynomial threshold functions: runs Balanced Winnow on `MonomialFeature n d` with learning rate
`1 / (4 * W)`. -/
noncomputable def expandedWinnow (n d : ℕ) (W : ℝ) (S : Set (BitString n)) :
    OnlineLearner {x : BitString n // x ∈ S} Bool :=
  balancedWinnow (fun x : {x : BitString n // x ∈ S} => monomialFeatureMap n d x.1) (1 / (4 * W))

private def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

private theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> simp [signInt, signVal]

private theorem exists_monomialFeature_separator {n d : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hdeg : p.totalDegree ≤ d) {S : Set (BitString n)} {f : BooleanFunction n}
    (hcomp : ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ))
    {W : ℝ} (hW : ((∑ m ∈ p.support, |p.coeff m| : ℤ) : ℝ) ≤ W)
    (hSne : S.Nonempty) :
    ∃ u : MonomialFeature n d → ℝ,
      (∀ j, 0 ≤ u j) ∧
      (∑ j : MonomialFeature n d, u j = 1) ∧
      ∀ x ∈ S,
        1 / W ≤ signVal (f x) * ∑ j : MonomialFeature n d, u j * monomialFeatureMap n d x j := by
  classical
  let coeffOn (A : {A : Finset (Fin n) // A.card ≤ d}) : ℤ :=
    ∑ m ∈ p.support.filter (fun m => m.support = A.1), p.coeff m
  have hmap : ∀ m ∈ p.support, m.support.card ≤ d := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
    have hcard : m.support.card ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    exact hcard.trans hle
  have heval_eq (x : BitString n) :
      ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) =
        ∑ A : {A : Finset (Fin n) // A.card ≤ d},
          (coeffOn A : ℝ) * Cslib.BitString.monomial ℝ A.1 x := by
    rw [MvPolynomial.eval_eq, Int.cast_sum]
    have hfib : ∑ m ∈ p.support,
          ((p.coeff m * ∏ i ∈ m.support, bitPoint (R := ℤ) x i ^ m i : ℤ) : ℝ) =
        ∑ A : {A : Finset (Fin n) // A.card ≤ d},
          ∑ m ∈ p.support.filter (fun m => m.support = A.1),
            ((p.coeff m * ∏ i ∈ m.support, bitPoint (R := ℤ) x i ^ m i : ℤ) : ℝ) := by
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨⟨m.support, hmap m hm⟩, hm, rfl⟩⟩
      · intro A _ B _ hAB
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro m hmA hmB
        exact hAB (Subtype.ext
          ((Finset.mem_filter.mp hmA).2.symm.trans (Finset.mem_filter.mp hmB).2))
    rw [hfib]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [coeffOn, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsupp : m.support = A.1 := (Finset.mem_filter.mp hm).2
    rw [Int.cast_mul]
    congr 1
    rw [hsupp, Int.cast_prod, Cslib.BitString.monomial]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ hi)
    rw [Int.cast_pow]
    simp only [bitPoint]
    cases x i <;> simp [bitVal, hmi]
  set W0 : ℤ := ∑ A : {A : Finset (Fin n) // A.card ≤ d}, |coeffOn A|
  have hW0_le : W0 ≤ ∑ m ∈ p.support, |p.coeff m| := by
    calc W0
        ≤ ∑ A : {A : Finset (Fin n) // A.card ≤ d},
            ∑ m ∈ p.support.filter (fun m => m.support = A.1), |p.coeff m| :=
          Finset.sum_le_sum fun A _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ p.support, |p.coeff m| := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext m
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨⟨m.support, hmap m hm⟩, hm, rfl⟩⟩
          · intro A _ B _ hAB
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro m hmA hmB
            exact hAB (Subtype.ext
              ((Finset.mem_filter.mp hmA).2.symm.trans (Finset.mem_filter.mp hmB).2))
  have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have hc0 := hcomp x₀ hx₀
    have hne : ((MvPolynomial.eval (bitPoint x₀) p : ℤ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hc0; exact lt_irrefl 0 hc0
    have hle_abs : |((MvPolynomial.eval (bitPoint x₀) p : ℤ) : ℝ)| ≤ (W0 : ℝ) := by
      rw [heval_eq x₀, show (W0 : ℝ) =
          ∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)| by simp [W0]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
      rw [abs_mul]
      have hm1 : |Cslib.BitString.monomial ℝ A.1 x₀| ≤ 1 := by
        simp only [Cslib.BitString.monomial_apply]; split_ifs <;> norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) hm1
    exact lt_of_lt_of_le (abs_pos.mpr hne) hle_abs
  have hW0_le_W : (W0 : ℝ) ≤ W :=
    (by exact_mod_cast hW0_le : (W0 : ℝ) ≤ ((∑ m ∈ p.support, |p.coeff m| : ℤ) : ℝ)).trans hW
  let u : MonomialFeature n d → ℝ
    | Sum.inl A => max (coeffOn A : ℝ) 0 / (W0 : ℝ)
    | Sum.inr A => max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | inl A => exact div_nonneg (le_max_right _ _) hW0_pos.le
    | inr A => exact div_nonneg (le_max_right _ _) hW0_pos.le
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hsum : ∑ A : {A : Finset (Fin n) // A.card ≤ d},
        (max (coeffOn A : ℝ) 0 / (W0 : ℝ) + max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ)) =
        (∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)|) / (W0 : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← add_div, div_eq_mul_inv]
      congr 1
      rcases le_or_gt (coeffOn A : ℝ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h.le, max_eq_right (by linarith), add_zero, abs_of_pos h]
    rw [hsum, show (∑ A : {A : Finset (Fin n) // A.card ≤ d}, |(coeffOn A : ℝ)|) = (W0 : ℝ) by
      simp [W0]]
    exact div_self hW0_pos.ne'
  · intro x hx
    have hdot : ∑ j : MonomialFeature n d, u j * monomialFeatureMap n d x j =
        ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) / (W0 : ℝ) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, heval_eq x, div_eq_mul_inv,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [u, monomialFeatureMap, mul_neg]
      have hdiff : max (coeffOn A : ℝ) 0 - max (-(coeffOn A : ℝ)) 0 = (coeffOn A : ℝ) := by
        rcases le_or_gt (coeffOn A : ℝ) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h.le, max_eq_right (by linarith)]; ring
      calc max (coeffOn A : ℝ) 0 / (W0 : ℝ) * Cslib.BitString.monomial ℝ A.1 x +
            -(max (-(coeffOn A : ℝ)) 0 / (W0 : ℝ) * Cslib.BitString.monomial ℝ A.1 x)
          = (max (coeffOn A : ℝ) 0 - max (-(coeffOn A : ℝ)) 0) *
              Cslib.BitString.monomial ℝ A.1 x * (W0 : ℝ)⁻¹ := by ring
        _ = (coeffOn A : ℝ) * Cslib.BitString.monomial ℝ A.1 x * (W0 : ℝ)⁻¹ := by rw [hdiff]
    rw [hdot]
    have hcomp_x := hcomp x hx
    have hge1 : (1 : ℝ) ≤ signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
      have hint_pos : (0 : ℤ) < signInt (f x) * MvPolynomial.eval (bitPoint x) p := by
        have : (0 : ℝ) < ((signInt (f x) * MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
          simpa [Int.cast_mul, signInt_cast] using hcomp_x
        exact_mod_cast this
      have hint1 : (1 : ℤ) ≤ signInt (f x) * MvPolynomial.eval (bitPoint x) p := by omega
      have hr1 : ((1 : ℤ) : ℝ) ≤
          ((signInt (f x) * MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
        exact_mod_cast hint1
      simpa [Int.cast_mul, signInt_cast] using hr1
    calc 1 / W ≤ 1 / (W0 : ℝ) := one_div_le_one_div_of_le hW0_pos hW0_le_W
      _ ≤ (signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) / (W0 : ℝ) := by
          gcongr
      _ = signVal (f x) * (((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) / (W0 : ℝ)) := by ring

/-- Expanded-Winnow mistake bound for bounded-degree, bounded-weight integer polynomial threshold
functions over any subset `S ⊆ {0, 1}^n`. -/
theorem expandedWinnow_mistakeBound {n d : ℕ} {W : ℝ} (hW : 1 ≤ W)
    {S : Set (BitString n)} (C : ConceptClass {x : BitString n // x ∈ S} Bool)
    (hC : ∀ c ∈ C, ∃ (f : BooleanFunction n) (p : MvPolynomial (Fin n) ℤ),
      (∀ x : {x : BitString n // x ∈ S}, c x = f x.1) ∧
      p.totalDegree ≤ d ∧
      ((∑ m ∈ p.support, |p.coeff m| : ℤ) : ℝ) ≤ W ∧
      ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) :
    mistakeBound (expandedWinnow n d W S) C ≤
      (Nat.floor (8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2)) : ℕ) := by
  refine mistakeBound_le_iff.mpr fun L hL => ?_
  obtain ⟨c, hcC, hcL⟩ := realizable_iff.mp hL
  obtain ⟨f, p, hcf, hdeg, hwt, hcomp⟩ := hC c hcC
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · cases L with
    | nil => simp
    | cons a _ => exact a.1.2.elim
  · obtain ⟨u, hu0, hu1, hsep⟩ := exists_monomialFeature_separator hdeg hcomp hwt hSne
    have hγ0 : 0 < 1 / W := by positivity
    have hγ1 : 1 / W ≤ 1 := div_le_one_of_le₀ hW (by positivity)
    have h14 : (1 / W) / 4 = 1 / (4 * W) := by ring
    have hmis := mistakes_balancedWinnow_le (φ := fun x : {x : BitString n // x ∈ S} =>
      monomialFeatureMap n d x.1) hγ0 hγ1 (fun x j => abs_monomialFeatureMap_le_one n d x.1 j)
      hu0 hu1 L (fun q hq => by
        have hq' := hcL q hq
        rw [← hq', hcf q.1]
        exact hsep q.1.1 q.1.2)
    rw [h14] at hmis
    have hcard_pos : (0 : ℝ) < Fintype.card (MonomialFeature n d) := by
      exact_mod_cast Fintype.card_pos (α := MonomialFeature n d)
    have hlog_le : Real.log (Fintype.card (MonomialFeature n d)) ≤
        (d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 := by
      have hcard : (Fintype.card (MonomialFeature n d) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ d := by
        exact_mod_cast card_monomialFeature_le n d
      calc Real.log (Fintype.card (MonomialFeature n d))
          ≤ Real.log (2 * ((n : ℝ) + 1) ^ d) := Real.log_le_log hcard_pos hcard
        _ = Real.log 2 + Real.log (((n : ℝ) + 1) ^ d) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + (d : ℝ) * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]
        _ = (d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2 := by ring
    have hbd : (mistakes (expandedWinnow n d W S) L : ℝ) ≤
        8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) := by
      have hdiv : 8 * Real.log (Fintype.card (MonomialFeature n d)) / (1 / W) ^ 2 =
          8 * W ^ 2 * Real.log (Fintype.card (MonomialFeature n d)) := by
        field_simp [show W ≠ 0 by linarith]
      calc (mistakes (expandedWinnow n d W S) L : ℝ)
          ≤ 8 * Real.log (Fintype.card (MonomialFeature n d)) / (1 / W) ^ 2 := hmis
        _ = 8 * W ^ 2 * Real.log (Fintype.card (MonomialFeature n d)) := hdiv
        _ ≤ 8 * W ^ 2 * ((d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) := by gcongr
    exact_mod_cast Nat.le_floor hbd

end CslibFrontier.MachineLearning.OnlineLearning.MistakeBound
