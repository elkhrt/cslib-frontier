module

public import CslibFrontier.Foundations.BooleanAnalysis.CoalitionalInfluence
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total-Influence Lower Bounds and Non-Monotone KKL Coalitional Biasing

This module establishes two general coalitional-biasing inequalities for arbitrary (not
necessarily monotone) Boolean functions `f : (ι → Bool) → Bool` under the uniform distribution on
the Boolean hypercube:

* Given `γ ≤ Pr[f = true] ≤ 1 - γ` (`0 < γ < 1 / 2`) and maximum coordinate influence at most
  `θ ∈ (0, 1)`, Talagrand's inequality implies `totalInfluence (signVal ∘ f) ≥ γ log(1 / θ) / 3`.
* Iterating the Kahn–Kalai–Linial max-influence lower bound along the coalition-closure operator
  `biasClosure f S o z := decide (∃ y, f (S.piecewise y z) = o)` yields, for any `f` on `n ≥ 2`
  variables with `Pr[f = o] ≥ γ > 0`, a coalition `B` of size at most `10 * n / (γ * log₂ n)`
  that can force the output `o` with probability at least `1 - γ`.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.biasClosure`: indicator of the set of inputs outside
  `S` for which coalition `S` can force `f` to output `o`.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.totalInfluence_ge_of_influence_le`: Talagrand total
  influence lower bound under a uniform upper bound on coordinate influences.
* `CslibFrontier.Foundations.BooleanAnalysis.exists_coalition_biasing_of_kkl`: iterated KKL
  coalitional biasing for arbitrary Boolean functions.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib.BitString
open scoped BigOperators

/-- Coalition-closure indicator: evaluates to `true` on `z` iff coalition `S` can overwrite its
coordinates on `z` to make `f` output `o`. -/
noncomputable def biasClosure {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) (o : Bool) (z : ι → Bool) : Bool :=
  open Classical in decide (∃ y : ι → Bool, f (S.piecewise y z) = o)

/-- Variance of `signVal ∘ f` in terms of `p = Pr[f = true]`. -/
theorem expect_sub_expect_sq_signVal_eq_four_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) =
      4 * (𝔼 x, if f x = true then (1 : ℝ) else 0) *
        (1 - 𝔼 x, if f x = true then (1 : ℝ) else 0) := by
  rw [expect_sub_expect_sq_signVal]
  have hmean : (𝔼 x, signVal (f x)) = 1 - 2 * (𝔼 x, if f x = true then (1 : ℝ) else 0) := by
    have hpt (x : ι → Bool) : signVal (f x) = 1 - 2 * if f x = true then (1 : ℝ) else 0 := by
      cases f x <;> norm_num
    simp_rw [hpt, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  rw [hmean]
  ring

/-- Talagrand-based total-influence lower bound: if `γ ≤ Pr[f = true] ≤ 1 - γ` (`0 < γ < 1/2`)
and every coordinate influence is at most `θ ∈ (0, 1)`, then
`γ * Real.log (1 / θ) / 3 ≤ totalInfluence (signVal ∘ f)`. -/
theorem totalInfluence_ge_of_influence_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {γ θ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlo : γ ≤ 𝔼 x, if f x = true then (1 : ℝ) else 0)
    (hhi : (𝔼 x, if f x = true then (1 : ℝ) else 0) ≤ 1 - γ)
    (hinf : ∀ i, influence i (fun x => signVal (f x)) ≤ θ) :
    γ * Real.log (1 / θ) / 3 ≤ totalInfluence (fun x => signVal (f x)) := by
  have htal := expect_sub_expect_sq_le_six_mul_sum_influence_div_log f
    (fun i => (hinf i).trans_lt hθ1)
  have hvar : 2 * γ ≤ 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 := by
    rw [expect_sub_expect_sq_signVal_eq_four_mul]
    set p := 𝔼 x, if f x = true then (1 : ℝ) else 0
    have h1 : 4 * γ * (1 - γ) ≤ 4 * p * (1 - p) := by nlinarith
    have h2 : 2 * γ ≤ 4 * γ * (1 - γ) := by nlinarith
    linarith
  have hlogθ : 0 < Real.log (1 / θ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hθ0 |>.mpr hθ1)
  have hsum : ∑ i : ι, influence i (fun x => signVal (f x)) /
      Real.log (influence i (fun x => signVal (f x)))⁻¹ ≤
      totalInfluence (fun x => signVal (f x)) / Real.log (1 / θ) := by
    rw [totalInfluence, sum_div]
    refine sum_le_sum fun i _ => ?_
    set a := influence i (fun x => signVal (f x))
    have ha0 : 0 ≤ a := influence_nonneg i _
    rcases ha0.eq_or_lt with ha | ha
    · rw [← ha, zero_div, zero_div]
    · have hinv : 1 / θ ≤ a⁻¹ := by
        rw [one_div]; exact inv_anti₀ ha (hinf i)
      have hlogle : Real.log (1 / θ) ≤ Real.log a⁻¹ :=
        Real.log_le_log (by positivity) hinv
      exact div_le_div_of_nonneg_left ha.le hlogθ hlogle
  have h6 : 2 * γ ≤ 6 * (totalInfluence (fun x => signVal (f x)) / Real.log (1 / θ)) :=
    hvar.trans (htal.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))
  rw [← mul_div_assoc, le_div_iff₀ hlogθ] at h6
  linarith

/-- Adding one coordinate `i` to `S` increases `Pr[biasClosure f S o = true]` by
`influence i (signVal ∘ biasClosure f S o) / 2`. -/
theorem expect_biasClosure_insert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) (o : Bool) (i : ι) :
    (𝔼 z : ι → Bool, if biasClosure f (insert i S) o z = true then (1 : ℝ) else 0) =
      (𝔼 z : ι → Bool, if biasClosure f S o z = true then (1 : ℝ) else 0) +
        influence i (fun x => signVal (biasClosure f S o x)) / 2 := by
  have hstep : coalitionInfluenceToward true {i} (biasClosure f S o) =
      influence i (fun x => signVal (biasClosure f S o x)) / 2 :=
    coalitionInfluenceToward_singleton true i (biasClosure f S o)
  rw [coalitionInfluenceToward] at hstep
  have hcongr (z : ι → Bool) :
      (∃ y : ι → Bool, biasClosure f S o (({i} : Finset ι).piecewise y z) = true) ↔
        biasClosure f (insert i S) o z = true := by
    simp only [biasClosure, decide_eq_true_eq]
    constructor
    · rintro ⟨y₁, y₂, hy⟩
      refine ⟨fun j => if j ∈ S then y₂ j else y₁ j, ?_⟩
      convert hy using 2
      funext j
      by_cases hjS : j ∈ S
      · by_cases hji : j = i
        · subst hji; simp [piecewise, hjS]
        · simp [piecewise, hjS, hji]
      · by_cases hji : j = i
        · subst hji; simp [piecewise, hjS]
        · simp [piecewise, hjS, hji]
    · rintro ⟨y, hy⟩
      refine ⟨y, y, ?_⟩
      convert hy using 2
      funext j
      by_cases hjS : j ∈ S <;> by_cases hji : j = i <;> simp [piecewise, hjS, hji]
  have heq : (𝔼 z : ι → Bool,
      if ∃ y, biasClosure f S o (({i} : Finset ι).piecewise y z) = true then (1 : ℝ) else 0) =
      𝔼 z : ι → Bool, if biasClosure f (insert i S) o z = true then (1 : ℝ) else 0 :=
    expect_congr rfl fun z _ => if_congr (hcongr z) rfl rfl
  linarith

/-- Coordinates already in `S` have zero influence on `biasClosure f S o`. -/
theorem influence_biasClosure_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {S : Finset ι} {i : ι} (hi : i ∈ S) (o : Bool) :
    influence i (fun x => signVal (biasClosure f S o x)) = 0 := by
  rw [influence_signVal]
  have hzero (x : ι → Bool) :
      (if biasClosure f S o (Function.update x i (!x i)) = biasClosure f S o x
        then (0 : ℝ) else 1) = 0 := by
    have hupd : biasClosure f S o (Function.update x i (!x i)) = biasClosure f S o x := by
      simp only [biasClosure, decide_eq_decide]
      refine exists_congr fun y => ?_
      have hpw : S.piecewise y (Function.update x i (!x i)) = S.piecewise y x := by
        funext j
        by_cases hj : j ∈ S
        · simp [piecewise, hj]
        · have hji : j ≠ i := fun h => hj (h ▸ hi)
          simp [piecewise, hj, Function.update_of_ne hji]
      rw [hpw]
    simp [hupd]
  exact (expect_congr rfl fun x _ => hzero x).trans (Fintype.expect_const 0)

theorem expect_biasClosure_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (o : Bool) :
    (𝔼 z : ι → Bool, if biasClosure f ∅ o z = true then (1 : ℝ) else 0) =
      𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0 := by
  refine expect_congr rfl fun z _ => ?_
  simp [biasClosure]

theorem expect_biasClosure_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (o : Bool)
    (hpos : 0 < 𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0) :
    (𝔼 z : ι → Bool, if biasClosure f univ o z = true then (1 : ℝ) else 0) = 1 := by
  have hex : ∃ y, f y = o := by
    by_contra h
    push Not at h
    have : (𝔼 z : ι → Bool, if f z = o then (1 : ℝ) else 0) = 0 := by simp [h]
    linarith
  obtain ⟨y, hy⟩ := hex
  refine (expect_congr rfl fun z _ => ?_).trans (Fintype.expect_const 1)
  have h1 : biasClosure f univ o z = true := by
    simp only [biasClosure, decide_eq_true_eq]
    exact ⟨y, by simpa [piecewise] using hy⟩
  simp [h1]

/-- Iterated KKL coalitional biasing for arbitrary (non-monotone) Boolean functions: on any
finite coordinate type `ι` of cardinality `n ≥ 2`, if `Pr[f = o] ≥ γ > 0`, there exists a
coalition `B ⊆ ι` of size at most `10 * n / (γ * log₂ n)` such that `B` can force output `o`
with probability at least `1 - γ`. -/
theorem exists_coalition_biasing_of_kkl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {γ : ℝ} (hγ0 : 0 < γ)
    (f : (ι → Bool) → Bool) (o : Bool)
    (hf : γ ≤ 𝔼 x : ι → Bool, if f x = o then (1 : ℝ) else 0) :
    ∃ B : Finset ι,
      (#B : ℝ) ≤ 10 * (Fintype.card ι : ℝ) / (γ * Real.logb 2 (Fintype.card ι : ℝ)) ∧
      1 - γ ≤ 𝔼 z : ι → Bool, if biasClosure f B o z = true then (1 : ℝ) else 0 := by
  set n := Fintype.card ι
  have hnpos : 0 < n := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  by_cases hγhalf : 1 / 2 < γ
  · refine ⟨∅, ?_, ?_⟩
    · simp only [card_empty, CharP.cast_eq_zero]
      exact div_nonneg (by positivity) (mul_pos hγ0 hlogb_pos).le
    · rw [expect_biasClosure_empty]
      linarith
  · push Not at hγhalf
    set step : ℝ := γ * Real.log (n : ℝ) / (4 * (n : ℝ))
    have hstep_pos : 0 < step := by positivity
    have : Nonempty ι := Fintype.card_pos_iff.mp hnpos
    let p (S : Finset ι) : ℝ := 𝔼 x : ι → Bool, if biasClosure f S o x = true then 1 else 0
    have hind : ∀ (m : ℕ) (S : Finset ι), n - #S ≤ m → γ ≤ p S →
        ∃ T : Finset ι, S ⊆ T ∧ p S + (#(T \ S) : ℝ) * step ≤ p T ∧ 1 - γ ≤ p T := by
      intro m
      induction m with
      | zero =>
        intro S hS _
        have hcard : #S = n := by have := card_le_univ S; omega
        have hSuniv : S = univ := eq_univ_of_card S hcard
        refine ⟨S, Subset.rfl, by simp, ?_⟩
        dsimp only [p]
        rw [hSuniv, expect_biasClosure_univ f o (hγ0.trans_le hf)]
        linarith
      | succ m ih =>
        intro S hS hlow
        by_cases hdone : 1 - γ ≤ p S
        · exact ⟨S, Subset.rfl, by simp, hdone⟩
        · push Not at hdone
          have hvar : 2 * γ ≤
              𝔼 x : ι → Bool,
                (signVal (biasClosure f S o x) - 𝔼 y, signVal (biasClosure f S o y)) ^ 2 := by
            rw [expect_sub_expect_sq_signVal_eq_four_mul]
            change 2 * γ ≤ 4 * p S * (1 - p S)
            have h1 : 4 * γ * (1 - γ) ≤ 4 * p S * (1 - p S) := by nlinarith
            have h2 : 2 * γ ≤ 4 * γ * (1 - γ) := by nlinarith
            linarith
          obtain ⟨i, hi⟩ := exists_expect_sub_expect_sq_mul_log_card_div_le_influence
            (biasClosure f S o)
          have hinf_ge : 2 * step ≤ influence i (fun x => signVal (biasClosure f S o x)) := by
            have h1 : 2 * step = (2 * γ) * Real.log (n : ℝ) / (4 * (n : ℝ)) := by
              dsimp [step]; ring
            rw [h1]
            exact (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvar hlogn_pos.le) (by positivity)).trans hi
          have hi_not : i ∉ S := by
            intro himem
            have h0 := influence_biasClosure_of_mem f himem o
            linarith
          have hins : p (insert i S) = p S +
              influence i (fun x => signVal (biasClosure f S o x)) / 2 :=
            expect_biasClosure_insert f S o i
          have hcard' : n - #(insert i S) ≤ m := by
            rw [card_insert_of_notMem hi_not]; omega
          obtain ⟨T, hsub, hgain, hfin⟩ := ih (insert i S) hcard' (by linarith)
          refine ⟨T, (subset_insert i S).trans hsub, ?_, hfin⟩
          have hdiff : #(T \ S) = #(T \ insert i S) + 1 := by
            have h1 := card_sdiff_add_card_eq_card ((subset_insert i S).trans hsub)
            have h2 := card_sdiff_add_card_eq_card hsub
            rw [card_insert_of_notMem hi_not] at h2
            omega
          rw [hdiff, Nat.cast_add, Nat.cast_one]
          linarith
    obtain ⟨B, -, hgain, hfin⟩ := hind n ∅ (by simp)
      (by dsimp only [p]; rwa [expect_biasClosure_empty])
    have hle1 : p B ≤ 1 := expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
    have hBstep : (#B : ℝ) * step ≤ 1 := by
      rw [sdiff_empty] at hgain
      have h0 : 0 ≤ p ∅ := expect_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    have hcard_le : (#B : ℝ) ≤ 10 * (n : ℝ) / (γ * Real.logb 2 (n : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hγ0 hlogb_pos)]
      have hlog_eq : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2_pos.ne').symm
      have h2lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : (#B : ℝ) * (γ * Real.log (n : ℝ)) ≤ 4 * (n : ℝ) := by
        dsimp [step] at hBstep
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)] at hBstep
        linarith
      rw [hlog_eq] at h1
      have hnn : 0 ≤ (#B : ℝ) * (γ * Real.logb 2 (n : ℝ)) := by positivity
      nlinarith
    exact ⟨B, hcard_le, hfin⟩

end CslibFrontier.Foundations.BooleanAnalysis
