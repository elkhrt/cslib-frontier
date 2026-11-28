module

public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bellare–Rompel Moment and Tail Inequalities for `t`-Wise Independent Sums

Proves the even central moment bound and corresponding Markov tail inequality for sums of
`[0, 1]`-valued functions evaluated on a `2m`-wise independent hash family (`2m ≥ 4`).
For any finite subset `R ⊆ X`, `[0, 1]`-valued score `g : X → Y → ℝ` with total expectation at
most `μ`, and `2m`-wise independent family `h : ι → X → Y`,
`𝔼_i [(∑_{z ∈ R} (g z (h i z) - 𝔼_y g z y))^(2m)] ≤ 8 * (μ * (2 * m) + (2 * m)^2)^m`
without requiring any lower bound on `μ`.

## Main results

- `CslibFrontier.Probability.bellare_rompel_moment`: the `2m`-th central moment bound for
  `2m`-wise independent sums.
- `CslibFrontier.Probability.bellare_rompel_tail`: the corresponding tail probability bound.
-/

public section

namespace CslibFrontier.Probability

open Finset Fintype Cslib.Probability
open scoped BigOperators

/-- For every `k : ℕ`, `∑ c ∈ Icc 2 k, (c! : ℝ)⁻¹ ≤ 3 / 4`. -/
private theorem sum_inv_factorial_Icc_le (k : ℕ) :
    ∑ c ∈ Finset.Icc 2 k, ((c.factorial : ℝ))⁻¹ ≤ 3 / 4 := by
  have hfac : ∀ j : ℕ, 6 * 3 ^ j ≤ (j + 3).factorial := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (6 * 3 ^ j) 3, Nat.factorial_succ]
      have h3 : 3 ≤ j + 4 := by omega
      calc 3 * (6 * 3 ^ j) ≤ (j + 4) * (6 * 3 ^ j) := Nat.mul_le_mul_right _ h3
        _ ≤ (j + 4) * (j + 3).factorial := Nat.mul_le_mul_left _ ih
  have hsharp : ∀ d : ℕ,
      ∑ c ∈ Finset.Icc 2 (d + 2), ((c.factorial : ℝ))⁻¹ ≤
        3 / 4 - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ d := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_zero, mul_one]
      norm_num
    | succ d ih =>
      have hsplit : Finset.Icc 2 (d + 1 + 2) = insert (d + 3) (Finset.Icc 2 (d + 2)) := by
        ext c
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : d + 3 ∉ Finset.Icc 2 (d + 2) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hterm : (((d + 3).factorial : ℝ))⁻¹ ≤ (1 / 6 : ℝ) * (1 / 3 : ℝ) ^ d := by
        have hpos : (0 : ℝ) < (6 * 3 ^ d : ℝ) := by positivity
        have hle : (6 * 3 ^ d : ℝ) ≤ ((d + 3).factorial : ℝ) := by exact_mod_cast hfac d
        have hinv := inv_anti₀ hpos hle
        calc (((d + 3).factorial : ℝ))⁻¹ ≤ (6 * 3 ^ d : ℝ)⁻¹ := hinv
          _ = (1 / 6 : ℝ) * (1 / 3 : ℝ) ^ d := by
            rw [mul_inv, ← inv_pow, one_div, one_div]
      have hgap : (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ d - (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ (d + 1) =
          (1 / 6 : ℝ) * (1 / 3 : ℝ) ^ d := by
        rw [pow_succ]; ring
      linarith
  by_cases hk : k < 2
  · have hemp : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hge : 2 ≤ k := Nat.le_of_not_lt hk
    have hkeq : k = (k - 2) + 2 := by omega
    rw [hkeq]
    have h1 := hsharp (k - 2)
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ (k - 2) := by positivity
    linarith

/-- For every `m ≥ 2`, `(1 + 1 / m)^m ≥ 9 / 4`. -/
private theorem nine_div_four_le_one_add_inv_pow {m : ℕ} (hm : 2 ≤ m) :
    (9 / 4 : ℝ) ≤ (1 + (m : ℝ)⁻¹) ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    omega
  rw [add_comm 1 (m : ℝ)⁻¹, add_pow]
  have hle' :
      ∑ k ∈ ({0, 1, 2} : Finset ℕ), ((m : ℝ)⁻¹) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), ((m : ℝ)⁻¹) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  refine le_trans ?_ hle'
  have h012 :
      ∑ k ∈ ({0, 1, 2} : Finset ℕ), ((m : ℝ)⁻¹) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) =
        1 + (m : ℝ)⁻¹ * (m : ℝ) + ((m : ℝ)⁻¹) ^ 2 * (m.choose 2 : ℝ) := by
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one]
    ring
  rw [h012]
  have hchoose2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul, hm1]
    simp
  rw [hchoose2]
  have hval : 1 + (m : ℝ)⁻¹ * (m : ℝ) + ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1) / 2) =
      2 + (1 - (m : ℝ)⁻¹) / 2 := by
    field_simp [ne_of_gt hm0]
    ring
  rw [hval]
  have hinv_le : (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hm0 (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  linarith

/-- For every `m ≥ 2`, `((2m)! / (2m)^(2m)) * exp (3m / 2) ≤ 8`. -/
private theorem bellare_rompel_const_le {m : ℕ} (hm : 2 ≤ m) :
    ((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2) ≤ 8 := by
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp3 : Real.exp 3 < (81 / 16 : ℝ) ^ 2 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := by gcongr
      _ < (81 / 16 : ℝ) ^ 2 := by norm_num
  have hexp32 : Real.exp (3 / 2 : ℝ) ≤ 81 / 16 := by
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (3 / 2 : ℝ), hsq, hexp3]
  induction m, hm using Nat.le_induction with
  | base =>
    have h4 : ((2 * 2).factorial : ℝ) = 24 := by norm_num
    have hpow : (2 * ((2 : ℕ) : ℝ)) ^ (2 * 2) = 256 := by norm_num
    rw [h4, hpow, show 3 * ((2 : ℕ) : ℝ) / 2 = 3 by norm_num]
    have h3 : Real.exp 3 < 27 := by
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := by gcongr
        _ < 27 := by norm_num
    linarith
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hratio_le :
        (((2 * (m + 1)).factorial : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) *
          Real.exp (3 * ((m + 1 : ℕ) : ℝ) / 2)) ≤
        (((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2)) := by
      have hfac : ((2 * (m + 1)).factorial : ℝ) =
          (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hexp_step : Real.exp (3 * ((m + 1 : ℕ) : ℝ) / 2) =
          Real.exp (3 * (m : ℝ) / 2) * Real.exp (3 / 2 : ℝ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hpow_step : (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) =
          (2 * (m : ℝ) + 2) ^ 2 * (2 * (m : ℝ)) ^ (2 * m) * ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := by
        have hbase : 2 * ((m + 1 : ℕ) : ℝ) = (2 * (m : ℝ)) * (1 + (m : ℝ)⁻¹) := by
          push_cast; field_simp [ne_of_gt hm0]
        have hbase2 : 2 * ((m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, hbase2]
        have h1 : (2 * (m : ℝ) + 2) ^ (2 * m) =
            (2 * (m : ℝ)) ^ (2 * m) * ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := by
          rw [← hbase2, hbase, mul_pow, show 2 * m = m * 2 by omega, pow_mul, pow_mul]
        rw [h1]; ring
      rw [hfac, hexp_step, hpow_step]
      have hpow_ge : (81 / 16 : ℝ) ≤ ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := by
        have h94 := nine_div_four_le_one_add_inv_pow hm
        nlinarith
      have hden_pos : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 * (2 * (m : ℝ)) ^ (2 * m) *
          ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := by positivity
      have hden2_pos : (0 : ℝ) < (2 * (m : ℝ)) ^ (2 * m) := by positivity
      have hLHS_div :
          (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) /
            ((2 * (m : ℝ) + 2) ^ 2 * (2 * (m : ℝ)) ^ (2 * m) * ((1 + (m : ℝ)⁻¹) ^ m) ^ 2) *
            (Real.exp (3 * (m : ℝ) / 2) * Real.exp (3 / 2 : ℝ)) =
          ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) *
            Real.exp (3 * (m : ℝ) / 2) * Real.exp (3 / 2 : ℝ)) /
            ((2 * (m : ℝ) + 2) ^ 2 * (2 * (m : ℝ)) ^ (2 * m) * ((1 + (m : ℝ)⁻¹) ^ m) ^ 2) := by
        ring
      have hRHS_div :
          ((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2) =
          (((2 * m).factorial : ℝ) * Real.exp (3 * (m : ℝ) / 2)) / (2 * (m : ℝ)) ^ (2 * m) := by
        ring
      rw [hLHS_div, hRHS_div, div_le_div_iff₀ hden_pos hden2_pos]
      have hfac_nn : (0 : ℝ) ≤ ((2 * m).factorial : ℝ) := by positivity
      have hexp_nn : (0 : ℝ) ≤ Real.exp (3 * (m : ℝ) / 2) := (Real.exp_pos _).le
      have hmul_le : (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * Real.exp (3 / 2 : ℝ) ≤
          (2 * (m : ℝ) + 2) ^ 2 * ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := by
        have hA : (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) ≤ (2 * (m : ℝ) + 2) ^ 2 := by nlinarith
        have hB : Real.exp (3 / 2 : ℝ) ≤ ((1 + (m : ℝ)⁻¹) ^ m) ^ 2 := hexp32.trans hpow_ge
        exact mul_le_mul hA hB (Real.exp_pos _).le (by positivity)
      have hscale := mul_le_mul_of_nonneg_left hmul_le
        (mul_nonneg (mul_nonneg hfac_nn hexp_nn) hden2_pos.le)
      linarith
    exact hratio_le.trans ih

/-- Fiber counting bound: the number of tuples `t : Fin n → X` with image `S` and fiber
multiplicities `f z` (summing to `n`) multiplied by `∏ z ∈ S, (f z)!` is at most `n!`. -/
private theorem card_tuples_fiber_mul_le {X : Type*} [DecidableEq X] (n : ℕ) (S : Finset X)
    (f : X → ℕ) (hf : ∑ z ∈ S, f z = n) :
    (Finset.univ.filter fun t : Fin n → S =>
      (∀ z : S, (Finset.univ.filter fun j : Fin n => t j = z).card = f z.1)).card *
      ∏ z ∈ S, (f z).factorial ≤ n.factorial := by
  classical
  let T := {t : Fin n → S //
    ∀ z : S, (Finset.univ.filter fun j : Fin n => t j = z).card = f z.1}
  let PermProd := ∀ z : S, Equiv.Perm (Fin (f z.1))
  let Target := Σ z : S, Fin (f z.1)
  have hcard_target : Fintype.card Target = n := by
    simp only [Target, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.univ_eq_attach, Finset.sum_attach S f]
    exact hf
  let Φ : T × PermProd → (Fin n ≃ Target) := fun ⟨t, π⟩ =>
    let toF : Fin n → Target := fun j =>
      let z := t.1 j
      let Fz := Finset.univ.filter fun i : Fin n => t.1 i = z
      let ez : Fz ≃ Fin (f z.1) := Fz.equivFin.trans (finCongr (t.2 z))
      ⟨z, π z (ez ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)⟩
    have hinj : Function.Injective toF := by
      intro j₁ j₂ heq
      have hz : t.1 j₁ = t.1 j₂ := congrArg Sigma.fst heq
      let z := t.1 j₁
      let Fz := Finset.univ.filter fun i : Fin n => t.1 i = z
      let ez : Fz ≃ Fin (f z.1) := Fz.equivFin.trans (finCongr (t.2 z))
      have h_eq' : π z (ez ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩⟩) =
          π z (ez ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hz.symm⟩⟩) := by
        have hstep : ∀ (z₂ : S) (hz' : z = z₂) (h2 : t.1 j₂ = z₂),
            (⟨z₂, π z₂ (((Finset.univ.filter fun i : Fin n => t.1 i = z₂).equivFin.trans
              (finCongr (t.2 z₂))) ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩)⟩ :
              Target) =
            ⟨z, π z (ez ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hz' ▸ h2⟩⟩)⟩ := by
          rintro z₂ rfl _; rfl
        have hsig : (⟨z, π z (ez ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩⟩)⟩ : Target) =
            ⟨z, π z (ez ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hz.symm⟩⟩)⟩ :=
          heq.trans (hstep (t.1 j₂) hz rfl)
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      have hsub := ez.injective ((π z).injective h_eq')
      exact congrArg Subtype.val hsub
    Equiv.ofBijective toF
      ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp [hcard_target]⟩)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨t₁, π₁⟩ ⟨t₂, π₂⟩ heq
    have ht_eq : t₁ = t₂ := by
      apply Subtype.ext
      funext j
      have hj := congrArg (fun e : Fin n ≃ Target => (e j).1) heq
      exact hj
    subst ht_eq
    refine Prod.ext rfl ?_
    funext z
    apply Equiv.ext
    intro k
    let Fz := Finset.univ.filter fun i : Fin n => t₁.1 i = z
    let ez : Fz ≃ Fin (f z.1) := Fz.equivFin.trans (finCongr (t₁.2 z))
    let jSub : Fz := ez.symm k
    have hjz : t₁.1 jSub.1 = z := (Finset.mem_filter.mp jSub.2).2
    have hsig : Φ (t₁, π₁) jSub.1 = Φ (t₁, π₂) jSub.1 := by rw [heq]
    have hval : ∀ π : PermProd, Φ (t₁, π) jSub.1 = ⟨z, π z k⟩ := fun π => by
      have hstep : ∀ (z' : S) (hz' : z' = z) (h : t₁.1 jSub.1 = z'),
          (⟨z', π z' (((Finset.univ.filter fun i : Fin n => t₁.1 i = z').equivFin.trans
            (finCongr (t₁.2 z'))) ⟨jSub.1, Finset.mem_filter.mpr ⟨Finset.mem_univ jSub.1, h⟩⟩)⟩ :
            Target) = ⟨z, π z (ez jSub)⟩ := by
        rintro z' rfl _; rfl
      have h1 : Φ (t₁, π) jSub.1 = ⟨z, π z (ez jSub)⟩ := hstep (t₁.1 jSub.1) hjz rfl
      rw [h1, ez.apply_symm_apply k]
    rw [hval π₁, hval π₂] at hsig
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  have hcard_equiv : Fintype.card (Fin n ≃ Target) = n.factorial := by
    let e0 : Fin n ≃ Target := (Fintype.equivFinOfCardEq hcard_target).symm
    have heq : (Fin n ≃ Target) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun e => e.trans e0.symm
        invFun := fun σ => σ.trans e0
        left_inv := fun e => Equiv.ext fun j => by simp
        right_inv := fun σ => Equiv.ext fun j => by simp }
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  rw [hcard_equiv, Fintype.card_prod] at hle
  have hcard_T : Fintype.card T = (Finset.univ.filter fun t : Fin n → S =>
      ∀ z : S, (Finset.univ.filter fun j : Fin n => t j = z).card = f z.1).card := by
    simp [T, Fintype.card_subtype]
  have hcard_P : Fintype.card PermProd = ∏ z ∈ S, (f z).factorial := by
    simp only [PermProd, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
    exact Finset.prod_coe_sort S fun z => (f z).factorial
  rw [hcard_T, hcard_P] at hle
  exact hle

/-- **Bellare–Rompel moment bound**:
For `2 ≤ m`, a `2m`-wise independent hash family `h : ι → X → Y`, `[0, 1]`-valued score functions
`g z : Y → ℝ` on `R : Finset X` with total expectation `∑ z ∈ R, 𝔼 y, g z y ≤ μ` (`0 ≤ μ`),
the `2m`-th central moment satisfies
`𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤ 8 * (μ * (2 * m) + (2 * m) ^ 2) ^ m`. -/
theorem bellare_rompel_moment {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 2 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) :
    𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) ≤
      8 * (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m := by
  classical
  have := hh.nonempty
  let p (z : X) : ℝ := 𝔼 y, g z y
  let Z (z : X) (y : Y) : ℝ := g z y - p z
  have hp0 : ∀ z ∈ R, 0 ≤ p z := fun z hz => expect_nonneg fun y _ => (hg z hz y).1
  have hsum_p0 : 0 ≤ ∑ z ∈ R, p z := sum_nonneg hp0
  have hμ0 : 0 ≤ μ := hsum_p0.trans hmean
  -- Step 1: Expand `(∑ z ∈ R, Z z (h i z)) ^ (2 * m)` and drop tuples with singleton fibers.
  let Tvalid : Finset (Fin (2 * m) → X) :=
    (Fintype.piFinset fun _ : Fin (2 * m) => R).filter fun t =>
      ∀ z ∈ Finset.univ.image t, 2 ≤ (Finset.univ.filter fun j => t j = z).card
  have hexp_le : 𝔼 i, (∑ z ∈ R, Z z (h i z)) ^ (2 * m) ≤
      ∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z := by
    simp only [sum_pow']
    rw [expect_sum_comm]
    have hterm : ∀ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) => R),
        𝔼 i, ∏ j, Z (t j) (h i (t j)) ≤
          if ∀ z ∈ Finset.univ.image t, 2 ≤ (Finset.univ.filter fun j => t j = z).card then
            ∏ z ∈ Finset.univ.image t, p z
          else 0 := by
      intro t ht
      have htR : ∀ z ∈ Finset.univ.image t, z ∈ R := by
        intro z hz
        obtain ⟨j, -, rfl⟩ := mem_image.mp hz
        exact Fintype.mem_piFinset.mp ht j
      have hprod (i : ι) : ∏ j, Z (t j) (h i (t j)) =
          ∏ z ∈ Finset.univ.image t, Z z (h i z) ^ (Finset.univ.filter fun j => t j = z).card :=
        Finset.prod_comp (fun z => Z z (h i z)) t
      simp only [hprod]
      rw [hh.expect_prod (card_image_le.trans (by simp))
        fun z y => Z z y ^ (Finset.univ.filter fun j => t j = z).card]
      split_ifs with hall2
      · refine (le_abs_self _).trans ?_
        rw [abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun z hz =>
          abs_expect_sub_expect_pow_le (g z) (hg z (htR z hz)) (hall2 z hz)
      · push Not at hall2
        obtain ⟨z, hz, hlt2⟩ := hall2
        obtain ⟨j, -, rfl⟩ := mem_image.mp hz
        have hpos : 0 < (Finset.univ.filter fun j' => t j' = t j).card :=
          card_pos.mpr ⟨j, by simp⟩
        have hc1 : (Finset.univ.filter fun j' => t j' = t j).card = 1 := by omega
        rw [prod_eq_zero hz (by simp only [hc1, pow_one, Z, p]; exact Fintype.expect_balance _)]
    calc ∑ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) => R), 𝔼 i, ∏ j, Z (t j) (h i (t j))
        ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin (2 * m) => R),
            if ∀ z ∈ Finset.univ.image t, 2 ≤ (Finset.univ.filter fun j => t j = z).card then
              ∏ z ∈ Finset.univ.image t, p z
            else 0 := Finset.sum_le_sum hterm
      _ = ∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z := by
          rw [Finset.sum_filter]
  -- Step 2: Generating-function bound via finite polynomial `P(x) = ∑ c ∈ Icc 2 (2m), x^c / c!`.
  let x : ℝ := (2 * (m : ℝ)) / Real.sqrt (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2)
  have hden_pos : 0 < μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2 := by positivity
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hden_pos)]
    have h1 : (2 * (m : ℝ)) ^ 2 ≤ μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2 := by nlinarith
    calc 2 * (m : ℝ) = Real.sqrt ((2 * (m : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
  let Px : ℝ := ∑ c ∈ Finset.Icc 2 (2 * m), x ^ c / (c.factorial : ℝ)
  have hPx_le : Px ≤ (3 / 4 : ℝ) * x ^ 2 := by
    calc Px = ∑ c ∈ Finset.Icc 2 (2 * m), x ^ c * ((c.factorial : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun c _ => div_eq_mul_inv _ _
      _ ≤ ∑ c ∈ Finset.Icc 2 (2 * m), x ^ 2 * ((c.factorial : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun c hc => ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hx_pos.le hx_le1 (Finset.mem_Icc.mp hc).1) (by positivity)
      _ = x ^ 2 * ∑ c ∈ Finset.Icc 2 (2 * m), ((c.factorial : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ x ^ 2 * (3 / 4) :=
          mul_le_mul_of_nonneg_left (sum_inv_factorial_Icc_le (2 * m)) (by positivity)
      _ = (3 / 4 : ℝ) * x ^ 2 := mul_comm _ _
  -- Group `Tvalid` by image `S ⊆ R` and fiber multiplicity function `f : S → Icc 2 (2m)`.
  have hgf_le :
      (∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z) * (x ^ (2 * m) / ((2 * m).factorial : ℝ)) ≤
      ∏ z ∈ R, (1 + p z * Px) := by
    rw [Finset.prod_one_add]
    have hS_group :
        (∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z) =
          ∑ S ∈ R.powerset,
            (Tvalid.filter fun t => Finset.univ.image t = S).card * ∏ z ∈ S, p z := by
      have hfib :
          Tvalid = R.powerset.biUnion fun S => Tvalid.filter fun t => Finset.univ.image t = S := by
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
        constructor
        · intro ht
          refine ⟨Finset.univ.image t, ?_, ht, rfl⟩
          intro z hz
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
          have ht1 : t ∈ Fintype.piFinset fun _ : Fin (2 * m) => R := by
            simp only [Tvalid, Finset.mem_filter] at ht
            exact ht.1
          exact Fintype.mem_piFinset.mp ht1 j
        · rintro ⟨_, _, ht, _⟩; exact ht
      conv_lhs => rw [hfib]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S _ => ?_
        calc ∑ t ∈ Tvalid.filter (fun t => Finset.univ.image t = S), ∏ z ∈ Finset.univ.image t, p z
            = ∑ _t ∈ Tvalid.filter (fun t => Finset.univ.image t = S), ∏ z ∈ S, p z :=
              Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      · intro S₁ _ S₂ _ hne s hs₁ hs₂ t ht
        exact False.elim (hne ((Finset.mem_filter.mp (hs₁ ht)).2.symm.trans
          (Finset.mem_filter.mp (hs₂ ht)).2))
    rw [hS_group, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hSR => ?_
    have hSR' : S ⊆ R := Finset.mem_powerset.mp hSR
    have hprod_p_nn : 0 ≤ ∏ z ∈ S, p z := Finset.prod_nonneg fun z hz => hp0 z (hSR' hz)
    have hRHS_eq : ∏ z ∈ S, p z * Px = (∏ z ∈ S, p z) * ∏ _z ∈ S, Px := Finset.prod_mul_distrib
    rw [hRHS_eq]
    have hLHS_eq :
        ((Tvalid.filter fun t => Finset.univ.image t = S).card : ℝ) * (∏ z ∈ S, p z) *
          (x ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        (∏ z ∈ S, p z) * (((Tvalid.filter fun t => Finset.univ.image t = S).card : ℝ) *
          (x ^ (2 * m) / ((2 * m).factorial : ℝ))) := by ring
    rw [hLHS_eq]
    refine mul_le_mul_of_nonneg_left ?_ hprod_p_nn
    -- Expand `∏ _z ∈ S, Px = ∑ f : S → Icc 2 (2m), ∏ z : S, x^(f z) / (f z)!`.
    let Fdom : Finset (∀ _z : S, ℕ) := Fintype.piFinset fun _ : S => Finset.Icc 2 (2 * m)
    let Fsum : Finset (∀ _z : S, ℕ) := Fdom.filter fun f => ∑ z : S, f z = 2 * m
    have hprod_Px : ∏ _z ∈ S, Px =
        ∑ f ∈ Fdom, ∏ z : S, x ^ (f z) / ((f z).factorial : ℝ) := by
      have h1 : ∏ _z ∈ S, Px =
          ∏ _z : S, ∑ c : Finset.Icc 2 (2 * m), x ^ c.1 / ((c.1).factorial : ℝ) := by
        rw [← Finset.prod_coe_sort S (fun _ => Px)]
        refine Finset.prod_congr rfl fun _ _ => ?_
        dsimp only [Px]
        rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 2 (2 * m))
          (fun c => x ^ c / (c.factorial : ℝ))]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_bij (fun (f : ∀ _z : S, Finset.Icc 2 (2 * m)) _ => fun z => (f z).1)
        ?_ ?_ ?_ ?_
      · intro f _; exact Fintype.mem_piFinset.mpr fun z => (f z).2
      · intro f₁ _ f₂ _ heq
        funext z; exact Subtype.ext (congrFun heq z)
      · intro f hf
        exact ⟨fun z => ⟨f z, Fintype.mem_piFinset.mp hf z⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hprod_Px]
    -- Bound the sum over `Fsum ⊆ Fdom`.
    have hFsum_le :
        ∑ f ∈ Fsum, ∏ z : S, x ^ (f z) / ((f z).factorial : ℝ) ≤
          ∑ f ∈ Fdom, ∏ z : S, x ^ (f z) / ((f z).factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => by positivity
    refine le_trans ?_ hFsum_le
    -- Partition `Tvalid.filter (image = S)` by fiber-size profile `f ∈ Fsum`.
    let TS := Tvalid.filter fun t => Finset.univ.image t = S
    let profile (t : Fin (2 * m) → X) : S → ℕ :=
      fun z => (Finset.univ.filter fun j => t j = z.1).card
    have hTS_part : TS.card = ∑ f ∈ Fsum, (TS.filter fun t => profile t = f).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ht
          refine ⟨profile t, ?_, ht, rfl⟩
          have htV : t ∈ Tvalid := (Finset.mem_filter.mp ht).1
          have himg : Finset.univ.image t = S := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun z => ?_, ?_⟩
          · have ht2 :
                ∀ z ∈ Finset.univ.image t, 2 ≤ (Finset.univ.filter fun j => t j = z).card := by
              simp only [Tvalid, Finset.mem_filter] at htV
              exact htV.2
            refine Finset.mem_Icc.mpr ⟨ht2 z.1 (himg ▸ z.2), ?_⟩
            exact (Finset.card_filter_le _ _).trans_eq (by simp)
          · have hsum_fib := Finset.card_eq_sum_card_image t (Finset.univ : Finset (Fin (2 * m)))
            rw [himg] at hsum_fib
            dsimp only [profile]
            rw [Finset.univ_eq_attach, Finset.sum_attach S
              (fun z => (Finset.univ.filter fun j : Fin (2 * m) => t j = z).card)]
            simpa using hsum_fib.symm
        · rintro ⟨_, _, ht, _⟩; exact ht
      · intro f₁ _ f₂ _ hne s hs₁ hs₂ t ht
        exact False.elim (hne ((Finset.mem_filter.mp (hs₁ ht)).2.symm.trans
          (Finset.mem_filter.mp (hs₂ ht)).2))
    rw [hTS_part, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun f hf => ?_
    have hfsum : ∑ z : S, f z = 2 * m := (Finset.mem_filter.mp hf).2
    -- Inject `TS.filter (profile = f)` into `{t : Fin (2m) → S | ...}` and apply fiber count.
    let fExt : X → ℕ := fun z => if hz : z ∈ S then f ⟨z, hz⟩ else 0
    have hfExt_sum : ∑ z ∈ S, fExt z = 2 * m := by
      have : ∑ z ∈ S, fExt z = ∑ z : S, f z := by
        rw [← Finset.sum_coe_sort S fExt]
        refine Finset.sum_congr rfl fun z _ => by simp [fExt, z.2]
      exact this.trans hfsum
    have hcard_fib :
        (TS.filter fun t => profile t = f).card * ∏ z : S, (f z).factorial ≤ (2 * m).factorial := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp at hfsum; omega
      · have hcard_le : (TS.filter fun t => profile t = f).card ≤
            (Finset.univ.filter fun t : Fin (2 * m) → S =>
              ∀ z : S,
                (Finset.univ.filter fun j : Fin (2 * m) => t j = z).card = fExt z.1).card := by
          let toS (t : Fin (2 * m) → X) (j : Fin (2 * m)) : S :=
            if h : t j ∈ S then ⟨t j, h⟩ else ⟨z₀, hz₀⟩
          refine Finset.card_le_card_of_injOn toS ?_ ?_
          · intro t ht
            obtain ⟨htS, hprof⟩ := Finset.mem_filter.mp ht
            have himg : Finset.univ.image t = S := (Finset.mem_filter.mp htS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => ?_⟩
            have hfilt : (Finset.univ.filter fun j : Fin (2 * m) => toS t j = z) =
                Finset.univ.filter fun j : Fin (2 * m) => t j = z.1 := by
              ext j
              have htj : t j ∈ S := himg ▸ Finset.mem_image_of_mem t (Finset.mem_univ j)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, toS, htj, ↓reduceDIte,
                Subtype.ext_iff]
            rw [hfilt]
            have hz_prof : (Finset.univ.filter fun j : Fin (2 * m) => t j = z.1).card = f z :=
              congrFun hprof z
            simp only [fExt, z.2, ↓reduceDIte]
            exact hz_prof
          · intro t₁ ht₁ t₂ ht₂ heq
            have himg₁ : Finset.univ.image t₁ = S :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
            have himg₂ : Finset.univ.image t₂ = S :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
            funext j
            have h1 : t₁ j ∈ S := himg₁ ▸ Finset.mem_image_of_mem t₁ (Finset.mem_univ j)
            have h2 : t₂ j ∈ S := himg₂ ▸ Finset.mem_image_of_mem t₂ (Finset.mem_univ j)
            have hj := congrArg Subtype.val (congrFun heq j)
            simpa only [toS, h1, h2, ↓reduceDIte] using hj
        have hprod_eq : ∏ z : S, (f z).factorial = ∏ z ∈ S, (fExt z).factorial := by
          rw [← Finset.prod_coe_sort S fun z => (fExt z).factorial]
          refine Finset.prod_congr rfl fun z _ => by simp [fExt, z.2]
        rw [hprod_eq]
        exact (Nat.mul_le_mul_right _ hcard_le).trans
          (card_tuples_fiber_mul_le (2 * m) S fExt hfExt_sum)
    have hcard_real :
        ((TS.filter fun t => profile t = f).card : ℝ) *
          (∏ z : S, ((f z).factorial : ℝ)) ≤ ((2 * m).factorial : ℝ) := by
      have h1 : ((TS.filter fun t => profile t = f).card * ∏ z : S, (f z).factorial : ℕ) ≤
          (2 * m).factorial := hcard_fib
      exact_mod_cast h1
    have hprod_x : ∏ z : S, x ^ (f z) = x ^ (2 * m) := by
      rw [Finset.prod_pow_eq_pow_sum, hfsum]
    have hprod_div : ∏ z : S, x ^ (f z) / ((f z).factorial : ℝ) =
        x ^ (2 * m) / ∏ z : S, ((f z).factorial : ℝ) := by
      rw [Finset.prod_div_distrib, hprod_x]
    rw [hprod_div]
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
    have hpfac_pos : (0 : ℝ) < ∏ z : S, ((f z).factorial : ℝ) :=
      Finset.prod_pos fun z _ => by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hfac_pos hpfac_pos]
    have hxpow_nn : (0 : ℝ) ≤ x ^ (2 * m) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcard_real hxpow_nn
    linarith
  -- Step 3: Upper-bound `∏ z ∈ R, (1 + p z * Px) ≤ exp (3m / 2)` and finish.
  have hprod_exp : ∏ z ∈ R, (1 + p z * Px) ≤ Real.exp (3 * (m : ℝ) / 2) := by
    have hPx_nn : 0 ≤ Px := Finset.sum_nonneg fun _ _ => by positivity
    have hstep1_aux : ∀ S ⊆ R, ∏ z ∈ S, (1 + p z * Px) ≤ ∏ z ∈ S, Real.exp (p z * Px) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert z S hz ih =>
        intro hsub
        rw [Finset.prod_insert hz, Finset.prod_insert hz]
        have hSsub : S ⊆ R := (Finset.subset_insert z S).trans hsub
        exact mul_le_mul (by linarith [Real.add_one_le_exp (p z * Px)]) (ih hSsub)
          (Finset.prod_nonneg fun w hw => by linarith [mul_nonneg (hp0 w (hSsub hw)) hPx_nn])
          (Real.exp_pos _).le
    have hstep1 := hstep1_aux R Subset.rfl
    rw [← Real.exp_sum] at hstep1
    refine hstep1.trans (Real.exp_le_exp.mpr ?_)
    have hsum_le : ∑ z ∈ R, p z * Px ≤ μ * ((3 / 4 : ℝ) * x ^ 2) := by
      rw [← Finset.sum_mul]
      have hPx_nn : 0 ≤ Px := Finset.sum_nonneg fun _ _ => by positivity
      calc (∑ z ∈ R, p z) * Px ≤ μ * Px := mul_le_mul_of_nonneg_right hmean hPx_nn
        _ ≤ μ * ((3 / 4 : ℝ) * x ^ 2) := mul_le_mul_of_nonneg_left hPx_le hμ0
    have hμx2 : μ * x ^ 2 ≤ 2 * (m : ℝ) := by
      have hx2 : x ^ 2 = (2 * (m : ℝ)) ^ 2 / (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) := by
        simp only [x, div_pow, Real.sq_sqrt hden_pos.le]
      rw [hx2, mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith
    linarith
  have hTvalid_le : ∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z ≤
      ((2 * m).factorial : ℝ) / x ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2) := by
    have hxpow_pos : (0 : ℝ) < x ^ (2 * m) := by positivity
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
    have hcomb := hgf_le.trans hprod_exp
    rw [mul_div_assoc', div_le_iff₀ hfac_pos] at hcomb
    rw [div_mul_eq_mul_div, le_div_iff₀ hxpow_pos]
    linarith
  have hx_inv_pow : ((2 * m).factorial : ℝ) / x ^ (2 * m) =
      ((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ (2 * m) *
        (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m := by
    have hx2 : x ^ 2 = (2 * (m : ℝ)) ^ 2 / (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) := by
      simp only [x, div_pow, Real.sq_sqrt hden_pos.le]
    have hx2m : x ^ (2 * m) =
        (2 * (m : ℝ)) ^ (2 * m) / (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m := by
      rw [pow_mul, hx2, div_pow, ← pow_mul]
    rw [hx2m, div_div_eq_mul_div, mul_div_right_comm]
  calc 𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m)
      ≤ ∑ t ∈ Tvalid, ∏ z ∈ Finset.univ.image t, p z := hexp_le
    _ ≤ ((2 * m).factorial : ℝ) / x ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2) := hTvalid_le
    _ = (((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ (2 * m) * Real.exp (3 * (m : ℝ) / 2)) *
          (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m := by rw [hx_inv_pow]; ring
    _ ≤ 8 * (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m :=
        mul_le_mul_of_nonneg_right (bellare_rompel_const_le hm) (by positivity)

/-- **Bellare–Rompel tail bound**:
For an even integer `2 * m` (`2 ≤ m`), a `2m`-wise independent hash family `h : ι → X → Y`,
`[0, 1]`-valued score functions `g z : Y → ℝ` on `R : Finset X` with total expectation at most `μ`,
and any `a > 0`, the fraction of seeds where `|∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)| ≥ a` is at
most `8 * ((μ * (2 * m) + (2 * m) ^ 2) / a ^ 2) ^ m`. -/
theorem bellare_rompel_tail {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {m : ℕ} (hm : 2 ≤ m) {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (2 * m) h) (R : Finset X) (g : X → Y → ℝ)
    (hg : ∀ z ∈ R, ∀ y, g z y ∈ Set.Icc 0 1) {μ a : ℝ}
    (hmean : ∑ z ∈ R, (𝔼 y, g z y) ≤ μ) (ha : 0 < a) :
    ((Finset.univ.filter fun i : ι =>
        a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|).card : ℝ) / (Fintype.card ι : ℝ) ≤
      8 * ((μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) / a ^ 2) ^ m := by
  classical
  have := hh.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Bad := Finset.univ.filter fun i : ι => a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)|
  have hmarkov : (Bad.card : ℝ) / (Fintype.card ι : ℝ) * a ^ (2 * m) ≤
      𝔼 i, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) := by
    rw [Fintype.expect_eq_sum_div_card]
    have h1 : (Bad.card : ℝ) / (Fintype.card ι : ℝ) * a ^ (2 * m) =
        (∑ _i ∈ Bad, a ^ (2 * m)) / (Fintype.card ι : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    calc ∑ _i ∈ Bad, a ^ (2 * m)
        ≤ ∑ i ∈ Bad, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have habs : a ≤ |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)| := (Finset.mem_filter.mp hi).2
          have heven : |∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)| ^ (2 * m) =
              (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) := by
            rw [pow_mul, sq_abs, ← pow_mul]
          rw [← heven]
          exact pow_le_pow_left₀ ha.le habs (2 * m)
      _ ≤ ∑ i : ι, (∑ z ∈ R, (g z (h i z) - 𝔼 y, g z y)) ^ (2 * m) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
          rw [pow_mul]; positivity
  have hmom := bellare_rompel_moment hm hh R g hg hmean
  have hcomb : (Bad.card : ℝ) / (Fintype.card ι : ℝ) * a ^ (2 * m) ≤
      8 * (μ * (2 * (m : ℝ)) + (2 * (m : ℝ)) ^ 2) ^ m := hmarkov.trans hmom
  have hapow_pos : (0 : ℝ) < a ^ (2 * m) := by positivity
  rw [div_pow, ← pow_mul, mul_div_assoc', le_div_iff₀ hapow_pos]
  exact hcomb

end CslibFrontier.Probability
