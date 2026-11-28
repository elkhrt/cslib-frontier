module

public import CslibFrontier.Computability.Complexity.PTMBlockCollapse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freivalds–Karpinski Space Lower Bound for Probabilistic Turing Machines

This module proves the Freivalds–Karpinski space lower bound theorem for probabilistic
Turing machines under standard Lean axioms, combining the Directed Matrix-Tree Theorem and
Dwork–Stockmeyer multiplicative perturbation bound (`AbsorptionPerturbation`) with PTM block
collapse (`PTMBlockCollapse`) and a multiplicative bucket-profile pigeonhole argument.

## Main definitions

* `CslibFrontier.Computability.FKWitness`: a family of word sets `W m` satisfying the
  Freivalds–Karpinski polynomial-length, exponential-cardinality, and context-separation conditions
  for disjoint languages `A, B`.

## Main results

* `CslibFrontier.Computability.freivalds_karpinski_space_lower_bound`: if a PTM with space bound `S`
  separates `A` and `B` with bounded error, and `(A, B)` admits a Freivalds–Karpinski witness
  family with context-length bound `h`, then `S (h m)` cannot be `o(log₂ m)`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators
open CslibFrontier.Probability.MarkovChain

/-- A Freivalds–Karpinski witness family for disjoint languages `A, B ⊆ Γ*`. -/
structure FKWitness {Γ : Type*} (A B : Set (List Γ)) where
  /-- Infinite index set of positive integers. -/
  I : Set ℕ
  /-- `I` is infinite. -/
  I_infinite : I.Infinite
  /-- Every `m ∈ I` is positive. -/
  I_pos : ∀ m ∈ I, 0 < m
  /-- Polynomial word-length bound `g(m)`. -/
  g : ℕ → ℕ
  /-- `g` is bounded by a polynomial. -/
  g_poly : ∃ C d : ℕ, ∀ m : ℕ, g m ≤ C * (m + 1) ^ d
  /-- Context-length bound `h(m)`. -/
  h : ℕ → ℕ
  /-- Exponential base `c > 1`. -/
  c : ℝ
  /-- `1 < c`. -/
  one_lt_c : 1 < c
  /-- Witness word sets `W m`. -/
  W : ℕ → Finset (List Γ)
  /-- All words in `W m` have length at most `g m`. -/
  len_le : ∀ m ∈ I, ∀ w ∈ W m, w.length ≤ g m
  /-- Cardinality lower bound `c ^ m ≤ |W m|`. -/
  card_ge : ∀ m ∈ I, c ^ m ≤ ((W m).card : ℝ)
  /-- Context separation for distinct `w, w' ∈ W m`. -/
  sep : ∀ m ∈ I, ∀ w ∈ W m, ∀ w' ∈ W m, w ≠ w' →
    ∃ u v : List Γ, (u ++ w ++ v).length ≤ h m ∧ (u ++ w' ++ v).length ≤ h m ∧
      ((u ++ w ++ v ∈ A ∧ u ++ w' ++ v ∈ B) ∨ (u ++ w ++ v ∈ B ∧ u ++ w' ++ v ∈ A))

/-- Bucket encoding: `0` iff `x ≤ 0`, else `min (⌊log(1/x)/δ⌋ + 1) B`. -/
private noncomputable def fkBucketOf (δ : ℝ) (B : ℕ) (x : ℝ) : Fin (B + 1) :=
  if x ≤ 0 then ⟨0, by omega⟩
  else ⟨min (Nat.floor (Real.log (1 / x) / δ) + 1) B, by omega⟩

private theorem fk_bucket_close (δ : ℝ) (hδ : 0 < δ) (B : ℕ) (hB : 1 ≤ B) (x x' : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hx'0 : 0 ≤ x') (hx'1 : x' ≤ 1)
    (hmin_x : 0 < x → Real.exp (-(B : ℝ) * δ) ≤ x)
    (hmin_x' : 0 < x' → Real.exp (-(B : ℝ) * δ) ≤ x')
    (hbeq : fkBucketOf δ B x = fkBucketOf δ B x') :
    Real.exp (-δ) * x ≤ x' ∧ x' ≤ Real.exp δ * x := by
  have hval : (fkBucketOf δ B x).val = (fkBucketOf δ B x').val := congrArg Fin.val hbeq
  by_cases hxp : x ≤ 0
  · have hx_eq : x = 0 := le_antisymm hxp hx0
    by_cases hx'p : x' ≤ 0
    · simp [hx_eq, le_antisymm hx'p hx'0]
    · simp only [fkBucketOf, hxp, hx'p, ↓reduceIte] at hval; omega
  · have hx_pos : 0 < x := lt_of_not_ge hxp
    have hx'_pos : 0 < x' := by
      by_contra hle
      simp only [fkBucketOf, hxp, not_lt.mp hle, ↓reduceIte] at hval; omega
    have hval' : min (Nat.floor (Real.log (1 / x) / δ) + 1) B =
        min (Nat.floor (Real.log (1 / x') / δ) + 1) B := by
      simpa [fkBucketOf, hxp, not_le.mpr hx'_pos] using hval
    have hlog_x : Real.log (1 / x) / δ ≤ (B : ℝ) := by
      rw [div_le_iff₀ hδ, one_div, Real.log_inv]
      have h1 := Real.log_le_log (Real.exp_pos _) (hmin_x hx_pos)
      rw [Real.log_exp] at h1; linarith
    have hlog_x' : Real.log (1 / x') / δ ≤ (B : ℝ) := by
      rw [div_le_iff₀ hδ, one_div, Real.log_inv]
      have h1 := Real.log_le_log (Real.exp_pos _) (hmin_x' hx'_pos)
      rw [Real.log_exp] at h1; linarith
    have hdiff : |Real.log (1 / x) / δ - Real.log (1 / x') / δ| ≤ 1 := by
      set k := Nat.floor (Real.log (1 / x) / δ)
      set k' := Nat.floor (Real.log (1 / x') / δ)
      have hnn_x : 0 ≤ Real.log (1 / x) / δ :=
        div_nonneg (Real.log_nonneg (one_le_one_div hx_pos hx1)) (le_of_lt hδ)
      have hnn_x' : 0 ≤ Real.log (1 / x') / δ :=
        div_nonneg (Real.log_nonneg (one_le_one_div hx'_pos hx'1)) (le_of_lt hδ)
      have hk_le : (k : ℝ) ≤ Real.log (1 / x) / δ := Nat.floor_le hnn_x
      have hk_lt : Real.log (1 / x) / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk'_le : (k' : ℝ) ≤ Real.log (1 / x') / δ := Nat.floor_le hnn_x'
      have hk'_lt : Real.log (1 / x') / δ < (k' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_le_B : k ≤ B := Nat.cast_le.mp (hk_le.trans hlog_x)
      have hk'_le_B : k' ≤ B := Nat.cast_le.mp (hk'_le.trans hlog_x')
      have hkeq : k = k' ∨ (k = B ∧ k' = B - 1) ∨ (k = B - 1 ∧ k' = B) ∨ (B ≤ k ∧ B ≤ k') := by
        rcases le_total (k + 1) B with h1 | h1 <;> rcases le_total (k' + 1) B with h2 | h2
        · rw [Nat.min_eq_left h1, Nat.min_eq_left h2] at hval'; omega
        · rw [Nat.min_eq_left h1, Nat.min_eq_right h2] at hval'; omega
        · rw [Nat.min_eq_right h1, Nat.min_eq_left h2] at hval'; omega
        · rw [Nat.min_eq_right h1, Nat.min_eq_right h2] at hval'; omega
      rcases hkeq with hk_eq | ⟨hk_eq, hk'_eq⟩ | ⟨hk_eq, hk'_eq⟩ | ⟨hkB, hk'B⟩
      · rw [hk_eq] at hk_le hk_lt
        rw [abs_le]; constructor <;> linarith
      · rw [hk_eq] at hk_le
        have hkB' : Real.log (1 / x) / δ = (B : ℝ) := le_antisymm hlog_x hk_le
        have : (k' : ℝ) = (B : ℝ) - 1 := by rw [hk'_eq, Nat.cast_sub hB, Nat.cast_one]
        rw [abs_le]; constructor <;> linarith
      · rw [hk'_eq] at hk'_le
        have hk'B' : Real.log (1 / x') / δ = (B : ℝ) := le_antisymm hlog_x' hk'_le
        have : (k : ℝ) = (B : ℝ) - 1 := by rw [hk_eq, Nat.cast_sub hB, Nat.cast_one]
        rw [abs_le]; constructor <;> linarith
      · have hk1 : Real.log (1 / x) / δ = (B : ℝ) :=
          le_antisymm hlog_x ((Nat.cast_le.mpr hkB).trans hk_le)
        have hk2 : Real.log (1 / x') / δ = (B : ℝ) :=
          le_antisymm hlog_x' ((Nat.cast_le.mpr hk'B).trans hk'_le)
        rw [hk1, hk2, sub_self, abs_zero]; norm_num
    have hlog_diff : |Real.log x - Real.log x'| ≤ δ := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv] at hdiff
      have h1 : |-Real.log x / δ - -Real.log x' / δ| = |Real.log x - Real.log x'| / δ := by
        rw [← sub_div, abs_div, abs_of_pos hδ]; congr 1
        rw [show -Real.log x - -Real.log x' = -(Real.log x - Real.log x') from by ring, abs_neg]
      rw [h1, div_le_one hδ] at hdiff; exact hdiff
    rw [abs_le] at hlog_diff
    constructor
    · exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hx_pos) hx'_pos).mp
        (by rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hx_pos),
          Real.log_exp]; linarith)
    · exact (Real.log_le_log_iff hx'_pos (mul_pos (Real.exp_pos _) hx_pos)).mp
        (by rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hx_pos),
          Real.log_exp]; linarith)

private theorem fk_exists_large_m {Q Γ K : Type*}
    [Fintype Q] [Fintype K] [DecidableEq Q]
    {A B : Set (List Γ)} (F : FKWitness A B) (M : PTM Q Γ K) {S : ℕ → ℝ}
    (hlittleo : (fun m : ℕ => S (F.h m)) =o[Filter.atTop] (fun m : ℕ => Real.logb 2 (m : ℝ)))
    {ratio : ℝ} (hratio_gt1 : 1 < ratio) :
    ∃ m ∈ F.I, 16 ≤ m ∧
      let s := Nat.floor (max 1 (S (F.h m)))
      let K_int := Fintype.card (PTMIntState Q K s)
      let N_rows := 2 * Fintype.card (PTMNHInt M s)
      let N_cols := 2 * K_int + 3
      let δ := Real.log ratio / (8 * (N_rows + 1 : ℝ))
      let B_b := Nat.ceil ((K_int * F.g m : ℝ) * Real.log 2 / δ) + 1
      ((B_b + 1 : ℕ) : ℝ) ^ (N_rows * N_cols) < ((F.W m).card : ℝ) - 1 := by
  classical
  obtain ⟨Cg, dg, hg_poly⟩ := F.g_poly
  have hlog_ratio_pos : 0 < Real.log ratio := Real.log_pos hratio_gt1
  let qCard : ℕ := max 1 (Fintype.card Q)
  let kCard : ℕ := max 2 (Fintype.card K)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkCard_gt1 : (1 : ℝ) < (kCard : ℝ) := by
    have : 2 ≤ kCard := le_max_left _ _; exact_mod_cast (by omega : 1 < kCard)
  have hlog_kCard_pos : 0 < Real.log (kCard : ℝ) := Real.log_pos hkCard_gt1
  have hlog_c_pos : 0 < Real.log F.c := Real.log_pos F.one_lt_c
  let η : ℝ := Real.log 2 / (8 * Real.log (kCard : ℝ))
  have hη_pos : 0 < η := by positivity
  have hev_S : ∀ᶠ m : ℕ in Filter.atTop, |S (F.h m)| ≤ η * |Real.logb 2 (m : ℝ)| :=
    (Asymptotics.isLittleO_iff.mp hlittleo) hη_pos
  have hlog_le_rpow : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    intro x hx
    have hpos : 0 < x := by linarith
    have h1 := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hpos _), Real.log_rpow hpos] at h1; linarith
  let C₁ : ℝ := (qCard : ℝ) * (kCard : ℝ)
  let C_ent : ℝ := 16 * (C₁ + 1) ^ 2
  let C_B : ℝ := 64 * (C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio + 1) +
    4
  let C_tot : ℝ := C_ent * (Real.log C_B + 4 * ((dg : ℝ) + 2))
  have hCB_gt1 : 1 < C_B := by
    have : 0 ≤ 64 * (C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio +
      1) := by positivity
    dsimp [C_B]; linarith
  have hC_tot_pos : 0 < C_tot := by
    have : 0 < Real.log C_B := Real.log_pos hCB_gt1
    have : 0 < C_ent := by positivity
    positivity
  have hev_final : ∀ᶠ m : ℕ in Filter.atTop,
      16 ≤ m ∧
      S (F.h m) ≤ η * Real.logb 2 (m : ℝ) ∧
      η * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 / 8 : ℝ) ∧
      C_tot * (m : ℝ) ^ (3 / 4 : ℝ) < (m : ℝ) * Real.log F.c - Real.log 2 ∧
      (2 : ℝ) ≤ F.c ^ m := by
    have he1 : ∀ᶠ m : ℕ in Filter.atTop, 16 ≤ m := Filter.eventually_ge_atTop 16
    have he2 : ∀ᶠ m : ℕ in Filter.atTop, S (F.h m) ≤ η * Real.logb 2 (m : ℝ) := by
      filter_upwards [hev_S, Filter.eventually_ge_atTop 2] with m hm hm2
      have hlb_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
      rw [abs_of_nonneg hlb_nn] at hm
      exact (le_abs_self _).trans hm
    have he3 : ∀ᶠ m : ℕ in Filter.atTop, η * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((16 * η / Real.log 2) ^ 16)
      filter_upwards [Filter.eventually_ge_atTop (max 2 N₀)] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hlog16 : Real.log (m : ℝ) ≤ 16 * (m : ℝ) ^ (1 / 16 : ℝ) := by
        have h1 := Real.add_one_le_exp (Real.log ((m : ℝ) ^ (1 / 16 : ℝ)))
        rw [Real.exp_log (Real.rpow_pos_of_pos hm_pos _), Real.log_rpow hm_pos] at h1
        linarith
      have hbase : 16 * η / Real.log 2 ≤ (m : ℝ) ^ (1 / 16 : ℝ) := by
        have h1 : (16 * η / Real.log 2) ^ 16 ≤ (m : ℝ) := by
          have hle : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_right 2 N₀) hm)
          linarith
        have h2 : ((16 * η / Real.log 2) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) ≤ (m : ℝ) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        simpa using h2
      have hmul : (η / Real.log 2) * Real.log (m : ℝ) ≤ (m : ℝ) ^ (1 / 8 : ℝ) :=
        calc
          (η / Real.log 2) * Real.log (m : ℝ)
            ≤ (η / Real.log 2) * (16 * (m : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog16 (by positivity)
          _ = (16 * η / Real.log 2) * (m : ℝ) ^ (1 / 16 : ℝ) := by ring
          _ ≤ (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg (le_of_lt hm_pos) _)
          _ = (m : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      rw [Real.logb,
        show η * (Real.log (m : ℝ) / Real.log 2) = (η / Real.log 2) * Real.log (m : ℝ) by ring]
      exact hmul
    have he4 : ∀ᶠ m : ℕ in Filter.atTop,
        C_tot * (m : ℝ) ^ (3 / 4 : ℝ) < (m : ℝ) * Real.log F.c - Real.log 2 := by
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * C_tot / Real.log F.c) ^ 4)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * Real.log 2 / Real.log F.c)
      filter_upwards [Filter.eventually_ge_atTop (max 1 (max N₁ N₂))] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hmN₁ : ((2 * C_tot / Real.log F.c) ^ 4) < (m : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast (le_trans (le_max_left N₁ N₂)
          (le_trans (le_max_right 1 _) hm)))
      have hmN₂ : 2 * Real.log 2 / Real.log F.c < (m : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast (le_trans (le_max_right N₁ N₂)
          (le_trans (le_max_right 1 _) hm)))
      have hroot : 2 * C_tot / Real.log F.c < (m : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : ((2 * C_tot / Real.log F.c) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) <
            (m : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hmN₁ (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        simpa using h1
      have hmul : C_tot * (m : ℝ) ^ (3 / 4 : ℝ) < (m : ℝ) * Real.log F.c / 2 := by
        have h1 : (2 * C_tot / Real.log F.c) * (m : ℝ) ^ (3 / 4 : ℝ) <
            (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right hroot (Real.rpow_pos_of_pos hm_pos _)
        rw [← Real.rpow_add hm_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at h1
        have h2 := mul_lt_mul_of_pos_left h1 (show 0 < Real.log F.c / 2 by positivity)
        have hsimp : Real.log F.c / 2 * ((2 * C_tot / Real.log F.c) * (m : ℝ) ^ (3 / 4 : ℝ)) =
            C_tot * (m : ℝ) ^ (3 / 4 : ℝ) := by
          field_simp [ne_of_gt hlog_c_pos]
        linarith
      have hlog2 : Real.log 2 < (m : ℝ) * Real.log F.c / 2 := by
        linarith [(div_lt_iff₀ hlog_c_pos).mp hmN₂]
      linarith
    have he5 : ∀ᶠ m : ℕ in Filter.atTop, (2 : ℝ) ≤ F.c ^ m :=
      Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt F.one_lt_c) 2
    filter_upwards [he1, he2, he3, he4, he5] with m h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_final
  obtain ⟨m, hmI, hmN⟩ := F.I_infinite.exists_gt N
  obtain ⟨hm16, hSm, hηm, hCtot, hc2⟩ := hN m (le_of_lt hmN)
  refine ⟨m, hmI, hm16, ?_⟩
  dsimp only
  set s := Nat.floor (max 1 (S (F.h m)))
  set K_int := Fintype.card (PTMIntState Q K s)
  set N_rows := 2 * Fintype.card (PTMNHInt M s)
  set N_cols := 2 * K_int + 3
  set δ := Real.log ratio / (8 * (N_rows + 1 : ℝ))
  set B_b := Nat.ceil ((K_int * F.g m : ℝ) * Real.log 2 / δ) + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hs_le_real : (s : ℝ) ≤ max 1 (η * Real.logb 2 (m : ℝ)) :=
    (Nat.floor_le (by positivity)).trans (max_le_max_left 1 hSm)
  have hs_le_pow : (s : ℝ) ≤ (m : ℝ) ^ (1 / 8 : ℝ) :=
    hs_le_real.trans (max_le (Real.one_le_rpow hm1 (by norm_num)) hηm)
  have hk_pow : ((kCard : ℝ) ^ s) ≤ (kCard : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) := by
    by_cases hs1 : s ≤ 1
    · calc
        (kCard : ℝ) ^ s ≤ (kCard : ℝ) ^ 1 := pow_le_pow_right₀ (le_of_lt hkCard_gt1) hs1
        _ = (kCard : ℝ) * 1 := by ring
        _ ≤ (kCard : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hm1 (by norm_num)) (by positivity)
    · have hS_gt1 : 1 < S (F.h m) := by
        by_contra hle
        have : max 1 (S (F.h m)) = 1 := max_eq_left (not_lt.mp hle)
        have : s = 1 := by simp [s, this]
        omega
      have hs_le_η : (s : ℝ) ≤ η * Real.logb 2 (m : ℝ) := by
        have hmax : max 1 (S (F.h m)) = S (F.h m) := max_eq_right (le_of_lt hS_gt1)
        calc
          (s : ℝ) ≤ max 1 (S (F.h m)) := Nat.floor_le (by positivity)
          _ = S (F.h m) := hmax
          _ ≤ η * Real.logb 2 (m : ℝ) := hSm
      have hlog_le : (s : ℝ) * Real.log (kCard : ℝ) ≤ (1 / 8 : ℝ) * Real.log (m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hs_le_η (le_of_lt hlog_kCard_pos)
        have hsimp : η * Real.logb 2 (m : ℝ) * Real.log (kCard : ℝ) =
          (1 / 8 : ℝ) * Real.log (m : ℝ) := by
          rw [Real.logb]; dsimp only [η]; field_simp [ne_of_gt hlog2_pos, ne_of_gt hlog_kCard_pos]
        linarith
      have hexp_le : (kCard : ℝ) ^ s ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < kCard),
          Real.rpow_def_of_pos hm_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hexp_le.trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (le_of_lt hm_pos) _) (le_of_lt hkCard_gt1))
  have hK_le : (K_int : ℝ) ≤ C₁ * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hcard_K : K_int = Fintype.card Q * s * Fintype.card K ^ s := by
      simp [K_int, Fintype.card_prod, Fintype.card_fin]; ring
    have hcard_le : (K_int : ℝ) ≤ (qCard : ℝ) * (s : ℝ) * (kCard : ℝ) ^ s := by
      rw [hcard_K]; push_cast
      have hq : (Fintype.card Q : ℝ) ≤ (qCard : ℝ) := by exact_mod_cast le_max_right 1 _
      have hk : (Fintype.card K : ℝ) ≤ (kCard : ℝ) := by exact_mod_cast le_max_right 2 _
      have hkp : (Fintype.card K : ℝ) ^ s ≤ (kCard : ℝ) ^ s :=
        pow_le_pow_left₀ (by positivity) hk s
      gcongr
    calc
      (K_int : ℝ) ≤ (qCard : ℝ) * (s : ℝ) * (kCard : ℝ) ^ s := hcard_le
      _ ≤ (qCard : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) * ((kCard : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) := by
          gcongr
      _ = C₁ * ((m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ)) := by dsimp [C₁]; ring
      _ = C₁ * (m : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hm_pos]; norm_num
  have hK1_le : (K_int : ℝ) + 1 ≤ (C₁ + 1) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    nlinarith only [hK_le, h1]
  have hNrows_le : (N_rows : ℝ) ≤ 2 * (K_int : ℝ) := by
    have hsub : Fintype.card (PTMNHInt M s) ≤ K_int := Fintype.card_subtype_le _
    dsimp only [N_rows]; push_cast
    linarith [show (Fintype.card (PTMNHInt M s) : ℝ) ≤ (K_int : ℝ) by exact_mod_cast hsub]
  have hprod_le : ((N_rows * N_cols : ℕ) : ℝ) ≤ C_ent * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((N_rows * N_cols : ℕ) : ℝ) ≤ 16 * ((K_int : ℝ) + 1) ^ 2 := by
      push_cast
      have hnc : (N_cols : ℝ) = 2 * (K_int : ℝ) + 3 := by dsimp [N_cols]; push_cast; ring
      nlinarith only [hNrows_le, hnc, show (0 : ℝ) ≤ (K_int : ℝ) by positivity]
    have h2 : ((K_int : ℝ) + 1) ^ 2 ≤ (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        ((K_int : ℝ) + 1) ^ 2 ≤ ((C₁ + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
        _ = (C₁ + 1) ^ 2 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    dsimp only [C_ent]; nlinarith only [h1, h2]
  have hB_le : ((B_b + 1 : ℕ) : ℝ) ≤ C_B * (m : ℝ) ^ (dg + 2) := by
    have hceil_lt : (Nat.ceil ((K_int * F.g m : ℝ) * Real.log 2 / δ) : ℝ) ≤
        (K_int * F.g m : ℝ) * Real.log 2 / δ + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hgm : (F.g m : ℝ) ≤ (Cg : ℝ) * ((m : ℝ) + 1) ^ dg := by exact_mod_cast hg_poly m
    have hm_plus1 : ((m : ℝ) + 1) ^ dg ≤ (2 * (m : ℝ)) ^ dg :=
      pow_le_pow_left₀ (by positivity) (by linarith) dg
    have hgm2 : (F.g m : ℝ) ≤ ((Cg : ℝ) + 1) * 2 ^ dg * (m : ℝ) ^ dg := by
      have h1 : (Cg : ℝ) * ((m : ℝ) + 1) ^ dg ≤ (Cg : ℝ) * (2 ^ dg * (m : ℝ) ^ dg) := by
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hm_plus1 (by positivity)
      have h2 : (Cg : ℝ) * (2 ^ dg * (m : ℝ) ^ dg) ≤ ((Cg : ℝ) + 1) * 2 ^ dg * (m : ℝ) ^ dg := by
        have hnn : 0 ≤ 2 ^ dg * (m : ℝ) ^ dg := by positivity
        calc
          (Cg : ℝ) * (2 ^ dg * (m : ℝ) ^ dg)
            ≤ ((Cg : ℝ) + 1) * (2 ^ dg * (m : ℝ) ^ dg) :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
          _ = ((Cg : ℝ) + 1) * 2 ^ dg * (m : ℝ) ^ dg := by ring
      linarith only [hgm, h1, h2]
    have hdiv_eq : (K_int * F.g m : ℝ) * Real.log 2 / δ =
        8 * (K_int : ℝ) * ((N_rows : ℝ) + 1) * (F.g m : ℝ) * (Real.log 2 / Real.log ratio) := by
      dsimp only [δ]; field_simp [ne_of_gt hlog_ratio_pos]
    have hKN_le : (K_int : ℝ) * ((N_rows : ℝ) + 1) ≤
      2 * (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (K_int : ℝ) * ((N_rows : ℝ) + 1) ≤ 2 * ((K_int : ℝ) + 1) ^ 2 := by
        nlinarith only [hNrows_le, show (0 : ℝ) ≤ (K_int : ℝ) by positivity]
      have h2 : ((K_int : ℝ) + 1) ^ 2 ≤ (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          ((K_int : ℝ) + 1) ^ 2 ≤ ((C₁ + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
          _ = (C₁ + 1) ^ 2 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
      linarith only [h1, h2]
    have hm_half_le : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    have hmain_term : (K_int * F.g m : ℝ) * Real.log 2 / δ ≤
        (C_B - 4) * (m : ℝ) ^ (dg + 2) := by
      rw [hdiv_eq]
      have h1 : 8 * (K_int : ℝ) * ((N_rows : ℝ) +
        1) * (F.g m : ℝ) * (Real.log 2 / Real.log ratio) ≤
          16 * (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) * (((Cg : ℝ) + 1) * 2 ^ dg * (m : ℝ) ^ dg) *
            (Real.log 2 / Real.log ratio + 1) := by
        have ha : 8 * ((K_int : ℝ) * ((N_rows : ℝ) + 1)) ≤
          16 * (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
          linarith only [hKN_le]
        have hrew : 8 * (K_int : ℝ) * ((N_rows : ℝ) + 1) =
          8 * ((K_int : ℝ) * ((N_rows : ℝ) + 1)) := by ring
        rw [hrew]
        have hb : Real.log 2 / Real.log ratio ≤ Real.log 2 / Real.log ratio + 1 := by linarith
        gcongr
      have h2 : 16 * (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) * (((Cg : ℝ) +
        1) * 2 ^ dg * (m : ℝ) ^ dg) *
          (Real.log 2 / Real.log ratio + 1) ≤ (C_B - 4) * (m : ℝ) ^ (dg + 2) := by
        have h3 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ dg ≤ (m : ℝ) ^ (dg + 2) := by
          rw [pow_add]
          nlinarith only [hm_half_le, show 0 ≤ (m : ℝ) ^ dg by positivity]
        have hCB4 : C_B - 4 =
          64 * (C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio + 1) := by
          dsimp [C_B]; ring
        rw [hCB4]
        have hfac : 0 ≤
          (C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio + 1) := by
            positivity
        have hrew : 16 * (C₁ + 1) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) *
            (((Cg : ℝ) + 1) * 2 ^ dg * (m : ℝ) ^ dg) * (Real.log 2 / Real.log ratio + 1) =
            16 * ((C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio + 1)) *
              ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ dg) := by ring
        have hrew2 : 64 * (C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg *
            (Real.log 2 / Real.log ratio + 1) * (m : ℝ) ^ (dg + 2) =
            64 * ((C₁ + 1) ^ 2 * ((Cg : ℝ) + 1) * 2 ^ dg * (Real.log 2 / Real.log ratio + 1)) *
              (m : ℝ) ^ (dg + 2) := by ring
        rw [hrew, hrew2]
        nlinarith only [h3, hfac, show 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ dg by positivity]
      linarith only [h1, h2]
    have hmpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (dg + 2) := one_le_pow₀ hm1
    have hB1 : ((B_b + 1 : ℕ) : ℝ) = (Nat.ceil ((K_int * F.g m : ℝ) * Real.log 2 / δ) : ℝ) + 2 :=
      by dsimp [B_b]; push_cast; ring
    rw [hB1]
    linarith only [hceil_lt, hmain_term, hmpow_ge1]
  have hlog_B : Real.log ((B_b + 1 : ℕ) : ℝ) ≤
    (Real.log C_B + 4 * ((dg : ℝ) + 2)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hB1_pos : (0 : ℝ) < ((B_b + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log hB1_pos hB_le
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    have h2 := hlog_le_rpow (m : ℝ) hm1
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hlogCB_nn : 0 ≤ Real.log C_B := le_of_lt (Real.log_pos hCB_gt1)
    have hdg_eq : ((dg + 2 : ℕ) : ℝ) = (dg : ℝ) + 2 := by push_cast; ring
    rw [hdg_eq] at h1
    have hdg_nn : (0 : ℝ) ≤ (dg : ℝ) + 2 := by positivity
    nlinarith only [h1, h2, h3, hlogCB_nn, hdg_nn]
  have hlog_prod : ((N_rows * N_cols : ℕ) : ℝ) * Real.log ((B_b + 1 : ℕ) : ℝ) ≤
    C_tot * (m : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      ((N_rows * N_cols : ℕ) : ℝ) * Real.log ((B_b + 1 : ℕ) : ℝ)
        ≤ (C_ent * (m : ℝ) ^ (1 / 2 : ℝ)) * ((Real.log C_B + 4 * ((dg : ℝ) +
          2)) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul hprod_le hlog_B (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤
            B_b + 1))) (by positivity)
      _ = C_tot * ((m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) := by dsimp [C_tot]; ring
      _ = C_tot * (m : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hexp_bound : ((B_b + 1 : ℕ) : ℝ) ^ (N_rows * N_cols) < F.c ^ m / 2 := by
    have hlt_log : Real.log (((B_b + 1 : ℕ) : ℝ) ^ (N_rows * N_cols)) <
        Real.log (F.c ^ m / 2) := by
      rw [Real.log_pow,
        Real.log_div (ne_of_gt (pow_pos (by linarith [F.one_lt_c]) m)) (by norm_num),
        Real.log_pow]
      linarith only [hlog_prod, hCtot]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt_log
  have hhalf_le : F.c ^ m / 2 ≤ F.c ^ m - 1 := by linarith only [hc2]
  have hWm_ge := F.card_ge m hmI
  linarith only [hexp_bound, hhalf_le, hWm_ge]

/-- **Freivalds–Karpinski space lower bound**:
if a PTM with space bound `S` separates `A` and `B` with bounded error, and `(A, B)` admits a
Freivalds–Karpinski witness family with context-length bound `h`, then `S (h m)` cannot be
`o(log₂ m)`.
-/
theorem freivalds_karpinski_space_lower_bound {Q Γ K : Type*}
    [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    {A B : Set (List Γ)} (_hAB : Disjoint A B) (F : FKWitness A B)
    (M : PTM Q Γ K) {S : ℕ → ℝ} {ε : ℝ}
    (hS : M.RunsWithinSpace S) (hsep : M.SeparatesWithError A B ε) :
    ¬ ((fun m : ℕ => S (F.h m)) =o[Filter.atTop] (fun m : ℕ => Real.logb 2 (m : ℝ))) := by
  classical
  intro hlittleo
  -- WLOG assume `0 < ε' < 1 / 2`.
  obtain ⟨ε', hε'0, hε'half, hA', hB'⟩ :
      ∃ ε' : ℝ, 0 < ε' ∧ ε' < 1 / 2 ∧
        (∀ w ∈ A, 1 - ε' ≤ M.acceptProb w) ∧ (∀ w ∈ B, M.acceptProb w ≤ ε') := by
    by_cases h0 : 0 < ε
    · exact ⟨ε, h0, hsep.2.1, hsep.2.2.1, hsep.2.2.2⟩
    · have he0 : ε = 0 := le_antisymm (not_lt.mp h0) hsep.1
      refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩
      · intro w hw; have := hsep.2.2.1 w hw; linarith
      · intro w hw; have := hsep.2.2.2 w hw; linarith
  -- `M.q0` is non-halting (otherwise `acceptProb` is constant, contradicting separation).
  have hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej := by
    have hgt1 : ∃ m ∈ F.I, (1 : ℝ) < F.c ^ m := by
      have h1 : Filter.Tendsto (fun m : ℕ => F.c ^ m) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt F.one_lt_c
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h1 2)
      obtain ⟨m, hmI, hmN⟩ := F.I_infinite.exists_gt N
      exact ⟨m, hmI, lt_of_lt_of_le (by norm_num) (hN m (le_of_lt hmN))⟩
    obtain ⟨m, hmI, hm1⟩ := hgt1
    have hcard2 : 2 ≤ (F.W m).card := by
      have hlt : (1 : ℝ) < ((F.W m).card : ℝ) := lt_of_lt_of_le hm1 (F.card_ge m hmI)
      have : 1 < (F.W m).card := by exact_mod_cast hlt
      omega
    obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.W m).card)
    obtain ⟨u, v, -, -, hsep_uv⟩ := F.sep m hmI w hw w' hw' hne
    have hneq : M.acceptProb (u ++ w ++ v) ≠ M.acceptProb (u ++ w' ++ v) := by
      rcases hsep_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hA' _ h1; have := hB' _ h2; linarith
      · have := hB' _ h1; have := hA' _ h2; linarith
    constructor
    · intro hacc
      have hconst : ∀ y : List Γ, M.acceptProb y = 1 := by
        intro y
        obtain ⟨s, hs, hrun, -⟩ := hS y
        rw [M.acceptProb_eq_acceptProbOn y hs hrun]
        have h1 : ∀ t, M.acceptProbAt y s hs t = 1 := by
          intro t
          induction t with
          | zero =>
            unfold PTM.acceptProbAt
            rw [Finset.sum_eq_single (M.initCfg y s hs)]
            · simp [PTM.distAt]
            · intro c _ hne'; simp [PTM.distAt, hne']
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (M.initCfg y s hs),
                show (M.initCfg y s hs).state = M.qAcc from hacc⟩) hnot
          | succ t ih =>
            exact le_antisymm (M.acceptProbAt_le_one y s hs (t + 1))
              (ih ▸ M.acceptProbAt_mono y s hs (Nat.le_succ t))
        unfold PTM.acceptProbOn; simp [h1]
      exact hneq ((hconst _).trans (hconst _).symm)
    · intro hrej
      have hconst : ∀ y : List Γ, M.acceptProb y = 0 := by
        intro y
        obtain ⟨s, hs, hrun, -⟩ := hS y
        rw [M.acceptProb_eq_acceptProbOn y hs hrun]
        have h0 : ∀ t, M.acceptProbAt y s hs t = 0 := by
          intro t
          have hdist_init : ∀ t', M.distAt y s hs t' (M.initCfg y s hs) = 1 := by
            intro t'
            induction t' with
            | zero => simp [PTM.distAt]
            | succ t' ih =>
              simp only [PTM.distAt]
              rw [Finset.sum_eq_single (M.initCfg y s hs)]
              · rw [ih, one_mul]; simp [PTM.stepProb, PTM.initCfg, hrej]
              · intro c _ hne'
                by_cases hh : c.state = M.qAcc ∨ c.state = M.qRej
                · simp [PTM.stepProb, hh, hne'.symm]
                · have hd0 : M.distAt y s hs t' c = 0 := by
                    have hsum := M.sum_distAt_eq_one y s hs t'
                    have hmem : M.initCfg y s hs ∈ Finset.univ.erase c :=
                      Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ _⟩
                    have hle : M.distAt y s hs t' (M.initCfg y s hs) + M.distAt y s hs t' c ≤
                      1 := by
                      have := Finset.add_sum_erase Finset.univ (M.distAt y s hs t')
                        (Finset.mem_univ c)
                      have hle' := Finset.single_le_sum
                        (fun z _ => M.distAt_nonneg y s hs t' z) hmem
                      linarith
                    linarith [M.distAt_nonneg y s hs t' c]
                  simp [hd0]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
          unfold PTM.acceptProbAt
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne' : c ≠ M.initCfg y s hs := fun he =>
            M.qAcc_ne_qRej ((Finset.mem_filter.mp hc).2.symm.trans (he ▸ hrej))
          have hsum := M.sum_distAt_eq_one y s hs t
          have hmem : M.initCfg y s hs ∈ Finset.univ.erase c :=
            Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ _⟩
          have hle : M.distAt y s hs t (M.initCfg y s hs) + M.distAt y s hs t c ≤ 1 := by
            have := Finset.add_sum_erase Finset.univ (M.distAt y s hs t) (Finset.mem_univ c)
            have hle' := Finset.single_le_sum (fun z _ => M.distAt_nonneg y s hs t z) hmem
            linarith
          linarith [M.distAt_nonneg y s hs t c, hdist_init t]
        unfold PTM.acceptProbOn; simp [h0]
      exact hneq ((hconst _).trans (hconst _).symm)
  let ratio : ℝ := (1 - ε') / ε'
  have hratio_gt1 : 1 < ratio := by rw [one_lt_div hε'0]; linarith
  have hlog_ratio_pos : 0 < Real.log ratio := Real.log_pos hratio_gt1
  have hacc_at_s : ∀ (m : ℕ) (y : List Γ), y.length ≤ F.h m →
      let s := Nat.floor (max 1 (S (F.h m)))
      ∃ hs : 0 < s, M.acceptProb y = M.acceptProbOn y s hs := by
    intro m y hy
    let s := Nat.floor (max 1 (S (F.h m)))
    have hs : 0 < s := Nat.floor_pos.mpr (le_max_left _ _)
    obtain ⟨sy, hsy, hruny, hley⟩ := hS y
    have hsy_le : sy ≤ s := Nat.le_floor ((hley (F.h m) hy).trans (le_max_right _ _))
    refine ⟨hs, ?_⟩
    rw [M.acceptProb_eq_acceptProbOn y hsy hruny, ← M.acceptProbOn_eq_of_le y hsy hsy_le hruny]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Extract the contradiction from `fk_exists_large_m` via bucket-profile pigeonhole!
  obtain ⟨m, hmI, hm16, hcard_lt⟩ := fk_exists_large_m F M hlittleo hratio_gt1
  let s := Nat.floor (max 1 (S (F.h m)))
  have hs : 0 < s := Nat.floor_pos.mpr (le_max_left _ _)
  let K_int := Fintype.card (PTMIntState Q K s)
  let N_rows := 2 * Fintype.card (PTMNHInt M s)
  let N_cols := 2 * K_int + 3
  let δ := Real.log ratio / (8 * (N_rows + 1 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let B := Nat.ceil ((K_int * F.g m : ℝ) * Real.log 2 / δ) + 1
  have hB_pos : 1 ≤ B := Nat.le_add_left 1 _
  let W' : Finset (List Γ) := (F.W m).erase []
  have hW'_card : ((F.W m).card : ℝ) - 1 ≤ (W'.card : ℝ) := by
    by_cases hnil : [] ∈ F.W m
    · rw [Finset.card_erase_of_mem hnil, Nat.cast_sub (Finset.card_pos.mpr ⟨[], hnil⟩),
      Nat.cast_one]
    · dsimp only [W']; rw [Finset.erase_eq_of_notMem hnil]; linarith
  let : DecidableEq (Bool × PTMNHInt M s) := Classical.decEq _
  let : DecidableEq (WordOut Q K s ⊕ Unit) := Classical.decEq _
  have hProf_card :
      Fintype.card ((Bool × PTMNHInt M s) → (WordOut Q K s ⊕ Unit) → Fin (B + 1)) =
        (B + 1) ^ (N_rows * N_cols) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_sum, Fintype.card_unit, N_rows, N_cols, K_int]
    rw [← pow_mul]; congr 1; ring
  have hlt_card :
      Fintype.card ((Bool × PTMNHInt M s) → (WordOut Q K s ⊕ Unit) → Fin (B + 1)) < W'.card := by
    have hR : (Fintype.card ((Bool × PTMNHInt M s) → (WordOut Q K s ⊕ Unit) → Fin (B + 1)) : ℝ) <
        (W'.card : ℝ) := by
      rw [hProf_card, Nat.cast_pow]; exact lt_of_lt_of_le hcard_lt hW'_card
    exact_mod_cast hR
  let profMap : W' → (Bool × PTMNHInt M s) → (WordOut Q K s ⊕ Unit) → Fin (B + 1) := fun w =>
    have hw : 0 < w.1.length := List.length_pos_of_ne_nil (Finset.mem_erase.mp w.2).1
    fun e o => fkBucketOf δ B (wordSummary M w.1 hw s e o)
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne_sub, hprof_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt profMap (by simpa using hlt_card)
  have hw₁_mem : w₁ ∈ F.W m := (Finset.mem_erase.mp hw₁).2
  have hw₂_mem : w₂ ∈ F.W m := (Finset.mem_erase.mp hw₂).2
  have hw₁_pos : 0 < w₁.length := List.length_pos_of_ne_nil (Finset.mem_erase.mp hw₁).1
  have hw₂_pos : 0 < w₂.length := List.length_pos_of_ne_nil (Finset.mem_erase.mp hw₂).1
  have hw_ne : w₁ ≠ w₂ := fun he => hne_sub (Subtype.ext he)
  have hmin_B : ∀ (w : List Γ) (hw : 0 < w.length) (hw_len : w.length ≤ F.g m) (e) (o),
      0 < wordSummary M w hw s e o → Real.exp (-(B : ℝ) * δ) ≤ wordSummary M w hw s e o := by
    intro w hw hw_len e o hpos
    have h1 := wordSummary_min_nonzero M w hw s e o hpos
    have hcard_nh : Fintype.card (PTMNHInt M s) ≤ K_int := Fintype.card_subtype_le _
    have hmul_le : (Fintype.card (PTMNHInt M s) * w.length : ℝ) ≤ (K_int * F.g m : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hcard_nh hw_len
    have hB_ge : (K_int * F.g m : ℝ) * Real.log 2 ≤ (B : ℝ) * δ := by
      refine (div_le_iff₀ hδ_pos).mp ((Nat.le_ceil _).trans ?_)
      dsimp only [B]; push_cast; linarith
    have hexp_le : Real.exp (-(B : ℝ) * δ) ≤
      (1 / 2 : ℝ) ^ (Fintype.card (PTMNHInt M s) * w.length) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have := (mul_le_mul_of_nonneg_right hmul_le (le_of_lt hlog2_pos)).trans hB_ge
      push_cast; linarith
    exact hexp_le.trans h1
  have hsum_close : ∀ e o,
      Real.exp (-δ) * wordSummary M w₁ hw₁_pos s e o ≤ wordSummary M w₂ hw₂_pos s e o ∧
      wordSummary M w₂ hw₂_pos s e o ≤ Real.exp δ * wordSummary M w₁ hw₁_pos s e o := fun e o =>
    fk_bucket_close δ hδ_pos B hB_pos
      (wordSummary M w₁ hw₁_pos s e o) (wordSummary M w₂ hw₂_pos s e o)
      (wordSummary_nonneg M w₁ hw₁_pos s e o)
      (by
        have hs1 := Finset.single_le_sum (fun x _ => wordSummary_nonneg M w₁ hw₁_pos s e x)
          (Finset.mem_univ o)
        linarith only [wordSummary_row M w₁ hw₁_pos s e, hs1])
      (wordSummary_nonneg M w₂ hw₂_pos s e o)
      (by
        have hs2 := Finset.single_le_sum (fun x _ => wordSummary_nonneg M w₂ hw₂_pos s e x)
          (Finset.mem_univ o)
        linarith only [wordSummary_row M w₂ hw₂_pos s e, hs2])
      (hmin_B w₁ hw₁_pos (F.len_le m hmI w₁ hw₁_mem) e o)
      (hmin_B w₂ hw₂_pos (F.len_le m hmI w₂ hw₂_mem) e o)
      (congrFun (congrFun hprof_eq e) o)
  obtain ⟨u, v, hlen1, hlen2, hsep_uv⟩ := F.sep m hmI w₁ hw₁_mem w₂ hw₂_mem hw_ne
  have hcomp_close : ∀ e o,
      Real.exp (-δ) * composedKernel M u w₁ v hw₁_pos s hs e o ≤
        composedKernel M u w₂ v hw₂_pos s hs e o ∧
      composedKernel M u w₂ v hw₂_pos s hs e o ≤
        Real.exp δ * composedKernel M u w₁ v hw₁_pos s hs e o := by
    intro e o
    rcases o with e' | (b | ⟨⟩)
    · simp only [composedKernel, Finset.mul_sum]; constructor
      · refine Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).1
            (outsideSummary_nonneg M u v s hs (some z) _)
      · refine Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).2
            (outsideSummary_nonneg M u v s hs (some z) _)
    · simp only [composedKernel, mul_add, Finset.mul_sum]; constructor
      · refine add_le_add (hsum_close e _).1 (Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).1
            (outsideSummary_nonneg M u v s hs (some z) _))
      · refine add_le_add (hsum_close e _).2 (Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).2
            (outsideSummary_nonneg M u v s hs (some z) _))
    · simp only [composedKernel, mul_add, Finset.mul_sum]; constructor
      · refine add_le_add (hsum_close e _).1 (Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).1
            (outsideSummary_nonneg M u v s hs (some z) _))
      · refine add_le_add (hsum_close e _).2 (Finset.sum_le_sum fun z _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_close e _).2
            (outsideSummary_nonneg M u v s hs (some z) _))
  have hcard_eq : Fintype.card (Bool × PTMNHInt M s) = N_rows := by
    simp [N_rows, Fintype.card_prod, Fintype.card_bool]
  have hpert : ∀ {wA wB : List Γ} (hwA : 0 < wA.length) (hwB : 0 < wB.length),
      (∀ e o, Real.exp (-δ) * composedKernel M u wA v hwA s hs e o ≤
        composedKernel M u wB v hwB s hs e o) →
      (∀ e o, composedKernel M u wB v hwB s hs e o ≤
        Real.exp δ * composedKernel M u wA v hwA s hs e o) →
      composedAcceptProb M u wB v hwB s hs ≤
        Real.exp (2 * (N_rows : ℝ) * δ) * composedAcceptProb M u wA v hwA s hs := by
    intro wA wB hwA hwB hlo hhi
    have h1 : ∀ e, absorbProb (composedKernel M u wB v hwB s hs) e (Sum.inl true) ≤
        Real.exp (2 * (N_rows : ℝ) * δ) *
          absorbProb (composedKernel M u wA v hwA s hs) e (Sum.inl true) :=
      fun e => hcard_eq ▸ absorbProb_le_exp_mul
        (composedKernel_nonneg M u wA v hwA s hs) (composedKernel_nonneg M u wB v hwB s hs)
        (composedKernel_row M u wA v hwA s hs) (composedKernel_row M u wB v hwB s hs)
        (le_of_lt hδ_pos) hlo hhi e (Sum.inl true)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (N_rows : ℝ) * δ) := Real.one_le_exp (by positivity)
    simp only [composedAcceptProb, mul_add, Finset.mul_sum]
    refine add_le_add (le_mul_of_one_le_left (outsideSummary_nonneg M u v s hs none _) hexp_ge1)
      (Finset.sum_le_sum fun e _ => ?_)
    calc
      outsideSummary M u v s hs none (Sum.inl (Sum.inl e)) *
          absorbProb (composedKernel M u wB v hwB s hs) e (Sum.inl true)
        ≤ outsideSummary M u v s hs none (Sum.inl (Sum.inl e)) *
            (Real.exp (2 * (N_rows : ℝ) * δ) *
              absorbProb (composedKernel M u wA v hwA s hs) e (Sum.inl true)) :=
          mul_le_mul_of_nonneg_left (h1 e) (outsideSummary_nonneg M u v s hs none _)
      _ = Real.exp (2 * (N_rows : ℝ) * δ) *
            (outsideSummary M u v s hs none (Sum.inl (Sum.inl e)) *
              absorbProb (composedKernel M u wA v hwA s hs) e (Sum.inl true)) := by ring
  have hpert12 :=
    hpert hw₁_pos hw₂_pos (fun e o => (hcomp_close e o).1) (fun e o => (hcomp_close e o).2)
  have hpert21 := hpert hw₂_pos hw₁_pos
    (fun e o => by
      have := mul_le_mul_of_nonneg_left (hcomp_close e o).2 (le_of_lt (Real.exp_pos (-δ)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this; exact this)
    (fun e o => by
      have := mul_le_mul_of_nonneg_left (hcomp_close e o).1 (le_of_lt (Real.exp_pos δ))
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this; exact this)
  obtain ⟨hs₁, hacc1⟩ := hacc_at_s m (u ++ w₁ ++ v) hlen1
  obtain ⟨hs₂, hacc2⟩ := hacc_at_s m (u ++ w₂ ++ v) hlen2
  rw [ptm_acceptProbOn_eq_composed M u w₁ v hw₁_pos s hs₁ hq0] at hacc1
  rw [ptm_acceptProbOn_eq_composed M u w₂ v hw₂_pos s hs₂ hq0] at hacc2
  have hexp_lt : Real.exp (2 * (N_rows : ℝ) * δ) < ratio := by
    have hlt_log : 2 * (N_rows : ℝ) * δ < Real.log ratio := by
      dsimp only [δ]
      have h1 : 2 * (N_rows : ℝ) * (Real.log ratio / (8 * (N_rows + 1 : ℝ))) =
          ((N_rows : ℝ) / (4 * (N_rows + 1 : ℝ))) * Real.log ratio := by
        field_simp; ring
      rw [h1]
      have hfrac : (N_rows : ℝ) / (4 * (N_rows + 1 : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    calc
      Real.exp (2 * (N_rows : ℝ) * δ) < Real.exp (Real.log ratio) := Real.exp_lt_exp.mpr hlt_log
      _ = ratio := Real.exp_log (by linarith)
  have hrat : ratio * ε' = 1 - ε' := div_mul_cancel₀ _ (ne_of_gt hε'0)
  rcases hsep_uv with ⟨h1A, h2B⟩ | ⟨h1B, h2A⟩
  · have hcomb : 1 - ε' ≤ Real.exp (2 * (N_rows : ℝ) * δ) * ε' :=
      (hacc1 ▸ hA' _ h1A).trans (hpert21.trans
        (mul_le_mul_of_nonneg_left (hacc2 ▸ hB' _ h2B) (le_of_lt (Real.exp_pos _))))
    linarith [mul_lt_mul_of_pos_right hexp_lt hε'0]
  · have hcomb : 1 - ε' ≤ Real.exp (2 * (N_rows : ℝ) * δ) * ε' :=
      (hacc2 ▸ hA' _ h2A).trans (hpert12.trans
        (mul_le_mul_of_nonneg_left (hacc1 ▸ hB' _ h1B) (le_of_lt (Real.exp_pos _))))
    linarith [mul_lt_mul_of_pos_right hexp_lt hε'0]

end CslibFrontier.Computability
