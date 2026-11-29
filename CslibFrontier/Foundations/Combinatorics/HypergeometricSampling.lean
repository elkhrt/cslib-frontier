module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.HoeffdingStep
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Sub-Grid Sampling and Maclaurin Elementary Symmetric Inequalities

This module proves elementary moment bounds, Maclaurin's inequality for elementary symmetric sums,
and both Chebyshev-type and Hoeffding-type concentration bounds for sampling a random `r`-subset
without replacement against a dense subset of a finite product grid `α × β`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.maclaurin_elemSymm_le`: Maclaurin's inequality
  `e_r(a) ≤ C(|α|, r) · ((∑ a_i) / |α|)^r` for nonnegative real weights.
* `CslibFrontier.Foundations.Combinatorics.hypergeom_subgrid_sampling_chebyshev`: Chebyshev
  sub-grid sampling lower bound for uniform `r`-subsets without replacement.
* `CslibFrontier.Foundations.Combinatorics.hypergeom_subgrid_sampling`: exponential Hoeffding-type
  sub-grid sampling bound for uniform `r`-subsets without replacement.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset Function
open scoped BigOperators

section HypergeometricSampling

/-- Exact first moment of the hypergeometric count `|S₁ ∩ B|` over `S₁ ∈ powersetCard r univ`. -/
private theorem sum_card_inter_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) {r : ℕ} (hr : 1 ≤ r) :
    (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), ((S ∩ B).card : ℝ)) =
      ((Fintype.card α - 1).choose (r - 1) : ℝ) * (B.card : ℝ) := by
  norm_cast
  have h1 : ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), (S ∩ B).card =
      ∑ a ∈ B, ((Finset.powersetCard r (Finset.univ : Finset α)).filter fun S => a ∈ S).card := by
    simp_rw [Finset.card_filter]
    have hL : ∀ S : Finset α, (S ∩ B).card = ∑ a ∈ B, if a ∈ S then 1 else 0 := fun S => by
      rw [← Finset.card_filter]
      congr 1; ext a; simp [and_comm]
    simp_rw [hL]
    exact Finset.sum_comm
  rw [h1]
  have hfib : ∀ a ∈ B,
      ((Finset.powersetCard r (Finset.univ : Finset α)).filter fun S => a ∈ S).card =
        (Fintype.card α - 1).choose (r - 1) := by
    intro a _
    have hbij : ((Finset.powersetCard r (Finset.univ : Finset α)).filter fun S => a ∈ S).card =
        (Finset.powersetCard (r - 1) ((Finset.univ : Finset α).erase a)).card := by
      refine Finset.card_bij (fun S _ => S.erase a) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, haS⟩ := Finset.mem_filter.1 hS
        obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.1 hSp
        refine Finset.mem_powersetCard.2 ⟨fun x hx => Finset.mem_erase.2
          ⟨(Finset.mem_erase.1 hx).1, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.card_erase_of_mem haS, hSc]
      · intro S₁ h₁ S₂ h₂ heq
        have ha₁ := (Finset.mem_filter.1 h₁).2
        have ha₂ := (Finset.mem_filter.1 h₂).2
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
      · intro T hT
        obtain ⟨hTsub, hTc⟩ := Finset.mem_powersetCard.1 hT
        have haT : a ∉ T := fun h => (Finset.mem_erase.1 (hTsub h)).1 rfl
        refine ⟨insert a T, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self a T⟩, Finset.erase_insert haT⟩
        rw [Finset.card_insert_of_notMem haT, hTc]; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact falling second moment `∑_S |S ∩ B| (|S ∩ B| - 1)` over `S ∈ powersetCard r univ`. -/
private theorem sum_card_inter_mul_sub_one_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) {r : ℕ} (hr : 2 ≤ r) :
    (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
        ((S ∩ B).card : ℝ) * (((S ∩ B).card : ℝ) - 1)) =
      ((Fintype.card α - 2).choose (r - 2) : ℝ) * ((B.card : ℝ) * ((B.card : ℝ) - 1)) := by
  have hnat : (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
        (S ∩ B).card * ((S ∩ B).card - 1)) =
      (Fintype.card α - 2).choose (r - 2) * (B.card * (B.card - 1)) := by
    let P2 : Finset (α × α) := (B ×ˢ B).filter fun p => p.1 ≠ p.2
    have hP2_card : P2.card = B.card * (B.card - 1) := by
      rw [Finset.card_filter, Finset.sum_product]
      have hin : ∀ a ∈ B, (∑ b ∈ B, if a ≠ b then 1 else 0) = B.card - 1 := fun a ha => by
        rw [← Finset.card_filter]
        have heq : (B.filter fun b => a ≠ b) = B.erase a := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
        rw [heq, Finset.card_erase_of_mem ha]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
    have hL : ∀ S : Finset α,
        (S ∩ B).card * ((S ∩ B).card - 1) =
          (P2.filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card := by
      intro S
      have heq : (P2.filter fun p => p.1 ∈ S ∧ p.2 ∈ S) =
          ((S ∩ B) ×ˢ (S ∩ B)).filter fun p => p.1 ≠ p.2 := by
        ext ⟨a, b⟩; simp only [P2, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        tauto
      rw [heq, Finset.card_filter, Finset.sum_product]
      have hin : ∀ a ∈ S ∩ B, (∑ b ∈ S ∩ B, if a ≠ b then 1 else 0) = (S ∩ B).card - 1 := by
        intro a ha
        rw [← Finset.card_filter]
        have h1 : ((S ∩ B).filter fun b => a ≠ b) = (S ∩ B).erase a := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
        rw [h1, Finset.card_erase_of_mem ha]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]
    have hcomm : (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
          (S ∩ B).card * ((S ∩ B).card - 1)) =
        ∑ p ∈ P2, ((Finset.powersetCard r (Finset.univ : Finset α)).filter
          fun S => p.1 ∈ S ∧ p.2 ∈ S).card := by
      simp_rw [hL, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    have hfib : ∀ p ∈ P2,
        ((Finset.powersetCard r (Finset.univ : Finset α)).filter
          fun S => p.1 ∈ S ∧ p.2 ∈ S).card = (Fintype.card α - 2).choose (r - 2) := by
      intro ⟨a, b⟩ hp
      have hab : a ≠ b := (Finset.mem_filter.1 hp).2
      have hbij : ((Finset.powersetCard r (Finset.univ : Finset α)).filter
            fun S => a ∈ S ∧ b ∈ S).card =
          (Finset.powersetCard (r - 2) (((Finset.univ : Finset α).erase a).erase b)).card := by
        refine Finset.card_bij (fun S _ => (S.erase a).erase b) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSp, haS, hbS⟩ := Finset.mem_filter.1 hS
          obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.1 hSp
          have hbSa : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hbS⟩
          refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
          · obtain ⟨hxb, hx2⟩ := Finset.mem_erase.1 hx
            obtain ⟨hxa, _⟩ := Finset.mem_erase.1 hx2
            exact Finset.mem_erase.2 ⟨hxb, Finset.mem_erase.2 ⟨hxa, Finset.mem_univ _⟩⟩
          · rw [Finset.card_erase_of_mem hbSa, Finset.card_erase_of_mem haS, hSc]; omega
        · intro S₁ h₁ S₂ h₂ heq
          obtain ⟨_, ha₁, hb₁⟩ := Finset.mem_filter.1 h₁
          obtain ⟨_, ha₂, hb₂⟩ := Finset.mem_filter.1 h₂
          have hb₁' : b ∈ S₁.erase a := Finset.mem_erase.2 ⟨hab.symm, hb₁⟩
          have hb₂' : b ∈ S₂.erase a := Finset.mem_erase.2 ⟨hab.symm, hb₂⟩
          have h1 : S₁.erase a = S₂.erase a := by
            rw [← Finset.insert_erase hb₁', ← Finset.insert_erase hb₂', heq]
          rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, h1]
        · intro T hT
          obtain ⟨hTsub, hTc⟩ := Finset.mem_powersetCard.1 hT
          have hbT : b ∉ T := fun h => (Finset.mem_erase.1 (hTsub h)).1 rfl
          have haT : a ∉ T := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hTsub h)).2).1 rfl
          have ha_ins : a ∉ insert b T := by simp [hab, haT]
          refine ⟨insert a (insert b T), Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
            ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hTc]; omega
          · rw [Finset.erase_insert ha_ins, Finset.erase_insert hbT]
      have hcard_er : (((Finset.univ : Finset α).erase a).erase b).card = Fintype.card α - 2 := by
        have hb_mem : b ∈ (Finset.univ : Finset α).erase a :=
          Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]
        omega
      rw [hbij, Finset.card_powersetCard, hcard_er]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hP2_card, mul_comm]
  have hcast : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
    rcases n with _ | n
    · simp
    · rw [Nat.cast_mul, Nat.add_sub_cancel]; push_cast; ring
  have hL_eq : (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
        ((S ∩ B).card : ℝ) * (((S ∩ B).card : ℝ) - 1)) =
      ((∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
        (S ∩ B).card * ((S ∩ B).card - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun S _ => (hcast _).symm
  rw [hL_eq, hnat, Nat.cast_mul, hcast]

/-- Chebyshev hypergeometric sub-grid sampling lemma without logarithmic overhead:
using only `16 / γ ≤ r ≤ |α|` (no `log q` requirement), yields `S₁, S₂` with
`|H ∩ (α × S₂)| ≥ (3/8) |H|`. -/
theorem hypergeom_subgrid_sampling_chebyshev {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (α × α)) {γ : ℝ} (hγ_pos : 0 < γ)
    (hH_lb : 2 * γ * ((Fintype.card α : ℝ) ^ 2) ≤ (H.card : ℝ))
    {r : ℕ} (hr_lb : 16 / γ ≤ (r : ℝ)) (hr_ub : r ≤ Fintype.card α) :
    ∃ S₁ S₂ : Finset α,
      S₁.card = r ∧
      (3 / 4 : ℝ) * γ * (Fintype.card α : ℝ) ≤ (S₂.card : ℝ) ∧
      (3 / 8 : ℝ) * (H.card : ℝ) ≤ ((H.filter fun p => p.2 ∈ S₂).card : ℝ) ∧
      (∀ b ∈ S₂, γ * (Fintype.card α : ℝ) ≤ ((H.filter fun p => p.2 = b).card : ℝ)) ∧
      (∀ b ∈ S₂, (γ / 2) * (r : ℝ) ≤
        ((S₁.filter fun a => (a, b) ∈ H).card : ℝ)) := by
  classical
  set q := Fintype.card α
  have hq_pos_nat : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.cast_zero] at hr_lb
    have : (0 : ℝ) < 16 / γ := by positivity
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos_nat
  have hγ_le : γ ≤ 1 / 2 := by
    have hle_nat : H.card ≤ q ^ 2 := by
      have h1 := Finset.card_le_univ H
      rw [Fintype.card_prod] at h1
      simpa [sq] using h1
    have hle : (H.card : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hle_nat
    have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
    nlinarith
  have hr2 : 2 ≤ r := by
    have h1 : (32 : ℝ) ≤ 16 / γ := by rw [le_div_iff₀ hγ_pos]; linarith
    have h2 : (2 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast h2
  have hq2 : 2 ≤ q := le_trans hr2 hr_ub
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  let Hb (b : α) : Finset α := Finset.univ.filter fun a => (a, b) ∈ H
  have hHb_card : ∀ b : α, (Hb b).card = (H.filter fun p => p.2 = b).card := fun b => by
    refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, rfl⟩
    · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      obtain ⟨hpH, hpb⟩ := Finset.mem_filter.1 hp
      exact ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpb ▸ hpH⟩, Prod.ext rfl hpb.symm⟩
  let S₂₀ : Finset α := Finset.univ.filter fun b => γ * (q : ℝ) ≤ ((Hb b).card : ℝ)
  have hS₂₀_sum : (H.card : ℝ) / 2 ≤ ∑ b ∈ S₂₀, ((Hb b).card : ℝ) := by
    have htot : (H.card : ℝ) = ∑ b : α, ((Hb b).card : ℝ) := by
      norm_cast
      have h1 : H.card = ∑ b : α, (H.filter fun p => p.2 = b).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp [and_comm]
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [h1]; exact Finset.sum_congr rfl fun b _ => (hHb_card b).symm
    have hsplit : ∑ b : α, ((Hb b).card : ℝ) =
        (∑ b ∈ S₂₀, ((Hb b).card : ℝ)) +
          ∑ b ∈ Finset.univ.filter (fun b => b ∉ S₂₀), ((Hb b).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ S₂₀)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext b; simp
    have hsmall : ∑ b ∈ Finset.univ.filter (fun b => b ∉ S₂₀), ((Hb b).card : ℝ) ≤
        γ * ((q : ℝ) ^ 2) := by
      calc _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => b ∉ S₂₀), γ * (q : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hlt : ¬ γ * (q : ℝ) ≤ ((Hb b).card : ℝ) := fun h =>
              (Finset.mem_filter.1 hb).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            linarith
        _ = ((Finset.univ.filter (fun b : α => b ∉ S₂₀)).card : ℝ) * (γ * (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (γ * (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_univ _
        _ = γ * ((q : ℝ) ^ 2) := by ring
    linarith
  let Ω : Finset (Finset α) := Finset.powersetCard r (Finset.univ : Finset α)
  have hΩ_card : Ω.card = q.choose r := by rw [Finset.card_powersetCard, Finset.card_univ]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) :=
    Nat.cast_pos.2 (by rw [hΩ_card]; exact Nat.choose_pos hr_ub)
  have hchoose1 : (r : ℝ) * (q.choose r : ℝ) = (q : ℝ) * ((q - 1).choose (r - 1) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (q - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    have h' : r * q.choose r = q * (q - 1).choose (r - 1) := by linarith
    exact_mod_cast h'
  have hchoose2 : (r : ℝ) * ((r : ℝ) - 1) * (q.choose r : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) * ((q - 2).choose (r - 2) : ℝ) := by
    have h2 := Nat.add_one_mul_choose_eq (q - 2) (r - 2)
    rw [show q - 2 + 1 = q - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h2
    have h2' : (q - 1) * (q - 2).choose (r - 2) = (r - 1) * (q - 1).choose (r - 1) := by linarith
    have h2R : ((q - 1 : ℕ) : ℝ) * ((q - 2).choose (r - 2) : ℝ) =
        ((r - 1 : ℕ) : ℝ) * ((q - 1).choose (r - 1) : ℝ) := by exact_mod_cast h2'
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h2R
    nlinarith [hchoose1]
  have hcheb : ∀ b ∈ S₂₀,
      ((Ω.filter fun S₁ => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) ≥
        (3 / 4 : ℝ) * (Ω.card : ℝ) := by
    intro b hb
    set m : ℝ := ((Hb b).card : ℝ)
    have hm_lb : γ * (q : ℝ) ≤ m := (Finset.mem_filter.1 hb).2
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lb
    set μ : ℝ := (r : ℝ) * m / (q : ℝ)
    have hμ_pos : 0 < μ := by positivity
    have hE1 : ∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ) = (Ω.card : ℝ) * μ := by
      rw [sum_card_inter_powersetCard (Hb b) (by omega), hΩ_card]
      dsimp only [μ]
      field_simp [hq_pos.ne']
      nlinarith [hchoose1]
    have hE2 : ∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ) * (((S₁ ∩ Hb b).card : ℝ) - 1) ≤
        (Ω.card : ℝ) * μ ^ 2 := by
      rw [sum_card_inter_mul_sub_one_powersetCard (Hb b) hr2, hΩ_card]
      have hratio : ((q - 2).choose (r - 2) : ℝ) * (q : ℝ) ^ 2 ≤
          (q.choose r : ℝ) * (r : ℝ) ^ 2 := by
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          linarith
        have hle_rq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_ub
        have hcomp : ((r : ℝ) - 1) * (q : ℝ) ≤ (r : ℝ) * ((q : ℝ) - 1) := by nlinarith
        have hch_nn : (0 : ℝ) ≤ (q.choose r : ℝ) := Nat.cast_nonneg _
        nlinarith [hchoose2, mul_nonneg hr_pos.le hch_nn]
      have hm_le : m * (m - 1) ≤ m ^ 2 := by nlinarith
      have hch2_nn : (0 : ℝ) ≤ ((q - 2).choose (r - 2) : ℝ) := Nat.cast_nonneg _
      have h1 : ((q - 2).choose (r - 2) : ℝ) * (m * (m - 1)) ≤
          ((q - 2).choose (r - 2) : ℝ) * m ^ 2 := mul_le_mul_of_nonneg_left hm_le hch2_nn
      have h2 : ((q - 2).choose (r - 2) : ℝ) * m ^ 2 ≤ (q.choose r : ℝ) * μ ^ 2 := by
        dsimp only [μ]
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        have heq : (q.choose r : ℝ) * ((r : ℝ) * m) ^ 2 =
          ((q.choose r : ℝ) * (r : ℝ) ^ 2) * m ^ 2 := by
          ring
        rw [heq]
        nlinarith [sq_nonneg m]
      exact h1.trans h2
    have hvar : ∑ S₁ ∈ Ω, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
      have hexp : ∑ S₁ ∈ Ω, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 =
          (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ) * (((S₁ ∩ Hb b).card : ℝ) - 1)) +
          (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ)) -
          2 * μ * (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ)) +
          (Ω.card : ℝ) * μ ^ 2 := by
        have hpt : ∀ S₁ : Finset α, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 =
            (((S₁ ∩ Hb b).card : ℝ) * (((S₁ ∩ Hb b).card : ℝ) - 1) +
            ((S₁ ∩ Hb b).card : ℝ) - (2 * μ) * ((S₁ ∩ Hb b).card : ℝ)) + μ ^ 2 := fun _ => by ring
        calc ∑ S₁ ∈ Ω, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2
            = ∑ S₁ ∈ Ω, ((((S₁ ∩ Hb b).card : ℝ) * (((S₁ ∩ Hb b).card : ℝ) - 1) +
                ((S₁ ∩ Hb b).card : ℝ) - (2 * μ) * ((S₁ ∩ Hb b).card : ℝ)) + μ ^ 2) :=
              Finset.sum_congr rfl fun S₁ _ => hpt S₁
          _ = (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ) * (((S₁ ∩ Hb b).card : ℝ) - 1)) +
              (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ)) -
              (2 * μ) * (∑ S₁ ∈ Ω, ((S₁ ∩ Hb b).card : ℝ)) +
              (Ω.card : ℝ) * μ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hexp, hE1]
      linarith [hE2]
    let Bad := Ω.filter fun S₁ => ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)
    have hbad_le : (Bad.card : ℝ) * (μ / 2) ^ 2 ≤ (Ω.card : ℝ) * μ := by
      calc (Bad.card : ℝ) * (μ / 2) ^ 2
          = ∑ _S₁ ∈ Bad, (μ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S₁ ∈ Bad, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun S₁ hS₁ => ?_
            have hlt : ((S₁ ∩ Hb b).card : ℝ) < (γ / 2) * (r : ℝ) :=
              lt_of_not_ge (Finset.mem_filter.1 hS₁).2
            have hγr_le : (γ / 2) * (r : ℝ) ≤ μ / 2 := by
              have h1 : γ * (r : ℝ) ≤ μ := by
                dsimp only [μ]; rw [le_div_iff₀ hq_pos]
                exact (mul_le_mul_of_nonneg_left hm_lb hr_pos.le).trans_eq' (by ring)
              linarith
            have hdiff : μ / 2 ≤ μ - ((S₁ ∩ Hb b).card : ℝ) := by linarith
            rw [show (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 = (μ - ((S₁ ∩ Hb b).card : ℝ)) ^ 2 by ring]
            exact pow_le_pow_left₀ (by positivity) hdiff 2
        _ ≤ ∑ S₁ ∈ Ω, (((S₁ ∩ Hb b).card : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _
        _ ≤ (Ω.card : ℝ) * μ := hvar
    have hμ_ge : (16 : ℝ) ≤ μ := by
      have h1 : γ * (r : ℝ) ≤ μ := by
        dsimp only [μ]; rw [le_div_iff₀ hq_pos]
        exact (mul_le_mul_of_nonneg_left hm_lb hr_pos.le).trans_eq' (by ring)
      have h2 : (16 : ℝ) ≤ (r : ℝ) * γ := (div_le_iff₀ hγ_pos).1 hr_lb
      linarith
    have hbad_qtr : (Bad.card : ℝ) ≤ (1 / 4 : ℝ) * (Ω.card : ℝ) := by
      have h4 : 4 * μ ≤ (μ / 2) ^ 2 := by nlinarith [hμ_ge]
      have hstep : (Bad.card : ℝ) * (4 * μ) ≤ (Ω.card : ℝ) * μ :=
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans hbad_le
      have h4le : (Bad.card : ℝ) * 4 ≤ (Ω.card : ℝ) :=
        le_of_mul_le_mul_right (by linarith : ((Bad.card : ℝ) * 4) * μ ≤ (Ω.card : ℝ) * μ) hμ_pos
      linarith
    have hpart : (Ω.filter fun S₁ => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card +
        Bad.card = Ω.card :=
      Finset.card_filter_add_card_filter_not _
    have hpartR : ((Ω.filter fun S₁ => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) +
        (Bad.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart
    linarith
  let score (S₁ : Finset α) : ℝ :=
    ∑ b ∈ S₂₀.filter (fun b => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)), ((Hb b).card : ℝ)
  have hsum_score : (3 / 8 : ℝ) * (H.card : ℝ) * (Ω.card : ℝ) ≤ ∑ S₁ ∈ Ω, score S₁ := by
    have hcomm : ∑ S₁ ∈ Ω, score S₁ =
        ∑ b ∈ S₂₀, ((Hb b).card : ℝ) *
          ((Ω.filter fun S₁ => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) := by
      simp_rw [score, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcomm]
    calc (3 / 8 : ℝ) * (H.card : ℝ) * (Ω.card : ℝ)
        = (3 / 4 : ℝ) * (Ω.card : ℝ) * ((H.card : ℝ) / 2) := by ring
      _ ≤ (3 / 4 : ℝ) * (Ω.card : ℝ) * ∑ b ∈ S₂₀, ((Hb b).card : ℝ) :=
          mul_le_mul_of_nonneg_left hS₂₀_sum (by positivity)
      _ = ∑ b ∈ S₂₀, ((Hb b).card : ℝ) * ((3 / 4 : ℝ) * (Ω.card : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ b ∈ S₂₀, ((Hb b).card : ℝ) *
            ((Ω.filter fun S₁ => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) :=
          Finset.sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left (hcheb b hb) (Nat.cast_nonneg _)
  have hΩ_ne : Ω.Nonempty := Finset.card_pos.1 (by exact_mod_cast hΩ_pos)
  obtain ⟨S₁, hS₁_mem, hS₁_max⟩ := Finset.exists_max_image Ω score hΩ_ne
  have hscore_lb : (3 / 8 : ℝ) * (H.card : ℝ) ≤ score S₁ := by
    have h1 : ∑ S ∈ Ω, score S ≤ (Ω.card : ℝ) * score S₁ := by
      calc ∑ S ∈ Ω, score S ≤ ∑ _S ∈ Ω, score S₁ := Finset.sum_le_sum fun S hS => hS₁_max S hS
        _ = (Ω.card : ℝ) * score S₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_right (hsum_score.trans (by rw [mul_comm]; exact h1)) hΩ_pos
  let S₂ := S₂₀.filter fun b => (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)
  have hH_S₂ : ((H.filter fun p => p.2 ∈ S₂).card : ℝ) = score S₁ := by
    dsimp only [score, S₂]
    norm_cast
    have h1 : (H.filter fun p => p.2 ∈ S₂).card = ∑ b ∈ S₂, (H.filter fun p => p.2 = b).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp [and_comm]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [h1]
    exact Finset.sum_congr rfl fun b _ => (hHb_card b).symm
  have hS₂_card : (3 / 4 : ℝ) * γ * (q : ℝ) ≤ (S₂.card : ℝ) := by
    have hle : score S₁ ≤ (S₂.card : ℝ) * (q : ℝ) := by
      calc score S₁ ≤ ∑ _b ∈ S₂, (q : ℝ) :=
            Finset.sum_le_sum fun b _ => by exact_mod_cast Finset.card_le_univ (Hb b)
        _ = (S₂.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (3 / 4 : ℝ) * γ * (q : ℝ) * (q : ℝ) ≤ (S₂.card : ℝ) * (q : ℝ) := by
      calc (3 / 4 : ℝ) * γ * (q : ℝ) * (q : ℝ)
          = (3 / 8 : ℝ) * (2 * γ * (q : ℝ) ^ 2) := by ring
        _ ≤ (3 / 8 : ℝ) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hH_lb (by norm_num)
        _ ≤ score S₁ := hscore_lb
        _ ≤ (S₂.card : ℝ) * (q : ℝ) := hle
    exact le_of_mul_le_mul_right h1 hq_pos
  refine ⟨S₁, S₂, (Finset.mem_powersetCard.1 hS₁_mem).2, hS₂_card, hH_S₂.symm ▸ hscore_lb, ?_, ?_⟩
  · intro b hb
    rw [← hHb_card b]
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
  · intro b hb
    have hEq : (S₁.filter fun a => (a, b) ∈ H) = S₁ ∩ Hb b := by ext a; simp [Hb]
    rw [hEq]
    exact (Finset.mem_filter.1 hb).2

/-- Maclaurin's inequality for elementary symmetric sums: for `a : α → ℝ` with `a i ≥ 0`,
`∑_{S ∈ powersetCard r univ} ∏_{i ∈ S} a i ≤ C(|α|, r) * ((∑ i, a i) / |α|) ^ r`.
Proved by elementary induction on `#{i | a i ≠ μ}`. -/
theorem maclaurin_elemSymm_le {α : Type*} [Fintype α] [Nonempty α]
    (r : ℕ) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), ∏ i ∈ S, a i ≤
      ((Fintype.card α).choose r : ℝ) * ((∑ i : α, a i) / (Fintype.card α : ℝ)) ^ r := by
  classical
  set q := Fintype.card α
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  suffices h : ∀ k : ℕ, ∀ f : α → ℝ, (∀ i, 0 ≤ f i) →
      (Finset.univ.filter fun i : α => f i ≠ (∑ x : α, f x) / (q : ℝ)).card ≤ k →
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), ∏ i ∈ S, f i ≤
        (q.choose r : ℝ) * ((∑ x : α, f x) / (q : ℝ)) ^ r by
    exact h q a ha (Finset.card_le_univ _)
  intro k
  induction k with
  | zero =>
    intro f _ hcard
    have hemp : (Finset.univ.filter fun i : α => f i ≠ (∑ x : α, f x) / (q : ℝ)) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hall : ∀ i : α, f i = (∑ x : α, f x) / (q : ℝ) := fun i => by
      by_contra hne
      have : i ∈ (∅ : Finset α) := hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
      exact Finset.notMem_empty i this
    have hprod : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset α),
        ∏ i ∈ S, f i = ((∑ x : α, f x) / (q : ℝ)) ^ r := fun S hS => by
      rw [Finset.prod_congr rfl fun i _ => hall i, Finset.prod_const,
        (Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
  | succ k ih =>
    intro f hf hcard
    set μ : ℝ := (∑ x : α, f x) / (q : ℝ)
    let D := Finset.univ.filter fun i : α => f i ≠ μ
    have hD_le : D.card ≤ k + 1 := hcard
    by_cases hD0 : D.card = 0
    · exact ih f hf (by change D.card ≤ k; omega)
    · have hsum_diff : ∑ i : α, (f i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [μ]; field_simp [hq_pos.ne']; ring
      have hex_lt : ∃ i : α, f i < μ := by
        by_contra hall
        push Not at hall
        have hall_eq : ∀ i : α, f i = μ := fun i => by
          have h0 : f i - μ = 0 := by
            have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
              (f := fun x => f x - μ) (fun x _ => sub_nonneg.2 (hall x))
            exact (this.1 hsum_diff) i (Finset.mem_univ i)
          linarith
        have hD_emp : D = ∅ := by ext i; simp [D, hall_eq i]
        exact hD0 (by rw [hD_emp, Finset.card_empty])
      have hex_gt : ∃ j : α, μ < f j := by
        by_contra hall
        push Not at hall
        have hall_eq : ∀ i : α, f i = μ := fun i => by
          have h0 : μ - f i = 0 := by
            have hneg : ∑ x : α, (μ - f x) = 0 := by
              have : ∑ x : α, (μ - f x) = - ∑ x : α, (f x - μ) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [this, hsum_diff, neg_zero]
            have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
              (f := fun x => μ - f x) (fun x _ => sub_nonneg.2 (hall x))
            exact (this.1 hneg) i (Finset.mem_univ i)
          linarith
        have hD_emp : D = ∅ := by ext i; simp [D, hall_eq i]
        exact hD0 (by rw [hD_emp, Finset.card_empty])
      obtain ⟨i₀, hi₀⟩ := hex_lt
      obtain ⟨j₀, hj₀⟩ := hex_gt
      have hij : i₀ ≠ j₀ := fun h => by rw [h] at hi₀; linarith
      let f' : α → ℝ := fun x => if x = i₀ then μ else if x = j₀ then f i₀ + f j₀ - μ else f x
      have hf'_nn : ∀ x, 0 ≤ f' x := fun x => by
        dsimp only [f']
        split_ifs
        · linarith [hf i₀]
        · linarith [hf i₀]
        · exact hf x
      have hf'_sum : ∑ x : α, f' x = ∑ x : α, f x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hj_mem : j₀ ∈ (Finset.univ : Finset α).erase i₀ :=
          Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ x ∈ ((Finset.univ : Finset α).erase i₀).erase j₀, f' x =
            ∑ x ∈ ((Finset.univ : Finset α).erase i₀).erase j₀, f x :=
          Finset.sum_congr rfl fun x hx => by
            have hxj : x ≠ j₀ := (Finset.mem_erase.1 hx).1
            have hxi : x ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
            simp [f', hxi, hxj]
        simp only [f', ↓reduceIte, hij.symm, hrest]
        ring
      have hcard' : (Finset.univ.filter fun x : α => f' x ≠ (∑ y : α, f' y) / (q : ℝ)).card ≤
        k := by
        rw [hf'_sum]
        have hsub : (Finset.univ.filter fun x : α => f' x ≠ μ) ⊆ D.erase i₀ := by
          intro x hx
          have hne := (Finset.mem_filter.1 hx).2
          have hxi : x ≠ i₀ := fun h => hne (by simp [f', h])
          refine Finset.mem_erase.2 ⟨hxi, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          by_cases hxj : x = j₀
          · rw [hxj]; linarith
          · simpa [f', hxi, hxj] using hne
        have hi₀_mem : i₀ ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, ne_of_lt hi₀⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi₀_mem] at hle
        change (Finset.univ.filter fun x : α => f' x ≠ μ).card ≤ k
        omega
      have hinc : ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), ∏ x ∈ S, f x ≤
          ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset α), ∏ x ∈ S, f' x := by
        let P := Finset.powersetCard r (Finset.univ : Finset α)
        let P00 := P.filter fun S => i₀ ∉ S ∧ j₀ ∉ S
        let P11 := P.filter fun S => i₀ ∈ S ∧ j₀ ∈ S
        let P10 := P.filter fun S => i₀ ∈ S ∧ j₀ ∉ S
        let P01 := P.filter fun S => i₀ ∉ S ∧ j₀ ∈ S
        have hpart : ∀ g : α → ℝ,
            ∑ S ∈ P, ∏ x ∈ S, g x =
              (∑ S ∈ P00, ∏ x ∈ S, g x) + (∑ S ∈ P11, ∏ x ∈ S, g x) +
              (∑ S ∈ P10, ∏ x ∈ S, g x) + (∑ S ∈ P01, ∏ x ∈ S, g x) := by
          intro g
          rw [← Finset.sum_filter_add_sum_filter_not P (fun S => i₀ ∈ S)]
          have hA : ∑ S ∈ P.filter (fun S => i₀ ∈ S), ∏ x ∈ S, g x =
              (∑ S ∈ P11, ∏ x ∈ S, g x) + (∑ S ∈ P10, ∏ x ∈ S, g x) := by
            rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun S => i₀ ∈ S))
              (fun S => j₀ ∈ S)]
            simp only [Finset.filter_filter, P11, P10]
          have hB : ∑ S ∈ P.filter (fun S => i₀ ∉ S), ∏ x ∈ S, g x =
              (∑ S ∈ P01, ∏ x ∈ S, g x) + (∑ S ∈ P00, ∏ x ∈ S, g x) := by
            rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun S => i₀ ∉ S))
              (fun S => j₀ ∈ S)]
            simp only [Finset.filter_filter, P01, P00]
          rw [hA, hB]; ring
        rw [hpart f, hpart f']
        have h00 : ∑ S ∈ P00, ∏ x ∈ S, f x = ∑ S ∈ P00, ∏ x ∈ S, f' x :=
          Finset.sum_congr rfl fun S hS => Finset.prod_congr rfl fun x hx => by
            obtain ⟨_, hi, hj⟩ := Finset.mem_filter.1 hS
            have hxi : x ≠ i₀ := fun h => hi (h ▸ hx)
            have hxj : x ≠ j₀ := fun h => hj (h ▸ hx)
            simp [f', hxi, hxj]
        have h11 : ∑ S ∈ P11, ∏ x ∈ S, f x ≤ ∑ S ∈ P11, ∏ x ∈ S, f' x := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨_, hi, hj⟩ := Finset.mem_filter.1 hS
          have hj' : j₀ ∈ S.erase i₀ := Finset.mem_erase.2 ⟨hij.symm, hj⟩
          rw [← Finset.mul_prod_erase S f hi, ← Finset.mul_prod_erase (S.erase i₀) f hj',
            ← Finset.mul_prod_erase S f' hi, ← Finset.mul_prod_erase (S.erase i₀) f' hj',
            ← mul_assoc, ← mul_assoc]
          have hrest : ∏ x ∈ (S.erase i₀).erase j₀, f x = ∏ x ∈ (S.erase i₀).erase j₀, f' x :=
            Finset.prod_congr rfl fun x hx => by
              have hxj : x ≠ j₀ := (Finset.mem_erase.1 hx).1
              have hxi : x ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
              simp [f', hxi, hxj]
          rw [hrest]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun x _ => hf'_nn x)
          simp only [f', ↓reduceIte, hij.symm]
          nlinarith
        have h10_01 : (∑ S ∈ P10, ∏ x ∈ S, f x) + (∑ S ∈ P01, ∏ x ∈ S, f x) =
            (∑ S ∈ P10, ∏ x ∈ S, f' x) + (∑ S ∈ P01, ∏ x ∈ S, f' x) := by
          have hbij : ∀ g : α → ℝ, ∑ S ∈ P01, ∏ x ∈ S, g x =
              ∑ S ∈ P10, g j₀ * ∏ x ∈ S.erase i₀, g x := by
            intro g
            refine Finset.sum_bij (fun S _ => insert i₀ (S.erase j₀)) ?_ ?_ ?_ ?_
            · intro S hS
              obtain ⟨hSp, hi, hj⟩ := Finset.mem_filter.1 hS
              obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.1 hSp
              have hi_er : i₀ ∉ S.erase j₀ := fun h => hi (Finset.mem_of_mem_erase h)
              refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_insert_self _ _, fun h => ?_⟩
              · rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj, hSc]
                have hpos : 0 < S.card := Finset.card_pos.2 ⟨j₀, hj⟩
                omega
              · rcases Finset.mem_insert.1 h with h1 | h2
                · exact hij h1.symm
                · exact (Finset.mem_erase.1 h2).1 rfl
            · intro S₁ h₁ S₂ h₂ heq
              obtain ⟨_, hi₁, hj₁⟩ := Finset.mem_filter.1 h₁
              obtain ⟨_, hi₂, hj₂⟩ := Finset.mem_filter.1 h₂
              have hi₁' : i₀ ∉ S₁.erase j₀ := fun h => hi₁ (Finset.mem_of_mem_erase h)
              have hi₂' : i₀ ∉ S₂.erase j₀ := fun h => hi₂ (Finset.mem_of_mem_erase h)
              have her : S₁.erase j₀ = S₂.erase j₀ := by
                have := congrArg (fun T => T.erase i₀) heq
                rwa [Finset.erase_insert hi₁', Finset.erase_insert hi₂'] at this
              rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, her]
            · intro T hT
              obtain ⟨hTp, hi, hj⟩ := Finset.mem_filter.1 hT
              obtain ⟨_, hTc⟩ := Finset.mem_powersetCard.1 hTp
              have hj_er : j₀ ∉ T.erase i₀ := fun h => hj (Finset.mem_of_mem_erase h)
              refine ⟨insert j₀ (T.erase i₀),
                Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
                  fun h => ?_, Finset.mem_insert_self _ _⟩, ?_⟩
              · rw [Finset.card_insert_of_notMem hj_er, Finset.card_erase_of_mem hi, hTc]
                have hpos : 0 < T.card := Finset.card_pos.2 ⟨i₀, hi⟩
                omega
              · rcases Finset.mem_insert.1 h with h1 | h2
                · exact hij h1
                · exact (Finset.mem_erase.1 h2).1 rfl
              · rw [Finset.erase_insert hj_er, Finset.insert_erase hi]
            · intro S hS
              obtain ⟨_, hi, hj⟩ := Finset.mem_filter.1 hS
              have hi_er : i₀ ∉ S.erase j₀ := fun h => hi (Finset.mem_of_mem_erase h)
              rw [Finset.erase_insert hi_er, ← Finset.mul_prod_erase S g hj]
          have hpair : ∀ g : α → ℝ,
              (∑ S ∈ P10, ∏ x ∈ S, g x) + (∑ S ∈ P01, ∏ x ∈ S, g x) =
                ∑ S ∈ P10, (g i₀ + g j₀) * ∏ x ∈ S.erase i₀, g x := fun g => by
            rw [hbij g, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hi := (Finset.mem_filter.1 hS).2.1
            rw [← Finset.mul_prod_erase S g hi, ← add_mul]
          rw [hpair f, hpair f']
          refine Finset.sum_congr rfl fun S hS => ?_
          have hj := (Finset.mem_filter.1 hS).2.2
          have hadd : f i₀ + f j₀ = f' i₀ + f' j₀ := by
            simp only [f', ↓reduceIte, hij.symm]; ring
          have hrest : ∏ x ∈ S.erase i₀, f x = ∏ x ∈ S.erase i₀, f' x :=
            Finset.prod_congr rfl fun x hx => by
              have hxi : x ≠ i₀ := (Finset.mem_erase.1 hx).1
              have hxj : x ≠ j₀ := fun h => hj (h ▸ Finset.mem_of_mem_erase hx)
              simp [f', hxi, hxj]
          rw [hadd, hrest]
        linarith
      have hih := ih f' hf'_nn hcard'
      rw [hf'_sum] at hih
      exact hinc.trans hih

/-- Exponential Hoeffding-type hypergeometric sub-grid sampling lemma:
For nonempty `α`, `H ⊆ α × α` with `|H| = 2 γ |α|²` (`0 < γ`), and `2 log |α| / γ² ≤ r ≤ |α|`,
there exist `S₁, S₂ ⊆ α` with `|S₁| = r`, `|S₂| ≥ γ |α|`, `|(α × S₂) ∩ H| ≥ |H| / 2`, every
`b ∈ S₂` has `|{a | (a, b) ∈ H}| ≥ γ |α|`, and every `b ∈ S₂` has
`|{a ∈ S₁ | (a, b) ∈ H}| ≥ (γ/2) |S₁|`. -/
theorem hypergeom_subgrid_sampling {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (H : Finset (α × α)) {γ : ℝ} (hγ_pos : 0 < γ)
    (hH_eq : (H.card : ℝ) = 2 * γ * ((Fintype.card α : ℝ) ^ 2))
    {r : ℕ} (hr_lb : 2 * Real.log (Fintype.card α : ℝ) / γ ^ 2 ≤ (r : ℝ))
    (hr_ub : r ≤ Fintype.card α) :
    ∃ S₁ S₂ : Finset α,
      S₁.card = r ∧
      γ * (Fintype.card α : ℝ) ≤ (S₂.card : ℝ) ∧
      (H.card : ℝ) / 2 ≤ ((H.filter fun p => p.2 ∈ S₂).card : ℝ) ∧
      (∀ b ∈ S₂, γ * (Fintype.card α : ℝ) ≤ ((H.filter fun p => p.2 = b).card : ℝ)) ∧
      (∀ b ∈ S₂, (γ / 2) * (r : ℝ) ≤ ((S₁.filter fun a => (a, b) ∈ H).card : ℝ)) := by
  classical
  set q := Fintype.card α
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hH_le : (H.card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : H.card ≤ q ^ 2 := by
      have h := Finset.card_le_univ H; rw [Fintype.card_prod] at h; simpa [sq] using h
    exact_mod_cast h1
  have hγ_le : γ ≤ 1 / 2 := by
    have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
    nlinarith
  let Hb (b : α) : Finset α := Finset.univ.filter fun a => (a, b) ∈ H
  have hHb_card : ∀ b : α, (Hb b).card = (H.filter fun p => p.2 = b).card := fun b => by
    refine Finset.card_bij (fun a _ => (a, b)) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, rfl⟩
    · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      obtain ⟨hpH, hpb⟩ := Finset.mem_filter.1 hp
      exact ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpb ▸ hpH⟩, Prod.ext rfl hpb.symm⟩
  let S₂ : Finset α := Finset.univ.filter fun b => γ * (q : ℝ) ≤ ((Hb b).card : ℝ)
  have hH_S₂_eq : ((H.filter fun p => p.2 ∈ S₂).card : ℝ) = ∑ b ∈ S₂, ((Hb b).card : ℝ) := by
    norm_cast
    have h1 : (H.filter fun p => p.2 ∈ S₂).card = ∑ b ∈ S₂, (H.filter fun p => p.2 = b).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp [and_comm]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [h1]; exact Finset.sum_congr rfl fun b _ => (hHb_card b).symm
  have hH_S₂_lb : (H.card : ℝ) / 2 ≤ ((H.filter fun p => p.2 ∈ S₂).card : ℝ) := by
    rw [hH_S₂_eq]
    have htot : (H.card : ℝ) = ∑ b : α, ((Hb b).card : ℝ) := by
      norm_cast
      have h1 : H.card = ∑ b : α, (H.filter fun p => p.2 = b).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp [and_comm]
        · intro b₁ _ b₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [h1]; exact Finset.sum_congr rfl fun b _ => (hHb_card b).symm
    have hsplit : ∑ b : α, ((Hb b).card : ℝ) =
        (∑ b ∈ S₂, ((Hb b).card : ℝ)) +
          ∑ b ∈ Finset.univ.filter (fun b => b ∉ S₂), ((Hb b).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ S₂)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext b; simp
    have hsmall : ∑ b ∈ Finset.univ.filter (fun b => b ∉ S₂), ((Hb b).card : ℝ) ≤
        γ * ((q : ℝ) ^ 2) := by
      calc _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => b ∉ S₂), γ * (q : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hlt : ¬ γ * (q : ℝ) ≤ ((Hb b).card : ℝ) := fun h =>
              (Finset.mem_filter.1 hb).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            linarith
        _ = ((Finset.univ.filter (fun b : α => b ∉ S₂)).card : ℝ) * (γ * (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (γ * (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_univ _
        _ = γ * ((q : ℝ) ^ 2) := by ring
    linarith
  have hS₂_card : γ * (q : ℝ) ≤ (S₂.card : ℝ) := by
    have hle : ((H.filter fun p => p.2 ∈ S₂).card : ℝ) ≤ (S₂.card : ℝ) * (q : ℝ) := by
      rw [hH_S₂_eq]
      calc _ ≤ ∑ _b ∈ S₂, (q : ℝ) :=
            Finset.sum_le_sum fun b _ => by exact_mod_cast Finset.card_le_univ (Hb b)
        _ = (S₂.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : γ * (q : ℝ) * (q : ℝ) ≤ (S₂.card : ℝ) * (q : ℝ) := by
      calc γ * (q : ℝ) * (q : ℝ) = (H.card : ℝ) / 2 := by rw [hH_eq]; ring
        _ ≤ ((H.filter fun p => p.2 ∈ S₂).card : ℝ) := hH_S₂_lb
        _ ≤ (S₂.card : ℝ) * (q : ℝ) := hle
    exact le_of_mul_le_mul_right h1 hq_pos
  let Ω : Finset (Finset α) := Finset.powersetCard r (Finset.univ : Finset α)
  have hΩ_card : Ω.card = q.choose r := by rw [Finset.card_powersetCard, Finset.card_univ]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) :=
    Nat.cast_pos.2 (by rw [hΩ_card]; exact Nat.choose_pos hr_ub)
  have hbern : ∀ (p t : ℝ), 0 ≤ p → p ≤ 1 →
      (1 - p) * Real.exp (p * t) + p * Real.exp (-(1 - p) * t) ≤ Real.exp (t ^ 2 / 8) := by
    intro p t hp0 hp1
    have h1p : 0 ≤ 1 - p := by linarith
    let fbool : Bool → ENNReal := fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)
    have hfsum : ∑ b : Bool, fbool b = 1 := by
      rw [Fintype.sum_bool]
      simp only [fbool, ↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 h1p,
        add_sub_cancel, ENNReal.ofReal_one]
    let qpmf : PMF Bool := ⟨fbool, by rw [← hfsum]; exact hasSum_fintype fbool⟩
    have hqtrue : (qpmf true).toReal = p := by
      change (fbool true).toReal = p
      simp [fbool, ENNReal.toReal_ofReal hp0]
    have hqfalse : (qpmf false).toReal = 1 - p := by
      change (fbool false).toReal = 1 - p
      simp [fbool, ENNReal.toReal_ofReal h1p]
    have hmean : ∑ y : Bool, (qpmf y).toReal * (if y then (1 : ℝ) else 0) = p := by
      rw [Fintype.sum_bool, hqtrue, hqfalse]; simp
    have hbound := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le qpmf
      (fun b => if b then (1 : ℝ) else 0) (a := 0) (b := 1)
      (fun b _ => by cases b <;> simp) (-t)
    rw [Fintype.sum_bool, hmean, hqtrue, hqfalse] at hbound
    simp only [↓reduceIte, Bool.false_eq_true] at hbound
    have heq1 : (-t) * (1 - p) = -(1 - p) * t := by ring
    have heq2 : (-t) * (0 - p) = p * t := by ring
    have heq3 : (-t) ^ 2 * (1 - 0) ^ 2 / 8 = t ^ 2 / 8 := by ring
    rw [heq1, heq2, heq3] at hbound
    linarith
  have htail : ∀ b ∈ S₂,
      ((Ω.filter fun S₁ => ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) ≤
        (Ω.card : ℝ) * Real.exp (-2 * (((Hb b).card : ℝ) / (q : ℝ) - γ / 2) ^ 2 * (r : ℝ)) := by
    intro b hb
    set p : ℝ := ((Hb b).card : ℝ) / (q : ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := (div_le_one hq_pos).2 (by exact_mod_cast Finset.card_le_univ (Hb b))
    have hp_ge : γ ≤ p := (le_div_iff₀ hq_pos).2 (Finset.mem_filter.1 hb).2
    set t : ℝ := 4 * (p - γ / 2)
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    let a : α → ℝ := fun x => if x ∈ Hb b then Real.exp (-t) else 1
    have ha_nn : ∀ x, 0 ≤ a x := fun x => by dsimp only [a]; split_ifs <;> positivity
    have ha_sum : (∑ x : α, a x) / (q : ℝ) = (1 - p) + p * Real.exp (-t) := by
      have hs : ∑ x : α, a x =
        ((q : ℝ) - ((Hb b).card : ℝ)) + ((Hb b).card : ℝ) * Real.exp (-t) := by
        dsimp only [a]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have h1 : (Finset.univ.filter fun x : α => x ∈ Hb b) = Hb b := by ext x; simp
        have h2 : (Finset.univ.filter fun x : α => x ∉ Hb b).card + (Hb b).card = q := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
            (p := fun x => x ∈ Hb b)
          rw [h1, Finset.card_univ, add_comm] at this
          exact this
        have h2R : ((Finset.univ.filter fun x : α => x ∉ Hb b).card : ℝ) =
            (q : ℝ) - ((Hb b).card : ℝ) := by
          have : ((Finset.univ.filter fun x : α => x ∉ Hb b).card : ℝ) + ((Hb b).card : ℝ) =
              (q : ℝ) := by exact_mod_cast h2
          linarith
        rw [h1, h2R]; ring
      rw [hs]; dsimp only [p]; field_simp [hq_pos.ne']
    have hprod_eq : ∀ S₁ ∈ Ω, ∏ x ∈ S₁, a x = Real.exp (-t * ((S₁ ∩ Hb b).card : ℝ)) := by
      intro S₁ _
      dsimp only [a]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have h1 : (S₁.filter fun x => x ∈ Hb b) = S₁ ∩ Hb b := by ext x; simp
      rw [h1, ← Real.exp_nat_mul, mul_comm]
    have hmgf : ∑ S₁ ∈ Ω, Real.exp (-t * ((S₁ ∩ Hb b).card : ℝ)) ≤
        (Ω.card : ℝ) * ((1 - p) + p * Real.exp (-t)) ^ r := by
      rw [← Finset.sum_congr rfl hprod_eq, hΩ_card, ← ha_sum]
      exact maclaurin_elemSymm_le r a ha_nn
    have hmgf_hoeff : Real.exp (p * t) * ((1 - p) + p * Real.exp (-t)) ≤ Real.exp (t ^ 2 / 8) := by
      have hexp : Real.exp (p * t) * Real.exp (-t) = Real.exp (-(1 - p) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have heq : Real.exp (p * t) * ((1 - p) + p * Real.exp (-t)) =
          (1 - p) * Real.exp (p * t) + p * Real.exp (-(1 - p) * t) := by
        rw [mul_add, mul_comm (Real.exp (p * t)) (1 - p), mul_left_comm (Real.exp (p * t)) p, hexp]
      rw [heq]
      exact hbern p t hp0 hp1
    let Bad := Ω.filter fun S₁ => ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)
    have hmarkov : (Bad.card : ℝ) * Real.exp (-t * ((γ / 2) * (r : ℝ))) ≤
        ∑ S₁ ∈ Ω, Real.exp (-t * ((S₁ ∩ Hb b).card : ℝ)) := by
      calc (Bad.card : ℝ) * Real.exp (-t * ((γ / 2) * (r : ℝ)))
          = ∑ _S₁ ∈ Bad, Real.exp (-t * ((γ / 2) * (r : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S₁ ∈ Bad, Real.exp (-t * ((S₁ ∩ Hb b).card : ℝ)) := by
              refine Finset.sum_le_sum fun S₁ hS₁ => Real.exp_le_exp.2 ?_
              have hlt : ((S₁ ∩ Hb b).card : ℝ) < (γ / 2) * (r : ℝ) :=
                lt_of_not_ge (Finset.mem_filter.1 hS₁).2
              nlinarith
        _ ≤ ∑ S₁ ∈ Ω, Real.exp (-t * ((S₁ ∩ Hb b).card : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => (Real.exp_pos _).le
    have hcomb := hmarkov.trans hmgf
    have hpow_le : (Real.exp (p * t) * ((1 - p) + p * Real.exp (-t))) ^ r ≤
        (Real.exp (t ^ 2 / 8)) ^ r :=
      pow_le_pow_left₀ (by positivity) hmgf_hoeff r
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow_le
    have hbase_le : ((1 - p) + p * Real.exp (-t)) ^ r ≤
        Real.exp ((r : ℝ) * (t ^ 2 / 8 - p * t)) := by
      calc ((1 - p) + p * Real.exp (-t)) ^ r
          = Real.exp (-((r : ℝ) * (p * t))) *
              (Real.exp ((r : ℝ) * (p * t)) * ((1 - p) + p * Real.exp (-t)) ^ r) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-((r : ℝ) * (p * t))) * Real.exp ((r : ℝ) * (t ^ 2 / 8)) :=
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = Real.exp ((r : ℝ) * (t ^ 2 / 8 - p * t)) := by rw [← Real.exp_add]; congr 1; ring
    have hfinal : (Bad.card : ℝ) ≤
        (Ω.card : ℝ) * Real.exp (t * ((γ / 2) * (r : ℝ)) + (r : ℝ) * (t ^ 2 / 8 - p * t)) := by
      calc (Bad.card : ℝ)
          = Real.exp (t * ((γ / 2) * (r : ℝ))) *
              ((Bad.card : ℝ) * Real.exp (-t * ((γ / 2) * (r : ℝ)))) := by
              rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (t * ((γ / 2) * (r : ℝ))) *
              ((Ω.card : ℝ) * ((1 - p) + p * Real.exp (-t)) ^ r) :=
              mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
        _ ≤ Real.exp (t * ((γ / 2) * (r : ℝ))) *
              ((Ω.card : ℝ) * Real.exp ((r : ℝ) * (t ^ 2 / 8 - p * t))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbase_le (Nat.cast_nonneg _)) (Real.exp_pos _).le
        _ = (Ω.card : ℝ) * Real.exp (t * ((γ / 2) * (r : ℝ)) + (r : ℝ) * (t ^ 2 / 8 - p * t)) := by
              rw [mul_left_comm, ← Real.exp_add]
    refine hfinal.trans_eq (congrArg (fun x => (Ω.card : ℝ) * Real.exp x) ?_)
    dsimp only [t]; ring
  have hsum_bad_lt :
      ∑ b ∈ S₂, ((Ω.filter fun S₁ => ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) <
        (Ω.card : ℝ) := by
    have hlog : Real.log (q : ℝ) ≤ (γ ^ 2 / 2) * (r : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).1 hr_lb
      linarith
    have hle_invq : ∀ b ∈ S₂,
        Real.exp (-2 * (((Hb b).card : ℝ) / (q : ℝ) - γ / 2) ^ 2 * (r : ℝ)) ≤ (q : ℝ)⁻¹ := by
      intro b hb
      set p : ℝ := ((Hb b).card : ℝ) / (q : ℝ)
      have hp_ge : γ ≤ p := (le_div_iff₀ hq_pos).2 (Finset.mem_filter.1 hb).2
      have h1 : γ / 2 ≤ p - γ / 2 := by linarith
      have hsq : (γ / 2) ^ 2 ≤ (p - γ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hmul : 2 * (γ / 2) ^ 2 * (r : ℝ) ≤ 2 * (p - γ / 2) ^ 2 * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Nat.cast_nonneg r)
      have hγ2 : 2 * (γ / 2) ^ 2 * (r : ℝ) = (γ ^ 2 / 2) * (r : ℝ) := by ring
      have hexp : -2 * (p - γ / 2) ^ 2 * (r : ℝ) ≤ -Real.log (q : ℝ) := by linarith
      calc Real.exp (-2 * (p - γ / 2) ^ 2 * (r : ℝ))
          ≤ Real.exp (-Real.log (q : ℝ)) := Real.exp_le_exp.2 hexp
        _ = (q : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hq_pos]
    by_cases hS₂_lt : S₂.card < q
    · calc ∑ b ∈ S₂, ((Ω.filter fun S₁ =>
              ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ)
          ≤ ∑ b ∈ S₂, (Ω.card : ℝ) *
              Real.exp (-2 * (((Hb b).card : ℝ) / (q : ℝ) - γ / 2) ^ 2 * (r : ℝ)) :=
            Finset.sum_le_sum fun b hb => htail b hb
        _ ≤ ∑ _b ∈ S₂, (Ω.card : ℝ) * (q : ℝ)⁻¹ :=
            Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hle_invq b hb) hΩ_pos.le
        _ = (S₂.card : ℝ) * ((Ω.card : ℝ) * (q : ℝ)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (q : ℝ) * ((Ω.card : ℝ) * (q : ℝ)⁻¹) := by
            have hltR : (S₂.card : ℝ) < (q : ℝ) := by exact_mod_cast hS₂_lt
            exact mul_lt_mul_of_pos_right hltR (by positivity)
        _ = (Ω.card : ℝ) := by field_simp [hq_pos.ne']
    · have hS₂_eq : S₂.card = q := le_antisymm (Finset.card_le_univ S₂) (Nat.le_of_not_lt hS₂_lt)
      have hS₂_univ : S₂ = Finset.univ := Finset.eq_univ_of_card S₂ hS₂_eq
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos_nat
      · have hzero : ∀ b ∈ S₂,
            ((Ω.filter fun S₁ => ¬ (γ / 2) * ((0 : ℕ) : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) =
              0 := fun b _ => by
          have hemp : (Ω.filter fun S₁ => ¬ (γ / 2) * ((0 : ℕ) : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)) =
              ∅ := by
            ext S₁; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not,
              Nat.cast_zero, mul_zero]; intro _; exact Nat.cast_nonneg _
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        rw [Finset.sum_eq_zero hzero]
        exact hΩ_pos
      · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos_nat
        have hex_gt : ∃ b₀ ∈ S₂, γ < ((Hb b₀).card : ℝ) / (q : ℝ) := by
          by_contra hall
          push Not at hall
          have hsum_le : ∑ b ∈ S₂, ((Hb b).card : ℝ) ≤ γ * ((q : ℝ) ^ 2) := by
            calc ∑ b ∈ S₂, ((Hb b).card : ℝ)
                ≤ ∑ _b ∈ S₂, γ * (q : ℝ) :=
                  Finset.sum_le_sum fun b hb => (div_le_iff₀ hq_pos).1 (hall b hb)
              _ = (S₂.card : ℝ) * (γ * (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = γ * ((q : ℝ) ^ 2) := by rw [hS₂_eq]; ring
          have hsum_eq : ∑ b ∈ S₂, ((Hb b).card : ℝ) = (H.card : ℝ) := by
            rw [← hH_S₂_eq, hS₂_univ]
            congr 1; congr 1
            exact Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _
          have hpos_gq : 0 < γ * ((q : ℝ) ^ 2) := by positivity
          linarith
        obtain ⟨b₀, hb₀, hb₀_gt⟩ := hex_gt
        have hstrict :
            Real.exp (-2 * (((Hb b₀).card : ℝ) / (q : ℝ) - γ / 2) ^ 2 * (r : ℝ)) < (q : ℝ)⁻¹ := by
          set p₀ : ℝ := ((Hb b₀).card : ℝ) / (q : ℝ)
          have h1 : γ / 2 < p₀ - γ / 2 := by linarith
          have hsq_lt : (γ / 2) ^ 2 < (p₀ - γ / 2) ^ 2 :=
            pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
          have hmul : 2 * (γ / 2) ^ 2 * (r : ℝ) < 2 * (p₀ - γ / 2) ^ 2 * (r : ℝ) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt (by norm_num)) hr_pos
          have hγ2 : 2 * (γ / 2) ^ 2 * (r : ℝ) = (γ ^ 2 / 2) * (r : ℝ) := by ring
          have hexp_lt : -2 * (p₀ - γ / 2) ^ 2 * (r : ℝ) < -Real.log (q : ℝ) := by linarith
          calc Real.exp (-2 * (p₀ - γ / 2) ^ 2 * (r : ℝ))
              < Real.exp (-Real.log (q : ℝ)) := Real.exp_lt_exp.2 hexp_lt
            _ = (q : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hq_pos]
        calc ∑ b ∈ S₂, ((Ω.filter fun S₁ =>
                ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ)
            ≤ ∑ b ∈ S₂, (Ω.card : ℝ) *
                Real.exp (-2 * (((Hb b).card : ℝ) / (q : ℝ) - γ / 2) ^ 2 * (r : ℝ)) :=
              Finset.sum_le_sum fun b hb => htail b hb
          _ < ∑ _b ∈ S₂, (Ω.card : ℝ) * (q : ℝ)⁻¹ :=
              Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hle_invq b hb) hΩ_pos.le)
                ⟨b₀, hb₀, mul_lt_mul_of_pos_left hstrict hΩ_pos⟩
          _ = (Ω.card : ℝ) := by
              rw [Finset.sum_const, hS₂_eq, nsmul_eq_mul]; field_simp [hq_pos.ne']
  let BadUnion := S₂.biUnion fun b =>
    Ω.filter fun S₁ => ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)
  have hBad_lt : BadUnion.card < Ω.card := by
    have h1 : (BadUnion.card : ℝ) ≤ ∑ b ∈ S₂, ((Ω.filter fun S₁ =>
        ¬ (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact_mod_cast lt_of_le_of_lt h1 hsum_bad_lt
  have hex_good : (Ω \ BadUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Ω ⊆ BadUnion := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨S₁, hS₁_diff⟩ := hex_good
  obtain ⟨hS₁_mem, hS₁_not⟩ := Finset.mem_sdiff.1 hS₁_diff
  refine ⟨S₁, S₂, (Finset.mem_powersetCard.1 hS₁_mem).2, hS₂_card, hH_S₂_lb, ?_, ?_⟩
  · intro b hb
    rw [← hHb_card b]
    exact (Finset.mem_filter.1 hb).2
  · intro b hb
    have hnot : S₁ ∉ Ω.filter (fun S => ¬ (γ / 2) * (r : ℝ) ≤ ((S ∩ Hb b).card : ℝ)) :=
      fun h => hS₁_not (Finset.mem_biUnion.2 ⟨b, hb, h⟩)
    have hge : (γ / 2) * (r : ℝ) ≤ ((S₁ ∩ Hb b).card : ℝ) := by
      by_contra hlt
      exact hnot (Finset.mem_filter.2 ⟨hS₁_mem, hlt⟩)
    have hEq : (S₁.filter fun a => (a, b) ∈ H) = S₁ ∩ Hb b := by ext a; simp [Hb]
    rwa [hEq]

end HypergeometricSampling

end CslibFrontier.Foundations.Combinatorics
