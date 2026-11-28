module
-- upstream: candidate

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group Additivity and Prime-Field Linearity Testing

Self-correction soundness of the three-query Blum–Luby–Rubinfeld (BLR) additivity test over
arbitrary finite abelian groups, its specialization to linear functionals over prime fields,
and a counterexample showing why additivity alone does not imply linearity over proper
finite field extensions.

## Main results

* `CslibFrontier.BooleanAnalysis.blr_additive_test`: if a map `g : G → H` between finite
  abelian groups satisfies `g (x + y) = g x + g y` on at least a `1 - ρ` fraction of pairs
  with `ρ < 2 / 9`, then `g` agrees with an additive homomorphism `h : G →+ H` on at least a
  `1 - 2ρ` fraction of inputs.
* `CslibFrontier.BooleanAnalysis.blr_linear_zmod`: over any prime field `ZMod p`, the
  resulting additive homomorphism upgrades automatically to a `ZMod p`-linear functional.
* `CslibFrontier.BooleanAnalysis.blr_nonprime_frobenius_counterexample`: on `GaloisField 2 2`,
  the Frobenius map `x ↦ x ^ 2` passes the additivity test with probability `1` yet disagrees
  with every `GaloisField 2 2`-linear map on at least half of the field.
-/

public section

namespace CslibFrontier.BooleanAnalysis

/-- **BLR Additivity Test over finite abelian groups**:
for any finite abelian groups `G, H` and any function `g : G → H` passing the additivity test
`g (x + y) = g x + g y` with probability at least `1 - ρ` where `ρ < 2 / 9`, there exists an
additive homomorphism `h : G →+ H` with `Pr_{x ∈ G}[h x ≠ g x] ≤ 2 * ρ`. -/
theorem blr_additive_test {G H : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [AddCommGroup H] [Finite H] [DecidableEq H]
    (g : G → H) {ρ : ℝ} (hρ_lt : ρ < 2 / 9)
    (hpass : 1 - ρ ≤
      ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) /
        ((Fintype.card G : ℝ) ^ 2)) :
    ∃ h : G →+ H,
      ((Finset.univ.filter (fun x : G ↦ h x ≠ g x)).card : ℝ) / (Fintype.card G : ℝ) ≤ 2 * ρ := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  set N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_nn : 0 ≤ ρ := by
    have hle1 : ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) /
        N ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hN_pos)]
      have h1 : (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card ≤
          Fintype.card (G × G) := Finset.card_le_univ _
      rw [Fintype.card_prod] at h1
      have h2 : ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) ≤
          N * N := by dsimp [N]; exact_mod_cast h1
      linarith [sq N]
    linarith
  have herr_le :
      ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card : ℝ) ≤
        ρ * N ^ 2 := by
    have hsplit :
        (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card +
          (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card =
          Fintype.card G * Fintype.card G := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (G × G))) (p := fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)
      simpa [Fintype.card_prod] using h1
    have hsplitR :
        ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) +
          ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card : ℝ) =
          N ^ 2 := by
      have hcast :
          ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) +
            ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card : ℝ) =
            N * N := by dsimp [N]; exact_mod_cast hsplit
      linarith [sq N]
    have hpass' : (1 - ρ) * N ^ 2 ≤
        ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) = g p.1 + g p.2)).card : ℝ) :=
      (le_div_iff₀ (sq_pos_of_pos hN_pos)).mp hpass
    linarith
  let vote (x : G) (a : H) : ℕ := (Finset.univ.filter (fun y : G ↦ g (x + y) - g y = a)).card
  have hHne : (Finset.univ : Finset H).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let hFun (x : G) : H := (Finset.exists_max_image Finset.univ (vote x) hHne).choose
  have hhFun_max : ∀ x : G, ∀ a : H, vote x a ≤ vote x (hFun x) := fun x a ↦
    (Finset.exists_max_image Finset.univ (vote x) hHne).choose_spec.2 a (Finset.mem_univ a)
  have hmaj_gt : ∀ x : G, (2 / 3 : ℝ) * N < (vote x (hFun x) : ℝ) := by
    intro x
    have hcoll_eq :
        ∑ a : H, (vote x a) ^ 2 =
          (Finset.univ.filter (fun p : G × G ↦ g (x + p.1) - g p.1 =
            g (x + p.2) - g p.2)).card := by
      have h1 : ∀ a : H, (vote x a) ^ 2 =
          (Finset.univ.filter (fun p : G × G ↦
            g (x + p.1) - g p.1 = a ∧ g (x + p.2) - g p.2 = a)).card := by
        intro a
        dsimp only [vote]
        rw [sq, ← Finset.card_product]
        congr 1; ext ⟨y, z⟩; simp
      rw [Finset.sum_congr rfl (fun a _ ↦ h1 a)]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : g (x + p.1) - g p.1 = g (x + p.2) - g p.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        rw [Finset.sum_eq_single (g (x + p.1) - g p.1)]
        · simp [hp]
        · intro a _ hne
          rw [ite_eq_right_iff]
          rintro ⟨h, _⟩
          exact absurd h.symm hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        apply Finset.sum_eq_zero
        intro a _
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (h1.trans h2.symm) hp
    have hbad_coll :
        (Finset.univ.filter (fun p : G × G ↦
            g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2)).card ≤
          2 * (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card := by
      let B₁ := Finset.univ.filter (fun p : G × G ↦ g (x + p.1) ≠ g (x + p.2) + g (p.1 - p.2))
      let B₂ := Finset.univ.filter (fun p : G × G ↦ g p.1 ≠ g p.2 + g (p.1 - p.2))
      have hsub : Finset.univ.filter (fun p : G × G ↦
            g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2) ⊆ B₁ ∪ B₂ := by
        intro p hp
        have hne := (Finset.mem_filter.mp hp).2
        by_contra hnot
        simp only [Finset.mem_union, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_ne_iff] at hnot
        apply hne
        rw [hnot.1, hnot.2]
        abel
      have hB₁_eq : B₁.card =
          (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card := by
        apply Finset.card_bij (fun p _ ↦ (x + p.2, p.1 - p.2))
        · intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsum : x + p.2 + (p.1 - p.2) = x + p.1 := by abel
          rw [hsum]
          exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ heq
          have h1 : x + p₁.2 = x + p₂.2 := congrArg Prod.fst heq
          have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
          have hp2 : p₁.2 = p₂.2 := add_left_cancel h1
          have hp1 : p₁.1 = p₂.1 := by rw [hp2] at h2; exact sub_left_inj.mp h2
          exact Prod.ext hp1 hp2
        · intro q hq
          refine ⟨(q.1 - x + q.2, q.1 - x), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 : x + (q.1 - x + q.2) = q.1 + q.2 := by abel
            have h2 : x + (q.1 - x) = q.1 := by abel
            have h3 : q.1 - x + q.2 - (q.1 - x) = q.2 := by abel
            rw [h1, h2, h3]
            exact (Finset.mem_filter.mp hq).2
          · exact Prod.ext (by dsimp; abel) (by dsimp; abel)
      have hB₂_eq : B₂.card =
          (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card := by
        apply Finset.card_bij (fun p _ ↦ (p.2, p.1 - p.2))
        · intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsum : p.2 + (p.1 - p.2) = p.1 := by abel
          rw [hsum]
          exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ heq
          have hp2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
          have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
          rw [hp2] at h2
          exact Prod.ext (sub_left_inj.mp h2) hp2
        · intro q hq
          refine ⟨(q.1 + q.2, q.1), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h3 : q.1 + q.2 - q.1 = q.2 := by abel
            rw [h3]
            exact (Finset.mem_filter.mp hq).2
          · exact Prod.ext rfl (by dsimp; abel)
      calc (Finset.univ.filter (fun p : G × G ↦
              g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2)).card
          ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
        _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
        _ = 2 * (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card := by
            rw [hB₁_eq, hB₂_eq]; ring
    have hcoll_ge : (1 - 2 * ρ) * N ^ 2 ≤ ∑ a : H, ((vote x a : ℝ)) ^ 2 := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (G × G)))
        (p := fun p : G × G ↦ g (x + p.1) - g p.1 = g (x + p.2) - g p.2)
      simp only [Finset.card_univ, Fintype.card_prod] at hsplit
      have hcast_eq : (∑ a : H, ((vote x a : ℝ)) ^ 2) =
          ((Finset.univ.filter (fun p : G × G ↦
            g (x + p.1) - g p.1 = g (x + p.2) - g p.2)).card : ℝ) := by
        exact_mod_cast hcoll_eq
      have hsplitR :
          ((Finset.univ.filter (fun p : G × G ↦
              g (x + p.1) - g p.1 = g (x + p.2) - g p.2)).card : ℝ) +
            ((Finset.univ.filter (fun p : G × G ↦
              g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2)).card : ℝ) = N ^ 2 := by
        have h1 :
            ((Finset.univ.filter (fun p : G × G ↦
                g (x + p.1) - g p.1 = g (x + p.2) - g p.2)).card : ℝ) +
              ((Finset.univ.filter (fun p : G × G ↦
                g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2)).card : ℝ) = N * N := by
          dsimp [N]; exact_mod_cast hsplit
        linarith [sq N]
      have hbadR :
          ((Finset.univ.filter (fun p : G × G ↦
              g (x + p.1) - g p.1 ≠ g (x + p.2) - g p.2)).card : ℝ) ≤
            2 * ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠
              g p.1 + g p.2)).card : ℝ) := by
        exact_mod_cast hbad_coll
      linarith
    have hsum_vote : ∑ a : H, (vote x a : ℝ) = N := by
      have hnat : ∑ a : H, vote x a = Fintype.card G := by
        simp only [vote]
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun y : G ↦ g (x + y) - g y)
          (fun _ _ ↦ Finset.mem_univ _)]
        simp
      dsimp [N]; exact_mod_cast hnat
    set p : ℝ := (vote x (hFun x) : ℝ) / N
    have hp_ge_coll : (1 - 2 * ρ) ≤ p := by
      have hle : ∑ a : H, ((vote x a : ℝ)) ^ 2 ≤ (vote x (hFun x) : ℝ) * N := by
        calc ∑ a : H, ((vote x a : ℝ)) ^ 2
            ≤ ∑ a : H, (vote x (hFun x) : ℝ) * (vote x a : ℝ) := by
              apply Finset.sum_le_sum
              intro a _
              have hle' : (vote x a : ℝ) ≤ (vote x (hFun x) : ℝ) := Nat.cast_le.mpr (hhFun_max x a)
              nlinarith [Nat.cast_nonneg (α := ℝ) (vote x a)]
          _ = (vote x (hFun x) : ℝ) * ∑ a : H, (vote x a : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = (vote x (hFun x) : ℝ) * N := by rw [hsum_vote]
      have h1 : (1 - 2 * ρ) * N ^ 2 ≤ (vote x (hFun x) : ℝ) * N := hcoll_ge.trans hle
      rw [le_div_iff₀ hN_pos]
      nlinarith
    have hsum_sq_le : ∑ a : H, ((vote x a : ℝ)) ^ 2 ≤
        ((vote x (hFun x) : ℝ)) ^ 2 + (N - (vote x (hFun x) : ℝ)) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (hFun x))]
      have hrest :
          ∑ a ∈ Finset.univ.erase (hFun x), ((vote x a : ℝ)) ^ 2 ≤
            (∑ a ∈ Finset.univ.erase (hFun x), (vote x a : ℝ)) ^ 2 := by
        have hgen : ∀ (s : Finset H) (u : H → ℝ), (∀ a ∈ s, 0 ≤ u a) →
            ∑ a ∈ s, (u a) ^ 2 ≤ (∑ a ∈ s, u a) ^ 2 := by
          intro s u hu
          induction s using Finset.induction with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have h1 := ih (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
            have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a s')
            have hs0 : 0 ≤ ∑ b ∈ s', u b :=
              Finset.sum_nonneg (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
            nlinarith
        exact hgen _ _ (fun a _ ↦ Nat.cast_nonneg _)
      have hsum_rest :
          ∑ a ∈ Finset.univ.erase (hFun x), (vote x a : ℝ) = N - (vote x (hFun x) : ℝ) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun a : H ↦ (vote x a : ℝ))
          (Finset.mem_univ (hFun x))
        linarith
      rw [hsum_rest] at hrest
      linarith
    have hquad : (5 / 9 : ℝ) * N ^ 2 <
        ((vote x (hFun x) : ℝ)) ^ 2 + (N - (vote x (hFun x) : ℝ)) ^ 2 := by
      have h59 : (5 / 9 : ℝ) < 1 - 2 * ρ := by linarith
      have h1 : (5 / 9 : ℝ) * N ^ 2 < (1 - 2 * ρ) * N ^ 2 :=
        mul_lt_mul_of_pos_right h59 (sq_pos_of_pos hN_pos)
      linarith
    have hfactor :
        ((vote x (hFun x) : ℝ)) ^ 2 + (N - (vote x (hFun x) : ℝ)) ^ 2 - (5 / 9 : ℝ) * N ^ 2 =
          2 * ((vote x (hFun x) : ℝ) - (2 / 3 : ℝ) * N) *
            ((vote x (hFun x) : ℝ) - (1 / 3 : ℝ) * N) := by ring
    have hgt13 : (1 / 3 : ℝ) * N < (vote x (hFun x) : ℝ) := by
      have h1 : (5 / 9 : ℝ) * N < (vote x (hFun x) : ℝ) := by
        have h2 : (5 / 9 : ℝ) < p := by linarith
        have h3 := (lt_div_iff₀ hN_pos).mp h2
        linarith
      linarith
    nlinarith
  have hadd : ∀ x₁ x₂ : G, hFun (x₁ + x₂) = hFun x₁ + hFun x₂ := by
    intro x₁ x₂
    let S₁ := Finset.univ.filter (fun y : G ↦ g (x₁ + y) - g y = hFun x₁)
    let S₂ := Finset.univ.filter (fun y : G ↦ g (x₂ + (x₁ + y)) - g (x₁ + y) = hFun x₂)
    let S₃ := Finset.univ.filter (fun y : G ↦ g ((x₁ + x₂) + y) - g y = hFun (x₁ + x₂))
    have hS₁ : (2 / 3 : ℝ) * N < (S₁.card : ℝ) := hmaj_gt x₁
    have hS₃ : (2 / 3 : ℝ) * N < (S₃.card : ℝ) := hmaj_gt (x₁ + x₂)
    have hS₂_eq : S₂.card = vote x₂ (hFun x₂) := by
      apply Finset.card_bij (fun y _ ↦ x₁ + y)
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y₁ _ y₂ _ h; exact add_left_cancel h
      · intro z hz
        refine ⟨z - x₁, ?_, by abel⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : x₁ + (z - x₁) = z := by abel
        rw [h1]
        exact (Finset.mem_filter.mp hz).2
    have hS₂ : (2 / 3 : ℝ) * N < (S₂.card : ℝ) := by
      rw [hS₂_eq]; exact hmaj_gt x₂
    have hex : ∃ y : G, y ∈ S₁ ∧ y ∈ S₂ ∧ y ∈ S₃ := by
      by_contra hno
      push Not at hno
      have hcover : (Finset.univ : Finset G) ⊆ (Finset.univ \ S₁) ∪ ((Finset.univ \ S₂) ∪
          (Finset.univ \ S₃)) := by
        intro y _
        by_cases h1 : y ∈ S₁
        · by_cases h2 : y ∈ S₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hno y h1 h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h1⟩)
      have hcard : Fintype.card G ≤ (Finset.univ \ S₁).card + (Finset.univ \ S₂).card +
          (Finset.univ \ S₃).card := by
        calc Fintype.card G = (Finset.univ : Finset G).card := (Finset.card_univ).symm
          _ ≤ ((Finset.univ \ S₁) ∪ ((Finset.univ \ S₂) ∪ (Finset.univ \ S₃))).card :=
              Finset.card_le_card hcover
          _ ≤ (Finset.univ \ S₁).card + ((Finset.univ \ S₂) ∪ (Finset.univ \ S₃)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.univ \ S₁).card + ((Finset.univ \ S₂).card + (Finset.univ \ S₃).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = (Finset.univ \ S₁).card + (Finset.univ \ S₂).card + (Finset.univ \ S₃).card := by
              omega
      have hc₁ : ((Finset.univ \ S₁).card : ℝ) + (S₁.card : ℝ) = N := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
        rw [Finset.card_univ] at h1; dsimp [N]; exact_mod_cast h1
      have hc₂ : ((Finset.univ \ S₂).card : ℝ) + (S₂.card : ℝ) = N := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₂)
        rw [Finset.card_univ] at h1; dsimp [N]; exact_mod_cast h1
      have hc₃ : ((Finset.univ \ S₃).card : ℝ) + (S₃.card : ℝ) = N := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₃)
        rw [Finset.card_univ] at h1; dsimp [N]; exact_mod_cast h1
      have hcardR : N ≤ ((Finset.univ \ S₁).card : ℝ) + ((Finset.univ \ S₂).card : ℝ) +
          ((Finset.univ \ S₃).card : ℝ) := by dsimp [N]; exact_mod_cast hcard
      linarith
    obtain ⟨y, hy₁, hy₂, hy₃⟩ := hex
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    have h3 := (Finset.mem_filter.mp hy₃).2
    have hcomm : x₂ + (x₁ + y) = (x₁ + x₂) + y := by abel
    rw [hcomm] at h2
    rw [← h3, ← h1, ← h2]
    abel
  let h : G →+ H := AddMonoidHom.mk' hFun hadd
  refine ⟨h, ?_⟩
  set B := Finset.univ.filter (fun x : G ↦ h x ≠ g x)
  have hB_le : (1 / 2 : ℝ) * N * (B.card : ℝ) ≤
      ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card : ℝ) := by
    have hsum_eq :
        ((Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card : ℝ) =
          ∑ x : G, ((Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y)).card : ℝ) := by
      have hnat :
          (Finset.univ.filter (fun p : G × G ↦ g (p.1 + p.2) ≠ g p.1 + g p.2)).card =
            ∑ x : G, (Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y)).card := by
        simp only [Finset.card_filter]
        exact Fintype.sum_prod_type _
      exact_mod_cast hnat
    rw [hsum_eq]
    calc (1 / 2 : ℝ) * N * (B.card : ℝ)
        = ∑ _x ∈ B, ((1 / 2 : ℝ) * N) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, ((Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hne : hFun x ≠ g x := (Finset.mem_filter.mp hx).2
          have hsub : Finset.univ.filter (fun y : G ↦ g (x + y) - g y = hFun x) ⊆
              Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y) := by
            intro y hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
            intro heq
            have h1 := (Finset.mem_filter.mp hy).2
            rw [heq] at h1
            apply hne
            rw [← h1]; abel
          have hcard : (vote x (hFun x) : ℝ) ≤
              ((Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          linarith [hmaj_gt x]
      _ ≤ ∑ x : G, ((Finset.univ.filter (fun y : G ↦ g (x + y) ≠ g x + g y)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
            (fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [div_le_iff₀ hN_pos]
  nlinarith

/-- **BLR Linearity Test over any prime field `ZMod p`**:
every additive map into `ZMod p` is `ZMod p`-linear, so passing the additivity test with
probability at least `1 - ρ` (`ρ < 2 / 9`) implies `2 * ρ`-closeness to a linear functional. -/
theorem blr_linear_zmod {p : ℕ} [Fact p.Prime]
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Fintype U] [Nonempty U]
    (g : U → ZMod p) {ρ : ℝ} (hρ_lt : ρ < 2 / 9)
    (hpass : 1 - ρ ≤
      ((Finset.univ.filter (fun x : U × U ↦ g (x.1 + x.2) = g x.1 + g x.2)).card : ℝ) /
        ((Fintype.card U : ℝ) ^ 2)) :
    ∃ h : U →ₗ[ZMod p] ZMod p,
      ((Finset.univ.filter (fun x : U ↦ h x ≠ g x)).card : ℝ) / (Fintype.card U : ℝ) ≤ 2 * ρ := by
  obtain ⟨hAdd, hclose⟩ := blr_additive_test g hρ_lt hpass
  refine ⟨AddMonoidHom.toZModLinearMap p hAdd, hclose⟩

/-- **Non-prime finite field counterexample**: on `GaloisField 2 2`, the Frobenius endomorphism
`x ↦ x ^ 2` is additive everywhere yet disagrees with every `GaloisField 2 2`-linear map on
at least half of the field. -/
theorem blr_nonprime_frobenius_counterexample :
    let F := GaloisField 2 2
    let g : F → F := fun x ↦ x ^ 2
    (∀ x y : F, g (x + y) = g x + g y) ∧
      ∀ h : F →ₗ[F] F,
        (1 / 2 : ℝ) ≤ (Nat.card {x : F // h x ≠ g x} : ℝ) / (Nat.card F : ℝ) := by
  classical
  intro F g
  have _ : Fintype F := Fintype.ofFinite F
  have hchar : CharP F 2 := inferInstance
  have hcard : Fintype.card F = 4 := by
    have h1 := GaloisField.card 2 2 (by norm_num)
    rw [Nat.card_eq_fintype_card] at h1
    norm_num at h1
    exact h1
  refine ⟨fun x y ↦ ?_, fun h ↦ ?_⟩
  · dsimp [g]
    exact add_pow_char x y 2
  · set c : F := h 1
    have hagree_sub : Finset.univ.filter (fun x : F ↦ h x = g x) ⊆ ({0, c} : Finset F) := by
      intro x hx
      have heq : h x = x ^ 2 := (Finset.mem_filter.mp hx).2
      have hlin : h x = c * x := by
        have := h.map_smul x (1 : F)
        simp only [smul_eq_mul, mul_one] at this
        rw [this, mul_comm]
      have hmul : x * (x - c) = 0 := by
        calc x * (x - c) = x ^ 2 - c * x := by ring
          _ = h x - h x := by rw [← heq, ← hlin]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with rfl | hxc
      · simp
      · simp [sub_eq_zero.mp hxc]
    have hagree_le : (Finset.univ.filter (fun x : F ↦ h x = g x)).card ≤ 2 :=
      (Finset.card_le_card hagree_sub).trans Finset.card_le_two
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (p := fun x : F ↦ h x = g x)
    rw [Finset.card_univ, hcard] at hsplit
    have hdis_ge : 2 ≤ (Finset.univ.filter (fun x : F ↦ h x ≠ g x)).card := by
      have hne_eq : Finset.univ.filter (fun x : F ↦ ¬ h x = g x) =
          Finset.univ.filter (fun x : F ↦ h x ≠ g x) := rfl
      rw [hne_eq] at hsplit
      omega
    have hnat_sub : Nat.card {x : F // h x ≠ g x} =
        (Finset.univ.filter (fun x : F ↦ h x ≠ g x)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hnat_F : Nat.card F = 4 := by rw [Nat.card_eq_fintype_card, hcard]
    rw [hnat_sub, hnat_F]
    have hdisR : (2 : ℝ) ≤ ((Finset.univ.filter (fun x : F ↦ h x ≠ g x)).card : ℝ) := by
      exact_mod_cast hdis_ge
    norm_num
    linarith

end CslibFrontier.BooleanAnalysis

end
