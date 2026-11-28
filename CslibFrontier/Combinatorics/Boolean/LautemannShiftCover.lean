module

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift Covers of Dense Subsets of the Boolean Hypercube

This module proves quantitative probabilistic bounds for covering the Boolean hypercube
`BitString m` by additive (`𝔽₂`-XOR) shifts of a dense subset `R ⊆ BitString m`, following
Lautemann's shift-covering method.

## Main results

* `CslibFrontier.Combinatorics.Boolean.lautemann_shift_cover_card_ge`: if `1 ≤ m`, `0 < ε ≤ 1`,
  `R ⊆ BitString m` has cardinality at least `ε · 2 ^ m`, and `10 · m / ε ≤ t`, then at least a
  `1 - 2 ^ (-m)` fraction of `t`-tuples of shifts `s : Fin t → BitString m` cover every
  `z : BitString m` as `z = y + s i` with `y ∈ R`.
* `CslibFrontier.Combinatorics.Boolean.exists_lautemann_shift_cover`: existence of a `t`-tuple of
  shifts covering all of `BitString m` under the same hypotheses.
-/

public section

namespace CslibFrontier.Combinatorics.Boolean

open Cslib

/-- Quantitative shift-cover bound in the Boolean hypercube: if `1 ≤ m`, `0 < ε ≤ 1`,
`R ⊆ BitString m` satisfies `ε * 2 ^ m ≤ R.card`, and `10 * m / ε ≤ t`, then at least a
`1 - 2 ^ (-m)` fraction of `t`-tuples `s : Fin t → BitString m` satisfy
`∀ z, ∃ y ∈ R, ∃ i, z = y + s i`. -/
theorem lautemann_shift_cover_card_ge {m t : ℕ} (_hm : 1 ≤ m) {ε : ℝ}
    (hεPos : 0 < ε) (hεLe : ε ≤ 1)
    (R : Finset (BitString m)) (hR : ε * (2 : ℝ) ^ m ≤ (R.card : ℝ))
    (ht : (10 : ℝ) * (m : ℝ) / ε ≤ (t : ℝ)) :
    (1 - (2 : ℝ) ^ (-(m : ℝ))) * ((2 : ℝ) ^ m) ^ t ≤
      ((Finset.univ.filter fun s : Fin t → BitString m ↦
        ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i).card : ℝ) := by
  classical
  let misses (z : BitString m) : Finset (Fin t → BitString m) :=
    Finset.univ.filter fun s : Fin t → BitString m ↦ ∀ i : Fin t, ∀ y ∈ R, z ≠ y + s i
  have hMissCard : ∀ z : BitString m, (misses z).card = (2 ^ m - R.card) ^ t := by
    intro z
    let avoidSet : Finset (BitString m) := Finset.univ \ (R.image fun y ↦ z + y)
    have hEq : misses z = Fintype.piFinset (fun _ : Fin t ↦ avoidSet) := by
      ext s
      simp only [misses, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        avoidSet, Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
      constructor
      · intro h i y hy heq
        apply h i y hy
        rw [← heq]
        funext k
        simp only [Pi.add_apply, Bool.add_eq_xor]
        cases z k <;> cases y k <;> rfl
      · intro h i y hy heq
        apply h i y hy
        rw [heq]
        funext k
        simp only [Pi.add_apply, Bool.add_eq_xor]
        cases s i k <;> cases y k <;> rfl
    rw [hEq, Fintype.card_piFinset]
    have hInj : Function.Injective (fun y : BitString m ↦ z + y) := by
      intro y₁ y₂ h
      funext k
      have hk := congrFun h k
      simp only [Pi.add_apply, Bool.add_eq_xor] at hk
      cases hzk : z k <;> cases hy1 : y₁ k <;> cases hy2 : y₂ k <;> simp_all
    have hAvoidCard : avoidSet.card = 2 ^ m - R.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective R hInj]
      simp [BitString]
    simp [hAvoidCard]
  let Bad := Finset.univ.filter fun s : Fin t → BitString m ↦
    ¬ ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i
  have hBadSub : Bad ⊆ Finset.univ.biUnion misses := by
    intro s hs
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    push Not at hs
    rcases hs with ⟨z, hz⟩
    refine Finset.mem_biUnion.2 ⟨z, Finset.mem_univ z, ?_⟩
    simp only [misses, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i y hy ↦ hz y hy i
  have hBadNat : Bad.card ≤ 2 ^ m * (2 ^ m - R.card) ^ t := by
    calc Bad.card
      _ ≤ (Finset.univ.biUnion misses).card := Finset.card_le_card hBadSub
      _ ≤ ∑ z : BitString m, (misses z).card := Finset.card_biUnion_le
      _ = ∑ _z : BitString m, (2 ^ m - R.card) ^ t := by simp [hMissCard]
      _ = 2 ^ m * (2 ^ m - R.card) ^ t := by simp [BitString]
  have hRle : R.card ≤ 2 ^ m := by
    simpa [BitString] using Finset.card_le_univ R
  have hBaseLe : ((2 ^ m - R.card : ℕ) : ℝ) ≤ (1 - ε) * (2 : ℝ) ^ m := by
    rw [Nat.cast_sub hRle, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1mεNonneg : 0 ≤ 1 - ε := by linarith
  have hBadReal : (Bad.card : ℝ) ≤ (2 : ℝ) ^ m * ((1 - ε) ^ t * ((2 : ℝ) ^ m) ^ t) := by
    have h1 : (Bad.card : ℝ) ≤ (2 : ℝ) ^ m * ((2 ^ m - R.card : ℕ) : ℝ) ^ t := by
      exact_mod_cast hBadNat
    have h2 : ((2 ^ m - R.card : ℕ) : ℝ) ^ t ≤ ((1 - ε) * (2 : ℝ) ^ m) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hBaseLe t
    rw [mul_pow] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hExpLe : (1 - ε) ^ t ≤ Real.exp (-(10 * (m : ℝ))) := by
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have h2 : (1 - ε) ^ t ≤ (Real.exp (-ε)) ^ t := pow_le_pow_left₀ h1mεNonneg h1 t
    rw [← Real.exp_nat_mul] at h2
    have hte : (10 : ℝ) * (m : ℝ) ≤ (t : ℝ) * ε := (div_le_iff₀ hεPos).1 ht
    exact h2.trans (Real.exp_le_exp.2 (by linarith))
  have h4LeExp : (2 : ℝ) ^ m * Real.exp (-(10 * (m : ℝ))) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
    have h11 : (4 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have hpow4 : (4 : ℝ) ^ m ≤ Real.exp (10 * (m : ℝ)) := by
      calc (4 : ℝ) ^ m ≤ (Real.exp 10) ^ m := pow_le_pow_left₀ (by norm_num) h11 m
        _ = Real.exp (m * 10) := (Real.exp_nat_mul 10 m).symm
        _ = Real.exp (10 * (m : ℝ)) := by ring_nf
    rw [Real.exp_neg, ← div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      div_le_iff₀ (Real.exp_pos _), mul_comm ((2 : ℝ) ^ m)⁻¹,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hsq : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    linarith
  have hBadBound : (Bad.card : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) * ((2 : ℝ) ^ m) ^ t := by
    calc (Bad.card : ℝ)
      _ ≤ (2 : ℝ) ^ m * ((1 - ε) ^ t * ((2 : ℝ) ^ m) ^ t) := hBadReal
      _ = ((2 : ℝ) ^ m * (1 - ε) ^ t) * ((2 : ℝ) ^ m) ^ t := by ring
      _ ≤ ((2 : ℝ) ^ m * Real.exp (-(10 * (m : ℝ)))) * ((2 : ℝ) ^ m) ^ t := by gcongr
      _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * ((2 : ℝ) ^ m) ^ t := by gcongr
  have hTot : (Finset.univ.filter fun s : Fin t → BitString m ↦
        ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i).card + Bad.card = (2 ^ m) ^ t := by
    dsimp only [Bad]
    rw [Finset.card_filter_add_card_filter_not]
    simp [BitString]
  have hTotR : ((Finset.univ.filter fun s : Fin t → BitString m ↦
        ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i).card : ℝ) + (Bad.card : ℝ) =
      ((2 : ℝ) ^ m) ^ t := by exact_mod_cast hTot
  linarith

/-- Existence of a `t`-shift cover of `BitString m` by a dense subset `R`. -/
theorem exists_lautemann_shift_cover {m t : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hεPos : 0 < ε) (hεLe : ε ≤ 1)
    (R : Finset (BitString m)) (hR : ε * (2 : ℝ) ^ m ≤ (R.card : ℝ))
    (ht : (10 : ℝ) * (m : ℝ) / ε ≤ (t : ℝ)) :
    ∃ s : Fin t → BitString m, ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i := by
  classical
  have hGe := lautemann_shift_cover_card_ge hm hεPos hεLe R hR ht
  have hPos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-(m : ℝ))) * ((2 : ℝ) ^ m) ^ t := by
    have hpowLt : (2 : ℝ) ^ (-(m : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      have : ((2 : ℝ) ^ m)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2m
      linarith
    exact mul_pos (by linarith) (by positivity)
  have hCardPos : 0 < (Finset.univ.filter fun s : Fin t → BitString m ↦
      ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i).card := by
    by_contra h0
    have hEq0 : (Finset.univ.filter fun s : Fin t → BitString m ↦
        ∀ z : BitString m, ∃ y ∈ R, ∃ i : Fin t, z = y + s i).card = 0 := by omega
    rw [hEq0, Nat.cast_zero] at hGe
    linarith
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hCardPos
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

end CslibFrontier.Combinatorics.Boolean
