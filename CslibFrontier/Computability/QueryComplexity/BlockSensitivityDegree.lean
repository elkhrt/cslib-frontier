/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Quadratic Block-Sensitivity vs. Degree Bound

This module establishes the sharp quadratic inequality `bs(f) ≤ deg(f)²` relating the block
sensitivity and multilinear polynomial degree of a Boolean function via iterated tensor
composition (`blockSensitivity_le_degree_sq`), together with the resulting quartic sensitivity bound
`bs(f) ≤ s(f)⁴` (`blockSensitivity_le_sensitivity_pow_four`).

## Main results

* `CslibFrontier.QueryComplexity.comp_mem_lowDegree_mul`: composing a multilinear function of degree
  at most `D` with coordinates of degree at most `E` yields degree at most `D * E`.
* `CslibFrontier.QueryComplexity.blockSensitivity_le_degree_sq`: `bs(f) ≤ deg(f)²`.
* `CslibFrontier.QueryComplexity.blockSensitivity_le_sensitivity_pow_four`: `bs(f) ≤ s(f)⁴`.
-/

public section

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-- Composing a real function on `{0, 1}^ι` of total degree at most `D` with Boolean coordinate
maps of degree at most `E` yields a function on `{0, 1}^κ` of degree at most `D * E`. -/
theorem comp_mem_lowDegree_mul {ι κ : Type*}
    {D E : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι D)
    {φ : (κ → Bool) → (ι → Bool)}
    (hφ : ∀ i : ι, (fun z => bitVal ℝ (φ z i)) ∈ lowDegree ℝ κ E) :
    (fun z => p (φ z)) ∈ lowDegree ℝ κ (D * E) := by
  rw [lowDegree] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S, hS, rfl⟩ := hq
    have hfun : (fun z => monomial ℝ S (φ z)) =
        ∏ i ∈ S, (fun z => bitVal ℝ (φ z i)) := by
      funext z
      simp [monomial, Finset.prod_apply]
    rw [hfun]
    exact lowDegree_mono (Nat.mul_le_mul_right E hS)
      (prod_mem_lowDegree S fun i _ => hφ i)
  | zero => exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul r f₁ _ ih => exact Submodule.smul_mem _ r ih

private def signedCopy {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (b : Bool) :
    BooleanFunction n :=
  fun z => Bool.xor (f z) (Bool.xor (f x₀) b)

private theorem signedCopy_self {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (b : Bool) :
    signedCopy f x₀ b x₀ = b := by
  simp [signedCopy]

private theorem signedCopy_ne_of_ne {n : ℕ} (f : BooleanFunction n) (x₀ z : BitString n) (b : Bool)
    (h : f z ≠ f x₀) : signedCopy f x₀ b z = !b := by
  simp only [signedCopy]
  cases hf : f z <;> cases hx : f x₀ <;> cases b <;> simp_all

private theorem signedCopy_mem_lowDegree {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n)
    (b : Bool) :
    (fun z => bitVal ℝ (signedCopy f x₀ b z)) ∈ lowDegree ℝ (Fin n) (degree f) := by
  have hf : (fun z => bitVal ℝ (f z)) ∈ lowDegree ℝ (Fin n) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  by_cases h : (f x₀ ^^ b) = true
  · have heq : (fun z => bitVal ℝ (signedCopy f x₀ b z)) = 1 - fun z => bitVal ℝ (f z) := by
      funext z
      simp only [signedCopy, h, Bool.xor_true, Pi.sub_apply, Pi.one_apply, bitVal_not]
    rw [heq]
    exact one_sub_mem_lowDegree hf
  · have hfalse : (f x₀ ^^ b) = false := Bool.eq_false_iff.mpr h
    have heq : (fun z => bitVal ℝ (signedCopy f x₀ b z)) = fun z => bitVal ℝ (f z) := by
      funext z
      simp [signedCopy, hfalse]
    rwa [heq]

private def iterBase {n : ℕ} (x₀ : BitString n) : (m : ℕ) → BitString (n ^ m)
  | 0 => fun _ => false
  | _ + 1 => fun k => x₀ (finProdFinEquiv.symm k).2

private def iterFn {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) :
    (m : ℕ) → BooleanFunction (n ^ m)
  | 0 => fun x => x ⟨0, by simp⟩
  | m + 1 => fun z =>
    iterFn f x₀ m fun i =>
      signedCopy f x₀ (iterBase x₀ m i) (fun j => z (finProdFinEquiv (i, j)))

private def iterFamilies {n : ℕ} (F : Finset (Block n)) : (m : ℕ) → Finset (Block (n ^ m))
  | 0 => {univ}
  | m + 1 => (iterFamilies F m ×ˢ F).image
      (fun p => (p.1 ×ˢ p.2).map finProdFinEquiv.toEmbedding)

private theorem iterFn_degree_le {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (m : ℕ) :
    degree (iterFn f x₀ m) ≤ degree f ^ m := by
  induction m with
  | zero =>
    rw [degree_le_iff_mem_lowDegree]
    have hmem : (fun x : BitString (n ^ 0) => bitVal ℝ (iterFn f x₀ 0 x)) ∈
        lowDegree ℝ (Fin (n ^ 0)) 1 := by
      simpa [iterFn] using bitVal_mem_lowDegree (R := ℝ) (⟨0, by simp⟩ : Fin (n ^ 0))
    simpa [pow_zero] using hmem
  | succ m ih =>
    rw [degree_le_iff_mem_lowDegree, pow_succ (degree f) m]
    have hm : (fun y => bitVal ℝ (iterFn f x₀ m y)) ∈ lowDegree ℝ (Fin (n ^ m)) (degree f ^ m) :=
      degree_le_iff_mem_lowDegree.mp ih
    refine comp_mem_lowDegree_mul hm fun i => ?_
    have hsub := comp_mem_lowDegree_mul (E := 1)
      (signedCopy_mem_lowDegree f x₀ (iterBase x₀ m i))
      (fun j => bitVal_mem_lowDegree (finProdFinEquiv (i, j)))
    rwa [mul_one] at hsub

private theorem iterFamilies_sensitive_and_card {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n)
    (F : Finset (Block n)) (hF : IsSensitiveFamily f x₀ F) (m : ℕ) :
    IsSensitiveFamily (iterFn f x₀ m) (iterBase x₀ m) (iterFamilies F m) ∧
      #(iterFamilies F m) = (#F) ^ m := by
  induction m with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro B hB
      simp only [iterFamilies, mem_singleton] at hB
      subst hB
      change iterFn f x₀ 0 (flipBlock univ (iterBase x₀ 0)) ≠ iterFn f x₀ 0 (iterBase x₀ 0)
      simp only [iterFn, flipBlock_apply_of_mem (mem_univ _), iterBase]
      decide
    · intro P hP Q hQ hPQ
      simp only [iterFamilies, mem_coe, mem_singleton] at hP hQ
      exact (hPQ (hP.trans hQ.symm)).elim
    · rw [iterFamilies, card_singleton, pow_zero]
  | succ m ih =>
    obtain ⟨ihFam, ihCard⟩ := ih
    have hdisj : ∀ p₁ ∈ iterFamilies F m ×ˢ F, ∀ p₂ ∈ iterFamilies F m ×ˢ F, p₁ ≠ p₂ →
        Disjoint ((p₁.1 ×ˢ p₁.2).map finProdFinEquiv.toEmbedding)
          ((p₂.1 ×ˢ p₂.2).map finProdFinEquiv.toEmbedding) := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hne
      rw [mem_product] at h₁ h₂
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at hk₁ hk₂
      rcases hk₁ with ⟨i₁, j₁, ⟨hi₁, hj₁⟩, hk₁eq⟩
      rcases hk₂ with ⟨i₂, j₂, ⟨hi₂, hj₂⟩, hk₂eq⟩
      have heq := finProdFinEquiv.injective (hk₁eq.trans hk₂eq.symm)
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      by_cases hA : A₁ = A₂
      · subst hA
        have hB : B₁ ≠ B₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mp (hF.2 h₁.2 h₂.2 hB) hj₁ hj₂
      · exact Finset.disjoint_left.mp (ihFam.2 h₁.1 h₂.1 hA) hi₁ hi₂
    have hnonempty : ∀ B ∈ F, B.Nonempty := fun B hB =>
      Finset.nonempty_iff_ne_empty.mpr fun h0 => hF.1 B hB (by simp [h0])
    have hnonempty_iter : ∀ A ∈ iterFamilies F m, A.Nonempty := fun A hA =>
      Finset.nonempty_iff_ne_empty.mpr fun h0 => ihFam.1 A hA (by simp [h0])
    have hinj : Set.InjOn (fun p : Block (n ^ m) × Block n =>
        ((p.1 ×ˢ p.2).map finProdFinEquiv.toEmbedding : Block (n ^ (m + 1))))
        (↑(iterFamilies F m ×ˢ F) : Set (Block (n ^ m) × Block n)) := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hmap
      rw [mem_coe, mem_product] at h₁ h₂
      by_contra hne
      have hd := hdisj _ (mem_product.mpr h₁) _ (mem_product.mpr h₂) hne
      have hmap' : (A₁ ×ˢ B₁).map finProdFinEquiv.toEmbedding =
          (A₂ ×ˢ B₂).map finProdFinEquiv.toEmbedding := hmap
      rw [hmap', disjoint_self] at hd
      obtain ⟨i, hi⟩ := hnonempty_iter A₁ h₁.1
      obtain ⟨j, hj⟩ := hnonempty B₁ h₁.2
      have hmem : finProdFinEquiv (i, j) ∈ (A₂ ×ˢ B₂).map finProdFinEquiv.toEmbedding := by
        rw [← hmap']
        exact mem_map.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩
      rw [hd] at hmem
      simp at hmem
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro C hC
      simp only [iterFamilies, mem_image, mem_product, Prod.exists] at hC
      rcases hC with ⟨A, B, ⟨hA, hB⟩, rfl⟩
      have hinner : ∀ i : Fin (n ^ m),
          signedCopy f x₀ (iterBase x₀ m i)
            (fun j => flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
              (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) =
          flipBlock A (iterBase x₀ m) i := by
        intro i
        by_cases hiA : i ∈ A
        · have hvec : (fun j : Fin n =>
              flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) = flipBlock B x₀ := by
            funext j
            by_cases hjB : j ∈ B
            · have hmem : finProdFinEquiv (i, j) ∈ (A ×ˢ B).map finProdFinEquiv.toEmbedding :=
                mem_map.mpr ⟨(i, j), mem_product.mpr ⟨hiA, hjB⟩, rfl⟩
              have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                  !(iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
                flipBlock_apply_of_mem hmem
              rw [hfl, flipBlock_apply_of_mem hjB, iterBase]
              simp
            · have hmem : finProdFinEquiv (i, j) ∉ (A ×ˢ B).map finProdFinEquiv.toEmbedding := by
                intro h
                simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at h
                rcases h with ⟨i', j', ⟨_, hj'⟩, heq⟩
                rcases Prod.ext_iff.mp (finProdFinEquiv.injective heq) with ⟨_, rfl⟩
                exact hjB hj'
              have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
                flipBlock_apply_of_notMem hmem
              rw [hfl, flipBlock_apply_of_notMem hjB, iterBase]
              simp
          rw [hvec, signedCopy_ne_of_ne f x₀ (flipBlock B x₀) (iterBase x₀ m i) (hF.1 B hB),
            flipBlock_apply_of_mem hiA]
        · have hvec : (fun j : Fin n =>
              flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) = x₀ := by
            funext j
            have hmem : finProdFinEquiv (i, j) ∉ (A ×ˢ B).map finProdFinEquiv.toEmbedding := by
              intro h
              simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at h
              rcases h with ⟨i', j', ⟨hi', _⟩, heq⟩
              rcases Prod.ext_iff.mp (finProdFinEquiv.injective heq) with ⟨rfl, _⟩
              exact hiA hi'
            have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
              flipBlock_apply_of_notMem hmem
            rw [hfl, iterBase]
            simp
          rw [hvec, signedCopy_self, flipBlock_apply_of_notMem hiA]
      have hlhs : iterFn f x₀ (m + 1)
          (flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding) (iterBase x₀ (m + 1))) =
          iterFn f x₀ m (flipBlock A (iterBase x₀ m)) := by
        simp only [iterFn]
        congr 1
        funext i
        exact hinner i
      have hrhs : iterFn f x₀ (m + 1) (iterBase x₀ (m + 1)) = iterFn f x₀ m (iterBase x₀ m) := by
        simp only [iterFn]
        congr 1
        funext i
        have hvec : (fun j : Fin n => iterBase x₀ (m + 1) (finProdFinEquiv (i, j))) = x₀ := by
          funext j; simp [iterBase]
        rw [hvec, signedCopy_self]
      change iterFn f x₀ (m + 1)
          (flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding) (iterBase x₀ (m + 1))) ≠
          iterFn f x₀ (m + 1) (iterBase x₀ (m + 1))
      rw [hlhs, hrhs]
      exact ihFam.1 A hA
    · intro P₁ hP₁ P₂ hP₂ hne
      simp only [iterFamilies, mem_coe, mem_image] at hP₁ hP₂
      rcases hP₁ with ⟨p₁, hp₁, rfl⟩
      rcases hP₂ with ⟨p₂, hp₂, rfl⟩
      exact hdisj p₁ hp₁ p₂ hp₂ (fun h => hne (by rw [h]))
    · rw [iterFamilies, card_image_of_injOn hinj, card_product, ihCard, pow_succ]

/-- The sharp quadratic bound between block sensitivity and multilinear degree:
`bs(f) ≤ deg(f)²` for every Boolean function `f`. -/
theorem blockSensitivity_le_degree_sq {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ degree f ^ 2 := by
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x₀)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hF
  have hbs_eq : #F = blockSensitivity f := by
    have hbs_def : blockSensitivity f = univ.sup (blockSensitivityAt f) := rfl
    have hbsAt_def : blockSensitivityAt f x₀ = (sensitiveFamilies f x₀).sup card := rfl
    rw [hbs_def, hx₀, hbsAt_def, hFcard]
  have hpow : ∀ m : ℕ, (blockSensitivity f : ℝ) ^ m ≤ 2 * ((degree f : ℝ) ^ 2) ^ m := by
    intro m
    obtain ⟨hFam, hcard⟩ := iterFamilies_sensitive_and_card f x₀ F hF m
    have hns := blockSensitivity_le_two_mul_degree_sq (iterFn f x₀ m)
    have hbs_le : blockSensitivity f ^ m ≤ 2 * (degree f ^ 2) ^ m := by
      calc blockSensitivity f ^ m
          = #(iterFamilies F m) := by rw [← hbs_eq, hcard]
        _ ≤ blockSensitivity (iterFn f x₀ m) := card_le_blockSensitivity hFam
        _ ≤ 2 * degree (iterFn f x₀ m) ^ 2 := hns
        _ ≤ 2 * (degree f ^ m) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (iterFn_degree_le f x₀ m) 2)
        _ = 2 * (degree f ^ 2) ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul]
    exact_mod_cast hbs_le
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos (degree f) with hd0 | hdpos
  · have h1 := hpow 1
    rw [pow_one, hd0, Nat.cast_zero, sq, mul_zero, pow_one, mul_zero] at h1
    have hpos : (0 : ℝ) < blockSensitivity f := by exact_mod_cast lt_of_le_of_lt (by omega) hlt
    linarith
  · have hden : (0 : ℝ) < (degree f : ℝ) ^ 2 := by positivity
    have hratio : 1 < (blockSensitivity f : ℝ) / ((degree f : ℝ) ^ 2) :=
      (one_lt_div hden).mpr (by exact_mod_cast hlt)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hratio
    have hpowm := hpow m
    rw [div_pow, lt_div_iff₀ (pow_pos hden m)] at hm
    linarith

/-- The quartic bound between block sensitivity and sensitivity: `bs(f) ≤ s(f)⁴`. -/
theorem blockSensitivity_le_sensitivity_pow_four {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ sensitivity f ^ 4 :=
  (blockSensitivity_le_degree_sq f).trans
    ((Nat.pow_le_pow_left (degree_le_sensitivity_sq f) 2).trans_eq (by ring))

end CslibFrontier.QueryComplexity

end
