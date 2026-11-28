module

public import CslibFrontier.Computability.PCP.AssignmentTester
public import CslibFrontier.Computability.PropertyTesting.Tolerant.Boolean
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.Data.Code.Hadamard

import CslibFrontier.Computability.PropertyTesting.Linearity
import CslibFrontier.Foundations.BooleanAnalysis.Linearity
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Property Testing of Hadamard Codes and Long Codes

Establishes three Boolean code-testing results built on `Cslib.BitString.hadamardCode`,
`Cslib.BitString.longCode`, and `Cslib.PCP.HadamardTester.blrTest`:

1. One-sided constant-query `ε`-testability of Hadamard codewords (equivalently `ℤ₂`-linear
   Boolean functions) with arbitrary soundness error `η > 0`.
2. One-sided constant-query `ε`-testability of long codewords (equivalently dictator functions)
   with arbitrary soundness error `η > 0`, combining linearity, self-corrected oddness, and
   self-corrected subcube tests.
3. Decision-tree counting construction of a family of subsets of Hadamard codewords that admits
   no `n / 4`-query `1/3`-tester for `n ≥ 20`, and hence no constant-query `1/3`-tester.

## Main definitions

* `CslibFrontier.PropertyTesting.Tolerant.IsHadamardCode`: Hadamard codeword membership.
* `CslibFrontier.PropertyTesting.Tolerant.IsLongCode`: long codeword / dictator membership.
* `CslibFrontier.PropertyTesting.Tolerant.hardHadamardIndicator` and
  `CslibFrontier.PropertyTesting.Tolerant.hardHadamardProperty`: hard property of Hadamard codes.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTester_isHadamardCode_with_soundness`
  and `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTester_isHadamardCode`.
* `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTester_isLongCode_with_soundness`
  and `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTester_isLongCode`.
* `CslibFrontier.PropertyTesting.Tolerant.not_isTester_hardHadamardProperty` and
  `CslibFrontier.PropertyTesting.Tolerant.exists_untestable_hadamardProperty`.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Cslib.BitString Cslib.PCP Cslib.PCP.HadamardTester Finset
open scoped BigOperators

/-! ### Hadamard codes and linearity testing -/

/-- The property that `f : (ι → Bool) → Bool` is a Hadamard codeword (`f = hadamardCode x` for
some `x : ι → Bool`). -/
def IsHadamardCode (ι : Type*) [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ x : ι → Bool, f = hadamardCode x

@[simp]
theorem isHadamardCode_hadamardCode {ι : Type*} [Fintype ι] (x : ι → Bool) :
    IsHadamardCode ι (hadamardCode x) :=
  ⟨x, rfl⟩

theorem isHadamardCode_iff_linear {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} :
    IsHadamardCode ι f ↔ ∀ x y : ι → Bool, f (x + y) = (f x ^^ f y) :=
  exists_eq_hadamardCode_iff

theorem isHadamardCode_iff_exists_parityOn {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} :
    IsHadamardCode ι f ↔ ∃ S : Finset ι, f = parityOn S := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Finset.univ.filter fun i ↦ x i = true, hadamardCode_eq_parityOn x⟩
  · rintro ⟨S, rfl⟩
    exact ⟨fun i ↦ decide (i ∈ S), (hadamardCode_decide_mem S).symm⟩

private theorem relHammingDist_fun_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    relHammingDist f g = (hammingDist f g : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [relHammingDist_eq_div, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- Amplified 1-sided linearity / Hadamard code tester: for every `ε > 0` and soundness error
bound `η > 0`, there is a constant `k` such that `k` repeated linearity trials use at most `3 * k`
queries, accept every Hadamard codeword with probability `1`, and accept every `ε`-far function
with probability at most `η`. -/
theorem exists_blrTester_with_soundness {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ k : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      (∀ f : (ι → Bool) → Bool, IsHadamardCode ι f →
        ((blrTest ι).repeatAll k).acceptProb f = 1) ∧
      (∀ f : (ι → Bool) → Bool, IsFar (IsHadamardCode ι) ε f →
        ((blrTest ι).repeatAll k).acceptProb f ≤ η) := by
  let ε' := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hlt1 : 1 - ε' < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη hlt1
  refine ⟨k, fun ι _ _ ↦ ⟨?_, ?_⟩⟩
  · intro f hf
    obtain ⟨S, rfl⟩ := isHadamardCode_iff_exists_parityOn.mp hf
    exact acceptProb_repeatAll_blrTest_parityOn k S
  · intro f hfar
    have hfar' : ∀ S : Finset ι, ε' ≤ (hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι := by
      intro S
      have hS : IsHadamardCode ι (parityOn S) :=
        isHadamardCode_iff_exists_parityOn.mpr ⟨S, rfl⟩
      have hd := hfar (parityOn S) hS
      rw [relHammingDist_fun_eq] at hd
      exact hε'_le.trans hd
    exact (acceptProb_repeatAll_blrTest_le hfar' k).trans hk.le

/-- **Linearity / Hadamard Code Testing**: for every `ε > 0`, there exists `q : ℕ` (independent
of `ι`) such that `IsHadamardCode ι` admits a 1-sided `ε`-tester of depth at most `q`. -/
theorem exists_oneSidedTester_isHadamardCode {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∃ μ : RandomizedDecisionTree (ι → Bool) Bool,
        μ.depth ≤ q ∧ IsOneSidedTester (IsHadamardCode ι) ε μ := by
  obtain ⟨k, hk⟩ := exists_blrTester_with_soundness hε (by norm_num : (0 : ℝ) < 1 / 3)
  refine ⟨3 * k, fun ι _ _ ↦ ?_⟩
  let T := (blrTest ι).repeatAll k
  have : Nonempty (Fin k → (ι → Bool) × (ι → Bool)) := ⟨fun _ ↦ (0, 0)⟩
  refine ⟨localTestToRandomizedDecisionTree T, ?_, ?_⟩
  · have hd := depth_localTestToRandomizedDecisionTree_le T
    have hcard : FinEnum.card (Fin k × Fin 3) = 3 * k := by
      rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      ring
    exact hd.trans_eq hcard
  · refine ⟨fun f hf ↦ ?_, fun f hfar ↦ ?_⟩
    · rw [acceptProb_localTestToRandomizedDecisionTree]
      exact (hk ι).1 f hf
    · rw [acceptProb_localTestToRandomizedDecisionTree]
      exact (hk ι).2 f hfar

/-! ### Long codes and 1-sided dictator testing -/

/-- The property that `B : (ι → Bool) → Bool` is a long codeword (equivalently, a dictator
function `f ↦ f a` for some `a : ι`). -/
def IsLongCode (ι : Type*) (B : (ι → Bool) → Bool) : Prop :=
  ∃ a : ι, B = longCode a

@[simp]
theorem isLongCode_longCode {ι : Type*} (a : ι) : IsLongCode ι (longCode a) :=
  ⟨a, rfl⟩

theorem isLongCode_iff_dictator {ι : Type*} {B : (ι → Bool) → Bool} :
    IsLongCode ι B ↔ ∃ a : ι, ∀ f : ι → Bool, B f = f a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ ↦ rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext ha⟩

/-- Self-corrected oddness / nonzero test on `B : (ι → Bool) → Bool`: checks
`B r ^^ B (r + 1) = true`. -/
def longCodeNonzeroTest (ι : Type*) :
    LocalTest (ι → Bool) (ι → Bool) (Fin 2) Bool where
  query r := ![r, r + fun _ ↦ true]
  Accepts _ a := (a 0 ^^ a 1) = true

instance instDecidableAcceptsLongCodeNonzeroTest (ι : Type*) (r : ι → Bool) (a : Fin 2 → Bool) :
    Decidable ((longCodeNonzeroTest ι).Accepts r a) :=
  inferInstanceAs (Decidable ((a 0 ^^ a 1) = true))

/-- Self-corrected subcube test on `B : (ι → Bool) → Bool`: checks
`selfCorrect B g r₁ || !selfCorrect B (g && h) r₂ = true`. -/
def longCodeSubcubeLocalTest (ι : Type*) :
    LocalTest (ι → Bool)
      ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) (Fin 4) Bool where
  query ω :=
    ![ω.2.2.1, ω.1 + ω.2.2.1, ω.2.2.2, (fun i ↦ ω.1 i && ω.2.1 i) + ω.2.2.2]
  Accepts _ a := ((a 0 ^^ a 1) || !(a 2 ^^ a 3)) = true

instance instDecidableAcceptsLongCodeSubcubeLocalTest (ι : Type*)
    (ω : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) (a : Fin 4 → Bool) :
    Decidable ((longCodeSubcubeLocalTest ι).Accepts ω a) :=
  inferInstanceAs (Decidable (((a 0 ^^ a 1) || !(a 2 ^^ a 3)) = true))

private theorem acceptProb_longCodeNonzeroTest_longCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) :
    (longCodeNonzeroTest ι).acceptProb (longCode a) = 1 := by
  have : Nonempty (ι → Bool) := ⟨0⟩
  rw [LocalTest.acceptProb_eq_one_iff]
  intro r
  change (longCode a r ^^ longCode a (r + fun _ ↦ true)) = true
  rw [isOdd_longCode a r]
  cases longCode a r <;> rfl

private theorem acceptProb_longCodeNonzeroTest_le_of_close_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B : (ι → Bool) → Bool} {ε : ℝ}
    (hB : relHammingDist B (hadamardCode (0 : ι → Bool)) ≤ ε) :
    (longCodeNonzeroTest ι).acceptProb B ≤ 2 * ε := by
  have hzero : hadamardCode (0 : ι → Bool) = fun _ ↦ false := by
    funext r
    simp [hadamardCode_apply]
    rfl
  have hdist : (𝔼 r : ι → Bool, if B r = true then (1 : ℝ) else 0) ≤ ε := by
    rw [relHammingDist_fun_eq] at hB
    have hcard : (hammingDist B (hadamardCode (0 : ι → Bool)) : ℝ) / (2 : ℝ) ^ Fintype.card ι =
        𝔼 r : ι → Bool, if B r = true then (1 : ℝ) else 0 := by
      rw [hzero, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      unfold hammingDist
      rw [Finset.sum_boole]
      congr 2
      ext r
      cases B r <;> simp
    linarith
  have hshift : (𝔼 r : ι → Bool, if B (r + fun _ ↦ true) = true then (1 : ℝ) else 0) =
      𝔼 r : ι → Bool, if B r = true then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (fun _ : ι ↦ true)) _ _ fun r ↦ ?_
    rfl
  calc (longCodeNonzeroTest ι).acceptProb B
      = 𝔼 r : ι → Bool, if (B r ^^ B (r + fun _ ↦ true)) = true then (1 : ℝ) else 0 := by
        simp only [LocalTest.acceptProb, LocalTest.Passes, longCodeNonzeroTest, Matrix.cons_val]
        exact Finset.expect_congr rfl fun _ _ ↦ by congr
    _ ≤ 𝔼 r : ι → Bool, ((if B r = true then (1 : ℝ) else 0) +
          (if B (r + fun _ ↦ true) = true then (1 : ℝ) else 0)) := by
        gcongr with r _
        cases B r <;> cases B (r + fun _ ↦ true) <;> norm_num
    _ = (𝔼 r : ι → Bool, if B r = true then (1 : ℝ) else 0) +
          (𝔼 r : ι → Bool, if B (r + fun _ ↦ true) = true then (1 : ℝ) else 0) :=
        Finset.expect_add_distrib ..
    _ ≤ 2 * ε := by linarith

private theorem acceptProb_longCodeSubcubeLocalTest_longCode {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι) :
    (longCodeSubcubeLocalTest ι).acceptProb (longCode a) = 1 := by
  have : Nonempty ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) := ⟨(0, 0, 0, 0)⟩
  rw [LocalTest.acceptProb_eq_one_iff]
  rintro ⟨g, h, r₁, r₂⟩
  change (selfCorrect (longCode a) g r₁ ||
      !selfCorrect (longCode a) (fun i ↦ g i && h i) r₂) = true
  rw [longCode_eq_hadamardCode, selfCorrect_hadamardCode, selfCorrect_hadamardCode,
    ← longCode_eq_hadamardCode]
  exact longCodeSubcubeAccept_longCode a g h

private theorem acceptProb_longCodeSubcubeLocalTest_le_of_close_linear {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B : (ι → Bool) → Bool} {s : ι → Bool} {ε : ℝ}
    (hs0 : s ≠ 0) (hnotLC : ∀ a : ι, hadamardCode s ≠ longCode a)
    (hB : relHammingDist B (hadamardCode s) ≤ ε) :
    (longCodeSubcubeLocalTest ι).acceptProb B ≤ 7 / 8 + 4 * ε := by
  have hB' : (hammingDist B (hadamardCode s) : ℝ) / 2 ^ Fintype.card ι ≤ ε := by
    rwa [relHammingDist_fun_eq] at hB
  have hsc (u : ι → Bool) :
      (𝔼 r : ι → Bool, if selfCorrect B u r ≠ hadamardCode s u then (1 : ℝ) else 0) ≤ 2 * ε := by
    have h1 := one_sub_two_mul_le_expect_selfCorrect_hadamardCode hB' u
    have hsum : (𝔼 r : ι → Bool, if selfCorrect B u r ≠ hadamardCode s u then (1 : ℝ) else 0) +
        (𝔼 r : ι → Bool, if selfCorrect B u r = hadamardCode s u then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_add_distrib]
      trans 𝔼 _r : ι → Bool, (1 : ℝ)
      · refine Finset.expect_congr rfl fun r _ ↦ ?_
        by_cases h : selfCorrect B u r = hadamardCode s u <;>
          simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> norm_num
      · exact Fintype.expect_const (1 : ℝ)
    linarith
  have hlin : ∀ f g : ι → Bool, hadamardCode s (f + g) = (hadamardCode s f ^^ hadamardCode s g) :=
    hadamardCode_add s
  have hne0 : hadamardCode s ≠ 0 := by
    intro h0
    apply hs0
    have h0' : hadamardCode s = hadamardCode 0 := by
      rw [h0]
      funext r
      simp [hadamardCode_apply]
    exact hadamardCode_injective h0'
  have hsub := longCodeSubcubeProb_le_of_linear hlin hne0 hnotLC
  have hprob : (longCodeSubcubeLocalTest ι).acceptProb B =
      𝔼 g : ι → Bool, 𝔼 h : ι → Bool, 𝔼 r₁ : ι → Bool, 𝔼 r₂ : ι → Bool,
        if (selfCorrect B g r₁ || !selfCorrect B (fun i ↦ g i && h i) r₂) = true then (1 : ℝ)
        else 0 := by
    simp only [LocalTest.acceptProb, Fintype.expect_prod_type, LocalTest.Passes,
      longCodeSubcubeLocalTest, selfCorrect, Matrix.cons_val]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦
      Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by congr
  rw [hprob]
  calc 𝔼 g : ι → Bool, 𝔼 h : ι → Bool, 𝔼 r₁ : ι → Bool, 𝔼 r₂ : ι → Bool,
          (if (selfCorrect B g r₁ || !selfCorrect B (fun i ↦ g i && h i) r₂) = true then (1 : ℝ)
            else 0)
      ≤ 𝔼 g : ι → Bool, 𝔼 h : ι → Bool, 𝔼 r₁ : ι → Bool, 𝔼 r₂ : ι → Bool,
          (bitVal ℝ (longCodeSubcubeAccept (hadamardCode s) g h) +
            (if selfCorrect B g r₁ ≠ hadamardCode s g then (1 : ℝ) else 0) +
            (if selfCorrect B (fun i ↦ g i && h i) r₂ ≠
              hadamardCode s (fun i ↦ g i && h i) then (1 : ℝ) else 0)) := by
        gcongr with g _ h _ r₁ _ r₂ _
        by_cases h1 : selfCorrect B g r₁ = hadamardCode s g
        · by_cases h2 : selfCorrect B (fun i ↦ g i && h i) r₂ =
              hadamardCode s (fun i ↦ g i && h i)
          · simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
            unfold longCodeSubcubeAccept bitVal
            cases (hadamardCode s g || !hadamardCode s (fun i ↦ g i && h i)) <;> norm_num
          · simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte]
            have hbv : 0 ≤ bitVal ℝ (longCodeSubcubeAccept (hadamardCode s) g h) := by
              unfold bitVal; split_ifs <;> norm_num
            have h1' : (0 : ℝ) ≤ if selfCorrect B g r₁ ≠ hadamardCode s g then 1 else 0 := by
              split_ifs <;> norm_num
            split_ifs <;> linarith [hbv, h1']
        · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
          have hbv : 0 ≤ bitVal ℝ (longCodeSubcubeAccept (hadamardCode s) g h) := by
            unfold bitVal; split_ifs <;> norm_num
          have h2' : (0 : ℝ) ≤ if selfCorrect B (fun i ↦ g i && h i) r₂ ≠
              hadamardCode s (fun i ↦ g i && h i) then 1 else 0 := by
            split_ifs <;> norm_num
          split_ifs <;> linarith [hbv, h2']
    _ = longCodeSubcubeProb (hadamardCode s) +
          (𝔼 g : ι → Bool, 𝔼 _h : ι → Bool,
            𝔼 r₁ : ι → Bool, if selfCorrect B g r₁ ≠ hadamardCode s g then (1 : ℝ) else 0) +
          (𝔼 g : ι → Bool, 𝔼 h : ι → Bool,
            𝔼 r₂ : ι → Bool, if selfCorrect B (fun i ↦ g i && h i) r₂ ≠
              hadamardCode s (fun i ↦ g i && h i) then (1 : ℝ) else 0) := by
        simp only [Finset.expect_add_distrib, Fintype.expect_const]
        rfl
    _ ≤ 7 / 8 + 2 * ε + 2 * ε := by
        have hpart1 : (𝔼 g : ι → Bool, 𝔼 _h : ι → Bool,
            𝔼 r₁ : ι → Bool, if selfCorrect B g r₁ ≠ hadamardCode s g then (1 : ℝ) else 0) ≤
            2 * ε := by
          calc _ ≤ 𝔼 _g : ι → Bool, 𝔼 _h : ι → Bool, (2 * ε) := by
                gcongr with g _ h _
                exact hsc g
            _ = 2 * ε := by simp
        have hpart2 : (𝔼 g : ι → Bool, 𝔼 h : ι → Bool,
            𝔼 r₂ : ι → Bool, if selfCorrect B (fun i ↦ g i && h i) r₂ ≠
              hadamardCode s (fun i ↦ g i && h i) then (1 : ℝ) else 0) ≤ 2 * ε := by
          calc _ ≤ 𝔼 _g : ι → Bool, 𝔼 _h : ι → Bool, (2 * ε) := by
                gcongr with g _ h _
                exact hsc (fun i ↦ g i && h i)
            _ = 2 * ε := by simp
        linarith
    _ = 7 / 8 + 4 * ε := by ring

/-- Combined 1-sided long-code local test with repetition parameters `k₁, k₂, k₃`. -/
@[expose] def longCodeLocalTest (ι : Type*) (k₁ k₂ k₃ : ℕ) :=
  ((blrTest ι).repeatAll k₁).and
    (((longCodeNonzeroTest ι).repeatAll k₂).and ((longCodeSubcubeLocalTest ι).repeatAll k₃))

instance instDecidableAcceptsLongCodeLocalTest (ι : Type*) (k₁ k₂ k₃ : ℕ)
    (r : (Fin k₁ → (ι → Bool) × (ι → Bool)) ×
      ((Fin k₂ → ι → Bool) ×
        (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool))))
    (a : (Fin k₁ × Fin 3) ⊕ ((Fin k₂ × Fin 2) ⊕ (Fin k₃ × Fin 4)) → Bool) :
    Decidable ((longCodeLocalTest ι k₁ k₂ k₃).Accepts r a) :=
  inferInstanceAs <| Decidable <|
    (∀ i : Fin k₁, (a (.inl (i, 0)) ^^ a (.inl (i, 1))) = a (.inl (i, 2))) ∧
    ((∀ i : Fin k₂, (a (.inr (.inl (i, 0))) ^^ a (.inr (.inl (i, 1)))) = true) ∧
     (∀ i : Fin k₃,
       ((a (.inr (.inr (i, 0))) ^^ a (.inr (.inr (i, 1)))) ||
        !(a (.inr (.inr (i, 2))) ^^ a (.inr (.inr (i, 3))))) = true))

/-- Amplified 1-sided long-code / dictator tester: for every `ε > 0` and soundness bound `η > 0`,
there exist repetition counts `k₁, k₂, k₃` such that `longCodeLocalTest ι k₁ k₂ k₃` accepts every
long code with probability `1` and accepts every `ε`-far function with probability at most `η`. -/
theorem exists_longCodeLocalTest_with_soundness {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ k₁ k₂ k₃ : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      (∀ B : (ι → Bool) → Bool, IsLongCode ι B →
        (longCodeLocalTest ι k₁ k₂ k₃).acceptProb B = 1) ∧
      (∀ B : (ι → Bool) → Bool, IsFar (IsLongCode ι) ε B →
        (longCodeLocalTest ι k₁ k₂ k₃).acceptProb B ≤ η) := by
  let ε' := min (ε / 2) (1 / 64)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_lt_ε : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
  have hε'_le_64 : ε' ≤ 1 / 64 := min_le_right _ _
  obtain ⟨k₁, hk₁⟩ := exists_blrTester_with_soundness hε'_pos hη
  obtain ⟨k₂, hk₂⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k₃, hk₃⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (15 / 16 : ℝ) < 1)
  refine ⟨k₁, k₂, k₃, fun ι _ _ ↦ ⟨?_, ?_⟩⟩
  · intro B hB
    obtain ⟨a, rfl⟩ := hB
    have : Nonempty ((Fin k₁ → (ι → Bool) × (ι → Bool)) ×
        ((Fin k₂ → ι → Bool) ×
          (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)))) :=
      ⟨(fun _ ↦ (0, 0), fun _ ↦ 0, fun _ ↦ (0, 0, 0, 0))⟩
    have : Nonempty (Fin k₁ → (ι → Bool) × (ι → Bool)) := ⟨fun _ ↦ (0, 0)⟩
    have : Nonempty (Fin k₂ → ι → Bool) := ⟨fun _ ↦ 0⟩
    have : Nonempty (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) :=
      ⟨fun _ ↦ (0, 0, 0, 0)⟩
    rw [LocalTest.acceptProb_eq_one_iff]
    rintro ⟨r₁, r₂, r₃⟩
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((blrTest ι).repeatAll k₁).acceptProb (longCode a) = 1 :=
        (hk₁ ι).1 (longCode a) ⟨Pi.single a true, longCode_eq_hadamardCode a⟩
      exact (LocalTest.acceptProb_eq_one_iff _).mp h1 r₁
    · have h2 : ((longCodeNonzeroTest ι).repeatAll k₂).acceptProb (longCode a) = 1 := by
        rw [LocalTest.acceptProb_repeatAll, acceptProb_longCodeNonzeroTest_longCode, one_pow]
      exact (LocalTest.acceptProb_eq_one_iff _).mp h2 r₂
    · have h3 : ((longCodeSubcubeLocalTest ι).repeatAll k₃).acceptProb (longCode a) = 1 := by
        rw [LocalTest.acceptProb_repeatAll, acceptProb_longCodeSubcubeLocalTest_longCode, one_pow]
      exact (LocalTest.acceptProb_eq_one_iff _).mp h3 r₃
  · intro B hfar
    have : Nonempty (Fin k₁ → (ι → Bool) × (ι → Bool)) := ⟨fun _ ↦ (0, 0)⟩
    have : Nonempty (Fin k₂ → ι → Bool) := ⟨fun _ ↦ 0⟩
    have : Nonempty (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)) :=
      ⟨fun _ ↦ (0, 0, 0, 0)⟩
    by_cases hlin : IsFar (IsHadamardCode ι) ε' B
    · exact (LocalTest.acceptProb_and_le_left _ B).trans ((hk₁ ι).2 B hlin)
    · rw [isFar_iff] at hlin
      push Not at hlin
      obtain ⟨g, ⟨s, rfl⟩, hgs⟩ := hlin
      by_cases hs0 : s = 0
      · subst hs0
        have h2 : ((longCodeNonzeroTest ι).repeatAll k₂).acceptProb B ≤ η := by
          rw [LocalTest.acceptProb_repeatAll]
          have hstep : (longCodeNonzeroTest ι).acceptProb B ≤ 1 / 2 :=
            (acceptProb_longCodeNonzeroTest_le_of_close_zero hgs.le).trans (by linarith)
          exact (pow_le_pow_left₀ (LocalTest.acceptProb_nonneg _ B) hstep k₂).trans hk₂.le
        exact ((LocalTest.acceptProb_and_le_right _ B).trans
          (LocalTest.acceptProb_and_le_left _ B)).trans h2
      · have hnotLC : ∀ a : ι, hadamardCode s ≠ longCode a := by
          intro a ha
          have hd := hfar (longCode a) ⟨a, rfl⟩
          rw [← ha] at hd
          linarith
        have h3 : ((longCodeSubcubeLocalTest ι).repeatAll k₃).acceptProb B ≤ η := by
          rw [LocalTest.acceptProb_repeatAll]
          have hstep : (longCodeSubcubeLocalTest ι).acceptProb B ≤ 15 / 16 :=
            (acceptProb_longCodeSubcubeLocalTest_le_of_close_linear hs0 hnotLC hgs.le).trans
              (by linarith)
          exact (pow_le_pow_left₀ (LocalTest.acceptProb_nonneg _ B) hstep k₃).trans hk₃.le
        exact ((LocalTest.acceptProb_and_le_right _ B).trans
          (LocalTest.acceptProb_and_le_right _ B)).trans h3

/-- **Long Code / Dictator Testing**: for every `ε > 0`, there exists `q : ℕ` (independent of `ι`)
such that `IsLongCode ι` admits a 1-sided `ε`-tester of depth at most `q`. -/
theorem exists_oneSidedTester_isLongCode {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∃ μ : RandomizedDecisionTree (ι → Bool) Bool,
        μ.depth ≤ q ∧ IsOneSidedTester (IsLongCode ι) ε μ := by
  obtain ⟨k₁, k₂, k₃, hk⟩ :=
    exists_longCodeLocalTest_with_soundness hε (by norm_num : (0 : ℝ) < 1 / 3)
  refine ⟨3 * k₁ + 2 * k₂ + 4 * k₃, fun ι _ _ ↦ ?_⟩
  let T := longCodeLocalTest ι k₁ k₂ k₃
  have : Nonempty ((Fin k₁ → (ι → Bool) × (ι → Bool)) ×
      ((Fin k₂ → ι → Bool) ×
        (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool)))) :=
    ⟨(fun _ ↦ (0, 0), fun _ ↦ 0, fun _ ↦ (0, 0, 0, 0))⟩
  refine ⟨localTestToRandomizedDecisionTree T, ?_, ?_⟩
  · have hd := depth_localTestToRandomizedDecisionTree_le T
    have hcard : FinEnum.card ((Fin k₁ × Fin 3) ⊕ ((Fin k₂ × Fin 2) ⊕ (Fin k₃ × Fin 4))) =
        3 * k₁ + 2 * k₂ + 4 * k₃ := by
      rw [FinEnum.card_eq_fintypeCard, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      ring
    exact hd.trans_eq hcard
  · refine ⟨fun B hB ↦ ?_, fun B hfar ↦ ?_⟩
    · rw [acceptProb_localTestToRandomizedDecisionTree]
      exact (hk ι).1 B hB
    · rw [acceptProb_localTestToRandomizedDecisionTree]
      exact (hk ι).2 B hfar

/-! ### Hard properties of Hadamard codes via decision-tree counting -/

private inductive BoundedTree (ι : Type*) : ℕ → Type _
  | leaf (b : Bool) (d : ℕ) : BoundedTree ι d
  | node {d : ℕ} (i : ι) (t₀ t₁ : BoundedTree ι d) : BoundedTree ι (d + 1)

private def BoundedTree.eval {ι : Type*} : {d : ℕ} → BoundedTree ι d → (ι → Bool) → Bool
  | _, .leaf b _, _ => b
  | _, .node i t₀ t₁, x => cond (x i) (t₁.eval x) (t₀.eval x)

private def BoundedTree.ofDecisionTree {ι : Type*} :
    (t : DecisionTree ι Bool) → {d : ℕ} → t.depth ≤ d → BoundedTree ι d
  | .leaf b, d, _ => .leaf b d
  | .node _ _ _, 0, hd => False.elim (Nat.not_succ_le_zero _ hd)
  | .node i t₀ t₁, d + 1, hd =>
    have h0 : t₀.depth ≤ d := (le_max_left _ _).trans (Nat.le_of_succ_le_succ hd)
    have h1 : t₁.depth ≤ d := (le_max_right _ _).trans (Nat.le_of_succ_le_succ hd)
    .node i (ofDecisionTree t₀ h0) (ofDecisionTree t₁ h1)

private theorem BoundedTree.eval_ofDecisionTree {ι : Type*} (t : DecisionTree ι Bool)
    {d : ℕ} (hd : t.depth ≤ d) (x : ι → Bool) :
    (ofDecisionTree t hd).eval x = t.eval x := by
  induction t generalizing d with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hd)
    | succ d =>
      simp only [ofDecisionTree, eval, DecisionTree.eval_node, ih₀, ih₁]

private def boundedTreeEquivZero (ι : Type*) : BoundedTree ι 0 ≃ Bool where
  toFun
    | .leaf b 0 => b
  invFun b := .leaf b 0
  left_inv t := by cases t; rfl
  right_inv _ := rfl

private def boundedTreeEquivSucc (ι : Type*) (d : ℕ) :
    BoundedTree ι (d + 1) ≃ Bool ⊕ (ι × BoundedTree ι d × BoundedTree ι d) where
  toFun
    | .leaf b _ => .inl b
    | .node i t₀ t₁ => .inr (i, t₀, t₁)
  invFun
    | .inl b => .leaf b (d + 1)
    | .inr (i, t₀, t₁) => .node i t₀ t₁
  left_inv t := by cases t <;> rfl
  right_inv x := by rcases x with b | ⟨i, t₀, t₁⟩ <;> rfl

private noncomputable instance instFintypeBoundedTree (ι : Type*) [Fintype ι] :
    (d : ℕ) → Fintype (BoundedTree ι d)
  | 0 => Fintype.ofEquiv Bool (boundedTreeEquivZero ι).symm
  | d + 1 =>
    let _ := instFintypeBoundedTree ι d
    Fintype.ofEquiv (Bool ⊕ (ι × BoundedTree ι d × BoundedTree ι d))
      (boundedTreeEquivSucc ι d).symm

private theorem card_boundedTree_le {ι : Type*} [Fintype ι] [Nonempty ι] (d : ℕ) :
    2 * Fintype.card ι * Fintype.card (BoundedTree ι d) ≤ (4 * Fintype.card ι) ^ (2 ^ d) := by
  induction d with
  | zero =>
    have hcard : Fintype.card (BoundedTree ι 0) = 2 := by
      rw [Fintype.card_congr (boundedTreeEquivZero ι), Fintype.card_bool]
    rw [hcard]
    ring_nf
    exact le_rfl
  | succ d ih =>
    have hcard : Fintype.card (BoundedTree ι (d + 1)) =
        2 + Fintype.card ι * Fintype.card (BoundedTree ι d) ^ 2 := by
      rw [Fintype.card_congr (boundedTreeEquivSucc ι d), Fintype.card_sum, Fintype.card_bool,
        Fintype.card_prod, Fintype.card_prod, sq]
    rw [hcard]
    set N := Fintype.card ι
    set C := Fintype.card (BoundedTree ι d)
    set B := (4 * N) ^ (2 ^ d)
    have hN : 1 ≤ N := Fintype.card_pos
    have hB_ge : 4 * N ≤ B := by
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      calc 4 * N = (4 * N) ^ 1 := (pow_one _).symm
        _ ≤ (4 * N) ^ (2 ^ d) := Nat.pow_le_pow_right (by omega) hpow
    have hpow2 : (4 * N) ^ (2 ^ (d + 1)) = B ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow2]
    have hsq : 4 * N ^ 2 * C ^ 2 ≤ B ^ 2 := by
      calc 4 * N ^ 2 * C ^ 2 = (2 * N * C) ^ 2 := by ring
        _ ≤ B ^ 2 := Nat.pow_le_pow_left ih 2
    have hB2 : 4 * B ≤ B ^ 2 := by nlinarith
    nlinarith

private theorem sum_two_pow_sub_hammingDist {α : Type*} [Fintype α] [DecidableEq α]
    (b : α → Bool) :
    ∑ u : α → Bool, (2 : ℕ) ^ (Fintype.card α - hammingDist u b) = 3 ^ Fintype.card α := by
  have hterm (u : α → Bool) :
      (2 : ℕ) ^ (Fintype.card α - hammingDist u b) =
        ∏ x : α, if u x = b x then (2 : ℕ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun x ↦ u x = b x)
    have hhd : hammingDist u b = #{x : α | ¬ u x = b x} := rfl
    rw [Finset.card_univ, ← hhd] at hpart
    omega
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun x (c : Bool) ↦ if c = b x then (2 : ℕ) else 1)]
  trans ∏ _x : α, (3 : ℕ)
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool]
    cases b x <;> decide
  · simp

private theorem card_hammingBall_third_cube_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    (b : α → Bool) :
    (#{u : α → Bool | 3 * hammingDist u b ≤ Fintype.card α}) ^ 3 * 4 ^ Fintype.card α ≤
      27 ^ Fintype.card α := by
  set N := Fintype.card α
  set m := N / 3
  set S : Finset (α → Bool) := {u : α → Bool | 3 * hammingDist u b ≤ N}
  have hstep : #S * 2 ^ (N - m) ≤ 3 ^ N := by
    calc #S * 2 ^ (N - m)
        = ∑ _u ∈ S, (2 : ℕ) ^ (N - m) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (2 : ℕ) ^ (N - hammingDist u b) := by
          refine Finset.sum_le_sum fun u hu ↦ Nat.pow_le_pow_right (by omega) ?_
          have hle : 3 * hammingDist u b ≤ N := (Finset.mem_filter.mp hu).2
          omega
      _ ≤ ∑ u : α → Bool, (2 : ℕ) ^ (N - hammingDist u b) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 3 ^ N := sum_two_pow_sub_hammingDist b
  have hcube : (#S * 2 ^ (N - m)) ^ 3 ≤ (3 ^ N) ^ 3 := Nat.pow_le_pow_left hstep 3
  have hexp : 2 * N ≤ 3 * (N - m) := by omega
  have h4 : 4 ^ N ≤ (2 ^ (N - m)) ^ 3 := by
    calc 4 ^ N = (2 ^ 2) ^ N := by norm_num
      _ = 2 ^ (2 * N) := (pow_mul 2 2 N).symm
      _ ≤ 2 ^ (3 * (N - m)) := Nat.pow_le_pow_right (by omega) hexp
      _ = (2 ^ (N - m)) ^ 3 := by rw [← pow_mul, mul_comm]
  calc #S ^ 3 * 4 ^ N
      ≤ #S ^ 3 * (2 ^ (N - m)) ^ 3 := Nat.mul_le_mul_left _ h4
    _ = (#S * 2 ^ (N - m)) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ (3 ^ N) ^ 3 := hcube
    _ = 27 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private theorem fifteen_mul_lt_two_pow_half_aux :
    ∀ m : ℕ, 10 ≤ m → 15 * (2 * m + 3) < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ r hr ihr =>
    rw [pow_succ]
    omega

private theorem fifteen_mul_lt_two_pow_half {n : ℕ} (hn : 20 ≤ n) :
    15 * (n + 2) < 2 ^ (n / 2) := by
  have hm : 10 ≤ n / 2 := by omega
  have h1 := fifteen_mul_lt_two_pow_half_aux (n / 2) hm
  omega

private theorem counting_ineq_hardHadamard {n : ℕ} (hn : 20 ≤ n) :
    ((4 * 2 ^ n) ^ (2 ^ (n / 4))) ^ 3 * 27 ^ (2 ^ n) < 32 ^ (2 ^ n) := by
  set N := 2 ^ n
  set q := n / 4
  have hstep1 : ((4 * 2 ^ n) ^ (2 ^ q)) ^ 3 = 2 ^ (3 * (n + 2) * 2 ^ q) := by
    have h4 : 4 * 2 ^ n = 2 ^ (n + 2) := by
      rw [pow_add]
      ring
    rw [h4, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h15 : 2 * (15 * (n + 2) * 2 ^ q) < N := by
    have h1 := fifteen_mul_lt_two_pow_half hn
    have h2 : n / 2 + q + 1 ≤ n := by omega
    calc 2 * (15 * (n + 2) * 2 ^ q)
        < 2 * (2 ^ (n / 2) * 2 ^ q) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by omega)
      _ = 2 ^ (n / 2 + q + 1) := by rw [pow_succ, pow_add]; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h2
  have hexp_le : 3 * (n + 2) * 2 ^ q < N / 5 := by
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have hge5 : 5 ≤ 15 * (n + 2) * 2 ^ q := by nlinarith
    have h5 : 5 * (3 * (n + 2) * 2 ^ q + 1) ≤ N := by nlinarith
    omega
  have hbase : 2 * 27 ^ 5 < 32 ^ 5 := by decide
  have h2pow : ∀ m : ℕ, 0 < m → 2 ^ m * 27 ^ (5 * m) < 32 ^ (5 * m) := by
    intro m hm
    have hpow : (2 * 27 ^ 5) ^ m < (32 ^ 5) ^ m := Nat.pow_lt_pow_left hbase hm.ne'
    simpa only [mul_pow, ← pow_mul] using hpow
  have hm_pos : 0 < N / 5 := by
    have : 20 ≤ n := hn
    have : 2 ^ 20 ≤ N := Nat.pow_le_pow_right (by omega) this
    omega
  have hmain : 2 ^ (N / 5) * 27 ^ N < 32 ^ N := by
    have hdiv : N = 5 * (N / 5) + N % 5 := (Nat.div_add_mod N 5).symm
    conv_lhs => arg 2; rw [hdiv, pow_add]
    conv_rhs => rw [hdiv, pow_add]
    rw [← mul_assoc]
    have hlt := h2pow (N / 5) hm_pos
    have hrem : 27 ^ (N % 5) ≤ 32 ^ (N % 5) := Nat.pow_le_pow_left (by omega) _
    have hpos : 0 < 27 ^ (N % 5) := by positivity
    exact (Nat.mul_lt_mul_of_pos_right hlt hpos).trans_le (Nat.mul_le_mul_left _ hrem)
  rw [hstep1]
  have hlt2 : 2 ^ (3 * (n + 2) * 2 ^ q) < 2 ^ (N / 5) :=
    Nat.pow_lt_pow_right (by omega) hexp_le
  exact (Nat.mul_lt_mul_of_pos_right hlt2 (by positivity)).trans hmain

private theorem exists_hardHadamardIndicator (n : ℕ) (hn : 20 ≤ n) :
    ∃ u : (Fin n → Bool) → Bool,
      ∀ t : DecisionTree (Fin n → Bool) Bool, t.depth ≤ n / 4 →
        2 ^ n < 3 * hammingDist u (fun x ↦ t.eval (hadamardCode x)) := by
  classical
  set ι := Fin n → Bool
  set N := 2 ^ n
  have hcardι : Fintype.card ι = N := by simp [ι, N]
  let Ball : (ι → Bool) → Finset (ι → Bool) := fun b ↦ {u : ι → Bool | 3 * hammingDist u b ≤ N}
  let Covered : Finset (ι → Bool) :=
    Finset.univ.biUnion fun t : BoundedTree ι (n / 4) ↦
      Ball (fun x ↦ t.eval (hadamardCode x))
  have hcov_lt : #Covered < Fintype.card (ι → Bool) := by
    have hcard_all : Fintype.card (ι → Bool) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, hcardι]
    rw [hcard_all]
    by_contra! hge
    have hball_bound : ∀ b : ι → Bool, #(Ball b) ^ 3 * 4 ^ N ≤ 27 ^ N := by
      intro b
      simpa only [Ball, hcardι] using card_hammingBall_third_cube_mul_le b
    have hT_le : Fintype.card (BoundedTree ι (n / 4)) ≤ (4 * N) ^ (2 ^ (n / 4)) := by
      have h := card_boundedTree_le (ι := ι) (n / 4)
      rw [hcardι] at h
      have hNpos : 0 < 2 * N := Nat.mul_pos (by omega) (by positivity)
      exact (Nat.le_mul_of_pos_left _ hNpos).trans h
    have hball_max : ∃ M : ℕ, M ^ 3 * 4 ^ N ≤ 27 ^ N ∧ ∀ b : ι → Bool, #(Ball b) ≤ M := by
      have hne : (Finset.univ : Finset (ι → Bool)).Nonempty := Finset.univ_nonempty
      obtain ⟨b₀, -, hb₀⟩ := Finset.exists_max_image Finset.univ (fun b ↦ #(Ball b)) hne
      exact ⟨#(Ball b₀), hball_bound b₀, fun b ↦ hb₀ b (Finset.mem_univ b)⟩
    obtain ⟨M, hM_cube, hM_ge⟩ := hball_max
    have hcov_le : #Covered ≤ Fintype.card (BoundedTree ι (n / 4)) * M := by
      calc #Covered
          ≤ ∑ t : BoundedTree ι (n / 4), #(Ball (fun x ↦ t.eval (hadamardCode x))) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t : BoundedTree ι (n / 4), M := Finset.sum_le_sum fun t _ ↦ hM_ge _
        _ = Fintype.card (BoundedTree ι (n / 4)) * M := by
            simp [Finset.sum_const, smul_eq_mul]
    have hcube_ge : 32 ^ N ≤ #Covered ^ 3 * 4 ^ N := by
      have h32 : 32 ^ N = (2 ^ N) ^ 3 * 4 ^ N := by
        calc 32 ^ N = (2 ^ 3 * 4) ^ N := by norm_num
          _ = (2 ^ 3) ^ N * 4 ^ N := mul_pow _ _ _
          _ = (2 ^ N) ^ 3 * 4 ^ N := by rw [← pow_mul, mul_comm 3 N, pow_mul]
      rw [h32]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hge 3)
    have hcube_le : #Covered ^ 3 * 4 ^ N ≤ ((4 * N) ^ (2 ^ (n / 4))) ^ 3 * 27 ^ N := by
      calc #Covered ^ 3 * 4 ^ N
          ≤ (Fintype.card (BoundedTree ι (n / 4)) * M) ^ 3 * 4 ^ N :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcov_le 3)
        _ = Fintype.card (BoundedTree ι (n / 4)) ^ 3 * (M ^ 3 * 4 ^ N) := by
            rw [mul_pow, mul_assoc]
        _ ≤ ((4 * N) ^ (2 ^ (n / 4))) ^ 3 * 27 ^ N :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hT_le 3) hM_cube
    have hlt : ((4 * N) ^ (2 ^ (n / 4))) ^ 3 * 27 ^ N < 32 ^ N := counting_ineq_hardHadamard hn
    omega
  have hne_sdiff : (Finset.univ \ Covered).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (ι → Bool)) ⊆ Covered :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨u, hu⟩ := hne_sdiff
  have hu_not : u ∉ Covered := (Finset.mem_sdiff.mp hu).2
  refine ⟨u, fun t hd ↦ ?_⟩
  by_contra! hle
  apply hu_not
  rw [Finset.mem_biUnion]
  refine ⟨BoundedTree.ofDecisionTree t hd, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : (fun x ↦ (BoundedTree.ofDecisionTree t hd).eval (hadamardCode x)) =
      (fun x ↦ t.eval (hadamardCode x)) := by
    funext x
    exact BoundedTree.eval_ofDecisionTree t hd (hadamardCode x)
  rwa [heq]

/-- Chosen non-testable Boolean indicator function `u_n : (Fin n → Bool) → Bool`: for `n ≥ 20`,
every decision tree of depth at most `n / 4` disagrees with `u_n` on strictly more than `1/3` of
all Hadamard codewords; for `n < 20`, defaults to `fun _ ↦ false`. -/
noncomputable def hardHadamardIndicator (n : ℕ) : (Fin n → Bool) → Bool :=
  if hn : 20 ≤ n then (exists_hardHadamardIndicator n hn).choose else fun _ ↦ false

theorem hardHadamardIndicator_spec {n : ℕ} (hn : 20 ≤ n)
    (t : DecisionTree (Fin n → Bool) Bool) (hd : t.depth ≤ n / 4) :
    2 ^ n < 3 * hammingDist (hardHadamardIndicator n) (fun x ↦ t.eval (hadamardCode x)) := by
  unfold hardHadamardIndicator
  simp only [hn, ↓reduceDIte]
  exact (exists_hardHadamardIndicator n hn).choose_spec t hd

/-- The hard property of Hadamard codes on `(Fin n → Bool) → Bool`: the set of Hadamard codewords
`hadamardCode x` for which `hardHadamardIndicator n x = true`. -/
@[expose] def hardHadamardProperty (n : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ x : Fin n → Bool, hardHadamardIndicator n x = true ∧ f = hadamardCode x

@[simp]
theorem hardHadamardProperty_hadamardCode_iff {n : ℕ} (x : Fin n → Bool) :
    hardHadamardProperty n (hadamardCode x) ↔ hardHadamardIndicator n x = true := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : x = y := by
      by_contra hne
      have h2 := two_mul_hammingDist_hadamardCode hne
      rw [hxy, hammingDist_self, mul_zero] at h2
      have hpos : 0 < 2 ^ Fintype.card (Fin n) := by positivity
      omega
    rwa [heq]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem hardHadamardProperty_subset_isHadamardCode (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : hardHadamardProperty n f) : IsHadamardCode (Fin n) f := by
  rcases hf with ⟨x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- Any Hadamard codeword outside `hardHadamardProperty n` is `1/3`-far (in fact `1/2`-far) from
`hardHadamardProperty n`. -/
theorem isFar_hardHadamardProperty_of_indicator_false {n : ℕ} {x : Fin n → Bool}
    (hx : hardHadamardIndicator n x = false) :
    IsFar (hardHadamardProperty n) (1 / 3) (hadamardCode x) := by
  rintro g ⟨y, hy, rfl⟩
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    exact Bool.false_ne_true hy
  rw [relHammingDist_fun_eq, Fintype.card_fin]
  have h2 := two_mul_hammingDist_hadamardCode hxy
  rw [Fintype.card_fin] at h2
  have h2r : (2 : ℝ) * (hammingDist (hadamardCode x) (hadamardCode y) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast h2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos]
  linarith

/-- For every `n ≥ 20`, no randomized decision tree of depth at most `n / 4` can `1/3`-test
`hardHadamardProperty n`. -/
theorem not_isTester_hardHadamardProperty {n : ℕ} (hn : 20 ≤ n)
    (μ : RandomizedDecisionTree (Fin n → Bool) Bool) (hd : μ.depth ≤ n / 4) :
    ¬ IsTester (hardHadamardProperty n) (1 / 3) μ := by
  intro hT
  have hbound : ∀ x : Fin n → Bool,
      (if hardHadamardIndicator n x = true then 1 - acceptProb μ (hadamardCode x)
        else acceptProb μ (hadamardCode x)) ≤ 1 / 3 := by
    intro x
    cases hx : hardHadamardIndicator n x with
    | true =>
      simp only [↓reduceIte]
      have hc := hT.complete (hadamardCode x) ⟨x, hx, rfl⟩
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hT.sound (hadamardCode x) (isFar_hardHadamardProperty_of_indicator_false hx)
  obtain ⟨t, ht_supp, ht_err⟩ :=
    exists_tree_expect_error_le μ hadamardCode (hardHadamardIndicator n) hbound
  have ht_depth : t.depth ≤ n / 4 := (RandomizedDecisionTree.depth_le_depth ht_supp).trans hd
  have hstrict := hardHadamardIndicator_spec hn t ht_depth
  have hexp_eq : (𝔼 x : Fin n → Bool,
      if t.eval (hadamardCode x) = hardHadamardIndicator n x then (0 : ℝ) else 1) =
      (hammingDist (hardHadamardIndicator n) (fun x ↦ t.eval (hadamardCode x)) : ℝ) /
        (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    unfold hammingDist
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : hardHadamardIndicator n x = t.eval (hadamardCode x)
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hexp_eq] at ht_err
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)] at ht_err
  have hstrict_r : ((2 : ℝ) ^ n) <
      3 * (hammingDist (hardHadamardIndicator n) (fun x ↦ t.eval (hadamardCode x)) : ℝ) := by
    exact_mod_cast hstrict
  linarith

/-- **Existence of an untestable property of Hadamard codes**: there exists a property `U` of
Hadamard codes such that for every constant query bound `q`, for all sufficiently large `n`, no
`q`-query `1/3`-tester exists for `U n`. -/
theorem exists_untestable_hadamardProperty :
    ∃ U : ∀ n : ℕ, ((Fin n → Bool) → Bool) → Prop,
      (∀ n f, U n f → IsHadamardCode (Fin n) f) ∧
      (∀ q : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ μ : RandomizedDecisionTree (Fin n → Bool) Bool,
          μ.depth ≤ q → ¬ IsTester (U n) (1 / 3) μ) := by
  refine ⟨hardHadamardProperty, hardHadamardProperty_subset_isHadamardCode, fun q ↦ ?_⟩
  refine ⟨max 20 (4 * q), fun n hn μ hd ↦ ?_⟩
  have hn20 : 20 ≤ n := (le_max_left _ _).trans hn
  have hq : q ≤ n / 4 := by
    have h4q : 4 * q ≤ n := (le_max_right _ _).trans hn
    omega
  exact not_isTester_hardHadamardProperty hn20 μ (hd.trans hq)

end CslibFrontier.PropertyTesting.Tolerant
