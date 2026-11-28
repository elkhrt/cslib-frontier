module

public import CslibFrontier.Computability.PropertyTesting.Tolerant.CodeTesting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

import CslibFrontier.Computability.PCP.AssignmentTester
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation Between One-Sided Intolerant and Tolerant Property Testing

Constructs a Boolean property family that is one-sided constant-query testable for every proximity
parameter `ε > 0`, yet admits no constant-query tolerant `(1/4, δ)`-tester for any `0 < δ < 1/4`.

At parameter `n`, inputs have length `(2^n + 1) * 2^(2^n)` and consist of a single long-code table
together with `2^(2^n)` copies of a Hadamard codeword satisfying an untestable property of
Hadamard codes. One-sided intolerant testability follows by combining copy consistency, Hadamard
testing, long-code testing, cross-consistency via self-correction, and direct membership queries
through the long code. Conversely, any tolerant `(1/4, δ)`-tester ignores the negligible long-code
block and reduces to an intolerant `1/3`-tester for the underlying hard Hadamard property.

## Main definitions

* `CslibFrontier.PropertyTesting.Tolerant.lcCopies`,
  `CslibFrontier.PropertyTesting.Tolerant.lcSize`,
  `CslibFrontier.PropertyTesting.Tolerant.LcInputIdx`,
  `CslibFrontier.PropertyTesting.Tolerant.lcPropertyOn`,
  `CslibFrontier.PropertyTesting.Tolerant.lcProperty`.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.lcPropertyOn_nonempty`: non-vacuity.
* `CslibFrontier.PropertyTesting.Tolerant.isOneSidedTestable_lcProperty`: one-sided constant-query
  testability.
* `CslibFrontier.PropertyTesting.Tolerant.not_tolerantTester_lcProperty`: no constant-query
  `(1/4, δ)`-tolerant tester exists for any `δ > 0`.
* `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTestable_not_tolerantlyTestable`:
  existence of a one-sided testable Boolean property that is not tolerantly testable.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Cslib.BitString Cslib.PCP Cslib.PCP.HadamardTester Finset
open scoped BigOperators

/-! ### Long-Code Assisted Property Layout -/

/-- Number of copies `l = 2^(2^n)` of the Hadamard table in the long-code assisted property. -/
def lcCopies (n : ℕ) : ℕ :=
  2 ^ (2 ^ n)

/-- Total input length `(2^n + 1) * 2^(2^n)` for parameter `n`. -/
def lcSize (n : ℕ) : ℕ :=
  (2 ^ n + 1) * lcCopies n

/-- Index type for long-code assisted inputs: `inl f` addresses the long-code table `L(f)`
and `inr (i, y)` addresses the `i`-th Hadamard copy `h_i(y)`. -/
abbrev LcInputIdx (n : ℕ) : Type :=
  ((Fin n → Bool) → Bool) ⊕ (Fin (lcCopies n) × (Fin n → Bool))

theorem card_lcInputIdx (n : ℕ) : Fintype.card (LcInputIdx n) = lcSize n := by
  change Fintype.card (((Fin n → Bool) → Bool) ⊕ (Fin (lcCopies n) × (Fin n → Bool))) =
    lcSize n
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  unfold lcSize lcCopies
  ring

theorem lcSize_strictMono : StrictMono lcSize := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  unfold lcSize lcCopies
  have h1 : 2 ^ n + 1 < 2 ^ (n + 1) + 1 := by
    rw [pow_succ]
    have : 0 < 2 ^ n := by positivity
    omega
  have h2 : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ (n + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
  have hpos : 0 < 2 ^ (2 ^ n) := by positivity
  exact (Nat.mul_lt_mul_of_pos_right h1 hpos).trans_le (Nat.mul_le_mul_left _ h2)

/-- Canonical bijection between `Fin (lcSize n)` and `LcInputIdx n`. -/
noncomputable def lcEquiv (n : ℕ) : Fin (lcSize n) ≃ LcInputIdx n :=
  (Fintype.equivFinOfCardEq (card_lcInputIdx n)).symm

/-- Long-code assisted property on structured inputs `LcInputIdx n → Bool`:
all `h₁, ..., h_l` equal `hadamardCode a` for some `a` satisfying `hardHadamardIndicator n a`,
and `L` equals `longCode a`. -/
def lcPropertyOn (n : ℕ) (x : LcInputIdx n → Bool) : Prop :=
  ∃ a : Fin n → Bool,
    hardHadamardIndicator n a = true ∧
    (∀ f : (Fin n → Bool) → Bool, x (.inl f) = longCode a f) ∧
    (∀ (i : Fin (lcCopies n)) (y : Fin n → Bool), x (.inr (i, y)) = hadamardCode a y)

/-- Long-code assisted property extended to all input lengths `m : ℕ` (`Fin m → Bool`). -/
def lcProperty (m : ℕ) (z : Fin m → Bool) : Prop :=
  ∃ (n : ℕ) (hm : m = lcSize n),
    lcPropertyOn n (fun idx ↦ z (Fin.cast hm.symm ((lcEquiv n).symm idx)))

/-- Explicit non-vacuity of `lcPropertyOn n` for all `n ≥ 20`: `hardHadamardIndicator n` cannot
be identically `false` (otherwise the 0-query leaf `false` would compute it with 0 error). -/
theorem lcPropertyOn_nonempty {n : ℕ} (hn : 20 ≤ n) :
    ∃ x : LcInputIdx n → Bool, lcPropertyOn n x := by
  have hex : ∃ a : Fin n → Bool, hardHadamardIndicator n a = true := by
    by_contra! hall
    have hfalse : hardHadamardIndicator n = fun _ ↦ false :=
      funext fun a ↦ Bool.eq_false_iff.mpr (hall a)
    have hstrict := hardHadamardIndicator_spec hn (.leaf false) (by simp)
    rw [hfalse] at hstrict
    simp [DecisionTree.eval_leaf] at hstrict
  obtain ⟨a, ha⟩ := hex
  refine ⟨Sum.elim (longCode a) (fun p ↦ hadamardCode a p.2), a, ha, ?_, ?_⟩
  · intro f; rfl
  · intro i y; rfl

/-! ### Component Local Tests for the five-component test -/

private def lcIdxZero (n : ℕ) : Fin (lcCopies n) :=
  ⟨0, by unfold lcCopies; positivity⟩

/-- Step 1 of the five-component test: sample `(i, y)` uniformly and check `h₁(y) = h_i(y)`. -/
private def lcCopyTest (n : ℕ) :
    LocalTest (LcInputIdx n) (Fin (lcCopies n) × (Fin n → Bool)) (Fin 2) Bool where
  query ω := ![.inr (lcIdxZero n, ω.2), .inr (ω.1, ω.2)]
  Accepts _ a := a 0 = a 1

private instance instDecidableLcCopyTest (n : ℕ)
    (ω : Fin (lcCopies n) × (Fin n → Bool)) (a : Fin 2 → Bool) :
    Decidable ((lcCopyTest n).Accepts ω a) :=
  inferInstanceAs (Decidable (a 0 = a 1))

/-- Step 4 of the tester: sample `(y, f)` uniformly and check `h₁(y) = L(f) ^^ L(f + χ_y)`. -/
private def lcCrossTest (n : ℕ) :
    LocalTest (LcInputIdx n) ((Fin n → Bool) × ((Fin n → Bool) → Bool)) (Fin 3) Bool where
  query ω := ![.inr (lcIdxZero n, ω.1), .inl ω.2, .inl (ω.2 + hadamardCode ω.1)]
  Accepts _ a := a 0 = (a 1 ^^ a 2)

private instance instDecidableLcCrossTest (n : ℕ)
    (ω : (Fin n → Bool) × ((Fin n → Bool) → Bool)) (a : Fin 3 → Bool) :
    Decidable ((lcCrossTest n).Accepts ω a) :=
  inferInstanceAs (Decidable (a 0 = (a 1 ^^ a 2)))

/-- Step 5 of the tester: sample `f` uniformly and check `L(f) ^^ L(f + u) = true`. -/
private noncomputable def lcPropTest (n : ℕ) :
    LocalTest (LcInputIdx n) ((Fin n → Bool) → Bool) (Fin 2) Bool where
  query f := ![.inl f, .inl (f + hardHadamardIndicator n)]
  Accepts _ a := (a 0 ^^ a 1) = true

private instance instDecidableLcPropTest (n : ℕ)
    (f : (Fin n → Bool) → Bool) (a : Fin 2 → Bool) :
    Decidable ((lcPropTest n).Accepts f a) :=
  inferInstanceAs (Decidable ((a 0 ^^ a 1) = true))

private theorem one_sub_acceptProb_lcCopyTest (n : ℕ) (x : LcInputIdx n → Bool) :
    1 - (lcCopyTest n).acceptProb x =
      (∑ i : Fin (lcCopies n),
        (hammingDist (fun y ↦ x (.inr (i, y))) (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ)) /
        ((lcCopies n : ℝ) * (2 : ℝ) ^ n) := by
  have : Nonempty (Fin (lcCopies n) × (Fin n → Bool)) := ⟨(lcIdxZero n, 0)⟩
  rw [LocalTest.one_sub_acceptProb]
  have hcard : (Fintype.card (Fin (lcCopies n) × (Fin n → Bool)) : ℝ) =
      (lcCopies n : ℝ) * (2 : ℝ) ^ n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hcard]
  congr 1
  have hsum_nat : #{ω : Fin (lcCopies n) × (Fin n → Bool) | ¬ (lcCopyTest n).Passes x ω} =
      ∑ i : Fin (lcCopies n),
        hammingDist (fun y ↦ x (.inr (i, y))) (fun y ↦ x (.inr (lcIdxZero n, y))) := by
    have h1 : #{ω : Fin (lcCopies n) × (Fin n → Bool) | ¬ (lcCopyTest n).Passes x ω} =
        ∑ ω : Fin (lcCopies n) × (Fin n → Bool),
          if ¬ (lcCopyTest n).Passes x ω then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold hammingDist
    rw [← Nat.cast_id (n := #{i_1 : Fin n → Bool | _}), ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [LocalTest.Passes, lcCopyTest, Matrix.cons_val]
    by_cases h : x (.inr (i, y)) = x (.inr (lcIdxZero n, y))
    · simp [h]
    · simp [h, Ne.symm h]
  have hsum_r : ((#{ω : Fin (lcCopies n) × (Fin n → Bool) |
      ¬ (lcCopyTest n).Passes x ω} : ℕ) : ℝ) =
      ∑ i : Fin (lcCopies n),
        (hammingDist (fun y ↦ x (.inr (i, y))) (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ) := by
    rw [hsum_nat, Nat.cast_sum]
  convert hsum_r using 2
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem acceptProb_lcCrossTest_le {n : ℕ} {x : LcInputIdx n → Bool}
    {b c : Fin n → Bool} {ε₁ ε₂ : ℝ} (hbc : b ≠ c)
    (hb : relHammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) ≤ ε₁)
    (hc : relHammingDist (fun f ↦ x (.inl f)) (longCode c) ≤ ε₂) :
    (lcCrossTest n).acceptProb x ≤ 1 / 2 + ε₁ + 2 * ε₂ := by
  let h₀ : (Fin n → Bool) → Bool := fun y ↦ x (.inr (lcIdxZero n, y))
  let L : ((Fin n → Bool) → Bool) → Bool := fun f ↦ x (.inl f)
  have h1 : (𝔼 y : Fin n → Bool, if h₀ y ≠ hadamardCode b y then (1 : ℝ) else 0) ≤ ε₁ := by
    have heq : (𝔼 y : Fin n → Bool, if h₀ y ≠ hadamardCode b y then (1 : ℝ) else 0) =
        relHammingDist h₀ (hadamardCode b) := by
      rw [Fintype.expect_eq_sum_div_card, relHammingDist_eq_div]
      congr 1
      unfold hammingDist
      rw [Finset.sum_boole]
    linarith
  have h2 : (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) ≤ ε₂ := by
    have heq : (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) =
        relHammingDist L (longCode c) := by
      rw [Fintype.expect_eq_sum_div_card, relHammingDist_eq_div]
      congr 1
      unfold hammingDist
      rw [Finset.sum_boole]
    linarith
  have h2shift (y : Fin n → Bool) :
      (𝔼 f : (Fin n → Bool) → Bool,
        if L (f + hadamardCode y) ≠ longCode c (f + hadamardCode y) then (1 : ℝ) else 0) ≤ ε₂ := by
    have heq : (𝔼 f : (Fin n → Bool) → Bool,
        if L (f + hadamardCode y) ≠ longCode c (f + hadamardCode y) then (1 : ℝ) else 0) =
        𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight (hadamardCode y)) _ _ fun _ ↦ rfl
    linarith
  have hhalf : (𝔼 y : Fin n → Bool, if hadamardCode b y = hadamardCode c y then (1 : ℝ) else 0) =
      1 / 2 := by
    have hhd := two_mul_hammingDist_hadamardCode hbc
    rw [Fintype.card_fin] at hhd
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun y ↦ hadamardCode b y = hadamardCode c y)
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hhd' : hammingDist (hadamardCode b) (hadamardCode c) =
        #{y : Fin n → Bool | ¬ hadamardCode b y = hadamardCode c y} := rfl
    rw [Finset.card_univ, hcard, ← hhd'] at hpart
    have heq_card : 2 * #{y : Fin n → Bool | hadamardCode b y = hadamardCode c y} = 2 ^ n := by
      omega
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_eq_iff hpos.ne']
    have heq_r : (2 : ℝ) * (#{y : Fin n → Bool | hadamardCode b y = hadamardCode c y} : ℝ) =
        (2 : ℝ) ^ n := by exact_mod_cast heq_card
    linarith
  have hprob : (lcCrossTest n).acceptProb x =
      𝔼 y : Fin n → Bool, 𝔼 f : (Fin n → Bool) → Bool,
        if h₀ y = (L f ^^ L (f + hadamardCode y)) then (1 : ℝ) else 0 := by
    simp only [LocalTest.acceptProb, Fintype.expect_prod_type, LocalTest.Passes, lcCrossTest,
      Matrix.cons_val, h₀, L]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_congr rfl fun _ _ ↦ by congr
  rw [hprob]
  calc 𝔼 y : Fin n → Bool, 𝔼 f : (Fin n → Bool) → Bool,
          (if h₀ y = (L f ^^ L (f + hadamardCode y)) then (1 : ℝ) else 0)
      ≤ 𝔼 y : Fin n → Bool, 𝔼 f : (Fin n → Bool) → Bool,
          ((if hadamardCode b y = hadamardCode c y then (1 : ℝ) else 0) +
            (if h₀ y ≠ hadamardCode b y then (1 : ℝ) else 0) +
            (if L f ≠ longCode c f then (1 : ℝ) else 0) +
            (if L (f + hadamardCode y) ≠ longCode c (f + hadamardCode y) then (1 : ℝ) else 0)) := by
        gcongr with y _ f _
        have hlc : (longCode c f ^^ longCode c (f + hadamardCode y)) = hadamardCode c y := by
          simp only [longCode_apply, Pi.add_apply, Bool.add_eq_xor]
          rw [hadamardCode_comm]
          cases f c <;> cases hadamardCode c y <;> rfl
        by_cases hA : h₀ y = hadamardCode b y
        · by_cases hB : L f = longCode c f
          · by_cases hC : L (f + hadamardCode y) = longCode c (f + hadamardCode y)
            · simp only [hA, hB, hC, hlc, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
              exact le_rfl
            · simp only [hC, ne_eq, not_false_eq_true, ↓reduceIte]
              split_ifs <;> linarith
          · simp only [hB, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> linarith
        · simp only [hA, ne_eq, not_false_eq_true, ↓reduceIte]
          split_ifs <;> linarith
    _ = (𝔼 y : Fin n → Bool, if hadamardCode b y = hadamardCode c y then (1 : ℝ) else 0) +
          (𝔼 y : Fin n → Bool, if h₀ y ≠ hadamardCode b y then (1 : ℝ) else 0) +
          (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) +
          (𝔼 y : Fin n → Bool, 𝔼 f : (Fin n → Bool) → Bool,
            if L (f + hadamardCode y) ≠ longCode c (f + hadamardCode y) then (1 : ℝ) else 0) := by
        simp only [Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ 1 / 2 + ε₁ + 2 * ε₂ := by
        have hpart4 : (𝔼 y : Fin n → Bool, 𝔼 f : (Fin n → Bool) → Bool,
            if L (f + hadamardCode y) ≠ longCode c (f + hadamardCode y) then (1 : ℝ) else 0) ≤
            ε₂ := by
          calc _ ≤ 𝔼 _y : Fin n → Bool, ε₂ := Finset.expect_le_expect fun y _ ↦ h2shift y
            _ = ε₂ := Fintype.expect_const ε₂
        linarith

private theorem acceptProb_lcPropTest_le {n : ℕ} {x : LcInputIdx n → Bool}
    {c : Fin n → Bool} {ε₂ : ℝ} (huc : hardHadamardIndicator n c = false)
    (hc : relHammingDist (fun f ↦ x (.inl f)) (longCode c) ≤ ε₂) :
    (lcPropTest n).acceptProb x ≤ 2 * ε₂ := by
  let L : ((Fin n → Bool) → Bool) → Bool := fun f ↦ x (.inl f)
  have h2 : (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) ≤ ε₂ := by
    have heq : (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) =
        relHammingDist L (longCode c) := by
      rw [Fintype.expect_eq_sum_div_card, relHammingDist_eq_div]
      congr 1
      unfold hammingDist
      rw [Finset.sum_boole]
    linarith
  have h2shift : (𝔼 f : (Fin n → Bool) → Bool,
      if L (f + hardHadamardIndicator n) ≠ longCode c (f + hardHadamardIndicator n) then (1 : ℝ)
      else 0) ≤ ε₂ := by
    have heq : (𝔼 f : (Fin n → Bool) → Bool,
        if L (f + hardHadamardIndicator n) ≠ longCode c (f + hardHadamardIndicator n) then (1 : ℝ)
        else 0) =
        𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight (hardHadamardIndicator n)) _ _ fun _ ↦ rfl
    linarith
  have hprob : (lcPropTest n).acceptProb x =
      𝔼 f : (Fin n → Bool) → Bool,
        if (L f ^^ L (f + hardHadamardIndicator n)) = true then (1 : ℝ) else 0 := by
    simp only [LocalTest.acceptProb, LocalTest.Passes, lcPropTest, Matrix.cons_val, L]
    exact Finset.expect_congr rfl fun _ _ ↦ by congr
  rw [hprob]
  calc 𝔼 f : (Fin n → Bool) → Bool,
          (if (L f ^^ L (f + hardHadamardIndicator n)) = true then (1 : ℝ) else 0)
      ≤ 𝔼 f : (Fin n → Bool) → Bool,
          ((if L f ≠ longCode c f then (1 : ℝ) else 0) +
            (if L (f + hardHadamardIndicator n) ≠ longCode c (f + hardHadamardIndicator n)
              then (1 : ℝ) else 0)) := by
        gcongr with f _
        have hlc : (longCode c f ^^ longCode c (f + hardHadamardIndicator n)) = false := by
          simp only [longCode_apply, Pi.add_apply, Bool.add_eq_xor, huc]
          cases f c <;> rfl
        by_cases hA : L f = longCode c f
        · by_cases hB : L (f + hardHadamardIndicator n) = longCode c (f + hardHadamardIndicator n)
          · rw [hA, hB, hlc]
            norm_num
          · simp only [hB, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> linarith
        · simp only [hA, ne_eq, not_false_eq_true, ↓reduceIte]
          split_ifs <;> linarith
    _ = (𝔼 f : (Fin n → Bool) → Bool, if L f ≠ longCode c f then (1 : ℝ) else 0) +
          (𝔼 f : (Fin n → Bool) → Bool,
            if L (f + hardHadamardIndicator n) ≠ longCode c (f + hardHadamardIndicator n)
              then (1 : ℝ) else 0) :=
        Finset.expect_add_distrib ..
    _ ≤ 2 * ε₂ := by linarith

/-! ### One-Sided Constant-Query Testability -/

private abbrev instFintypeLongCodeRand (ι : Type*) [Fintype ι] [DecidableEq ι] (k₁ k₂ k₃ : ℕ) :
    Fintype ((Fin k₁ → (ι → Bool) × (ι → Bool)) × (Fin k₂ → ι → Bool) ×
      (Fin k₃ → (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool))) :=
  inferInstance

private theorem exists_rdt_of_and5 {ι R₁ R₂ R₃ R₄ R₅ Q₁ Q₂ Q₃ Q₄ Q₅ : Type*}
    [Fintype R₁] [Fintype R₂] [Fintype R₃] [Fintype R₄] [Fintype R₅]
    [Nonempty R₁] [Nonempty R₂] [Nonempty R₃] [Nonempty R₄] [Nonempty R₅]
    [FinEnum Q₁] [FinEnum Q₂] [FinEnum Q₃] [FinEnum Q₄] [FinEnum Q₅]
    (T₁ : LocalTest ι R₁ Q₁ Bool) (T₂ : LocalTest ι R₂ Q₂ Bool)
    (T₃ : LocalTest ι R₃ Q₃ Bool) (T₄ : LocalTest ι R₄ Q₄ Bool)
    (T₅ : LocalTest ι R₅ Q₅ Bool) :
    ∃ μ : RandomizedDecisionTree ι Bool,
      μ.depth ≤ FinEnum.card Q₁ + FinEnum.card Q₂ + FinEnum.card Q₃ +
        FinEnum.card Q₄ + FinEnum.card Q₅ ∧
      (∀ x, T₁.acceptProb x = 1 → T₂.acceptProb x = 1 → T₃.acceptProb x = 1 →
        T₄.acceptProb x = 1 → T₅.acceptProb x = 1 → acceptProb μ x = 1) ∧
      (∀ x, acceptProb μ x ≤ T₁.acceptProb x ∧ acceptProb μ x ≤ T₂.acceptProb x ∧
        acceptProb μ x ≤ T₃.acceptProb x ∧ acceptProb μ x ≤ T₄.acceptProb x ∧
        acceptProb μ x ≤ T₅.acceptProb x) := by
  classical
  let T := T₁.and (T₂.and (T₃.and (T₄.and T₅)))
  refine ⟨localTestToRandomizedDecisionTree T, ?_, ?_, ?_⟩
  · have hd := depth_localTestToRandomizedDecisionTree_le T
    refine hd.trans_eq ?_
    simp only [FinEnum.card_eq_fintypeCard, Fintype.card_sum]
    ring
  · intro x h1 h2 h3 h4 h5
    rw [acceptProb_localTestToRandomizedDecisionTree, LocalTest.acceptProb_eq_one_iff]
    rw [LocalTest.acceptProb_eq_one_iff] at h1 h2 h3 h4 h5
    rintro ⟨r₁, r₂, r₃, r₄, r₅⟩
    exact ⟨h1 r₁, h2 r₂, h3 r₃, h4 r₄, h5 r₅⟩
  · intro x
    rw [acceptProb_localTestToRandomizedDecisionTree]
    have h1 : T.acceptProb x ≤ T₁.acceptProb x := LocalTest.acceptProb_and_le_left _ x
    have hr1 : T.acceptProb x ≤ (T₂.and (T₃.and (T₄.and T₅))).acceptProb x :=
      LocalTest.acceptProb_and_le_right _ x
    have h2 : T.acceptProb x ≤ T₂.acceptProb x :=
      hr1.trans (LocalTest.acceptProb_and_le_left _ x)
    have hr2 : T.acceptProb x ≤ (T₃.and (T₄.and T₅)).acceptProb x :=
      hr1.trans (LocalTest.acceptProb_and_le_right _ x)
    have h3 : T.acceptProb x ≤ T₃.acceptProb x :=
      hr2.trans (LocalTest.acceptProb_and_le_left _ x)
    have hr3 : T.acceptProb x ≤ (T₄.and T₅).acceptProb x :=
      hr2.trans (LocalTest.acceptProb_and_le_right _ x)
    have h4 : T.acceptProb x ≤ T₄.acceptProb x :=
      hr3.trans (LocalTest.acceptProb_and_le_left _ x)
    have h5 : T.acceptProb x ≤ T₅.acceptProb x :=
      hr3.trans (LocalTest.acceptProb_and_le_right _ x)
    exact ⟨h1, h2, h3, h4, h5⟩

/-- for every `ε > 0`, there is a constant `q`
(independent of `n`) such that `lcPropertyOn n` admits a 1-sided `ε`-tester of depth at most
`q`. -/
theorem exists_oneSidedTester_lcPropertyOn {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ n : ℕ,
      ∃ μ : RandomizedDecisionTree (LcInputIdx n) Bool,
        μ.depth ≤ q ∧ IsOneSidedTester (lcPropertyOn n) ε μ := by
  let ε' := min (ε / 2) (1 / 16)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le_half_ε : ε' ≤ ε / 2 := min_le_left _ _
  have hε'_le_16 : ε' ≤ 1 / 16 := min_le_right _ _
  have hhalf_pos : 0 < ε' / 2 := by linarith
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
    (by linarith : 1 - ε' / 2 < 1)
  obtain ⟨k₂, hk₂⟩ := exists_blrTester_with_soundness hhalf_pos (by norm_num : (0 : ℝ) < 1 / 20)
  obtain ⟨k₃a, k₃b, k₃c, hk₃⟩ :=
    exists_longCodeLocalTest_with_soundness hε'_pos (by norm_num : (0 : ℝ) < 1 / 20)
  obtain ⟨k₄, hk₄⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (7 / 8 : ℝ) < 1)
  obtain ⟨k₅, hk₅⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨2 * k₁ + 3 * k₂ + (3 * k₃a + 2 * k₃b + 4 * k₃c) + 3 * k₄ + 2 * k₅, fun n ↦ ?_⟩
  let T₁ := (lcCopyTest n).repeatAll k₁
  let T₂ := ((blrTest (Fin n)).repeatAll k₂).map
    (fun y ↦ (Sum.inr (lcIdxZero n, y) : LcInputIdx n))
  let T₃ := (longCodeLocalTest (Fin n → Bool) k₃a k₃b k₃c).map
    (Sum.inl : ((Fin n → Bool) → Bool) → LcInputIdx n)
  let T₄ := (lcCrossTest n).repeatAll k₄
  let T₅ := (lcPropTest n).repeatAll k₅
  have : Nonempty (Fin (lcCopies n)) := ⟨lcIdxZero n⟩
  have : Nonempty (Fin k₁ → Fin (lcCopies n) × (Fin n → Bool)) :=
    ⟨fun _ ↦ (lcIdxZero n, 0)⟩
  have : Nonempty (Fin k₂ → (Fin n → Bool) × (Fin n → Bool)) := ⟨fun _ ↦ (0, 0)⟩
  have : Nonempty ((Fin k₃a → ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)) ×
      ((Fin k₃b → (Fin n → Bool) → Bool) ×
        (Fin k₃c → ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) ×
          ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)))) :=
    ⟨(fun _ ↦ (0, 0), fun _ ↦ 0, fun _ ↦ (0, 0, 0, 0))⟩
  have : Nonempty (Fin k₄ → (Fin n → Bool) × ((Fin n → Bool) → Bool)) := ⟨fun _ ↦ (0, 0)⟩
  have : Nonempty (Fin k₅ → (Fin n → Bool) → Bool) := ⟨fun _ ↦ 0⟩
  let _ : Fintype ((Fin k₃a → ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)) ×
      (Fin k₃b → (Fin n → Bool) → Bool) ×
        (Fin k₃c → ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) ×
          ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool))) :=
    instFintypeLongCodeRand (Fin n → Bool) k₃a k₃b k₃c
  obtain ⟨μ, hdepth, hcomp, hsound⟩ := exists_rdt_of_and5 T₁ T₂ T₃ T₄ T₅
  refine ⟨μ, ?_, ?_⟩
  · refine hdepth.trans_eq ?_
    simp only [FinEnum.card_eq_fintypeCard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  · refine ⟨fun x hx ↦ ?_, fun x hfar ↦ ?_⟩
    · obtain ⟨a, ha, hL, hH⟩ := hx
      refine hcomp x ?_ ?_ ?_ ?_ ?_
      · rw [LocalTest.acceptProb_eq_one_iff]
        intro r₁ j
        change x (.inr (lcIdxZero n, (r₁ j).2)) = x (.inr ((r₁ j).1, (r₁ j).2))
        rw [hH, hH]
      · rw [LocalTest.acceptProb_map]
        have hfun : x ∘ (fun y ↦ (Sum.inr (lcIdxZero n, y) : LcInputIdx n)) =
            hadamardCode a :=
          funext fun y ↦ hH (lcIdxZero n) y
        rw [hfun]
        exact (hk₂ (Fin n)).1 (hadamardCode a) (isHadamardCode_hadamardCode a)
      · rw [LocalTest.acceptProb_map]
        have hfun : x ∘ Sum.inl = longCode a := funext hL
        rw [hfun]
        exact (hk₃ (Fin n → Bool)).1 (longCode a) (isLongCode_longCode a)
      · rw [LocalTest.acceptProb_eq_one_iff]
        intro r₄ j
        change x (.inr (lcIdxZero n, (r₄ j).1)) =
          (x (.inl (r₄ j).2) ^^ x (.inl ((r₄ j).2 + hadamardCode (r₄ j).1)))
        rw [hH, hL, hL]
        simp only [longCode_apply, Pi.add_apply, Bool.add_eq_xor]
        rw [hadamardCode_comm]
        cases (r₄ j).2 a <;> cases hadamardCode (r₄ j).1 a <;> rfl
      · rw [LocalTest.acceptProb_eq_one_iff]
        intro r₅ j
        change (x (.inl (r₅ j)) ^^ x (.inl (r₅ j + hardHadamardIndicator n))) = true
        rw [hL, hL]
        simp only [longCode_apply, Pi.add_apply, Bool.add_eq_xor, ha]
        cases r₅ j a <;> rfl
    · by_contra! hgt
      have hgt20 : (1 / 20 : ℝ) < acceptProb μ x := by linarith
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hsound x
      have : (1 / 20 : ℝ) < T₁.acceptProb x := hgt20.trans_le hs1
      have : (1 / 20 : ℝ) < T₂.acceptProb x := hgt20.trans_le hs2
      have : (1 / 20 : ℝ) < T₃.acceptProb x := hgt20.trans_le hs3
      have : (1 / 20 : ℝ) < T₄.acceptProb x := hgt20.trans_le hs4
      have : (1 / 20 : ℝ) < T₅.acceptProb x := hgt20.trans_le hs5
      -- Step 1: copies are (ε'/2)-close to h₀.
      have hcopies : (∑ i : Fin (lcCopies n),
          (hammingDist (fun y ↦ x (.inr (i, y)))
            (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ)) /
          ((lcCopies n : ℝ) * (2 : ℝ) ^ n) < ε' / 2 := by
        by_contra! hge
        have hle : (lcCopyTest n).acceptProb x ≤ 1 - ε' / 2 := by
          linarith [one_sub_acceptProb_lcCopyTest n x]
        have hpow : T₁.acceptProb x ≤ (1 - ε' / 2) ^ k₁ := by
          rw [LocalTest.acceptProb_repeatAll]
          exact pow_le_pow_left₀ (LocalTest.acceptProb_nonneg _ x) hle k₁
        linarith
      -- Step 2: h₀ is (ε'/2)-close to some hadamardCode b.
      have hb_ex : ∃ b : Fin n → Bool,
          relHammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) < ε' / 2 := by
        by_contra! hfar2
        have hfar2' : IsFar (IsHadamardCode (Fin n)) (ε' / 2)
            (fun y ↦ x (.inr (lcIdxZero n, y))) := by
          intro g hg
          obtain ⟨b, rfl⟩ := exists_eq_hadamardCode_iff.mpr (isHadamardCode_iff_linear.mp hg)
          exact hfar2 b
        have hle2 : T₂.acceptProb x ≤ 1 / 20 := by
          rw [LocalTest.acceptProb_map]
          exact (hk₂ (Fin n)).2 _ hfar2'
        linarith
      obtain ⟨b, hb⟩ := hb_ex
      -- Step 3: L is ε'-close to some longCode c.
      have hc_ex : ∃ c : Fin n → Bool,
          relHammingDist (fun f ↦ x (.inl f)) (longCode c) < ε' := by
        by_contra! hfar3
        have hfar3' : IsFar (IsLongCode (Fin n → Bool)) ε' (fun f ↦ x (.inl f)) := by
          intro g hg
          obtain ⟨c, hc⟩ := isLongCode_iff_dictator.mp hg
          have hgc : g = longCode c := funext hc
          rw [hgc]
          exact hfar3 c
        have hle3 : T₃.acceptProb x ≤ 1 / 20 := by
          rw [LocalTest.acceptProb_map]
          exact (hk₃ (Fin n → Bool)).2 _ hfar3'
        linarith
      obtain ⟨c, hc⟩ := hc_ex
      -- Step 4: b = c.
      have hbc : b = c := by
        by_contra hne
        have hstep4 : (lcCrossTest n).acceptProb x ≤ 7 / 8 :=
          (acceptProb_lcCrossTest_le hne hb.le hc.le).trans (by linarith)
        have hpow4 : T₄.acceptProb x ≤ (7 / 8) ^ k₄ := by
          rw [LocalTest.acceptProb_repeatAll]
          exact pow_le_pow_left₀ (LocalTest.acceptProb_nonneg _ x) hstep4 k₄
        linarith
      subst hbc
      -- Step 5: hardHadamardIndicator n b = true.
      have hub : hardHadamardIndicator n b = true := by
        cases hu : hardHadamardIndicator n b with
        | true => rfl
        | false =>
          have hstep5 : (lcPropTest n).acceptProb x ≤ 1 / 4 :=
            (acceptProb_lcPropTest_le hu hc.le).trans (by linarith)
          have hpow5 : T₅.acceptProb x ≤ (1 / 4) ^ k₅ := by
            rw [LocalTest.acceptProb_repeatAll]
            exact pow_le_pow_left₀ (LocalTest.acceptProb_nonneg _ x) hstep5 k₅
          linarith
      -- Assemble total distance < ε to y* ∈ lcPropertyOn n.
      let ystar : LcInputIdx n → Bool := Sum.elim (longCode b) (fun p ↦ hadamardCode b p.2)
      have hystar : lcPropertyOn n ystar := ⟨b, hub, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      have hfar_y := hfar ystar hystar
      have hhd_split : (hammingDist x ystar : ℝ) =
          (hammingDist (fun f ↦ x (.inl f)) (longCode b) : ℝ) +
          ∑ i : Fin (lcCopies n),
            (hammingDist (fun y ↦ x (.inr (i, y))) (hadamardCode b) : ℝ) := by
        have hnat : hammingDist x ystar =
            hammingDist (fun f ↦ x (.inl f)) (longCode b) +
            ∑ i : Fin (lcCopies n), hammingDist (fun y ↦ x (.inr (i, y))) (hadamardCode b) := by
          unfold hammingDist
          have h1 : #{idx : LcInputIdx n | x idx ≠ ystar idx} =
              ∑ idx : LcInputIdx n, if x idx ≠ ystar idx then 1 else 0 := by
            rw [Finset.sum_boole, Nat.cast_id]
          rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
          congr 1
          · rw [Finset.sum_boole, Nat.cast_id]; rfl
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]; rfl
        exact_mod_cast hnat
      have hL_lt : (hammingDist (fun f ↦ x (.inl f)) (longCode b) : ℝ) <
          ε' * (lcCopies n : ℝ) := by
        rw [relHammingDist_eq_div] at hc
        have hcardL : (Fintype.card ((Fin n → Bool) → Bool) : ℝ) = (lcCopies n : ℝ) := by
          simp [lcCopies, Fintype.card_fin, Fintype.card_bool]
        rw [hcardL, div_lt_iff₀ (by unfold lcCopies; positivity)] at hc
        exact hc
      have hH0_lt : (hammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) : ℝ) <
          (ε' / 2) * (2 : ℝ) ^ n := by
        rw [relHammingDist_eq_div] at hb
        have hcardH : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
          simp [Fintype.card_fin, Fintype.card_bool]
        rw [hcardH, div_lt_iff₀ (by positivity)] at hb
        exact hb
      have hcopies_lt : (∑ i : Fin (lcCopies n),
          (hammingDist (fun y ↦ x (.inr (i, y)))
            (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ)) <
          (ε' / 2) * ((lcCopies n : ℝ) * (2 : ℝ) ^ n) := by
        rw [div_lt_iff₀ (by unfold lcCopies; positivity)] at hcopies
        exact hcopies
      have hH_sum_lt : (∑ i : Fin (lcCopies n),
          (hammingDist (fun y ↦ x (.inr (i, y))) (hadamardCode b) : ℝ)) <
          ε' * ((lcCopies n : ℝ) * (2 : ℝ) ^ n) := by
        have htri : ∑ i : Fin (lcCopies n),
            (hammingDist (fun y ↦ x (.inr (i, y))) (hadamardCode b) : ℝ) ≤
            (∑ i : Fin (lcCopies n),
              (hammingDist (fun y ↦ x (.inr (i, y)))
                (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ)) +
            (lcCopies n : ℝ) *
              (hammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) : ℝ) := by
          calc _ ≤ ∑ i : Fin (lcCopies n),
                ((hammingDist (fun y ↦ x (.inr (i, y)))
                  (fun y ↦ x (.inr (lcIdxZero n, y))) : ℝ) +
                (hammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) : ℝ)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact_mod_cast hammingDist_triangle (fun y ↦ x (.inr (i, y)))
                  (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b)
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
        have hmul : (lcCopies n : ℝ) *
            (hammingDist (fun y ↦ x (.inr (lcIdxZero n, y))) (hadamardCode b) : ℝ) <
            (lcCopies n : ℝ) * ((ε' / 2) * (2 : ℝ) ^ n) :=
          mul_lt_mul_of_pos_left hH0_lt (by unfold lcCopies; positivity)
        linarith
      have htot_lt : relHammingDist x ystar < ε' := by
        rw [relHammingDist_eq_div, card_lcInputIdx,
          div_lt_iff₀ (by unfold lcSize lcCopies; positivity)]
        have hsize : (lcSize n : ℝ) =
            (lcCopies n : ℝ) + (lcCopies n : ℝ) * (2 : ℝ) ^ n := by
          unfold lcSize
          push_cast
          ring
        rw [hsize, hhd_split]
        linarith
      linarith

/-- the Boolean property `lcProperty` admits a 1-sided
constant-query `ε`-test for every `ε > 0`. -/
theorem isOneSidedTestable_lcProperty : IsOneSidedTestable lcProperty := by
  intro ε hε
  obtain ⟨q, hq⟩ := exists_oneSidedTester_lcPropertyOn hε
  refine ⟨q, fun m ↦ ?_⟩
  by_cases hm : ∃ n : ℕ, m = lcSize n
  · obtain ⟨n, rfl⟩ := hm
    obtain ⟨μ, hd, ht⟩ := hq n
    refine ⟨equivRandomizedDecisionTree (lcEquiv n) μ,
      (depth_equivRandomizedDecisionTree_le _ _).trans hd, ?_⟩
    have hprop_eq : lcProperty (lcSize n) =
        (fun z ↦ lcPropertyOn n (z ∘ (lcEquiv n).symm)) := by
      funext z
      apply propext
      constructor
      · rintro ⟨n', hn', hz⟩
        have hnn : n = n' := lcSize_strictMono.injective hn'
        subst hnn
        exact hz
      · intro hz
        exact ⟨n, rfl, hz⟩
    rw [hprop_eq]
    exact isOneSidedTester_equiv (lcEquiv n) ht
  · have hemp : lcProperty m = fun _ ↦ False := by
      funext z
      apply propext
      simp only [lcProperty, iff_false, not_exists]
      intro n hn _
      exact hm ⟨n, hn⟩
    rw [hemp]
    obtain ⟨μ, hd, ht⟩ := exists_oneSidedTester_empty (ι := Fin m) ε
    exact ⟨μ, hd.trans (Nat.zero_le q), ht⟩

/-! ### Non-Existence of Tolerant Testers and Separation -/

/-- for every `0 < δ` and every constant query
bound `q`, for all sufficiently large `n`, `lcPropertyOn n` admits no `q`-query tolerant
`(1/4, δ)`-test. -/
theorem not_tolerantTester_lcPropertyOn {δ : ℝ} (hδ0 : 0 < δ) (q : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ μ : RandomizedDecisionTree (LcInputIdx n) Bool,
        μ.depth ≤ q → ¬ IsTolerantTester (lcPropertyOn n) (1 / 4) δ μ := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (max 20 (4 * q)) N₁, fun n hn μ hd htol ↦ ?_⟩
  have hn20 : 20 ≤ n := ((le_max_left 20 (4 * q)).trans (le_max_left _ _)).trans hn
  have h4q : 4 * q ≤ n := ((le_max_right 20 (4 * q)).trans (le_max_left _ _)).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  -- 1-local reduction: set L = 0 and h_i = h for all i.
  let spec : LcInputIdx n → Bool ⊕ ((Fin n → Bool) × Bool) :=
    Sum.elim (fun _ ↦ .inl false) (fun p ↦ .inr (p.2, false))
  have hspec_inl (h : (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool) :
      evalLocalMap spec h (.inl f) = false :=
    evalLocalMap_eq_of_inl rfl
  have hspec_inr (h : (Fin n → Bool) → Bool) (p : Fin (lcCopies n) × (Fin n → Bool)) :
      evalLocalMap spec h (.inr p) = h p.2 := by
    simpa [Bool.xor_false] using evalLocalMap_eq_of_inr (spec := spec) (x := h) (j := .inr p) rfl
  let μ' := pullbackLocal spec μ
  have hd' : μ'.depth ≤ n / 4 := by
    have hle : μ'.depth ≤ μ.depth := depth_pullbackLocal_le spec μ
    omega
  refine not_isTester_hardHadamardProperty hn20 μ' hd' ⟨?_, ?_⟩
  · -- Completeness: h ∈ U → evalLocalMap spec h is δ-close to lcPropertyOn n.
    rintro h ⟨a, ha, rfl⟩
    rw [acceptProb_pullbackLocal]
    refine htol.tolerant _ ?_
    rw [isClose_iff_exists_lt]
    let ystar : LcInputIdx n → Bool := Sum.elim (longCode a) (fun p ↦ hadamardCode a p.2)
    refine ⟨ystar, ⟨a, ha, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
    rw [relHammingDist_eq_div, card_lcInputIdx]
    have hhd_le : hammingDist (evalLocalMap spec (hadamardCode a)) ystar ≤ lcCopies n := by
      have hsub : ({idx : LcInputIdx n |
          evalLocalMap spec (hadamardCode a) idx ≠ ystar idx} : Finset _) ⊆
          Finset.univ.image (Sum.inl : ((Fin n → Bool) → Bool) → LcInputIdx n) := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx
        rcases idx with f | ⟨i, y⟩
        · exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
        · simp [hspec_inr, ystar] at hidx
      calc hammingDist (evalLocalMap spec (hadamardCode a)) ystar
          ≤ #(Finset.univ.image (Sum.inl : ((Fin n → Bool) → Bool) → LcInputIdx n)) :=
            Finset.card_le_card hsub
        _ ≤ #(Finset.univ : Finset ((Fin n → Bool) → Bool)) := Finset.card_image_le
        _ = lcCopies n := by simp [lcCopies]
    have hcop_pos : (0 : ℝ) < (lcCopies n : ℝ) := by unfold lcCopies; positivity
    have h2n_gt : 1 / δ < (2 : ℝ) ^ n := by
      have hlt : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hN₁_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₁
      linarith
    have hdiv_lt : (lcCopies n : ℝ) / (lcSize n : ℝ) < δ := by
      unfold lcSize
      rw [Nat.cast_mul, mul_comm, div_mul_eq_div_div, div_self hcop_pos.ne']
      rw [div_lt_iff₀ (by positivity)]
      have hinv : 1 < δ * (2 : ℝ) ^ n := by
        rwa [div_lt_iff₀ hδ0, mul_comm] at h2n_gt
      have hcast : ((2 ^ n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
    calc (hammingDist (evalLocalMap spec (hadamardCode a)) ystar : ℝ) / (lcSize n : ℝ)
        ≤ (lcCopies n : ℝ) / (lcSize n : ℝ) := by
          gcongr
      _ < δ := hdiv_lt
  · -- Soundness: h is 1/3-far from U → evalLocalMap spec h is 1/4-far from lcPropertyOn n.
    intro h hfar
    rw [acceptProb_pullbackLocal]
    refine htol.sound _ ?_
    rintro ystar ⟨a, ha, -, hH⟩
    rw [relHammingDist_eq_div, card_lcInputIdx]
    have hhd_ge : lcCopies n * hammingDist h (hadamardCode a) ≤
        hammingDist (evalLocalMap spec h) ystar := by
      have hsum : #{idx : LcInputIdx n | evalLocalMap spec h idx ≠ ystar idx} =
          #{f : (Fin n → Bool) → Bool | false ≠ ystar (.inl f)} +
          ∑ _i : Fin (lcCopies n), #{y : Fin n → Bool | h y ≠ hadamardCode a y} := by
        classical
        have h1 : #{idx : LcInputIdx n | evalLocalMap spec h idx ≠ ystar idx} =
            ∑ idx : LcInputIdx n, if evalLocalMap spec h idx ≠ ystar idx then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [hspec_inl, hspec_inr, hH, Finset.sum_boole, Nat.cast_id]
      have hconst : ∑ _i : Fin (lcCopies n), #{y : Fin n → Bool | h y ≠ hadamardCode a y} =
          lcCopies n * hammingDist h (hadamardCode a) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rfl
      unfold hammingDist at hconst ⊢
      omega
    have hfar_a := hfar (hadamardCode a) ⟨a, ha, rfl⟩
    rw [relHammingDist_eq_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat] at hfar_a
    have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h4
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcop_pos : (0 : ℝ) < (lcCopies n : ℝ) := by unfold lcCopies; positivity
    have hhd_r : (2 : ℝ) ^ n ≤ 3 * (hammingDist h (hadamardCode a) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h2n_pos] at hfar_a
      linarith
    have hge_r : (lcCopies n : ℝ) * (hammingDist h (hadamardCode a) : ℝ) ≤
        (hammingDist (evalLocalMap spec h) ystar : ℝ) := by exact_mod_cast hhd_ge
    unfold lcSize
    rw [Nat.cast_mul, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    have hcast : ((2 ^ n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

/-- for every constant `0 < δ` and query bound `q`,
`lcProperty` admits no tolerant `(1/4, δ)`-test making at most `q` queries for all large enough
inputs (specifically failing at `m = lcSize n` for all `n ≥ N₀`). -/
theorem not_tolerantTester_lcProperty {δ : ℝ} (hδ0 : 0 < δ) (q : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ μ : RandomizedDecisionTree (Fin (lcSize n)) Bool,
        μ.depth ≤ q → ¬ IsTolerantTester (lcProperty (lcSize n)) (1 / 4) δ μ := by
  obtain ⟨N₀, hN₀⟩ := not_tolerantTester_lcPropertyOn hδ0 q
  refine ⟨N₀, fun n hn μ hd htol ↦ ?_⟩
  have hprop_eq : lcProperty (lcSize n) =
      (fun z ↦ lcPropertyOn n (z ∘ (lcEquiv n).symm)) := by
    funext z
    apply propext
    constructor
    · rintro ⟨n', hn', hz⟩
      have hnn : n = n' := lcSize_strictMono.injective hn'
      subst hnn
      exact hz
    · intro hz
      exact ⟨n, rfl, hz⟩
  rw [hprop_eq] at htol
  have htol_on : IsTolerantTester (lcPropertyOn n) (1 / 4) δ
      (equivRandomizedDecisionTree (lcEquiv n).symm μ) := by
    have htr := isTolerantTester_equiv (lcEquiv n).symm htol
    have hfun : (fun x : LcInputIdx n → Bool ↦
        lcPropertyOn n ((x ∘ (lcEquiv n).symm.symm) ∘ (lcEquiv n).symm)) =
        lcPropertyOn n := by
      funext x
      have heq : (x ∘ (lcEquiv n).symm.symm) ∘ (lcEquiv n).symm = x := by
        funext idx; simp
      rw [heq]
    rwa [hfun] at htr
  exact hN₀ n hn _ ((depth_equivRandomizedDecisionTree_le _ _).trans hd) htol_on

/-- there exists a Boolean property `R` that is 1-sided testable
with a number of queries depending only on `ε`, while for every `0 < δ < 1/4` and every `q : ℕ`,
there is no tolerant `(1/4, δ)`-test for `R` making at most `q` queries for all large enough
inputs (and in particular `R` is not tolerantly testable). -/
theorem exists_oneSidedTestable_not_tolerantlyTestable :
    ∃ R : ∀ m : ℕ, (Fin m → Bool) → Prop,
      IsOneSidedTestable R ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ q : ℕ,
        ¬ ∃ M : ℕ, ∀ m ≥ M,
          ∃ μ : RandomizedDecisionTree (Fin m) Bool,
            μ.depth ≤ q ∧ IsTolerantTester (R m) (1 / 4) δ μ) ∧
      ¬ IsTolerantlyTestable R := by
  refine ⟨lcProperty, isOneSidedTestable_lcProperty, ?_, ?_⟩
  · intro δ hδ0 _hδ4 q ⟨M, hM⟩
    obtain ⟨N₀, hN₀⟩ := not_tolerantTester_lcProperty hδ0 q
    let n := max N₀ M
    have hn_ge : N₀ ≤ n := le_max_left _ _
    have hm_ge : M ≤ lcSize n := by
      have hle : n ≤ lcSize n := lcSize_strictMono.id_le n
      exact (le_max_right N₀ M).trans hle
    obtain ⟨μ, hd, htol⟩ := hM (lcSize n) hm_ge
    exact hN₀ n hn_ge μ hd htol
  · intro htol
    obtain ⟨δ, hδ0, q, hq⟩ := htol (1 / 4) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := not_tolerantTester_lcProperty hδ0 q
    obtain ⟨μ, hd, ht⟩ := hq (lcSize N₀)
    exact hN₀ N₀ le_rfl μ hd ht

end CslibFrontier.PropertyTesting.Tolerant
