module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.BiasedIndexPrelims
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy lower bound for the biased index problem

For a balanced `2 m`-bit string `Y` of Hamming weight `m` and a query index `ρ : Fin (2 * m)`, the
biased index distribution `biasedIndexDist m hm θ` mixes the uniform conditional laws given
`Y(ρ) = true` (with weight `1/2 + θ`) and `Y(ρ) = false` (with weight `1/2 - θ`).

* `BalancedString`, `stringPrefix`, `biasedIndexDist`, `biasedIndexDist_apply`: formalization of the
  balanced-string domain and biased index distribution together with its exact point-mass formula.
* `fixedSizeJointDist`, `biasedIndexAltDist`: exact two-point subset-size mixture realizing
  `biasedIndexDist m hm θ` for every real `θ ∈ [-1/2, 1/2]`.
* `augmented_biased_index_entropy_lower_bound`, `biased_index_entropy_lower_bound`: for every
  `m ≥ 1`, `θ ∈ [-1/2, 1/2]`, and finite-valued message function `msg`,
  `H(Y(ρ) | msg Y, ρ, Y(<ρ)) ≥ H₂(1/2 + θ) - (2 / (2m)) * (H(msg Y) + log₂(2m))`.
-/

public section

namespace CslibFrontier.Computability.Communication


open Cslib.Probability.PMF CslibFrontier.Probability.Entropy Finset Real
open scoped ENNReal

/-! ### Balanced strings and prefixes -/

/-- The subset `ℒ ⊂ {0, 1}^{2m}` of balanced bitstrings containing exactly `m` ones. -/
abbrev BalancedString (m : ℕ) : Type :=
  {Y : Fin (2 * m) → Bool // (Finset.univ.filter fun i => Y i = true).card = m}

/-- Subsets of `Fin n` of fixed cardinality `t`. -/
abbrev SubsetCard (n t : ℕ) : Type :=
  {T : Finset (Fin n) // T.card = t}

/-- Prefix `Y(<ρ)` of a bitstring `Y : Fin n → Bool` strictly before index `ρ`, represented as a
masked function returning `some (Y j)` for `j < ρ` and `none` otherwise. -/
def stringPrefix {n : ℕ} (Y : Fin n → Bool) (ρ : Fin n) : Fin n → Option Bool :=
  fun j => if j < ρ then some (Y j) else none

@[simp]
theorem stringPrefix_apply {n : ℕ} (Y : Fin n → Bool) (ρ j : Fin n) :
    stringPrefix Y ρ j = if j < ρ then some (Y j) else none := by rfl

/-- Indicator bitstring of a subset `S ⊆ Fin (2 * m)` of cardinality `m`. -/
def balancedOfSubset {m : ℕ} (S : SubsetCard (2 * m) m) : BalancedString m :=
  ⟨fun i => decide (i ∈ S.1), by
    have h : (Finset.univ.filter fun i : Fin (2 * m) => decide (i ∈ S.1) = true) = S.1 := by
      ext i; simp
    rw [h, S.2]⟩

/-- Support of a balanced bitstring as a subset of cardinality `m`. -/
def subsetOfBalanced {m : ℕ} (Y : BalancedString m) : SubsetCard (2 * m) m :=
  ⟨Finset.univ.filter fun i => Y.1 i = true, Y.2⟩

/-- Equivalence between balanced bitstrings of length `2m` and `m`-element subsets of `Fin (2m)`. -/
def balancedStringEquivSubsetCard (m : ℕ) : BalancedString m ≃ SubsetCard (2 * m) m where
  toFun := subsetOfBalanced
  invFun := balancedOfSubset
  left_inv Y := by
    ext i
    simp [balancedOfSubset, subsetOfBalanced]
  right_inv S := by
    ext i
    simp [balancedOfSubset, subsetOfBalanced]

theorem card_subsetCard (n t : ℕ) : Fintype.card (SubsetCard n t) = n.choose t := by
  have heq : Fintype.card (SubsetCard n t) =
      (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_balancedString (m : ℕ) : Fintype.card (BalancedString m) = (2 * m).choose m := by
  rw [Fintype.card_congr (balancedStringEquivSubsetCard m), card_subsetCard]

theorem nonempty_subsetCard {n t : ℕ} (ht : t ≤ n) : Nonempty (SubsetCard n t) := by
  have hpos : 0 < Fintype.card (SubsetCard n t) := by
    rw [card_subsetCard]; exact Nat.choose_pos ht
  exact Fintype.card_pos_iff.mp hpos

instance nonempty_balancedString (m : ℕ) : Nonempty (BalancedString m) :=
  ⟨balancedOfSubset (Classical.choice (nonempty_subsetCard (by omega : m ≤ 2 * m)))⟩

/-- Bitwise negation on balanced bitstrings of length `2m`. -/
def flipBalanced {m : ℕ} (Y : BalancedString m) : BalancedString m :=
  ⟨fun i => !(Y.1 i), by
    have hcomp :
        (Finset.univ.filter fun i : Fin (2 * m) => (!Y.1 i) = true) =
          (Finset.univ.filter fun i : Fin (2 * m) => Y.1 i = true)ᶜ := by
      ext i
      simp
    change (Finset.univ.filter fun i : Fin (2 * m) => (!Y.1 i) = true).card = m
    rw [hcomp, Finset.card_compl, Fintype.card_fin, Y.2]
    omega⟩

/-- Bitwise negation is an involution on `BalancedString m`. -/
def flipBalancedEquiv (m : ℕ) : BalancedString m ≃ BalancedString m where
  toFun := flipBalanced
  invFun := flipBalanced
  left_inv Y := by ext i; simp [flipBalanced]
  right_inv Y := by ext i; simp [flipBalanced]

theorem card_filter_balanced_eq (m : ℕ) (b : Bool) :
    (Finset.univ.filter fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = b).card =
      m * (2 * m).choose m := by
  have hfiber : ∀ Y : BalancedString m,
      (Finset.univ.filter fun i : Fin (2 * m) => Y.1 i = b).card = m := by
    intro Y
    cases b with
    | true => exact Y.2
    | false =>
      have h : (Finset.univ.filter fun i : Fin (2 * m) => Y.1 i = false) =
          (Finset.univ.filter fun i : Fin (2 * m) => Y.1 i = true)ᶜ := by
        ext i; simp
      rw [h, Finset.card_compl, Fintype.card_fin, Y.2]; omega
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter, hfiber, Finset.sum_const, Finset.card_univ,
    card_balancedString, smul_eq_mul, mul_comm]

/-! ### Biased index distribution `𝒟_θ` and point-mass formula -/

/-- **Biased index distribution** (input distribution `𝒟_θ` of `BIAS-IND(θ)`): for `m ≥ 1` and
`θ ∈ [-1/2, 1/2]`, sample `W = true` with probability `1/2 + θ` (and `false` with probability
`1/2 - θ`), then sample `(Y, ρ)` uniformly from `ℒ × Fin (2m)` conditioned on `Y(ρ) = W`. -/
noncomputable def biasedIndexDist (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    PMF (BalancedString m × Fin (2 * m)) :=
  let denom : ℝ := (2 * m : ℕ) * ((2 * m).choose m : ℕ)
  PMF.ofFintype
    (fun p =>
      if p.1.1 p.2 = true then ENNReal.ofReal ((1 + 2 * θ) / denom)
      else ENNReal.ofReal ((1 - 2 * θ) / denom))
    (by
      have hchoose : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
      have hden_pos : (0 : ℝ) < denom := by
        dsimp only [denom]; positivity
      have h1 : 0 ≤ (1 + 2 * θ) / denom := div_nonneg (by linarith) hden_pos.le
      have h2 : 0 ≤ (1 - 2 * θ) / denom := div_nonneg (by linarith) hden_pos.le
      have hsum :
          ∑ p : BalancedString m × Fin (2 * m),
            (if p.1.1 p.2 = true then ENNReal.ofReal ((1 + 2 * θ) / denom)
             else ENNReal.ofReal ((1 - 2 * θ) / denom)) =
          ENNReal.ofReal
            (∑ p : BalancedString m × Fin (2 * m),
              if p.1.1 p.2 = true then (1 + 2 * θ) / denom else (1 - 2 * θ) / denom) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by split_ifs <;> assumption)]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> rfl
      rw [hsum]
      have hreal :
          (∑ p : BalancedString m × Fin (2 * m),
            if p.1.1 p.2 = true then (1 + 2 * θ) / denom else (1 - 2 * θ) / denom) = 1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hf : (Finset.univ.filter fun p : BalancedString m × Fin (2 * m) =>
            ¬(p.1.1 p.2 = true)) =
            Finset.univ.filter fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = false := by
          ext p; simp
        rw [hf, card_filter_balanced_eq m true, card_filter_balanced_eq m false]
        dsimp only [denom]
        push_cast
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hcR : (((2 * m).choose m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hchoose.ne'
        field_simp [hmR, hcR]
        ring
      rw [hreal, ENNReal.ofReal_one])

/-- **Biased index point-mass formula**: point-mass formula for `𝒟_θ` on `(Y, ρ) ∈ ℒ × Fin (2m)`. -/
theorem biasedIndexDist_apply (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (Y : BalancedString m) (ρ : Fin (2 * m)) :
    (biasedIndexDist m hm θ hθ0 hθ1 (Y, ρ)).toReal =
      if Y.1 ρ = true then (1 + 2 * θ) / ((2 * m : ℝ) * ((2 * m).choose m : ℝ))
      else (1 - 2 * θ) / ((2 * m : ℝ) * ((2 * m).choose m : ℝ)) := by
  have hchoose : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hden_pos : (0 : ℝ) < (2 * m : ℝ) * ((2 * m).choose m : ℝ) := by positivity
  simp only [biasedIndexDist, PMF.ofFintype_apply, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg (by linarith) hden_pos.le)
  · exact ENNReal.toReal_ofReal (div_nonneg (by linarith) hden_pos.le)

/-- The answer bit `W = Y(ρ)` under `𝒟_θ` equals `true` with probability `1/2 + θ`. -/
theorem biasedIndexDist_answer_prob (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (((biasedIndexDist m hm θ hθ0 hθ1).map fun p => p.1.1 p.2) true).toReal = 1 / 2 + θ := by
  have hchoose : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun p _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  have hsum :
      ∑ p : BalancedString m × Fin (2 * m),
        (if true = p.1.1 p.2 then biasedIndexDist m hm θ hθ0 hθ1 p else 0).toReal =
      ∑ p ∈ Finset.univ.filter (fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = true),
        (1 + 2 * θ) / ((2 * m : ℝ) * ((2 * m).choose m : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨Y, ρ⟩ _ => ?_
    by_cases hp : Y.1 ρ = true
    · simp only [hp, ↓reduceIte, biasedIndexDist_apply]
    · have hpf : Y.1 ρ = false := Bool.eq_false_iff.mpr hp
      simp [hpf]
  have hlhs :
      (∑ p : BalancedString m × Fin (2 * m),
        (@ite ℝ≥0∞ (true = p.1.1 p.2) (Classical.propDecidable _)
          (biasedIndexDist m hm θ hθ0 hθ1 p) 0).toReal) =
      ∑ p ∈ Finset.univ.filter (fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = true),
        (1 + 2 * θ) / ((2 * m : ℝ) * ((2 * m).choose m : ℝ)) := by
    convert hsum
  rw [hlhs, Finset.sum_const, card_filter_balanced_eq m true, nsmul_eq_mul]
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hcR : (((2 * m).choose m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hchoose.ne'
  field_simp [hmR, hcR]

/-- Negating `θ` corresponds to flipping all bits of `Y` in `𝒟_θ`. -/
theorem biasedIndexDist_map_flip (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (biasedIndexDist m hm θ hθ0 hθ1).map (fun p => (flipBalanced p.1, p.2)) =
      biasedIndexDist m hm (-θ) (by linarith) (by linarith) := by
  ext ⟨Y, ρ⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hinj : Function.Bijective (fun p : BalancedString m × Fin (2 * m) =>
      (flipBalanced p.1, p.2)) :=
    (Equiv.prodCongr (flipBalancedEquiv m) (Equiv.refl _)).bijective
  have hpre : (fun p : BalancedString m × Fin (2 * m) => (flipBalanced p.1, p.2))
      (flipBalanced Y, ρ) = (Y, ρ) := by
    ext i <;> simp [flipBalanced]
  rw [PMF.map_apply, tsum_eq_single (flipBalanced Y, ρ)]
  · rw [ite_eq_left hpre.symm, biasedIndexDist_apply, biasedIndexDist_apply]
    simp only [flipBalanced, Bool.not_eq_true']
    cases h : Y.1 ρ
    · simp
    · simp; ring
  · intro q hq
    rw [ite_eq_right]
    intro heq
    exact hq (hinj.1 (heq.symm.trans hpre.symm))

/-- Equivalent two-stage formulation of Biased index distribution: sampling `W` with
`Pr[W = true] = 1/2 + θ` and then sampling `(Y, ρ)` uniformly conditioned on `Y(ρ) = W`. -/
theorem biasedIndexDist_eq_bind (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    biasedIndexDist m hm θ hθ0 hθ1 =
      (PMF.ofFintype (fun b : Bool =>
          if b then ENNReal.ofReal (1 / 2 + θ) else ENNReal.ofReal (1 / 2 - θ))
        (by
          rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          norm_num)).bind
        (fun b =>
          uniformOfFinset
            (Finset.univ.filter fun p : BalancedString m × Fin (2 * m) => p.1.1 p.2 = b)
            (by
              rw [← Finset.card_ne_zero, card_filter_balanced_eq]
              have hc : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
              positivity)) := by
  ext ⟨Y, ρ⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [biasedIndexDist_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, uniformOfFinset_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, card_filter_balanced_eq]
  have hchoose : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hcR : (((2 * m).choose m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hchoose.ne'
  cases h : Y.1 ρ
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 / 2 - θ), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_mul]
    field_simp [hmR, hcR]
  · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 / 2 + θ), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_mul]
    field_simp [hmR, hcR]

/-! ### Fixed-size auxiliary distribution `𝒟'_t` -/

/-- `m`-element subsets of a fixed `t`-element subset `T ⊆ Fin (2m)`. -/
abbrev SubSubsetCard {m t : ℕ} (T : SubsetCard (2 * m) t) : Type :=
  {S : Finset (Fin (2 * m)) // S ⊆ T.1 ∧ S.card = m}

theorem card_subSubsetCard {m t : ℕ} (T : SubsetCard (2 * m) t) :
    Fintype.card (SubSubsetCard T) = t.choose m := by
  have heq : Fintype.card (SubSubsetCard T) = (Finset.powersetCard m T.1).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr S.2⟩
        invFun := fun S => ⟨S.1, Finset.mem_powersetCard.mp S.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_powersetCard, T.2]

/-- Conditional distribution of `Y` given `T`: choose an `m`-element subset `S ⊆ T` uniformly at
random and set `Y = 1_S`. -/
noncomputable def fixedSizeYDist (m t : ℕ) (ht_lo : m ≤ t) (T : SubsetCard (2 * m) t) :
    PMF (BalancedString m) :=
  let _ : Nonempty (SubSubsetCard T) := by
    refine Fintype.card_pos_iff.mp ?_
    rw [card_subSubsetCard]
    exact Nat.choose_pos ht_lo
  (uniformOfFintype (SubSubsetCard T)).map fun S => balancedOfSubset ⟨S.1, S.2.2⟩

/-- Conditional distribution of `ρ` given `T`: uniform on `T`. -/
noncomputable def fixedSizeRhoDist (m t : ℕ) (ht_pos : 0 < t) (T : SubsetCard (2 * m) t) :
    PMF (Fin (2 * m)) :=
  uniformOfFinset T.1 (by
    rw [← Finset.card_ne_zero, T.2]; omega)

/-- Fixed-size joint law `(T, (Y, ρ))` for integer `t ∈ [m, 2m]`:
1. Sample `T ⊆ Fin (2m)` of cardinality `t` uniformly,
2. Sample `Y` from `fixedSizeYDist m t ht_lo T`,
3. Independently sample `ρ` uniformly from `T`. -/
noncomputable def fixedSizeJointDist (m : ℕ) (hm : 1 ≤ m) (t : ℕ)
    (ht_lo : m ≤ t) (ht_hi : t ≤ 2 * m) :
    PMF (SubsetCard (2 * m) t × (BalancedString m × Fin (2 * m))) :=
  let _ : Nonempty (SubsetCard (2 * m) t) := nonempty_subsetCard ht_hi
  (uniformOfFintype (SubsetCard (2 * m) t)).bind fun T =>
    (fixedSizeYDist m t ht_lo T).bind fun Y =>
      (fixedSizeRhoDist m t (by omega) T).map fun ρ => (T, (Y, ρ))

theorem fixedSizeYDist_apply {m t : ℕ} (ht_lo : m ≤ t) (T : SubsetCard (2 * m) t)
    (Y : BalancedString m) :
    fixedSizeYDist m t ht_lo T Y =
      if (subsetOfBalanced Y).1 ⊆ T.1 then ((t.choose m : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have : Nonempty (SubSubsetCard T) := by
    refine Fintype.card_pos_iff.mp ?_
    rw [card_subSubsetCard]
    exact Nat.choose_pos ht_lo
  simp only [fixedSizeYDist, PMF.map_apply, uniformOfFintype_apply, card_subSubsetCard]
  by_cases hsub : (subsetOfBalanced Y).1 ⊆ T.1
  · rw [ite_eq_left hsub]
    let S₀ : SubSubsetCard T := ⟨(subsetOfBalanced Y).1, hsub, Y.2⟩
    rw [tsum_eq_single S₀]
    · have heq : Y = balancedOfSubset ⟨S₀.1, S₀.2.2⟩ :=
        ((balancedStringEquivSubsetCard m).left_inv Y).symm
      rw [ite_eq_left heq]
    · intro S hS
      rw [ite_eq_right]
      intro heq
      apply hS
      apply Subtype.ext
      have := congrArg (fun Z => (subsetOfBalanced Z).1) heq
      simpa [S₀, balancedOfSubset, subsetOfBalanced, Finset.ext_iff] using this.symm
  · rw [ite_eq_right hsub, tsum_fintype]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [ite_eq_right]
    intro heq
    apply hsub
    have h1 : (subsetOfBalanced Y).1 = S.1 := by
      have := congrArg (fun Z => (subsetOfBalanced Z).1) heq
      simpa [balancedOfSubset, subsetOfBalanced, Finset.ext_iff] using this
    rw [h1]
    exact S.2.1

theorem fixedSizeYDist_entropy {m t : ℕ} (ht_lo : m ≤ t) (T : SubsetCard (2 * m) t) :
    entropy (fixedSizeYDist m t ht_lo T) = Real.logb 2 (t.choose m) := by
  have : Nonempty (SubSubsetCard T) := by
    refine Fintype.card_pos_iff.mp ?_
    rw [card_subSubsetCard]
    exact Nat.choose_pos ht_lo
  have hinj : Function.Injective (fun S : SubSubsetCard T => balancedOfSubset ⟨S.1, S.2.2⟩) := by
    intro S₁ S₂ h
    apply Subtype.ext
    have := congrArg (fun Z => (subsetOfBalanced Z).1) h
    simpa [balancedOfSubset, subsetOfBalanced, Finset.ext_iff] using this
  rw [fixedSizeYDist, entropy_map_of_injective _ hinj, entropy_uniform, card_subSubsetCard]

/-- **Fixed-size conditional entropy** (exact identity): `H(Y | T) = log₂ C(t, m)` under
`fixedSizeJointDist`. -/
theorem fixedSizeJointDist_entropy_Y_given_T (m : ℕ) (hm : 1 ≤ m) (t : ℕ)
    (ht_lo : m ≤ t) (ht_hi : t ≤ 2 * m) :
    conditionalEntropy ((fixedSizeJointDist m hm t ht_lo ht_hi).map fun q => (q.1, q.2.1)) =
      Real.logb 2 (t.choose m) := by
  have : Nonempty (SubsetCard (2 * m) t) := nonempty_subsetCard ht_hi
  have hlaw :
      (fixedSizeJointDist m hm t ht_lo ht_hi).map (fun q => (q.1, q.2.1)) =
        (uniformOfFintype (SubsetCard (2 * m) t)).bind
          (fun T => (fixedSizeYDist m t ht_lo T).map (T, ·)) := by
    simp only [fixedSizeJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext T; congr 1; funext Y
    exact PMF.map_const _ _
  rw [hlaw, conditionalEntropy_bind_pair]
  simp_rw [fixedSizeYDist_entropy, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Number of `t`-element subsets of `Fin n` containing a fixed `k`-element subset `A`. -/
private theorem card_subsetCard_superset {n t k : ℕ} (A : Finset (Fin n)) (hA : A.card = k)
    (hkt : k ≤ t) :
    (Finset.univ.filter fun T : SubsetCard n t => A ⊆ T.1).card = (n - k).choose (t - k) := by
  have heq :
      (Finset.univ.filter fun T : SubsetCard n t => A ⊆ T.1).card =
        (Finset.powersetCard (t - k) Aᶜ).card := by
    refine Finset.card_bij
      (fun T _ => T.1 \ A)
      (fun T hT => ?_)
      (fun T₁ hT₁ T₂ hT₂ h => ?_)
      (fun B hB => ?_)
    · have hsub : A ⊆ T.1 := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, T.2, hA]
    · have hsub₁ : A ⊆ T₁.1 := (Finset.mem_filter.mp hT₁).2
      have hsub₂ : A ⊆ T₂.1 := (Finset.mem_filter.mp hT₂).2
      apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, h]
    · rw [Finset.mem_powersetCard] at hB
      have hdisj : Disjoint B A := by
        rw [Finset.disjoint_left]
        intro x hxB hxA
        exact Finset.mem_compl.mp (hB.1 hxB) hxA
      refine ⟨⟨B ∪ A, by rw [Finset.card_union_of_disjoint hdisj, hB.2, hA]; omega⟩, ?_, ?_⟩
      · simp
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [heq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hA]

/-- **Fixed-size auxiliary law (fixed-size case)**: the `(Y, ρ)`-marginal of
`fixedSizeJointDist m hm t` is identically `𝒟_{m/t - 1/2}`. -/
theorem fixedSizeJointDist_map_snd (m : ℕ) (hm : 1 ≤ m) (t : ℕ)
    (ht_lo : m ≤ t) (ht_hi : t ≤ 2 * m) :
    (fixedSizeJointDist m hm t ht_lo ht_hi).map Prod.snd =
      biasedIndexDist m hm ((m : ℝ) / t - 1 / 2)
        (by
          have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          have : (0 : ℝ) ≤ (m : ℝ) / t := by positivity
          linarith)
        (by
          have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          have hmt : (m : ℝ) ≤ t := by exact_mod_cast ht_lo
          have : (m : ℝ) / t ≤ 1 := (div_le_one htpos).2 hmt
          linarith) := by
  have : Nonempty (SubsetCard (2 * m) t) := nonempty_subsetCard ht_hi
  have htpos : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc2m : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hctm : 0 < t.choose m := Nat.choose_pos ht_lo
  have hc2mt : 0 < (2 * m).choose t := Nat.choose_pos ht_hi
  ext ⟨Y, ρ⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [biasedIndexDist_apply]
  have hmap_law :
      (fixedSizeJointDist m hm t ht_lo ht_hi).map Prod.snd =
        (uniformOfFintype (SubsetCard (2 * m) t)).bind fun T =>
          (fixedSizeYDist m t ht_lo T).bind fun Y' =>
            (fixedSizeRhoDist m t htpos T).map fun ρ' => (Y', ρ') := by
    simp only [fixedSizeJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hmap_law, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ T : SubsetCard (2 * m) t,
      ((fixedSizeYDist m t ht_lo T).bind fun Y' =>
        (fixedSizeRhoDist m t htpos T).map fun ρ' => (Y', ρ')) (Y, ρ) =
        fixedSizeYDist m t ht_lo T Y * fixedSizeRhoDist m t htpos T ρ := fun T => by
    rw [bind_map_prodMk_apply]
  simp_rw [hinner, fixedSizeYDist_apply, fixedSizeRhoDist, uniformOfFinset_apply,
    uniformOfFintype_apply, card_subsetCard]
  have hcardT : ∀ T : SubsetCard (2 * m) t, (T.1.card : ℝ≥0∞) = (t : ℝ≥0∞) := fun T => by
    rw [T.2]
  simp_rw [hcardT]
  -- Simplify each summand via `toReal`.
  have hterm : ∀ T : SubsetCard (2 * m) t,
      ((((2 * m).choose t : ℕ) : ℝ≥0∞)⁻¹ *
        ((if (subsetOfBalanced Y).1 ⊆ T.1 then ((t.choose m : ℕ) : ℝ≥0∞)⁻¹ else 0) *
         (if ρ ∈ T.1 then (t : ℝ≥0∞)⁻¹ else 0))).toReal =
      if (subsetOfBalanced Y).1 ⊆ T.1 ∧ ρ ∈ T.1 then
        (((2 * m).choose t : ℝ) * (t.choose m : ℝ) * (t : ℝ))⁻¹
      else 0 := by
    intro T
    by_cases h1 : (subsetOfBalanced Y).1 ⊆ T.1
    · by_cases h2 : ρ ∈ T.1
      · simp only [h1, h2, and_self, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        ring
      · simp [h1, h2]
    · simp [h1]
  have hsum_eq :
      (∑ T : SubsetCard (2 * m) t,
        ((((2 * m).choose t : ℕ) : ℝ≥0∞)⁻¹ *
          ((if (subsetOfBalanced Y).1 ⊆ T.1 then ((t.choose m : ℕ) : ℝ≥0∞)⁻¹ else 0) *
           (if ρ ∈ T.1 then (t : ℝ≥0∞)⁻¹ else 0))).toReal) =
      ((Finset.univ.filter fun T : SubsetCard (2 * m) t =>
          (subsetOfBalanced Y).1 ⊆ T.1 ∧ ρ ∈ T.1).card : ℝ) *
        (((2 * m).choose t : ℝ) * (t.choose m : ℝ) * (t : ℝ))⁻¹ := by
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
  -- Actually the `ENNReal.toReal_sum` above needs finiteness of each summand; prove directly.
  have hfin : ∀ T : SubsetCard (2 * m) t,
      (((2 * m).choose t : ℕ) : ℝ≥0∞)⁻¹ *
        ((if (subsetOfBalanced Y).1 ⊆ T.1 then ((t.choose m : ℕ) : ℝ≥0∞)⁻¹ else 0) *
         (if ρ ∈ T.1 then (t : ℝ≥0∞)⁻¹ else 0)) ≠ ⊤ := by
    intro T
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hc2mt.ne')) ?_
    refine ENNReal.mul_ne_top ?_ ?_
    · split_ifs
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hctm.ne')
      · exact ENNReal.zero_ne_top
    · split_ifs
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast htpos.ne')
      · exact ENNReal.zero_ne_top
  -- Re-evaluate cleanly using `ENNReal.toReal_sum hfin` and `hsum_eq`.
  clear hmap_law
  have hchoose_mul :
      ((2 * m).choose t : ℝ) * (t.choose m : ℝ) =
        ((2 * m).choose m : ℝ) * (m.choose (t - m) : ℝ) := by
    have hnat := Nat.choose_mul (n := 2 * m) (k := t) (s := m) ht_lo
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hcmtm_pos : 0 < m.choose (t - m) := Nat.choose_pos (by omega)
  have hcmtmR : (m.choose (t - m) : ℝ) ≠ 0 := by exact_mod_cast hcmtm_pos.ne'
  have hc2mR : ((2 * m).choose m : ℝ) ≠ 0 := by exact_mod_cast hc2m.ne'
  rw [show
    (∑ T : SubsetCard (2 * m) t,
      (((2 * m).choose t : ℕ) : ℝ≥0∞)⁻¹ *
        ((if (subsetOfBalanced Y).1 ⊆ T.1 then ((t.choose m : ℕ) : ℝ≥0∞)⁻¹ else 0) *
         (if ρ ∈ T.1 then (t : ℝ≥0∞)⁻¹ else 0))).toReal =
    ((Finset.univ.filter fun T : SubsetCard (2 * m) t =>
        (subsetOfBalanced Y).1 ⊆ T.1 ∧ ρ ∈ T.1).card : ℝ) *
      (((2 * m).choose t : ℝ) * (t.choose m : ℝ) * (t : ℝ))⁻¹ by
    rw [ENNReal.toReal_sum (fun T _ => hfin T), hsum_eq]]
  by_cases hYρ : Y.1 ρ = true
  · rw [ite_eq_left hYρ]
    have hmem : ρ ∈ (subsetOfBalanced Y).1 := by simp [subsetOfBalanced, hYρ]
    have hfilt :
        (Finset.univ.filter fun T : SubsetCard (2 * m) t =>
          (subsetOfBalanced Y).1 ⊆ T.1 ∧ ρ ∈ T.1) =
        Finset.univ.filter fun T : SubsetCard (2 * m) t => (subsetOfBalanced Y).1 ⊆ T.1 := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun h => ⟨h, h hmem⟩⟩
    rw [hfilt, card_subsetCard_superset (subsetOfBalanced Y).1 Y.2 ht_lo,
      show 2 * m - m = m by omega, hchoose_mul]
    field_simp [hmR.ne', htR.ne', hc2mR, hcmtmR]
    ring
  · rw [ite_eq_right hYρ]
    have hnmem : ρ ∉ (subsetOfBalanced Y).1 := by simp [subsetOfBalanced, hYρ]
    have hfilt :
        (Finset.univ.filter fun T : SubsetCard (2 * m) t =>
          (subsetOfBalanced Y).1 ⊆ T.1 ∧ ρ ∈ T.1) =
        Finset.univ.filter fun T : SubsetCard (2 * m) t =>
          insert ρ (subsetOfBalanced Y).1 ⊆ T.1 := by
      ext T; simp [Finset.insert_subset_iff, and_comm]
    rw [hfilt]
    rcases ht_lo.eq_or_lt with rfl | hlt
    · have hsub_card : (subsetOfBalanced Y).1.card = m := Y.2
      have hempty :
          (Finset.univ.filter fun T : SubsetCard (2 * m) m =>
            insert ρ (subsetOfBalanced Y).1 ⊆ T.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        have hsub := (Finset.mem_filter.mp hT).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnmem, hsub_card, T.2] at hcard
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      field_simp [hmR.ne']
      ring
    · have hsub_card : (subsetOfBalanced Y).1.card = m := Y.2
      have hcard_ins : (insert ρ (subsetOfBalanced Y).1).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnmem, hsub_card]
      rw [card_subsetCard_superset (insert ρ (subsetOfBalanced Y).1) hcard_ins (by omega)]
      have hsub1 : 2 * m - (m + 1) = m - 1 := by omega
      have hsub2 : t - (m + 1) = (t - m) - 1 := by omega
      rw [hsub1, hsub2]
      -- Use `m * (m - 1).choose ((t - m) - 1) = (t - m) * m.choose (t - m)`.
      have hid_nat : m * (m - 1).choose ((t - m) - 1) = (t - m) * m.choose (t - m) := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - m ≠ 0)
        rw [hd, hm', Nat.succ_sub_one, Nat.succ_sub_one]
        rw [Nat.add_one_mul_choose_eq m' d, mul_comm]
      have hid : ((m - 1).choose ((t - m) - 1) : ℝ) =
          (((t : ℝ) - m) / m) * (m.choose (t - m) : ℝ) := by
        have hR : (m : ℝ) * ((m - 1).choose ((t - m) - 1) : ℝ) =
            ((t - m : ℕ) : ℝ) * (m.choose (t - m) : ℝ) := by exact_mod_cast hid_nat
        rw [Nat.cast_sub ht_lo] at hR
        field_simp [hmR.ne']
        linarith
      rw [hid, hchoose_mul]
      field_simp [hmR.ne', htR.ne', hc2mR, hcmtmR]
      ring

/-! ### Fixed-size Augmented Biased Index lower bound -/

/-- On a fixed subset `T` of size `t`, for any distribution `P` supported on strings vanishing
outside `T` and any message function `msg`, the chain rule on `T` gives
`H(Y | msg Y) = ∑ i ∈ T, H(Y(i) | msg Y, Y(<i))`. -/
private theorem conditionalEntropy_eq_sum_prefix_of_support_subset
    {m t : ℕ} {μ : Type*} [Finite μ] (T : SubsetCard (2 * m) t)
    (P : PMF (BalancedString m)) (hsupp : ∀ Y ∈ P.support, (subsetOfBalanced Y).1 ⊆ T.1)
    (msg : BalancedString m → μ) :
    conditionalEntropy (P.map fun Y => (msg Y, Y)) =
      ∑ i ∈ T.1, conditionalEntropy (P.map fun Y => ((msg Y, stringPrefix Y.1 i), Y.1 i)) := by
  classical
  let := Fintype.ofFinite μ
  -- Expand both sides by conditioning on `msg Y = v`.
  let jointM : PMF (μ × BalancedString m) := P.map fun Y => (msg Y, Y)
  have hlaw : (jointM.map Prod.fst).bind (fun v => (conditionalSnd jointM v).map (v, ·)) =
      jointM := bind_conditionalSnd jointM
  have hlhs : conditionalEntropy jointM =
      ∑ v, ((jointM.map Prod.fst) v).toReal * entropy (conditionalSnd jointM v) :=
    conditionalEntropy_eq_sum jointM
  have hrhs_term : ∀ i ∈ T.1,
      conditionalEntropy (P.map fun Y => ((msg Y, stringPrefix Y.1 i), Y.1 i)) =
        ∑ v, ((jointM.map Prod.fst) v).toReal *
          conditionalEntropy ((conditionalSnd jointM v).map fun Y => (stringPrefix Y.1 i,
            Y.1 i)) := by
    intro i _
    have hmap_i : (P.map fun Y => ((msg Y, stringPrefix Y.1 i), Y.1 i)) =
        (jointM.map Prod.fst).bind fun v =>
          ((conditionalSnd jointM v).map fun Y => (stringPrefix Y.1 i, Y.1 i)).map
            fun q => ((v, q.1), q.2) := by
      have h1 : (P.map fun Y => ((msg Y, stringPrefix Y.1 i), Y.1 i)) =
          jointM.map fun q => ((q.1, stringPrefix q.2.1 i), q.2.1 i) := by
        simp only [jointM, PMF.map_comp, Function.comp_def]
      conv_lhs => rw [h1, ← hlaw]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hmap_i, conditionalEntropy_bind_fst_pair]
  rw [hlhs]
  simp_rw [Finset.sum_congr rfl hrhs_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  by_cases hv : v ∈ (jointM.map Prod.fst).support
  · congr 1
    let Q : PMF (BalancedString m) := conditionalSnd jointM v
    have hQsupp : ∀ Y ∈ Q.support, (subsetOfBalanced Y).1 ⊆ T.1 := by
      intro Y hY
      have hpair : (v, Y) ∈ jointM.support := (mem_support_conditionalSnd_iff jointM v hv Y).mp hY
      obtain ⟨Y', hY', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hpair
      have hYY : Y' = Y := congrArg Prod.snd heq
      exact hYY ▸ hsupp Y' hY'
    -- Push `Q` to `Fin (2 * m) → Bool` and apply Shearer's chain rule on `T.1`.
    let Qraw : PMF (Fin (2 * m) → Bool) := Q.map Subtype.val
    have hQraw_ent : entropy Q = entropy (Qraw.map T.1.restrict) := by
      rw [show Qraw.map T.1.restrict = Q.map (fun Y => T.1.restrict Y.1) by
        simp only [Qraw, PMF.map_comp, Function.comp_def]]
      refine (entropy_map_of_injOn Q ?_).symm
      intro Y₁ hY₁ Y₂ hY₂ heq
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ T.1
      · exact congrFun heq ⟨j, hj⟩
      · have h1 : Y₁.1 j = false := by
          by_contra h
          have htrue : Y₁.1 j = true := by cases h' : Y₁.1 j <;> simp_all
          exact hj (hQsupp Y₁ hY₁ (by simp [subsetOfBalanced, htrue]))
        have h2 : Y₂.1 j = false := by
          by_contra h
          have htrue : Y₂.1 j = true := by cases h' : Y₂.1 j <;> simp_all
          exact hj (hQsupp Y₂ hY₂ (by simp [subsetOfBalanced, htrue]))
        rw [h1, h2]
    rw [hQraw_ent, entropy_map_restrict_eq_sum Qraw T.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Show `H(Y(i) | Y(T ∩ {<i})) = H(Y(i) | stringPrefix Y i)` on `Q` since `Y = false` outside
    -- `T`.
    let f_to : (∀ j : ↥(T.1.filter (· < i)), Bool) → (Fin (2 * m) → Option Bool) :=
      fun g j => if hj : j < i then
        if hT : j ∈ T.1 then some (g ⟨j, Finset.mem_filter.mpr ⟨hT, hj⟩⟩) else some false
      else none
    have hf_inj : Function.Injective f_to := by
      intro g₁ g₂ h
      funext ⟨j, hj⟩
      have h1 := congrFun h j
      have hmem := Finset.mem_filter.mp hj
      simp only [f_to, hmem.2, hmem.1, ↓reduceDIte, Option.some.injEq] at h1
      exact h1
    have hagree : Q.map (fun Y => (stringPrefix Y.1 i, Y.1 i)) =
        (Qraw.map fun x => ((T.1.filter (· < i)).restrict x, x i)).map (fun p => (f_to p.1,
          p.2)) := by
      simp only [Qraw, PMF.map_comp, Function.comp_def]
      refine map_congr_on_support Q _ _ fun Y hY => ?_
      refine Prod.ext ?_ rfl
      funext j
      simp only [stringPrefix, f_to]
      by_cases hj : j < i
      · rw [ite_eq_left hj, dite_eq_left hj]
        by_cases hT : j ∈ T.1
        · rw [dite_eq_left hT]; rfl
        · rw [dite_eq_right hT]
          have hfalse : Y.1 j = false := by
            by_contra h
            have htrue : Y.1 j = true := by cases h' : Y.1 j <;> simp_all
            exact hT (hQsupp Y hY (by simp [subsetOfBalanced, htrue]))
          rw [hfalse]
      · rw [ite_eq_right hj, dite_eq_right hj]
    rw [hagree, conditionalEntropy_map_fst_injective _ hf_inj]
  · simp [(PMF.apply_eq_zero_iff (jointM.map Prod.fst) v).mpr hv]

/-- **Conditional independence given subset size + Fixed-size Augmented Biased Index**: for integer
`t ∈ [m, 2m]` and any message function `msg : BalancedString m → μ`, under `𝒟_{m/t - 1/2}`:
`H(Y(ρ) | msg Y, ρ, Y(<ρ)) ≥ (log₂ C(t, m) - H(msg Y)) / t`. -/
theorem fixedSize_augmented_biased_index_lower_bound {μ : Type*} [Finite μ]
    (m : ℕ) (hm : 1 ≤ m) (t : ℕ) (ht_lo : m ≤ t) (ht_hi : t ≤ 2 * m)
    (msg : BalancedString m → μ) :
    let θ := (m : ℝ) / t - 1 / 2
    let hθ0 : -(1 / 2 : ℝ) ≤ θ := by
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have : (0 : ℝ) ≤ (m : ℝ) / t := by positivity
      change -(1 / 2 : ℝ) ≤ (m : ℝ) / t - 1 / 2
      linarith
    let hθ1 : θ ≤ 1 / 2 := by
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hmt : (m : ℝ) ≤ t := by exact_mod_cast ht_lo
      have : (m : ℝ) / t ≤ 1 := (div_le_one htpos).2 hmt
      change (m : ℝ) / t - 1 / 2 ≤ 1 / 2
      linarith
    let D := biasedIndexDist m hm θ hθ0 hθ1
    (Real.logb 2 (t.choose m) - entropy (D.map fun p => msg p.1)) / (t : ℝ) ≤
      conditionalEntropy (D.map fun p => ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
  intro θ hθ0 hθ1 D
  have : Nonempty (SubsetCard (2 * m) t) := nonempty_subsetCard ht_hi
  have htpos : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  let J := fixedSizeJointDist m hm t ht_lo ht_hi
  have hJ_snd : J.map Prod.snd = D := fixedSizeJointDist_map_snd m hm t ht_lo ht_hi
  -- Step 1: Conditioning on `T` reduces `H(W | msg Y, ρ, Y(<ρ))`.
  have hstep1 :
      conditionalEntropy (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)),
          q.2.1.1 q.2.2)) ≤
        conditionalEntropy
          (D.map fun p => ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
    rw [← hJ_snd, PMF.map_comp]
    have h := conditionalEntropy_map_fst_ge
      (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)), q.2.1.1 q.2.2))
      Prod.snd
    simpa only [PMF.map_comp, Function.comp_def] using h
  -- Step 2: Condition on `T`, use independence of `ρ` and `Y` (Conditional independence given
  -- subset size) and the chain rule
  -- on `T` to get `H(W | T, msg Y, ρ, Y(<ρ)) = (1/t) * H(Y | T, msg Y)`.
  have hstep2 :
      conditionalEntropy (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)),
          q.2.1.1 q.2.2)) =
        conditionalEntropy (J.map fun q => ((q.1, msg q.2.1), q.2.1)) / (t : ℝ) := by
    have hL_law :
        (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)), q.2.1.1 q.2.2)) =
          (uniformOfFintype (SubsetCard (2 * m) t)).bind fun T =>
            ((fixedSizeRhoDist m t htpos T).bind fun i =>
              ((fixedSizeYDist m t ht_lo T).map fun Y =>
                ((msg Y, stringPrefix Y.1 i), Y.1 i)).map fun r => ((i, r.1), r.2)).map
              fun z => ((T, (z.1.2.1, z.1.1, z.1.2.2)), z.2) := by
      simp only [J, fixedSizeJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext T
      -- Swap independent `Y` and `ρ` draws (Conditional independence given subset size).
      ext ⟨⟨T', ⟨mval, ρ', pref⟩⟩, w⟩
      simp only [PMF.bind_apply, PMF.map_apply]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun i => tsum_congr fun Y => ?_
      split_ifs <;> ring
    -- Re-index `((T, (m, ρ, pref)), w)` cleanly via `((T, (ρ, (m, pref))), w)`.
    have hL_inj :
        conditionalEntropy (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)),
            q.2.1.1 q.2.2)) =
          ∑ T : SubsetCard (2 * m) t,
            ((uniformOfFintype (SubsetCard (2 * m) t)) T).toReal *
              ((t : ℝ)⁻¹ * ∑ i ∈ T.1,
                conditionalEntropy ((fixedSizeYDist m t ht_lo T).map fun Y =>
                  ((msg Y, stringPrefix Y.1 i), Y.1 i))) := by
      have hre :
          (J.map fun q => ((q.1, (msg q.2.1, q.2.2, stringPrefix q.2.1.1 q.2.2)),
              q.2.1.1 q.2.2)) =
            ((uniformOfFintype (SubsetCard (2 * m) t)).bind fun T =>
              ((fixedSizeRhoDist m t htpos T).bind fun i =>
                ((fixedSizeYDist m t ht_lo T).map fun Y =>
                  ((msg Y, stringPrefix Y.1 i), Y.1 i)).map fun r => ((i, r.1), r.2)).map
                fun z => ((T, z.1), z.2)).map
              (fun p => ((p.1.1, (p.1.2.2.1, p.1.2.1, p.1.2.2.2)), p.2)) := by
        rw [hL_law]
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hinj_re : Function.Injective
          (fun x : SubsetCard (2 * m) t × (Fin (2 * m) × (μ × (Fin (2 * m) → Option Bool))) =>
            (x.1, (x.2.2.1, x.2.1, x.2.2.2))) := by
        intro a b hab
        rcases a with ⟨Ta, ⟨ia, ⟨ma, pa⟩⟩⟩
        rcases b with ⟨Tb, ⟨ib, ⟨mb, pb⟩⟩⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      rw [hre, conditionalEntropy_map_fst_injective _ hinj_re, conditionalEntropy_bind_fst_pair]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      rw [conditionalEntropy_bind_fst_pair, Finset.mul_sum]
      calc ∑ i : Fin (2 * m), (fixedSizeRhoDist m t htpos T i).toReal *
              conditionalEntropy ((fixedSizeYDist m t ht_lo T).map fun Y =>
                ((msg Y, stringPrefix Y.1 i), Y.1 i))
          = ∑ i : Fin (2 * m), if i ∈ T.1 then
              (t : ℝ)⁻¹ * conditionalEntropy ((fixedSizeYDist m t ht_lo T).map fun Y =>
                ((msg Y, stringPrefix Y.1 i), Y.1 i)) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [fixedSizeRhoDist, uniformOfFinset_apply, T.2]
            split_ifs
            · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
            · simp
        _ = ∑ i ∈ T.1, (t : ℝ)⁻¹ *
              conditionalEntropy ((fixedSizeYDist m t ht_lo T).map fun Y =>
                ((msg Y, stringPrefix Y.1 i), Y.1 i)) := by
            rw [← Finset.sum_filter, show (Finset.univ.filter (· ∈ T.1)) = T.1 by ext i; simp]
    have hR_law :
        conditionalEntropy (J.map fun q => ((q.1, msg q.2.1), q.2.1)) =
          ∑ T : SubsetCard (2 * m) t,
            ((uniformOfFintype (SubsetCard (2 * m) t)) T).toReal *
              conditionalEntropy ((fixedSizeYDist m t ht_lo T).map fun Y => (msg Y, Y)) := by
      have hlawR :
          (J.map fun q => ((q.1, msg q.2.1), q.2.1)) =
            (uniformOfFintype (SubsetCard (2 * m) t)).bind fun T =>
              ((fixedSizeYDist m t ht_lo T).map fun Y => (msg Y, Y)).map
                fun q => ((T, q.1), q.2) := by
        simp only [J, fixedSizeJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext T; congr 1; funext Y
        exact PMF.map_const _ _
      rw [hlawR, conditionalEntropy_bind_fst_pair]
    rw [hL_inj, hR_law, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTsupp : ∀ Y ∈ (fixedSizeYDist m t ht_lo T).support, (subsetOfBalanced Y).1 ⊆ T.1 := by
      intro Y hY
      rw [PMF.mem_support_iff, fixedSizeYDist_apply] at hY
      by_contra h
      exact hY (ite_eq_right h)
    rw [conditionalEntropy_eq_sum_prefix_of_support_subset T
      (fixedSizeYDist m t ht_lo T) hTsupp msg]
    ring
  -- Step 3: Chain rule `H(Y | T) = H(msg Y | T) + H(Y | T, msg Y) ≤ H(msg Y) + H(Y | T, msg Y)`.
  have hstep3 :
      Real.logb 2 (t.choose m) ≤
        entropy (D.map fun p => msg p.1) +
          conditionalEntropy (J.map fun q => ((q.1, msg q.2.1), q.2.1)) := by
    have hchain := conditionalEntropy_eq_add_of_deterministic J Prod.fst (fun q => q.2.1) msg
    rw [fixedSizeJointDist_entropy_Y_given_T m hm t ht_lo ht_hi] at hchain
    have hcond :
        conditionalEntropy (J.map fun q => (q.1, msg q.2.1)) ≤
          entropy (D.map fun p => msg p.1) := by
      have h := conditionalEntropy_le_entropy_map_snd (J.map fun q => (q.1, msg q.2.1))
      simpa only [PMF.map_comp, Function.comp_def, ← hJ_snd] using h
    linarith
  rw [div_le_iff₀ htR]
  have hcomb : conditionalEntropy (J.map fun q => ((q.1, msg q.2.1), q.2.1)) ≤
      (t : ℝ) * conditionalEntropy (D.map fun p =>
        ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
    have h1 := mul_le_mul_of_nonneg_left hstep1 htR.le
    rw [hstep2, mul_div_cancel₀ _ htR.ne'] at h1
    exact h1
  linarith

/-! ### Exact two-point mixture `𝒟'_θ` and biased index entropy lower bounds -/

/-- Auxiliary combinatorial entropy gap bound for `t ∈ [m + 1, 2m]`:
`H₂(m / t) - log₂ C(t, m) / t ≤ log₂(9 * (2m) / 4) / (2m)`. -/
private theorem single_size_entropy_gap_le {m t : ℕ} (hm : 2 ≤ m) (ht_lo : m + 1 ≤ t)
    (ht_hi : t ≤ 2 * m) :
    binEntropyBits ((m : ℝ) / t) - Real.logb 2 (t.choose m) / (t : ℝ) ≤
      Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htmR : (0 : ℝ) < (t : ℝ) - m := by
    have : (m : ℝ) < t := by exact_mod_cast (by omega : m < t)
    linarith
  have hst := choose_lower_bound_nine (p := t) (q := m) (by omega) (by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((t : ℝ) * binEntropyBits ((m : ℝ) / t)) := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt ((t : ℝ) / (9 * m * (t - m))) := by positivity
  have hlog_st := Real.logb_le_logb_of_le one_lt_two (mul_pos hpow_pos hsq_pos) hst
  have hlog_sqrt :
      Real.logb 2 (Real.sqrt ((t : ℝ) / (9 * m * (t - m)))) =
        Real.logb 2 ((t : ℝ) / (9 * m * (t - m))) / 2 := by
    rw [Real.logb, Real.log_sqrt (by positivity), div_right_comm, ← Real.logb]
  rw [Real.logb_mul hpow_pos.ne' hsq_pos.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num), hlog_sqrt] at hlog_st
  -- Note: `9 * m * (t - m) / t ≤ 9 * m / 2 = (9 / 4) * (2m)`.
  have hratio : (9 * (m : ℝ) * (t - m)) / t ≤ (9 / 4 : ℝ) * (2 * (m : ℝ)) := by
    have h2m : (t : ℝ) ≤ 2 * m := by exact_mod_cast ht_hi
    rw [div_le_iff₀ htR]
    nlinarith
  have hlog_inv :
      -(Real.logb 2 ((t : ℝ) / (9 * m * (t - m))) / 2) =
        Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / 2 := by
    rw [Real.logb_div htR.ne' (by positivity), Real.logb_div (by positivity) htR.ne']
    ring
  have hlog_le :
      Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) ≤ Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
  have hnum_nonneg : 0 ≤ Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) := by
    refine Real.logb_nonneg one_lt_two ?_
    have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 :
      binEntropyBits ((m : ℝ) / t) - Real.logb 2 (t.choose m) / (t : ℝ) ≤
        Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / (2 * (t : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hlog_st htR.le
    rw [add_div, mul_div_cancel_left₀ _ htR.ne'] at hdiv
    have hneg : -(Real.logb 2 ((t : ℝ) / (9 * m * (t - m))) / 2 / (t : ℝ)) =
        Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / (2 * (t : ℝ)) := by
      calc -(Real.logb 2 ((t : ℝ) / (9 * m * (t - m))) / 2 / (t : ℝ))
          = (-(Real.logb 2 ((t : ℝ) / (9 * m * (t - m))) / 2)) / (t : ℝ) := by ring
        _ = (Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / 2) / (t : ℝ) := by rw [hlog_inv]
        _ = Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / (2 * (t : ℝ)) := by ring
    linarith
  have h2 :
      Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / (2 * (t : ℝ)) ≤
        Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) := by
    calc Real.logb 2 ((9 * (m : ℝ) * (t - m)) / t) / (2 * (t : ℝ))
        ≤ Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (t : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nonneg (by positivity) (by
            have : (m : ℝ) ≤ t := by exact_mod_cast (by omega : m ≤ t)
            linarith)
  exact h1.trans h2

/-- Pure real-analytic entropy gap bound for the two-point mixture between `t₀` and `t₁ = t₀ + 1`:
`H₂(x) - (p * log₂ C(t₀, m) / t₀ + q * log₂ C(t₁, m) / t₁) ≤ log₂(2m) / m`. -/
private theorem mixture_entropy_gap_le {m t₀ : ℕ} (hm : 1 ≤ m)
    (ht₀_ge_m : m ≤ t₀) (ht₁_le_2m : t₀ + 1 ≤ 2 * m)
    {x p q : ℝ} (hx_pos : 0 < x) (hx_lt : x < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq_def : q = 1 - p)
    (hx₁_lt_x : (m : ℝ) / ((t₀ + 1 : ℕ) : ℝ) < x)
    (hx_le_x₀ : x ≤ (m : ℝ) / (t₀ : ℝ))
    (hconv : p * ((m : ℝ) / (t₀ : ℝ)) + q * ((m : ℝ) / ((t₀ + 1 : ℕ) : ℝ)) = x) :
    binEntropyBits x -
        (p * (Real.logb 2 (t₀.choose m) / (t₀ : ℝ)) +
          q * (Real.logb 2 ((t₀ + 1).choose m) / ((t₀ + 1 : ℕ) : ℝ))) ≤
      Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast (by omega : 0 < t₀)
  have ht₁_pos : (0 : ℝ) < ((t₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t₀ + 1)
  set x₀ : ℝ := (m : ℝ) / t₀ with hx₀_def
  set x₁ : ℝ := (m : ℝ) / ((t₀ + 1 : ℕ) : ℝ) with hx₁_def
  rcases Nat.eq_or_lt_of_le ht₀_ge_m with hm_eq_t₀ | hm_lt_t₀
  · have ht₀_eq : t₀ = m := hm_eq_t₀.symm
    have hx_eq : x = 1 - q / ((m : ℝ) + 1) := by
      have hx₀_1 : x₀ = 1 := by rw [hx₀_def, ht₀_eq, div_self hmR.ne']
      have hx₁_val : x₁ = (m : ℝ) / ((m : ℝ) + 1) := by
        rw [hx₁_def, ht₀_eq, Nat.cast_add, Nat.cast_one]
      have hp_eq : p = 1 - q := by linarith
      rw [← hconv, hx₀_1, hx₁_val, hp_eq]
      field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']
      ring
    have hchoose₀ : Real.logb 2 (t₀.choose m) = 0 := by
      rw [ht₀_eq, Nat.choose_self, Nat.cast_one, Real.logb_one]
    have hchoose₁ : (((t₀ + 1).choose m : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [ht₀_eq, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
    rw [hx_eq, hchoose₀, zero_div, mul_zero, zero_add, hchoose₁, ht₀_eq, Nat.cast_add, Nat.cast_one]
    simpa only [← mul_div_assoc] using binEntropyBits_endpoint_gap_le hm hq0 hq1
  · have hm2 : 2 ≤ m := by omega
    have hgap₀ := single_size_entropy_gap_le hm2 hm_lt_t₀ (by omega)
    have hgap₁ := single_size_entropy_gap_le hm2 (by omega : m + 1 ≤ t₀ + 1) ht₁_le_2m
    have hx₀0 : 0 < x₀ := by positivity
    have hx₀1 : x₀ < 1 := (div_lt_one ht₀_pos).2 (by exact_mod_cast hm_lt_t₀)
    have hx₁0 : 0 < x₁ := by positivity
    have hx₁1 : x₁ < 1 := (div_lt_one ht₁_pos).2 (by exact_mod_cast (by omega : m < t₀ + 1))
    have hconc := binEntropy_concavity_gap_le hx₀0 hx₀1 hx₁0 hx₁1 hp0 hp1
    have hconv_eq : p * x₀ + (1 - p) * x₁ = x := by rw [← hq_def]; exact hconv
    simp only [hconv_eq] at hconc
    have hconc_bits :
        binEntropyBits x - (p * binEntropyBits x₀ + q * binEntropyBits x₁) ≤
          (x₀ - x₁) ^ 2 / (4 * x * (1 - x) * Real.log 2) := by
      have h := div_le_div_of_nonneg_right hconc hlog2.le
      rw [sub_div, add_div, mul_div_assoc, mul_div_assoc, div_div, ← hq_def] at h
      simpa only [← binEntropyBits_eq] using h
    have hd_ge : (1 : ℝ) ≤ (t₀ : ℝ) - m := by
      have : (m : ℝ) + 1 ≤ t₀ := by exact_mod_cast hm_lt_t₀
      linarith
    have hdiff_eq : x₀ - x₁ = (m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ)) := by
      rw [hx₀_def, hx₁_def, Nat.cast_add, Nat.cast_one]
      field_simp [ht₀_pos.ne', (by positivity : (0 : ℝ) < (t₀ : ℝ) + 1).ne']
      ring
    have hx1x_ge : (m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ)) ≤ x * (1 - x) := by
      have h1x_ge : ((t₀ : ℝ) - m) / (t₀ : ℝ) ≤ 1 - x := by
        have : 1 - x₀ = ((t₀ : ℝ) - m) / (t₀ : ℝ) := by
          rw [hx₀_def]; field_simp [ht₀_pos.ne']
        linarith
      have h1x_ge' : 1 / (t₀ : ℝ) ≤ 1 - x :=
        (div_le_div_of_nonneg_right hd_ge ht₀_pos.le).trans h1x_ge
      calc (m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))
          = x₁ * (1 / (t₀ : ℝ)) := by rw [hx₁_def]; ring
        _ ≤ x * (1 - x) := mul_le_mul hx₁_lt_x.le h1x_ge' (by positivity) hx_pos.le
    have hquad : (x₀ - x₁) ^ 2 / (4 * x * (1 - x) * Real.log 2) ≤
        1 / (4 * (m : ℝ) * Real.log 2) := by
      rw [hdiff_eq]
      have hden_pos : 0 < 4 * x * (1 - x) * Real.log 2 := by
        have : 0 < 1 - x := by linarith
        positivity
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : ((m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) ^ 2 * (4 * (m : ℝ) * Real.log 2) =
          ((m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) *
            (((m : ℝ) ^ 2 / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) * (4 * Real.log 2)) := by ring
      have hm2_le : (m : ℝ) ^ 2 / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos ht₀_pos ht₁_pos), sq]
        have hm_le_t₀ : (m : ℝ) ≤ t₀ := by exact_mod_cast ht₀_ge_m
        have hm_le_t₁ : (m : ℝ) ≤ ((t₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ t₀ + 1)
        exact mul_le_mul hm_le_t₀ hm_le_t₁ hmR.le ht₀_pos.le
      calc ((m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) ^ 2 * (4 * (m : ℝ) * Real.log 2)
          = ((m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) *
              (((m : ℝ) ^ 2 / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) * (4 * Real.log 2)) := h1
        _ ≤ ((m : ℝ) / ((t₀ : ℝ) * ((t₀ + 1 : ℕ) : ℝ))) * (1 * (4 * Real.log 2)) := by gcongr
        _ ≤ (x * (1 - x)) * (1 * (4 * Real.log 2)) := by gcongr
        _ = 1 * (4 * x * (1 - x) * Real.log 2) := by ring
    have hfinal_num :
        Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) +
          1 / (4 * (m : ℝ) * Real.log 2) ≤
        Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
      have he_le : Real.exp 1 ≤ (16 / 9 : ℝ) ^ (2 : ℕ) := by
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.log (16 / 9) := by
        have h := Real.log_le_log (Real.exp_pos 1) he_le
        rw [Real.log_exp, Real.log_pow] at h
        norm_num at h
        linarith
      have h4_le : (4 : ℝ) ≤ 2 * (m : ℝ) := by
        have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      have hlog4 : Real.log (9 / 4 : ℝ) + 1 / 2 ≤ Real.log (2 * (m : ℝ)) := by
        have hmul : Real.log (9 / 4 : ℝ) + Real.log (16 / 9 : ℝ) = Real.log 4 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hle4 := Real.log_le_log (by norm_num) h4_le
        linarith
      have hlog_prod :
          Real.log ((9 / 4 : ℝ) * (2 * (m : ℝ))) =
            Real.log (9 / 4 : ℝ) + Real.log (2 * (m : ℝ)) :=
        Real.log_mul (by norm_num) (by positivity)
      rw [Real.logb, Real.logb, hlog_prod]
      have hden : (0 : ℝ) < 4 * (m : ℝ) * Real.log 2 := by positivity
      rw [show (Real.log (9 / 4 : ℝ) + Real.log (2 * (m : ℝ))) / Real.log 2 / (2 * (m : ℝ)) +
          1 / (4 * (m : ℝ) * Real.log 2) =
          (2 * Real.log (9 / 4 : ℝ) + 2 * Real.log (2 * (m : ℝ)) + 1) /
            (4 * (m : ℝ) * Real.log 2) by field_simp [hmR.ne', hlog2.ne']; ring,
        show Real.log (2 * (m : ℝ)) / Real.log 2 / (m : ℝ) =
          (4 * Real.log (2 * (m : ℝ))) / (4 * (m : ℝ) * Real.log 2) by
            field_simp [hmR.ne', hlog2.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have havg_gap :
        p * (binEntropyBits x₀ - Real.logb 2 (t₀.choose m) / (t₀ : ℝ)) +
        q * (binEntropyBits x₁ - Real.logb 2 ((t₀ + 1).choose m) / ((t₀ + 1 : ℕ) : ℝ)) ≤
          Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) := by
      have h0 := mul_le_mul_of_nonneg_left hgap₀ hp0
      have h1 := mul_le_mul_of_nonneg_left hgap₁ hq0
      have hpq1 : p + q = 1 := by linarith
      calc p * (binEntropyBits x₀ - Real.logb 2 (t₀.choose m) / (t₀ : ℝ)) +
            q * (binEntropyBits x₁ - Real.logb 2 ((t₀ + 1).choose m) / ((t₀ + 1 : ℕ) : ℝ))
          ≤ p * (Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ))) +
            q * (Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ))) := add_le_add h0 h1
        _ = (p + q) * (Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ))) := by ring
        _ = Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) := by rw [hpq1, one_mul]
    linarith

/-- Core non-negative `θ` case of Augmented Biased Index (Biased index entropy lower bound). -/
private theorem augmented_biased_index_entropy_lower_bound_nonneg {μ : Type*} [Finite μ]
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : BalancedString m → μ) :
    let D := biasedIndexDist m hm θ (by linarith) hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (2 * (m : ℝ))) * (entropy (D.map fun p => msg p.1) + Real.logb 2 (2 * (m : ℝ))) ≤
      conditionalEntropy (D.map fun p => ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
  intro D
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2m_ge : (1 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ)) := by
    have h2le : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) h2le
  -- Case 1: `θ = 1/2` (trivial since `H₂(1) = 0`).
  rcases hθ1.eq_or_lt with rfl | hθ_lt_half
  · have hH : binEntropyBits (1 / 2 + 1 / 2) = 0 := by norm_num [binEntropyBits_one]
    rw [hH]
    have h1 : 0 ≤ entropy (D.map fun p => msg p.1) := entropy_nonneg _
    have h2 : 0 ≤ conditionalEntropy (D.map fun p =>
        ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := conditionalEntropy_nonneg _
    have h3 : 0 ≤ (2 / (2 * (m : ℝ))) * (entropy (D.map fun p => msg p.1) +
        Real.logb 2 (2 * (m : ℝ))) := by positivity
    linarith
  -- Case 2: `θ = 0` (exact integer size `t = 2 * m`).
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · have hfix := fixedSize_augmented_biased_index_lower_bound m hm (2 * m) (by omega) le_rfl msg
    dsimp only at hfix
    have hθeq : (m : ℝ) / ((2 * m : ℕ) : ℝ) - 1 / 2 = 0 := by
      push_cast; field_simp [hmR.ne']; ring
    have hDeq : biasedIndexDist m hm ((m : ℝ) / ((2 * m : ℕ) : ℝ) - 1 / 2)
        (by rw [hθeq]; norm_num) (by rw [hθeq]; norm_num) = D := by
      congr 1
    rw [hDeq] at hfix
    have hbound :
        binEntropyBits (1 / 2 + 0) - Real.logb 2 ((2 * m).choose m) / ((2 * m : ℕ) : ℝ) ≤
          Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
      rcases Nat.eq_or_lt_of_le hm with rfl | hm2
      · simp only [add_zero, binEntropyBits_half, Nat.mul_one, Nat.choose_succ_self_right,
          Nat.cast_ofNat, Nat.cast_one, div_one]
        norm_num
      · have hg := single_size_entropy_gap_le hm2 (t := 2 * m) (by omega) le_rfl
        have hmt : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 + 0 := by
          push_cast; field_simp [hmR.ne']; ring
        rw [hmt] at hg
        have h94 : (9 / 4 : ℝ) * (2 * (m : ℝ)) ≤ (2 * (m : ℝ)) ^ (2 : ℕ) := by
          have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          nlinarith
        have hlog94 : Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) ≤
            2 * Real.logb 2 (2 * (m : ℝ)) := by
          calc Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ)))
              ≤ Real.logb 2 ((2 * (m : ℝ)) ^ (2 : ℕ)) :=
                Real.logb_le_logb_of_le one_lt_two (by positivity) h94
            _ = 2 * Real.logb 2 (2 * (m : ℝ)) := by
                rw [Real.logb_pow]; norm_num
        have hdiv : Real.logb 2 ((9 / 4 : ℝ) * (2 * (m : ℝ))) / (2 * (m : ℝ)) ≤
            Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hmR]
          nlinarith
        exact hg.trans hdiv
    have hent_nonneg : 0 ≤ entropy (D.map fun p => msg p.1) := entropy_nonneg _
    have hcoeff : entropy (D.map fun p => msg p.1) / ((2 * m : ℕ) : ℝ) ≤
        (2 / (2 * (m : ℝ))) * entropy (D.map fun p => msg p.1) := by
      push_cast
      rw [div_eq_mul_inv, show (2 / (2 * (m : ℝ))) = (m : ℝ)⁻¹ by field_simp [hmR.ne']]
      have : (2 * (m : ℝ))⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmR (by linarith)
      nlinarith
    have hsimp : (2 / (2 * (m : ℝ))) * (entropy (D.map fun p => msg p.1) +
        Real.logb 2 (2 * (m : ℝ))) =
        (2 / (2 * (m : ℝ))) * entropy (D.map fun p => msg p.1) +
          Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
      field_simp [hmR.ne']
    rw [hsimp]
    have hsub_fix : Real.logb 2 ((2 * m).choose m) / ((2 * m : ℕ) : ℝ) -
        entropy (D.map fun p => msg p.1) / ((2 * m : ℕ) : ℝ) ≤
        conditionalEntropy (D.map fun p =>
          ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
      rwa [sub_div] at hfix
    linarith
  -- Case 3: `0 < θ < 1/2`, so `x := 1/2 + θ ∈ (1/2, 1)`.
  set x : ℝ := 1 / 2 + θ with hx_def
  have hx_gt : (1 / 2 : ℝ) < x := by linarith
  have hx_lt : x < 1 := by linarith
  have hx_pos : 0 < x := by linarith
  set t₀ : ℕ := Nat.floor ((m : ℝ) / x) with ht₀_def
  set t₁ : ℕ := t₀ + 1 with ht₁_def
  have ht₀_le_real : (t₀ : ℝ) ≤ (m : ℝ) / x := Nat.floor_le (by positivity)
  have hreal_lt_t₁ : (m : ℝ) / x < (t₁ : ℝ) := by
    rw [ht₁_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hm_lt_mx : (m : ℝ) < (m : ℝ) / x := (lt_div_iff₀ hx_pos).2 (by nlinarith)
  have hmx_lt_2m : (m : ℝ) / x < 2 * (m : ℝ) := (div_lt_iff₀ hx_pos).2 (by nlinarith)
  have ht₀_ge_m : m ≤ t₀ := Nat.le_floor hm_lt_mx.le
  have ht₁_le_2m : t₁ ≤ 2 * m := by
    have : t₀ < 2 * m := by
      exact_mod_cast lt_of_le_of_lt ht₀_le_real hmx_lt_2m
    omega
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast (by omega : 0 < t₀)
  have ht₁_pos : (0 : ℝ) < t₁ := by exact_mod_cast (by omega : 0 < t₁)
  set x₀ : ℝ := (m : ℝ) / t₀ with hx₀_def
  set x₁ : ℝ := (m : ℝ) / t₁ with hx₁_def
  have hx₁_lt_x : x₁ < x := by
    rw [hx₁_def, div_lt_iff₀ ht₁_pos]
    have := (div_lt_iff₀ hx_pos).1 hreal_lt_t₁
    linarith
  have hx_le_x₀ : x ≤ x₀ := by
    rw [hx₀_def, le_div_iff₀ ht₀_pos]
    have := (le_div_iff₀ hx_pos).1 ht₀_le_real
    linarith
  have hx₀_gt_x₁ : 0 < x₀ - x₁ := by linarith
  set p : ℝ := (x - x₁) / (x₀ - x₁) with hp_def
  set q : ℝ := 1 - p with hq_def
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hx₀_gt_x₁.le
  have hp1 : p ≤ 1 := (div_le_one hx₀_gt_x₁).2 (by linarith)
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hconv : p * x₀ + q * x₁ = x := by
    rw [hq_def, hp_def]
    field_simp [hx₀_gt_x₁.ne']
    ring
  -- Build the two-point convex mixture of `D₀ = 𝒟_{x₀ - 1/2}` and `D₁ = 𝒟_{x₁ - 1/2}`.
  let hθ₀0 : -(1 / 2 : ℝ) ≤ x₀ - 1 / 2 := by
    have : (0 : ℝ) ≤ x₀ := by positivity
    linarith
  let hθ₀1 : x₀ - 1 / 2 ≤ 1 / 2 := by
    have : x₀ ≤ 1 := (div_le_one ht₀_pos).2 (by exact_mod_cast ht₀_ge_m)
    linarith
  let hθ₁0 : -(1 / 2 : ℝ) ≤ x₁ - 1 / 2 := by
    have : (0 : ℝ) ≤ x₁ := by positivity
    linarith
  let hθ₁1 : x₁ - 1 / 2 ≤ 1 / 2 := by
    have : x₁ ≤ 1 := (div_le_one ht₁_pos).2 (by exact_mod_cast (by omega : m ≤ t₁))
    linarith
  let D₀ := biasedIndexDist m hm (x₀ - 1 / 2) hθ₀0 hθ₀1
  let D₁ := biasedIndexDist m hm (x₁ - 1 / 2) hθ₁0 hθ₁1
  let coinP : PMF Bool :=
    PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal q) (by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        ← ENNReal.ofReal_add hp0 hq0, show p + q = 1 by rw [hq_def]; ring, ENNReal.ofReal_one])
  have hmix : coinP.bind (fun b => if b then D₀ else D₁) = D := by
    ext ⟨Y, ρ⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [coinP, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0]
    simp only [D₀, D₁, D, biasedIndexDist_apply]
    have hθconv : p * (x₀ - 1 / 2) + q * (x₁ - 1 / 2) = θ := by
      have : p + q = 1 := by rw [hq_def]; ring
      linarith
    cases h : Y.1 ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : p + q = 1 := by rw [hq_def]; ring
      have hnum : p * (1 - 2 * (x₀ - 1 / 2)) + q * (1 - 2 * (x₁ - 1 / 2)) = 1 - 2 * θ := by
        linarith
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum]
    · simp only [↓reduceIte]
      have : p + q = 1 := by rw [hq_def]; ring
      have hnum : p * (1 + 2 * (x₀ - 1 / 2)) + q * (1 + 2 * (x₁ - 1 / 2)) = 1 + 2 * θ := by
        linarith
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum]
  -- Apply fixed-size lower bound to `t₀` and `t₁`.
  have hfix₀ := fixedSize_augmented_biased_index_lower_bound m hm t₀ ht₀_ge_m (by omega) msg
  have hfix₁ := fixedSize_augmented_biased_index_lower_bound m hm t₁ (by omega) ht₁_le_2m msg
  -- Combine conditional entropy of target via `sum_mul_conditionalEntropy_le_bind`.
  have htarget_mix :
      p * conditionalEntropy (D₀.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) +
      q * conditionalEntropy (D₁.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) ≤
        conditionalEntropy (D.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2),
          r.1.1 r.2)) := by
    have h := sum_mul_conditionalEntropy_le_bind coinP
      (fun b => (if b then D₀ else D₁).map fun r =>
        ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2))
    rw [Fintype.sum_bool] at h
    simp only [coinP, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0] at h
    have hbind_map :
        (coinP.bind fun b =>
          (if b then D₀ else D₁).map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) =
        D.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2) := by
      rw [← hmix, PMF.map_bind]
    rwa [hbind_map] at h
  -- Combine message entropy via `sum_mul_entropy_le_entropy_bind`.
  have hmsg_mix :
      p * entropy (D₀.map fun r => msg r.1) + q * entropy (D₁.map fun r => msg r.1) ≤
        entropy (D.map fun r => msg r.1) := by
    have h := sum_mul_entropy_le_entropy_bind coinP
      (fun b => (if b then D₀ else D₁).map fun r => msg r.1)
    rw [Fintype.sum_bool] at h
    simp only [coinP, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0] at h
    have hbind_map :
        (coinP.bind fun b => (if b then D₀ else D₁).map fun r => msg r.1) =
          D.map fun r => msg r.1 := by
      rw [← hmix, PMF.map_bind]
    rwa [hbind_map] at h
  have hmsg_scaled :
      p * (entropy (D₀.map fun r => msg r.1) / (t₀ : ℝ)) +
      q * (entropy (D₁.map fun r => msg r.1) / (t₁ : ℝ)) ≤
        (2 / (2 * (m : ℝ))) * entropy (D.map fun r => msg r.1) := by
    have hm_le_t₀ : (m : ℝ) ≤ t₀ := by exact_mod_cast ht₀_ge_m
    have hm_le_t₁ : (m : ℝ) ≤ t₁ := by exact_mod_cast (by omega : m ≤ t₁)
    have h0 : entropy (D₀.map fun r => msg r.1) / (t₀ : ℝ) ≤
        entropy (D₀.map fun r => msg r.1) / (m : ℝ) :=
      div_le_div_of_nonneg_left (entropy_nonneg _) hmR hm_le_t₀
    have h1 : entropy (D₁.map fun r => msg r.1) / (t₁ : ℝ) ≤
        entropy (D₁.map fun r => msg r.1) / (m : ℝ) :=
      div_le_div_of_nonneg_left (entropy_nonneg _) hmR hm_le_t₁
    have h2 : p * (entropy (D₀.map fun r => msg r.1) / (m : ℝ)) +
        q * (entropy (D₁.map fun r => msg r.1) / (m : ℝ)) =
        (p * entropy (D₀.map fun r => msg r.1) +
          q * entropy (D₁.map fun r => msg r.1)) / (m : ℝ) := by
      ring
    have h3 : (2 / (2 * (m : ℝ))) * entropy (D.map fun r => msg r.1) =
        entropy (D.map fun r => msg r.1) / (m : ℝ) := by
      field_simp [hmR.ne']
    rw [h3]
    have h4 := div_le_div_of_nonneg_right hmsg_mix hmR.le
    have hp0' := mul_le_mul_of_nonneg_left h0 hp0
    have hq0' := mul_le_mul_of_nonneg_left h1 hq0
    linarith only [hp0', hq0', h2, h4]
  -- Key combinatorial inequality:
  -- `binEntropyBits x - (p * log₂ C(t₀, m) / t₀ + q * log₂ C(t₁, m) / t₁) ≤ log₂(2m) / m`.
  have htotal_gap :
      binEntropyBits x -
        (p * (Real.logb 2 (t₀.choose m) / (t₀ : ℝ)) +
         q * (Real.logb 2 (t₁.choose m) / (t₁ : ℝ))) ≤
        Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
    have ht₁_eq : t₁ = t₀ + 1 := ht₁_def
    rw [ht₁_eq]
    exact mixture_entropy_gap_le hm ht₀_ge_m ht₁_le_2m hx_pos hx_lt hp0 hp1 hq_def
      (by simpa only [ht₁_def] using hx₁_lt_x) hx_le_x₀
      (by simpa only [hx₀_def, hx₁_def, ht₁_def] using hconv)
  -- Put everything together!
  have hfix₀' : Real.logb 2 (t₀.choose m) / (t₀ : ℝ) -
      entropy (D₀.map fun r => msg r.1) / (t₀ : ℝ) ≤
      conditionalEntropy (D₀.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) := by
    dsimp only at hfix₀
    simpa only [sub_div] using hfix₀
  have hfix₁' : Real.logb 2 (t₁.choose m) / (t₁ : ℝ) -
      entropy (D₁.map fun r => msg r.1) / (t₁ : ℝ) ≤
      conditionalEntropy (D₁.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) := by
    dsimp only at hfix₁
    simpa only [sub_div] using hfix₁
  have hcomb_fix :
      (p * (Real.logb 2 (t₀.choose m) / (t₀ : ℝ)) + q * (Real.logb 2 (t₁.choose m) / (t₁ : ℝ))) -
        (p * (entropy (D₀.map fun r => msg r.1) / (t₀ : ℝ)) +
         q * (entropy (D₁.map fun r => msg r.1) / (t₁ : ℝ))) ≤
      conditionalEntropy (D.map fun r => ((msg r.1, r.2, stringPrefix r.1.1 r.2), r.1.1 r.2)) := by
    have h0 := mul_le_mul_of_nonneg_left hfix₀' hp0
    have h1 := mul_le_mul_of_nonneg_left hfix₁' hq0
    linarith only [h0, h1, htarget_mix]
  have hsimp : (2 / (2 * (m : ℝ))) * (entropy (D.map fun r => msg r.1) +
      Real.logb 2 (2 * (m : ℝ))) =
      (2 / (2 * (m : ℝ))) * entropy (D.map fun r => msg r.1) +
        Real.logb 2 (2 * (m : ℝ)) / (m : ℝ) := by
    field_simp [hmR.ne']
  rw [hsimp]
  linarith only [htotal_gap, hmsg_scaled, hcomb_fix]

/-- **Augmented Biased Index Lower Bound**: for every `m ≥ 1` (string length `n = 2m`), every
real bias `θ ∈ [-1/2, 1/2]`, and every finite-valued message function `msg : BalancedString m → μ`,
`H(Y(ρ) | msg Y, ρ, Y(<ρ)) ≥ H₂(1/2 + θ) - (2 / (2m)) * (H(msg Y) + log₂(2m))`. -/
theorem augmented_biased_index_entropy_lower_bound {μ : Type*} [Finite μ]
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : BalancedString m → μ) :
    let D := biasedIndexDist m hm θ hθ0 hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (2 * (m : ℝ))) * (entropy (D.map fun p => msg p.1) + Real.logb 2 (2 * (m : ℝ))) ≤
      conditionalEntropy (D.map fun p => ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
  by_cases hθ : 0 ≤ θ
  · exact augmented_biased_index_entropy_lower_bound_nonneg m hm θ hθ hθ1 msg
  · -- Symmetry reduction `θ < 0 ↦ -θ > 0` via `flipBalanced`.
    push Not at hθ
    have hneg0 : 0 ≤ -θ := by linarith
    have hneg1 : -θ ≤ 1 / 2 := by linarith
    have hbase := augmented_biased_index_entropy_lower_bound_nonneg m hm (-θ) hneg0 hneg1
      (fun Y => msg (flipBalanced Y))
    let D := biasedIndexDist m hm θ hθ0 hθ1
    let Dneg := biasedIndexDist m hm (-θ) (by linarith) hneg1
    have hD_eq : Dneg.map (fun p => (flipBalanced p.1, p.2)) = D := by
      simpa only [D, Dneg, neg_neg] using biasedIndexDist_map_flip m hm (-θ) (by linarith) hneg1
    have hmsg_eq : Dneg.map (fun p => msg (flipBalanced p.1)) = D.map (fun p => msg p.1) := by
      rw [← hD_eq]
      simp only [PMF.map_comp, Function.comp_def]
    have hbin_eq : binEntropyBits (1 / 2 + -θ) = binEntropyBits (1 / 2 + θ) := by
      rw [show (1 / 2 : ℝ) + -θ = 1 / 2 - θ by ring, ← binEntropyBits_half_add]
    -- `H(Y(ρ) | msg (flip Y), ρ, Y(<ρ))` under `Dneg` equals `H(Y(ρ) | msg Y, ρ, Y(<ρ))` under `D`.
    let flipPref : (Fin (2 * m) → Option Bool) → (Fin (2 * m) → Option Bool) :=
      fun f j => (f j).map (!·)
    have hflip_inj : Function.Injective
        (fun x : μ × Fin (2 * m) × (Fin (2 * m) → Option Bool) =>
          (x.1, x.2.1, flipPref x.2.2)) := by
      intro a b hab
      rcases a with ⟨ma, ia, pa⟩
      rcases b with ⟨mb, ib, pb⟩
      simp only [Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl, hp⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext j
      have hj := congrFun hp j
      cases h1 : pa j <;> cases h2 : pb j <;> simp [flipPref, h1, h2] at hj ⊢
      cases ‹Bool› <;> cases ‹Bool› <;> simp_all
    have hcond_eq :
        conditionalEntropy (Dneg.map fun p =>
            ((msg (flipBalanced p.1), p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) =
          conditionalEntropy (D.map fun p =>
            ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) := by
      have h1 :
          (D.map fun p => ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)) =
            ((Dneg.map fun p =>
              ((msg (flipBalanced p.1), p.2, stringPrefix p.1.1 p.2), p.1.1 p.2)).map
                fun q => ((q.1.1, q.1.2.1, flipPref q.1.2.2), q.2)).map
              fun q => (q.1, !q.2) := by
        rw [← hD_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        congr 1; funext ⟨Y, ρ⟩
        simp only [Function.comp_apply, flipBalanced, flipPref, stringPrefix]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        funext j
        dsimp only [stringPrefix]
        split_ifs <;> rfl
      have hnot_inj : Function.Injective (fun b : Bool => !b) := by
        intro a b h; cases a <;> cases b <;> simp_all
      rw [h1, conditionalEntropy_map_snd_injective _ hnot_inj,
        conditionalEntropy_map_fst_injective _ hflip_inj]
    simpa only [D, Dneg, hmsg_eq, hbin_eq, hcond_eq] using hbase

/-- **Biased index entropy lower bound**: for every `m ≥ 1` (string length `n = 2m`), every real
`θ ∈ [-1/2, 1/2]`, and every deterministic message function `msg : BalancedString m → μ`,
`H(W | M_INDEX, ρ) ≥ H₂(1/2 + θ) - (2 / (2m)) * (H(M_INDEX) + log₂(2m))`. -/
theorem biased_index_entropy_lower_bound {μ : Type*} [Finite μ]
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ0 : -(1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : BalancedString m → μ) :
    let D := biasedIndexDist m hm θ hθ0 hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (2 * (m : ℝ))) * (entropy (D.map fun p => msg p.1) + Real.logb 2 (2 * (m : ℝ))) ≤
      conditionalEntropy (D.map fun p => ((msg p.1, p.2), p.1.1 p.2)) := by
  have haug := augmented_biased_index_entropy_lower_bound m hm θ hθ0 hθ1 msg
  have hdrop := conditionalEntropy_map_fst_ge
    ((biasedIndexDist m hm θ hθ0 hθ1).map fun p =>
      ((msg p.1, p.2, stringPrefix p.1.1 p.2), p.1.1 p.2))
    (fun q => (q.1, q.2.1))
  simp only [PMF.map_comp, Function.comp_def] at hdrop
  exact haug.trans hdrop

end CslibFrontier.Computability.Communication
