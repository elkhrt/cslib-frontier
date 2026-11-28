module

public import CslibFrontier.Computability.PropertyTesting.Tolerant.SparseLinearCode
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial Tolerant Query Lower Bound for a One-Sided Testable Boolean Property

Constructs an explicit PCPP-assisted Boolean property family `pcppProperty` of input sizes
`N = (40 * k)³` built from the 3-local linear code `hardSparseCode k` and its expander-amplified
PCPs of Proximity across `t_k = Nat.log 2 (40 * k) / 2520000` proximity scales.

Proves unconditionally under standard Lean axioms that:

1. `pcppProperty` is one-sided constant-query testable for every proximity parameter `ε > 0`
   (`isOneSidedTestable_pcppProperty`).
2. For every tolerance parameter `0 < δ < 1/4`, no tolerant `(1/4, δ)`-tester for `pcppProperty`
   makes at most `N ^ (1 / 4)` queries on inputs of size `N = (40 * k)³` for all sufficiently
   large `k` (`not_tolerantTester_poly_pcppProperty`,
   `exists_oneSidedTestable_poly_tolerant_lower_bound`).

## Main definitions

* `CslibFrontier.PropertyTesting.Tolerant.pcppLen`,
  `CslibFrontier.PropertyTesting.Tolerant.pcppScales`,
  `CslibFrontier.PropertyTesting.Tolerant.pcppSize`,
  `CslibFrontier.PropertyTesting.Tolerant.pcppCopies`,
  `CslibFrontier.PropertyTesting.Tolerant.PcppInputIdx`,
  `CslibFrontier.PropertyTesting.Tolerant.pcppPropertyOn`,
  `CslibFrontier.PropertyTesting.Tolerant.pcppProperty`.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.pcppPropertyOn_nonempty`.
* `CslibFrontier.PropertyTesting.Tolerant.isOneSidedTestable_pcppProperty`.
* `CslibFrontier.PropertyTesting.Tolerant.not_tolerantTester_poly_pcppProperty`.
* `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTestable_poly_tolerant_lower_bound`.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Cslib.PCP CslibFrontier.PCP.Proximity Finset
open scoped BigOperators

/-! ### PCPP-Assisted Property Layout -/

/-- Base input blocklength `n = 40 * k`. -/
def pcppLen (k : ℕ) : ℕ :=
  40 * k

/-- Number of proximity scales `t_k = Nat.log 2 (40 * k) / 2520000`. -/
def pcppScales (k : ℕ) : ℕ :=
  Nat.log 2 (40 * k) / 2520000

/-- Total input length `N = (40 * k)³`. -/
def pcppSize (k : ℕ) : ℕ :=
  (40 * k) ^ 3

/-- Number of copies `(40 * k - t_k) * (40 * k)` of the base codeword. -/
def pcppCopies (k : ℕ) : ℕ :=
  (40 * k - pcppScales k) * (40 * k)

/-- Structured index type for PCPP-assisted inputs: `inl (i, c)` addresses copy bit `(i, c)` and
`inr (j, r)` addresses PCPP witness bit `r` at scale `j + 1`. -/
abbrev PcppInputIdx (k : ℕ) : Type :=
  (Fin (40 * k) × Fin (pcppCopies k)) ⊕ (Fin (pcppScales k) × Fin ((40 * k) ^ 2))

theorem pcppScales_le_quarter (k : ℕ) : 4 * pcppScales k ≤ 40 * k := by
  unfold pcppScales
  have hlog : Nat.log 2 (40 * k) ≤ 40 * k := Nat.log_le_self 2 (40 * k)
  omega

theorem pcppScales_le (k : ℕ) : pcppScales k ≤ 40 * k := by
  have := pcppScales_le_quarter k
  omega

theorem card_pcppInputIdx (k : ℕ) : Fintype.card (PcppInputIdx k) = pcppSize k := by
  simp only [PcppInputIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : 40 * k * pcppCopies k = (40 * k - pcppScales k) * (40 * k) ^ 2 := by
    unfold pcppCopies
    ring
  rw [h1, ← add_mul, Nat.sub_add_cancel (pcppScales_le k)]
  unfold pcppSize
  ring

theorem pcppSize_strictMono : StrictMono pcppSize := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  unfold pcppSize
  exact Nat.pow_lt_pow_left (by omega) (by omega)

/-- Canonical bijection between `Fin (pcppSize k)` and `PcppInputIdx k`. -/
noncomputable def pcppEquiv (k : ℕ) : Fin (pcppSize k) ≃ PcppInputIdx k :=
  (Fintype.equivFinOfCardEq (card_pcppInputIdx k)).symm

private theorem pcppCopies_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pcppCopies k := by
  have h4 := pcppScales_le_quarter k
  unfold pcppCopies
  have h1 : 0 < 40 * k - pcppScales k := by omega
  have h2 : 0 < 40 * k := by omega
  exact Nat.mul_pos h1 h2

private def pcppIdxZero (k : ℕ) (hk : 1 ≤ k) : Fin (pcppCopies k) :=
  ⟨0, pcppCopies_pos hk⟩

private noncomputable def scalePcp (k : ℕ) (hk : 1 ≤ k) (j : Fin (pcppScales k)) :
    PcpConstraints (40 * k) :=
  let h := exists_pcpOfProximity_hardSparseCode hk (Nat.succ_pos j.val)
    (Nat.succ_le_of_lt j.isLt)
  h.choose.padAuxVars h.choose_spec.2.1

private theorem scalePcp_auxVars (k : ℕ) (hk : 1 ≤ k) (j : Fin (pcppScales k)) :
    (scalePcp k hk j).auxVars = (40 * k) ^ 2 := by
  unfold scalePcp
  simp

private theorem scalePcp_isPcpOfProximity (k : ℕ) (hk : 1 ≤ k) (j : Fin (pcppScales k)) :
    (scalePcp k hk j).IsPcpOfProximity (hardSparseCode k) (1 / ((j.val + 1 : ℕ) : ℝ)) := by
  unfold scalePcp
  exact PcpConstraints.isPcpOfProximity_padAuxVars
    (exists_pcpOfProximity_hardSparseCode hk (Nat.succ_pos j.val)
      (Nat.succ_le_of_lt j.isLt)).choose_spec.1 _

private theorem scalePcp_arity_le (k : ℕ) (hk : 1 ≤ k) (j : Fin (pcppScales k)) :
    (scalePcp k hk j).arity ≤ 1440004 * (j.val + 1) := by
  unfold scalePcp
  simp only [PcpConstraints.padAuxVars_arity]
  exact (exists_pcpOfProximity_hardSparseCode hk (Nat.succ_pos j.val)
    (Nat.succ_le_of_lt j.isLt)).choose_spec.2.2.2

/-- PCPP-assisted Boolean property on structured inputs `PcppInputIdx k → Bool`: all copies agree,
the common base string lies in `hardSparseCode k`, and each witness block satisfies the
corresponding `(1 / (j + 1))`-PCPP. -/
def pcppPropertyOn (k : ℕ) (x : PcppInputIdx k → Bool) : Prop :=
  ∃ hk : 1 ≤ k,
    (∀ (i : Fin (40 * k)) (c : Fin (pcppCopies k)),
      x (.inl (i, c)) = x (.inl (i, pcppIdxZero k hk))) ∧
    hardSparseCode k (fun i ↦ x (.inl (i, pcppIdxZero k hk))) ∧
    (∀ j : Fin (pcppScales k),
      (scalePcp k hk j).satisfiesAll
        (fun i ↦ x (.inl (i, pcppIdxZero k hk)))
        (fun r ↦ x (.inr (j, r.cast (scalePcp_auxVars k hk j)))))

/-- PCPP-assisted Boolean property extended to all input lengths `m : ℕ` (`Fin m → Bool`). -/
def pcppProperty (m : ℕ) (z : Fin m → Bool) : Prop :=
  ∃ (k : ℕ) (hm : m = pcppSize k),
    pcppPropertyOn k (fun idx ↦ z (Fin.cast hm.symm ((pcppEquiv k).symm idx)))

/-- Non-vacuity of `pcppPropertyOn k` for every `k ≥ 1`. -/
theorem pcppPropertyOn_nonempty {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : PcppInputIdx k → Bool, pcppPropertyOn k x := by
  obtain ⟨v, hv⟩ := hardSparseCode_nonempty k
  have hw (j : Fin (pcppScales k)) :
      ∃ w : Fin ((40 * k) ^ 2) → Bool,
        (scalePcp k hk j).satisfiesAll v (fun r ↦ w (r.cast (scalePcp_auxVars k hk j))) := by
    obtain ⟨w₀, hw₀⟩ := (scalePcp_isPcpOfProximity k hk j).complete v hv
    refine ⟨fun r ↦ w₀ (r.cast (scalePcp_auxVars k hk j).symm), ?_⟩
    simpa using hw₀
  choose w hw using hw
  refine ⟨fun idx ↦ match idx with | .inl (i, _) => v i | .inr (j, r) => w j r,
    hk, fun _ _ ↦ rfl, hv, fun j ↦ ?_⟩
  simpa using hw j

/-! ### Elementary Asymptotics for `pcppScales k` -/

private theorem sq_le_two_pow : ∀ a : ℕ, 4 ≤ a → a ^ 2 ≤ 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have h1 : (a + 1) ^ 2 ≤ 2 * a ^ 2 := by nlinarith
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
    rw [h2]
    exact h1.trans (Nat.mul_le_mul_left 2 ih)

private theorem exists_pcppScales_ge (m : ℕ) : ∃ K : ℕ, ∀ k ≥ K, m ≤ pcppScales k := by
  refine ⟨2 ^ (2520000 * m), fun k hk ↦ ?_⟩
  unfold pcppScales
  have hle : 2 ^ (2520000 * m) ≤ 40 * k := hk.trans (by omega)
  have hlog : 2520000 * m ≤ Nat.log 2 (40 * k) := by
    have h1 := Nat.log_mono_right (b := 2) hle
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  omega

private theorem exists_pcppScales_div_lt {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, (pcppScales k : ℝ) / ((40 * k : ℕ) : ℝ) < η := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  let M' := max 4 M
  refine ⟨2 ^ M', fun k hk ↦ ?_⟩
  have hk_pos : 1 ≤ k := (Nat.one_le_pow M' 2 (by omega)).trans hk
  have hn_ge : 2 ^ M' ≤ 40 * k := hk.trans (by omega)
  let L := Nat.log 2 (40 * k)
  have hL_ge : M' ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) hn_ge
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have hL4 : 4 ≤ L := (le_max_left 4 M).trans hL_ge
  have hLM : M ≤ L := (le_max_right 4 M).trans hL_ge
  have hsq : L ^ 2 ≤ 40 * k := (sq_le_two_pow L hL4).trans (Nat.pow_log_le_self 2 (by omega))
  have ht_le : pcppScales k ≤ L := Nat.div_le_self L 2520000
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsq_r : (L : ℝ) ^ 2 ≤ ((40 * k : ℕ) : ℝ) := by exact_mod_cast hsq
  have ht_r : (pcppScales k : ℝ) ≤ (L : ℝ) := by exact_mod_cast ht_le
  have hM_lt : 1 / η < (L : ℝ) := hM.trans_le (by exact_mod_cast hLM)
  have hinv : 1 / (L : ℝ) < η := by
    rw [div_lt_iff₀ hL_pos]
    rw [div_lt_iff₀ hη] at hM_lt
    linarith
  have hn_pos : (0 : ℝ) < ((40 * k : ℕ) : ℝ) := by positivity
  have hratio : (pcppScales k : ℝ) / ((40 * k : ℕ) : ℝ) ≤ 1 / (L : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hL_pos]
    nlinarith
  exact hratio.trans_lt hinv

/-! ### Component Local Tests and One-Sided Testability -/

private def pcppCopyTest (k : ℕ) (hk : 1 ≤ k) :
    LocalTest (PcppInputIdx k) (Fin (40 * k) × Fin (pcppCopies k)) (Fin 2) Bool where
  query ω := ![.inl (ω.1, pcppIdxZero k hk), .inl (ω.1, ω.2)]
  Accepts _ a := a 0 = a 1

private instance instDecidablePcppCopyTest (k : ℕ) (hk : 1 ≤ k)
    (ω : Fin (40 * k) × Fin (pcppCopies k)) (a : Fin 2 → Bool) :
    Decidable ((pcppCopyTest k hk).Accepts ω a) :=
  inferInstanceAs (Decidable (a 0 = a 1))

private noncomputable def pcppWitnessTest (k : ℕ) (hk : 1 ≤ k) (j : Fin (pcppScales k)) :
    LocalTest (PcppInputIdx k) (Fin (scalePcp k hk j).numConstraints)
      (Fin (scalePcp k hk j).arity) Bool :=
  (scalePcp k hk j).toLocalTest.map (Sum.elim (fun i ↦ .inl (i, pcppIdxZero k hk))
    (fun r ↦ .inr (j, r.cast (scalePcp_auxVars k hk j))))

private theorem one_sub_acceptProb_pcppCopyTest {k : ℕ} (hk : 1 ≤ k)
    (x : PcppInputIdx k → Bool) :
    1 - (pcppCopyTest k hk).acceptProb x =
      (∑ c : Fin (pcppCopies k),
        (hammingDist (fun i ↦ x (.inl (i, c))) (fun i ↦ x (.inl (i, pcppIdxZero k hk))) : ℝ)) /
        (((40 * k : ℕ) : ℝ) * (pcppCopies k : ℝ)) := by
  have : Nonempty (Fin (40 * k) × Fin (pcppCopies k)) := ⟨(⟨0, by omega⟩, pcppIdxZero k hk)⟩
  rw [LocalTest.one_sub_acceptProb]
  have hcard : (Fintype.card (Fin (40 * k) × Fin (pcppCopies k)) : ℝ) =
      ((40 * k : ℕ) : ℝ) * (pcppCopies k : ℝ) := by
    simp [Fintype.card_prod]
  rw [hcard]
  congr 1
  have hsum_nat : #{ω : Fin (40 * k) × Fin (pcppCopies k) | ¬ (pcppCopyTest k hk).Passes x ω} =
      ∑ c : Fin (pcppCopies k),
        hammingDist (fun i ↦ x (.inl (i, c))) (fun i ↦ x (.inl (i, pcppIdxZero k hk))) := by
    have h1 : #{ω : Fin (40 * k) × Fin (pcppCopies k) | ¬ (pcppCopyTest k hk).Passes x ω} =
        ∑ ω : Fin (40 * k) × Fin (pcppCopies k),
          if ¬ (pcppCopyTest k hk).Passes x ω then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [h1, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    unfold hammingDist
    have hcongr :
        (∑ i : Fin (40 * k), if ¬ (pcppCopyTest k hk).Passes x (i, c) then 1 else 0) =
        ∑ i : Fin (40 * k),
          if x (.inl (i, c)) ≠ x (.inl (i, pcppIdxZero k hk)) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LocalTest.Passes, pcppCopyTest, Matrix.cons_val]
      by_cases h : x (.inl (i, c)) = x (.inl (i, pcppIdxZero k hk))
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
  have hcast : ((#{ω : Fin (40 * k) × Fin (pcppCopies k) |
      ¬ (pcppCopyTest k hk).Passes x ω} : ℕ) : ℝ) =
      ∑ c : Fin (pcppCopies k),
        (hammingDist (fun i ↦ x (.inl (i, c))) (fun i ↦ x (.inl (i, pcppIdxZero k hk))) : ℝ) := by
    rw [hsum_nat, Nat.cast_sum]
  convert hcast using 2
  exact congrArg Finset.card (by ext ω; simp)

private theorem exists_one_sub_pow_le_third {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ m : ℕ, (1 - c) ^ m ≤ 1 / 3 := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - c by linarith)
    (show 1 - c < 1 by linarith)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨m, hm⟩ := hlim (1 / 3) (by norm_num)
  refine ⟨m, ?_⟩
  have h := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) m)] at h
  exact h.le

private theorem exists_rdt_of_and2 {ι R₁ R₂ Q₁ Q₂ : Type*}
    [Fintype R₁] [Nonempty R₁] [Fintype R₂] [Nonempty R₂]
    [FinEnum Q₁] [FinEnum Q₂]
    (T₁ : LocalTest ι R₁ Q₁ Bool) (T₂ : LocalTest ι R₂ Q₂ Bool) :
    ∃ μ : RandomizedDecisionTree ι Bool,
      μ.depth ≤ FinEnum.card Q₁ + FinEnum.card Q₂ ∧
      (∀ x, T₁.acceptProb x = 1 → T₂.acceptProb x = 1 → acceptProb μ x = 1) ∧
      (∀ x, acceptProb μ x ≤ T₁.acceptProb x ∧ acceptProb μ x ≤ T₂.acceptProb x) := by
  classical
  let T := T₁.and T₂
  refine ⟨localTestToRandomizedDecisionTree T, ?_, ?_, ?_⟩
  · have hd := depth_localTestToRandomizedDecisionTree_le T
    refine hd.trans_eq ?_
    simp only [FinEnum.card_eq_fintypeCard, Fintype.card_sum]
  · intro x h1 h2
    rw [acceptProb_localTestToRandomizedDecisionTree, LocalTest.acceptProb_eq_one_iff]
    rw [LocalTest.acceptProb_eq_one_iff] at h1 h2
    rintro ⟨r₁, r₂⟩
    exact ⟨h1 r₁, h2 r₂⟩
  · intro x
    rw [acceptProb_localTestToRandomizedDecisionTree]
    exact ⟨LocalTest.acceptProb_and_le_left _ x, LocalTest.acceptProb_and_le_right _ x⟩

/-- One-sided constant-query `ε`-testability of `pcppPropertyOn k` for every `ε > 0`. -/
theorem isOneSidedTestable_pcppPropertyOn {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ k : ℕ,
      ∃ μ : RandomizedDecisionTree (PcppInputIdx k) Bool,
        μ.depth ≤ q ∧ IsOneSidedTester (pcppPropertyOn k) ε μ := by
  let ε' : ℝ := min ε (1 / 8)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let j₀ : ℕ := Nat.ceil (3 / ε')
  have hj₀_ge : 3 / ε' ≤ (j₀ : ℝ) := Nat.le_ceil _
  have hj₀_pos : 1 ≤ j₀ := by
    have : (1 : ℝ) ≤ (j₀ : ℝ) := by
      have : ε' ≤ 1 / 8 := min_le_right _ _
      have : (3 : ℝ) / ε' ≥ 24 := by
        rw [ge_iff_le, le_div_iff₀ hε'_pos]; linarith
      linarith
    exact_mod_cast this
  obtain ⟨K₁, hK₁⟩ := exists_pcppScales_ge j₀
  obtain ⟨K₂, hK₂⟩ := exists_pcppScales_div_lt (show 0 < ε' / 3 by positivity)
  let K₀ : ℕ := max 1 (max K₁ K₂)
  obtain ⟨m_copy, hm_copy⟩ := exists_one_sub_pow_le_third
    (show 0 < ε' / 3 by positivity) (by have : ε' ≤ 1 / 8 := min_le_right _ _; linarith)
  let q_big : ℕ := 2 * m_copy + 3 * (1440004 * j₀)
  let q : ℕ := max q_big (pcppSize K₀)
  refine ⟨q, fun k ↦ ?_⟩
  by_cases hk : k < K₀
  · obtain ⟨μ, hdepth, hT⟩ := exists_oneSidedTester_of_fintype (pcppPropertyOn k) hε
    refine ⟨μ, hdepth.trans ?_, hT⟩
    rw [card_pcppInputIdx]
    exact (pcppSize_strictMono.monotone hk.le).trans (le_max_right _ _)
  · push Not at hk
    have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
    have hkK1 : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_right 1 _)).trans hk
    have hkK2 : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_right 1 _)).trans hk
    have hj₀_lt : j₀ - 1 < pcppScales k := by
      have hge := hK₁ k hkK1
      omega
    let jFin : Fin (pcppScales k) := ⟨j₀ - 1, hj₀_lt⟩
    have hjFin_val : jFin.val + 1 = j₀ := by dsimp [jFin]; omega
    let T₁ := (pcppCopyTest k hk1).repeatAll m_copy
    let T₂ := (pcppWitnessTest k hk1 jFin).repeatAll 3
    have : Nonempty (Fin (40 * k) × Fin (pcppCopies k)) := ⟨(⟨0, by omega⟩, pcppIdxZero k hk1)⟩
    have hpos_pcp : 0 < (scalePcp k hk1 jFin).numConstraints :=
      (scalePcp_isPcpOfProximity k hk1 jFin).numConstraints_pos
    have : Nonempty (Fin (scalePcp k hk1 jFin).numConstraints) := ⟨⟨0, hpos_pcp⟩⟩
    obtain ⟨μ, hdepth, hacc_one, hacc_le⟩ := exists_rdt_of_and2 T₁ T₂
    refine ⟨μ, ?_, ?_⟩
    · have harity : (scalePcp k hk1 jFin).arity ≤ 1440004 * j₀ := by
        have h := scalePcp_arity_le k hk1 jFin
        rwa [hjFin_val] at h
      have hcard1 : FinEnum.card (Fin m_copy × Fin 2) = 2 * m_copy := by
        rw [FinEnum.card_eq_fintypeCard]
        simp [Fintype.card_prod]
        ring
      have hcard2 : FinEnum.card (Fin 3 × Fin (scalePcp k hk1 jFin).arity) =
          3 * (scalePcp k hk1 jFin).arity := by
        rw [FinEnum.card_eq_fintypeCard]
        simp [Fintype.card_prod]
      have hd_le : μ.depth ≤ q_big := by
        have h1 : μ.depth ≤ FinEnum.card (Fin m_copy × Fin 2) +
            FinEnum.card (Fin 3 × Fin (scalePcp k hk1 jFin).arity) := hdepth
        rw [hcard1, hcard2] at h1
        dsimp [q_big]
        omega
      exact hd_le.trans (le_max_left _ _)
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases hx with ⟨hk', hcopies, _, hpcp⟩
        refine hacc_one x ?_ ?_
        · rw [LocalTest.acceptProb_repeatAll]
          have h1 : (pcppCopyTest k hk1).acceptProb x = 1 := by
            rw [LocalTest.acceptProb_eq_one_iff]
            intro ω
            simp only [LocalTest.Passes, pcppCopyTest, Matrix.cons_val]
            exact (hcopies ω.1 ω.2).symm
          rw [h1, one_pow]
        · rw [LocalTest.acceptProb_repeatAll]
          have h2 : (pcppWitnessTest k hk1 jFin).acceptProb x = 1 := by
            rw [LocalTest.acceptProb_eq_one_iff]
            intro r
            rw [pcppWitnessTest, LocalTest.passes_map]
            have hpass := (PcpConstraints.passes_toLocalTest_iff (scalePcp k hk1 jFin)
              (fun i ↦ x (.inl (i, pcppIdxZero k hk1)))
              (fun r ↦ x (.inr (jFin, r.cast (scalePcp_auxVars k hk1 jFin)))) r).mpr (hpcp jFin r)
            have heq : x ∘ Sum.elim (fun i ↦ Sum.inl (i, pcppIdxZero k hk1))
                (fun r : Fin (scalePcp k hk1 jFin).auxVars ↦
                  Sum.inr (jFin, r.cast (scalePcp_auxVars k hk1 jFin))) =
                Sum.elim (fun i ↦ x (.inl (i, pcppIdxZero k hk1)))
                  (fun r : Fin (scalePcp k hk1 jFin).auxVars ↦
                    x (.inr (jFin, r.cast (scalePcp_auxVars k hk1 jFin)))) := by
              funext s; cases s <;> rfl
            rwa [heq]
          rw [h2, one_pow]
      · intro x hfar
        by_contra! hgt
        obtain ⟨hle1, hle2⟩ := hacc_le x
        have hT1_gt : 1 / 3 < T₁.acceptProb x := hgt.trans_le hle1
        have hT2_gt : 1 / 3 < T₂.acceptProb x := hgt.trans_le hle2
        let v₀ : Fin (40 * k) → Bool := fun i ↦ x (.inl (i, pcppIdxZero k hk1))
        have hnot_far_v₀ : ¬ IsFar (hardSparseCode k) (1 / (j₀ : ℝ)) v₀ := by
          intro hfar_v₀
          have hfar_j : IsFar (hardSparseCode k) (1 / ((jFin.val + 1 : ℕ) : ℝ)) v₀ := by
            rwa [hjFin_val]
          have hbase_le : (pcppWitnessTest k hk1 jFin).acceptProb x ≤ 1 / 2 := by
            have h := PcpConstraints.acceptProb_toLocalTest_le_half_of_isFar
              (scalePcp_isPcpOfProximity k hk1 jFin) hfar_j
              (fun r ↦ x (.inr (jFin, r.cast (scalePcp_auxVars k hk1 jFin))))
            have heq : (pcppWitnessTest k hk1 jFin).acceptProb x =
                (scalePcp k hk1 jFin).toLocalTest.acceptProb
                  (Sum.elim v₀
                    (fun r ↦ x (.inr (jFin, r.cast (scalePcp_auxVars k hk1 jFin))))) := by
              unfold pcppWitnessTest
              rw [LocalTest.acceptProb_map]
              congr 1
              funext s
              cases s <;> rfl
            rw [heq]
            exact h
          have hrep : T₂.acceptProb x ≤ (1 / 2 : ℝ) ^ 3 := by
            rw [LocalTest.acceptProb_repeatAll]
            exact pow_le_pow_left₀ (LocalTest.acceptProb_nonneg ..) hbase_le 3
          norm_num at hrep
          linarith
        rw [isFar_iff] at hnot_far_v₀
        push Not at hnot_far_v₀
        obtain ⟨vstar, hvstar, hv₀_dist⟩ := hnot_far_v₀
        have hv₀_lt : relHammingDist v₀ vstar < ε' / 3 := by
          have hj_inv : 1 / (j₀ : ℝ) ≤ ε' / 3 := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (j₀ : ℝ)) (by norm_num : (0 : ℝ) < 3)]
            rw [div_le_iff₀ hε'_pos] at hj₀_ge
            linarith
          exact hv₀_dist.trans_le hj_inv
        have hcopy_rej : 1 - (pcppCopyTest k hk1).acceptProb x < ε' / 3 := by
          by_contra! hge
          have hbase_le : (pcppCopyTest k hk1).acceptProb x ≤ 1 - ε' / 3 := by linarith
          have hrep : T₁.acceptProb x ≤ (1 - ε' / 3) ^ m_copy := by
            rw [LocalTest.acceptProb_repeatAll]
            exact pow_le_pow_left₀ (LocalTest.acceptProb_nonneg ..) hbase_le m_copy
          linarith
        rw [one_sub_acceptProb_pcppCopyTest hk1 x] at hcopy_rej
        have hwstar (j : Fin (pcppScales k)) :
            ∃ w : Fin ((40 * k) ^ 2) → Bool,
              (scalePcp k hk1 j).satisfiesAll vstar
                (fun r ↦ w (r.cast (scalePcp_auxVars k hk1 j))) := by
          obtain ⟨w₀, hw₀⟩ := (scalePcp_isPcpOfProximity k hk1 j).complete vstar hvstar
          refine ⟨fun r ↦ w₀ (r.cast (scalePcp_auxVars k hk1 j).symm), ?_⟩
          simpa using hw₀
        choose wstar hwstar using hwstar
        let ystar : PcppInputIdx k → Bool := fun idx ↦
          match idx with
          | .inl (i, _) => vstar i
          | .inr (j, r) => wstar j r
        have hystar : pcppPropertyOn k ystar :=
          ⟨hk1, fun _ _ ↦ rfl, hvstar, fun j ↦ by simpa [ystar] using hwstar j⟩
        have hhd_le : (hammingDist x ystar : ℝ) ≤
            (∑ c : Fin (pcppCopies k), (hammingDist (fun i ↦ x (.inl (i, c))) v₀ : ℝ)) +
            (pcppCopies k : ℝ) * (hammingDist v₀ vstar : ℝ) +
            (pcppScales k : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 := by
          have hnat : hammingDist x ystar ≤
              (∑ c : Fin (pcppCopies k),
                (hammingDist (fun i ↦ x (.inl (i, c))) v₀ + hammingDist v₀ vstar)) +
              pcppScales k * (40 * k) ^ 2 := by
            have hdecomp : hammingDist x ystar =
                (∑ c : Fin (pcppCopies k), hammingDist (fun i ↦ x (.inl (i, c))) vstar) +
                #{jr : Fin (pcppScales k) × Fin ((40 * k) ^ 2) |
                  x (.inr jr) ≠ wstar jr.1 jr.2} := by
              unfold hammingDist
              have hsum : #{idx : PcppInputIdx k | x idx ≠ ystar idx} =
                  ∑ idx : PcppInputIdx k, if x idx ≠ ystar idx then 1 else 0 := by
                rw [Finset.sum_boole, Nat.cast_id]
              rw [hsum, Fintype.sum_sum_type]
              congr 1
              · rw [Fintype.sum_prod_type_right]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [Finset.sum_boole, Nat.cast_id]
              · rw [Finset.sum_boole, Nat.cast_id]
            rw [hdecomp]
            refine Nat.add_le_add ?_ ?_
            · refine Finset.sum_le_sum fun c _ ↦ hammingDist_triangle ..
            · calc #{jr : Fin (pcppScales k) × Fin ((40 * k) ^ 2) | x (.inr jr) ≠ wstar jr.1 jr.2}
                  ≤ Fintype.card (Fin (pcppScales k) × Fin ((40 * k) ^ 2)) := Finset.card_le_univ _
                _ = pcppScales k * (40 * k) ^ 2 := by simp [Fintype.card_prod]
          have hreal : (hammingDist x ystar : ℝ) ≤
              (∑ c : Fin (pcppCopies k),
                ((hammingDist (fun i ↦ x (.inl (i, c))) v₀ : ℝ) + (hammingDist v₀ vstar : ℝ))) +
              (pcppScales k : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hnat
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hreal
          linarith
        have hn_pos : (0 : ℝ) < ((40 * k : ℕ) : ℝ) := by positivity
        have hcop_pos : (0 : ℝ) < (pcppCopies k : ℝ) := by exact_mod_cast pcppCopies_pos hk1
        have hsz_pos : (0 : ℝ) < (pcppSize k : ℝ) := by unfold pcppSize; positivity
        have hsz_eq : (pcppSize k : ℝ) = ((40 * k : ℕ) : ℝ) ^ 3 := by
          unfold pcppSize; push_cast; ring
        have hcop_le : ((40 * k : ℕ) : ℝ) * (pcppCopies k : ℝ) ≤ (pcppSize k : ℝ) := by
          have hnat : 40 * k * pcppCopies k ≤ pcppSize k := by
            have := card_pcppInputIdx k
            simp only [PcppInputIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
            omega
          exact_mod_cast hnat
        have hterm1 : (∑ c : Fin (pcppCopies k),
            (hammingDist (fun i ↦ x (.inl (i, c))) v₀ : ℝ)) <
            (ε' / 3) * (((40 * k : ℕ) : ℝ) * (pcppCopies k : ℝ)) := by
          rwa [div_lt_iff₀ (mul_pos hn_pos hcop_pos)] at hcopy_rej
        have hterm2 : (hammingDist v₀ vstar : ℝ) < (ε' / 3) * ((40 * k : ℕ) : ℝ) := by
          rw [relHammingDist_eq_div, Fintype.card_fin, div_lt_iff₀ hn_pos] at hv₀_lt
          exact hv₀_lt
        have hterm3 : (pcppScales k : ℝ) / ((40 * k : ℕ) : ℝ) < ε' / 3 := hK₂ k hkK2
        have hterm3' : (pcppScales k : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 <
            (ε' / 3) * (pcppSize k : ℝ) := by
          rw [div_lt_iff₀ hn_pos] at hterm3
          rw [hsz_eq]
          nlinarith [sq_nonneg ((40 * k : ℕ) : ℝ)]
        have hdist_lt : relHammingDist x ystar < ε' := by
          rw [relHammingDist_eq_div, card_pcppInputIdx, div_lt_iff₀ hsz_pos]
          have h1 : (∑ c : Fin (pcppCopies k),
              (hammingDist (fun i ↦ x (.inl (i, c))) v₀ : ℝ)) < (ε' / 3) * (pcppSize k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hcop_le (show 0 ≤ ε' / 3 by positivity)
            linarith
          have h2 : (pcppCopies k : ℝ) * (hammingDist v₀ vstar : ℝ) <
              (ε' / 3) * (pcppSize k : ℝ) := by
            have hm1 := mul_lt_mul_of_pos_left hterm2 hcop_pos
            have hm2 := mul_le_mul_of_nonneg_left hcop_le (show 0 ≤ ε' / 3 by positivity)
            linarith
          linarith
        have hge_far := hfar ystar hystar
        linarith

/-- `pcppProperty` is one-sided constant-query testable for every proximity parameter `ε > 0`. -/
theorem isOneSidedTestable_pcppProperty : IsOneSidedTestable pcppProperty := by
  intro ε hε
  obtain ⟨q, hq⟩ := isOneSidedTestable_pcppPropertyOn hε
  refine ⟨q, fun m ↦ ?_⟩
  by_cases hm : ∃ k : ℕ, m = pcppSize k
  · rcases hm with ⟨k, rfl⟩
    obtain ⟨μ, hdepth, hT⟩ := hq k
    refine ⟨equivRandomizedDecisionTree (pcppEquiv k) μ,
      (depth_equivRandomizedDecisionTree_le _ μ).trans hdepth, ?_⟩
    have hprop : pcppProperty (pcppSize k) =
        fun z ↦ pcppPropertyOn k (z ∘ (pcppEquiv k).symm) := by
      funext z
      apply propext
      constructor
      · rintro ⟨k', hk', hz⟩
        have heq : k' = k := pcppSize_strictMono.injective hk'.symm
        subst heq
        exact hz
      · intro hz
        exact ⟨k, rfl, hz⟩
    rw [hprop]
    exact isOneSidedTester_equiv (pcppEquiv k) hT
  · obtain ⟨μ, hdepth, hT⟩ := exists_oneSidedTester_empty (ι := Fin m) ε
    refine ⟨μ, hdepth.trans (Nat.zero_le q), ?_, ?_⟩
    · intro z ⟨k, hk, _⟩
      exact False.elim (hm ⟨k, hk⟩)
    · intro z _
      exact hT.sound z (fun _ h ↦ False.elim h)

/-! ### Polynomial Tolerant Testing Query Lower Bound -/

/-- For every `δ > 0`, for all sufficiently large `k`, no tolerant `(1/4, δ)`-tester for
`pcppPropertyOn k` makes at most `(pcppSize k) ^ (1 / 4)` queries. -/
theorem not_tolerantTester_poly_pcppPropertyOn {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∀ μ : RandomizedDecisionTree (PcppInputIdx k) Bool,
        (μ.depth : ℝ) ≤ (pcppSize k : ℝ) ^ (1 / 4 : ℝ) →
        ¬ IsTolerantTester (pcppPropertyOn k) (1 / 4) δ μ := by
  obtain ⟨K_t, hK_t⟩ := exists_pcppScales_div_lt hδ0
  refine ⟨max 10 (max (10 ^ 31) K_t), fun k hk μ hdepth hT ↦ ?_⟩
  have hk10 : 10 ≤ k := (le_max_left 10 _).trans hk
  have hk31 : 10 ^ 31 ≤ k := ((le_max_left (10 ^ 31) K_t).trans (le_max_right 10 _)).trans hk
  have hkKt : K_t ≤ k := ((le_max_right (10 ^ 31) K_t).trans (le_max_right 10 _)).trans hk
  have hk1 : 1 ≤ k := by omega
  let spec : PcppInputIdx k → Bool ⊕ (Fin (40 * k) × Bool) := fun idx ↦
    match idx with
    | .inl (i, _) => .inr (i, false)
    | .inr _ => .inl false
  have hred : IsTester (hardSparseCode k) (1 / 3) (pullbackLocal spec μ) := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [acceptProb_pullbackLocal]
      refine hT.tolerant (evalLocalMap spec v) ?_
      have hw (j : Fin (pcppScales k)) :
          ∃ w : Fin ((40 * k) ^ 2) → Bool,
            (scalePcp k hk1 j).satisfiesAll v (fun r ↦ w (r.cast (scalePcp_auxVars k hk1 j))) := by
        obtain ⟨w₀, hw₀⟩ := (scalePcp_isPcpOfProximity k hk1 j).complete v hv
        refine ⟨fun r ↦ w₀ (r.cast (scalePcp_auxVars k hk1 j).symm), ?_⟩
        simpa using hw₀
      choose w hw using hw
      let ystar : PcppInputIdx k → Bool := fun idx ↦
        match idx with
        | .inl (i, _) => v i
        | .inr (j, r) => w j r
      have hystar : pcppPropertyOn k ystar :=
        ⟨hk1, fun _ _ ↦ rfl, hv, fun j ↦ by simpa [ystar] using hw j⟩
      rw [isClose_iff_exists_lt]
      refine ⟨ystar, hystar, ?_⟩
      have hhd_le : hammingDist (evalLocalMap spec v) ystar ≤ pcppScales k * (40 * k) ^ 2 := by
        unfold hammingDist
        have hsub : ({idx : PcppInputIdx k | evalLocalMap spec v idx ≠ ystar idx} : Finset _) ⊆
            Finset.univ.image
              (Sum.inr : Fin (pcppScales k) × Fin ((40 * k) ^ 2) → PcppInputIdx k) := by
          intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          cases idx with
          | inl ic =>
            have hev : evalLocalMap spec v (.inl ic) = v ic.1 := by
              simpa [Bool.xor_false] using
                evalLocalMap_eq_of_inr (spec := spec) (x := v) (j := .inl ic) rfl
            exact False.elim (hidx hev)
          | inr jr =>
            exact Finset.mem_image.mpr ⟨jr, Finset.mem_univ _, rfl⟩
        calc #{idx : PcppInputIdx k | evalLocalMap spec v idx ≠ ystar idx}
            ≤ #(Finset.univ.image
                (Sum.inr : Fin (pcppScales k) × Fin ((40 * k) ^ 2) → PcppInputIdx k)) :=
              Finset.card_le_card hsub
          _ ≤ Fintype.card (Fin (pcppScales k) × Fin ((40 * k) ^ 2)) := Finset.card_image_le
          _ = pcppScales k * (40 * k) ^ 2 := by simp [Fintype.card_prod]
      have hdist : relHammingDist (evalLocalMap spec v) ystar ≤
          (pcppScales k : ℝ) / ((40 * k : ℕ) : ℝ) := by
        rw [relHammingDist_eq_div, card_pcppInputIdx]
        have hn_pos : (0 : ℝ) < ((40 * k : ℕ) : ℝ) := by positivity
        have hsz_pos : (0 : ℝ) < (pcppSize k : ℝ) := by unfold pcppSize; positivity
        rw [div_le_div_iff₀ hsz_pos hn_pos]
        have hhd_r : (hammingDist (evalLocalMap spec v) ystar : ℝ) ≤
            (pcppScales k : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 := by exact_mod_cast hhd_le
        have hsz_eq : (pcppSize k : ℝ) = ((40 * k : ℕ) : ℝ) ^ 3 := by
          unfold pcppSize; push_cast; ring
        rw [hsz_eq]
        nlinarith
      exact hdist.trans_lt (hK_t k hkKt)
    · intro v hfar
      rw [acceptProb_pullbackLocal]
      refine hT.sound (evalLocalMap spec v) ?_
      intro ystar hystar
      rcases hystar with ⟨hk', hcopies, hvstar, _⟩
      let vstar : Fin (40 * k) → Bool := fun i ↦ ystar (.inl (i, pcppIdxZero k hk'))
      have hv_dist : (1 / 3 : ℝ) ≤ relHammingDist v vstar := hfar vstar hvstar
      have hhd_ge : pcppCopies k * hammingDist v vstar ≤
          hammingDist (evalLocalMap spec v) ystar := by
        unfold hammingDist
        have hsum : #{idx : PcppInputIdx k | evalLocalMap spec v idx ≠ ystar idx} =
            ∑ idx : PcppInputIdx k, if evalLocalMap spec v idx ≠ ystar idx then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hsum, Fintype.sum_sum_type]
        refine Nat.le_add_right_of_le ?_
        rw [Fintype.sum_prod_type_right]
        have hinner (c : Fin (pcppCopies k)) :
            ∑ i : Fin (40 * k),
              (if evalLocalMap spec v (.inl (i, c)) ≠ ystar (.inl (i, c)) then 1 else 0) =
            #{i : Fin (40 * k) | v i ≠ vstar i} := by
          have hcongr :
              (∑ i : Fin (40 * k),
                if evalLocalMap spec v (.inl (i, c)) ≠ ystar (.inl (i, c)) then 1 else 0) =
              ∑ i : Fin (40 * k), if v i ≠ vstar i then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hev : evalLocalMap spec v (.inl (i, c)) = v i := by
              simpa [Bool.xor_false] using
                evalLocalMap_eq_of_inr (spec := spec) (x := v) (j := .inl (i, c)) rfl
            rw [hev, hcopies i c]
          rw [hcongr, Finset.sum_boole, Nat.cast_id]
        simp_rw [hinner]
        simp [Finset.sum_const]
      have hn_pos : (0 : ℝ) < ((40 * k : ℕ) : ℝ) := by positivity
      have hsz_pos : (0 : ℝ) < (pcppSize k : ℝ) := by unfold pcppSize; positivity
      rw [relHammingDist_eq_div, Fintype.card_fin, le_div_iff₀ hn_pos] at hv_dist
      rw [relHammingDist_eq_div, card_pcppInputIdx, le_div_iff₀ hsz_pos]
      have hhd_r : (pcppCopies k : ℝ) * (hammingDist v vstar : ℝ) ≤
          (hammingDist (evalLocalMap spec v) ystar : ℝ) := by exact_mod_cast hhd_ge
      have hcop_ge : (3 / 4 : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 ≤ (pcppCopies k : ℝ) := by
        have h4 := pcppScales_le_quarter k
        have hnat : 3 * (40 * k) ^ 2 ≤ 4 * pcppCopies k := by
          unfold pcppCopies
          have hsub : 3 * (40 * k) ≤ 4 * (40 * k - pcppScales k) := by omega
          nlinarith
        have hr : (3 : ℝ) * ((40 * k : ℕ) : ℝ) ^ 2 ≤ 4 * (pcppCopies k : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hsz_eq : (pcppSize k : ℝ) = ((40 * k : ℕ) : ℝ) ^ 3 := by
        unfold pcppSize; push_cast; ring
      have hcop_nn : (0 : ℝ) ≤ (pcppCopies k : ℝ) := Nat.cast_nonneg _
      have h1 : (pcppCopies k : ℝ) * ((1 / 3 : ℝ) * ((40 * k : ℕ) : ℝ)) ≤
          (pcppCopies k : ℝ) * (hammingDist v vstar : ℝ) :=
        mul_le_mul_of_nonneg_left hv_dist hcop_nn
      have h2 : (1 / 4 : ℝ) * (pcppSize k : ℝ) ≤
          (pcppCopies k : ℝ) * ((1 / 3 : ℝ) * ((40 * k : ℕ) : ℝ)) := by
        rw [hsz_eq]
        nlinarith
      linarith
  have hlb : k / 1000000 < (pullbackLocal spec μ).depth :=
    hardSparseCode_query_lower_bound hk10 (pullbackLocal spec μ) hred
  have hdepth_pb : (pullbackLocal spec μ).depth ≤ μ.depth := depth_pullbackLocal_le spec μ
  have hlt_mu : ((k / 1000000 : ℕ) : ℝ) < (μ.depth : ℝ) := by
    exact_mod_cast hlb.trans_le hdepth_pb
  have hpow4 : (pcppSize k : ℝ) ≤ ((k / 1000000 : ℕ) : ℝ) ^ (4 : ℕ) := by
    have hk_div : (k : ℝ) / 2000000 ≤ ((k / 1000000 : ℕ) : ℝ) := by
      have hnat : k ≤ 2000000 * (k / 1000000) := by omega
      have hr : (k : ℝ) ≤ 2000000 * ((k / 1000000 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h4 : ((40 * k : ℕ) : ℝ) ^ 3 ≤ ((k : ℝ) / 2000000) ^ 4 := by
      have hnat : (40 * k) ^ 3 * 2000000 ^ 4 ≤ k ^ 4 := by
        have hconst : 40 ^ 3 * 2000000 ^ 4 ≤ k := by omega
        have hmul := Nat.mul_le_mul_right (k ^ 3) hconst
        calc (40 * k) ^ 3 * 2000000 ^ 4 = 40 ^ 3 * 2000000 ^ 4 * k ^ 3 := by ring
          _ ≤ k * k ^ 3 := hmul
          _ = k ^ 4 := by ring
      have hr : ((40 * k : ℕ) : ℝ) ^ 3 * (2000000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := by
        exact_mod_cast hnat
      rw [div_pow]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2000000 : ℝ) ^ 4)]
      exact hr
    have hpow_mono : ((k : ℝ) / 2000000) ^ 4 ≤ ((k / 1000000 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hk_div 4
    have hsz_eq : (pcppSize k : ℝ) = ((40 * k : ℕ) : ℝ) ^ 3 := by
      unfold pcppSize; push_cast; ring
    rw [hsz_eq]
    exact h4.trans hpow_mono
  have hrpow : (pcppSize k : ℝ) ^ (1 / 4 : ℝ) ≤ ((k / 1000000 : ℕ) : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h2 : ((((k / 1000000 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ)) = ((k / 1000000 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [h2] at h1
    exact h1
  linarith

/-- For every `δ > 0`, `pcppProperty` admits no tolerant `(1/4, δ)`-tester making at most
`N ^ (1 / 4)` queries on inputs of size `N = pcppSize k` for all sufficiently large `k`. -/
theorem not_tolerantTester_poly_pcppProperty {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∀ μ : RandomizedDecisionTree (Fin (pcppSize k)) Bool,
        (μ.depth : ℝ) ≤ (pcppSize k : ℝ) ^ (1 / 4 : ℝ) →
        ¬ IsTolerantTester (pcppProperty (pcppSize k)) (1 / 4) δ μ := by
  obtain ⟨K₀, hK₀⟩ := not_tolerantTester_poly_pcppPropertyOn hδ0
  refine ⟨K₀, fun k hk μ hdepth hT ↦ ?_⟩
  refine hK₀ k hk (equivRandomizedDecisionTree (pcppEquiv k).symm μ) ?_ ?_
  · exact (by exact_mod_cast depth_equivRandomizedDecisionTree_le (pcppEquiv k).symm μ :
      ((equivRandomizedDecisionTree (pcppEquiv k).symm μ).depth : ℝ) ≤ (μ.depth : ℝ)).trans hdepth
  · have hT' := isTolerantTester_equiv (pcppEquiv k).symm hT
    have hprop : (fun x : PcppInputIdx k → Bool ↦
        pcppProperty (pcppSize k) (x ∘ (pcppEquiv k).symm.symm)) = pcppPropertyOn k := by
      funext x
      apply propext
      constructor
      · rintro ⟨k', hk', hx⟩
        have heq : k' = k := pcppSize_strictMono.injective hk'.symm
        subst heq
        simpa [Function.comp_def] using hx
      · intro hx
        exact ⟨k, rfl, by simpa [Function.comp_def] using hx⟩
    rwa [hprop] at hT'

/-- There exists a one-sided constant-query testable Boolean property family `R` and a constant
`c > 0` (`c = 1 / 4`) such that for every `0 < δ < 1 / 4`, no tolerant `(1 / 4, δ)`-tester for
`R` makes at most `N ^ c` queries for all sufficiently large input sizes `N`. -/
theorem exists_oneSidedTestable_poly_tolerant_lower_bound :
    ∃ (R : ∀ m : ℕ, (Fin m → Bool) → Prop) (c : ℝ),
      0 < c ∧
      IsOneSidedTestable R ∧
      (∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
        ∃ K₀ : ℕ, ∀ k ≥ K₀,
          ∀ μ : RandomizedDecisionTree (Fin (pcppSize k)) Bool,
            (μ.depth : ℝ) ≤ (pcppSize k : ℝ) ^ c →
            ¬ IsTolerantTester (R (pcppSize k)) (1 / 4) δ μ) ∧
      (∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
        ¬ ∃ N₀ : ℕ, ∀ m ≥ N₀,
          ∃ μ : RandomizedDecisionTree (Fin m) Bool,
            (μ.depth : ℝ) ≤ (m : ℝ) ^ c ∧ IsTolerantTester (R m) (1 / 4) δ μ) := by
  refine ⟨pcppProperty, 1 / 4, by norm_num, isOneSidedTestable_pcppProperty, ?_, ?_⟩
  · intro δ hδ0 _
    exact not_tolerantTester_poly_pcppProperty hδ0
  · intro δ hδ0 _ ⟨N₀, hN₀⟩
    obtain ⟨K₀, hK₀⟩ := not_tolerantTester_poly_pcppProperty hδ0
    let k := max K₀ N₀
    have hk_size : N₀ ≤ pcppSize k := by
      have hk_ge : N₀ ≤ k := le_max_right K₀ N₀
      unfold pcppSize
      have : k ≤ (40 * k) ^ 3 := by
        calc k ≤ 40 * k := by omega
          _ ≤ (40 * k) ^ 3 := Nat.le_self_pow (by omega) _
      exact hk_ge.trans this
    obtain ⟨μ, hdepth, hT⟩ := hN₀ (pcppSize k) hk_size
    exact hK₀ k (le_max_left K₀ N₀) μ hdepth hT

end CslibFrontier.PropertyTesting.Tolerant
