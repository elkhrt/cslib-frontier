module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Correlated Sampling with Bounded Communication

Given two probability distributions `P, Q : PMF U` on a finite nonempty alphabet `U`,
where Alice knows `P` and Bob knows `Q`, for any communication parameter `C ≥ 0` and
error parameter `δ ∈ (0, 1 / 2)`, this module constructs a one-way public-coin protocol
using at most `C + 2 * log₂(1 / δ) + 10` bits from Alice to Bob such that:

1. Alice's output has exact marginal distribution `P`.
2. Conditioned on Alice outputting `x`, Bob outputs `some x` with probability at least
   `min 1 (2 ^ C * Q x / P x) - δ`.
3. Conditioned on Alice outputting `x`, Bob outputs `some x'` with `x' ≠ x` with
   probability at most `δ` (and `none` otherwise).

## Implementation notes

To keep the shared public randomness strictly finite (a `PMF` over a finite type,
requiring no continuous measure spaces), the continuous uniform threshold coordinate
in `[0, 1]` is discretized to a uniform grid `u_i : Fin |U|` paired with a single
private boundary coin for Alice on the cell `u_i = ⌊|U| * P(x_i)⌋`. This preserves
Alice's exact marginal `P` and Bob's exact acceptance lower bound
`min 1 (2 ^ C * Q(x) / P(x))` with zero discretization loss, at the cost of one
additional hash bit.
-/

public section

namespace CslibFrontier.Probability.CorrelatedSampling

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Parameters and finite helpers -/

/-- Number of repetition blocks `t = max 1 ⌈2 log₂(2/δ)⌉`. -/
noncomputable def corSampleRounds (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * Real.logb 2 (2 / δ)))

/-- Total number of shared proposals `N = 2 * t * |U|`. -/
noncomputable def corSampleNum (m : ℕ) (δ : ℝ) : ℕ :=
  2 * corSampleRounds δ * m

/-- Hash digest bit-length `b = ⌈C + log₂(8/δ) + log₂(2 t)⌉`. -/
noncomputable def corSampleHashBits (C δ : ℝ) : ℕ :=
  Nat.ceil (C + Real.logb 2 (8 / δ) + Real.logb 2 (2 * (corSampleRounds δ : ℝ)))

/-- Total one-way message bit-length `b + 1` (1 success flag bit plus `b`-bit hash digest). -/
noncomputable abbrev corSampleMsgBits (C δ : ℝ) : ℕ :=
  corSampleHashBits C δ + 1

/-- Finite Bernoulli `PMF Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    norm_num)

/-- Probability of `true` under `bernPMF p`. -/
theorem bernPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 true).toReal = p := by
  simp [bernPMF, ENNReal.toReal_ofReal hp0]

/-- Probability of `false` under `bernPMF p`. -/
theorem bernPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- First index `i : Fin N` where `a i = true`, or `none` if all entries are `false`. -/
private def firstTrue {N : ℕ} (a : Fin N → Bool) : Option (Fin N) :=
  if h : ∃ k : Fin N, a k = true then some (Fin.find (fun k => a k = true) h) else none

private theorem firstTrue_eq_some_iff {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    firstTrue a = some i ↔ a i = true ∧ ∀ j : Fin N, j < i → a j = false := by
  unfold firstTrue
  constructor
  · intro h
    split_ifs at h with hex
    have hi : Fin.find (fun k => a k = true) hex = i := Option.some.inj h
    refine ⟨hi ▸ Fin.find_spec hex, fun j hj => ?_⟩
    cases hja : a j
    · rfl
    · exact absurd hja (Fin.find_min hex (hi.symm ▸ hj))
  · rintro ⟨hai, hmin⟩
    have hex : ∃ k : Fin N, a k = true := ⟨i, hai⟩
    rw [dite_eq_left hex]
    congr 1
    apply le_antisymm
    · by_contra hlt; exact Fin.find_min hex (not_le.mp hlt) hai
    · by_contra hlt
      exact Bool.noConfusion ((hmin _ (not_le.mp hlt)).symm.trans (Fin.find_spec hex))

private theorem firstTrue_eq_none_iff {N : ℕ} (a : Fin N → Bool) :
    firstTrue a = none ↔ ∀ j : Fin N, a j = false := by
  unfold firstTrue
  constructor
  · intro h j
    by_cases hex : ∃ k : Fin N, a k = true
    · rw [dite_eq_left hex] at h; cases h
    · push Not at hex
      cases hja : a j
      · rfl
      · exact absurd hja (hex j)
  · intro hall
    exact dite_eq_right fun ⟨k, hk⟩ => Bool.noConfusion ((hall k).symm.trans hk)

private theorem pmf_map_const_eq_pure {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = b
  · subst h; simp [p.tsum_coe]
  · simp [h]

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply_of_ne _ _ hx]

private theorem pmf_toOuterMeasure_univ {α : Type*} [Finite α] (p : PMF α) :
    (p.toOuterMeasure Set.univ).toReal = 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp [Cslib.Probability.PMF.sum_toReal]

private theorem pmf_toOuterMeasure_bind_map_prod {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : PMF β) (A : Set α) (B : Set β) :
    ((p.bind fun a => q.map fun b => (a, b)).toOuterMeasure (A ×ˢ B)).toReal =
      (p.toOuterMeasure A).toReal * (q.toOuterMeasure B).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb]

private theorem pmf_toOuterMeasure_union_disjoint {α : Type*} [Finite α] (p : PMF α)
    {A B : Set α} (hdisj : Disjoint A B) :
    (p.toOuterMeasure (A ∪ B)).toReal =
      (p.toOuterMeasure A).toReal + (p.toOuterMeasure B).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A
  · simp [hA, Set.disjoint_left.mp hdisj hA]
  · by_cases hB : ω ∈ B <;> simp [hA, hB]

private theorem pmf_toOuterMeasure_iUnion_disjoint {α ι : Type*} [Finite α] [Fintype ι]
    (p : PMF α) (A : ι → Set α) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (p.toOuterMeasure (⋃ i, A i)).toReal = ∑ i, (p.toOuterMeasure (A i)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hex : ∃ i, ω ∈ A i
  · obtain ⟨i, hi⟩ := hex
    rw [ite_eq_left (Set.mem_iUnion.mpr ⟨i, hi⟩), Finset.sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro j _ hji; rw [ite_eq_right (Set.disjoint_left.mp (hdisj i j hji.symm) hi)]
    · simp
  · rw [ite_eq_right (by simpa [Set.mem_iUnion] using hex)]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hex ⟨i, hi⟩).symm

private theorem pmf_toOuterMeasure_biUnion_le {α ι : Type*} [Finite α] (p : PMF α)
    (s : Finset ι) (A : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, A i)).toReal ≤
      ∑ i ∈ s, (p.toOuterMeasure (A i)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ ⋃ i ∈ s, A i
  · rw [ite_eq_left h]
    obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.mp h
    simpa [hωi] using Finset.single_le_sum (f := fun j => if ω ∈ A j then (p ω).toReal else 0)
      (fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]) hi
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]

/-! ### Discretized cell acceptance probabilities -/

section CellAcceptance

variable {U : Type*} [Fintype U]

/-- Alice's acceptance probability for grid cell `(x, u) ∈ U × Fin |U|`: accepts with probability
`1` if `u < ⌊|U| * P(x)⌋`, with probability `|U| * P(x) - ⌊|U| * P(x)⌋` if
`u = ⌊|U| * P(x)⌋`, and `0` otherwise. -/
noncomputable def aliceCellProb (P : PMF U) (x : U) (u : Fin (Fintype.card U)) : ℝ :=
  let s : ℝ := (Fintype.card U : ℝ) * (P x).toReal
  let q : ℕ := Nat.floor s
  if u.val < q then 1
  else if u.val = q then s - (q : ℝ)
  else 0

/-- Nonnegativity of `aliceCellProb`. -/
theorem aliceCellProb_nonneg (P : PMF U) (x : U) (u : Fin (Fintype.card U)) :
    0 ≤ aliceCellProb P x u := by
  unfold aliceCellProb
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
  · exact le_rfl

/-- Upper bound `aliceCellProb ≤ 1`. -/
theorem aliceCellProb_le_one (P : PMF U) (x : U) (u : Fin (Fintype.card U)) :
    aliceCellProb P x u ≤ 1 := by
  unfold aliceCellProb
  dsimp only
  split_ifs
  · exact le_rfl
  · linarith [Nat.lt_floor_add_one ((Fintype.card U : ℝ) * (P x).toReal)]
  · exact zero_le_one

/-- Averaging `aliceCellProb P x u` over `u : Fin |U|` reproduces `(P x).toReal` exactly. -/
theorem sum_aliceCellProb (P : PMF U) (x : U) :
    ∑ u : Fin (Fintype.card U), aliceCellProb P x u = (Fintype.card U : ℝ) * (P x).toReal := by
  set m : ℕ := Fintype.card U
  set s : ℝ := (m : ℝ) * (P x).toReal
  set q : ℕ := Nat.floor s
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg
  have hP1 : (P x).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one P x
  have hsm : s ≤ (m : ℝ) := by
    calc s = (m : ℝ) * (P x).toReal := rfl
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg m)
      _ = m := mul_one _
  have hqm : q ≤ m := Nat.floor_le_of_le hsm
  rcases eq_or_lt_of_le hqm with hqeq | hqlt
  · have hseq : s = m := le_antisymm hsm (by
      have hfl : (q : ℝ) ≤ s := Nat.floor_le hs0
      rw [hqeq] at hfl
      exact hfl)
    have hall : ∀ u : Fin m, aliceCellProb P x u = 1 := fun u => by
      unfold aliceCellProb
      change (if u.val < q then (1 : ℝ) else if u.val = q then s - q else 0) = 1
      rw [hqeq, ite_eq_left u.isLt]
    calc
      ∑ u : Fin m, aliceCellProb P x u
        = ∑ _u : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun u _ => hall u
      _ = (m : ℝ) := by simp
      _ = s := hseq.symm
  · let qFin : Fin m := ⟨q, hqlt⟩
    have hsplit : ∑ u : Fin m, aliceCellProb P x u =
        (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < q), (1 : ℝ)) +
          (s - (q : ℝ)) := by
      have hterm : ∀ u : Fin m, aliceCellProb P x u =
          (if u.val < q then (1 : ℝ) else 0) + (if u = qFin then s - (q : ℝ) else 0) := by
        intro u
        unfold aliceCellProb
        change (if u.val < q then (1 : ℝ) else if u.val = q then s - (q : ℝ) else 0) = _
        by_cases hlt : u.val < q
        · have hne : u ≠ qFin := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
          simp [hlt, hne]
        · by_cases heq : u.val = q
          · have huq : u = qFin := Fin.ext heq
            subst huq
            simp [qFin]
          · have hne : u ≠ qFin := fun h => heq (congrArg Fin.val h)
            simp [hlt, heq, hne]
      calc
        ∑ u : Fin m, aliceCellProb P x u
          = (∑ u : Fin m, if u.val < q then (1 : ℝ) else 0) +
              (∑ u : Fin m, if u = qFin then s - (q : ℝ) else 0) := by
            simp_rw [hterm]; exact Finset.sum_add_distrib
        _ = (∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < q), (1 : ℝ)) +
              (s - (q : ℝ)) := by
            rw [← Finset.sum_filter, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ qFin)]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun u : Fin m => u.val < q).card = q := by
      rw [Fin.card_filter_val_lt, min_eq_right hqm]
    rw [hcard]
    change (q : ℝ) + (s - (q : ℝ)) = s
    ring

/-- Bob's cell acceptance predicate for `(x, u)`: `u < |U| * min 1 (2^C * Q(x))`. -/
noncomputable def bobCellAccept (Q : PMF U) (C : ℝ) (x : U) (u : Fin (Fintype.card U)) : Prop :=
  (u.val : ℝ) < (Fintype.card U : ℝ) * min 1 ((2 : ℝ) ^ C * (Q x).toReal)

/-- Exact zero-discretization-loss agreement bound: on cell `x`, the sum of `aliceCellProb P x u`
over cells accepted by Bob is at least `|U| * min (P x) (2^C * Q x)`. -/
theorem sum_aliceCellProb_of_bobCellAccept (P Q : PMF U) (C : ℝ) (x : U)
    [DecidablePred (bobCellAccept Q C x)] :
    (Fintype.card U : ℝ) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) ≤
      ∑ u : Fin (Fintype.card U),
        if bobCellAccept Q C x u then aliceCellProb P x u else 0 := by
  set m : ℕ := Fintype.card U
  set sP : ℝ := (m : ℝ) * (P x).toReal
  set sQ : ℝ := (m : ℝ) * min 1 ((2 : ℝ) ^ C * (Q x).toReal)
  set qP : ℕ := Nat.floor sP
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (P x).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one P x
  have hmin_eq : (m : ℝ) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) = min sP sQ := by
    rw [← mul_min_of_nonneg _ _ hm0]
    congr 1
    rw [min_left_comm, min_eq_right (le_trans (min_le_left _ _) hP1)]
  rw [hmin_eq]
  by_cases hle : sP ≤ sQ
  · have hsP_eq : sP = ∑ u : Fin m, aliceCellProb P x u := (sum_aliceCellProb P x).symm
    rw [min_eq_left hle, hsP_eq]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hacc : bobCellAccept Q C x u
    · simp [hacc]
    · rw [ite_eq_right hacc]
      have hgeP : sP ≤ (u.val : ℝ) := hle.trans (not_lt.mp hacc)
      unfold aliceCellProb
      change (if u.val < qP then (1 : ℝ) else if u.val = qP then sP - (qP : ℝ) else 0) ≤ 0
      have hnotlt : ¬ (u.val < qP) := by
        intro hlt
        have h1 : ((u.val + 1 : ℕ) : ℝ) ≤ (qP : ℝ) := by exact_mod_cast hlt
        have h2 : (qP : ℝ) ≤ sP := Nat.floor_le (mul_nonneg hm0 ENNReal.toReal_nonneg)
        push_cast at h1; linarith
      rw [ite_eq_right hnotlt]
      by_cases heq : u.val = qP
      · rw [ite_eq_left heq]
        have h1 : sP ≤ (qP : ℝ) := heq ▸ hgeP
        linarith
      · rw [ite_eq_right heq]
  · push Not at hle
    rw [min_eq_right hle.le]
    by_cases hq : (qP : ℝ) < sQ
    · have hall : ∑ u : Fin m, (if bobCellAccept Q C x u then aliceCellProb P x u else 0) =
          ∑ u : Fin m, aliceCellProb P x u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hle_u : u.val ≤ qP
        · have hacc : bobCellAccept Q C x u := lt_of_le_of_lt (by exact_mod_cast hle_u) hq
          simp [hacc]
        · have hgt : qP < u.val := not_le.mp hle_u
          have hz : aliceCellProb P x u = 0 := by
            unfold aliceCellProb
            change (if u.val < qP then (1 : ℝ) else if u.val = qP then sP - (qP : ℝ) else 0) = 0
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [hz]
      rw [hall, sum_aliceCellProb P x]
      exact hle.le
    · have hsQ_le_qP : sQ ≤ (qP : ℝ) := not_lt.mp hq
      have hceil_le : Nat.ceil sQ ≤ qP := Nat.ceil_le.mpr hsQ_le_qP
      have hqm : qP ≤ m := Nat.floor_le_of_le (by
        calc sP = (m : ℝ) * (P x).toReal := rfl
          _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hP1 hm0
          _ = m := mul_one _)
      have hsub : ∀ u : Fin m, u.val < Nat.ceil sQ →
          bobCellAccept Q C x u ∧ aliceCellProb P x u = 1 := by
        intro u hu
        have hlt_qP : u.val < qP := lt_of_lt_of_le hu hceil_le
        have hlt_sQ : (u.val : ℝ) < sQ := by
          by_contra hge
          have hceil : Nat.ceil sQ ≤ u.val := Nat.ceil_le.mpr (not_lt.mp hge)
          omega
        refine ⟨hlt_sQ, ?_⟩
        unfold aliceCellProb
        change (if u.val < qP then (1 : ℝ) else if u.val = qP then sP - (qP : ℝ) else 0) = 1
        rw [ite_eq_left hlt_qP]
      calc
        sQ ≤ (Nat.ceil sQ : ℝ) := Nat.le_ceil sQ
        _ = ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < Nat.ceil sQ), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt,
              min_eq_right (hceil_le.trans hqm)]
        _ ≤ ∑ u : Fin m, if bobCellAccept Q C x u then aliceCellProb P x u else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hu : u.val < Nat.ceil sQ
            · rw [ite_eq_left hu, ite_eq_left (hsub u hu).1, (hsub u hu).2]
            · rw [ite_eq_right hu]
              split_ifs
              · exact aliceCellProb_nonneg P x u
              · exact le_rfl

/-- Number of cells `u : Fin |U|` accepted by Bob for `x` is at most `|U| * 2^C * Q(x) + 1`. -/
theorem card_bobCellAccept_le (Q : PMF U) (C : ℝ) (x : U) [DecidablePred (bobCellAccept Q C x)] :
    ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ) ≤
      (Fintype.card U : ℝ) * ((2 : ℝ) ^ C * (Q x).toReal) + 1 := by
  set m : ℕ := Fintype.card U
  set sQ : ℝ := (m : ℝ) * min 1 ((2 : ℝ) ^ C * (Q x).toReal)
  have hsub : Finset.univ.filter (bobCellAccept Q C x) ⊆
      Finset.univ.filter (fun u : Fin m => u.val < Nat.ceil sQ) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ u, ?_⟩
    exact_mod_cast lt_of_lt_of_le hu.2 (Nat.le_ceil sQ)
  have hcard : (Finset.univ.filter (bobCellAccept Q C x)).card ≤ Nat.ceil sQ := by
    calc (Finset.univ.filter (bobCellAccept Q C x)).card
        ≤ (Finset.univ.filter (fun u : Fin m => u.val < Nat.ceil sQ)).card :=
          Finset.card_le_card hsub
      _ = min m (Nat.ceil sQ) := Fin.card_filter_val_lt
      _ ≤ Nat.ceil sQ := Nat.min_le_right m (Nat.ceil sQ)
  have hsQ_nn : 0 ≤ sQ := mul_nonneg (Nat.cast_nonneg m)
    (le_min zero_le_one (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
  calc
    ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ)
      ≤ (Nat.ceil sQ : ℝ) := by exact_mod_cast hcard
    _ ≤ sQ + 1 := (Nat.ceil_lt_add_one hsQ_nn).le
    _ ≤ (m : ℝ) * ((2 : ℝ) ^ C * (Q x).toReal) + 1 := by
        have h1 : sQ ≤ (m : ℝ) * ((2 : ℝ) ^ C * (Q x).toReal) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)
        linarith

end CellAcceptance

/-! ### The finite one-way correlated sampling protocol -/

section Protocol

/-- Public randomness for the one-way correlated sampling protocol: `N` proposals in `U × Fin |U|`
and a hash function `Fin N → BitString b`. Depends only on `U`, `C`, and `δ` (independent of
`P` and `Q`). -/
abbrev CorSampleSeed (U : Type*) [Fintype U] (C δ : ℝ) : Type _ :=
  (Fin (corSampleNum (Fintype.card U) δ) → U × Fin (Fintype.card U)) ×
  (Fin (corSampleNum (Fintype.card U) δ) → BitString (corSampleHashBits C δ))

/-- Uniform distribution over the shared public seed. -/
noncomputable def corSampleSeedPMF (U : Type*) [Fintype U] [Nonempty U] (C δ : ℝ) :
    PMF (CorSampleSeed U C δ) :=
  PMF.uniformOfFintype (CorSampleSeed U C δ)

variable {U : Type*} [Fintype U] [Nonempty U]

/-- Pack the 1-bit success flag and `b`-bit hash into `BitString (b + 1)`. -/
abbrev packCorMsg {b : ℕ} (ok : Bool) (v : BitString b) : BitString (b + 1) :=
  Fin.cons ok v

/-- Alice's randomized step given `P` and the shared public seed: flips independent boundary coins
`a_j ~ Bern(aliceCellProb P (seq j))` and finds the first accepted proposal `i`, or falls back
to a fresh sample from `P` with flag `false`. -/
noncomputable def corSampleAlice (P : PMF U) (C δ : ℝ) (seed : CorSampleSeed U C δ) :
    PMF (U × BitString (corSampleMsgBits C δ)) :=
  let coins : PMF (Fin (corSampleNum (Fintype.card U) δ) → Bool) :=
    Cslib.Probability.PMF.pi fun j =>
      bernPMF (aliceCellProb P (seed.1 j).1 (seed.1 j).2)
        (aliceCellProb_nonneg P _ _) (aliceCellProb_le_one P _ _)
  coins.bind fun a =>
    match firstTrue a with
    | some i => PMF.pure ((seed.1 i).1, packCorMsg true (seed.2 i))
    | none => P.map fun x => (x, packCorMsg false (fun _ => false))

/-- Bob's deterministic decoder given `Q`, the shared seed, and Alice's message. -/
noncomputable def corSampleBob (Q : PMF U) (C δ : ℝ) (seed : CorSampleSeed U C δ)
    (msg : BitString (corSampleMsgBits C δ)) : Option U :=
  let _ := Classical.decPred (fun j : Fin (corSampleNum (Fintype.card U) δ) =>
    seed.2 j = Fin.tail msg ∧ bobCellAccept Q C (seed.1 j).1 (seed.1 j).2)
  if msg (0 : Fin (corSampleHashBits C δ + 1)) = false then none
  else
    let cand := Finset.univ.filter fun j : Fin (corSampleNum (Fintype.card U) δ) =>
      seed.2 j = Fin.tail msg ∧ bobCellAccept Q C (seed.1 j).1 (seed.1 j).2
    if h : cand.card = 1 then
      some (seed.1 (Classical.choose (Finset.card_eq_one.mp h))).1
    else none

/-- Joint distribution of `(aliceOut, bobOut, msg)` for one-way correlated sampling. -/
@[expose] noncomputable def corSampleRun (P Q : PMF U) (C δ : ℝ) :
    PMF (U × Option U × BitString (corSampleMsgBits C δ)) :=
  (corSampleSeedPMF U C δ).bind fun seed =>
    (corSampleAlice P C δ seed).map fun am =>
      (am.1, corSampleBob Q C δ seed am.2, am.2)

/-- Single proposal-and-coin trial: sample `(x, u)` uniformly in `U × Fin |U|`, then flip Alice's
acceptance coin `a ~ Bern(aliceCellProb P x u)`. -/
private noncomputable def singleTrial (P : PMF U) : PMF ((U × Fin (Fintype.card U)) × Bool) :=
  (PMF.uniformOfFintype (U × Fin (Fintype.card U))).bind fun xu =>
    (bernPMF (aliceCellProb P xu.1 xu.2) (aliceCellProb_nonneg P _ _)
      (aliceCellProb_le_one P _ _)).map fun a => (xu, a)

private theorem singleTrial_apply_toReal (P : PMF U) (x : U) (u : Fin (Fintype.card U)) (a : Bool) :
    (singleTrial P ((x, u), a)).toReal =
      ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
        if a then aliceCellProb P x u else 1 - aliceCellProb P x u := by
  classical
  unfold singleTrial
  rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_eq_single (x, u)]
  · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Cslib.Probability.PMF.map_apply_toReal]
    rw [Finset.sum_eq_single a]
    · cases a
      · simp [bernPMF_false_toReal]
      · simp [bernPMF_true_toReal]
    · intro b _ hb; simp [hb.symm]
    · simp
  · intro p _ hp
    have h0 : ((bernPMF (aliceCellProb P p.1 p.2) (aliceCellProb_nonneg P _ _)
        (aliceCellProb_le_one P _ _)).map (fun b => (p, b)) ((x, u), a)).toReal = 0 := by
      rw [Cslib.Probability.PMF.map_apply_toReal]
      exact Finset.sum_eq_zero fun b _ => by
        have hne : ((x, u), a) ≠ (p, b) := fun h => hp (congrArg Prod.fst h).symm
        simp [hne]
    rw [h0, mul_zero]
  · simp

private theorem singleTrial_true_eq (P : PMF U) (x : U) :
    ((singleTrial P).toOuterMeasure {t | t.1.1 = x ∧ t.2 = true}).toReal =
      (P x).toReal / (Fintype.card U : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_eq_single x]
  · simp only [Fintype.sum_bool, Set.mem_ofPred_eq, Bool.false_eq_true, and_false, ↓reduceIte,
      and_true, add_zero, singleTrial_apply_toReal, ← Finset.mul_sum, sum_aliceCellProb]
    field_simp [hcard]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
  · simp

private theorem singleTrial_accept_prob (P : PMF U) :
    ((singleTrial P).toOuterMeasure {t | t.2 = true}).toReal = ((Fintype.card U : ℝ))⁻¹ := by
  classical
  have hpart : ((singleTrial P).toOuterMeasure {t | t.2 = true}).toReal =
      ∑ x : U, ((singleTrial P).toOuterMeasure {t | t.1.1 = x ∧ t.2 = true}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.1.1]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [hpart]
  simp_rw [singleTrial_true_eq, ← Finset.sum_div, Cslib.Probability.PMF.sum_toReal, one_div]

private theorem singleTrial_reject_prob (P : PMF U) :
    ((singleTrial P).toOuterMeasure {t | t.2 = false}).toReal =
      1 - ((Fintype.card U : ℝ))⁻¹ := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (singleTrial P)
    {t | t.2 = true}
  have hset : ({t : (U × Fin (Fintype.card U)) × Bool | t.2 = true}ᶜ) = {t | t.2 = false} := by
    ext t; cases t.2 <;> simp
  rw [hset, singleTrial_accept_prob] at hcompl; linarith

private theorem singleTrial_bob_and_true_ge (P Q : PMF U) (C : ℝ) (x : U) :
    min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) / (Fintype.card U : ℝ) ≤
      ((singleTrial P).toOuterMeasure
        {t | t.1.1 = x ∧ t.2 = true ∧ bobCellAccept Q C t.1.1 t.1.2}).toReal := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [Fintype.sum_bool, Set.mem_ofPred_eq, Bool.false_eq_true, false_and, ↓reduceIte,
      true_and, add_zero, singleTrial_apply_toReal]
    have hmul : ∑ u : Fin (Fintype.card U),
        (if bobCellAccept Q C x u then
          ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ * aliceCellProb P x u
        else 0) =
        ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
          ∑ u : Fin (Fintype.card U),
            if bobCellAccept Q C x u then aliceCellProb P x u else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hmul]
    calc
      min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) / (Fintype.card U : ℝ)
        = ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
            ((Fintype.card U : ℝ) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal)) := by
          field_simp [hcard_pos.ne']
      _ ≤ ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
            ∑ u : Fin (Fintype.card U),
              if bobCellAccept Q C x u then aliceCellProb P x u else 0 :=
          mul_le_mul_of_nonneg_left (sum_aliceCellProb_of_bobCellAccept P Q C x) (by positivity)
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hx']
  · simp

private theorem singleTrial_bob_le (P Q : PMF U) (C : ℝ) (hC : 0 ≤ C) :
    ((singleTrial P).toOuterMeasure {t | bobCellAccept Q C t.1.1 t.1.2}).toReal ≤
      (2 : ℝ) ^ (C + 1) / (Fintype.card U : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hinner : ∀ x : U, ∀ u : Fin (Fintype.card U),
      (∑ b : Bool, if bobCellAccept Q C x u then (singleTrial P ((x, u), b)).toReal else 0) =
        if bobCellAccept Q C x u then
          ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹
        else 0 := by
    intro x u
    by_cases h : bobCellAccept Q C x u
    · simp only [h, ↓reduceIte, Fintype.sum_bool, singleTrial_apply_toReal, Bool.false_eq_true]
      ring
    · simp [h]
  simp_rw [Set.mem_ofPred_eq, hinner]
  have hsum : ∑ x : U, ∑ u : Fin (Fintype.card U),
      (if bobCellAccept Q C x u then
        ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹
      else 0) =
      ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
        ∑ x : U, ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  have hle : ∑ x : U, ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ) ≤
      (Fintype.card U : ℝ) * ((2 : ℝ) ^ C + 1) := by
    calc
      ∑ x : U, ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ)
        ≤ ∑ x : U, ((Fintype.card U : ℝ) * ((2 : ℝ) ^ C * (Q x).toReal) + 1) :=
          Finset.sum_le_sum fun x _ => card_bobCellAccept_le Q C x
      _ = (Fintype.card U : ℝ) * (2 : ℝ) ^ C * (∑ x : U, (Q x).toReal) +
            (Fintype.card U : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ = (Fintype.card U : ℝ) * ((2 : ℝ) ^ C + 1) := by
          rw [Cslib.Probability.PMF.sum_toReal Q]; ring
  have hpow : (2 : ℝ) ^ C + 1 ≤ (2 : ℝ) ^ (C + 1) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ C := Real.one_le_rpow (by norm_num) hC
    linarith
  calc
    ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
        ∑ x : U, ((Finset.univ.filter (bobCellAccept Q C x)).card : ℝ)
      ≤ ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
          ((Fintype.card U : ℝ) * ((2 : ℝ) ^ C + 1)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ ((Fintype.card U : ℝ) * (Fintype.card U : ℝ))⁻¹ *
          ((Fintype.card U : ℝ) * (2 : ℝ) ^ (C + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hcard_pos.le) (by positivity)
    _ = (2 : ℝ) ^ (C + 1) / (Fintype.card U : ℝ) := by field_simp [hcard_pos.ne']

/-- Factorized coordinate-event probability under `PMF.iid`. -/
private theorem iid_coord_event_prob {α : Type*} [Finite α] (q : PMF α) (N : ℕ)
    (E : Fin N → Set α) :
    ((Cslib.Probability.PMF.iid q N).toOuterMeasure {v | ∀ k : Fin N, v k ∈ E k}).toReal =
      ∏ k : Fin N, (q.toOuterMeasure (E k)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans ∑ v : Fin N → α, ∏ k : Fin N, if v k ∈ E k then (q (v k)).toReal else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∀ k : Fin N, v k ∈ E k
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun k _ => by simp [h k]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨k, hk⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  · rw [← Fintype.prod_sum (fun k x => if x ∈ E k then (q x).toReal else 0)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]

/-- Joint law of all `N` proposal-and-coin trials paired with the independent hash function `h`
and fallback sample `xFallback ~ P`. -/
private noncomputable def fullSpacePMF (P : PMF U) (C δ : ℝ) :
    PMF ((Fin (corSampleNum (Fintype.card U) δ) → (U × Fin (Fintype.card U)) × Bool) ×
      (Fin (corSampleNum (Fintype.card U) δ) → BitString (corSampleHashBits C δ)) × U) :=
  (Cslib.Probability.PMF.iid (singleTrial P) (corSampleNum (Fintype.card U) δ)).bind fun tr =>
    (PMF.uniformOfFintype (Fin (corSampleNum (Fintype.card U) δ) →
        BitString (corSampleHashBits C δ))).bind fun h =>
      P.map fun xfb => (tr, h, xfb)

/-- Deterministic outcome readout from `fullSpacePMF`. -/
private noncomputable def readoutRun (Q : PMF U) (C δ : ℝ)
    (ω : (Fin (corSampleNum (Fintype.card U) δ) → (U × Fin (Fintype.card U)) × Bool) ×
      (Fin (corSampleNum (Fintype.card U) δ) → BitString (corSampleHashBits C δ)) × U) :
    U × Option U × BitString (corSampleMsgBits C δ) :=
  let tr := ω.1
  let h := ω.2.1
  let xfb := ω.2.2
  let seed : CorSampleSeed U C δ := (fun j => (tr j).1, h)
  match firstTrue (fun j => (tr j).2) with
  | some i =>
    let msg := packCorMsg true (h i)
    ((tr i).1.1, corSampleBob Q C δ seed msg, msg)
  | none =>
    let msg := packCorMsg false (fun _ => false)
    (xfb, corSampleBob Q C δ seed msg, msg)

private theorem fullSpacePMF_map_fst (P : PMF U) (C δ : ℝ) :
    (fullSpacePMF P C δ).map Prod.fst =
      Cslib.Probability.PMF.iid (singleTrial P) (corSampleNum (Fintype.card U) δ) := by
  unfold fullSpacePMF
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_eq_pure, PMF.bind_const,
    PMF.bind_pure]

/-- For a coordinate event `A` at index `i` (implying `t.2 = true`), the probability under
`fullSpacePMF` that `firstTrue = some i` and `tr i ∈ A` is `(1 - 1/|U|)^i * Pr[A]`. -/
private theorem fullSpacePMF_find_some_prob (P : PMF U) (C δ : ℝ)
    (i : Fin (corSampleNum (Fintype.card U) δ))
    (A : Set ((U × Fin (Fintype.card U)) × Bool)) (hA : ∀ t ∈ A, t.2 = true) :
    ((fullSpacePMF P C δ).toOuterMeasure
      {ω | firstTrue (fun j => (ω.1 j).2) = some i ∧ ω.1 i ∈ A}).toReal =
      (1 - (Fintype.card U : ℝ)⁻¹) ^ i.val * ((singleTrial P).toOuterMeasure A).toReal := by
  classical
  let N := corSampleNum (Fintype.card U) δ
  let m : ℕ := Fintype.card U
  let b : ℕ := corSampleHashBits C δ
  let E : Fin N → Set ((U × Fin m) × Bool) := fun k =>
    if k < i then {t | t.2 = false}
    else if k = i then A
    else Set.univ
  have hpre : {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
      firstTrue (fun j => (ω.1 j).2) = some i ∧ ω.1 i ∈ A} =
      Prod.fst ⁻¹' {tr | ∀ k : Fin N, tr k ∈ E k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, firstTrue_eq_some_iff]
    constructor
    · rintro ⟨⟨_, hmin⟩, hiA⟩ k
      dsimp only [E]
      by_cases hlt : k < i
      · simp [hlt, hmin k hlt]
      · by_cases heq : k = i
        · subst heq; simp [hiA]
        · simp [hlt, heq]
    · intro hall
      have hiA : ω.1 i ∈ A := by simpa [E] using hall i
      refine ⟨⟨hA _ hiA, fun k hk => ?_⟩, hiA⟩
      have := hall k
      simpa [E, hk] using this
  rw [hpre, ← PMF.toOuterMeasure_map_apply, fullSpacePMF_map_fst, iid_coord_event_prob,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hiE : E i = A := by simp [E]
  rw [hiE]
  congr 1
  have hrest : ∀ k ∈ Finset.univ.erase i,
      ((singleTrial P).toOuterMeasure (E k)).toReal = if k < i then 1 - (m : ℝ)⁻¹ else 1 := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    dsimp only [E]
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte]; exact singleTrial_reject_prob P
    · simp only [hlt, hki, ↓reduceIte, pmf_toOuterMeasure_univ]
  rw [Finset.prod_congr rfl hrest, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hf : (Finset.univ.erase i).filter (fun k : Fin N => k < i) =
      Finset.univ.filter (fun k : Fin N => k.val < i.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Fin.lt_def]
    exact ⟨And.right, fun h => ⟨ne_of_lt (Fin.lt_def.mpr h), h⟩⟩
  rw [hf, Fin.card_filter_val_lt, min_eq_right i.isLt.le]

/-- The protocol `corSampleRun` equals the pushforward of `fullSpacePMF` under `readoutRun`. -/
private theorem corSampleRun_eq_map_fullSpacePMF (P Q : PMF U) (C δ : ℝ) :
    corSampleRun P Q C δ = (fullSpacePMF P C δ).map (readoutRun Q C δ) := by
  classical
  set N := corSampleNum (Fintype.card U) δ
  set b := corSampleHashBits C δ
  have hseed : corSampleSeedPMF U C δ =
      (PMF.uniformOfFintype (Fin N → U × Fin (Fintype.card U))).bind fun seq =>
        (PMF.uniformOfFintype (Fin N → BitString b)).map fun h => (seq, h) := by
    ext ⟨seq, h⟩
    rw [corSampleSeedPMF, PMF.uniformOfFintype_apply,
      Cslib.Probability.PMF.bind_map_prodMk_apply, PMF.uniformOfFintype_apply,
      PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
  have hiid : (PMF.uniformOfFintype (Fin N → U × Fin (Fintype.card U))).bind (fun seq =>
      (Cslib.Probability.PMF.pi fun j =>
        bernPMF (aliceCellProb P (seq j).1 (seq j).2)
          (aliceCellProb_nonneg P _ _) (aliceCellProb_le_one P _ _)).map fun a =>
        fun j => (seq j, a j)) =
      Cslib.Probability.PMF.iid (singleTrial P) N := by
    rw [← Cslib.Probability.PMF.iid_uniformOfFintype (α := U × Fin (Fintype.card U)) N]
    rw [Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.iid_eq_pi]
    ext tr
    simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
    rw [Finset.sum_eq_single (fun j => (tr j).1)]
    · rw [Finset.sum_eq_single (fun j => (tr j).2)]
      · simp only [↓reduceIte, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold singleTrial
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (tr j).1]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (tr j).2]
          · simp
          · intro b' _ hb'
            have hne : tr j ≠ ((tr j).1, b') := fun h => hb' (congrArg Prod.snd h).symm
            simp [hne]
          · simp
        · intro p _ hp
          have h0 : (PMF.map (fun a => (p, a)) (bernPMF (aliceCellProb P p.1 p.2)
              (aliceCellProb_nonneg P _ _) (aliceCellProb_le_one P _ _))) (tr j) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun b' _ => by
              have hne : tr j ≠ (p, b') := fun h => hp (congrArg Prod.fst h).symm
              simp [hne]
          rw [h0, mul_zero]
        · simp
      · intro a _ ha
        have hne : tr ≠ fun j => ((tr j).1, a j) := fun h => ha (by
          funext j; exact (congrArg Prod.snd (congrFun h j)).symm)
        simp [hne]
      · simp
    · intro seq _ hseq
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
      have hne : tr ≠ fun j => (seq j, a j) := fun h => hseq (by
        funext j; exact (congrArg Prod.fst (congrFun h j)).symm)
      simp [hne]
    · simp
  unfold corSampleRun fullSpacePMF
  rw [hseed, PMF.bind_bind]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  rw [← hiid, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun seq => ?_)
  rw [PMF.bind_comm]
  simp only [corSampleAlice, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun h => ?_)
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  cases hfind : firstTrue a with
  | none =>
    simp only [PMF.map_comp, Function.comp_def, readoutRun, hfind]
  | some i =>
    simp only [readoutRun, hfind, pmf_map_pure, PMF.map_comp, Function.comp_def,
      pmf_map_const_eq_pure]

/-- Failure bound: `(1 - 1/m)^(2 t m) < δ / 2` for `m ≥ 1` and `δ ∈ (0, 1/2)`. -/
private theorem fail_prob_lt_half_delta {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    (1 - (m : ℝ)⁻¹) ^ corSampleNum m δ < δ / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbase_nn : 0 ≤ 1 - (m : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have h1 : (1 - (m : ℝ)⁻¹) ^ m ≤ Real.exp (-1) := by
    have hstep : 1 - (m : ℝ)⁻¹ ≤ Real.exp (-(m : ℝ)⁻¹) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(m : ℝ)⁻¹)
    calc
      (1 - (m : ℝ)⁻¹) ^ m ≤ (Real.exp (-(m : ℝ)⁻¹)) ^ m :=
        pow_le_pow_left₀ hbase_nn hstep m
      _ = Real.exp ((m : ℝ) * (-(m : ℝ)⁻¹)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-1) := by congr 1; field_simp [hm_pos.ne']
  have ht_ge : 2 * Real.logb 2 (2 / δ) ≤ (corSampleRounds δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have h2t : Real.log (2 / δ) < 2 * (corSampleRounds δ : ℝ) := by
    have hlogb : Real.log (2 / δ) < Real.logb 2 (2 / δ) := by
      rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
      nlinarith
    linarith
  calc
    (1 - (m : ℝ)⁻¹) ^ corSampleNum m δ
      = ((1 - (m : ℝ)⁻¹) ^ m) ^ (2 * corSampleRounds δ) := by
          rw [← pow_mul]; congr 1; unfold corSampleNum; ring
    _ ≤ (Real.exp (-1)) ^ (2 * corSampleRounds δ) :=
          pow_le_pow_left₀ (pow_nonneg hbase_nn m) h1 _
    _ = Real.exp (-(2 * (corSampleRounds δ : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ < Real.exp (-Real.log (2 / δ)) := Real.exp_lt_exp.mpr (by linarith)
    _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]

/-- Exact marginal of Alice's output in `corSampleRun` equals `P`. -/
theorem corSampleRun_map_fst (P Q : PMF U) (C δ : ℝ) :
    (corSampleRun P Q C δ).map Prod.fst = P := by
  classical
  let N := corSampleNum (Fintype.card U) δ
  let m : ℕ := Fintype.card U
  let b : ℕ := corSampleHashBits C δ
  rw [corSampleRun_eq_map_fullSpacePMF, PMF.map_comp]
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : (Prod.fst ∘ readoutRun Q C δ) ⁻¹' {x} =
      (⋃ i : Fin N, {ω | firstTrue (fun j => (ω.1 j).2) = some i ∧ (ω.1 i).1.1 = x}) ∪
      {ω | firstTrue (fun j => (ω.1 j).2) = none ∧ ω.2.2 = x} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_iUnion, Set.mem_ofPred_eq, readoutRun]
    cases firstTrue (fun j => (ω.1 j).2) <;> simp
  rw [hpre, pmf_toOuterMeasure_union_disjoint, pmf_toOuterMeasure_iUnion_disjoint]
  · have hterm_i : ∀ i : Fin N,
        ((fullSpacePMF P C δ).toOuterMeasure
          {ω | firstTrue (fun j => (ω.1 j).2) = some i ∧ (ω.1 i).1.1 = x}).toReal =
          (1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ)) := by
      intro i
      have heq :
          {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
            firstTrue (fun j => (ω.1 j).2) = some i ∧ (ω.1 i).1.1 = x} =
          {ω | firstTrue (fun j => (ω.1 j).2) = some i ∧
            ω.1 i ∈ {t | t.1.1 = x ∧ t.2 = true}} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨hf, hx⟩ => ⟨hf, hx, ((firstTrue_eq_some_iff _ _).mp hf).1⟩,
          fun ⟨hf, hx, _⟩ => ⟨hf, hx⟩⟩
      rw [heq, fullSpacePMF_find_some_prob P C δ i {t | t.1.1 = x ∧ t.2 = true} (fun _ h => h.2),
        singleTrial_true_eq]
    have hterm_none :
        ((fullSpacePMF P C δ).toOuterMeasure
          {ω | firstTrue (fun j => (ω.1 j).2) = none ∧ ω.2.2 = x}).toReal =
          (1 - (m : ℝ)⁻¹) ^ N * (P x).toReal := by
      have hmap_pair : (fullSpacePMF P C δ).map (fun ω => (ω.1, ω.2.2)) =
          (Cslib.Probability.PMF.iid (singleTrial P) N).bind fun tr =>
            P.map fun xfb => (tr, xfb) := by
        unfold fullSpacePMF
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]; rfl
      have hpre' :
          {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
            firstTrue (fun j => (ω.1 j).2) = none ∧ ω.2.2 = x} =
          (fun ω => (ω.1, ω.2.2)) ⁻¹'
            ({tr | ∀ j : Fin N, tr j ∈ {t | t.2 = false}} ×ˢ {x}) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          firstTrue_eq_none_iff]
      rw [hpre', ← PMF.toOuterMeasure_map_apply, hmap_pair, pmf_toOuterMeasure_bind_map_prod,
        PMF.toOuterMeasure_apply_singleton, iid_coord_event_prob,
        Finset.prod_congr rfl fun _ _ => singleTrial_reject_prob P,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ => hterm_i i, hterm_none, ← Finset.sum_mul]
    have hgeom : (∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val) * (m : ℝ)⁻¹ =
        1 - (1 - (m : ℝ)⁻¹) ^ N := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 - (m : ℝ)⁻¹) ^ k)]
      have hmul := mul_geom_sum (1 - (m : ℝ)⁻¹) N
      rw [show (1 - (m : ℝ)⁻¹ - 1) = -(m : ℝ)⁻¹ by ring] at hmul; linarith
    calc
      (∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val) * ((P x).toReal / (m : ℝ)) +
          (1 - (m : ℝ)⁻¹) ^ N * (P x).toReal
        = ((∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val) * (m : ℝ)⁻¹ +
            (1 - (m : ℝ)⁻¹) ^ N) * (P x).toReal := by ring
      _ = (P x).toReal := by rw [hgeom]; ring
  · intro i j hij
    rw [Set.disjoint_left]; rintro ω ⟨hi, -⟩ ⟨hj, -⟩
    exact hij (Option.some.inj (hi.symm.trans hj))
  · rw [Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion.mp h1
    have hcontr := hi.symm.trans h2.1
    cases hcontr

/-- Hash collision upper bound for a fixed pair `j ≠ i`. -/
private theorem hash_collision_pair_le (P Q : PMF U) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) (x : U) (i j : Fin (corSampleNum (Fintype.card U) δ))
    (hne : j ≠ i) :
    ((fullSpacePMF P C δ).toOuterMeasure
      {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
        ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}).toReal ≤
      (δ / (2 * (corSampleNum (Fintype.card U) δ : ℝ))) *
        ((1 - (Fintype.card U : ℝ)⁻¹) ^ i.val * ((P x).toReal / (Fintype.card U : ℝ))) := by
  classical
  let m : ℕ := Fintype.card U
  let N : ℕ := corSampleNum m δ
  let b : ℕ := corSampleHashBits C δ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hmap_trh : (fullSpacePMF P C δ).map (fun ω => (ω.1, ω.2.1)) =
      (Cslib.Probability.PMF.iid (singleTrial P) N).bind fun tr =>
        (PMF.uniformOfFintype (Fin N → BitString b)).map fun h => (tr, h) := by
    unfold fullSpacePMF
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_eq_pure]
    rfl
  let E : Fin N → Set ((U × Fin m) × Bool) := fun k =>
    if k = i then {t | t.1.1 = x ∧ t.2 = true}
    else if k = j then {t | (k < i → t.2 = false) ∧ bobCellAccept Q C t.1.1 t.1.2}
    else if k < i then {t | t.2 = false}
    else Set.univ
  have hpre : {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
      firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
      ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2} =
      (fun ω => (ω.1, ω.2.1)) ⁻¹'
        ({tr | ∀ k : Fin N, tr k ∈ E k} ×ˢ {h | h j = h i}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, firstTrue_eq_some_iff]
    constructor
    · rintro ⟨⟨hi_t, hmin⟩, hx, hhash, hbob⟩
      refine ⟨fun k => ?_, hhash⟩
      dsimp only [E]
      by_cases hki : k = i
      · subst hki; simp [hx, hi_t]
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨fun hlt => hmin _ hlt, hbob⟩
        · by_cases hlt : k < i
          · simp [hki, hkj, hlt, hmin k hlt]
          · simp [hki, hkj, hlt]
    · rintro ⟨hall, hhash⟩
      have hi : (ω.1 i).1.1 = x ∧ (ω.1 i).2 = true := by simpa [E] using hall i
      have hj : (j < i → (ω.1 j).2 = false) ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2 := by
        have := hall j
        simpa [E, hne] using this
      refine ⟨⟨hi.2, fun k hk => ?_⟩, hi.1, hhash, hj.2⟩
      by_cases hkj : k = j
      · subst hkj; exact hj.1 hk
      · have := hall k
        simpa [E, ne_of_lt hk, hkj, hk] using this
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap_trh, pmf_toOuterMeasure_bind_map_prod]
  have hhash_prob : ((PMF.uniformOfFintype (Fin N → BitString b)).toOuterMeasure
      {h | h j = h i}).toReal = ((2 : ℝ) ^ b)⁻¹ := by
    rw [← Cslib.Probability.PMF.iid_uniformOfFintype (α := BitString b) N]
    have hunion : ({h : Fin N → BitString b | h j = h i} : Set (Fin N → BitString b)) =
        ⋃ v : BitString b,
          {h | ∀ k : Fin N, h k ∈ if k = i ∨ k = j then {v} else Set.univ} := by
      ext h; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun heq => ⟨h i, fun k => ?_⟩, fun ⟨v, hall⟩ => ?_⟩
      · by_cases hk : k = i ∨ k = j
        · rcases hk with rfl | rfl <;> simp [heq]
        · simp [hk]
      · exact (by simpa using hall j : h j = v).trans (by simpa using hall i : h i = v).symm
    rw [hunion, pmf_toOuterMeasure_iUnion_disjoint _ _ fun v₁ v₂ hv => by
      rw [Set.disjoint_left]; rintro h h1 h2
      exact hv ((by simpa using h1 i : h i = v₁).symm.trans (by simpa using h2 i : h i = v₂))]
    have hv : ∀ v : BitString b,
        ((Cslib.Probability.PMF.iid (PMF.uniformOfFintype (BitString b)) N).toOuterMeasure
          {h | ∀ k : Fin N, h k ∈ if k = i ∨ k = j then {v} else Set.univ}).toReal =
          (((2 : ℝ) ^ b)⁻¹) ^ 2 := by
      intro v; rw [iid_coord_event_prob]
      have hcoord : ∀ k : Fin N,
          ((PMF.uniformOfFintype (BitString b)).toOuterMeasure
            (if k = i ∨ k = j then {v} else Set.univ)).toReal =
          if k = i ∨ k = j then ((2 : ℝ) ^ b)⁻¹ else 1 := by
        intro k; by_cases hk : k = i ∨ k = j
        · simp only [hk, ↓reduceIte, PMF.toOuterMeasure_apply_singleton,
            PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat]
        · simp only [hk, ↓reduceIte, pmf_toOuterMeasure_univ]
      simp_rw [hcoord]; rw [← Finset.prod_filter, Finset.prod_const]
      have hcard2 : (Finset.univ.filter fun k : Fin N => k = i ∨ k = j).card = 2 := by
        have : Finset.univ.filter (fun k : Fin N => k = i ∨ k = j) = {i, j} := by ext k; simp
        rw [this, Finset.card_pair hne.symm]
      rw [hcard2]
    simp_rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [h2b]
  rw [hhash_prob, iid_coord_event_prob]
  have htr_le : (∏ k : Fin N, ((singleTrial P).toOuterMeasure (E k)).toReal) ≤
      ((2 : ℝ) ^ (C + 2) / (m : ℝ)) *
        ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
    have hi_val : ((singleTrial P).toOuterMeasure (E i)).toReal = (P x).toReal / (m : ℝ) := by
      simpa [E] using singleTrial_true_eq P x
    have hj_le :
        ((singleTrial P).toOuterMeasure (E j)).toReal ≤ (2 : ℝ) ^ (C + 1) / (m : ℝ) := by
      have hsub : E j ⊆ {t | bobCellAccept Q C t.1.1 t.1.2} := by
        intro t ht; simp only [E, hne, ↓reduceIte, Set.mem_ofPred_eq] at ht; exact ht.2
      exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans (singleTrial_bob_le P Q C hC)
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        ((singleTrial P).toOuterMeasure (E k)).toReal =
        ∏ k ∈ (Finset.univ.erase i).erase j, if k < i then (1 - (m : ℝ)⁻¹) else 1 := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      dsimp only [E]
      simp only [hki, hkj, ↓reduceIte]
      by_cases hlt : k < i
      · simp only [hlt, ↓reduceIte]; exact singleTrial_reject_prob P
      · simp only [hlt, ↓reduceIte, pmf_toOuterMeasure_univ]
    rw [hi_val, hrest]
    have hbase_nn : 0 ≤ 1 - (m : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := U)))
    by_cases hji : j < i
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ m) with hm1 | hm2
      · have hj0 : ((singleTrial P).toOuterMeasure (E j)).toReal = 0 := by
          have hsub : E j ⊆ {t | t.2 = false} := by
            intro t ht; simp only [E, hne, ↓reduceIte, Set.mem_ofPred_eq] at ht; exact ht.1 hji
          have hrej0 : ((singleTrial P).toOuterMeasure {t | t.2 = false}).toReal = 0 := by
            rw [singleTrial_reject_prob]
            have hm1' : (Fintype.card U : ℝ) = 1 := by exact_mod_cast hm1.symm
            rw [hm1']; norm_num
          exact le_antisymm
            ((ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)).trans_eq hrej0)
            ENNReal.toReal_nonneg
        rw [hj0, mul_zero, zero_mul]
        positivity
      · have hhalf : (1 / 2 : ℝ) ≤ 1 - (m : ℝ)⁻¹ := by
          have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          have : (m : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hm_pos (by norm_num)]; linarith
          linarith
        have hrest_pow : (∏ k ∈ (Finset.univ.erase i).erase j,
            if k < i then (1 - (m : ℝ)⁻¹) else 1) = (1 - (m : ℝ)⁻¹) ^ (i.val - 1) := by
          rw [← Finset.prod_filter, Finset.prod_const]
          congr 1
          have hcard_lt : (Finset.univ.filter fun k : Fin N => k < i).card = i.val := by
            have : Finset.univ.filter (fun k : Fin N => k < i) =
                Finset.univ.filter (fun k : Fin N => k.val < i.val) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            rw [this, Fin.card_filter_val_lt, min_eq_right i.isLt.le]
          have hfilt : ((Finset.univ.erase i).erase j).filter (fun k : Fin N => k < i) =
              (Finset.univ.filter (fun k : Fin N => k < i)).erase j := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun ⟨⟨hkj, _⟩, hklt⟩ => ⟨hkj, hklt⟩,
              fun ⟨hkj, hklt⟩ => ⟨⟨hkj, ne_of_lt hklt⟩, hklt⟩⟩
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩),
            hcard_lt]
        rw [hrest_pow]
        have hi1 : 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le j.val) hji)
        have hpow_le : (1 - (m : ℝ)⁻¹) ^ (i.val - 1) ≤ 2 * (1 - (m : ℝ)⁻¹) ^ i.val := by
          have : (1 - (m : ℝ)⁻¹) ^ i.val =
              (1 - (m : ℝ)⁻¹) ^ (i.val - 1) * (1 - (m : ℝ)⁻¹) := by
            rw [← pow_succ, Nat.sub_add_cancel hi1]
          rw [this]; nlinarith [pow_nonneg hbase_nn (i.val - 1)]
        have h2C : (2 : ℝ) ^ (C + 2) = 2 * (2 : ℝ) ^ (C + 1) := by
          rw [show C + 2 = (C + 1) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one, mul_comm]
        calc
          (1 - (m : ℝ)⁻¹) ^ (i.val - 1) * ((singleTrial P).toOuterMeasure (E j)).toReal *
              ((P x).toReal / (m : ℝ))
            ≤ (2 * (1 - (m : ℝ)⁻¹) ^ i.val) * ((2 : ℝ) ^ (C + 1) / (m : ℝ)) *
                ((P x).toReal / (m : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
              exact mul_le_mul hpow_le hj_le ENNReal.toReal_nonneg
                (mul_nonneg zero_le_two (pow_nonneg hbase_nn i.val))
          _ = ((2 : ℝ) ^ (C + 2) / (m : ℝ)) *
                ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) := by rw [h2C]; ring
    · have hrest_pow : (∏ k ∈ (Finset.univ.erase i).erase j,
          if k < i then (1 - (m : ℝ)⁻¹) else 1) = (1 - (m : ℝ)⁻¹) ^ i.val := by
        rw [← Finset.prod_filter, Finset.prod_const]; congr 1
        have hfilt : ((Finset.univ.erase i).erase j).filter (fun k : Fin N => k < i) =
            Finset.univ.filter (fun k : Fin N => k.val < i.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
            Fin.lt_def]
          exact ⟨And.right, fun hklt =>
            ⟨⟨fun heq => hji (Fin.lt_def.mpr (heq ▸ hklt)),
              ne_of_lt (Fin.lt_def.mpr hklt)⟩, hklt⟩⟩
        rw [hfilt, Fin.card_filter_val_lt, min_eq_right i.isLt.le]
      rw [hrest_pow]
      have h2C : (2 : ℝ) ^ (C + 1) ≤ (2 : ℝ) ^ (C + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc
        (1 - (m : ℝ)⁻¹) ^ i.val * ((singleTrial P).toOuterMeasure (E j)).toReal *
            ((P x).toReal / (m : ℝ))
          ≤ (1 - (m : ℝ)⁻¹) ^ i.val * ((2 : ℝ) ^ (C + 1) / (m : ℝ)) *
              ((P x).toReal / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
            exact mul_le_mul_of_nonneg_left hj_le (pow_nonneg hbase_nn i.val)
        _ ≤ (1 - (m : ℝ)⁻¹) ^ i.val * ((2 : ℝ) ^ (C + 2) / (m : ℝ)) *
              ((P x).toReal / (m : ℝ)) := by gcongr
        _ = ((2 : ℝ) ^ (C + 2) / (m : ℝ)) *
              ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) := by ring
  have hb_ge :
      C + Real.logb 2 (8 / δ) + Real.logb 2 (2 * (corSampleRounds δ : ℝ)) ≤ (b : ℝ) :=
    Nat.le_ceil _
  have ht_pos : (0 : ℝ) < corSampleRounds δ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have h2b_ge : (2 : ℝ) ^ C * (8 / δ) * (2 * (corSampleRounds δ : ℝ)) ≤ (2 : ℝ) ^ b := by
    calc
      (2 : ℝ) ^ C * (8 / δ) * (2 * (corSampleRounds δ : ℝ))
        = (2 : ℝ) ^ (C + Real.logb 2 (8 / δ) +
            Real.logb 2 (2 * (corSampleRounds δ : ℝ))) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_logb two_pos (by norm_num) (div_pos (by norm_num) hδ0),
            Real.rpow_logb two_pos (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_ge
      _ = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
  have hratio :
      (2 : ℝ) ^ (C + 2) / (m : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ δ / (2 * (N : ℝ)) := by
    have hN_eq : (N : ℝ) = 2 * (corSampleRounds δ : ℝ) * (m : ℝ) := by
      unfold N corSampleNum; push_cast; ring
    have h2C2 : (2 : ℝ) ^ (C + 2) = 4 * (2 : ℝ) ^ C := by
      rw [Real.rpow_add two_pos]; norm_num; ring
    rw [hN_eq, h2C2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      4 * (2 : ℝ) ^ C / (m : ℝ) * (2 * (2 * (corSampleRounds δ : ℝ) * (m : ℝ)))
        = δ * ((2 : ℝ) ^ C * (8 / δ) * (2 * (corSampleRounds δ : ℝ))) := by
            field_simp [hm_pos.ne', hδ0.ne']; ring
      _ ≤ δ * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_left h2b_ge hδ0.le
  calc
    (∏ k : Fin N, ((singleTrial P).toOuterMeasure (E k)).toReal) * ((2 : ℝ) ^ b)⁻¹
      ≤ (((2 : ℝ) ^ (C + 2) / (m : ℝ)) *
          ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ)))) * ((2 : ℝ) ^ b)⁻¹ :=
        mul_le_mul_of_nonneg_right htr_le (by positivity)
    _ = ((2 : ℝ) ^ (C + 2) / (m : ℝ) * ((2 : ℝ) ^ b)⁻¹) *
          ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) := by ring
    _ ≤ (δ / (2 * (N : ℝ))) *
          ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hratio (by
          refine mul_nonneg (pow_nonneg ?_ _) (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
          exact sub_nonneg.mpr
            (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := U))))

/-- Communication cost bound for `corSampleMsgBits`: at most `C + 2 log₂(1/δ) + 10` bits. -/
theorem corSampleMsgBits_le {C δ : ℝ} (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (corSampleMsgBits C δ : ℝ) ≤ C + 2 * Real.logb 2 (1 / δ) + 10 := by
  have hlog_inv : 1 < Real.logb 2 (1 / δ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos one_pos hδ0), Real.rpow_one,
      lt_div_iff₀ hδ0]
    linarith
  have hlog2d : Real.logb 2 (2 / δ) = 1 + Real.logb 2 (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
      Real.logb_mul two_ne_zero (div_pos one_pos hδ0).ne', Real.logb_self_eq_one (by norm_num)]
  have ht_le : (corSampleRounds δ : ℝ) ≤ 2 * Real.logb 2 (2 / δ) + 1 := by
    unfold corSampleRounds
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one (by linarith)).le
  have h2t_le : 2 * (corSampleRounds δ : ℝ) ≤ 16 * (1 / δ) := by
    have hlog_le_two : Real.logb 2 (1 / δ) ≤ 2 * (1 / δ) := by
      have hln : Real.log (1 / δ) ≤ 1 / δ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hδ0)
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos two_pos]
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have h1d : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      nlinarith
    have h1d : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    linarith
  have hlog_2t : Real.logb 2 (2 * (corSampleRounds δ : ℝ)) ≤ 4 + Real.logb 2 (1 / δ) := by
    have ht_pos : (0 : ℝ) < 2 * (corSampleRounds δ : ℝ) := by
      have : 1 ≤ corSampleRounds δ := le_max_left _ _
      exact mul_pos two_pos (by exact_mod_cast this)
    calc
      Real.logb 2 (2 * (corSampleRounds δ : ℝ))
        ≤ Real.logb 2 (16 * (1 / δ)) :=
          Real.logb_le_logb_of_le (by norm_num) ht_pos h2t_le
      _ = 4 + Real.logb 2 (1 / δ) := by
          rw [Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne',
            show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          ring
  have hlog8 : Real.logb 2 (8 / δ) = 3 + Real.logb 2 (1 / δ) := by
    rw [show (8 / δ : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (1 / δ) by norm_num; ring,
      Real.logb_mul (by norm_num) (div_pos one_pos hδ0).ne',
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have harg_nn : 0 ≤ C + Real.logb 2 (8 / δ) + Real.logb 2 (2 * (corSampleRounds δ : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ corSampleRounds δ := by exact_mod_cast le_max_left 1 _
    have h1 : 0 ≤ Real.logb 2 (2 * (corSampleRounds δ : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  change ((corSampleHashBits C δ + 1 : ℕ) : ℝ) ≤ _
  unfold corSampleHashBits
  push_cast
  have hceil :
      (Nat.ceil (C + Real.logb 2 (8 / δ) + Real.logb 2 (2 * (corSampleRounds δ : ℝ))) : ℝ) ≤
        C + Real.logb 2 (8 / δ) + Real.logb 2 (2 * (corSampleRounds δ : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one harg_nn).le
  linarith

/-- One-way correlated sampling with bounded communication:
1. Communication length is at most `C + 2 * log₂(1 / δ) + 10` bits.
2. Alice's output has exact marginal distribution `P`.
3. For every `x`, the joint probability that Alice outputs `x` and Bob outputs `some x`
   is at least `(min 1 (2 ^ C * Q x / P x) - δ) * P x`.
4. For every `x`, the joint probability that Alice outputs `x` and Bob outputs `some x'`
   with `x' ≠ x` is at most `δ * P x`. -/
theorem oneWayCorrelatedSampling (P Q : PMF U) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (corSampleMsgBits C δ : ℝ) ≤ C + 2 * Real.logb 2 (1 / δ) + 10 ∧
    (corSampleRun P Q C δ).map Prod.fst = P ∧
    (∀ x : U,
      (min 1 ((2 : ℝ) ^ C * (Q x).toReal / (P x).toReal) - δ) * (P x).toReal ≤
        ((corSampleRun P Q C δ).toOuterMeasure {z | z.1 = x ∧ z.2.1 = some x}).toReal) ∧
    (∀ x : U,
      ((corSampleRun P Q C δ).toOuterMeasure
        {z | z.1 = x ∧ ∃ x', z.2.1 = some x' ∧ x' ≠ x}).toReal ≤
        δ * (P x).toReal) := by
  classical
  let m : ℕ := Fintype.card U
  let N : ℕ := corSampleNum m δ
  let b : ℕ := corSampleHashBits C δ
  have hbase_nn : 0 ≤ 1 - (m : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := U)))
  have hgeom : (∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val) * (m : ℝ)⁻¹ =
      1 - (1 - (m : ℝ)⁻¹) ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 - (m : ℝ)⁻¹) ^ k)]
    have hmul := mul_geom_sum (1 - (m : ℝ)⁻¹) N
    rw [show (1 - (m : ℝ)⁻¹ - 1) = -(m : ℝ)⁻¹ by ring] at hmul; linarith
  have hfail : (1 - (m : ℝ)⁻¹) ^ N < δ / 2 :=
    fail_prob_lt_half_delta Fintype.card_pos hδ0 hδ1
  have hcol_le : ∀ x : U,
      ((fullSpacePMF P C δ).toOuterMeasure
        {ω | ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          ∃ j : Fin N, j ≠ i ∧ ω.2.1 j = ω.2.1 i ∧
            bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}).toReal ≤
      (δ / 2) * (P x).toReal := by
    intro x
    have hle_sum : ((fullSpacePMF P C δ).toOuterMeasure
        {ω | ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          ∃ j : Fin N, j ≠ i ∧ ω.2.1 j = ω.2.1 i ∧
            bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}).toReal ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((fullSpacePMF P C δ).toOuterMeasure
            {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
              ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}).toReal := by
      have heq1 : {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
          ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          ∃ j : Fin N, j ≠ i ∧ ω.2.1 j = ω.2.1 i ∧
            bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2} =
          ⋃ i ∈ (Finset.univ : Finset (Fin N)),
            ⋃ j ∈ Finset.univ.erase i,
              {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
                ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Finset.mem_erase,
          true_and, and_true, exists_prop]
        exact ⟨fun ⟨i, hi, hx, j, hne, hh, hb⟩ => ⟨i, j, hne, hi, hx, hh, hb⟩,
          fun ⟨i, j, hne, hi, hx, hh, hb⟩ => ⟨i, hi, hx, j, hne, hh, hb⟩⟩
      rw [heq1]
      exact (pmf_toOuterMeasure_biUnion_le _ _ _).trans
        (Finset.sum_le_sum fun i _ => pmf_toOuterMeasure_biUnion_le _ _ _)
    refine hle_sum.trans ?_
    calc
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((fullSpacePMF P C δ).toOuterMeasure
            {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
              ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}).toReal
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i,
            (δ / (2 * (N : ℝ))) * ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            hash_collision_pair_le P Q hC hδ0 hδ1 x i j (Finset.mem_erase.mp hj).1
      _ ≤ ∑ i : Fin N, (N : ℝ) * ((δ / (2 * (N : ℝ))) *
            ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      _ = (δ / 2) * ((∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val) * (m : ℝ)⁻¹) *
            (P x).toReal := by
          have hN_ne : (N : ℝ) ≠ 0 := by
            have : 0 < corSampleRounds δ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
            exact Nat.cast_ne_zero.mpr (by unfold N corSampleNum; positivity)
          have : ∀ i : Fin N,
              (N : ℝ) * ((δ / (2 * (N : ℝ))) *
                ((1 - (m : ℝ)⁻¹) ^ i.val * ((P x).toReal / (m : ℝ)))) =
              (δ / 2) * ((1 - (m : ℝ)⁻¹) ^ i.val * ((m : ℝ)⁻¹ * (P x).toReal)) := by
            intro i; field_simp [hN_ne]
          simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ = (δ / 2) * (1 - (1 - (m : ℝ)⁻¹) ^ N) * (P x).toReal := by rw [hgeom]
      _ ≤ (δ / 2) * 1 * (P x).toReal := by gcongr; linarith [pow_nonneg hbase_nn N]
      _ = (δ / 2) * (P x).toReal := by ring
  refine ⟨corSampleMsgBits_le hC hδ0 hδ1, corSampleRun_map_fst P Q C δ, ?_, ?_⟩
  · intro x
    rw [corSampleRun_eq_map_fullSpacePMF, PMF.toOuterMeasure_map_apply]
    let EGood : Set _ :=
      {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
        ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          bobCellAccept Q C (ω.1 i).1.1 (ω.1 i).1.2}
    let ECol : Set _ :=
      {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
        ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          ∃ j : Fin N, j ≠ i ∧ ω.2.1 j = ω.2.1 i ∧
            bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}
    have hsub : EGood \ ECol ⊆
        readoutRun Q C δ ⁻¹' {z | z.1 = x ∧ z.2.1 = some x} := by
      rintro ω ⟨⟨i, hfind, hx, hbob⟩, hnocol⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, readoutRun]
      have hfind' : firstTrue (fun j => (ω.1 j).2) = some i := hfind
      rw [hfind']
      refine ⟨hx, ?_⟩
      unfold corSampleBob
      simp only [packCorMsg, Fin.cons_zero, Fin.tail_cons, Bool.true_eq_false, ↓reduceIte]
      have hcand_eq : Finset.univ.filter (fun j : Fin N =>
          ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hh, hb⟩ => by
          by_contra hne; exact hnocol ⟨i, hfind, hx, j, hne, hh, hb⟩,
          fun h => by subst h; exact ⟨rfl, hbob⟩⟩
      split_ifs with hcard
      · have hch := Classical.choose_spec (Finset.card_eq_one.mp hcard)
        have hcand_eq' : Finset.univ.filter (fun j : Fin N =>
            ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2) = {i} := by
          convert hcand_eq
        have hsing : ({i} : Finset (Fin N)) =
            {Classical.choose (Finset.card_eq_one.mp hcard)} := hcand_eq'.symm.trans hch
        rw [Finset.singleton_injective hsing.symm, hx]
      · exfalso; apply hcard
        have hcand_eq' : Finset.univ.filter (fun j : Fin N =>
            ω.2.1 j = ω.2.1 i ∧ bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2) = {i} := by
          convert hcand_eq
        rw [hcand_eq']; rfl
    have hEGood_ge :
        (1 - (1 - (m : ℝ)⁻¹) ^ N) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) ≤
        ((fullSpacePMF P C δ).toOuterMeasure EGood).toReal := by
      have hEGood_sum : ((fullSpacePMF P C δ).toOuterMeasure EGood).toReal =
          ∑ i : Fin N, ((fullSpacePMF P C δ).toOuterMeasure
            {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
              bobCellAccept Q C (ω.1 i).1.1 (ω.1 i).1.2}).toReal := by
        have heq : EGood = ⋃ i : Fin N, {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧
            (ω.1 i).1.1 = x ∧ bobCellAccept Q C (ω.1 i).1.1 (ω.1 i).1.2} := by
          ext ω; simp [EGood]
        rw [heq]
        refine pmf_toOuterMeasure_iUnion_disjoint _ _ fun i j hij => ?_
        rw [Set.disjoint_left]; rintro ω ⟨hi, -⟩ ⟨hj, -⟩
        exact hij (Option.some.inj (hi.symm.trans hj))
      rw [hEGood_sum]
      have hterm_ge : ∀ i : Fin N,
          (1 - (m : ℝ)⁻¹) ^ i.val *
              (min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) / (m : ℝ)) ≤
            ((fullSpacePMF P C δ).toOuterMeasure
              {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
                bobCellAccept Q C (ω.1 i).1.1 (ω.1 i).1.2}).toReal := by
        intro i
        have heq : {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
            firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
            bobCellAccept Q C (ω.1 i).1.1 (ω.1 i).1.2} =
            {ω | firstTrue (fun k => (ω.1 k).2) = some i ∧
              ω.1 i ∈ {t | t.1.1 = x ∧ t.2 = true ∧ bobCellAccept Q C t.1.1 t.1.2}} := by
          ext ω; simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨hf, hx, hb⟩ => ⟨hf, hx, ((firstTrue_eq_some_iff _ _).mp hf).1, hb⟩,
            fun ⟨hf, hx, _, hb⟩ => ⟨hf, hx, hb⟩⟩
        rw [heq, fullSpacePMF_find_some_prob P C δ i
          {t | t.1.1 = x ∧ t.2 = true ∧ bobCellAccept Q C t.1.1 t.1.2} (fun _ h => h.2.1)]
        exact mul_le_mul_of_nonneg_left (singleTrial_bob_and_true_ge P Q C x)
          (pow_nonneg hbase_nn i.val)
      calc
        (1 - (1 - (m : ℝ)⁻¹) ^ N) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal)
          = ∑ i : Fin N, (1 - (m : ℝ)⁻¹) ^ i.val *
              (min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) / (m : ℝ)) := by
            rw [← Finset.sum_mul, ← hgeom]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => hterm_ge i
    have hdiff : ((fullSpacePMF P C δ).toOuterMeasure EGood).toReal -
        ((fullSpacePMF P C δ).toOuterMeasure ECol).toReal ≤
        ((fullSpacePMF P C δ).toOuterMeasure (EGood \ ECol)).toReal := by
      have h1 : ((fullSpacePMF P C δ).toOuterMeasure EGood).toReal ≤
          ((fullSpacePMF P C δ).toOuterMeasure ((EGood \ ECol) ∪ ECol)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono fun ω h => by by_cases hc : ω ∈ ECol <;> simp [h, hc])
      have h2 : ((fullSpacePMF P C δ).toOuterMeasure ((EGood \ ECol) ∪ ECol)).toReal ≤
          ((fullSpacePMF P C δ).toOuterMeasure (EGood \ ECol)).toReal +
            ((fullSpacePMF P C δ).toOuterMeasure ECol).toReal :=
        ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      linarith
    have hmono : ((fullSpacePMF P C δ).toOuterMeasure (EGood \ ECol)).toReal ≤
        ((fullSpacePMF P C δ).toOuterMeasure
          (readoutRun Q C δ ⁻¹' {z | z.1 = x ∧ z.2.1 = some x})).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    have hmin_mul : min 1 ((2 : ℝ) ^ C * (Q x).toReal / (P x).toReal) * (P x).toReal =
        min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) := by
      by_cases hP0 : (P x).toReal = 0
      · rw [hP0, mul_zero, min_eq_left (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
      · rw [min_mul_of_nonneg _ _ ENNReal.toReal_nonneg, one_mul, div_mul_cancel₀ _ hP0]
    have hstep1 : min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) - (δ / 2) * (P x).toReal ≤
        (1 - (1 - (m : ℝ)⁻¹) ^ N) * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) := by
      have : (1 - (m : ℝ)⁻¹) ^ N * min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) ≤
          (δ / 2) * (P x).toReal :=
        mul_le_mul hfail.le (min_le_left _ _)
          (le_min ENNReal.toReal_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
          (by linarith)
      linarith
    calc
      (min 1 ((2 : ℝ) ^ C * (Q x).toReal / (P x).toReal) - δ) * (P x).toReal
        = (min (P x).toReal ((2 : ℝ) ^ C * (Q x).toReal) - (δ / 2) * (P x).toReal) -
            (δ / 2) * (P x).toReal := by rw [sub_mul, hmin_mul]; ring
      _ ≤ ((fullSpacePMF P C δ).toOuterMeasure EGood).toReal -
            ((fullSpacePMF P C δ).toOuterMeasure ECol).toReal :=
            sub_le_sub (hstep1.trans hEGood_ge) (hcol_le x)
      _ ≤ ((fullSpacePMF P C δ).toOuterMeasure (EGood \ ECol)).toReal := hdiff
      _ ≤ _ := hmono
  · intro x
    rw [corSampleRun_eq_map_fullSpacePMF, PMF.toOuterMeasure_map_apply]
    let ECol : Set _ :=
      {ω : (Fin N → (U × Fin m) × Bool) × (Fin N → BitString b) × U |
        ∃ i : Fin N, firstTrue (fun k => (ω.1 k).2) = some i ∧ (ω.1 i).1.1 = x ∧
          ∃ j : Fin N, j ≠ i ∧ ω.2.1 j = ω.2.1 i ∧
            bobCellAccept Q C (ω.1 j).1.1 (ω.1 j).1.2}
    have hsub : readoutRun Q C δ ⁻¹'
        {z | z.1 = x ∧ ∃ x', z.2.1 = some x' ∧ x' ≠ x} ⊆ ECol := by
      intro ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, readoutRun] at hω
      cases hfind : firstTrue (fun k => (ω.1 k).2) with
      | none =>
        simp only [hfind, corSampleBob, packCorMsg, Fin.cons_zero, ↓reduceIte] at hω
        rcases hω.2 with ⟨_, hnone, _⟩; cases hnone
      | some i =>
        simp only [hfind] at hω; rcases hω with ⟨hx, x', hbob, hne_x⟩
        unfold corSampleBob at hbob
        simp only [packCorMsg, Fin.cons_zero, Fin.tail_cons,
          Bool.true_eq_false, ↓reduceIte] at hbob
        split_ifs at hbob with hcard1
        let j := Classical.choose (Finset.card_eq_one.mp hcard1)
        have hj_spec := Classical.choose_spec (Finset.card_eq_one.mp hcard1)
        have hj_mem : j ∈ Finset.univ.filter (fun k : Fin N =>
            ω.2.1 k = ω.2.1 i ∧ bobCellAccept Q C (ω.1 k).1.1 (ω.1 k).1.2) := by
          rw [hj_spec]; exact Finset.mem_singleton_self j
        have hj_prop := (Finset.mem_filter.mp hj_mem).2
        have hj_val : (ω.1 j).1.1 = x' := Option.some.inj hbob
        exact ⟨i, hfind, hx, j, fun heq => hne_x (by rw [← hj_val, heq, hx]),
          hj_prop.1, hj_prop.2⟩
    calc
      ((fullSpacePMF P C δ).toOuterMeasure
          (readoutRun Q C δ ⁻¹' {z | z.1 = x ∧ ∃ x', z.2.1 = some x' ∧ x' ≠ x})).toReal
        ≤ ((fullSpacePMF P C δ).toOuterMeasure ECol).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)
      _ ≤ (δ / 2) * (P x).toReal := hcol_le x
      _ ≤ δ * (P x).toReal := by nlinarith [ENNReal.toReal_nonneg (a := P x)]

end Protocol

end CslibFrontier.Probability.CorrelatedSampling
