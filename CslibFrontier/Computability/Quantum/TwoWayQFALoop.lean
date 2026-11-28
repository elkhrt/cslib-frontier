module

public import CslibFrontier.Computability.Quantum.TwoWayQFALoopRound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric Repeat-Until-Exit Loop Theorems for 2QCFAs

This module proves the exact acceptance probability and expected running-time bound for
`CslibFrontier.Computability.TwoWayQFA.repeatUntilExit` using the single-round decomposition from
`CslibFrontier.Computability.Quantum.TwoWayQFALoopRound`.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit_acceptProb`: exact acceptance probability
  `p_acc(M_check, w) * p_acc(M_exit, w) / (1 - p_acc(M_check, w) * p_rej(M_exit, w))`.
* `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit_expectedTime_le`: expected running-time
  bound in terms of `(1 - p_acc(M_check, w) * p_rej(M_exit, w))⁻¹` and single-round runtime.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

namespace TwoWayQFA

/-! ### Round decomposition and main theorems for `repeatUntilExit` -/

/-- Outflow from round 0 arriving at `(M_check.q0, 0)` at step `s`. -/
private noncomputable def loopOutflow0 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    ℕ → ℝ
  | 0 => 0
  | t + 1 => (round0At M_check M_exit w t (.inr (.inr (.inr ())), ⟨0, by omega⟩)).trace.re

/-- Round-`r` ensemble of `repeatUntilExit`, defined inductively by convolving `round0At` with
the previous round's loop outflow. -/
private noncomputable def roundEnsemble {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    ℕ → ℕ → TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length
  | 0, t => round0At M_check M_exit w t
  | r + 1, t =>
    drivenRound0 M_check M_exit w
      (fun s => match s with
        | 0 => 0
        | u + 1 => (roundEnsemble M_check M_exit w r u (.inr (.inr (.inr ())), ⟨0,
          by omega⟩)).trace.re)
      t

private noncomputable def roundLoopArr {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | u + 1 => (roundEnsemble M_check M_exit w r u (.inr (.inr (.inr ())), ⟨0, by omega⟩)).trace.re

private theorem roundEnsemble_succ_round {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (r t : ℕ) :
    roundEnsemble M_check M_exit w (r + 1) t =
      drivenRound0 M_check M_exit w (roundLoopArr M_check M_exit w r) t := rfl

private theorem roundEnsemble_zero_of_lt {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (r : ℕ) :
    (∀ t, t < r → roundEnsemble M_check M_exit w r t = 0) ∧
    (∀ s, s ≤ r → roundLoopArr M_check M_exit w r s = 0) := by
  induction r with
  | zero =>
    refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), fun s hs => ?_⟩
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0; rfl
  | succ r ih =>
    obtain ⟨ih_e, ih_a⟩ := ih
    have h1 : ∀ t, t < r + 1 → roundEnsemble M_check M_exit w (r + 1) t = 0 := by
      intro t ht
      rw [roundEnsemble_succ_round]
      unfold drivenRound0
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsr : s ≤ r := by
        have hst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega
      simp [ih_a s hsr]
    refine ⟨h1, fun s hs => ?_⟩
    cases s with
    | zero => rfl
    | succ u =>
      simp only [roundLoopArr]
      by_cases hur : u < r + 1
      · simp [h1 u hur]
      · omega

private theorem roundEnsemble_rew2_scalar {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (r t : ℕ) :
    ∃ a : ℝ, roundEnsemble M_check M_exit w r t (.inr (.inr (.inr ())), ⟨0, by omega⟩) =
      (a : ℂ) • zeroDensity (max k₁ k₂) := by
  cases r with
  | zero =>
    exact ⟨_, (round0At_structure M_check M_exit w t).2.2.2.2.2 ⟨0, by omega⟩⟩
  | succ r =>
    rw [roundEnsemble_succ_round]
    unfold drivenRound0
    have hterm : ∀ s ∈ Finset.range (t + 1),
        ∃ a : ℝ, ((roundLoopArr M_check M_exit w r s : ℂ) •
          round0At M_check M_exit w (t - s)) (.inr (.inr (.inr ())), ⟨0, by omega⟩) =
          (a : ℂ) • zeroDensity (max k₁ k₂) := by
      intro s _
      have ⟨b, hb⟩ : ∃ b : ℝ,
          round0At M_check M_exit w (t - s) (.inr (.inr (.inr ())), ⟨0, by omega⟩) =
            (b : ℂ) • zeroDensity (max k₁ k₂) :=
        ⟨_, (round0At_structure M_check M_exit w (t - s)).2.2.2.2.2 ⟨0, by omega⟩⟩
      refine ⟨roundLoopArr M_check M_exit w r s * b, ?_⟩
      simp only [Pi.smul_apply, hb, smul_smul, Complex.ofReal_mul]
    choose f hf using hterm
    refine ⟨∑ s ∈ Finset.range (t + 1), if hs : s ∈ Finset.range (t + 1) then f s hs else 0, ?_⟩
    simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hf s hs, dite_eq_left]

private theorem repeatUntilExit_ensembleAt_eq_sum_rounds {Q₁ Q₂ Γ T₁ T₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype T₁] [Fintype T₂]
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) :
    (M_check.repeatUntilExit M_exit).ensembleAt w t =
      ∑ r ∈ Finset.range (t + 1), roundEnsemble M_check M_exit w r t := by
  induction t with
  | zero =>
    simp [ensembleAt, roundEnsemble, round0At]
  | succ t ih =>
    unfold ensembleAt
    rw [ih]
    have hrew0 : ∃ a : ℝ,
        (∑ r ∈ Finset.range (t + 1), roundEnsemble M_check M_exit w r t)
          (.inr (.inr (.inr ())), ⟨0, by omega⟩) = (a : ℂ) • zeroDensity (max k₁ k₂) := by
      have hterm : ∀ r ∈ Finset.range (t + 1), ∃ a : ℝ,
          roundEnsemble M_check M_exit w r t (.inr (.inr (.inr ())), ⟨0, by omega⟩) =
            (a : ℂ) • zeroDensity (max k₁ k₂) := fun r _ => roundEnsemble_rew2_scalar _ _ _ r t
      choose f hf using hterm
      refine ⟨∑ r ∈ Finset.range (t + 1), if hr : r ∈ Finset.range (t + 1) then f r hr else 0, ?_⟩
      simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hf r hr, dite_eq_left]
    rw [repeatUntilExit_stepOp_eq M_check M_exit w _ hrew0, stepRoundOp_sum]
    have hfb : ((∑ r ∈ Finset.range (t + 1), roundEnsemble M_check M_exit w r t)
        (.inr (.inr (.inr ())), ⟨0, by omega⟩)).trace.re =
        ∑ r ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r (t + 1) := by
      simp [Finset.sum_apply, Matrix.trace_sum, Complex.re_sum, roundLoopArr]
    rw [hfb, Complex.ofReal_sum, Finset.sum_smul]
    have h0 : roundEnsemble M_check M_exit w 0 (t + 1) =
        stepRoundOp M_check M_exit w (roundEnsemble M_check M_exit w 0 t) := rfl
    have hsucc : ∀ r ∈ Finset.range (t + 1),
        roundEnsemble M_check M_exit w (r + 1) (t + 1) =
          stepRoundOp M_check M_exit w (roundEnsemble M_check M_exit w (r + 1) t) +
          (roundLoopArr M_check M_exit w r (t + 1) : ℂ) •
            (M_check.repeatUntilExit M_exit).initEnsemble w.length := fun r _ =>
      drivenRound0_succ M_check M_exit w (roundLoopArr M_check M_exit w r) t
    have hzero : roundEnsemble M_check M_exit w (t + 1) t = 0 :=
      (roundEnsemble_zero_of_lt M_check M_exit w (t + 1)).1 t (Nat.lt_succ_self t)
    have hstep0 : stepRoundOp M_check M_exit w 0 = 0 := by funext c'; simp [stepRoundOp]
    conv_rhs =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hsucc, Finset.sum_add_distrib,
        Finset.sum_range_succ, hzero, hstep0, add_zero, h0, add_right_comm,
        ← Finset.sum_range_succ' (f := fun r =>
          stepRoundOp M_check M_exit w (roundEnsemble M_check M_exit w r t))]

/-- Helper: single-round total acceptance mass, loop-outflow mass, and expected-time bound. -/
private theorem round0_summary {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ) :
    let p := M_check.acceptProb w
    let q := M_exit.acceptProb w
    let r_exit := M_exit.rejectProb w
    (⨆ t : ℕ, ∑ pos : Fin (w.length + 2),
      (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re) = p * q ∧
    (Summable (loopOutflow0 M_check M_exit w) ∧
      ∑' s, loopOutflow0 M_check M_exit w s = p * r_exit) ∧
    (∑' t : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length =>
        c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
        c.1 ≠ (M_check.repeatUntilExit M_exit).qRej),
        (round0At M_check M_exit w t c).trace.re)) ≤
      M_check.expectedTime w +
      ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * p) +
      ENNReal.ofReal p * (M_exit.expectedTime w +
        ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * r_exit)) := by
  -- Helper: `roundArrival1` is summable and sums to `p = M_check.acceptProb w`.
  have hin1_nonneg : ∀ t pos, 0 ≤ roundInflow1 M_check M_exit w t pos := fun t pos =>
    posSemidef_trace_re_nonneg (round0At_posSemidef M_check M_exit w t _)
  have hin2_nonneg : ∀ t pos, 0 ≤ roundInflow2 M_check M_exit w t pos := fun t pos =>
    posSemidef_trace_re_nonneg (round0At_posSemidef M_check M_exit w t _)
  have hpart1 : ∀ t, ∑ s ∈ Finset.range (t + 1), ∑ pos, roundInflow1 M_check M_exit w s pos =
      M_check.acceptProbAt w t := by
    intro t; rw [Finset.sum_comm]; unfold acceptProbAt
    let g : Fin (w.length + 2) → TwoWayQFACfg Q₁ w.length := fun pos => (M_check.qAcc, pos)
    have hset : Finset.univ.filter (fun c : TwoWayQFACfg Q₁ w.length => c.1 = M_check.qAcc) =
        Finset.univ.image g := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    refine Finset.sum_congr rfl fun pos _ => ?_
    have heq := congrArg (fun ρ => ρ.trace.re) ((round0At_structure M_check M_exit w t).2.1 pos)
    simpa [trace_embedDensity, Matrix.trace_sum, Complex.re_sum, roundInflow1] using heq.symm
  have hsum_in1 : Summable (fun s => ∑ pos, roundInflow1 M_check M_exit w s pos) :=
    summable_of_sum_range_le (fun s => Finset.sum_nonneg fun p _ => hin1_nonneg s p) (c :=
      1) fun n => by
      cases n with
      | zero => simp
      | succ m => rw [hpart1 m]; exact M_check.acceptProbAt_le_one w m
  have htsum_in1 : ∑' s, ∑ pos, roundInflow1 M_check M_exit w s pos = M_check.acceptProb w := by
    have h1 := hsum_in1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (M_check.acceptProbAt w) Filter.atTop (nhds (M_check.acceptProb w)) :=
      tendsto_atTop_ciSup (M_check.acceptProbAt_mono w)
        ⟨1, Set.forall_mem_range.mpr (M_check.acceptProbAt_le_one w)⟩
    exact tendsto_nhds_unique h1 (by simpa only [Function.comp_def, hpart1] using h2)
  have hsum_arr1 : Summable (roundArrival1 M_check M_exit w) ∧
      ∑' s, roundArrival1 M_check M_exit w s = M_check.acceptProb w := by
    have heach : ∀ pos, Summable (fun s => roundInflow1 M_check M_exit w s pos) := fun pos =>
      hsum_in1.of_nonneg_of_le (fun s => hin1_nonneg s pos)
        (fun s => Finset.single_le_sum (fun p _ => hin1_nonneg s p) (Finset.mem_univ pos))
    have hsh : ∀ pos : Fin (w.length + 2),
        Summable (fun s => if pos.val + 2 ≤
          s then roundInflow1 M_check M_exit w (s - pos.val - 2) pos else 0) ∧
        (∑' s, if pos.val + 2 ≤ s then roundInflow1 M_check M_exit w (s - pos.val - 2) pos else 0) =
          ∑' s, roundInflow1 M_check M_exit w s pos := by
      intro pos
      have hhs : HasSum (fun s => if pos.val + 2 ≤
        s then roundInflow1 M_check M_exit w (s - pos.val - 2) pos else 0)
          (∑' s, roundInflow1 M_check M_exit w s pos) := by
        rw [← hasSum_nat_add_iff' (pos.val + 2)]
        have h0 : ∑ i ∈ Finset.range (pos.val + 2),
            (if pos.val + 2 ≤ i then roundInflow1 M_check M_exit w (i - pos.val - 2) pos else 0) =
              0 :=
          Finset.sum_eq_zero fun i hi => by simp [not_le_of_gt (Finset.mem_range.mp hi)]
        rw [h0, sub_zero]
        have heq : (fun n => if pos.val + 2 ≤ n + (pos.val + 2) then
            roundInflow1 M_check M_exit w (n + (pos.val + 2) - pos.val - 2) pos else 0) =
            fun n => roundInflow1 M_check M_exit w n pos := by
          funext n; have hle : pos.val + 2 ≤ n + (pos.val + 2) := Nat.le_add_left _ _
          have hsub : n + (pos.val + 2) - pos.val - 2 = n := by omega
          simp [hle, hsub]
        rw [heq]; exact (heach pos).hasSum
      exact ⟨hhs.summable, hhs.tsum_eq⟩
    refine ⟨summable_sum fun pos _ => (hsh pos).1, ?_⟩
    unfold roundArrival1
    rw [Summable.tsum_finsetSum (fun pos _ => (hsh pos).1)]
    simp_rw [(hsh _).2]
    rw [← Summable.tsum_finsetSum (fun pos _ => heach pos)]
    exact htsum_in1
  have harr1_nonneg : ∀ s, 0 ≤ roundArrival1 M_check M_exit w s := fun s =>
    Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact hin1_nonneg _ _
      · exact le_rfl
  -- Part 1: Acceptance mass of round 0 equals `p * q`.
  have hacc_r0 : (⨆ t : ℕ, ∑ pos : Fin (w.length + 2),
      (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re) =
      M_check.acceptProb w * M_exit.acceptProb w := by
    have hterm : ∀ t, ∑ pos : Fin (w.length + 2),
        (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re =
        ∑ s ∈ Finset.range (t +
          1), roundArrival1 M_check M_exit w s * M_exit.acceptProbAt w (t - s) := by
      intro t
      have hfilt2 : ∀ f : TwoWayQFACfg Q₂ w.length → ℝ,
          ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M_exit.qAcc), f c =
            ∑ pos : Fin (w.length + 2), f (M_exit.qAcc, pos) := by
        intro f; let g : Fin (w.length + 2) → TwoWayQFACfg Q₂ w.length :=
          fun pos => (M_exit.qAcc, pos)
        have hset : Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M_exit.qAcc) =
            Finset.univ.image g := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
        rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
      unfold acceptProbAt
      simp_rw [hfilt2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pos _ => ?_
      rw [(round0At_structure M_check M_exit w t).2.2.2.1 M_exit.qAcc pos M_exit.hAccNeRej,
        trace_embedDensity]
      unfold drivenEnsemble
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.trace_sum, Complex.re_sum,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    simp_rw [hterm]
    rw [iSup_convolution_eq_tsum_mul_iSup harr1_nonneg hsum_arr1.1 (M_exit.acceptProbAt_nonneg w)
      (M_exit.acceptProbAt_mono w) ⟨1, Set.forall_mem_range.mpr (M_exit.acceptProbAt_le_one w)⟩,
      hsum_arr1.2]
    rfl
  -- Part 2: `loopOutflow0` is summable and sums to `p * r_exit`.
  have hpart2 : ∀ t, ∑ s ∈ Finset.range (t + 1), ∑ pos, roundInflow2 M_check M_exit w s pos =
      ∑ s ∈ Finset.range (t +
        1), roundArrival1 M_check M_exit w s * M_exit.rejectProbAt w (t - s) := by
    intro t
    have hfilt2 : ∀ f : TwoWayQFACfg Q₂ w.length → ℝ,
        ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M_exit.qRej), f c =
          ∑ pos : Fin (w.length + 2), f (M_exit.qRej, pos) := by
      intro f; let g : Fin (w.length + 2) → TwoWayQFACfg Q₂ w.length :=
        fun pos => (M_exit.qRej, pos)
      have hset : Finset.univ.filter (fun c : TwoWayQFACfg Q₂ w.length => c.1 = M_exit.qRej) =
          Finset.univ.image g := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    rw [Finset.sum_comm]
    unfold rejectProbAt
    simp_rw [hfilt2, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pos _ => ?_
    have heq := congrArg (fun ρ => ρ.trace.re)
      ((round0At_structure M_check M_exit w t).2.2.2.2.1 pos)
    rw [trace_embedDensity, Matrix.trace_sum, Complex.re_sum] at heq
    unfold roundInflow2
    rw [← heq]
    unfold drivenEnsemble
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.trace_sum, Complex.re_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hsum_in2 : Summable (fun s => ∑ pos, roundInflow2 M_check M_exit w s pos) :=
    summable_of_sum_range_le (fun s => Finset.sum_nonneg fun p _ => hin2_nonneg s p) (c :=
      1) fun n => by
      cases n with
      | zero => simp
      | succ m =>
        rw [hpart2 m]
        calc
          ∑ s ∈ Finset.range (m +
            1), roundArrival1 M_check M_exit w s * M_exit.rejectProbAt w (m - s)
              ≤ ∑ s ∈ Finset.range (m + 1), roundArrival1 M_check M_exit w s * 1 :=
            Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (M_exit.rejectProbAt_le_one w _) (harr1_nonneg s)
          _ = ∑ s ∈ Finset.range (m + 1), roundArrival1 M_check M_exit w s := by simp
          _ ≤ ∑' s, roundArrival1 M_check M_exit w s :=
            hsum_arr1.1.sum_le_tsum _ fun s _ => harr1_nonneg s
          _ = M_check.acceptProb w := hsum_arr1.2
          _ ≤ 1 := M_check.acceptProb_le_one w
  have htsum_in2 : ∑' s, ∑ pos, roundInflow2 M_check M_exit w s pos =
      M_check.acceptProb w * M_exit.rejectProb w := by
    have h1 := hsum_in2.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hsup := iSup_convolution_eq_tsum_mul_iSup harr1_nonneg hsum_arr1.1
      (M_exit.rejectProbAt_nonneg w) (M_exit.rejectProbAt_mono w)
      ⟨1, Set.forall_mem_range.mpr (M_exit.rejectProbAt_le_one w)⟩
    have hmono : Monotone (fun t => ∑ s ∈ Finset.range (t + 1),
        roundArrival1 M_check M_exit w s * M_exit.rejectProbAt w (t - s)) := by
      intro a b hab
      dsimp only
      rw [← hpart2 a, ← hpart2 b]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
        fun s _ _ => Finset.sum_nonneg fun p _ => hin2_nonneg s p
    have hbdd : BddAbove (Set.range fun t => ∑ s ∈ Finset.range (t + 1),
        roundArrival1 M_check M_exit w s * M_exit.rejectProbAt w (t - s)) := by
      refine ⟨1, Set.forall_mem_range.mpr fun t => ?_⟩
      rw [← hpart2 t]
      exact (hsum_in2.sum_le_tsum _ fun s _ => Finset.sum_nonneg fun p _ => hin2_nonneg s p).trans
        (by
          have hle : ∑' s, ∑ pos, roundInflow2 M_check M_exit w s pos ≤ 1 := by
            refine le_of_tendsto (hsum_in2.hasSum.tendsto_sum_nat)
              (Filter.Eventually.of_forall fun n => ?_)
            cases n with
            | zero => simp
            | succ m =>
              rw [hpart2 m]
              calc
                ∑ s ∈ Finset.range (m +
                  1), roundArrival1 M_check M_exit w s * M_exit.rejectProbAt w (m - s)
                    ≤ ∑ s ∈ Finset.range (m + 1), roundArrival1 M_check M_exit w s :=
                  Finset.sum_le_sum fun s _ => by
                    simpa using mul_le_mul_of_nonneg_left (M_exit.rejectProbAt_le_one w _)
                      (harr1_nonneg s)
                _ ≤ ∑' s, roundArrival1 M_check M_exit w s :=
                  hsum_arr1.1.sum_le_tsum _ fun s _ => harr1_nonneg s
                _ ≤ 1 := by rw [hsum_arr1.2]; exact M_check.acceptProb_le_one w
          exact hle)
    have h2 := tendsto_atTop_ciSup hmono hbdd
    rw [hsup, hsum_arr1.2] at h2
    exact tendsto_nhds_unique h1 (by simpa only [Function.comp_def, hpart2, rejectProb] using h2)
  have hsum_out0 : Summable (loopOutflow0 M_check M_exit w) ∧
      ∑' s, loopOutflow0 M_check M_exit w s = M_check.acceptProb w * M_exit.rejectProb w := by
    have heach2 : ∀ pos, Summable (fun s => roundInflow2 M_check M_exit w s pos) := fun pos =>
      hsum_in2.of_nonneg_of_le (fun s => hin2_nonneg s pos)
        (fun s => Finset.single_le_sum (fun p _ => hin2_nonneg s p) (Finset.mem_univ pos))
    have hsh2 : ∀ pos : Fin (w.length + 2),
        Summable (fun s => if pos.val + 2 ≤
          s then roundInflow2 M_check M_exit w (s - pos.val - 2) pos else 0) ∧
        (∑' s, if pos.val + 2 ≤ s then roundInflow2 M_check M_exit w (s - pos.val - 2) pos else 0) =
          ∑' s, roundInflow2 M_check M_exit w s pos := by
      intro pos
      have hhs : HasSum (fun s => if pos.val + 2 ≤
        s then roundInflow2 M_check M_exit w (s - pos.val - 2) pos else 0)
          (∑' s, roundInflow2 M_check M_exit w s pos) := by
        rw [← hasSum_nat_add_iff' (pos.val + 2)]
        have h0 : ∑ i ∈ Finset.range (pos.val + 2),
            (if pos.val + 2 ≤ i then roundInflow2 M_check M_exit w (i - pos.val - 2) pos else 0) =
              0 :=
          Finset.sum_eq_zero fun i hi => by simp [not_le_of_gt (Finset.mem_range.mp hi)]
        rw [h0, sub_zero]
        have heq : (fun n => if pos.val + 2 ≤ n + (pos.val + 2) then
            roundInflow2 M_check M_exit w (n + (pos.val + 2) - pos.val - 2) pos else 0) =
            fun n => roundInflow2 M_check M_exit w n pos := by
          funext n; have hle : pos.val + 2 ≤ n + (pos.val + 2) := Nat.le_add_left _ _
          have hsub : n + (pos.val + 2) - pos.val - 2 = n := by omega
          simp [hle, hsub]
        rw [heq]; exact (heach2 pos).hasSum
      exact ⟨hhs.summable, hhs.tsum_eq⟩
    have hout_eq : ∀ s, loopOutflow0 M_check M_exit w s =
        ∑ pos : Fin (w.length + 2),
          if pos.val + 2 ≤ s then roundInflow2 M_check M_exit w (s - pos.val - 2) pos else 0 := by
      intro s
      cases s with
      | zero => simp [loopOutflow0]
      | succ t =>
        simp only [loopOutflow0]
        rw [(round0At_structure M_check M_exit w t).2.2.2.2.2 ⟨0, by omega⟩,
          Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hc : p.val + 2 ≤ t + 1
        · have hsub : t - (p.val + 1) = t + 1 - p.val - 2 := by omega
          simp only [Nat.zero_le, true_and, Nat.sub_zero,
            eq_true (by omega : p.val + 1 ≤ t), eq_true hc, ↓reduceIte, hsub]
        · simp only [Nat.zero_le, true_and, Nat.sub_zero,
            eq_false (by omega : ¬(p.val + 1 ≤ t)), eq_false hc, ↓reduceIte]
    have hout_fun : loopOutflow0 M_check M_exit w = fun s =>
        ∑ pos : Fin (w.length + 2),
          if pos.val + 2 ≤ s then roundInflow2 M_check M_exit w (s - pos.val - 2) pos else 0 :=
      funext hout_eq
    rw [hout_fun]
    refine ⟨summable_sum fun pos _ => (hsh2 pos).1, ?_⟩
    rw [Summable.tsum_finsetSum (fun pos _ => (hsh2 pos).1)]
    simp_rw [(hsh2 _).2]
    rw [← Summable.tsum_finsetSum (fun pos _ => heach2 pos)]
    exact htsum_in2
  -- Part 3: Expected time bound for round 0!
  refine ⟨hacc_r0, hsum_out0, ?_⟩
  -- Split the non-halting configurations of round 0 across the 4 sectors:
  -- `Q₁ \ {qAcc, qRej}` + (`Q₁.qAcc` + `rewind1`) + `Q₂ \ {qAcc, qRej}` + (`Q₂.qRej` + `rewind2`).
  have hnh0_eq : ∀ t,
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length =>
          c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
          c.1 ≠ (M_check.repeatUntilExit M_exit).qRej),
        (round0At M_check M_exit w t c).trace.re) =
      M_check.nonHaltProbAt w t +
      (∑ pos, roundInflow1 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow1 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0) +
      (∑ s ∈ Finset.range (t +
        1), roundArrival1 M_check M_exit w s * M_exit.nonHaltProbAt w (t - s)) +
      (∑ pos, roundInflow2 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow2 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0) := by
    intro t
    let e : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length ≃
        (TwoWayQFACfg Q₁ w.length ⊕ Fin (w.length + 2)) ⊕
        (TwoWayQFACfg Q₂ w.length ⊕ Fin (w.length + 2)) :=
      { toFun := fun c => match c.1 with
          | .inl a => .inl (.inl (a, c.2))
          | .inr (.inl ()) => .inl (.inr c.2)
          | .inr (.inr (.inl b)) => .inr (.inl (b, c.2))
          | .inr (.inr (.inr ())) => .inr (.inr c.2)
        invFun := fun s => match s with
          | .inl (.inl d) => (.inl d.1, d.2)
          | .inl (.inr p) => (.inr (.inl ()), p)
          | .inr (.inl d) => (.inr (.inr (.inl d.1)), d.2)
          | .inr (.inr p) => (.inr (.inr (.inr ())), p)
        left_inv := fun c => by rcases c with ⟨a | (⟨⟩ | (b | ⟨⟩)), p⟩ <;> rfl
        right_inv := fun s => by rcases s with (d | p) | (d | p) <;> rfl }
    rw [Finset.sum_filter,
      Fintype.sum_equiv e
        (fun c =>
          if c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
              c.1 ≠ (M_check.repeatUntilExit M_exit).qRej then
            (round0At M_check M_exit w t c).trace.re else 0)
        (fun s =>
          let c := e.symm s
          if c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
              c.1 ≠ (M_check.repeatUntilExit M_exit).qRej then
            (round0At M_check M_exit w t c).trace.re else 0)
        (fun c => by simp)]
    simp only [Fintype.sum_sum_type]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    have h1 : ∑ d : TwoWayQFACfg Q₁ w.length,
        (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
            (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qRej then
          (round0At M_check M_exit w t (.inl d.1, d.2)).trace.re else 0) =
        M_check.nonHaltProbAt w t + ∑ pos, roundInflow1 M_check M_exit w t pos := by
      have hpt : ∀ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qRej then
            (round0At M_check M_exit w t (.inl d.1, d.2)).trace.re else 0) =
          (if d.1 ≠ M_check.qAcc ∧
            d.1 ≠ M_check.qRej then (M_check.ensembleAt w t d).trace.re else 0) +
          (if d.1 = M_check.qAcc then roundInflow1 M_check M_exit w t d.2 else 0) := by
        intro d
        by_cases ha : d.1 = M_check.qAcc
        · simp [ha, repeatUntilExit, M_check.hAccNeRej, roundInflow1]
        · by_cases hr : d.1 = M_check.qRej
          · simp [hr, repeatUntilExit, M_check.hAccNeRej.symm]
          · simp [ha, hr, repeatUntilExit, (round0At_structure M_check M_exit w t).1 d.1 d.2 ha hr,
              trace_embedDensity]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 1
      rw [Fintype.sum_prod_type]; simp
    have h2 : ∑ pos : Fin (w.length + 2),
        (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
            (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠ (M_check.repeatUntilExit M_exit).qRej then
          (round0At M_check M_exit w t (.inr (.inl ()), pos)).trace.re else 0) =
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow1 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 := by
      refine Finset.sum_congr rfl fun pos _ => ?_
      simp only [repeatUntilExit, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, and_self,
        ↓reduceIte]
      rw [(round0At_structure M_check M_exit w t).2.2.1 pos, Matrix.trace_smul, trace_zeroDensity,
        smul_eq_mul, mul_one, Complex.ofReal_re]
    have h3 : ∑ d : TwoWayQFACfg Q₂ w.length,
        (if (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
          (M_check.repeatUntilExit M_exit).qAcc ∧
            (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
              (M_check.repeatUntilExit M_exit).qRej then
          (round0At M_check M_exit w t (.inr (.inr (.inl d.1)), d.2)).trace.re else 0) =
        (∑ s ∈ Finset.range (t +
          1), roundArrival1 M_check M_exit w s * M_exit.nonHaltProbAt w (t - s)) +
        ∑ pos, roundInflow2 M_check M_exit w t pos := by
      have hpt : ∀ d : TwoWayQFACfg Q₂ w.length,
          (if (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
            (M_check.repeatUntilExit M_exit).qAcc ∧
              (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
                (M_check.repeatUntilExit M_exit).qRej then
            (round0At M_check M_exit w t (.inr (.inr (.inl d.1)), d.2)).trace.re else 0) =
          (if d.1 ≠ M_exit.qAcc ∧ d.1 ≠ M_exit.qRej then
            ∑ s ∈ Finset.range (t +
              1), roundArrival1 M_check M_exit w s * (M_exit.ensembleAt w (t - s) d).trace.re
           else 0) +
          (if d.1 = M_exit.qRej then roundInflow2 M_check M_exit w t d.2 else 0) := by
        intro d
        by_cases ha : d.1 = M_exit.qAcc
        · simp [ha, repeatUntilExit, M_exit.hAccNeRej]
        · by_cases hr : d.1 = M_exit.qRej
          · simp [hr, repeatUntilExit, M_exit.hAccNeRej.symm, roundInflow2]
          · simp only [ha, hr, repeatUntilExit, ne_eq, Sum.inr.injEq, Sum.inl.injEq,
              reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte, add_zero]
            rw [(round0At_structure M_check M_exit w t).2.2.2.1 d.1 d.2 hr, trace_embedDensity]
            unfold drivenEnsemble
            simp only [Finset.sum_apply, Pi.smul_apply, Matrix.trace_sum, Complex.re_sum,
              Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib]
      congr 1
      · unfold nonHaltProbAt
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_filter]
      · rw [Fintype.sum_prod_type]; simp
    have h4 : ∑ pos : Fin (w.length + 2),
        (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
          (M_check.repeatUntilExit M_exit).qAcc ∧
            (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) ≠
              (M_check.repeatUntilExit M_exit).qRej then
          (round0At M_check M_exit w t (.inr (.inr (.inr ())), pos)).trace.re else 0) =
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow2 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 := by
      refine Finset.sum_congr rfl fun pos _ => ?_
      simp only [repeatUntilExit, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, and_self,
        ↓reduceIte]
      rw [(round0At_structure M_check M_exit w t).2.2.2.2.2 pos, Matrix.trace_smul,
        trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [h1, h2, h3, h4]
    ring
  -- Helper to bound each `inflow + rewind` pair by `(w.length + 3) * total_inflow`!
  have hrew_shift : ∀ (d : ℕ) (f : ℕ → ℝ≥0∞),
      (∑' t : ℕ, if d ≤ t then f (t - d) else 0) = ∑' u : ℕ, f u := by
    intro d f
    rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
    apply le_antisymm
    · refine iSup_le fun s => ?_
      refine le_iSup_of_le (s.image (· - d)) ?_
      calc ∑ t ∈ s, (if d ≤ t then f (t - d) else 0)
          = ∑ t ∈ s.filter (fun t => d ≤ t), f (t - d) := by
            rw [Finset.sum_filter]
        _ = ∑ u ∈ (s.filter (fun t => d ≤ t)).image (· - d), f u := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            dsimp only at hab
            omega
        _ ≤ ∑ u ∈ s.image (· - d), f u :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))
    · refine iSup_le fun s => ?_
      refine le_iSup_of_le (s.image (· + d)) ?_
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      refine Finset.sum_le_sum fun u _ => ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, le_refl]
  have hrew_bound : ∀ (inflow : ℕ → Fin (w.length + 2) → ℝ) (S : ℝ),
      (∀ t p, 0 ≤ inflow t p) →
      (Summable (fun t => ∑ p, inflow t p)) →
      (∑' t, ∑ p, inflow t p = S) →
      (∑' t : ℕ, ENNReal.ofReal (∑ pos, inflow t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            inflow (t - (p.val - pos.val + 1)) p else 0)) ≤
      ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * S) := by
    intro inflow S hin0 hsumm htsum
    have heach : ∀ p, Summable (fun t => inflow t p) := fun p =>
      hsumm.of_nonneg_of_le (fun t => hin0 t p)
        (fun t => Finset.single_le_sum (fun q _ => hin0 t q) (Finset.mem_univ p))
    have hsplit : ∀ t,
        ENNReal.ofReal (∑ pos, inflow t pos +
          ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
            if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
              inflow (t - (p.val - pos.val + 1)) p else 0) =
        (∑ p : Fin (w.length + 2), ENNReal.ofReal (inflow t p)) +
        (∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            ENNReal.ofReal (inflow (t - (p.val - pos.val + 1)) p) else 0) := by
      intro t
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun p _ => hin0 t p)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact hin0 _ _
          · exact le_rfl),
        ENNReal.ofReal_sum_of_nonneg (fun p _ => hin0 t p)]
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact hin0 _ _
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun pos _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by
        split_ifs
        · exact hin0 _ _
        · exact le_rfl)]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    simp_rw [hsplit]
    rw [tsum_add,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    simp_rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hshift : ∀ pos p : Fin (w.length + 2),
        (∑' t : ℕ, if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
          ENNReal.ofReal (inflow (t - (p.val - pos.val + 1)) p) else 0) =
        if pos.val ≤ p.val then ∑' t : ℕ, ENNReal.ofReal (inflow t p) else 0 := by
      intro pos p
      by_cases hle : pos.val ≤ p.val
      · simp only [hle, true_and, ↓reduceIte]
        exact hrew_shift (p.val - pos.val + 1) (fun u => ENNReal.ofReal (inflow u p))
      · simp [hle]
    simp_rw [hshift]
    rw [Finset.sum_comm]
    calc
      (∑ p : Fin (w.length + 2), ∑' t, ENNReal.ofReal (inflow t p)) +
      (∑ p : Fin (w.length + 2), ∑ pos : Fin (w.length + 2),
        if pos.val ≤ p.val then ∑' t, ENNReal.ofReal (inflow t p) else 0)
          ≤ (∑ p : Fin (w.length + 2), ∑' t, ENNReal.ofReal (inflow t p)) +
            (∑ p : Fin (w.length + 2),
              ((w.length + 2 : ℕ) : ℝ≥0∞) * ∑' t, ENNReal.ofReal (inflow t p)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun p _ => by
          calc
            (∑ pos : Fin (w.length + 2), if pos.val ≤
              p.val then ∑' t, ENNReal.ofReal (inflow t p) else 0)
                ≤ ∑ _pos : Fin (w.length + 2), ∑' t, ENNReal.ofReal (inflow t p) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
            _ = _ := by simp [Finset.sum_const, nsmul_eq_mul])
      _ = ((w.length + 3 : ℕ) : ℝ≥0∞) * ∑ p : Fin (w.length +
        2), ∑' t, ENNReal.ofReal (inflow t p) := by
        rw [← Finset.mul_sum, ← one_add_mul]
        have h1 : (1 : ℝ≥0∞) + ((w.length + 2 : ℕ) : ℝ≥0∞) = ((w.length + 3 : ℕ) : ℝ≥0∞) := by
          norm_cast; omega
        rw [h1]
      _ = ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * S) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        congr 1
        simp_rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => hin0 t _) (heach _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => tsum_nonneg fun t => hin0 t p),
          ← Summable.tsum_finsetSum (fun p _ => heach p), htsum]
  -- Assemble the `tsum` bound for round 0!
  have hofReal : ∀ t,
      ENNReal.ofReal (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length =>
          c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
            c.1 ≠ (M_check.repeatUntilExit M_exit).qRej),
        (round0At M_check M_exit w t c).trace.re) =
      ENNReal.ofReal (M_check.nonHaltProbAt w t) +
      ENNReal.ofReal (∑ pos, roundInflow1 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow1 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0) +
      ENNReal.ofReal (∑ s ∈ Finset.range (t +
        1), roundArrival1 M_check M_exit w s * M_exit.nonHaltProbAt w (t - s)) +
      ENNReal.ofReal (∑ pos, roundInflow2 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow2 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0) := by
    intro t
    rw [hnh0_eq t]
    have ha : 0 ≤ M_check.nonHaltProbAt w t := M_check.nonHaltProbAt_nonneg w t
    have hb : 0 ≤ ∑ pos, roundInflow1 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow1 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 :=
      add_nonneg (Finset.sum_nonneg fun p _ => hin1_nonneg t p)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact hin1_nonneg _ _
          · exact le_rfl)
    have hc : 0 ≤ ∑ s ∈ Finset.range (t +
      1), roundArrival1 M_check M_exit w s * M_exit.nonHaltProbAt w (t - s) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (harr1_nonneg s) (M_exit.nonHaltProbAt_nonneg w _)
    have hd : 0 ≤ ∑ pos, roundInflow2 M_check M_exit w t pos +
        ∑ pos : Fin (w.length + 2), ∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow2 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 :=
      add_nonneg (Finset.sum_nonneg fun p _ => hin2_nonneg t p)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact hin2_nonneg _ _
          · exact le_rfl)
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg ha hb) hc) hd,
      ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
  simp_rw [hofReal]
  rw [tsum_add, tsum_add, tsum_add]
  have hb1 := hrew_bound (roundInflow1 M_check M_exit w)
    (M_check.acceptProb w) hin1_nonneg hsum_in1 htsum_in1
  have hb2 := hrew_bound (roundInflow2 M_check M_exit w)
    (M_check.acceptProb w * M_exit.rejectProb w)
    hin2_nonneg hsum_in2 htsum_in2
  have hc_eq : (∑' t : ℕ, ENNReal.ofReal
        (∑ s ∈ Finset.range (t +
          1), roundArrival1 M_check M_exit w s * M_exit.nonHaltProbAt w (t - s))) =
      ENNReal.ofReal (M_check.acceptProb w) * M_exit.expectedTime w := by
    rw [ennreal_tsum_convolution harr1_nonneg (M_exit.nonHaltProbAt_nonneg w),
      ← ENNReal.ofReal_tsum_of_nonneg harr1_nonneg hsum_arr1.1, hsum_arr1.2]
    rfl
  rw [hc_eq]
  have hmul_dist : ENNReal.ofReal (M_check.acceptProb w) *
        (M_exit.expectedTime w + ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M_exit.rejectProb w)) =
      ENNReal.ofReal (M_check.acceptProb w) * M_exit.expectedTime w +
      ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * (M_check.acceptProb w * M_exit.rejectProb w)) := by
    rw [mul_add, ← ENNReal.ofReal_mul (M_check.acceptProb_nonneg w)]
    congr 2; ring
  rw [hmul_dist]
  refine (add_le_add (add_le_add (add_le_add le_rfl hb1) le_rfl) hb2).trans_eq ?_
  change M_check.expectedTime w + _ + _ + _ = _
  abel

private theorem roundLoopArr_summable {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (r : ℕ) :
    (∀ s, 0 ≤ roundLoopArr M_check M_exit w r s) ∧
    Summable (roundLoopArr M_check M_exit w r) ∧
    ∑' s, roundLoopArr M_check M_exit w r s =
      (M_check.acceptProb w * M_exit.rejectProb w) ^ (r + 1) := by
  obtain ⟨-, ⟨hsum0, htsum0⟩, -⟩ := round0_summary M_check M_exit w
  have h0_nonneg : ∀ s, 0 ≤ loopOutflow0 M_check M_exit w s := fun s => by
    cases s with
    | zero => exact le_rfl
    | succ t => exact posSemidef_trace_re_nonneg (round0At_posSemidef M_check M_exit w t _)
  have h0_eq : roundLoopArr M_check M_exit w 0 = loopOutflow0 M_check M_exit w := by
    funext s; cases s <;> rfl
  induction r with
  | zero =>
    rw [h0_eq, pow_one]
    exact ⟨h0_nonneg, hsum0, htsum0⟩
  | succ r ih =>
    obtain ⟨ih_nonneg, ih_sum, ih_tsum⟩ := ih
    have hconv : ∀ s, roundLoopArr M_check M_exit w (r + 1) s =
        ∑ u ∈ Finset.range (s + 1),
          roundLoopArr M_check M_exit w r u * loopOutflow0 M_check M_exit w (s - u) := by
      intro s
      cases s with
      | zero => simp [roundLoopArr, loopOutflow0]
      | succ t =>
        conv_lhs =>
          simp only [roundLoopArr, roundEnsemble_succ_round, drivenRound0, Finset.sum_apply,
            Matrix.trace_sum, Complex.re_sum]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : (roundLoopArr M_check M_exit w r (t + 1) *
            loopOutflow0 M_check M_exit w 0) = 0 := by simp [loopOutflow0]
        rw [Nat.sub_self, hlast, add_zero]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hut : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hsub : t + 1 - u = (t - u) + 1 := by omega
        simp only [hsub, loopOutflow0, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, roundLoopArr]
    have hnonneg : ∀ s, 0 ≤ roundLoopArr M_check M_exit w (r + 1) s := fun s => by
      rw [hconv s]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (ih_nonneg u) (h0_nonneg _)
    have hpr_nonneg : 0 ≤ M_check.acceptProb w * M_exit.rejectProb w :=
      mul_nonneg (M_check.acceptProb_nonneg w) (M_exit.rejectProb_nonneg w)
    have henn := ennreal_tsum_convolution ih_nonneg h0_nonneg
    simp_rw [← hconv] at henn
    rw [← ENNReal.ofReal_tsum_of_nonneg ih_nonneg ih_sum,
      ← ENNReal.ofReal_tsum_of_nonneg h0_nonneg hsum0, ih_tsum, htsum0,
      ← ENNReal.ofReal_mul (pow_nonneg hpr_nonneg _)] at henn
    have hfin : (∑' s, ENNReal.ofReal (roundLoopArr M_check M_exit w (r + 1) s)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    have hsumm : Summable (roundLoopArr M_check M_exit w (r + 1)) :=
      (ENNReal.summable_toReal hfin).congr fun s => ENNReal.toReal_ofReal (hnonneg s)
    have htsum : ∑' s, roundLoopArr M_check M_exit w (r + 1) s =
        (M_check.acceptProb w * M_exit.rejectProb w) ^ (r + 1 + 1) := by
      have h1 := congrArg ENNReal.toReal henn
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm,
        ENNReal.toReal_ofReal (tsum_nonneg hnonneg),
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hpr_nonneg _) hpr_nonneg)] at h1
      rw [h1, ← pow_succ]
    exact ⟨hnonneg, hsumm, htsum⟩

/-- Exact acceptance probability of `repeatUntilExit`:
`p * q / (1 - p * r_exit)` whenever `p * r_exit < 1`. -/
theorem repeatUntilExit_acceptProb {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (hlt : M_check.acceptProb w * M_exit.rejectProb w < 1) :
    (M_check.repeatUntilExit M_exit).acceptProb w =
      (M_check.acceptProb w * M_exit.acceptProb w) /
        (1 - M_check.acceptProb w * M_exit.rejectProb w) := by
  set p := M_check.acceptProb w
  set q := M_exit.acceptProb w
  set r_exit := M_exit.rejectProb w
  set α := p * r_exit
  have hα0 : 0 ≤ α := mul_nonneg (M_check.acceptProb_nonneg w) (M_exit.rejectProb_nonneg w)
  have hα1 : α < 1 := hlt
  have h1α : 0 < 1 - α := by linarith
  -- Define the per-round acceptance probability `accR r t` at step `t`.
  let accR : ℕ → ℕ → ℝ := fun r t =>
    ∑ pos : Fin (w.length + 2),
      (roundEnsemble M_check M_exit w r t (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re
  have hacc_eq : ∀ t, (M_check.repeatUntilExit M_exit).acceptProbAt w t =
      ∑ r ∈ Finset.range (t + 1), accR r t := by
    intro t
    unfold acceptProbAt
    let g : Fin (w.length + 2) → TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length :=
      fun pos => (.inr (.inr (.inl M_exit.qAcc)), pos)
    have hset : Finset.univ.filter
        (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length =>
          c.1 = (M_check.repeatUntilExit M_exit).qAcc) = Finset.univ.image g := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g,
        repeatUntilExit]
      exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    simp_rw [repeatUntilExit_ensembleAt_eq_sum_rounds M_check M_exit w t,
      Finset.sum_apply, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  have haccR_zero_mono : Monotone (accR 0) := by
    refine monotone_nat_of_le_succ fun t => ?_
    refine Finset.sum_le_sum fun pos _ => ?_
    change (round0At M_check M_exit w t _).trace.re ≤
      (stepRoundOp M_check M_exit w (round0At M_check M_exit w t) _).trace.re
    unfold stepRoundOp
    simp only [repeatUntilExit, true_or, ↓reduceIte, Matrix.trace_add, Complex.add_re,
      le_add_iff_nonneg_right]
    refine posSemidef_trace_re_nonneg (posSemidef_sum _ _ fun x _ => ?_)
    split_ifs
    · exact Matrix.PosSemidef.zero
    · refine posSemidef_sum _ _ fun τ _ => ?_
      split_ifs
      · exact posSemidef_sum _ _ fun j _ =>
          posSemidef_mul_conjTranspose_same (round0At_posSemidef _ _ _ _ _) _
      · exact Matrix.PosSemidef.zero
  have haccR_zero_nonneg : ∀ t, 0 ≤ accR 0 t := fun t =>
    Finset.sum_nonneg fun pos _ => posSemidef_trace_re_nonneg (round0At_posSemidef _ _ _ _ _)
  have haccR_zero_sup : (⨆ t, accR 0 t) = p * q := (round0_summary M_check M_exit w).1
  have haccR_zero_le : ∀ t, accR 0 t ≤ p * q := by
    intro t
    have hle : accR 0 t ≤ ⨆ u, accR 0 u := by
      refine le_ciSup ?_ t
      refine ⟨1, Set.forall_mem_range.mpr fun u => ?_⟩
      have h1 := (M_check.repeatUntilExit M_exit).acceptProbAt_le_one w u
      rw [hacc_eq u] at h1
      have h0le : accR 0 u ≤ ∑ r ∈ Finset.range (u + 1), accR r u :=
        Finset.single_le_sum (f := fun r => accR r u) (fun r _ => by
          cases r with
          | zero => exact haccR_zero_nonneg u
          | succ r =>
            simp only [accR, roundEnsemble_succ_round, drivenRound0, Finset.sum_apply,
              Matrix.trace_sum, Complex.re_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_nonneg fun s _ => by
              have hnon := (roundLoopArr_summable M_check M_exit w r).1 s
              have : ∀ pos, ((roundLoopArr M_check M_exit w r s : ℂ) •
                  round0At M_check M_exit w (u -
                    s) (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re =
                  roundLoopArr M_check M_exit w r s *
                    (round0At M_check M_exit w (u -
                      s) (.inr (.inr (.inl M_exit.qAcc)), pos)).trace.re := by
                intro pos
                simp only [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero]
              simp_rw [Pi.smul_apply, this, ← Finset.mul_sum]
              exact mul_nonneg hnon (haccR_zero_nonneg (u - s)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ u))
      linarith
    linarith [haccR_zero_sup]
  have haccR_succ_eq : ∀ r t, accR (r + 1) t =
      ∑ s ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r s * accR 0 (t - s) := by
    intro r t
    simp only [accR, roundEnsemble_succ_round, drivenRound0, Finset.sum_apply,
      Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pos _ => ?_
    simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, roundEnsemble]
  have haccR_nonneg : ∀ r t, 0 ≤ accR r t := fun r t => by
    cases r with
    | zero => exact haccR_zero_nonneg t
    | succ r =>
      rw [haccR_succ_eq]
      exact Finset.sum_nonneg fun s _ =>
        mul_nonneg ((roundLoopArr_summable M_check M_exit w r).1 s) (haccR_zero_nonneg _)
  have haccR_sup : ∀ r, (⨆ t, accR r t) = α ^ r * (p * q) := by
    intro r
    cases r with
    | zero => simpa using haccR_zero_sup
    | succ r =>
      simp_rw [haccR_succ_eq]
      obtain ⟨ha0, hasum, hatsum⟩ := roundLoopArr_summable M_check M_exit w r
      rw [iSup_convolution_eq_tsum_mul_iSup ha0 hasum haccR_zero_nonneg haccR_zero_mono
        ⟨p * q, Set.forall_mem_range.mpr haccR_zero_le⟩, hatsum, haccR_zero_sup]
  have haccR_le : ∀ r t, accR r t ≤ α ^ r * (p * q) := by
    intro r t
    cases r with
    | zero => simpa using haccR_zero_le t
    | succ r =>
      rw [haccR_succ_eq]
      obtain ⟨ha0, hasum, hatsum⟩ := roundLoopArr_summable M_check M_exit w r
      calc
        ∑ s ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r s * accR 0 (t - s)
            ≤ ∑ s ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r s * (p * q) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (haccR_zero_le _) (ha0 s)
        _ = (∑ s ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r s) * (p * q) := by
          rw [Finset.sum_mul]
        _ ≤ (∑' s, roundLoopArr M_check M_exit w r s) * (p * q) :=
          mul_le_mul_of_nonneg_right (hasum.sum_le_tsum _ fun s _ => ha0 s)
            (mul_nonneg (M_check.acceptProb_nonneg w) (M_exit.acceptProb_nonneg w))
        _ = α ^ (r + 1) * (p * q) := by rw [hatsum]
  have hgeom : ∑' r : ℕ, α ^ r * (p * q) = (p * q) / (1 - α) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hα0 hα1, div_eq_inv_mul, mul_comm]
  have hgeom_sum : Summable (fun r : ℕ => α ^ r * (p * q)) :=
    (summable_geometric_of_lt_one hα0 hα1).mul_right (p * q)
  -- Show `⨆ t, ∑ r ∈ range (t+1), accR r t = ∑' r, α^r * (p * q)`.
  apply le_antisymm
  · rw [← hgeom]
    refine ciSup_le fun t => ?_
    rw [hacc_eq t]
    exact (Finset.sum_le_sum fun r _ => haccR_le r t).trans
      (hgeom_sum.sum_le_tsum _ fun r _ =>
        mul_nonneg (pow_nonneg hα0 r)
          (mul_nonneg (M_check.acceptProb_nonneg w) (M_exit.acceptProb_nonneg w)))
  · rw [← hgeom]
    have hpart : ∀ R : ℕ, ∑ r ∈ Finset.range R, α ^ r * (p * q) ≤
        (M_check.repeatUntilExit M_exit).acceptProb w := by
      intro R
      simp_rw [← haccR_sup]
      -- For each `r < R`, `accR r` is monotone? Wait: `accR (r+1)` IS monotone because `accR 0` is
      -- monotone!
      have hmono_r : ∀ r, Monotone (accR r) := by
        intro r; cases r with
        | zero => exact haccR_zero_mono
        | succ r =>
          intro a b hab
          rw [haccR_succ_eq, haccR_succ_eq]
          obtain ⟨ha0, -, -⟩ := roundLoopArr_summable M_check M_exit w r
          calc
            ∑ s ∈ Finset.range (a + 1), roundLoopArr M_check M_exit w r s * accR 0 (a - s)
                ≤ ∑ s ∈ Finset.range (a + 1), roundLoopArr M_check M_exit w r s * accR 0 (b - s) :=
              Finset.sum_le_sum fun s hs => by
                have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                exact mul_le_mul_of_nonneg_left (haccR_zero_mono (by omega)) (ha0 s)
            _ ≤ ∑ s ∈ Finset.range (b + 1), roundLoopArr M_check M_exit w r s * accR 0 (b - s) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
                fun s _ _ => mul_nonneg (ha0 s) (haccR_zero_nonneg _)
      have htend_each : ∀ r, Filter.Tendsto (accR r) Filter.atTop (nhds (⨆ t, accR r t)) := fun r =>
        tendsto_atTop_ciSup (hmono_r r) ⟨α ^ r * (p * q), Set.forall_mem_range.mpr (haccR_le r)⟩
      have htend_sum : Filter.Tendsto (fun t => ∑ r ∈ Finset.range R, accR r t)
          Filter.atTop (nhds (∑ r ∈ Finset.range R, ⨆ t, accR r t)) := by
        induction R with
        | zero => simp
        | succ R ih => simpa only [Finset.sum_range_succ] using ih.add (htend_each R)
      refine le_of_tendsto htend_sum ?_
      filter_upwards [Filter.eventually_ge_atTop R] with t ht
      calc
        ∑ r ∈ Finset.range R, accR r t
            ≤ ∑ r ∈ Finset.range (t + 1), accR r t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun r _ _ => haccR_nonneg r t
        _ = (M_check.repeatUntilExit M_exit).acceptProbAt w t := (hacc_eq t).symm
        _ ≤ (M_check.repeatUntilExit M_exit).acceptProb w :=
          le_ciSup
            ⟨1, Set.forall_mem_range.mpr
              ((M_check.repeatUntilExit M_exit).acceptProbAt_le_one w)⟩ t
    exact le_of_tendsto hgeom_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

/-- Expected running-time bound for `repeatUntilExit` whenever `p * r_exit < 1`. -/
theorem repeatUntilExit_expectedTime_le {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (hlt : M_check.acceptProb w * M_exit.rejectProb w < 1) :
    (M_check.repeatUntilExit M_exit).expectedTime w ≤
      ENNReal.ofReal (1 / (1 - M_check.acceptProb w * M_exit.rejectProb w)) *
        (M_check.expectedTime w +
          ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M_check.acceptProb w) +
          ENNReal.ofReal (M_check.acceptProb w) *
            (M_exit.expectedTime w +
              ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M_exit.rejectProb w))) := by
  set p := M_check.acceptProb w
  set r_exit := M_exit.rejectProb w
  set α := p * r_exit
  have hα0 : 0 ≤ α := mul_nonneg (M_check.acceptProb_nonneg w) (M_exit.rejectProb_nonneg w)
  let nhR : ℕ → ℕ → ℝ := fun r t =>
    ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length =>
      c.1 ≠ (M_check.repeatUntilExit M_exit).qAcc ∧
      c.1 ≠ (M_check.repeatUntilExit M_exit).qRej),
      (roundEnsemble M_check M_exit w r t c).trace.re
  have hnh0_nonneg : ∀ t, 0 ≤ nhR 0 t := fun t =>
    Finset.sum_nonneg fun c _ => posSemidef_trace_re_nonneg (round0At_posSemidef _ _ _ _ _)
  have hnh_succ : ∀ r t, nhR (r + 1) t =
      ∑ s ∈ Finset.range (t + 1), roundLoopArr M_check M_exit w r s * nhR 0 (t - s) := by
    intro r t
    simp only [nhR, roundEnsemble_succ_round, drivenRound0, Finset.sum_apply,
      Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, roundEnsemble]
  have hnhR_nonneg : ∀ r t, 0 ≤ nhR r t := fun r t => by
    cases r with
    | zero => exact hnh0_nonneg t
    | succ r =>
      rw [hnh_succ]
      exact Finset.sum_nonneg fun s _ =>
        mul_nonneg ((roundLoopArr_summable M_check M_exit w r).1 s) (hnh0_nonneg _)
  have hnh_eq : ∀ t, (M_check.repeatUntilExit M_exit).nonHaltProbAt w t =
      ∑ r ∈ Finset.range (t + 1), nhR r t := by
    intro t
    unfold nonHaltProbAt
    simp_rw [repeatUntilExit_ensembleAt_eq_sum_rounds M_check M_exit w t,
      Finset.sum_apply, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  have hnh_tsum : ∀ t, ENNReal.ofReal ((M_check.repeatUntilExit M_exit).nonHaltProbAt w t) =
      ∑' r : ℕ, ENNReal.ofReal (nhR r t) := by
    intro t
    rw [hnh_eq t, ENNReal.ofReal_sum_of_nonneg (fun r _ => hnhR_nonneg r t)]
    symm
    refine tsum_eq_sum fun r hr => ?_
    have htr : t < r := not_lt.mp (by simpa [Finset.mem_range] using hr) |> Nat.lt_of_succ_le
    have hz : roundEnsemble M_check M_exit w r t = 0 :=
      (roundEnsemble_zero_of_lt M_check M_exit w r).1 t htr
    simp [nhR, hz]
  unfold expectedTime
  simp_rw [hnh_tsum]
  rw [tsum_comm]
  have hround_tsum : ∀ r : ℕ, (∑' t : ℕ, ENNReal.ofReal (nhR r t)) =
      ENNReal.ofReal (α ^ r) * (∑' t : ℕ, ENNReal.ofReal (nhR 0 t)) := by
    intro r
    cases r with
    | zero => simp
    | succ r =>
      simp_rw [hnh_succ]
      obtain ⟨ha0, hasum, hatsum⟩ := roundLoopArr_summable M_check M_exit w r
      rw [ennreal_tsum_convolution ha0 hnh0_nonneg,
        ← ENNReal.ofReal_tsum_of_nonneg ha0 hasum, hatsum]
  rw [tsum_congr hround_tsum]
  rw [ENNReal.tsum_mul_right]
  have hgeom_enn : (∑' r : ℕ, ENNReal.ofReal (α ^ r)) = ENNReal.ofReal (1 / (1 - α)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity)
      (summable_geometric_of_lt_one hα0 hlt),
      tsum_geometric_of_lt_one hα0 hlt, one_div]
  rw [hgeom_enn]
  exact mul_le_mul_of_nonneg_left (round0_summary M_check M_exit w).2.2 zero_le

end TwoWayQFA

end CslibFrontier.Computability
