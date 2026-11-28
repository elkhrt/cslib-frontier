module

public import CslibFrontier.Computability.Quantum.VirtualSweepRound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Virtual-Tape Sweeps and Single-Tape Simulation for 2QCFAs

This module proves `CslibFrontier.Computability.TwoWayQFA.sweepVirtual_acceptProb` and
`CslibFrontier.Computability.TwoWayQFA.sweepVirtual_expectedTime_le`, and derives the
single-virtual-tape
specialization `CslibFrontier.Computability.TwoWayQFA.virtualSim`.

## Main definitions

* `CslibFrontier.Computability.TwoWayQFA.VirtualTapeTranslator`: single-virtual-tape translator.
* `CslibFrontier.Computability.TwoWayQFA.virtualSim`: single-virtual-tape simulation of a 2QCFA.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.sweepVirtual_acceptProb`: exact acceptance probability
  `∏ r : Fin N, M_sub.acceptProb (v r)`.
* `CslibFrontier.Computability.TwoWayQFA.sweepVirtual_expectedTime_le`: linear expected running-time
  bound for `sweepVirtual`.
* `CslibFrontier.Computability.TwoWayQFA.virtualSim_acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.virtualSim_expectedTime_le`: exact single-virtual-tape
  acceptance probability and expected-time bound.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

namespace TwoWayQFA

/-- Helper: `roundFullEnsemble` at `t = 0` is the point mass at `enterVirtualStart`. -/
private theorem roundFullEnsemble_zero {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) :
    roundFullEnsemble M_sub V w spec r 0 =
      fun c => if c = (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej
        (spec.anchor r ⟨0, by omega⟩).1 .leftEnd,
        (spec.anchor r ⟨0, by omega⟩).2) then zeroDensity k else 0 := by
  funext c
  rcases c with ⟨_ | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qcx⟩ | _ | _, px⟩
  · simp only [roundFullEnsemble]
    symm; rw [ite_eq_right_iff]; intro heq
    exfalso; simp only [enterVirtualStart] at heq
    split_ifs at heq <;> cases congrArg Prod.fst heq
  · simp [roundFullEnsemble, passEnsembleAt, enterVirtualStart]
  · simp [roundFullEnsemble, passEnsembleAt, enterVirtualStart]
  · simp only [roundFullEnsemble, passEnsembleAt]
    by_cases hanc : ∃ j : Fin ((v r).length + 2), spec.anchor r j = (mx, px)
    · simp only [hanc, ↓reduceIte]
    · simp only [hanc, ↓reduceIte]
      symm; rw [ite_eq_right_iff]; intro heq
      exfalso; simp only [enterVirtualStart] at heq
      split_ifs at heq
      · exact hanc ⟨⟨0, by omega⟩, Prod.ext (SweepState.reset.inj (congrArg Prod.fst heq)).symm
          (congrArg Prod.snd heq).symm⟩
      · cases congrArg Prod.fst heq
      · cases congrArg Prod.fst heq
  · simp [roundFullEnsemble, enterVirtualStart]
    split_ifs <;> simp_all
  · simp [roundFullEnsemble, passEnsembleAt, enterVirtualStart]
    split_ifs <;> simp_all
  · simp [roundFullEnsemble, passEnsembleAt, enterVirtualStart]

/-- Round arrival probability sequence `sweepArr` for a non-empty sweep (`N = N' + 1`). -/
private noncomputable def sweepArr {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N' B : ℕ} {v : Fin (N' + 1) → List Γ'}
    (spec : VirtualSweepSpec V w v B) (t₀ : ℕ) :
    (r : ℕ) → r < N' + 1 → ℕ → ℝ :=
  Nat.rec
    (fun _ s => if s = t₀ then 1 else 0)
    (fun r ih hr s =>
      ∑ u ∈ Finset.range (s + 1),
        ih (Nat.lt_of_succ_lt hr) u *
          roundNextOutflow M_sub V w spec ⟨r, Nat.lt_of_succ_lt hr⟩ (s - u))

private theorem sweepArr_zero {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N' B : ℕ} {v : Fin (N' + 1) → List Γ'}
    (spec : VirtualSweepSpec V w v B) (t₀ : ℕ) (hr : 0 < N' + 1) (s : ℕ) :
    sweepArr M_sub V w spec t₀ 0 hr s = if s = t₀ then 1 else 0 := rfl

private theorem sweepArr_succ {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N' B : ℕ} {v : Fin (N' + 1) → List Γ'}
    (spec : VirtualSweepSpec V w v B) (t₀ : ℕ) (r : ℕ) (hr : r + 1 < N' + 1) (s : ℕ) :
    sweepArr M_sub V w spec t₀ (r + 1) hr s =
      ∑ u ∈ Finset.range (s + 1),
        sweepArr M_sub V w spec t₀ r (Nat.lt_of_succ_lt hr) u *
          roundNextOutflow M_sub V w spec ⟨r, Nat.lt_of_succ_lt hr⟩ (s - u) := rfl

/-- Nonnegativity, summability, and exact total mass of `sweepArr`. -/
private theorem sweepArr_props {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N' B : ℕ} {v : Fin (N' + 1) → List Γ'}
    (spec : VirtualSweepSpec V w v B) (t₀ : ℕ) :
    ∀ (r : ℕ) (hr : r < N' + 1),
      (∀ s, 0 ≤ sweepArr M_sub V w spec t₀ r hr s) ∧
      Summable (sweepArr M_sub V w spec t₀ r hr) ∧
      ∑' s, sweepArr M_sub V w spec t₀ r hr s =
        ∏ l ∈ Finset.univ.filter (fun l : Fin (N' + 1) => l.val < r), M_sub.acceptProb (v l) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have h0 : ∀ s, 0 ≤ sweepArr M_sub V w spec t₀ 0 hr s := fun s => by
      dsimp [sweepArr]; split_ifs <;> norm_num
    have hsum : Summable (sweepArr M_sub V w spec t₀ 0 hr) :=
      summable_of_ne_finset_zero (s := {t₀}) fun s hs => by
        dsimp [sweepArr]; simp [Finset.mem_singleton.not.mp hs]
    have hts : ∑' s, sweepArr M_sub V w spec t₀ 0 hr s = 1 := by
      rw [tsum_eq_single t₀]
      · dsimp [sweepArr]; simp
      · intro s hs; dsimp [sweepArr]; simp [hs]
    have hempty : Finset.univ.filter (fun l : Fin (N' + 1) => l.val < 0) = ∅ := by ext l; simp
    rw [hempty, Finset.prod_empty]
    exact ⟨h0, hsum, hts⟩
  | succ r ih =>
    intro hr
    obtain ⟨ih0, ihsum, ihts⟩ := ih (Nat.lt_of_succ_lt hr)
    obtain ⟨ho0, hosum, hots⟩ :=
      roundNextOutflow_summable M_sub V w spec ⟨r, Nat.lt_of_succ_lt hr⟩
    have hnn : ∀ s, 0 ≤ sweepArr M_sub V w spec t₀ (r + 1) hr s := fun s =>
      Finset.sum_nonneg fun u _ => mul_nonneg (ih0 u) (ho0 _)
    have henn := ennreal_tsum_convolution ih0 ho0
    have hconv_eq : ∀ s, sweepArr M_sub V w spec t₀ (r + 1) hr s =
        ∑ u ∈ Finset.range (s + 1),
          sweepArr M_sub V w spec t₀ r (Nat.lt_of_succ_lt hr) u *
            roundNextOutflow M_sub V w spec ⟨r, Nat.lt_of_succ_lt hr⟩ (s - u) :=
      fun _ => rfl
    rw [tsum_congr fun s => by rw [← hconv_eq s]] at henn
    rw [← ENNReal.ofReal_tsum_of_nonneg ih0 ihsum, ← ENNReal.ofReal_tsum_of_nonneg ho0 hosum,
      ihts, hots, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ =>
        M_sub.acceptProb_nonneg (v l))] at henn
    have hfin : (∑' s, ENNReal.ofReal (sweepArr M_sub V w spec t₀ (r + 1) hr s)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    have hsum : Summable (sweepArr M_sub V w spec t₀ (r + 1) hr) :=
      (ENNReal.summable_toReal hfin).congr fun s => ENNReal.toReal_ofReal (hnn s)
    have hts : ∑' s, sweepArr M_sub V w spec t₀ (r + 1) hr s =
        (∏ l ∈ Finset.univ.filter (fun l : Fin (N' + 1) => l.val < r), M_sub.acceptProb (v l)) *
          M_sub.acceptProb (v ⟨r, Nat.lt_of_succ_lt hr⟩) := by
      have h1 := congrArg ENNReal.toReal henn
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn),
        ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg fun l _ =>
          M_sub.acceptProb_nonneg (v l))
          (M_sub.acceptProb_nonneg _))] at h1
      exact h1
    have hfilt : Finset.univ.filter (fun l : Fin (N' + 1) => l.val < r + 1) =
        insert ⟨r, Nat.lt_of_succ_lt hr⟩
          (Finset.univ.filter (fun l : Fin (N' + 1) => l.val < r)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (N' + 1)) ∉
        Finset.univ.filter (fun l : Fin (N' + 1) => l.val < r) := by simp
    rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
    exact ⟨hnn, hsum, hts⟩

/-- Exact decomposition of `(M_sub.sweepVirtual V).ensembleAt w t` for a non-empty sweep. -/
private theorem sweepVirtual_ensembleAt_decomp {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N' B : ℕ} {v : Fin (N' + 1) → List Γ'}
    (spec : VirtualSweepSpec V w v B) {t₀ : ℕ}
    (hinit_fin : V.initCtrl.Finishes w ⟨0, by omega⟩ t₀
      (some ((spec.anchor ⟨0, by omega⟩ ⟨0, by omega⟩).1, .leftEnd))
      (spec.anchor ⟨0, by omega⟩ ⟨0, by omega⟩).2) (t : ℕ) :
    (M_sub.sweepVirtual V).ensembleAt w t =
      (if t < t₀ then
        (M_sub.sweepVirtual V).stepOpIter w t ((M_sub.sweepVirtual V).initEnsemble w.length)
      else 0) +
      ∑ r : Fin (N' + 1), ∑ s ∈ Finset.range (t + 1),
        Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
          roundFullEnsemble M_sub V w spec r (t - s) := by
  have hinit_chain := stepOpIter_init_chain M_sub V w ⟨0, by omega⟩ hinit_fin (zeroDensity k)
  let initPart : ℕ → TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length := fun t =>
    if t < t₀ then
      (M_sub.sweepVirtual V).stepOpIter w t ((M_sub.sweepVirtual V).initEnsemble w.length)
    else 0
  change (M_sub.sweepVirtual V).ensembleAt w t = initPart t + _
  induction t with
  | zero =>
    have ht0_pos : 0 < t₀ := hinit_fin.1
    simp only [initPart, ht0_pos, ↓reduceIte, ensembleAt, zero_add, Finset.range_one,
      Finset.sum_singleton, tsub_self]
    have hzero : ∑ r : Fin (N' + 1),
        Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt 0) •
          roundFullEnsemble M_sub V w spec r 0 = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have ha0 : sweepArr M_sub V w spec t₀ r.val r.isLt 0 = 0 := by
        rcases r with ⟨rv, hrv⟩
        cases rv with
        | zero =>
          rw [sweepArr_zero]; have : (0 : ℕ) ≠ t₀ := by omega
          simp [this]
        | succ rv =>
          rw [sweepArr_succ]
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_self]
          have ho : roundNextOutflow M_sub V w spec ⟨rv, Nat.lt_of_succ_lt hrv⟩ 0 = 0 := by
            unfold roundNextOutflow; exact Finset.sum_eq_zero fun j _ => by simp
          simp [ho]
      simp [ha0]
    rw [hzero, add_zero]; rfl
  | succ t ih =>
    unfold ensembleAt
    rw [ih, stepOp_add]
    have hinitE : (M_sub.sweepVirtual V).initEnsemble w.length =
        fun c => if c = (.init V.initCtrl.qStart, ⟨0, by omega⟩) then zeroDensity k else 0 := rfl
    have hinit_step : (M_sub.sweepVirtual V).stepOp w (initPart t) =
        initPart (t + 1) +
        Complex.ofReal (sweepArr M_sub V w spec t₀ 0 (Nat.zero_lt_succ N') (t + 1)) •
          roundFullEnsemble M_sub V w spec ⟨0, Nat.zero_lt_succ N'⟩ 0 := by
      have h0_eq := roundFullEnsemble_zero M_sub V w spec ⟨0, Nat.zero_lt_succ N'⟩
      by_cases hlt : t + 1 < t₀
      · have hlt' : t < t₀ := by omega
        have hne : t + 1 ≠ t₀ := by omega
        simp only [initPart, hlt, hlt', ↓reduceIte, sweepArr_zero, hne, Complex.ofReal_zero,
          zero_smul, add_zero]
        rfl
      · by_cases heq : t + 1 = t₀
        · have hlt' : t < t₀ := by omega
          simp only [initPart, hlt', ↓reduceIte, sweepArr_zero, heq, lt_irrefl, zero_add,
            Complex.ofReal_one, one_smul]
          change (M_sub.sweepVirtual V).stepOpIter w (t + 1)
            ((M_sub.sweepVirtual V).initEnsemble w.length) = _
          rw [heq, hinitE, hinit_chain.2, h0_eq]
        · have hlt' : ¬ t < t₀ := by omega
          simp only [initPart, hlt, hlt', ↓reduceIte, sweepArr_zero, heq, Complex.ofReal_zero,
            zero_smul, add_zero]
          funext c'; simp [stepOp]
    have hstep_sum_fin : ∀ f : Fin (N' + 1) →
        TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length,
        (M_sub.sweepVirtual V).stepOp w (∑ a : Fin (N' + 1), f a) =
          ∑ a : Fin (N' + 1), (M_sub.sweepVirtual V).stepOp w (f a) := by
      intro f
      have hgen : ∀ S : Finset (Fin (N' + 1)),
          (M_sub.sweepVirtual V).stepOp w (∑ a ∈ S, f a) =
            ∑ a ∈ S, (M_sub.sweepVirtual V).stepOp w (f a) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; funext c'; simp [stepOp]
        | @insert a S ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, stepOp_add, ihs]
      exact hgen Finset.univ
    have hstep_sum_nat : ∀ (S : Finset ℕ) (f : ℕ →
        TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length),
        (M_sub.sweepVirtual V).stepOp w (∑ a ∈ S, f a) =
          ∑ a ∈ S, (M_sub.sweepVirtual V).stepOp w (f a) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; funext c'; simp [stepOp]
      | @insert a S ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, stepOp_add, ihs]
    rw [hinit_step, hstep_sum_fin]
    have hround_step : ∀ r : Fin (N' + 1),
        (M_sub.sweepVirtual V).stepOp w (∑ s ∈ Finset.range (t + 1),
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
            roundFullEnsemble M_sub V w spec r (t - s)) =
        (∑ s ∈ Finset.range (t + 1),
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
            roundFullEnsemble M_sub V w spec r (t + 1 - s)) +
        if hr : r.val + 1 < N' + 1 then
          Complex.ofReal (sweepArr M_sub V w spec t₀ (r.val + 1) hr (t + 1)) •
            roundFullEnsemble M_sub V w spec ⟨r.val + 1, hr⟩ 0
        else 0 := by
      intro r
      rw [hstep_sum_nat]
      have hterm : ∀ s ∈ Finset.range (t + 1),
          (M_sub.sweepVirtual V).stepOp w
            (Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
              roundFullEnsemble M_sub V w spec r (t - s)) =
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
            roundFullEnsemble M_sub V w spec r (t + 1 - s) +
          if hr : r.val + 1 < N' + 1 then
            Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s *
              roundNextOutflow M_sub V w spec r (t + 1 - s)) •
              roundFullEnsemble M_sub V w spec ⟨r.val + 1, hr⟩ 0
          else 0 := by
        intro s hs
        have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsub : t + 1 - s = (t - s) + 1 := by omega
        rw [stepOp_smul, roundFullEnsemble_step M_sub V w spec r (t - s), smul_add, hsub]
        congr 1
        split_ifs with hr
        · rw [roundFullEnsemble_zero M_sub V w spec ⟨r.val + 1, hr⟩, smul_smul,
            Complex.ofReal_mul]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      split_ifs with hr
      · rw [← Finset.sum_smul]; congr 1
        have hlast : sweepArr M_sub V w spec t₀ r.val r.isLt (t + 1) *
            roundNextOutflow M_sub V w spec r 0 = 0 := by
          have ho : roundNextOutflow M_sub V w spec r 0 = 0 := by
            unfold roundNextOutflow; exact Finset.sum_eq_zero fun j _ => by simp
          simp [ho]
        rw [← Complex.ofReal_sum]
        congr 1
        change ∑ s ∈ Finset.range (t + 1),
          sweepArr M_sub V w spec t₀ r.val r.isLt s *
            roundNextOutflow M_sub V w spec r (t + 1 - s) =
          ∑ s ∈ Finset.range (t + 2),
            sweepArr M_sub V w spec t₀ r.val r.isLt s *
              roundNextOutflow M_sub V w spec r (t + 1 - s)
        conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, hlast, add_zero]
      · simp
    rw [Finset.sum_congr rfl fun r _ => hround_step r, Finset.sum_add_distrib]
    have hshift_sum :
        Complex.ofReal (sweepArr M_sub V w spec t₀ 0 (Nat.zero_lt_succ N') (t + 1)) •
          roundFullEnsemble M_sub V w spec ⟨0, Nat.zero_lt_succ N'⟩ 0 +
        ∑ r : Fin (N' + 1), (if hr : r.val + 1 < N' + 1 then
          Complex.ofReal (sweepArr M_sub V w spec t₀ (r.val + 1) hr (t + 1)) •
            roundFullEnsemble M_sub V w spec ⟨r.val + 1, hr⟩ 0 else 0) =
        ∑ r : Fin (N' + 1),
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt (t + 1)) •
            roundFullEnsemble M_sub V w spec r 0 := by
      conv_rhs => rw [Fin.sum_univ_succ]
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hlast0 : (if hr : (Fin.last N').val + 1 < N' + 1 then
          Complex.ofReal (sweepArr M_sub V w spec t₀ ((Fin.last N').val + 1) hr (t + 1)) •
            roundFullEnsemble M_sub V w spec ⟨(Fin.last N').val + 1, hr⟩ 0 else 0) = 0 := by simp
      rw [hlast0, add_zero]
      exact Finset.sum_congr rfl fun r _ => by
        simp only [Fin.val_castSucc, Nat.succ_lt_succ r.isLt, ↓reduceDIte]
        rfl
    have hcomb : ∀ r : Fin (N' + 1),
        (∑ s ∈ Finset.range (t + 2),
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
            roundFullEnsemble M_sub V w spec r (t + 1 - s)) =
        (∑ s ∈ Finset.range (t + 1),
          Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt s) •
            roundFullEnsemble M_sub V w spec r (t + 1 - s)) +
        Complex.ofReal (sweepArr M_sub V w spec t₀ r.val r.isLt (t + 1)) •
          roundFullEnsemble M_sub V w spec r 0 := fun r => by
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [Finset.sum_congr rfl fun r _ => hcomb r, Finset.sum_add_distrib, ← hshift_sum]
    abel

/-- Exact acceptance probability of `sweepVirtual`: the product of `M_sub.acceptProb (v r)` across
all `r : Fin N`. -/
theorem sweepVirtual_acceptProb {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) :
    (M_sub.sweepVirtual V).acceptProb w = ∏ r : Fin N, M_sub.acceptProb (v r) := by
  cases N with
  | zero =>
    have hinit := spec.init_spec
    simp only at hinit
    have hex : ∃ pos', ∃ t₀ ≤ B, V.initCtrl.Finishes w ⟨0, by omega⟩ t₀ none pos' := by
      rcases hinit with ⟨t₀, ht₀, hf⟩ | h2
      · exact ⟨⟨0, by omega⟩, t₀, ht₀, hf⟩
      · exact h2
    obtain ⟨pos', t₀, -, hfin⟩ := hex
    have hchain := stepOpIter_init_chain M_sub V w ⟨0, by omega⟩ hfin (zeroDensity k)
    have hstep_eq : ∀ s, (M_sub.sweepVirtual V).ensembleAt w s =
        (M_sub.sweepVirtual V).stepOpIter w s ((M_sub.sweepVirtual V).initEnsemble w.length) := by
      intro s; induction s with
      | zero => rfl
      | succ s ih => rw [ensembleAt, ih, stepOpIter]
    have hinitE : (M_sub.sweepVirtual V).initEnsemble w.length =
        fun c => if c = (.init V.initCtrl.qStart, ⟨0, by omega⟩) then zeroDensity k else 0 := rfl
    have hacc_t0 : (M_sub.sweepVirtual V).acceptProbAt w t₀ = 1 := by
      unfold acceptProbAt
      rw [hstep_eq t₀, hinitE, hchain.2]
      rw [Finset.sum_eq_single (.acc, pos')]
      · simp [trace_zeroDensity]
      · intro c _ hc; simp [hc]
      · intro h
        rw [Finset.mem_filter] at h
        exact absurd ⟨Finset.mem_univ _, rfl⟩ h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    apply le_antisymm ((M_sub.sweepVirtual V).acceptProb_le_one w)
    exact le_ciSup_of_le ⟨1,
      Set.forall_mem_range.mpr ((M_sub.sweepVirtual V).acceptProbAt_le_one w)⟩
      t₀ (le_of_eq hacc_t0.symm)
  | succ N' =>
    obtain ⟨t₀, ht₀_le, hinit_fin⟩ := spec.init_spec
    have hinit_chain := stepOpIter_init_chain M_sub V w ⟨0, by omega⟩ hinit_fin (zeroDensity k)
    have hdecomp := sweepVirtual_ensembleAt_decomp M_sub V w spec hinit_fin
    have hinitE : (M_sub.sweepVirtual V).initEnsemble w.length =
        fun c => if c = (.init V.initCtrl.qStart, ⟨0, by omega⟩) then zeroDensity k else 0 := rfl
    have haccAt : ∀ t : ℕ, (M_sub.sweepVirtual V).acceptProbAt w t =
        ∑ s ∈ Finset.range (t + 1),
          sweepArr M_sub V w spec t₀ N' (Nat.lt_succ_self N') s *
            (∑ pos : Fin (w.length + 2),
              (roundFullEnsemble M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ (t -
                s) (.acc, pos)).trace.re) := by
      intro t
      unfold acceptProbAt
      let g : Fin (w.length + 2) → TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
        fun pos => (.acc, pos)
      have hset : Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          c.1 = (M_sub.sweepVirtual V).qAcc) = Finset.univ.image g := by
        ext c
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, g, sweepVirtual]
        exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
      rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
      have hinit_acc : ∀ pos, (if t < t₀ then
          (M_sub.sweepVirtual V).stepOpIter w t ((M_sub.sweepVirtual V).initEnsemble w.length)
        else 0) (.acc, pos) = 0 := by
        intro pos; split_ifs with hlt
        · obtain ⟨qc, p, -, hst⟩ := hinit_chain.1 t hlt
          rw [hinitE, hst]; simp
        · rfl
      simp_rw [hdecomp t, Pi.add_apply, g, hinit_acc, zero_add, Finset.sum_apply, Matrix.trace_sum,
        Complex.re_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (⟨N', Nat.lt_succ_self N'⟩ : Fin (N' + 1))]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun pos _ => ?_
        rw [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun pos _ => Finset.sum_eq_zero fun s _ => ?_
        have hlt : r.val + 1 < N' + 1 := by
          have := r.isLt; have : r.val ≠ N' := fun h => hr (Fin.ext h); omega
        simp [roundFullEnsemble, hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlast_acc : ∀ u : ℕ,
        ∑ pos : Fin (w.length + 2),
          (roundFullEnsemble M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ u (.acc, pos)).trace.re =
        ∑ t' ∈ Finset.range (u + 1),
          roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ t' := by
      intro u
      have hnr : ¬ N' + 1 < N' + 1 := Nat.lt_irrefl _
      simp only [roundFullEnsemble, hnr, ↓reduceDIte, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      unfold roundNextOutflow
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      set h := (by
        have h1 := spec.next_spec ⟨N', Nat.lt_succ_self N'⟩ j
        simp only [hnr, ↓reduceDIte] at h1; exact h1 :
        ∃ pos', ∃ t ≤ B,
          (V.nextCtrl (spec.anchor ⟨N', Nat.lt_succ_self N'⟩ j).1).Finishes w
            (spec.anchor ⟨N', Nat.lt_succ_self N'⟩ j).2 t none pos')
      rw [Finset.sum_eq_single h.choose]
      · simp only [↓reduceIte, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        have hdur : nextDuration spec ⟨N', Nat.lt_succ_self N'⟩ j = h.choose_spec.choose := by
          unfold nextDuration; simp
        rw [hdur]
        split_ifs
        · rw [Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
        · simp
      · intro pos _ hpos; simp [Ne.symm hpos]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    obtain ⟨ha0, hasum, hatsum⟩ := sweepArr_props M_sub V w spec t₀ N' (Nat.lt_succ_self N')
    obtain ⟨ho0, hosum, hotsum⟩ :=
      roundNextOutflow_summable M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩
    have hmono_o : Monotone (fun u => ∑ t' ∈ Finset.range (u + 1),
        roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ t') := fun a b hab =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
        fun _ _ _ => ho0 _
    have hbdd_o : BddAbove (Set.range fun u => ∑ t' ∈ Finset.range (u + 1),
        roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ t') :=
      ⟨M_sub.acceptProb (v ⟨N', Nat.lt_succ_self N'⟩),
        Set.forall_mem_range.mpr fun u => by
          rw [← hotsum]; exact hosum.sum_le_tsum _ fun _ _ => ho0 _⟩
    have hsup_o : (⨆ u, ∑ t' ∈ Finset.range (u + 1),
        roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ t') =
        M_sub.acceptProb (v ⟨N', Nat.lt_succ_self N'⟩) := by
      rw [← hotsum]
      have htend := hosum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hbdd : BddAbove (Set.range fun u => ∑ t' ∈ Finset.range (u + 1),
          roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ t') :=
        ⟨∑' s, roundNextOutflow M_sub V w spec ⟨N', Nat.lt_succ_self N'⟩ s,
          Set.forall_mem_range.mpr fun u => hosum.sum_le_tsum _ fun _ _ => ho0 _⟩
      exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono_o hbdd) htend
    change (⨆ t, (M_sub.sweepVirtual V).acceptProbAt w t) = _
    simp_rw [haccAt, hlast_acc]
    rw [iSup_convolution_eq_tsum_mul_iSup ha0 hasum (fun u => Finset.sum_nonneg fun _ _ =>
      ho0 _) hmono_o hbdd_o, hatsum, hsup_o]
    have hfilt : Finset.univ.filter (fun l : Fin (N' + 1) => l.val < N') =
        Finset.univ.erase ⟨N', Nat.lt_succ_self N'⟩ := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
        Fin.ext_iff]
      have := l.isLt; omega
    rw [hfilt, mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun r => M_sub.acceptProb (v r))
      (Finset.mem_univ (⟨N', Nat.lt_succ_self N'⟩ : Fin (N' + 1)))

/-- Per-round expected non-halting time bound for `roundFullEnsemble`. -/
private theorem roundFullEnsemble_expectedTime_le {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) :
    (∑' u : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          c.1 ≠ .acc ∧ c.1 ≠ .rej),
        (roundFullEnsemble M_sub V w spec r u c).trace.re)) ≤
    ENNReal.ofReal ((B + 1 : ℕ) : ℝ) +
    ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r) := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  have hsplit_u : ∀ u : ℕ,
      (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          c.1 ≠ .acc ∧ c.1 ≠ .rej),
        (roundFullEnsemble M_sub V w spec r u c).trace.re) =
      (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passEnsembleAt M_sub V w m₀ pos₀ u c).trace.re) +
      (∑ j : Fin ((v r).length + 2),
        passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2) +
      (∑ j : Fin ((v r).length + 2), ∑ s ∈ Finset.range (nextDuration spec r j),
        if s + 1 ≤ u then
          passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1 (spec.anchor r j).2
        else 0) := by
    intro u
    have hpart : ∀ f : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length → ℝ,
        (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            c.1 ≠ .acc ∧ c.1 ≠ .rej), f c) =
        (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
          f c) +
        (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .reset _ => true | _ => false) : Bool) = true), f c) +
        (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .next _ _ => true | _ => false) : Bool) = true), f c) +
        (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .init _ => true | _ => false) : Bool) = true), f c) := by
      intro f
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> simp
    rw [hpart]
    have hinit0 : ∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match c.1 with | .init _ => true | _ => false) : Bool) = true),
        (roundFullEnsemble M_sub V w spec r u c).trace.re = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hfl := (Finset.mem_filter.mp hc).2
        rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
          first | exact Bool.noConfusion hfl | simp [roundFullEnsemble]
    rw [hinit0, add_zero]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hfl := (Finset.mem_filter.mp hc).2
        rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
          first | exact Bool.noConfusion hfl | simp only [roundFullEnsemble, m₀, pos₀]
      · let eRes : Fin ((v r).length + 2) →
            TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
          fun j => (.reset (spec.anchor r j).1, (spec.anchor r j).2)
        have heRes_inj : Function.Injective eRes := fun a b h => by
          dsimp only [eRes] at h
          have h1 := SweepState.reset.inj (congrArg Prod.fst h)
          have h2 := congrArg Prod.snd h
          exact spec.anchor_inj r (Prod.ext h1 h2)
        rw [Finset.sum_filter,
          ← Finset.sum_subset (s₁ := Finset.univ.image eRes) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => heRes_inj h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hanc : ∃ j' : Fin ((v r).length + 2), spec.anchor r j' =
              ((spec.anchor r j).1, (spec.anchor r j).2) := ⟨j, rfl⟩
          cases u with
          | zero => simp [eRes, roundFullEnsemble, hanc, passFreshReset, m₀, pos₀]
          | succ u' =>
            simp [eRes, roundFullEnsemble, hanc, passFreshReset, Matrix.trace_sub, m₀, pos₀]
        · intro c _ hc
          rcases c with ⟨_ | _ | _ | mx | _ | _ | _, px⟩
          · simp
          · simp
          · simp
          · have hnot : ¬ ∃ j : Fin ((v r).length + 2), spec.anchor r j = (mx, px) := by
              rintro ⟨j, hj⟩
              exact hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [eRes, hj]⟩)
            simp [roundFullEnsemble, hnot]
          · simp
          · simp
          · simp
    · let eNext : (Q_mem × Q_c × Fin (w.length + 2)) →
          TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
        fun x => (.next x.1 x.2.1, x.2.2)
      have heNext_inj : Function.Injective eNext := fun a b h => by
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; cases h1; subst h2; rfl
      rw [Finset.sum_filter,
        ← Finset.sum_subset (s₁ := Finset.univ.image eNext) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => heNext_inj h)]
        simp only [Fintype.sum_prod_type, eNext, ↓reduceIte]
        have hterm : ∀ m qc px, (roundFullEnsemble M_sub V w spec r u (.next m qc, px)).trace.re =
            ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
              ∑ s ∈ Finset.range (nextDuration spec r j),
                if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, px) ∧ s + 1 ≤ u then
                  passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) m (spec.anchor r j).2 else 0
            else 0 := by
          intro m qc px
          have hsum_j : roundFullEnsemble M_sub V w spec r u (.next m qc, px) =
              ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (nextDuration spec r j),
                  if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, px) ∧ s + 1 ≤ u
                  then (passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) m
                    (spec.anchor r j).2 : ℂ) • zeroDensity k
                  else 0
              else 0 := by
            simp only [roundFullEnsemble]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hm : (spec.anchor r j).1 = m
            · subst hm
              simp only [↓reduceIte]
              unfold nextDuration
              split_ifs with hr <;>
                exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
            · simp [hm]
          rw [hsum_j, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [Matrix.trace_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs
            · rw [Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
            · simp
          · simp
        simp_rw [hterm]
        have hsw1 : ∀ m : Q_mem,
            (∑ qc : Q_c, ∑ px : Fin (w.length + 2), ∑ j : Fin ((v r).length + 2),
              if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (nextDuration spec r j),
                  if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, px) ∧ s + 1 ≤ u
                  then passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) m (spec.anchor r j).2
                  else 0 else 0) =
            ∑ j : Fin ((v r).length + 2), ∑ qc : Q_c, ∑ px : Fin (w.length + 2),
              if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (nextDuration spec r j),
                  if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, px) ∧ s + 1 ≤ u
                  then passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) m (spec.anchor r j).2
                  else 0 else 0 := fun m =>
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        rw [Finset.sum_congr rfl fun m _ => hsw1 m, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (spec.anchor r j).1]
        · simp only [↓reduceIte]
          rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hfin : ∃ t' ≤ B, ∃ res pos',
              (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t' res pos' ∧
              t' = nextDuration spec r j := by
            unfold nextDuration
            split_ifs with hr
            · have h := (by
                have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
                ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
                  (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
                  (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2)
              exact ⟨h.choose, h.choose_spec.1, _, _, h.choose_spec.2, rfl⟩
            · have h := (by
                have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
                ∃ pos', ∃ t ≤ B,
                  (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos')
              exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1, _, _,
                h.choose_spec.choose_spec.2, rfl⟩
          obtain ⟨t', -, res, pos', hfin, ht'⟩ := hfin
          have hleft := hfin.2.1 s (by rw [ht']; exact Finset.mem_range.mp hs)
          cases hst : (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 s with
          | inr _ => rw [hst] at hleft; simp at hleft
          | inl qp =>
            rw [Finset.sum_eq_single qp.1]
            · rw [Finset.sum_eq_single qp.2]
              · simp
              · intro px _ hpx; simp [Prod.ext_iff, Ne.symm hpx]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro qc _ hqc
              refine Finset.sum_eq_zero fun px _ => by simp [Prod.ext_iff, Ne.symm hqc]
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro m _ hm
          refine Finset.sum_eq_zero fun qc _ => Finset.sum_eq_zero fun px _ =>
            by simp [Ne.symm hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        rcases x with ⟨_ | _ | _ | _ | ⟨mx, qcx⟩ | _ | _, px⟩
        · simp
        · simp
        · simp
        · simp
        · exact absurd (Finset.mem_image.mpr ⟨(mx, qcx, px), Finset.mem_univ _, rfl⟩) hx
        · simp
        · simp
  have hof : ∀ u : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          c.1 ≠ .acc ∧ c.1 ≠ .rej),
        (roundFullEnsemble M_sub V w spec r u c).trace.re) =
      ENNReal.ofReal (∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passEnsembleAt M_sub V w m₀ pos₀ u c).trace.re) +
      ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
        passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2) +
      ENNReal.ofReal (∑ j : Fin ((v r).length + 2), ∑ s ∈ Finset.range (nextDuration spec r j),
        if s + 1 ≤ u then
          passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1 (spec.anchor r j).2
        else 0) := by
    intro u; rw [hsplit_u u]
    have h1 : 0 ≤ ∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passEnsembleAt M_sub V w m₀ pos₀ u c).trace.re :=
      Finset.sum_nonneg fun c _ =>
        posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _)
    have h2 : 0 ≤ ∑ j : Fin ((v r).length + 2),
        passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2 :=
      Finset.sum_nonneg fun j _ => passFreshReset_nonneg _ _ _ _ _ _ _ _
    have h3 : 0 ≤ ∑ j : Fin ((v r).length + 2), ∑ s ∈ Finset.range (nextDuration spec r j),
        if s + 1 ≤ u then
          passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1 (spec.anchor r j).2
        else 0 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => by
        split_ifs
        · exact passFreshReset_nonneg _ _ _ _ _ _ _ _
        · exact le_rfl
    rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2]
  rw [tsum_congr hof, tsum_add, tsum_add]
  have hbound_rs := (single_pass_summary M_sub V w spec r).2.2
  have hbound_reset_next :
      (∑' u, ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
        passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2)) +
      (∑' u, ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
        ∑ s ∈ Finset.range (nextDuration spec r j),
        if s + 1 ≤ u then
          passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1 (spec.anchor r j).2
        else 0)) ≤
      ENNReal.ofReal ((B + 1 : ℕ) : ℝ) := by
    have hpart1 : ∀ u, ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
        passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2) =
        ∑ j : Fin ((v r).length + 2),
          ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1
            (spec.anchor r j).2) :=
      fun u => ENNReal.ofReal_sum_of_nonneg fun j _ => passFreshReset_nonneg _ _ _ _ _ _ _ _
    have hpart2 : ∀ u, ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
        ∑ s ∈ Finset.range (nextDuration spec r j),
        if s + 1 ≤ u then
          passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1 (spec.anchor r j).2
        else 0) =
        ∑ j : Fin ((v r).length + 2), ∑ s ∈ Finset.range (nextDuration spec r j),
          if s + 1 ≤ u then
            ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ (u - 1 - s) (spec.anchor r j).1
              (spec.anchor r j).2)
          else 0 := by
      intro u
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun s _ => by
        split_ifs
        · exact passFreshReset_nonneg _ _ _ _ _ _ _ _
        · exact le_rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by
        split_ifs
        · exact passFreshReset_nonneg _ _ _ _ _ _ _ _
        · exact le_rfl]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    rw [tsum_congr hpart1, tsum_congr hpart2,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hsh_enn : ∀ (j : Fin ((v r).length + 2)) (s : ℕ),
        (∑' u : ℕ, if s + 1 ≤ u then
          ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ (u - 1 - s)
            (spec.anchor r j).1 (spec.anchor r j).2) else 0) =
        ∑' u : ℕ, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
          (spec.anchor r j).1 (spec.anchor r j).2) := by
      intro j s
      let f : ℕ → ℝ≥0∞ := fun u => ENNReal.ofReal
        (passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2)
      change (∑' u : ℕ, if s + 1 ≤ u then f (u - 1 - s) else 0) = ∑' u : ℕ, f u
      rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun S => ?_
        let T := (S.filter (s + 1 ≤ ·)).image (fun u => u - 1 - s)
        refine le_iSup_of_le T (le_of_eq ?_)
        calc
          ∑ u ∈ S, (if s + 1 ≤ u then f (u - 1 - s) else 0)
              = ∑ u ∈ S.filter (s + 1 ≤ ·), f (u - 1 - s) := by
            rw [Finset.sum_filter]
          _ = ∑ v ∈ T, f v := by
            refine (Finset.sum_image fun a ha b hb h => by
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega).symm
      · refine iSup_le fun S => ?_
        refine le_iSup_of_le (S.image (· + (s + 1))) ?_
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
        refine Finset.sum_le_sum fun u _ => ?_
        have hle : s + 1 ≤ u + (s + 1) := Nat.le_add_left _ _
        have hsub : u + (s + 1) - 1 - s = u := by omega
        simp only [hle, hsub, ↓reduceIte]; exact le_rfl
    have hswap2 : ∀ j : Fin ((v r).length + 2),
        (∑' u : ℕ, ∑ s ∈ Finset.range (nextDuration spec r j),
          if s + 1 ≤ u then
            ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ (u - 1 - s)
              (spec.anchor r j).1 (spec.anchor r j).2) else 0) =
        ∑ _s ∈ Finset.range (nextDuration spec r j),
          ∑' u : ℕ, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
            (spec.anchor r j).1 (spec.anchor r j).2) := fun j => by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      exact Finset.sum_congr rfl fun s _ => hsh_enn j s
    rw [Finset.sum_congr rfl fun j _ => hswap2 j]
    have hle_B : ∀ j : Fin ((v r).length + 2),
        (∑ _s ∈ Finset.range (nextDuration spec r j),
          ∑' u, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
            (spec.anchor r j).1 (spec.anchor r j).2)) ≤
        ENNReal.ofReal (B : ℝ) * ∑' u,
          ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
            (spec.anchor r j).1 (spec.anchor r j).2) := by
      intro j
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast nextDuration_le spec r j)
    calc
      (∑ j, ∑' u, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
          (spec.anchor r j).1 (spec.anchor r j).2)) +
      (∑ j, ∑ _s ∈ Finset.range (nextDuration spec r j),
        ∑' u, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
          (spec.anchor r j).1 (spec.anchor r j).2))
          ≤ (∑ j, ∑' u, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
              (spec.anchor r j).1 (spec.anchor r j).2)) +
            (∑ j, ENNReal.ofReal (B : ℝ) * ∑' u,
              ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
                (spec.anchor r j).1 (spec.anchor r j).2)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => hle_B j)
      _ = ENNReal.ofReal ((B + 1 : ℕ) : ℝ) *
            ∑ j, ∑' u, ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
              (spec.anchor r j).1 (spec.anchor r j).2) := by
        rw [← Finset.mul_sum, ← one_add_mul, Nat.cast_add, Nat.cast_one,
          ENNReal.ofReal_add (Nat.cast_nonneg B) zero_le_one, ENNReal.ofReal_one, add_comm]
      _ ≤ ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        have hpart : ∀ u, ∑ j : Fin ((v r).length + 2),
            ENNReal.ofReal (passFreshReset M_sub V w m₀ pos₀ u
              (spec.anchor r j).1 (spec.anchor r j).2) =
            ENNReal.ofReal (∑ j : Fin ((v r).length + 2),
              passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2) :=
          fun u => (ENNReal.ofReal_sum_of_nonneg fun j _ =>
            passFreshReset_nonneg _ _ _ _ _ _ _ _).symm
        rw [tsum_congr hpart]
        have hpartial : ∀ n : ℕ, ∑ u ∈ Finset.range n, ∑ j : Fin ((v r).length + 2),
            passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2 ≤ 1 := by
          intro n
          cases n with
          | zero => simp
          | succ m =>
            rw [Finset.sum_comm]
            have hrew : ∑ j : Fin ((v r).length + 2), ∑ u ∈ Finset.range (m + 1),
                passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2 =
                ∑ j : Fin ((v r).length + 2),
                  (passEnsembleAt M_sub V w m₀ pos₀ m (.reset (spec.anchor r j).1,
                    (spec.anchor r j).2)).trace.re :=
              Finset.sum_congr rfl fun j _ => sum_passFreshReset _ _ _ _ _ _ _ _
            rw [hrew]
            let g : Fin ((v r).length + 2) →
                TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
              fun j => (.reset (spec.anchor r j).1, (spec.anchor r j).2)
            have hginj : Function.Injective g := fun a b h => by
              dsimp only [g] at h
              have h1 := SweepState.reset.inj (congrArg Prod.fst h)
              have h2 := congrArg Prod.snd h
              exact spec.anchor_inj r (Prod.ext h1 h2)
            rw [← Finset.sum_image (f :=
              fun c => (passEnsembleAt M_sub V w m₀ pos₀ m c).trace.re)
              (fun a _ b _ h => hginj h)]
            have hle_u := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image g) fun c =>
              posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef M_sub V w m₀ pos₀ m c)
            have htot : ∑ c, (passEnsembleAt M_sub V w m₀ pos₀ m c).trace.re = 1 := by
              have := congrArg Complex.re (trace_passEnsembleAt M_sub V w m₀ pos₀ m)
              simpa [Complex.re_sum] using this
            linarith
        have hsum_all : Summable (fun u => ∑ j : Fin ((v r).length + 2),
            passFreshReset M_sub V w m₀ pos₀ u (spec.anchor r j).1 (spec.anchor r j).2) :=
          summable_of_sum_range_le (fun u => Finset.sum_nonneg fun j _ =>
            passFreshReset_nonneg _ _ _ _ _ _ _ _) hpartial
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => Finset.sum_nonneg fun j _ =>
          passFreshReset_nonneg _ _ _ _ _ _ _ _) hsum_all]
        exact ENNReal.ofReal_le_one.mpr
          (le_of_tendsto hsum_all.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial))
      _ = ENNReal.ofReal ((B + 1 : ℕ) : ℝ) := mul_one _
  calc
    _ ≤ ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r) +
        ENNReal.ofReal ((B + 1 : ℕ) : ℝ) := by
      rw [add_assoc]; exact add_le_add hbound_rs hbound_reset_next
    _ = _ := add_comm _ _

/-- Expected running-time upper bound for `sweepVirtual`. -/
theorem sweepVirtual_expectedTime_le {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) :
    (M_sub.sweepVirtual V).expectedTime w ≤
      ENNReal.ofReal (((N + 1 : ℕ) * (B + 2) : ℕ) : ℝ) +
      ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * ∑ r : Fin N, M_sub.expectedTime (v r) := by
  cases N with
  | zero =>
    have hinit := spec.init_spec; simp only at hinit
    have hex : ∃ pos', ∃ t₀ ≤ B, V.initCtrl.Finishes w ⟨0, by omega⟩ t₀ none pos' := by
      rcases hinit with ⟨t₀, ht₀, hf⟩ | h2
      · exact ⟨⟨0, by omega⟩, t₀, ht₀, hf⟩
      · exact h2
    obtain ⟨pos', t₀, ht₀_le, hfin⟩ := hex
    have hchain := stepOpIter_init_chain M_sub V w ⟨0, by omega⟩ hfin (zeroDensity k)
    have hstep_eq : ∀ s, (M_sub.sweepVirtual V).ensembleAt w s =
        (M_sub.sweepVirtual V).stepOpIter w s ((M_sub.sweepVirtual V).initEnsemble w.length) := by
      intro s; induction s with
      | zero => rfl
      | succ s ih => rw [ensembleAt, ih, stepOpIter]
    have hacc_ge : ∀ t, t₀ ≤ t → (M_sub.sweepVirtual V).acceptProbAt w t = 1 := by
      intro t ht
      have h1 : (M_sub.sweepVirtual V).acceptProbAt w t₀ = 1 := by
        unfold acceptProbAt
        rw [hstep_eq t₀, show (M_sub.sweepVirtual V).initEnsemble w.length =
          fun c => if c = (.init V.initCtrl.qStart, ⟨0, by omega⟩) then zeroDensity k else 0
            from rfl, hchain.2]
        rw [Finset.sum_eq_single (.acc, pos')]
        · simp [trace_zeroDensity]
        · intro c _ hc; simp [hc]
        · intro h
          rw [Finset.mem_filter] at h
          exact absurd ⟨Finset.mem_univ _, rfl⟩ h
      have hmono := (M_sub.sweepVirtual V).acceptProbAt_mono w ht
      have hle := (M_sub.sweepVirtual V).acceptProbAt_le_one w t
      linarith
    have hnh0 : ∀ t, t₀ ≤ t → (M_sub.sweepVirtual V).nonHaltProbAt w t = 0 := by
      intro t ht
      have hsum := (M_sub.sweepVirtual V).acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
      rw [hacc_ge t ht] at hsum
      have hr := (M_sub.sweepVirtual V).rejectProbAt_nonneg w t
      have hn := (M_sub.sweepVirtual V).nonHaltProbAt_nonneg w t
      linarith
    unfold expectedTime
    rw [tsum_eq_sum (s := Finset.range t₀)]
    · calc
        ∑ t ∈ Finset.range t₀, ENNReal.ofReal ((M_sub.sweepVirtual V).nonHaltProbAt w t)
            ≤ ∑ _t ∈ Finset.range t₀, (1 : ℝ≥0∞) := Finset.sum_le_sum fun t _ =>
              ENNReal.ofReal_le_one.mpr (by
                have hsum :=
                  (M_sub.sweepVirtual V).acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
                have ha := (M_sub.sweepVirtual V).acceptProbAt_nonneg w t
                have hr := (M_sub.sweepVirtual V).rejectProbAt_nonneg w t
                linarith)
        _ = ENNReal.ofReal (t₀ : ℝ) := by simp [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (((0 + 1 : ℕ) * (B + 2) : ℕ) : ℝ) + _ := by
          refine le_trans (ENNReal.ofReal_le_ofReal
            (by exact_mod_cast (by omega : t₀ ≤ (0 + 1) * (B + 2)))) le_self_add
    · intro t ht; simp [hnh0 t (not_lt.mp (by simpa [Finset.mem_range] using ht))]
  | succ N' =>
    obtain ⟨t₀, ht₀_le, hinit_fin⟩ := spec.init_spec
    have hinit_chain := stepOpIter_init_chain M_sub V w ⟨0, by omega⟩ hinit_fin (zeroDensity k)
    have hdecomp := sweepVirtual_ensembleAt_decomp M_sub V w spec hinit_fin
    have hinitE : (M_sub.sweepVirtual V).initEnsemble w.length =
        fun c => if c = (.init V.initCtrl.qStart, ⟨0, by omega⟩) then zeroDensity k else 0 := rfl
    have harr_le1 : ∀ (r : ℕ) (hr : r < N' + 1),
        (∀ s, 0 ≤ sweepArr M_sub V w spec t₀ r hr s) ∧
        Summable (sweepArr M_sub V w spec t₀ r hr) ∧
        ∑' s, sweepArr M_sub V w spec t₀ r hr s ≤ 1 := fun r hr => by
      obtain ⟨h0, hsum, hts⟩ := sweepArr_props M_sub V w spec t₀ r hr
      have hprod_le : ∀ S : Finset (Fin (N' + 1)), ∏ l ∈ S, M_sub.acceptProb (v l) ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          calc M_sub.acceptProb (v a) * ∏ l ∈ S, M_sub.acceptProb (v l)
              ≤ 1 * 1 := mul_le_mul (M_sub.acceptProb_le_one _) ih
                (Finset.prod_nonneg fun l _ => M_sub.acceptProb_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact ⟨h0, hsum, hts.le.trans (hprod_le _)⟩
    have hnh_decomp : ∀ t : ℕ,
        (M_sub.sweepVirtual V).nonHaltProbAt w t =
        (if t < t₀ then 1 else 0) +
        ∑ r : Fin (N' + 1), ∑ s ∈ Finset.range (t + 1),
          sweepArr M_sub V w spec t₀ r.val r.isLt s *
            (∑ c ∈ Finset.univ.filter
              (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
                c.1 ≠ .acc ∧ c.1 ≠ .rej),
              (roundFullEnsemble M_sub V w spec r (t - s) c).trace.re) := by
      intro t
      unfold nonHaltProbAt
      simp_rw [hdecomp t, Pi.add_apply, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]
      congr 1
      · split_ifs with hlt
        · obtain ⟨qc, p, -, hst⟩ := hinit_chain.1 t hlt
          rw [hinitE, hst, Finset.sum_eq_single (.init qc, p)]
          · simp [trace_zeroDensity]
          · intro c _ hc; simp [hc]
          · intro h
            rw [Finset.mem_filter] at h
            exact absurd ⟨Finset.mem_univ _, by simp [sweepVirtual]⟩ h
        · simp
      · simp_rw [Finset.sum_apply, Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
    have hround_nh_nonneg : ∀ r u, 0 ≤ ∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length => c.1 ≠ .acc ∧ c.1 ≠ .rej),
        (roundFullEnsemble M_sub V w spec r u c).trace.re := fun r u => by
      refine Finset.sum_nonneg fun c hc => ?_
      rcases c with ⟨_ | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qcx⟩ | _ | _, px⟩
      · simp [roundFullEnsemble]
      · exact posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _)
      · exact posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _)
      · simp only [roundFullEnsemble]
        split_ifs with hanc
        · cases u with
          | zero => exact posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _)
          | succ u' =>
            rw [Matrix.trace_sub, Complex.sub_re]
            change 0 ≤ passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1
              (spec.anchor r ⟨0, by omega⟩).2 (u' + 1) mx px
            exact passFreshReset_nonneg _ _ _ _ _ _ _ _
        · simp
      · simp only [roundFullEnsemble, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs with hm hr
        · rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_nonneg fun s _ => ?_
          split_ifs
          · rw [Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
            exact passFreshReset_nonneg _ _ _ _ _ _ _ _
          · simp
        · rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_nonneg fun s _ => ?_
          split_ifs
          · rw [Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
            exact passFreshReset_nonneg _ _ _ _ _ _ _ _
          · simp
        · simp
      · exact absurd rfl (Finset.mem_filter.mp hc).2.1
      · exact absurd rfl (Finset.mem_filter.mp hc).2.2
    unfold expectedTime
    have hof_nh : ∀ t : ℕ, ENNReal.ofReal ((M_sub.sweepVirtual V).nonHaltProbAt w t) =
        ENNReal.ofReal (if t < t₀ then 1 else 0) +
        ∑ r : Fin (N' + 1), ENNReal.ofReal (∑ s ∈ Finset.range (t + 1),
          sweepArr M_sub V w spec t₀ r.val r.isLt s *
            ∑ c ∈ Finset.univ.filter
              (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
                c.1 ≠ .acc ∧ c.1 ≠ .rej),
              (roundFullEnsemble M_sub V w spec r (t - s) c).trace.re) := by
      intro t; rw [hnh_decomp t]
      rw [ENNReal.ofReal_add (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
          mul_nonneg ((harr_le1 r.val r.isLt).1 s) (hround_nh_nonneg r _)),
        ENNReal.ofReal_sum_of_nonneg (fun r _ => Finset.sum_nonneg fun s _ =>
          mul_nonneg ((harr_le1 r.val r.isLt).1 s) (hround_nh_nonneg r _))]
    rw [tsum_congr hof_nh, tsum_add,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hinit_tsum : (∑' t : ℕ, ENNReal.ofReal (if t < t₀ then 1 else 0)) ≤
        ENNReal.ofReal (B : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range t₀)]
      · have h1 : ∀ t ∈ Finset.range t₀,
            ENNReal.ofReal (if t < t₀ then (1 : ℝ) else 0) = 1 := fun t ht => by
          simp [Finset.mem_range.mp ht]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast ht₀_le)
      · intro t ht
        simp only [Finset.mem_range.not.mp ht, ↓reduceIte, ENNReal.ofReal_zero]
    have hround_tsum : ∀ r : Fin (N' + 1),
        (∑' t : ℕ, ENNReal.ofReal (∑ s ∈ Finset.range (t + 1),
          sweepArr M_sub V w spec t₀ r.val r.isLt s * ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
              c.1 ≠ .acc ∧ c.1 ≠ .rej),
            (roundFullEnsemble M_sub V w spec r (t - s) c).trace.re)) ≤
        ENNReal.ofReal ((B + 1 : ℕ) : ℝ) +
        ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r) := by
      intro r
      obtain ⟨ha0, hasum, hatsum⟩ := harr_le1 r.val r.isLt
      rw [ennreal_tsum_convolution ha0 (hround_nh_nonneg r),
        ← ENNReal.ofReal_tsum_of_nonneg ha0 hasum]
      calc
        ENNReal.ofReal (∑' s, sweepArr M_sub V w spec t₀ r.val r.isLt s) * _
            ≤ 1 * (ENNReal.ofReal ((B + 1 : ℕ) : ℝ) +
              ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r)) :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr hatsum)
            (roundFullEnsemble_expectedTime_le M_sub V w spec r)
        _ = _ := one_mul _
    calc
      (∑' t, ENNReal.ofReal (if t < t₀ then 1 else 0)) + ∑ r : Fin (N' + 1), _
          ≤ ENNReal.ofReal (B : ℝ) + ∑ r : Fin (N' + 1),
              (ENNReal.ofReal ((B + 1 : ℕ) : ℝ) +
                ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r)) :=
        add_le_add hinit_tsum (Finset.sum_le_sum fun r _ => hround_tsum r)
      _ = (ENNReal.ofReal (B : ℝ) +
            ((N' + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((B + 1 : ℕ) : ℝ)) +
          ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * ∑ r : Fin (N' + 1), M_sub.expectedTime (v r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, add_assoc]
      _ ≤ ENNReal.ofReal (((N' + 1 + 1 : ℕ) * (B + 2) : ℕ) : ℝ) +
          ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * ∑ r : Fin (N' + 1), M_sub.expectedTime (v r) := by
        refine add_le_add ?_ le_rfl
        rw [← ENNReal.ofReal_natCast (N' + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (Nat.cast_nonneg B) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnat : B + (N' + 1) * (B + 1) ≤ (N' + 1 + 1) * (B + 2) := by
          have : (N' + 1 + 1) * (B + 2) = (N' + 1) * (B + 1) + (N' + 1) + B + 2 := by ring
          omega
        exact_mod_cast hnat

/-! ### Single-virtual-tape specialization (`virtualSim`) -/

/-- A single-virtual-tape translator (`N = 1` specialization of `VirtualSweepTranslator`). -/
@[expose] def VirtualTapeTranslator (Q_mem Q_c Γ Γ' : Type*) : Type _ :=
  TapeController Q_c Γ (Q_mem × TapeSym Γ') ×
    (Q_mem → HeadDir → TapeController Q_c Γ (Q_mem × TapeSym Γ'))

/-- Convert a single-virtual-tape translator to a `VirtualSweepTranslator`. -/
@[expose] def VirtualTapeTranslator.toSweep {Q_mem Q_c Γ Γ' : Type*}
    (V : VirtualTapeTranslator Q_mem Q_c Γ Γ') : VirtualSweepTranslator Q_mem Q_c Γ Γ' where
  initCtrl :=
    { delta := fun qc σ =>
        match V.1.delta qc σ with
        | .inl qd => .inl qd
        | .inr res => .inr (some res)
      qStart := V.1.qStart }
  stepCtrl := V.2
  nextCtrl := fun _ =>
    { delta := fun _ _ => .inr none
      qStart := V.1.qStart }

/-- Single-virtual-tape simulation of `M_sub` via `sweepVirtual`. -/
noncomputable def virtualSim {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype T] [DecidableEq T] [DecidableEq Q_sub] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualTapeTranslator Q_mem Q_c Γ Γ') :
    TwoWayQFA (SweepState Q_sub Q_mem Q_c Γ') Γ (Option T) k :=
  M_sub.sweepVirtual V.toSweep

/-- Single-virtual-tape acceptance probability equals `M_sub.acceptProb v`. -/
theorem virtualSim_acceptProb {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualTapeTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (v : List Γ') {B : ℕ}
    (spec : VirtualSweepSpec V.toSweep w (fun _ : Fin 1 => v) B) :
    (M_sub.virtualSim V).acceptProb w = M_sub.acceptProb v := by
  simpa [virtualSim] using sweepVirtual_acceptProb M_sub V.toSweep w spec

/-- Single-virtual-tape expected running-time upper bound. -/
theorem virtualSim_expectedTime_le {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualTapeTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (v : List Γ') {B : ℕ}
    (spec : VirtualSweepSpec V.toSweep w (fun _ : Fin 1 => v) B) :
    (M_sub.virtualSim V).expectedTime w ≤
      ENNReal.ofReal ((2 * (B + 2) : ℕ) : ℝ) +
      ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime v := by
  simpa [virtualSim] using sweepVirtual_expectedTime_le M_sub V.toSweep w spec

end TwoWayQFA

end CslibFrontier.Computability
