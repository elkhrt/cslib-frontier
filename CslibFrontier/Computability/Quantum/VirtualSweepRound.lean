module

public import CslibFrontier.Computability.Quantum.VirtualPass
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

/-- Helper: fresh reset inflow of a single pass at step `t` and virtual cell `j`. -/
@[expose] noncomputable def passFreshReset {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2))
    (t : ℕ) (m : Q_mem) (pos : Fin (w.length + 2)) : ℝ :=
  match t with
  | 0 => (passEnsembleAt M_sub V w m₀ pos₀ 0 (.reset m, pos)).trace.re
  | u + 1 =>
    (passEnsembleAt M_sub V w m₀ pos₀ (u + 1) (.reset m, pos)).trace.re -
      (passEnsembleAt M_sub V w m₀ pos₀ u (.reset m, pos)).trace.re

theorem passFreshReset_nonneg {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2))
    (t : ℕ) (m : Q_mem) (pos : Fin (w.length + 2)) :
    0 ≤ passFreshReset M_sub V w m₀ pos₀ t m pos := by
  cases t with
  | zero => exact posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _)
  | succ u =>
    simp only [passFreshReset, passEnsembleAt, passStepOp, ↓reduceIte, Matrix.trace_add,
      Complex.add_re, add_sub_cancel_left]
    refine posSemidef_trace_re_nonneg (posSemidef_sum _ _ fun x _ => ?_)
    split_ifs
    · exact ⟨Matrix.isHermitian_zero, fun _ => by simp⟩
    · refine posSemidef_sum _ _ fun τ _ => ?_
      split_ifs
      · exact posSemidef_sum _ _ fun j _ =>
          posSemidef_mul_conjTranspose_same (passEnsembleAt_posSemidef _ _ _ _ _ _ _) _
      · exact ⟨Matrix.isHermitian_zero, fun _ => by simp⟩

theorem sum_passFreshReset {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2))
    (t : ℕ) (m : Q_mem) (pos : Fin (w.length + 2)) :
    ∑ s ∈ Finset.range (t + 1), passFreshReset M_sub V w m₀ pos₀ s m pos =
      (passEnsembleAt M_sub V w m₀ pos₀ t (.reset m, pos)).trace.re := by
  induction t with
  | zero => simp [passFreshReset]
  | succ t ih => rw [Finset.sum_range_succ, ih]; simp [passFreshReset]

/-- Total trace of `passEnsembleAt` is identically `1`. -/
theorem trace_passEnsembleAt {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) (t : ℕ) :
    ∑ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (passEnsembleAt M_sub V w m₀ pos₀ t c).trace = 1 := by
  induction t with
  | zero =>
    unfold passEnsembleAt
    rw [Finset.sum_eq_single (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m₀ .leftEnd, pos₀)]
    · simp [trace_zeroDensity]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t iht =>
    unfold passEnsembleAt passStepOp
    simp_rw [Matrix.trace_add, Finset.sum_add_distrib, Matrix.trace_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← iht]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hnh : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
        (match c.1 with | .reset _ | .acc | .rej => False | _ => True) →
        (if (match c.1 with | .reset _ | .acc | .rej => true | _ => false) then
          passEnsembleAt M_sub V w m₀ pos₀ t c else 0).trace +
        ∑ c' : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
          (if (match c.1 with | .reset _ | .acc | .rej => true | _ => false) then 0
           else let op := (M_sub.sweepVirtual V).deltaQ c.1 (inputTapeAt w c.2)
             ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w c τ = c' then
               ∑ j : Fin op.numKraus,
                 op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t c * (op.kraus τ j)ᴴ
             else 0).trace =
        (passEnsembleAt M_sub V w m₀ pos₀ t c).trace := by
      intro c hc
      have hff : (match c.1 with | .reset _ | .acc | .rej => true | _ => false) = false := by
        rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first | rfl | exact False.elim hc
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Matrix.trace_zero, zero_add]
      set op := (M_sub.sweepVirtual V).deltaQ c.1 (inputTapeAt w c.2)
      have hswap : ∑ c' : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
          (∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w c τ = c' then
            ∑ j : Fin op.numKraus,
              op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t c * (op.kraus τ j)ᴴ else 0).trace =
          ∑ τ : Option T, ∑ j : Fin op.numKraus,
            (op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t c * (op.kraus τ j)ᴴ).trace := by
        simp_rw [Matrix.trace_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_eq_single ((M_sub.sweepVirtual V).nextCfg w c τ)]
        · simp [Matrix.trace_sum]
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hswap]
      have hcyc : ∀ τ j,
        (op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t c * (op.kraus τ j)ᴴ).trace =
          ((op.kraus τ j)ᴴ * op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t c).trace :=
            fun τ j => by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul]
      rw [op.complete, one_mul]
    rcases c with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
    · exact hnh (.init qc, px) trivial
    · exact hnh (.run qx mx σx, px) trivial
    · exact hnh (.step q' mx dx qcx, px) trivial
    · simp
    · exact hnh (.next mx qc, px) trivial
    · simp
    · simp

/-- Single-pass `stepOp` equals `passStepOp` for `c` outside `.reset`/`.next`/`.acc`, and
`.reset` transitions in 1 step to `.next` with `resetZero`. -/
@[expose] noncomputable def roundFullEnsemble {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) (t : ℕ) :
    TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length :=
  let m₀ := (spec.anchor r ⟨0, by omega⟩).1
  let pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  fun c =>
    match c.1 with
    | .run _ _ _ | .step _ _ _ _ | .rej => passEnsembleAt M_sub V w m₀ pos₀ t c
    | .reset m =>
      if ∃ j : Fin ((v r).length + 2), spec.anchor r j = (m, c.2) then
        match t with
        | 0 => passEnsembleAt M_sub V w m₀ pos₀ 0 (.reset m, c.2)
        | u + 1 =>
          passEnsembleAt M_sub V w m₀ pos₀ (u + 1) (.reset m, c.2) -
            passEnsembleAt M_sub V w m₀ pos₀ u (.reset m, c.2)
      else 0
    | .next m qc =>
      ∑ j : Fin ((v r).length + 2),
        if (spec.anchor r j).1 = m then
          let tNext := spec.next_spec r j
          if hr : r.val + 1 < N then
            let h := (by simp only [hr, ↓reduceDIte] at tNext; exact tNext :
              ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
                (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
                (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2)
            ∑ s ∈ Finset.range h.choose,
              if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, c.2) ∧ s + 1 ≤ t then
                (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                  s) m (spec.anchor r j).2 : ℂ) • zeroDensity k
              else 0
          else
            let h := (by simp only [hr, ↓reduceDIte] at tNext; exact tNext :
              ∃ pos', ∃ t ≤ B,
                (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos')
            ∑ s ∈ Finset.range h.choose_spec.choose,
              if (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, c.2) ∧ s + 1 ≤ t then
                (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                  s) m (spec.anchor r j).2 : ℂ) • zeroDensity k
              else 0
        else 0
    | .acc =>
      if hr : r.val + 1 < N then 0
      else
        ∑ j : Fin ((v r).length + 2),
          let tNext := spec.next_spec r j
          let h := (by simp only [hr, ↓reduceDIte] at tNext; exact tNext :
            ∃ pos', ∃ t ≤ B,
              (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos')
          if h.choose = c.2 then
            ∑ t' ∈ Finset.range (t + 1),
              if 1 + h.choose_spec.choose ≤ t' then
                (passFreshReset M_sub V w m₀ pos₀ (t' - (1 + h.choose_spec.choose))
                  (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k
              else 0
          else 0
    | .init _ => 0

/-- Helper: `tNext` extracted uniformly from `spec.next_spec r j`. -/
@[expose] noncomputable def nextDuration {Q_mem Q_c Γ Γ' : Type*}
    {V : VirtualSweepTranslator Q_mem Q_c Γ Γ'} {w : List Γ} {N B : ℕ} {v : Fin N → List Γ'}
    (spec : VirtualSweepSpec V w v B) (r : Fin N) (j : Fin ((v r).length + 2)) : ℕ :=
  if hr : r.val + 1 < N then
    (by have := spec.next_spec r j; simp only [hr, ↓reduceDIte] at this; exact this :
      ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
        (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
        (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose
  else
    (by have := spec.next_spec r j; simp only [hr, ↓reduceDIte] at this; exact this :
      ∃ pos', ∃ t ≤ B,
        (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
          pos').choose_spec.choose

theorem nextDuration_le {Q_mem Q_c Γ Γ' : Type*}
    {V : VirtualSweepTranslator Q_mem Q_c Γ Γ'} {w : List Γ} {N B : ℕ} {v : Fin N → List Γ'}
    (spec : VirtualSweepSpec V w v B) (r : Fin N) (j : Fin ((v r).length + 2)) :
    nextDuration spec r j ≤ B := by
  unfold nextDuration
  split_ifs with hr
  · exact (by have := spec.next_spec r j; simp only [hr, ↓reduceDIte] at this; exact this :
      ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
        (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
        (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose_spec.1
  · exact (by have := spec.next_spec r j; simp only [hr, ↓reduceDIte] at this; exact this :
      ∃ pos', ∃ t ≤ B,
        (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
          pos').choose_spec.choose_spec.1

/-- Outflow of round `r` arriving at the start of round `r + 1` at step `s` (for `r + 1 < N`). -/
@[expose] noncomputable def roundNextOutflow {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) (s : ℕ) : ℝ :=
  let m₀ := (spec.anchor r ⟨0, by omega⟩).1
  let pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  ∑ j : Fin ((v r).length + 2),
    if 1 + nextDuration spec r j ≤ s then
      passFreshReset M_sub V w m₀ pos₀ (s - (1 + nextDuration spec r j))
        (spec.anchor r j).1 (spec.anchor r j).2
    else 0

private theorem passFreshReset_tsum {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) :
    Summable (fun s => ∑ j : Fin ((v r).length + 2),
      passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1 (spec.anchor r ⟨0, by omega⟩).2 s
        (spec.anchor r j).1 (spec.anchor r j).2) ∧
    (∑' s, ∑ j : Fin ((v r).length + 2),
      passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1 (spec.anchor r ⟨0, by omega⟩).2 s
        (spec.anchor r j).1 (spec.anchor r j).2) =
      M_sub.acceptProb (v r) := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  have hpart : ∀ t, ∑ s ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2),
      passFreshReset M_sub V w m₀ pos₀ s (spec.anchor r j).1 (spec.anchor r j).2 =
      ∑ j : Fin ((v r).length + 2),
        (passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1,
          (spec.anchor r j).2)).trace.re := by
    intro t; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_passFreshReset _ _ _ _ _ _ _ _
  have hle1 : ∀ m : ℕ, ∑ j : Fin ((v r).length + 2),
      (passEnsembleAt M_sub V w m₀ pos₀ m (.reset (spec.anchor r j).1,
        (spec.anchor r j).2)).trace.re ≤ 1 := by
    intro m
    let g : Fin ((v r).length + 2) → TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
      fun j => (.reset (spec.anchor r j).1, (spec.anchor r j).2)
    have hginj : Function.Injective g := fun a b h => by
      dsimp only [g] at h
      have h1 := SweepState.reset.inj (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      exact spec.anchor_inj r (Prod.ext h1 h2)
    rw [← Finset.sum_image (f := fun c => (passEnsembleAt M_sub V w m₀ pos₀ m c).trace.re)
      (fun a _ b _ h => hginj h)]
    have hle_u := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image g) fun c =>
      posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef M_sub V w m₀ pos₀ m c)
    have htot : ∑ c, (passEnsembleAt M_sub V w m₀ pos₀ m c).trace.re = 1 := by
      have := congrArg Complex.re (trace_passEnsembleAt M_sub V w m₀ pos₀ m)
      simpa [Complex.re_sum] using this
    linarith
  have hsum_all : Summable (fun s => ∑ j : Fin ((v r).length + 2),
      passFreshReset M_sub V w m₀ pos₀ s (spec.anchor r j).1 (spec.anchor r j).2) := by
    refine summable_of_sum_range_le (fun s => Finset.sum_nonneg fun j _ =>
      passFreshReset_nonneg _ _ _ _ _ _ _ _) (c := 1) fun n => ?_
    cases n with
    | zero => simp
    | succ m => rw [hpart m]; exact hle1 m
  refine ⟨hsum_all, ?_⟩
  have h1 := hsum_all.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hmono : Monotone (fun t => ∑ j : Fin ((v r).length + 2),
      (passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1,
        (spec.anchor r j).2)).trace.re) := by
    intro a b hab; dsimp only; rw [← hpart a, ← hpart b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
      fun _ _ _ => Finset.sum_nonneg fun j _ => passFreshReset_nonneg _ _ _ _ _ _ _ _
  have h2 := tendsto_atTop_ciSup hmono ⟨1, Set.forall_mem_range.mpr hle1⟩
  rw [(single_pass_summary M_sub V w spec r).1] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun t => (hpart t).symm)

private theorem summable_ite_sub (f : ℕ → ℝ) (hf : Summable f) (d : ℕ) :
    Summable (fun s => if d ≤ s then f (s - d) else 0) ∧
    (∑' s, if d ≤ s then f (s - d) else 0) = ∑' s, f s := by
  have hhs : HasSum (fun s => if d ≤ s then f (s - d) else 0) (∑' s, f s) := by
    rw [← hasSum_nat_add_iff' d]
    have h0 : ∑ i ∈ Finset.range d, (if d ≤ i then f (i - d) else (0 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [not_le_of_gt (Finset.mem_range.mp hi)]
    rw [h0, sub_zero]
    have heq : (fun n => if d ≤ n + d then f (n + d - d) else 0) = f := by
      funext n; simp
    rw [heq]; exact hf.hasSum
  exact ⟨hhs.summable, hhs.tsum_eq⟩

private theorem summable_sum_ite_sub {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (d : ι → ℕ)
    (hnn : ∀ i s, 0 ≤ f i s) (hs : Summable (fun s => ∑ i : ι, f i s)) :
    (∀ s, 0 ≤ ∑ i : ι, if d i ≤ s then f i (s - d i) else 0) ∧
    Summable (fun s => ∑ i : ι, if d i ≤ s then f i (s - d i) else 0) ∧
    (∑' s, ∑ i : ι, if d i ≤ s then f i (s - d i) else 0) = ∑' s, ∑ i : ι, f i s := by
  have heach : ∀ i : ι, Summable (f i) := fun i =>
    hs.of_nonneg_of_le (hnn i) fun s =>
      Finset.single_le_sum (fun j _ => hnn j s) (Finset.mem_univ i)
  have hsh := fun i => summable_ite_sub (f i) (heach i) (d i)
  refine ⟨fun s => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hnn i _, le_rfl],
    summable_sum fun i _ => (hsh i).1, ?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => (hsh i).1),
    Summable.tsum_finsetSum (fun i _ => heach i)]
  exact Finset.sum_congr rfl fun i _ => (hsh i).2

theorem roundNextOutflow_summable {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) :
    (∀ s, 0 ≤ roundNextOutflow M_sub V w spec r s) ∧
    Summable (roundNextOutflow M_sub V w spec r) ∧
    ∑' s, roundNextOutflow M_sub V w spec r s = M_sub.acceptProb (v r) := by
  obtain ⟨hsum_all, htsum_all⟩ := passFreshReset_tsum M_sub V w spec r
  have hres := summable_sum_ite_sub
    (fun (j : Fin ((v r).length + 2)) s =>
      passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1
        (spec.anchor r ⟨0, by omega⟩).2 s (spec.anchor r j).1 (spec.anchor r j).2)
    (fun j => 1 + nextDuration spec r j)
    (fun j s => passFreshReset_nonneg _ _ _ _ _ _ _ _) hsum_all
  refine ⟨hres.1, hres.2.1, hres.2.2.trans htsum_all⟩

/-- Exact `.next`-sector contribution to `stepOp w (roundFullEnsemble r t) c'`. -/
private theorem roundFullEnsemble_next_contrib {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) (t : ℕ) (c' : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length) :
    ∑ x ∈ Finset.univ.filter (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match x.1 with | .next _ _ => true | _ => false) : Bool) = true),
      (let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
       ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
         ∑ j : Fin op.numKraus,
           op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
    (match c'.1 with
     | .next m qc =>
       ∑ j : Fin ((v r).length + 2),
         if (spec.anchor r j).1 = m then
           ∑ s ∈ Finset.range (nextDuration spec r j - 1),
             if (V.nextCtrl m).stateAt w (spec.anchor r j).2 (s + 1) = .inl (qc, c'.2) ∧
               s + 1 ≤ t then
               (passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1
                 (spec.anchor r ⟨0, by omega⟩).2 (t - 1 - s) m (spec.anchor r j).2 : ℂ) •
                 zeroDensity k
             else 0
         else 0
     | .acc =>
       if hr : r.val + 1 < N then 0
       else
         ∑ j : Fin ((v r).length + 2),
           let h := (by
             have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
             ∃ pos', ∃ t ≤ B,
               (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos')
           if h.choose = c'.2 ∧ 1 + h.choose_spec.choose ≤ t + 1 then
             (passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1
               (spec.anchor r ⟨0, by omega⟩).2 (t + 1 - (1 + h.choose_spec.choose))
               (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k
           else 0
     | _ => 0) +
    (if hr : r.val + 1 < N then
      (roundNextOutflow M_sub V w spec r (t + 1) : ℂ) •
        (if c' = (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej
            (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1 .leftEnd,
            (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2) then zeroDensity k else 0)
     else 0) := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  -- Exact same controller-step collapse as `.step` in `VirtualPass`:
  -- `.next m qc` at `s < tNext - 1` steps to `.next m` at `s + 1`; at `s = tNext - 1` exits to
  -- `enterVirtualStart (r+1)` (if `r+1 < N`) or `.acc` (if `r+1 = N`)!
  let eNext : (Q_mem × Q_c × Fin (w.length + 2)) →
    TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
    fun x => (.next x.1 x.2.1, x.2.2)
  have heNext_inj : Function.Injective eNext := fun a b h => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; cases h1; subst h2; rfl
  rw [Finset.sum_filter, ← Finset.sum_subset (s₁ :=
    Finset.univ.image eNext) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => heNext_inj h)]
    simp only [Fintype.sum_prod_type, eNext, ↓reduceIte]
    have hstep_each : ∀ (m : Q_mem) (qc : Q_c) (px : Fin (w.length + 2)),
        (let op := (M_sub.sweepVirtual V).deltaQ (.next m qc) (inputTapeAt w px)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (.next m qc, px) τ = c' then
           ∑ idx : Fin op.numKraus,
             op.kraus τ idx * roundFullEnsemble M_sub V w spec r t (.next m qc,
               px) * (op.kraus τ idx)ᴴ
         else 0) =
        if (match (V.nextCtrl m).stepState w (.inl (qc, px)) with
            | .inl (qc', p') => ((SweepState.next m qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
            | .inr (none, p') => (.acc, p')
            | .inr (some (m', σ'), p') =>
              (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' then
          roundFullEnsemble M_sub V w spec r t (.next m qc, px)
        else 0 := by
      intro m qc px
      rw [Finset.sum_eq_single none]
      · simp only [sweepVirtual, SelectiveQuantumOp.idOp, ↓reduceIte,
          Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, nextCfg,
          TapeController.stepState]
        have hcard : (Finset.univ : Finset (Fin ((M_sub.sweepVirtual V).deltaQ (.next m qc)
            (inputTapeAt w px)).numKraus)).card = 1 := by
          dsimp only [sweepVirtual, SelectiveQuantumOp.idOp]
          exact Finset.card_fin 1
        have hsum1 :
            (∑ _idx : Fin ((M_sub.sweepVirtual V).deltaQ (.next m qc) (inputTapeAt w px)).numKraus,
              roundFullEnsemble M_sub V w spec r t (.next m qc, px)) =
            roundFullEnsemble M_sub V w spec r t (.next m qc, px) := by
          rw [Finset.sum_const, hcard, one_smul]
        dsimp only [sweepVirtual, SelectiveQuantumOp.idOp] at hsum1
        rw [hsum1]
        refine congrArg
          (fun z => if z = c' then roundFullEnsemble M_sub V w spec r t (.next m qc, px) else 0)
          ?_
        cases (V.nextCtrl m).delta qc (inputTapeAt w px) with
        | inl qd => rfl
        | inr o => cases o with
          | none => rfl
          | some p => rfl
      · intro τ _ hτ; simp [sweepVirtual, SelectiveQuantumOp.idOp, hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hstep_each]
    -- Expand `roundFullEnsemble` on `.next` and swap `(m, qc, px)` inside `(j, s)`!
    have hswap_all :
        (∑ m : Q_mem, ∑ qc : Q_c, ∑ px : Fin (w.length + 2),
          if (match (V.nextCtrl m).stepState w (.inl (qc, px)) with
              | .inl (qc', p') => ((SweepState.next m qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
              | .inr (none, p') => (.acc, p')
              | .inr (some (m', σ'), p') =>
                (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' then
            roundFullEnsemble M_sub V w spec r t (.next m qc, px) else 0) =
        ∑ j : Fin ((v r).length + 2),
          ∑ s ∈ Finset.range (nextDuration spec r j),
            if (match (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s + 1) with
                | .inl (qc', p') =>
                  ((SweepState.next (spec.anchor r j).1 qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
                | .inr (none, p') => (.acc, p')
                | .inr (some (m', σ'), p') =>
                  (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' ∧
                    s + 1 ≤ t then
              (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                s) (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k
            else 0 := by
      -- Expand `roundFullEnsemble (.next m qc, px)`, pull `m, qc, px` inside `j, s`, and collapse
      -- `m = (anchor r j).1` and `(qc, px) = stateAt s`!
      have hexp : ∀ m qc px,
          (if (match (V.nextCtrl m).stepState w (.inl (qc, px)) with
              | .inl (qc', p') => ((SweepState.next m qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
              | .inr (none, p') => (.acc, p')
              | .inr (some (m', σ'), p') =>
                (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' then
            roundFullEnsemble M_sub V w spec r t (.next m qc, px) else 0) =
          ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
            ∑ s ∈ Finset.range (nextDuration spec r j),
              if (match (V.nextCtrl m).stepState w (.inl (qc, px)) with
                  | .inl (qc', p') => ((SweepState.next m qc' : SweepState Q_sub Q_mem Q_c Γ'),
                    p')
                  | .inr (none, p') => (.acc, p')
                  | .inr (some (m', σ'), p') =>
                    (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' ∧
                 (V.nextCtrl m).stateAt w (spec.anchor r j).2 s = .inl (qc, px) ∧ s + 1 ≤ t then
                (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                  s) m (spec.anchor r j).2 : ℂ) • zeroDensity k
              else 0 else 0 := by
        intro m qc px
        simp only [roundFullEnsemble, m₀, pos₀]
        by_cases hcond : (match (V.nextCtrl m).stepState w (.inl (qc, px)) with
            | .inl (qc', p') => ((SweepState.next m qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
            | .inr (none, p') => (.acc, p')
            | .inr (some (m', σ'), p') =>
              (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c'
        · simp only [hcond, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hm : (spec.anchor r j).1 = m
          · by_cases hr : r.val + 1 < N <;>
              (unfold nextDuration; simp only [hr, hm, ↓reduceDIte, ↓reduceIte])
          · simp [hm]
        · simp only [hcond, false_and, ↓reduceIte, Finset.sum_const_zero, ite_self]
      simp_rw [hexp]
      conv_lhs => arg 2; ext m; arg 2; ext qc; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (spec.anchor r j).1]
      · simp only [↓reduceIte]
        conv_lhs => arg 2; ext qc; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hfin : ∃ t' ≤
          B, ∃ res pos',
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
            · have hnext_st : (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s +
              1) =
                  (V.nextCtrl (spec.anchor r j).1).stepState w (.inl qp) := by
                    rw [TapeController.stateAt, hst]
              rw [hnext_st]; simp
            · intro px _ hpx
              simp [Prod.ext_iff, Ne.symm hpx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro qc _ hqc
            refine Finset.sum_eq_zero fun px _ => ?_
            simp [Prod.ext_iff, Ne.symm hqc]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro m _ hm
        refine Finset.sum_eq_zero fun qc _ => Finset.sum_eq_zero fun px _ => by simp [Ne.symm hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hswap_all]
    -- Split each `s ∈ range (nextDuration spec r j)` into `s < nextDuration - 1` (stays in
    -- `.next`)
    -- and `s = nextDuration - 1` (exits to `enterVirtualStart (r+1)` or `.acc`)!
    have hsplit_last : ∀ j : Fin ((v r).length + 2),
        (∑ s ∈ Finset.range (nextDuration spec r j),
          if (match (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s + 1) with
              | .inl (qc', p') =>
                ((SweepState.next (spec.anchor r j).1 qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
              | .inr (none, p') => (.acc, p')
              | .inr (some (m', σ'), p') =>
                (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' ∧
                  s + 1 ≤ t then
            (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
              s) (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k
          else 0) =
        (match c'.1 with
         | .next m qc =>
           if (spec.anchor r j).1 = m then
             ∑ s ∈ Finset.range (nextDuration spec r j - 1),
               if (V.nextCtrl m).stateAt w (spec.anchor r j).2 (s + 1) = .inl (qc, c'.2) ∧
                 s + 1 ≤ t then
                 (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                   s) m (spec.anchor r j).2 : ℂ) • zeroDensity k
               else 0 else 0
         | _ => 0) +
        (if hr : r.val + 1 < N then
          if 1 + nextDuration spec r j ≤ t + 1 ∧
              c' = (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej
                (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1 .leftEnd,
                (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2) then
            (passFreshReset M_sub V w m₀ pos₀ (t + 1 - (1 + nextDuration spec r j))
              (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k else 0
         else
          let h := (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ pos', ∃ t ≤ B,
              (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos')
          if c' = (.acc, h.choose) ∧ 1 + h.choose_spec.choose ≤ t + 1 then
            (passFreshReset M_sub V w m₀ pos₀ (t + 1 - (1 + h.choose_spec.choose))
              (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k else 0) := by
      intro j
      have hpos : 1 ≤ nextDuration spec r j := by
        unfold nextDuration
        split_ifs with hr
        · exact (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
              (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose_spec.2.1
        · exact (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ pos', ∃ t ≤ B,
              (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
                pos').choose_spec.choose_spec.2.1
      have hrng : nextDuration spec r j = (nextDuration spec r j - 1) + 1 := by omega
      conv_lhs => rw [hrng, Finset.sum_range_succ]
      congr 1
      · -- `s < nextDuration - 1`: `stateAt (s + 1)` is `.inl _`, so matches ONLY `c'.1 = .next`!
        have hmid : ∀ s ∈ Finset.range (nextDuration spec r j - 1),
            (if (match (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s + 1) with
                | .inl (qc', p') =>
                  ((SweepState.next (spec.anchor r j).1 qc' : SweepState Q_sub Q_mem Q_c Γ'), p')
                | .inr (none, p') => (.acc, p')
                | .inr (some (m', σ'), p') =>
                  (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', p')) = c' ∧
                    s + 1 ≤ t then
              (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                s) (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) • zeroDensity k
            else 0) =
            match c'.1 with
            | .next m qc =>
              if (spec.anchor r j).1 = m then
                if (V.nextCtrl m).stateAt w (spec.anchor r j).2 (s + 1) = .inl (qc, c'.2) ∧
                  s + 1 ≤ t then
                  (passFreshReset M_sub V w m₀ pos₀ (t - 1 -
                    s) m (spec.anchor r j).2 : ℂ) • zeroDensity k else 0
              else 0
            | _ => 0 := by
          intro s hs
          have hlt : s + 1 < nextDuration spec r j := by have := Finset.mem_range.mp hs; omega
          have hleft : ((V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s +
            1)).isLeft := by
            unfold nextDuration at hlt
            split_ifs at hlt with hr
            · exact (by
                have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
                ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
                  (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
                  (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose_spec.2.2.1 (s + 1) hlt
            · exact (by
                have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
                ∃ pos', ∃ t ≤ B,
                  (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
                    pos').choose_spec.choose_spec.2.2.1 (s + 1) hlt
          cases hst : (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 (s + 1) with
          | inr _ => rw [hst] at hleft; simp at hleft
          | inl qp =>
            rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩ <;> simp [Prod.mk.injEq]
            by_cases hm : (spec.anchor r j).1 = m
            · subst hm; simp [hst, Prod.ext_iff]
            · simp [hm]
        rw [Finset.sum_congr rfl hmid]
        rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩ <;> simp
      · -- `s = nextDuration - 1`: `stateAt nextDuration = .inr _`!
        rw [← hrng]
        have hsub : t - 1 - (nextDuration spec r j - 1) =
          t + 1 - (1 + nextDuration spec r j) := by omega
        have hle : nextDuration spec r j ≤ t ↔ 1 + nextDuration spec r j ≤ t + 1 := by
          omega
        by_cases hr : r.val + 1 < N
        · simp only [hr, ↓reduceDIte]
          have hdone : (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2
            (nextDuration spec r j) =
              .inr (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd),
                (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2) := by
            unfold nextDuration; simp only [hr, ↓reduceDIte]
            exact (by
              have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
              ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
                (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
                (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose_spec.2.2.2
          simp only [hdone, hle, hsub]
          refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩ rfl rfl
        · simp only [hr, ↓reduceDIte]
          have hdone : (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2
            (nextDuration spec r j) =
              .inr (none, (by
                have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
                ∃ pos', ∃ t ≤ B,
                  (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
                    pos').choose) := by
            unfold nextDuration; simp only [hr, ↓reduceDIte]
            exact (by
              have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
              ∃ pos', ∃ t ≤ B,
                (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
                  pos').choose_spec.choose_spec.2.2.2
          have hd_eq : nextDuration spec r j = (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ pos', ∃ t ≤ B,
              (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none
                pos').choose_spec.choose := by unfold nextDuration; simp [hr]
          rw [hdone, hsub]; simp only [hd_eq]
          refine if_congr
            ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, by omega⟩⟩ rfl rfl
    simp_rw [hsplit_last]
    rw [Finset.sum_add_distrib]
    by_cases hr : r.val + 1 < N
    · simp only [hr, ↓reduceDIte, roundNextOutflow, Complex.ofReal_sum, Finset.sum_smul]
      congr 1
      · rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩ <;> simp
      · split_ifs with hc'
        · refine Finset.sum_congr rfl fun j _ => by
            simp only [hc', and_true]
            split_ifs <;> simp [m₀, pos₀]
        · refine (Finset.sum_eq_zero fun j _ => by simp only [hc', and_false, ↓reduceIte]).trans
            (Finset.sum_eq_zero fun j _ => by simp only [smul_zero]).symm
    · simp only [hr, ↓reduceDIte, add_zero]
      rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [Finset.sum_const_zero, Prod.mk.injEq, true_and, zero_add, m₀, pos₀]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩ rfl rfl
      · simp
  · intro x _ hx
    rcases x with ⟨_ | _ | _ | _ | ⟨mx, qcx⟩ | _ | _, px⟩ <;>
      first
      | (simp; done)
      | exact absurd (Finset.mem_image.mpr ⟨(mx, qcx, px), Finset.mem_univ _, rfl⟩) hx

/-- Helper bridging `sweepVirtual`'s `.reset` Kraus sum to `resetZero_conj` across `Option T`
typeclass instances. -/
private theorem sweepVirtual_reset_conj {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype T] [DecidableEq T] [DecidableEq Q_sub] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (m : Q_mem) (σ : TapeSym Γ) (τ : Option T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    ∑ idx : Fin ((M_sub.sweepVirtual V).deltaQ (.reset m) σ).numKraus,
      ((M_sub.sweepVirtual V).deltaQ (.reset m) σ).kraus τ idx * ρ *
        (((M_sub.sweepVirtual V).deltaQ (.reset m) σ).kraus τ idx)ᴴ =
      if τ = none then ρ.trace • zeroDensity k else 0 := by
  have h := resetZero_conj (k := k) (none : Option T) τ ρ
  dsimp only [sweepVirtual]
  simp only [SelectiveQuantumOp.resetZero] at h ⊢
  exact h

/-- Exact one-step evolution identity for `roundFullEnsemble`: stepping `roundFullEnsemble r t`
under `(M_sub.sweepVirtual V).stepOp w` produces `roundFullEnsemble r (t + 1)` plus (when
`r.val + 1 < N`) the scalar `zeroDensity k` mass `roundNextOutflow r (t + 1)` entering round
`r + 1`. -/
theorem roundFullEnsemble_step {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B)
    (r : Fin N) (t : ℕ) :
    (M_sub.sweepVirtual V).stepOp w (roundFullEnsemble M_sub V w spec r t) =
      roundFullEnsemble M_sub V w spec r (t + 1) +
      if hr : r.val + 1 < N then
        (roundNextOutflow M_sub V w spec r (t + 1) : ℂ) •
          (fun c => if c = (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1 .leftEnd,
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2) then zeroDensity k else 0)
      else 0 := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  -- Helper: `passEnsembleAt` is `0` on `.init`, `.next`, `.acc`!
  have hpass_dead : ∀ (u : ℕ) (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
      (match c.1 with | .init _ | .next _ _ | .acc => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ u c = 0 := by
    intro u
    induction u with
    | zero =>
      intro c hc
      rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try exact False.elim hc
      all_goals
        simp only [passEnsembleAt, enterVirtualStart]
        split_ifs <;> simp_all [Prod.mk.injEq]
    | succ u ih =>
      intro c hc
      unfold passEnsembleAt passStepOp
      simp only [ih c hc, ite_self, zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
      · simp [ih (.init qc, px) trivial]
      · refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) τ ≠ c := by
          intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
          rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try exact False.elim hc
          all_goals
            (cases τ <;> (dsimp only at h1; first | cases h1 | split_ifs at h1))
        simp [hne]
      · refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M_sub.sweepVirtual V).nextCfg w (.step q' mx dx qcx, px) τ ≠ c := by
          intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
          rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> try exact False.elim hc
          all_goals
            rcases hδ : (V.stepCtrl mx dx).delta qcx (inputTapeAt w px) with ⟨_, _⟩ | ⟨_, _⟩ <;>
              simp [hδ] at h1
        simp [hne]
      · simp
      · simp [ih (.next mx qc, px) trivial]
      · simp
      · simp
  -- Check `roundFullEnsemble_step` pointwise on `c'` by splitting `stepOp` into:
  -- (a) `run ∪ step` sources (matching `passStepOp`),
  -- (b) `.reset` sources (delivering `s = 0` of `.next`), and
  -- (c) `.next` sources (advancing `s → s + 1` of `.next`, and exiting at `s = tNext - 1` to
  -- `enterVirtualStart (r+1)` or `.acc`)!
  funext c'
  -- Notice `roundFullEnsemble` on `.run`, `.step`, `.reset`, `.rej` only depends on
  -- `passEnsembleAt`,
  -- and `.next` ONLY steps to `.next`, `.acc`, or `enterVirtualStart (r+1)`!
  have hnext_step : ∀ (x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
      ((match x.1 with | .reset _ | .next _ _ => false | _ => true) : Bool) = true →
      (if x.1 = (M_sub.sweepVirtual V).qAcc ∨
        x.1 = (M_sub.sweepVirtual V).qRej then (0 : Matrix _ _ ℂ)
       else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
           ∑ j : Fin op.numKraus,
             op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
      (if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then 0
       else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
           ∑ j : Fin op.numKraus,
             op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ j)ᴴ else 0) := by
    intro x hx
    rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
    · simp [roundFullEnsemble, hpass_dead t (.init qc, px) trivial]
    · simp only [roundFullEnsemble, m₀, pos₀, show (M_sub.sweepVirtual V).qAcc = .acc from rfl,
        show (M_sub.sweepVirtual V).qRej = .rej from rfl, reduceCtorEq, or_self, ↓reduceIte]
    · simp only [roundFullEnsemble, m₀, pos₀, show (M_sub.sweepVirtual V).qAcc = .acc from rfl,
        show (M_sub.sweepVirtual V).qRej = .rej from rfl, reduceCtorEq, or_self, ↓reduceIte]
    · exact absurd hx (by simp)
    · exact absurd hx (by simp)
    · simp [sweepVirtual]
    · simp [sweepVirtual]
  -- Split `stepOp` sum over `x` into `(non-reset/next)` + `.reset` + `.next`!
  have hreset_contrib :
      ∑ x ∈ Finset.univ.filter (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match x.1 with | .reset _ => true | _ => false) : Bool) = true),
        (let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
           ∑ j : Fin op.numKraus,
             op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
      match c'.1 with
      | .next m qc =>
        ∑ j : Fin ((v r).length + 2),
          if (spec.anchor r j).1 = m ∧ (V.nextCtrl m).qStart = qc ∧ (spec.anchor r j).2 = c'.2 then
            (passFreshReset M_sub V w m₀ pos₀ t m (spec.anchor r j).2 : ℂ) • zeroDensity k
          else 0
      | _ => 0 := by
    let eRes : Fin ((v r).length + 2) → TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
      fun j => (.reset (spec.anchor r j).1, (spec.anchor r j).2)
    have heRes_inj : Function.Injective eRes := fun a b h => by
      dsimp only [eRes] at h
      have h1 := SweepState.reset.inj (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      exact spec.anchor_inj r (Prod.ext h1 h2)
    rw [Finset.sum_filter, ← Finset.sum_subset (s₁ :=
      Finset.univ.image eRes) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => heRes_inj h)]
      have hterm : ∀ j : Fin ((v r).length + 2),
          (if (match (eRes j).1 with | .reset _ => true | _ => false) then
            let op := (M_sub.sweepVirtual V).deltaQ (eRes j).1 (inputTapeAt w (eRes j).2)
            ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eRes j) τ = c' then
              ∑ idx : Fin op.numKraus,
                op.kraus τ idx * roundFullEnsemble M_sub V w spec r t (eRes j)
                  * (op.kraus τ idx)ᴴ else 0
           else 0) =
          match c'.1 with
          | .next m qc =>
            if (spec.anchor r j).1 = m ∧ (V.nextCtrl m).qStart = qc ∧
              (spec.anchor r j).2 = c'.2 then
              (passFreshReset M_sub V w m₀ pos₀ t m (spec.anchor r j).2 : ℂ) • zeroDensity k
            else 0
          | _ => 0 := by
        intro j
        simp only [eRes, ↓reduceIte]
        rw [Finset.sum_eq_single none]
        · rw [sweepVirtual_reset_conj]
          simp only [↓reduceIte, nextCfg, sweepVirtual, HeadDir.moveFinClamp, HeadDir.moveFin?,
            Option.getD_some]
          have htr : (roundFullEnsemble M_sub V w spec r t (.reset (spec.anchor r j).1,
            (spec.anchor r j).2)).trace =
              (passFreshReset M_sub V w m₀ pos₀ t (spec.anchor r j).1 (spec.anchor r j).2 : ℂ) := by
            have hanc : ∃ j' : Fin ((v r).length + 2), spec.anchor r j' =
              ((spec.anchor r j).1, (spec.anchor r j).2) :=
              ⟨j, rfl⟩
            have hpsd : (roundFullEnsemble M_sub V w spec r t (.reset (spec.anchor r j).1,
              (spec.anchor r j).2)).PosSemidef := by
              cases t with
              | zero =>
                simp only [roundFullEnsemble, hanc, ↓reduceIte]
                exact passEnsembleAt_posSemidef _ _ _ _ _ _ _
              | succ u =>
                simp only [roundFullEnsemble, hanc, ↓reduceIte, passEnsembleAt, passStepOp,
                  add_sub_cancel_left]
                refine posSemidef_sum _ _ fun x _ => by
                  split_ifs
                  · exact ⟨Matrix.isHermitian_zero, fun _ => by simp⟩
                  · exact posSemidef_sum _ _ fun τ _ => by
                      split_ifs
                      · exact posSemidef_sum _ _ fun idx _ =>
                          posSemidef_mul_conjTranspose_same (passEnsembleAt_posSemidef _ _ _ _ _ _
                            _) _
                      · exact ⟨Matrix.isHermitian_zero, fun _ => by simp⟩
            have him := posSemidef_trace_im_eq_zero hpsd
            refine Complex.ext ?_ (by simpa using him)
            cases t with
            | zero => simp [roundFullEnsemble, hanc, passFreshReset, m₀, pos₀]
            | succ u =>
              simp only [roundFullEnsemble, hanc, ↓reduceIte, passFreshReset, Matrix.trace_sub,
                Complex.sub_re, Complex.ofReal_re, m₀, pos₀]
          rw [htr]
          rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩ <;>
            simp [Prod.mk.injEq]
          · by_cases hm : (spec.anchor r j).1 = m
            · subst hm; simp
            · simp [hm]
        · intro τ _ hτ
          rw [sweepVirtual_reset_conj]
          simp only [hτ, ↓reduceIte, ite_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      rcases c' with ⟨_ | _ | _ | _ | ⟨m, qc⟩ | _ | _, pos⟩ <;> simp
    · intro x _ hx
      rcases x with ⟨_ | _ | _ | mx | _ | _ | _, px⟩
      · simp
      · simp
      · simp
      · have hnot : ¬ ∃ j : Fin ((v r).length + 2), spec.anchor r j = (mx, px) := by
          rintro ⟨j, hj⟩
          exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [eRes, hj]⟩)
        simp [roundFullEnsemble, hnot]
      · simp
      · simp
      · simp
  have hnext_contrib := roundFullEnsemble_next_contrib M_sub V w spec r t c'
  -- Finally assemble all sectors at `c'`!
  unfold stepOp
  have hpart_sum : ∀ f : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length →
    Matrix (QubitBasis k) (QubitBasis k) ℂ,
      (∑ x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length, f x) =
      (∑ x ∈ Finset.univ.filter (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match x.1 with | .reset _ | .next _ _ => false | _ => true) : Bool) = true), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match x.1 with | .reset _ => true | _ => false) : Bool) = true), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match x.1 with | .next _ _ => true | _ => false) : Bool) = true), f x) := by
    intro f
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> simp
  rw [hpart_sum]
  let passSum (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length) :
      Matrix (QubitBasis k) (QubitBasis k) ℂ :=
    ∑ x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then 0 else
        let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
        ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c then
          ∑ j : Fin op.numKraus,
            op.kraus τ j * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ j)ᴴ else 0
  have h1 : ∑ x ∈ Finset.univ.filter
    (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match x.1 with | .reset _ | .next _ _ => false | _ => true) : Bool) = true),
      (if x.1 = (M_sub.sweepVirtual V).qAcc ∨ x.1 = (M_sub.sweepVirtual V).qRej then 0 else
        let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
        ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
          ∑ j : Fin op.numKraus,
            op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
      passSum c' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ((match x.1 with | .reset _ | .next _ _ => false | _ => true) : Bool) = true
    · simp only [hx, ↓reduceIte]; exact hnext_step x hx
    · rcases x with ⟨_ | _ | _ | mx | ⟨mx, qc⟩ | _ | _, px⟩
      · exact absurd rfl hx
      · exact absurd rfl hx
      · exact absurd rfl hx
      · simp
      · simp [hpass_dead t (.next mx qc, px) trivial]
      · exact absurd rfl hx
      · exact absurd rfl hx
  have h2 : ∑ x ∈ Finset.univ.filter
    (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match x.1 with | .reset _ => true | _ => false) : Bool) = true),
      (if x.1 = (M_sub.sweepVirtual V).qAcc ∨ x.1 = (M_sub.sweepVirtual V).qRej then 0 else
        let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
        ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
          ∑ j : Fin op.numKraus,
            op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
      match c'.1 with
      | .next m qc =>
        ∑ j : Fin ((v r).length + 2),
          if (spec.anchor r j).1 = m ∧ (V.nextCtrl m).qStart = qc ∧ (spec.anchor r j).2 = c'.2 then
            (passFreshReset M_sub V w m₀ pos₀ t m (spec.anchor r j).2 : ℂ) • zeroDensity k else 0
      | _ => 0 := by
    rw [← hreset_contrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hres : ((match x.1 with | .reset _ => true | _ => false) : Bool) = true :=
      (Finset.mem_filter.mp hx).2
    rcases x with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
      first | (exfalso; exact Bool.noConfusion hres) | simp [sweepVirtual]
  have h3_eq : ∑ x ∈ Finset.univ.filter
    (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match x.1 with | .next _ _ => true | _ => false) : Bool) = true),
      (if x.1 = (M_sub.sweepVirtual V).qAcc ∨ x.1 = (M_sub.sweepVirtual V).qRej then 0 else
        let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
        ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
          ∑ j : Fin op.numKraus,
            op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) =
      ∑ x ∈ Finset.univ.filter
        (fun x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match x.1 with | .next _ _ => true | _ => false) : Bool) = true),
        (let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
        ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = c' then
          ∑ j : Fin op.numKraus,
            op.kraus τ j * roundFullEnsemble M_sub V w spec r t x * (op.kraus τ j)ᴴ else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hnx : ((match x.1 with | .next _ _ => true | _ => false) : Bool) = true :=
      (Finset.mem_filter.mp hx).2
    rcases x with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;>
      first | (exfalso; exact Bool.noConfusion hnx) | simp [sweepVirtual]
  rw [h1, h2, h3_eq, hnext_contrib]
  have hpass_eq : ∀ c,
      passEnsembleAt M_sub V w m₀ pos₀ (t + 1) c =
        (if (match c.1 with | .reset _ | .acc | .rej => true | _ => false) then
          passEnsembleAt M_sub V w m₀ pos₀ t c else 0) + passSum c := fun _ => rfl
  simp only [Pi.add_apply, dite_apply, Pi.smul_apply, Pi.zero_apply]
  -- Compare sector-by-sector with `roundFullEnsemble r (t + 1) c' + overflow`!
  rcases c' with ⟨qcx | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qcx⟩ | _ | _, px⟩
  · -- `.init`
    have hp := hpass_eq (.init qcx, px)
    have h0 : passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (.init qcx, px) = 0 :=
      hpass_dead (t + 1) _ trivial
    rw [h0] at hp; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hp; rw [← hp]
    simp only [roundFullEnsemble, sweepVirtual, reduceCtorEq, or_self, ↓reduceIte, zero_add,
      add_zero]
  · -- `.run`
    have hp := hpass_eq (.run qx mx σx, px)
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hp; rw [← hp]
    simp only [roundFullEnsemble, sweepVirtual, reduceCtorEq, or_self, ↓reduceIte, zero_add,
      add_zero, m₀, pos₀]
  · -- `.step`
    have hp := hpass_eq (.step q' mx dx qcx, px)
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hp; rw [← hp]
    simp only [roundFullEnsemble, sweepVirtual, reduceCtorEq, or_self, ↓reduceIte, zero_add,
      add_zero, m₀, pos₀]
  · -- `.reset`
    have hp : passSum (.reset mx, px) =
        passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (.reset mx, px) -
          passEnsembleAt M_sub V w m₀ pos₀ t (.reset mx, px) := by
      have h := hpass_eq (.reset mx, px)
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h.symm
    rw [hp]
    simp only [roundFullEnsemble, sweepVirtual, reduceCtorEq, or_self, ↓reduceIte, zero_add,
      add_zero, m₀, pos₀]
    by_cases hanc : ∃ j : Fin ((v r).length + 2), spec.anchor r j = (mx, px)
    · simp only [hanc, ↓reduceIte]
    · have hz : passEnsembleAt M_sub V w (spec.anchor r ⟨0, by omega⟩).1
          (spec.anchor r ⟨0, by omega⟩).2 (t + 1) (.reset mx, px) = 0 := by
        by_contra hne; obtain ⟨j, hj⟩ :=
          (single_pass_summary M_sub V w spec r).2.1 (t + 1) _ trivial hne
        exact hanc ⟨j, Prod.ext (SweepState.reset.inj (congrArg Prod.fst hj)).symm
          (congrArg Prod.snd hj).symm⟩
      have hz0 : passEnsembleAt M_sub V w (spec.anchor r ⟨0, by omega⟩).1
          (spec.anchor r ⟨0, by omega⟩).2 t (.reset mx, px) = 0 := by
        by_contra hne; obtain ⟨j, hj⟩ := (single_pass_summary M_sub V w spec r).2.1 t _ trivial hne
        exact hanc ⟨j, Prod.ext (SweepState.reset.inj (congrArg Prod.fst hj)).symm
          (congrArg Prod.snd hj).symm⟩
      rw [hz, hz0, sub_self]; simp only [hanc, ↓reduceIte, zero_add]
  · -- `.next`
    have hp := hpass_eq (.next mx qcx, px)
    have h0 : passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (.next mx qcx, px) = 0 :=
      hpass_dead (t + 1) _ trivial
    rw [h0] at hp; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hp; rw [← hp]
    simp only [roundFullEnsemble, sweepVirtual, reduceCtorEq, or_self, ↓reduceIte, zero_add]
    have hnext_zero : (if hr : r.val + 1 < N then (roundNextOutflow M_sub V w spec r (t + 1) : ℂ) •
        (if ((SweepState.next mx qcx : SweepState Q_sub Q_mem Q_c Γ'), px) =
            (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1 .leftEnd,
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2) then zeroDensity k else 0) else 0) =
        0 := by
      split_ifs with hr hEq
      · exfalso; have h1 := congrArg Prod.fst hEq
        simp only [enterVirtualStart] at h1; split_ifs at h1
      · simp
      · rfl
    rw [hnext_zero, add_zero, add_zero]
    dsimp only [m₀, pos₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : (spec.anchor r j).1 = mx
    · subst hm
      simp only [true_and, ↓reduceIte]
      have hpos : 1 ≤ nextDuration spec r j := by
        unfold nextDuration; split_ifs with hr
        · exact (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
              (some ((spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
              (spec.anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2).choose_spec.2.1
        · exact (by
            have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
            ∃ pos', ∃ t ≤ B, (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t
              none pos').choose_spec.choose_spec.2.1
      have hrng : nextDuration spec r j = (nextDuration spec r j - 1) + 1 := by omega
      trans (∑ s ∈ Finset.range (nextDuration spec r j),
          if (V.nextCtrl (spec.anchor r j).1).stateAt w (spec.anchor r j).2 s = .inl (qcx, px) ∧
              s + 1 ≤ t + 1 then
            (passFreshReset M_sub V w (spec.anchor r ⟨0, by omega⟩).1
              (spec.anchor r ⟨0, by omega⟩).2 (t + 1 - 1 - s) (spec.anchor r j).1
              (spec.anchor r j).2 : ℂ) • zeroDensity k else 0)
      · rw [hrng, Finset.sum_range_succ', add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          have hsub : t + 1 - 1 - (s + 1) = t - 1 - s := by omega
          have hle : s + 1 + 1 ≤ t + 1 ↔ s + 1 ≤ t := by omega
          simp only [hsub, hle]
        · simp only [TapeController.stateAt, Sum.inl.injEq, Prod.mk.injEq]
          refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, by omega⟩,
            fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩⟩ ?_ rfl
          simp
      · unfold nextDuration
        split_ifs with hr <;> exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
    · simp [hm]
  · -- `.acc`
    have hp := hpass_eq (.acc, px)
    have h0 : passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (.acc, px) = 0 :=
      hpass_dead (t + 1) _ trivial
    have ht0 : passEnsembleAt M_sub V w m₀ pos₀ t (.acc, px) = 0 := hpass_dead t _ trivial
    rw [h0, ht0] at hp; simp only [↓reduceIte, zero_add] at hp; rw [← hp]
    simp only [roundFullEnsemble, sweepVirtual, true_or, ↓reduceIte, zero_add, add_zero]
    by_cases hr : r.val + 1 < N
    · simp only [hr, ↓reduceDIte, zero_add]
    · simp only [hr, ↓reduceDIte, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : (by
        have h1 := spec.next_spec r j; simp only [hr, ↓reduceDIte] at h1; exact h1 :
        ∃ pos', ∃ t ≤ B,
          (V.nextCtrl (spec.anchor r j).1).Finishes w (spec.anchor r j).2 t none pos').choose = px
      · simp only [hpos, true_and, ↓reduceIte, Finset.sum_range_succ]
      · simp [hpos]
  · -- `.rej`
    have hp := hpass_eq (.rej, px)
    simp only [↓reduceIte] at hp
    simp only [roundFullEnsemble, sweepVirtual, or_true, ↓reduceIte, add_zero, zero_add]
    rw [← add_assoc, ← hp]


end TwoWayQFA

end CslibFrontier.Computability
