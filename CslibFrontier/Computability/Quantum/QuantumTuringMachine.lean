module

public import Mathlib.Basic.ENNReal.Basic
public import CslibFrontier.Computability.Complexity.ProbabilisticTuringMachine
public import CslibFrontier.Computability.Quantum.SelectiveQuantumOp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Quantum Turing Machines and `BQTISP`

This module formalizes two-way quantum Turing machines (QTMs) with algebraic transition
amplitudes, their density-matrix ensemble evolution, space-bound invariance, and
the simultaneous time-space complexity classes `BQTISP` and `BQTISPClass`.

## Main definitions

* `CslibFrontier.Computability.QTM`: an 11-tuple quantum Turing machine with finite classical
  states,
  read-only endmarked input tape, classical and quantum work tapes, finite `k`-qubit register, and
  algebraic selective quantum operations.
* `CslibFrontier.Computability.QTMClCfg`, `CslibFrontier.Computability.QTMEnsemble`: space-`s`
  classical
  configurations and classical-quantum density-matrix ensembles.
* `CslibFrontier.Computability.QTM.acceptProb`, `CslibFrontier.Computability.QTM.expectedTimeOn`:
  acceptance probability and expected running time in `ℝ≥0∞`.
* `CslibFrontier.Computability.BQTISP`, `CslibFrontier.Computability.BQTISPClass`: bounded-error
  quantum
  simultaneous time-space complexity classes.

## Main results

* `CslibFrontier.Computability.QTM.trace_ensembleAt`: density-matrix ensemble evolution preserves
  total
  trace `1`.
* `CslibFrontier.Computability.QTM.acceptProbOn_eq_of_le`: space-bound invariance of QTM acceptance
  probabilities.
* `CslibFrontier.Computability.BQTISP_mono`, `CslibFrontier.Computability.BQTISPClass_mono`:
  monotonicity
  of `BQTISP` and `BQTISPClass`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

/-- A two-way quantum Turing machine (QTM) with algebraic selective quantum operations
.
-/
structure QTM (Q Γ K T : Type*) [Fintype T] [DecidableEq T] (k : ℕ) : Type _ where
  /-- Positivity of the finite quantum register size `k`. -/
  hk : 0 < k
  /-- Blank work-tape symbol. -/
  blank : K
  /-- Quantum transition function `δ_Q`. -/
  deltaQ : Q → TapeSym Γ → K → SelectiveQuantumOp (k + 1) T
  /-- Classical transition function `δ_C` producing `(q', κ', d_I, d_W, d_Q)`. -/
  deltaC : Q → TapeSym Γ → K → T → Q × K × HeadDir × HeadDir × HeadDir
  /-- Initial classical state `q_0`. -/
  q0 : Q
  /-- Initial value of the measurement register `τ_0`. -/
  tau0 : T
  /-- Accepting state `q_acc`. -/
  qAcc : Q
  /-- Rejecting state `q_rej`. -/
  qRej : Q
  /-- Accept and reject states are distinct. -/
  hAccNeRej : qAcc ≠ qRej

/-- Space-`s` classical configuration of a QTM on an input of length `n`. -/
@[ext]
structure QTMClCfg (Q K T : Type*) (n s : ℕ) : Type _ where
  /-- Current classical state. -/
  state : Q
  /-- Current input head position on `▷ w ◁`. -/
  inPos : Fin (n + 2)
  /-- Classical work-tape contents. -/
  workTape : Fin s → K
  /-- Classical work-tape head position. -/
  workPos : Fin s
  /-- Quantum work-tape head position. -/
  qPos : Fin s
  /-- Current value of the measurement register. -/
  meas : T
  deriving DecidableEq

/-- Equivalence between `QTMClCfg` and a nested product for `Fintype`. -/
def QTMClCfg.equivProd (Q K T : Type*) (n s : ℕ) :
    QTMClCfg Q K T n s ≃ Q × Fin (n + 2) × (Fin s → K) × Fin s × Fin s × T where
  toFun c := (c.state, c.inPos, c.workTape, c.workPos, c.qPos, c.meas)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl

instance instFintypeQTMClCfg {Q K T : Type*} [Fintype Q] [Fintype K] [Fintype T] (n s : ℕ) :
    Fintype (QTMClCfg Q K T n s) :=
  Fintype.ofEquiv _ (QTMClCfg.equivProd Q K T n s).symm

/-- Space-`s` classical-quantum density-matrix ensemble of a QTM. -/
abbrev QTMEnsemble (Q K T : Type*) (k n s : ℕ) : Type _ :=
  QTMClCfg Q K T n s → Matrix (QubitBasis k × QubitBasis s) (QubitBasis k × QubitBasis s) ℂ

namespace QTM

variable {Q Γ K T : Type*} [Fintype T] [DecidableEq T] {k : ℕ}

/-- Initial classical configuration on an input of length `n` in space `s > 0`. -/
@[expose] def initCfg (M : QTM Q Γ K T k) (n s : ℕ) (hs : 0 < s) : QTMClCfg Q K T n s where
  state := M.q0
  inPos := ⟨0, by omega⟩
  workTape := fun _ => M.blank
  workPos := ⟨0, hs⟩
  qPos := ⟨0, hs⟩
  meas := M.tau0

/-- Classical configuration after executing `δ_C` with measurement outcome `τ`. -/
@[expose] def nextClCfg [DecidableEq K] (M : QTM Q Γ K T k) (w : List Γ) {s : ℕ}
    (c : QTMClCfg Q K T w.length s) (τ : T) : QTMClCfg Q K T w.length s :=
  let σ := inputTapeAt w c.inPos
  let κ := c.workTape c.workPos
  let res := M.deltaC c.state σ κ τ
  ⟨res.1, res.2.2.1.moveFinClamp c.inPos, Function.update c.workTape c.workPos res.2.1,
    res.2.2.2.1.moveFinClamp c.workPos, res.2.2.2.2.moveFinClamp c.qPos, τ⟩

/-- Initial density-matrix ensemble with pure zero quantum state at `initCfg`. -/
@[expose] def initEnsemble [DecidableEq Q] [DecidableEq K] (M : QTM Q Γ K T k) (n s : ℕ)
    (hs : 0 < s) : QTMEnsemble Q K T k n s :=
  fun c =>
    if c = M.initCfg n s hs then
      Matrix.of fun rt' rt =>
        if rt' = (fun _ => false, fun _ => false) ∧ rt = (fun _ => false, fun _ => false)
        then 1 else 0
    else 0

private theorem initEnsemble_posSemidef [DecidableEq Q] [DecidableEq K] (M : QTM Q Γ K T k)
    (n s : ℕ) (hs : 0 < s) (c : QTMClCfg Q K T n s) :
    (M.initEnsemble n s hs c).PosSemidef := by
  unfold initEnsemble
  split_ifs
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      split_ifs <;> simp_all
    · have hmul : (Matrix.of (fun rt' rt : QubitBasis k × QubitBasis s =>
          if rt' = (fun _ => false, fun _ => false) ∧ rt = (fun _ => false, fun _ => false)
          then (1 : ℂ) else 0) *ᵥ x) =
          fun a => if a = (fun _ => false, fun _ => false) then
            x (fun _ => false, fun _ => false) else 0 := by
        funext a
        by_cases ha : a = (fun _ => false, fun _ => false) <;>
          simp [Matrix.mulVec, dotProduct, ha]
      rw [hmul, dotProduct]
      have hterm : ∑ i : QubitBasis k × QubitBasis s, star (x i) *
          (if i = (fun _ => false, fun _ => false) then
            x (fun _ => false, fun _ => false) else 0) =
          star (x (fun _ => false, fun _ => false)) * x (fun _ => false, fun _ => false) := by
        rw [Finset.sum_eq_single (fun _ => false, fun _ => false)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Pi.star_apply]
      rw [hterm, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      constructor
      · simp only [neg_mul, sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      · ring
  · exact Matrix.PosSemidef.zero

/-- Single-step density-matrix ensemble evolution of a QTM. Halting states are absorbing. -/
@[expose] def stepEnsemble [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) {s : ℕ} (E : QTMEnsemble Q K T k w.length s) :
    QTMEnsemble Q K T k w.length s :=
  fun c' =>
    (if c'.state = M.qAcc ∨ c'.state = M.qRej then E c' else 0) +
    ∑ c : QTMClCfg Q K T w.length s,
      if c.state = M.qAcc ∨ c.state = M.qRej then 0
      else
        let op := M.deltaQ c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)
        ∑ τ : T,
          if M.nextClCfg w c τ = c' then
            ∑ j : Fin op.numKraus,
              liftWorkOp c.qPos (op.kraus τ j) * E c * (liftWorkOp c.qPos (op.kraus τ j))ᴴ
          else 0

/-- Density-matrix ensemble after `t` steps of `M` on input `w` in space `s`. -/
@[expose] def ensembleAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) : ℕ → QTMEnsemble Q K T k w.length s
  | 0 => M.initEnsemble w.length s hs
  | t + 1 => M.stepEnsemble w (M.ensembleAt w s hs t)

theorem ensembleAt_posSemidef [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ)
    (c : QTMClCfg Q K T w.length s) : (M.ensembleAt w s hs t c).PosSemidef := by
  induction t generalizing c with
  | zero => exact M.initEnsemble_posSemidef w.length s hs c
  | succ t ih =>
    unfold ensembleAt stepEnsemble
    have hpair : ∀ (A B : Matrix (QubitBasis k × QubitBasis s) (QubitBasis k × QubitBasis s) ℂ),
        A.PosSemidef → B.PosSemidef → (A + B).PosSemidef := fun A B hA hB => by
      rw [show A + B = ∑ b : Bool, if b then A else B by simp]
      refine posSemidef_sum _ _ fun b _ => ?_
      cases b <;> simpa using ‹_›
    refine hpair _ _ ?_ ?_
    · split_ifs
      · exact ih c
      · exact Matrix.PosSemidef.zero
    · refine posSemidef_sum _ _ fun x _ => ?_
      split_ifs
      · exact Matrix.PosSemidef.zero
      · refine posSemidef_sum _ _ fun τ _ => ?_
        split_ifs
        · refine posSemidef_sum _ _ fun j _ => ?_
          exact posSemidef_mul_conjTranspose_same (ih x) _
        · exact Matrix.PosSemidef.zero

theorem trace_stepEnsemble [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) {s : ℕ} (E : QTMEnsemble Q K T k w.length s) :
    ∑ c' : QTMClCfg Q K T w.length s, (M.stepEnsemble w E c').trace =
      ∑ c : QTMClCfg Q K T w.length s, (E c).trace := by
  unfold stepEnsemble
  simp_rw [Matrix.trace_add, Finset.sum_add_distrib, Matrix.trace_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hhalt : c.state = M.qAcc ∨ c.state = M.qRej
  · simp [hhalt]
  · simp only [hhalt, ↓reduceIte, Matrix.trace_zero, zero_add]
    set op := M.deltaQ c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)
    have hswap : ∑ c' : QTMClCfg Q K T w.length s,
        (∑ τ : T, (if M.nextClCfg w c τ = c' then
          ∑ j : Fin op.numKraus,
            liftWorkOp c.qPos (op.kraus τ j) * E c * (liftWorkOp c.qPos (op.kraus τ j))ᴴ
          else 0)).trace =
        ∑ τ : T, ∑ j : Fin op.numKraus,
          (liftWorkOp c.qPos (op.kraus τ j) * E c *
            (liftWorkOp c.qPos (op.kraus τ j))ᴴ).trace := by
      simp_rw [Matrix.trace_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_eq_single (M.nextClCfg w c τ)]
      · simp [Matrix.trace_sum]
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hswap]
    have hcyc : ∀ τ : T, ∀ j : Fin op.numKraus,
        (liftWorkOp c.qPos (op.kraus τ j) * E c * (liftWorkOp c.qPos (op.kraus τ j))ᴴ).trace =
        ((liftWorkOp c.qPos (op.kraus τ j))ᴴ * liftWorkOp c.qPos (op.kraus τ j) * E c).trace := by
      intro τ j
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul,
      liftWorkOp_conjTranspose, ← liftWorkOp_mul, ← liftWorkOp_sum]
    rw [op.complete, liftWorkOp_one, one_mul]

theorem trace_ensembleAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    ∑ c : QTMClCfg Q K T w.length s, (M.ensembleAt w s hs t c).trace = 1 := by
  induction t with
  | zero =>
    unfold ensembleAt initEnsemble
    rw [Finset.sum_eq_single (M.initCfg w.length s hs)]
    · simp [Matrix.trace]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    unfold ensembleAt
    rw [M.trace_stepEnsemble, ih]

/-- Acceptance probability at step `t`. -/
@[expose] noncomputable def acceptProbAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : QTMClCfg Q K T w.length s => c.state = M.qAcc),
    (M.ensembleAt w s hs t c).trace.re

/-- Non-halting probability at step `t`. -/
@[expose] noncomputable def nonHaltProbAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter
      (fun c : QTMClCfg Q K T w.length s => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej),
    (M.ensembleAt w s hs t c).trace.re

theorem acceptProbAt_nonneg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    0 ≤ M.acceptProbAt w s hs t :=
  Finset.sum_nonneg fun c _ => posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w s hs t c)

theorem acceptProbAt_le_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    M.acceptProbAt w s hs t ≤ 1 := by
  have hle : M.acceptProbAt w s hs t ≤
      ∑ c : QTMClCfg Q K T w.length s, (M.ensembleAt w s hs t c).trace.re :=
    Finset.sum_le_univ_sum_of_nonneg fun c =>
      posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w s hs t c)
  have hsum : ∑ c : QTMClCfg Q K T w.length s, (M.ensembleAt w s hs t c).trace.re = 1 := by
    have h := congrArg Complex.re (M.trace_ensembleAt w s hs t)
    simpa [Complex.re_sum] using h
  linarith

theorem acceptProbAt_mono [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    M.acceptProbAt w s hs t ≤ M.acceptProbAt w s hs (t + 1) := by
  unfold acceptProbAt
  refine Finset.sum_le_sum fun c hc => ?_
  have hacc : c.state = M.qAcc := (Finset.mem_filter.mp hc).2
  change (M.ensembleAt w s hs t c).trace.re ≤
    (M.stepEnsemble w (M.ensembleAt w s hs t) c).trace.re
  unfold stepEnsemble
  simp only [hacc, true_or, ↓reduceIte, Matrix.trace_add, Complex.add_re, le_add_iff_nonneg_right]
  refine posSemidef_trace_re_nonneg (posSemidef_sum _ _ fun x _ => ?_)
  split_ifs
  · exact Matrix.PosSemidef.zero
  · refine posSemidef_sum _ _ fun τ _ => ?_
    split_ifs
    · refine posSemidef_sum _ _ fun j _ => ?_
      exact posSemidef_mul_conjTranspose_same (M.ensembleAt_posSemidef w s hs t x) _
    · exact Matrix.PosSemidef.zero

/-- `M` stays within `s` classical and quantum work-tape cells on input `w` if no nonzero
non-halting ensemble configuration ever attempts to step left of cell `0` or right of cell
`s - 1` on either work tape. -/
@[expose] def RunsWithinCells [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) : Prop :=
  ∀ (t : ℕ) (c : QTMClCfg Q K T w.length s),
    c.state ≠ M.qAcc → c.state ≠ M.qRej → M.ensembleAt w s hs t c ≠ 0 →
      ∀ (τ : T),
        let res := M.deltaC c.state (inputTapeAt w c.inPos) (c.workTape c.workPos) τ
        ¬ (c.workPos.val = 0 ∧ res.2.2.2.1 = .left) ∧
        ¬ (c.workPos.val + 1 = s ∧ res.2.2.2.1 = .right) ∧
        ¬ (c.qPos.val = 0 ∧ res.2.2.2.2 = .left) ∧
        ¬ (c.qPos.val + 1 = s ∧ res.2.2.2.2 = .right)

/-- Embed a space-`s₁` classical configuration into space `s₂ ≥ s₁` by padding with blanks. -/
@[expose] def embedClCfg (M : QTM Q Γ K T k) {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (c : QTMClCfg Q K T n s₁) : QTMClCfg Q K T n s₂ where
  state := c.state
  inPos := c.inPos
  workTape := fun i => if hi : i.val < s₁ then c.workTape ⟨i.val, hi⟩ else M.blank
  workPos := Fin.castLE h c.workPos
  qPos := Fin.castLE h c.qPos
  meas := c.meas

theorem embedClCfg_injective (M : QTM Q Γ K T k) {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    Function.Injective (M.embedClCfg (n := n) h) := by
  intro c₁ c₂ heq
  apply QTMClCfg.ext
  · simpa [embedClCfg] using congrArg QTMClCfg.state heq
  · simpa [embedClCfg] using congrArg QTMClCfg.inPos heq
  · funext i
    have hwt := congrFun (congrArg QTMClCfg.workTape heq) (Fin.castLE h i)
    simpa [embedClCfg, i.isLt] using hwt
  · exact Fin.ext (congrArg (fun c => c.workPos.val) heq)
  · exact Fin.ext (congrArg (fun c => c.qPos.val) heq)
  · simpa [embedClCfg] using congrArg QTMClCfg.meas heq

/-- Embed a space-`s₁` density matrix into space `s₂ ≥ s₁` by zero-padding work qubits `≥ s₁`. -/
@[expose] def embedQMatrix {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (ρ : Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    Matrix (QubitBasis k × QubitBasis s₂) (QubitBasis k × QubitBasis s₂) ℂ :=
  Matrix.of fun rt' rt =>
    if (∀ i : Fin s₂, s₁ ≤ i.val → rt'.2 i = false) ∧
        (∀ i : Fin s₂, s₁ ≤ i.val → rt.2 i = false) then
      ρ (rt'.1, fun i => rt'.2 (Fin.castLE h i)) (rt.1, fun i => rt.2 (Fin.castLE h i))
    else 0

theorem trace_embedQMatrix {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (ρ : Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    (embedQMatrix h ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, embedQMatrix, Matrix.of_apply]
  let g : QubitBasis k × QubitBasis s₁ → QubitBasis k × QubitBasis s₂ := fun rt =>
    (rt.1, fun i => if hi : i.val < s₁ then rt.2 ⟨i.val, hi⟩ else false)
  have hg_inj : Function.Injective g := by
    intro a b heq
    refine Prod.ext (by simpa [g] using congrArg Prod.fst heq) ?_
    funext j
    have hj := congrFun (congrArg Prod.snd heq) (Fin.castLE h j)
    simpa [g, j.isLt] using hj
  rw [← Finset.sum_subset (s₁ := Finset.univ.image g) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ heq => hg_inj heq)]
    refine Finset.sum_congr rfl fun rt _ => ?_
    have hhi : ∀ i : Fin s₂, s₁ ≤ i.val → (g rt).2 i = false := by
      intro i hi; simp [g, Nat.not_lt.mpr hi]
    have hlo : (fun i : Fin s₁ => (g rt).2 (Fin.castLE h i)) = rt.2 := by
      funext i; simp [g, i.isLt]
    simp only [eq_true hhi, and_self, ↓reduceIte, hlo]; rfl
  · intro rt _ hrt
    by_cases hhi : ∀ i : Fin s₂, s₁ ≤ i.val → rt.2 i = false
    · exfalso
      apply hrt
      refine Finset.mem_image.mpr ⟨(rt.1, fun i => rt.2 (Fin.castLE h i)), Finset.mem_univ _, ?_⟩
      refine Prod.ext rfl ?_
      funext i
      by_cases hi : i.val < s₁
      · simp [g, hi]
      · simp [g, hi, (hhi i (Nat.le_of_not_lt hi)).symm]
    · simp [eq_false hhi]

private theorem embedQMatrix_conj {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (j : Fin s₁)
    (A : Matrix (QubitBasis (k + 1)) (QubitBasis (k + 1)) ℂ)
    (ρ : Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    liftWorkOp (Fin.castLE h j) A * embedQMatrix h ρ * (liftWorkOp (Fin.castLE h j) A)ᴴ =
      embedQMatrix h (liftWorkOp j A * ρ * (liftWorkOp j A)ᴴ) := by
  let g : QubitBasis k × QubitBasis s₁ → QubitBasis k × QubitBasis s₂ := fun rt =>
    (rt.1, fun i => if hi : i.val < s₁ then rt.2 ⟨i.val, hi⟩ else false)
  have hg_inj : Function.Injective g := by
    intro a b heq
    refine Prod.ext (by simpa [g] using congrArg Prod.fst heq) ?_
    funext i
    have hi := congrFun (congrArg Prod.snd heq) (Fin.castLE h i)
    simpa [g, i.isLt] using hi
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [Matrix.mul_apply, liftWorkOp, embedQMatrix, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  by_cases ht' : ∀ i : Fin s₂, s₁ ≤ i.val → t' i = false
  · by_cases ht : ∀ i : Fin s₂, s₁ ≤ i.val → t i = false
    · simp only [eq_true ht', eq_true ht, and_self, ↓reduceIte]
      have hsum_y : ∀ f : QubitBasis k × QubitBasis s₂ → ℂ,
          (∀ y, (¬ ∀ i : Fin s₂, s₁ ≤ i.val → y.2 i = false) → f y = 0) →
          ∑ y : QubitBasis k × QubitBasis s₂, f y =
            ∑ y₁ : QubitBasis k × QubitBasis s₁, f (g y₁) := by
        intro f hf
        rw [← Finset.sum_subset (s₁ := Finset.univ.image g) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ heq => hg_inj heq)]
        · intro y _ hy
          refine hf y fun hhi => hy ?_
          refine Finset.mem_image.mpr ⟨(y.1, fun i => y.2 (Fin.castLE h i)), Finset.mem_univ _, ?_⟩
          refine Prod.ext rfl ?_
          funext i
          by_cases hi : i.val < s₁
          · simp [g, hi]
          · simp [g, hi, (hhi i (Nat.le_of_not_lt hi)).symm]
      rw [hsum_y]
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        have hgy_hi : ∀ i : Fin s₂, s₁ ≤ i.val → (g y₁).2 i = false := by
          intro i hi; simp [g, Nat.not_lt.mpr hi]
        have hgy_lo : (fun i : Fin s₁ => (g y₁).2 (Fin.castLE h i)) = y₁.2 := by
          funext i; simp [g, i.isLt]
        have hgy_j : (g y₁).2 (Fin.castLE h j) = y₁.2 j := by simp [g, j.isLt]
        have hrest_right : (∀ i : Fin s₂, i ≠ Fin.castLE h j → t i = (g y₁).2 i) ↔
            (∀ i : Fin s₁, i ≠ j → t (Fin.castLE h i) = y₁.2 i) := by
          constructor
          · intro h1 i hi
            have hne : Fin.castLE h i ≠ Fin.castLE h j := fun heq => hi (Fin.ext (by
              simpa using congrArg Fin.val heq))
            simpa [g, i.isLt] using h1 (Fin.castLE h i) hne
          · intro h1 i hi
            by_cases hlt : i.val < s₁
            · have hne : (⟨i.val, hlt⟩ : Fin s₁) ≠ j := fun heq => hi (Fin.ext (by
                simpa using congrArg Fin.val heq))
              simpa [g, hlt] using h1 ⟨i.val, hlt⟩ hne
            · rw [ht i (Nat.le_of_not_lt hlt), hgy_hi i (Nat.le_of_not_lt hlt)]
        rw [hsum_y]
        · simp only [eq_true hgy_hi, hgy_lo, hgy_j, hrest_right]
          refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun x₁ _ => ?_) rfl
          have hgx_hi : ∀ i : Fin s₂, s₁ ≤ i.val → (g x₁).2 i = false := by
            intro i hi; simp [g, Nat.not_lt.mpr hi]
          have hgx_lo : (fun i : Fin s₁ => (g x₁).2 (Fin.castLE h i)) = x₁.2 := by
            funext i; simp [g, i.isLt]
          have hgx_j : (g x₁).2 (Fin.castLE h j) = x₁.2 j := by simp [g, j.isLt]
          have hrest_left : (∀ i : Fin s₂, i ≠ Fin.castLE h j → t' i = (g x₁).2 i) ↔
              (∀ i : Fin s₁, i ≠ j → t' (Fin.castLE h i) = x₁.2 i) := by
            constructor
            · intro h1 i hi
              have hne : Fin.castLE h i ≠ Fin.castLE h j := fun heq => hi (Fin.ext (by
                simpa using congrArg Fin.val heq))
              simpa [g, i.isLt] using h1 (Fin.castLE h i) hne
            · intro h1 i hi
              by_cases hlt : i.val < s₁
              · have hne : (⟨i.val, hlt⟩ : Fin s₁) ≠ j := fun heq => hi (Fin.ext (by
                  simpa using congrArg Fin.val heq))
                simpa [g, hlt] using h1 ⟨i.val, hlt⟩ hne
              · rw [ht' i (Nat.le_of_not_lt hlt), hgx_hi i (Nat.le_of_not_lt hlt)]
          simp only [eq_true hgx_hi, hgx_lo, hgx_j, hrest_left]; rfl
        · intro x hx
          have h0 : ¬ ((∀ i : Fin s₂, s₁ ≤ i.val → x.2 i = false) ∧
              ∀ i : Fin s₂, s₁ ≤ i.val → (g y₁).2 i = false) := fun h1 => hx h1.1
          simp [eq_false h0]
      · intro y hy
        by_cases hyt : ∀ i : Fin s₂, i ≠ Fin.castLE h j → t i = y.2 i
        · exfalso
          apply hy
          intro i hi
          have hne : i ≠ Fin.castLE h j := fun heq => by
            subst heq; exact absurd hi (not_le_of_gt j.isLt)
          rw [← hyt i hne, ht i hi]
        · simp [eq_false hyt]
    · simp only [eq_false ht, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyt : ∀ i : Fin s₂, i ≠ Fin.castLE h j → t i = y.2 i
      · have hyhi : ¬ ∀ i : Fin s₂, s₁ ≤ i.val → y.2 i = false := fun h1 =>
          ht fun i hi => by
            have hne : i ≠ Fin.castLE h j := fun heq => by
              subst heq; exact absurd hi (not_le_of_gt j.isLt)
            rw [hyt i hne, h1 i hi]
        have hzero : ∑ x : QubitBasis k × QubitBasis s₂,
            (if ∀ i : Fin s₂, i ≠ Fin.castLE h j → t' i = x.2 i then
              A (Fin.snoc r' (t' (Fin.castLE h j))) (Fin.snoc x.1 (x.2 (Fin.castLE h j))) else 0) *
            (if (∀ i : Fin s₂, s₁ ≤ i.val → x.2 i = false) ∧
                ∀ i : Fin s₂, s₁ ≤ i.val → y.2 i = false then
              ρ (x.1, fun i => x.2 (Fin.castLE h i)) (y.1, fun i => y.2 (Fin.castLE h i))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [eq_false hyhi]
        rw [hzero, zero_mul]
      · simp [eq_false hyt]
  · simp only [eq_false ht', false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hzero : ∑ x : QubitBasis k × QubitBasis s₂,
        (if ∀ i : Fin s₂, i ≠ Fin.castLE h j → t' i = x.2 i then
          A (Fin.snoc r' (t' (Fin.castLE h j))) (Fin.snoc x.1 (x.2 (Fin.castLE h j))) else 0) *
        (if (∀ i : Fin s₂, s₁ ≤ i.val → x.2 i = false) ∧
            ∀ i : Fin s₂, s₁ ≤ i.val → y.2 i = false then
          ρ (x.1, fun i => x.2 (Fin.castLE h i)) (y.1, fun i => y.2 (Fin.castLE h i))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxhi : ∀ i : Fin s₂, s₁ ≤ i.val → x.2 i = false
      · have hne : ¬ ∀ i : Fin s₂, i ≠ Fin.castLE h j → t' i = x.2 i := fun h1 =>
          ht' fun i hi => by
            have hij : i ≠ Fin.castLE h j := fun heq => by
              subst heq; exact absurd hi (not_le_of_gt j.isLt)
            rw [h1 i hij, hxhi i hi]
        simp [eq_false hne]
      · simp [eq_false hxhi]
    rw [hzero, zero_mul]

private theorem embedQMatrix_eq_zero_iff {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (ρ : Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    embedQMatrix h ρ = 0 ↔ ρ = 0 := by
  constructor
  · intro h0
    ext ⟨r', t'⟩ ⟨r, t⟩
    let g : QubitBasis s₁ → QubitBasis s₂ := fun b i =>
      if hi : i.val < s₁ then b ⟨i.val, hi⟩ else false
    have hval := congrFun (congrFun h0 (r', g t')) (r, g t)
    have h1 : ∀ i : Fin s₂, s₁ ≤ i.val → g t' i = false := fun i hi => by
      simp [g, Nat.not_lt.mpr hi]
    have h2 : ∀ i : Fin s₂, s₁ ≤ i.val → g t i = false := fun i hi => by
      simp [g, Nat.not_lt.mpr hi]
    have h3 : (fun i : Fin s₁ => g t' (Fin.castLE h i)) = t' := by funext i; simp [g, i.isLt]
    have h4 : (fun i : Fin s₁ => g t (Fin.castLE h i)) = t := by funext i; simp [g, i.isLt]
    simpa [embedQMatrix, eq_true h1, eq_true h2, h3, h4] using hval
  · intro h0
    subst h0
    ext a b
    simp [embedQMatrix]

private theorem embedQMatrix_add {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (A B : Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    embedQMatrix h (A + B) = embedQMatrix h A + embedQMatrix h B := by
  ext a b; simp only [embedQMatrix, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem embedQMatrix_sum {α : Type*} {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (S : Finset α)
    (f : α → Matrix (QubitBasis k × QubitBasis s₁) (QubitBasis k × QubitBasis s₁) ℂ) :
    embedQMatrix h (∑ a ∈ S, f a) = ∑ a ∈ S, embedQMatrix h (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext a b; simp [embedQMatrix]
  | @insert a S ha ih' => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedQMatrix_add, ih']

theorem ensembleAt_embedClCfg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂)
    (hrun : M.RunsWithinCells w s₁ hs₁) (t : ℕ) :
    (∀ c : QTMClCfg Q K T w.length s₁,
      M.ensembleAt w s₂ (lt_of_lt_of_le hs₁ h) t (M.embedClCfg h c) =
        embedQMatrix h (M.ensembleAt w s₁ hs₁ t c)) ∧
    (∀ c' : QTMClCfg Q K T w.length s₂,
      M.ensembleAt w s₂ (lt_of_lt_of_le hs₁ h) t c' ≠ 0 →
        ∃ c : QTMClCfg Q K T w.length s₁, M.embedClCfg h c = c') := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h
  induction t with
  | zero =>
    constructor
    · intro c
      unfold ensembleAt initEnsemble
      by_cases hc : c = M.initCfg w.length s₁ hs₁
      · subst hc
        have hinit : M.embedClCfg h (M.initCfg w.length s₁ hs₁) = M.initCfg w.length s₂ hs₂ := by
          apply QTMClCfg.ext <;> try rfl
          · funext i; simp [embedClCfg, initCfg]
        rw [hinit]
        simp only [↓reduceIte]
        ext ⟨r', t'⟩ ⟨r, t⟩
        simp only [embedQMatrix, Matrix.of_apply]
        by_cases hlo : (r' = fun _ => false) ∧ (r = fun _ => false)
        · by_cases ht' : ∀ i : Fin s₂, s₁ ≤ i.val → t' i = false
          · by_cases ht : ∀ i : Fin s₂, s₁ ≤ i.val → t i = false
            · have hiff' : t' = (fun _ => false) ↔ (fun i : Fin s₁ => t' (Fin.castLE h i)) =
                  (fun _ => false) := by
                constructor
                · intro heq; funext i; simp [heq]
                · intro heq; funext i
                  by_cases hi : i.val < s₁
                  · exact congrFun heq ⟨i.val, hi⟩
                  · exact ht' i (Nat.le_of_not_lt hi)
              have hiff : t = (fun _ => false) ↔ (fun i : Fin s₁ => t (Fin.castLE h i)) =
                  (fun _ => false) := by
                constructor
                · intro heq; funext i; simp [heq]
                · intro heq; funext i
                  by_cases hi : i.val < s₁
                  · exact congrFun heq ⟨i.val, hi⟩
                  · exact ht i (Nat.le_of_not_lt hi)
              simp [eq_true ht', eq_true ht, hlo.1, hlo.2, hiff', hiff]
            · have hne : t ≠ fun _ => false := fun heq => ht fun i _ => by simp [heq]
              simp [eq_false ht, hne]
          · have hne : t' ≠ fun _ => false := fun heq => ht' fun i _ => by simp [heq]
            simp [eq_false ht', hne]
        · by_cases hr' : r' = fun _ => false
          · have hr : r ≠ fun _ => false := fun hr => hlo ⟨hr', hr⟩
            simp [hr]
          · simp [hr']
      · have hne : M.embedClCfg h c ≠ M.initCfg w.length s₂ hs₂ := by
          intro heq
          apply hc
          apply M.embedClCfg_injective h
          rw [heq]
          apply QTMClCfg.ext <;> try rfl
          · funext i; simp [embedClCfg, initCfg]
        ext a b; simp [hc, hne, embedQMatrix]
    · intro c' hne
      unfold ensembleAt initEnsemble at hne
      split_ifs at hne with hc
      · refine ⟨M.initCfg w.length s₁ hs₁, ?_⟩
        rw [hc]
        apply QTMClCfg.ext <;> try rfl
        · funext i; simp [embedClCfg, initCfg]
      · exact absurd rfl hne
  | succ t ih =>
    obtain ⟨hdist, hsupp⟩ := ih
    have hnext_eq : ∀ (c : QTMClCfg Q K T w.length s₁) (τ : T),
        c.state ≠ M.qAcc → c.state ≠ M.qRej → M.ensembleAt w s₁ hs₁ t c ≠ 0 →
        M.nextClCfg w (M.embedClCfg h c) τ = M.embedClCfg h (M.nextClCfg w c τ) := by
      intro c τ ha hr hne
      have hb := hrun t c ha hr hne τ
      apply QTMClCfg.ext
      · simp [nextClCfg, embedClCfg, c.workPos.isLt]
      · simp [nextClCfg, embedClCfg, c.workPos.isLt]
      · funext i
        by_cases hi : i.val < s₁
        · by_cases heq : i = Fin.castLE h c.workPos
          · subst heq; simp [nextClCfg, embedClCfg, c.workPos.isLt]
          · have hne' : (⟨i.val, hi⟩ : Fin s₁) ≠ c.workPos := fun h1 => heq (Fin.ext (by
              simpa using congrArg Fin.val h1))
            simp [nextClCfg, embedClCfg, hi, heq, hne', c.workPos.isLt]
        · have hne : i ≠ Fin.castLE h c.workPos := fun h1 =>
            hi (by rw [h1]; exact c.workPos.isLt)
          simp [nextClCfg, embedClCfg, hi, hne]
      · have h1 := hb.1
        have h2 := hb.2.1
        simp only [nextClCfg, embedClCfg, Fin.val_castLE, c.workPos.isLt, ↓reduceDIte]
        cases hd : (M.deltaC c.state (inputTapeAt w c.inPos) (c.workTape c.workPos) τ).2.2.2.1
        · have hne0 : c.workPos.val ≠ 0 := fun h0 => h1 ⟨h0, hd⟩
          apply Fin.ext
          simp [HeadDir.moveFinClamp, HeadDir.moveFin?, Nat.pos_of_ne_zero hne0]
        · simp [HeadDir.moveFinClamp, HeadDir.moveFin?]
        · have hlt : c.workPos.val + 1 < s₁ :=
            Nat.lt_of_le_of_ne c.workPos.isLt (fun h0 => h2 ⟨h0, hd⟩)
          have hlt2 : c.workPos.val + 1 < s₂ := lt_of_lt_of_le hlt h
          apply Fin.ext
          simp [HeadDir.moveFinClamp, HeadDir.moveFin?, hlt, hlt2]
      · have h3 := hb.2.2.1
        have h4 := hb.2.2.2
        simp only [nextClCfg, embedClCfg, Fin.val_castLE, c.workPos.isLt, ↓reduceDIte]
        cases hd : (M.deltaC c.state (inputTapeAt w c.inPos) (c.workTape c.workPos) τ).2.2.2.2
        · have hne0 : c.qPos.val ≠ 0 := fun h0 => h3 ⟨h0, hd⟩
          apply Fin.ext
          simp [HeadDir.moveFinClamp, HeadDir.moveFin?, Nat.pos_of_ne_zero hne0]
        · simp [HeadDir.moveFinClamp, HeadDir.moveFin?]
        · have hlt : c.qPos.val + 1 < s₁ := Nat.lt_of_le_of_ne c.qPos.isLt (fun h0 => h4 ⟨h0, hd⟩)
          have hlt2 : c.qPos.val + 1 < s₂ := lt_of_lt_of_le hlt h
          apply Fin.ext
          simp [HeadDir.moveFinClamp, HeadDir.moveFin?, hlt, hlt2]
      · rfl
    have hstep : ∀ c' : QTMClCfg Q K T w.length s₂,
        M.ensembleAt w s₂ hs₂ (t + 1) c' =
          (if c'.state = M.qAcc ∨ c'.state = M.qRej then M.ensembleAt w s₂ hs₂ t c' else 0) +
          ∑ c : QTMClCfg Q K T w.length s₁,
            if c.state = M.qAcc ∨ c.state = M.qRej then 0
            else
              let op := M.deltaQ c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)
              ∑ τ : T,
                if M.embedClCfg h (M.nextClCfg w c τ) = c' then
                  ∑ j : Fin op.numKraus,
                    embedQMatrix h (liftWorkOp c.qPos (op.kraus τ j) *
                      M.ensembleAt w s₁ hs₁ t c * (liftWorkOp c.qPos (op.kraus τ j))ᴴ)
                else 0 := by
      intro c'
      rw [ensembleAt, stepEnsemble]; dsimp only
      congr 1
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (M.embedClCfg h)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ heq => M.embedClCfg_injective h heq)]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hhalt : c.state = M.qAcc ∨ c.state = M.qRej
        · simp [embedClCfg, hhalt]
        · push Not at hhalt
          by_cases hzero : M.ensembleAt w s₁ hs₁ t c = 0
          · have h0 : embedQMatrix h (0 : Matrix (QubitBasis k × QubitBasis s₁) _ ℂ) = 0 := by
              ext a b; simp [embedQMatrix]
            rw [hdist c, hzero, h0]
            simp [embedClCfg, hhalt.1, hhalt.2, h0]
          · have hst : (M.embedClCfg h c).state ≠ M.qAcc ∧ (M.embedClCfg h c).state ≠ M.qRej :=
              hhalt
            have hwt : (M.embedClCfg h c).workTape (M.embedClCfg h c).workPos =
                c.workTape c.workPos := by simp [embedClCfg, c.workPos.isLt]
            have hq : (M.embedClCfg h c).qPos = Fin.castLE h c.qPos := rfl
            have hin : (M.embedClCfg h c).inPos = c.inPos := rfl
            have hst_eq : (M.embedClCfg h c).state = c.state := rfl
            simp only [hst.1, hst.2, hhalt.1, hhalt.2, or_self, ↓reduceIte]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [hnext_eq c τ hhalt.1 hhalt.2 hzero]
            split_ifs
            · rw [hst_eq, hin, hwt, hq, hdist c]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [embedQMatrix_conj]
            · rfl
      · intro x _ hx
        by_cases hzero : M.ensembleAt w s₂ hs₂ t x = 0
        · simp [hzero]
        · obtain ⟨c, rfl⟩ := hsupp x hzero
          exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩) hx
    constructor
    · intro c₁
      rw [hstep (M.embedClCfg h c₁)]
      rw [ensembleAt, stepEnsemble]; dsimp only
      have h1 : (if (M.embedClCfg h c₁).state = M.qAcc ∨ (M.embedClCfg h c₁).state = M.qRej then
          M.ensembleAt w s₂ hs₂ t (M.embedClCfg h c₁) else 0) =
          embedQMatrix h (if c₁.state = M.qAcc ∨ c₁.state = M.qRej then
            M.ensembleAt w s₁ hs₁ t c₁ else 0) := by
        by_cases hh : c₁.state = M.qAcc ∨ c₁.state = M.qRej
        · have hh' : (M.embedClCfg h c₁).state = M.qAcc ∨ (M.embedClCfg h c₁).state = M.qRej := hh
          simp only [hh, hh', ↓reduceIte]
          exact hdist c₁
        · have hh' : ¬ ((M.embedClCfg h c₁).state = M.qAcc ∨
              (M.embedClCfg h c₁).state = M.qRej) := hh
          simp only [hh, hh', ↓reduceIte]
          ext a b; simp [embedQMatrix]
      rw [h1, embedQMatrix_add, embedQMatrix_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · ext a b; simp [embedQMatrix]
      · rw [embedQMatrix_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hinj : M.embedClCfg h (M.nextClCfg w c τ) = M.embedClCfg h c₁ ↔
            M.nextClCfg w c τ = c₁ :=
          ⟨fun heq => M.embedClCfg_injective h heq, fun heq => congrArg _ heq⟩
        simp only [hinj]
        split_ifs
        · rw [embedQMatrix_sum]
        · ext a b; simp [embedQMatrix]
    · intro c' hne
      rw [hstep c'] at hne
      by_cases h1 : (if c'.state = M.qAcc ∨ c'.state = M.qRej then
          M.ensembleAt w s₂ hs₂ t c' else 0) ≠ 0
      · split_ifs at h1 with hhalt
        · exact hsupp c' h1
        · exact absurd rfl h1
      · push Not at h1
        rw [h1, zero_add] at hne
        have ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        split_ifs at hc with hhalt
        · exact absurd rfl hc
        · have ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
          split_ifs at hτ with heq
          · exact ⟨M.nextClCfg w c τ, heq⟩
          · exact absurd rfl hτ

/-- Space-`s` acceptance probability `sup_t acceptProbAt`. -/
@[expose] noncomputable def acceptProbOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) : ℝ :=
  ⨆ t : ℕ, M.acceptProbAt w s hs t

theorem acceptProbOn_nonneg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    0 ≤ M.acceptProbOn w s hs :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr (M.acceptProbAt_le_one w s hs)⟩ 0
    (M.acceptProbAt_nonneg w s hs 0)

theorem acceptProbOn_le_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    M.acceptProbOn w s hs ≤ 1 :=
  ciSup_le (M.acceptProbAt_le_one w s hs)

theorem acceptProbOn_eq_of_le [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂)
    (hrun : M.RunsWithinCells w s₁ hs₁) :
    M.acceptProbOn w s₂ (lt_of_lt_of_le hs₁ h) = M.acceptProbOn w s₁ hs₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h
  unfold acceptProbOn
  congr 1
  funext t
  obtain ⟨hdist, hsupp⟩ := M.ensembleAt_embedClCfg w hs₁ h hrun t
  unfold acceptProbAt
  have himg :
      ∑ c ∈ Finset.univ.filter (fun c : QTMClCfg Q K T w.length s₂ => c.state = M.qAcc),
          (M.ensembleAt w s₂ hs₂ t c).trace.re =
        ∑ c ∈ (Finset.univ.filter (fun c : QTMClCfg Q K T w.length s₁ => c.state = M.qAcc)).image
          (M.embedClCfg h), (M.ensembleAt w s₂ hs₂ t c).trace.re := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro x hx hxnot
      by_cases h0 : M.ensembleAt w s₂ hs₂ t x = 0
      · simp [h0]
      · exfalso
        obtain ⟨c, rfl⟩ := hsupp x h0
        exact hxnot (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  rw [himg, Finset.sum_image (fun a _ b _ hab => M.embedClCfg_injective h hab)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hdist c, trace_embedQMatrix]

/-- Acceptance probability of a space-bounded QTM `M` on input `w`. -/
noncomputable def acceptProb [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) : ℝ := by
  classical
  exact if h : ∃ s : ℕ, ∃ hs : 0 < s, M.RunsWithinCells w s hs then
    M.acceptProbOn w h.choose h.choose_spec.1
  else 0

theorem acceptProb_eq_acceptProbOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) {s : ℕ} (hs : 0 < s) (hrun : M.RunsWithinCells w s hs) :
    M.acceptProb w = M.acceptProbOn w s hs := by
  classical
  have hex : ∃ s' : ℕ, ∃ hs' : 0 < s', M.RunsWithinCells w s' hs' := ⟨s, hs, hrun⟩
  simp only [acceptProb, hex, ↓reduceDIte]
  set s₀ := hex.choose
  have hs₀ : 0 < s₀ := hex.choose_spec.1
  have hrun₀ : M.RunsWithinCells w s₀ hs₀ := hex.choose_spec.2
  have h1 := M.acceptProbOn_eq_of_le w hs₀ (Nat.le_max_left s₀ s) hrun₀
  have h2 := M.acceptProbOn_eq_of_le w hs (Nat.le_max_right s₀ s) hrun
  exact h1.symm.trans h2

/-- Expected running time of a QTM on input `w` in space `s`, defined as
`∑' t, nonHaltProbAt t ∈ ℝ≥0∞`. -/
@[expose] noncomputable def expectedTimeOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (w : List Γ) (s : ℕ) (hs : 0 < s) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w s hs t)

/-- A QTM runs within space `S` if on every input `w`, it stays within `s` work-tape cells for
some `0 < s` satisfying `(s : ℝ) ≤ S n` for all `n ≥ w.length`. -/
@[expose] def RunsWithinSpace [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (S : ℕ → ℝ) : Prop :=
  ∀ w : List Γ, ∃ (s : ℕ) (hs : 0 < s), M.RunsWithinCells w s hs ∧
    ∀ n : ℕ, w.length ≤ n → (s : ℝ) ≤ S n

/-- A QTM runs within expected time `T` if on every input `w` and `n ≥ w.length`, its expected
running time (at any valid space bound) is at most `T n`. -/
@[expose] def RunsWithinTime [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (T_bound : ℕ → ℝ) : Prop :=
  ∀ (w : List Γ) (s : ℕ) (hs : 0 < s), M.RunsWithinCells w s hs →
    ∀ n : ℕ, w.length ≤ n → M.expectedTimeOn w s hs ≤ ENNReal.ofReal (T_bound n)

/-- A QTM recognizes a language `L` with two-sided bounded error `ε < 1 / 2`. -/
@[expose] def RecognizesWithError [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (L : Set (List Γ)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ L, 1 - ε ≤ M.acceptProb w) ∧
    (∀ w ∉ L, M.acceptProb w ≤ ε)

/-- A QTM recognizes a language `L` with negative one-sided bounded error `ε < 1 / 2`
(accepting members with probability `1` and nonmembers with probability at most `ε`). -/
@[expose] def RecognizesWithNegOneSidedError [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : QTM Q Γ K T k) (L : Set (List Γ)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ L, M.acceptProb w = 1) ∧
    (∀ w ∉ L, M.acceptProb w ≤ ε)

theorem RecognizesWithNegOneSidedError.recognizesWithError
    [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    {M : QTM Q Γ K T k} {L : Set (List Γ)} {ε : ℝ}
    (h : M.RecognizesWithNegOneSidedError L ε) : M.RecognizesWithError L ε :=
  ⟨h.1, h.2.1, fun w hw => by rw [h.2.2.1 w hw]; linarith [h.1], h.2.2.2⟩

end QTM

/-- `BQTISP(T, S)` is the class of languages over `Γ` recognized with bounded error by some QTM
running within expected time `T` and space `S`. -/
@[expose] def BQTISP {Γ : Type*} (T_bound S : ℕ → ℝ) : Set (Set (List Γ)) :=
  {L | ∃ (Q K T : Type) (_ : Fintype Q) (_ : Fintype K) (_ : Fintype T)
    (_ : DecidableEq Q) (_ : DecidableEq K) (_ : DecidableEq T) (k : ℕ) (M : QTM Q Γ K T k)
    (ε : ℝ), M.RunsWithinTime T_bound ∧ M.RunsWithinSpace S ∧ M.RecognizesWithError L ε}

/-- `BQTISPClass(𝒯, 𝒮)` is the union of `BQTISP(T, S)` over `T ∈ 𝒯` and `S ∈ 𝒮`. -/
@[expose] def BQTISPClass {Γ : Type*} (𝒯 𝒮 : Set (ℕ → ℝ)) : Set (Set (List Γ)) :=
  {L | ∃ T_bound ∈ 𝒯, ∃ S ∈ 𝒮, L ∈ BQTISP T_bound S}

theorem BQTISP_mono {Γ : Type*} {T₁ T₂ S₁ S₂ : ℕ → ℝ}
    (hT : ∀ n, T₁ n ≤ T₂ n) (hS : ∀ n, S₁ n ≤ S₂ n) :
    (BQTISP T₁ S₁ : Set (Set (List Γ))) ⊆ BQTISP T₂ S₂ := by
  rintro L ⟨Q, K, T, _, _, _, _, _, _, k, M, ε, hMT, hMS, hMR⟩
  refine ⟨Q, K, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, k, M, ε, ?_, ?_, hMR⟩
  · intro w s hs hrun n hn
    exact (hMT w s hs hrun n hn).trans (ENNReal.ofReal_le_ofReal (hT n))
  · intro w
    obtain ⟨s, hs, hrun, hle⟩ := hMS w
    exact ⟨s, hs, hrun, fun n hn => (hle n hn).trans (hS n)⟩

theorem BQTISPClass_mono {Γ : Type*} {𝒯₁ 𝒯₂ 𝒮₁ 𝒮₂ : Set (ℕ → ℝ)}
    (h𝒯 : 𝒯₁ ⊆ 𝒯₂) (h𝒮 : 𝒮₁ ⊆ 𝒮₂) :
    (BQTISPClass 𝒯₁ 𝒮₁ : Set (Set (List Γ))) ⊆ BQTISPClass 𝒯₂ 𝒮₂ := by
  rintro L ⟨T_bound, hT, S, hS, hL⟩
  exact ⟨T_bound, h𝒯 hT, S, h𝒮 hS, hL⟩

end CslibFrontier.Computability
