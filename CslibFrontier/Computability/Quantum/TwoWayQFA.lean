module

public import CslibFrontier.Computability.Quantum.QuantumTuringMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-Way Quantum Finite Automata (2QCFA)

This module formalizes two-way finite automata with quantum and classical states
 with algebraic transition amplitudes as the work-tape-free specialization
of quantum Turing machines, together with their exact embedding into space-`1` QTMs.

## Main definitions

* `CslibFrontier.Computability.TwoWayQFA`: a 2QCFA with algebraic selective quantum operations.
* `CslibFrontier.Computability.TwoWayQFA.acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.expectedTime`:
  acceptance probability and expected running time of a 2QCFA.
* `CslibFrontier.Computability.TwoWayQFA.toQTM`: canonical embedding into a space-`1` QTM.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.stepOp_add`,
  `CslibFrontier.Computability.TwoWayQFA.stepOp_smul`:
  linearity of single-step ensemble evolution.
* `CslibFrontier.Computability.TwoWayQFA.toQTM_acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.toQTM_expectedTimeOn_eq`: exact preservation of acceptance
  probability and expected runtime under `toQTM`.
* `CslibFrontier.Computability.TwoWayQFA.mem_BQTISP`: every language recognized with bounded error
  by
  a 2QCFA in expected time `T` lies in `BQTISP T S` for every space bound `S ≥ 1`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

/-- A two-way finite automaton with quantum and classical states
with algebraic transition amplitudes: the constant-space (no work-tape) specialization of a QTM.
-/
structure TwoWayQFA (Q Γ T : Type*) [Fintype T] [DecidableEq T] (k : ℕ) : Type _ where
  /-- Positivity of the finite quantum register size `k`. -/
  hk : 0 < k
  /-- Quantum transition function `δ_Q` acting on the `k`-qubit register. -/
  deltaQ : Q → TapeSym Γ → SelectiveQuantumOp k T
  /-- Classical transition function `δ_C` producing `(q', d_I)`. -/
  deltaC : Q → TapeSym Γ → T → Q × HeadDir
  /-- Initial classical state `q_0`. -/
  q0 : Q
  /-- Initial measurement register value `τ_0`. -/
  tau0 : T
  /-- Accepting state `q_acc`. -/
  qAcc : Q
  /-- Rejecting state `q_rej`. -/
  qRej : Q
  /-- Accept and reject states are distinct. -/
  hAccNeRej : qAcc ≠ qRej

/-- Classical configuration `(q, pos)` of a 2QCFA on an input of length `n`. -/
abbrev TwoWayQFACfg (Q : Type*) (n : ℕ) : Type _ := Q × Fin (n + 2)

/-- Classical-quantum density-matrix ensemble of a 2QCFA on an input of length `n`. -/
abbrev TwoWayQFAEnsemble (Q : Type*) (k n : ℕ) : Type _ :=
  TwoWayQFACfg Q n → Matrix (QubitBasis k) (QubitBasis k) ℂ

namespace TwoWayQFA

variable {Q Γ T : Type*} [Fintype T] [DecidableEq T] {k : ℕ}

/-- Initial classical configuration `(q_0, 0)`. -/
@[expose] def initCfg (M : TwoWayQFA Q Γ T k) (n : ℕ) : TwoWayQFACfg Q n :=
  (M.q0, ⟨0, by omega⟩)

/-- Next classical configuration after outcome `τ`. -/
@[expose] def nextCfg (M : TwoWayQFA Q Γ T k) (w : List Γ) (c : TwoWayQFACfg Q w.length) (τ : T) :
    TwoWayQFACfg Q w.length :=
  let res := M.deltaC c.1 (inputTapeAt w c.2) τ
  (res.1, res.2.moveFinClamp c.2)

/-- Initial ensemble with pure zero quantum state at `(q_0, 0)`. -/
@[expose] def initEnsemble [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (n : ℕ) :
    TwoWayQFAEnsemble Q k n :=
  fun c => if c = M.initCfg n then zeroDensity k else 0

/-- Linear single-step ensemble evolution operator of a 2QCFA. Halting states are absorbing. -/
@[expose] def stepOp [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (E : TwoWayQFAEnsemble Q k w.length) : TwoWayQFAEnsemble Q k w.length :=
  fun c' =>
    (if c'.1 = M.qAcc ∨ c'.1 = M.qRej then E c' else 0) +
    ∑ c : TwoWayQFACfg Q w.length,
      if c.1 = M.qAcc ∨ c.1 = M.qRej then 0
      else
        let op := M.deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T,
          if M.nextCfg w c τ = c' then
            ∑ j : Fin op.numKraus, op.kraus τ j * E c * (op.kraus τ j)ᴴ
          else 0

theorem stepOp_add [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (E₁ E₂ : TwoWayQFAEnsemble Q k w.length) :
    M.stepOp w (E₁ + E₂) = M.stepOp w E₁ + M.stepOp w E₂ := by
  funext c'
  simp only [stepOp, Pi.add_apply]
  have h1 : (if c'.1 = M.qAcc ∨ c'.1 = M.qRej then E₁ c' + E₂ c' else 0) =
      (if c'.1 = M.qAcc ∨ c'.1 = M.qRej then E₁ c' else 0) +
      (if c'.1 = M.qAcc ∨ c'.1 = M.qRej then E₂ c' else 0) := by
    split_ifs <;> simp
  rw [h1]
  have h2 : ∀ c : TwoWayQFACfg Q w.length,
      (if c.1 = M.qAcc ∨ c.1 = M.qRej then 0 else
        ∑ τ : T, if M.nextCfg w c τ = c' then
          ∑ j : Fin (M.deltaQ c.1 (inputTapeAt w c.2)).numKraus,
            (M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j * (E₁ c + E₂ c) *
              ((M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ else 0) =
      (if c.1 = M.qAcc ∨ c.1 = M.qRej then 0 else
        ∑ τ : T, if M.nextCfg w c τ = c' then
          ∑ j : Fin (M.deltaQ c.1 (inputTapeAt w c.2)).numKraus,
            (M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j * E₁ c *
              ((M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ else 0) +
      (if c.1 = M.qAcc ∨ c.1 = M.qRej then 0 else
        ∑ τ : T, if M.nextCfg w c τ = c' then
          ∑ j : Fin (M.deltaQ c.1 (inputTapeAt w c.2)).numKraus,
            (M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j * E₂ c *
              ((M.deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ else 0) := by
    intro c
    split_ifs
    · simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_add, Matrix.add_mul]
      · simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib]
  abel

theorem stepOp_smul [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) (a : ℂ)
    (E : TwoWayQFAEnsemble Q k w.length) :
    M.stepOp w (a • E) = a • M.stepOp w E := by
  funext c'
  simp only [stepOp, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
      · simp

/-- Density-matrix ensemble after `t` steps of a 2QCFA on input `w`. -/
@[expose] def ensembleAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    ℕ → TwoWayQFAEnsemble Q k w.length
  | 0 => M.initEnsemble w.length
  | t + 1 => M.stepOp w (M.ensembleAt w t)

theorem ensembleAt_posSemidef [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    (t : ℕ) (c : TwoWayQFACfg Q w.length) : (M.ensembleAt w t c).PosSemidef := by
  induction t generalizing c with
  | zero =>
    unfold ensembleAt initEnsemble
    split_ifs
    · exact zeroDensity_posSemidef k
    · exact Matrix.PosSemidef.zero
  | succ t ih =>
    unfold ensembleAt stepOp
    have hpair : ∀ (A B : Matrix (QubitBasis k) (QubitBasis k) ℂ),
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

/-- Acceptance probability at step `t`. -/
@[expose] noncomputable def acceptProbAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q w.length => c.1 = M.qAcc),
    (M.ensembleAt w t c).trace.re

/-- Rejection probability at step `t`. -/
@[expose] noncomputable def rejectProbAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q w.length => c.1 = M.qRej),
    (M.ensembleAt w t c).trace.re

/-- Non-halting probability at step `t`. -/
@[expose] noncomputable def nonHaltProbAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) : ℝ :=
  ∑ c ∈ Finset.univ.filter
      (fun c : TwoWayQFACfg Q w.length => c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej),
    (M.ensembleAt w t c).trace.re

/-- Acceptance probability of a 2QCFA on input `w`. -/
@[expose] noncomputable def acceptProb [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) : ℝ :=
  ⨆ t : ℕ, M.acceptProbAt w t

/-- Rejection probability of a 2QCFA on input `w`. -/
@[expose] noncomputable def rejectProb [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) : ℝ :=
  ⨆ t : ℕ, M.rejectProbAt w t

/-- Expected running time of a 2QCFA on input `w`. -/
@[expose] noncomputable def expectedTime [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w t)

/-- Embed a 2QCFA into a constant-space (`s = 1`) QTM by ignoring both work tapes. -/
@[expose] def toQTM (M : TwoWayQFA Q Γ T k) : QTM Q Γ Unit T k where
  hk := M.hk
  blank := ()
  deltaQ q σ _ := (M.deltaQ q σ).embedQubits (Nat.le_succ k)
  deltaC q σ _ τ :=
    let res := M.deltaC q σ τ
    (res.1, (), res.2, .stay, .stay)
  q0 := M.q0
  tau0 := M.tau0
  qAcc := M.qAcc
  qRej := M.qRej
  hAccNeRej := M.hAccNeRej

theorem toQTM_runsWithinCells [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.toQTM.RunsWithinCells w 1 one_pos := by
  intro t c _ _ _ τ
  simp [toQTM]

private theorem liftWorkOp_zero_embedQubits (A : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k) A) =
      Matrix.of fun (rt' rt : QubitBasis k × QubitBasis 1) =>
        if rt'.2 = rt.2 then A rt'.1 rt.1 else 0 := by
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [liftWorkOp, liftQubitMatrix, Matrix.of_apply]
  have h1 : ∀ i : Fin 1, i ≠ 0 → t' i = t i := fun i hi => absurd (Fin.eq_zero i) hi
  have h2 : (∀ i : Fin (k + 1), k ≤ i.val →
      Fin.snoc (α := fun _ => Bool) r' (t' 0) i =
        Fin.snoc (α := fun _ => Bool) r (t 0) i) ↔ t' = t := by
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      have hl := h (Fin.last k) (le_refl k)
      simpa [Fin.snoc_last] using hl
    · intro h i hi
      have hlast : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hlast
      simp [Fin.snoc_last, h]
  have h3 : (fun i : Fin k => Fin.snoc (α :=
    fun _ => Bool) r' (t' 0) (Fin.castLE (Nat.le_succ k) i)) =
      r' := by
    funext i; exact Fin.snoc_castSucc (α := fun _ => Bool) (t' 0) r' i
  have h4 : (fun i : Fin k => Fin.snoc (α :=
    fun _ => Bool) r (t 0) (Fin.castLE (Nat.le_succ k) i)) =
      r := by
    funext i; exact Fin.snoc_castSucc (α := fun _ => Bool) (t 0) r i
  simp [eq_true h1, h2, h3, h4]

private def padWorkZero (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    Matrix (QubitBasis k × QubitBasis 1) (QubitBasis k × QubitBasis 1) ℂ :=
  Matrix.of fun rt' rt =>
    if rt'.2 = (fun _ => false) ∧ rt.2 = (fun _ => false) then ρ rt'.1 rt.1 else 0

private theorem padWorkZero_add (A B : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    padWorkZero (A + B) = padWorkZero A + padWorkZero B := by
  ext a b; simp only [padWorkZero, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem padWorkZero_sum {α : Type*} (S : Finset α)
    (f : α → Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    padWorkZero (∑ a ∈ S, f a) = ∑ a ∈ S, padWorkZero (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext a b; simp [padWorkZero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, padWorkZero_add, ih]

private theorem trace_padWorkZero (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (padWorkZero ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, padWorkZero, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro t _ ht; simp [ht]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem liftWorkOp_zero_conj_padWorkZero
    (A ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k) A) * padWorkZero ρ *
      (liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k) A))ᴴ =
      padWorkZero (A * ρ * Aᴴ) := by
  rw [liftWorkOp_zero_embedQubits]
  ext ⟨r', t'⟩ ⟨r, t⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, padWorkZero, Matrix.of_apply]
  by_cases ht' : t' = fun _ => false
  · by_cases ht : t = fun _ => false
    · subst ht' ht
      simp only [and_self, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [↓reduceIte]
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        have hzero : ∑ x : QubitBasis k × QubitBasis 1,
            (if (fun _ : Fin 1 => false) = x.2 then A r' x.1 else 0) *
            (if x.2 = (fun _ => false) ∧ s = (fun _ => false) then ρ x.1 y else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hs]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ht, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : star (if t = y.2 then A r y.1 else 0) = 0 ∨
          ∑ x : QubitBasis k × QubitBasis 1,
            (if t' = x.2 then A r' x.1 else 0) *
            (if x.2 = (fun _ => false) ∧ y.2 = (fun _ => false) then ρ x.1 y.1 else 0) = 0 := by
        by_cases hy : y.2 = fun _ => false
        · left; have hty : t ≠ y.2 := fun h => ht (h.trans hy); simp [hty]
        · right; refine Finset.sum_eq_zero fun x _ => ?_; simp [hy]
      rcases hne with h1 | h2
      · rw [h1, mul_zero]
      · rw [h2, zero_mul]
  · simp only [ht', false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hzero : ∑ x : QubitBasis k × QubitBasis 1,
        (if t' = x.2 then A r' x.1 else 0) *
        (if x.2 = (fun _ => false) ∧ y.2 = (fun _ => false) then ρ x.1 y.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x.2 = fun _ => false
      · have hne : t' ≠ x.2 := fun h => ht' (h.trans hx)
        simp [hne]
      · simp [hx]
    rw [hzero, zero_mul]

private def mkQTMClCfg {n : ℕ} (c : TwoWayQFACfg Q n) (τ : T) : QTMClCfg Q Unit T n 1 :=
  ⟨c.1, c.2, fun _ => (), 0, 0, τ⟩

omit [Fintype T] [DecidableEq T] in
private theorem mkQTMClCfg_surj {n : ℕ} (x : QTMClCfg Q Unit T n 1) :
    mkQTMClCfg (x.state, x.inPos) x.meas = x := by
  apply QTMClCfg.ext
  · rfl
  · rfl
  · funext i; exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · rfl

private theorem toQTM_sum_meas_ensembleAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) (c : TwoWayQFACfg Q w.length) :
    ∑ τ : T, M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ) =
      padWorkZero (M.ensembleAt w t c) := by
  induction t generalizing c with
  | zero =>
    unfold QTM.ensembleAt QTM.initEnsemble ensembleAt initEnsemble
    by_cases hc : c = M.initCfg w.length
    · subst hc
      rw [Finset.sum_eq_single M.tau0]
      · have hinit : mkQTMClCfg (M.initCfg w.length) M.tau0 =
            M.toQTM.initCfg w.length 1 one_pos := by
          rfl
        rw [hinit]
        simp only [↓reduceIte]
        ext ⟨r', t'⟩ ⟨r, t⟩
        simp only [padWorkZero, zeroDensity, Matrix.of_apply, Prod.mk.injEq]
        split_ifs <;> simp_all
      · intro τ _ hτ
        have hne : mkQTMClCfg (M.initCfg w.length) τ ≠
            M.toQTM.initCfg w.length 1 one_pos := fun h => hτ (congrArg QTMClCfg.meas h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ τ : T, mkQTMClCfg c τ ≠ M.toQTM.initCfg w.length 1 one_pos := by
        intro τ heq
        apply hc
        exact Prod.ext (congrArg QTMClCfg.state heq) (congrArg QTMClCfg.inPos heq)
      ext a b; simp [hc, hzero, padWorkZero]
  | succ t ih =>
    rw [QTM.ensembleAt, ensembleAt]
    dsimp only [QTM.stepEnsemble, stepOp]
    rw [Finset.sum_add_distrib, padWorkZero_add]
    congr 1
    · by_cases hh : c.1 = M.qAcc ∨ c.1 = M.qRej
      · have hh' : ∀ τ : T, (mkQTMClCfg c τ).state = M.toQTM.qAcc ∨
            (mkQTMClCfg c τ).state = M.toQTM.qRej := fun _ => hh
        simp only [hh, hh', ↓reduceIte]
        exact ih c
      · have hh' : ∀ τ : T, ¬ ((mkQTMClCfg c τ).state = M.toQTM.qAcc ∨
            (mkQTMClCfg c τ).state = M.toQTM.qRej) := fun _ => hh
        simp only [hh, hh', ↓reduceIte, Finset.sum_const_zero]
        ext a b; simp [padWorkZero]
    · rw [Finset.sum_comm]
      have hreidx : ∀ f : QTMClCfg Q Unit T w.length 1 →
          Matrix (QubitBasis k × QubitBasis 1) (QubitBasis k × QubitBasis 1) ℂ,
          ∑ x : QTMClCfg Q Unit T w.length 1, f x =
            ∑ d : TwoWayQFACfg Q w.length, ∑ σ : T, f (mkQTMClCfg d σ) := by
        intro f
        let e : TwoWayQFACfg Q w.length × T ≃ QTMClCfg Q Unit T w.length 1 :=
          { toFun := fun p => mkQTMClCfg p.1 p.2
            invFun := fun x => ((x.state, x.inPos), x.meas)
            left_inv := fun p => by cases p; rfl
            right_inv := mkQTMClCfg_surj }
        exact (Fintype.sum_equiv e (fun p => f (mkQTMClCfg p.1 p.2)) f
          fun _ => rfl).symm.trans (Fintype.sum_prod_type _)
      rw [hreidx, padWorkZero_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hhalt : d.1 = M.qAcc ∨ d.1 = M.qRej
      · have hhalt' : ∀ σ : T, (mkQTMClCfg d σ).state = M.toQTM.qAcc ∨
            (mkQTMClCfg d σ).state = M.toQTM.qRej := fun _ => hhalt
        simp only [hhalt, hhalt', ↓reduceIte, Finset.sum_const_zero]
        ext a b; simp [padWorkZero]
      · have hhalt' : ∀ σ : T, ¬ ((mkQTMClCfg d σ).state = M.toQTM.qAcc ∨
            (mkQTMClCfg d σ).state = M.toQTM.qRej) := fun _ => hhalt
        simp only [hhalt, hhalt', ↓reduceIte]
        have hnext : ∀ σ τ : T,
            M.toQTM.nextClCfg w (mkQTMClCfg d σ) τ =
              mkQTMClCfg (M.nextCfg w d τ) τ := by
          intro σ τ
          rfl
        simp_rw [hnext]
        have hswap1 : ∀ σ : T,
            (∑ τ' : T, ∑ τ : T,
              if mkQTMClCfg (M.nextCfg w d τ) τ = mkQTMClCfg c τ' then
                ∑ j : Fin (M.toQTM.deltaQ (mkQTMClCfg d σ).state
                    (inputTapeAt w (mkQTMClCfg d σ).inPos)
                    ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).numKraus,
                  liftWorkOp (mkQTMClCfg d σ).qPos
                    ((M.toQTM.deltaQ (mkQTMClCfg d σ).state (inputTapeAt w (mkQTMClCfg d σ).inPos)
                      ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).kraus τ j) *
                  M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg d σ) *
                  (liftWorkOp (mkQTMClCfg d σ).qPos
                    ((M.toQTM.deltaQ (mkQTMClCfg d σ).state (inputTapeAt w (mkQTMClCfg d σ).inPos)
                      ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).kraus τ j))ᴴ
              else 0) =
            ∑ τ : T, ∑ τ' : T,
              if mkQTMClCfg (M.nextCfg w d τ) τ = mkQTMClCfg c τ' then
                ∑ j : Fin (M.toQTM.deltaQ (mkQTMClCfg d σ).state
                    (inputTapeAt w (mkQTMClCfg d σ).inPos)
                    ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).numKraus,
                  liftWorkOp (mkQTMClCfg d σ).qPos
                    ((M.toQTM.deltaQ (mkQTMClCfg d σ).state (inputTapeAt w (mkQTMClCfg d σ).inPos)
                      ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).kraus τ j) *
                  M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg d σ) *
                  (liftWorkOp (mkQTMClCfg d σ).qPos
                    ((M.toQTM.deltaQ (mkQTMClCfg d σ).state (inputTapeAt w (mkQTMClCfg d σ).inPos)
                      ((mkQTMClCfg d σ).workTape (mkQTMClCfg d σ).workPos)).kraus τ j))ᴴ
              else 0 := fun _ => Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm, padWorkZero_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        have hmk : ∀ τ' : T,
            (mkQTMClCfg (M.nextCfg w d τ) τ = mkQTMClCfg c τ') ↔
              (M.nextCfg w d τ = c ∧ τ = τ') := by
          intro τ'
          constructor
          · intro h
            exact ⟨Prod.ext (congrArg QTMClCfg.state h) (congrArg QTMClCfg.inPos h),
              congrArg QTMClCfg.meas h⟩
          · rintro ⟨h1, h2⟩; rw [h1, h2]
        simp_rw [hmk]
        by_cases hnc : M.nextCfg w d τ = c
        · simp only [hnc, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single τ]
          · simp only [↓reduceIte]
            change ∑ x : T, ∑ j : Fin (M.deltaQ d.1 (inputTapeAt w d.2)).numKraus,
              liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)) *
              M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg d x) *
              (liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)))ᴴ = _
            rw [Finset.sum_comm, padWorkZero_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlin : ∑ σ : T,
                liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                  ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)) *
                M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg d σ) *
                (liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                  ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)))ᴴ =
                liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                  ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)) *
                (∑ σ : T, M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg d σ)) *
                (liftWorkOp (0 : Fin 1) (liftQubitMatrix (Nat.le_succ k)
                  ((M.deltaQ d.1 (inputTapeAt w d.2)).kraus τ j)))ᴴ := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
            rw [hlin, ih d, liftWorkOp_zero_conj_padWorkZero]
          · intro τ' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hnc, false_and, ↓reduceIte, Finset.sum_const_zero]
          ext a b; simp [padWorkZero]

theorem toQTM_acceptProbAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) :
    M.toQTM.acceptProbAt w 1 one_pos t = M.acceptProbAt w t := by
  unfold QTM.acceptProbAt acceptProbAt
  have hq : M.toQTM.qAcc = M.qAcc := rfl
  rw [hq]
  let e : TwoWayQFACfg Q w.length × T ≃ QTMClCfg Q Unit T w.length 1 :=
    { toFun := fun p => mkQTMClCfg p.1 p.2
      invFun := fun x => ((x.state, x.inPos), x.meas)
      left_inv := fun p => by cases p; rfl
      right_inv := mkQTMClCfg_surj }
  have hsum : ∑ c ∈ Finset.univ.filter (fun c : QTMClCfg Q Unit T w.length 1 => c.state = M.qAcc),
      (M.toQTM.ensembleAt w 1 one_pos t c).trace.re =
      ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q w.length => c.1 = M.qAcc),
      ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hpull : ∀ a : TwoWayQFACfg Q w.length,
        (if a.1 = M.qAcc then
          ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg a τ)).trace.re else 0) =
        ∑ τ : T, if a.1 = M.qAcc then
          (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg a τ)).trace.re else 0 := by
      intro a; split_ifs <;> simp
    simp_rw [hpull]
    exact (Fintype.sum_equiv e
      (fun p => if p.1.1 = M.qAcc then
        (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg p.1 p.2)).trace.re else 0)
      (fun x => if x.state = M.qAcc then (M.toQTM.ensembleAt w 1 one_pos t x).trace.re else 0)
      fun _ => rfl).symm.trans (Fintype.sum_prod_type _)
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hre : ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re =
      (∑ τ : T, M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
  rw [hre, M.toQTM_sum_meas_ensembleAt w t c, trace_padWorkZero]

theorem toQTM_nonHaltProbAt [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k)
    (w : List Γ) (t : ℕ) :
    M.toQTM.nonHaltProbAt w 1 one_pos t = M.nonHaltProbAt w t := by
  unfold QTM.nonHaltProbAt nonHaltProbAt
  have hq : M.toQTM.qAcc = M.qAcc ∧ M.toQTM.qRej = M.qRej := ⟨rfl, rfl⟩
  rw [hq.1, hq.2]
  let e : TwoWayQFACfg Q w.length × T ≃ QTMClCfg Q Unit T w.length 1 :=
    { toFun := fun p => mkQTMClCfg p.1 p.2
      invFun := fun x => ((x.state, x.inPos), x.meas)
      left_inv := fun p => by cases p; rfl
      right_inv := mkQTMClCfg_surj }
  have hsum : ∑ c ∈ Finset.univ.filter
        (fun c : QTMClCfg Q Unit T w.length 1 => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej),
      (M.toQTM.ensembleAt w 1 one_pos t c).trace.re =
      ∑ c ∈ Finset.univ.filter
        (fun c : TwoWayQFACfg Q w.length => c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej),
      ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hpull : ∀ a : TwoWayQFACfg Q w.length,
        (if a.1 ≠ M.qAcc ∧ a.1 ≠ M.qRej then
          ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg a τ)).trace.re else 0) =
        ∑ τ : T, if a.1 ≠ M.qAcc ∧ a.1 ≠ M.qRej then
          (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg a τ)).trace.re else 0 := by
      intro a; split_ifs <;> simp
    simp_rw [hpull]
    exact (Fintype.sum_equiv e
      (fun p => if p.1.1 ≠ M.qAcc ∧ p.1.1 ≠ M.qRej then
        (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg p.1 p.2)).trace.re else 0)
      (fun x => if x.state ≠ M.qAcc ∧ x.state ≠ M.qRej then
        (M.toQTM.ensembleAt w 1 one_pos t x).trace.re else 0)
      fun _ => rfl).symm.trans (Fintype.sum_prod_type _)
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hre : ∑ τ : T, (M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re =
      (∑ τ : T, M.toQTM.ensembleAt w 1 one_pos t (mkQTMClCfg c τ)).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
  rw [hre, M.toQTM_sum_meas_ensembleAt w t c, trace_padWorkZero]

theorem toQTM_acceptProb [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.toQTM.acceptProb w = M.acceptProb w := by
  rw [M.toQTM.acceptProb_eq_acceptProbOn w one_pos (M.toQTM_runsWithinCells w)]
  unfold QTM.acceptProbOn acceptProb
  congr 1; funext t
  exact M.toQTM_acceptProbAt w t

theorem toQTM_expectedTimeOn [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    M.toQTM.expectedTimeOn w 1 one_pos = M.expectedTime w := by
  unfold QTM.expectedTimeOn expectedTime
  congr 1; funext t
  rw [M.toQTM_nonHaltProbAt w t]

theorem toQTM_expectedTimeOn_eq [Fintype Q] [DecidableEq Q] (M : TwoWayQFA Q Γ T k) (w : List Γ)
    {s : ℕ} (hs : 0 < s) :
    M.toQTM.expectedTimeOn w s hs = M.expectedTime w := by
  rw [← M.toQTM_expectedTimeOn w]
  unfold QTM.expectedTimeOn
  congr 1; funext t; apply congrArg ENNReal.ofReal
  have hrun := M.toQTM_runsWithinCells w
  obtain ⟨hdist, hsupp⟩ := M.toQTM.ensembleAt_embedClCfg w one_pos hs hrun t
  unfold QTM.nonHaltProbAt
  have hq : M.toQTM.qAcc = M.qAcc ∧ M.toQTM.qRej = M.qRej := ⟨rfl, rfl⟩
  rw [hq.1, hq.2]
  have himg :
      ∑ c ∈ Finset.univ.filter
          (fun c : QTMClCfg Q Unit T w.length s => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej),
          (M.toQTM.ensembleAt w s hs t c).trace.re =
        ∑ c ∈ (Finset.univ.filter
          (fun c : QTMClCfg Q Unit T w.length 1 => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej)).image
          (M.toQTM.embedClCfg hs), (M.toQTM.ensembleAt w s hs t c).trace.re := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro x hx hxnot
      by_cases h0 : M.toQTM.ensembleAt w s hs t x = 0
      · simp [h0]
      · exfalso
        obtain ⟨c, rfl⟩ := hsupp x h0
        exact hxnot (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  rw [himg, Finset.sum_image (fun a _ b _ hab => M.toQTM.embedClCfg_injective hs hab)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hdist c, QTM.trace_embedQMatrix]

/-- Every language recognized with bounded error by a 2QCFA in expected time `T_bound` belongs to
`BQTISP T_bound S` for every space bound `S ≥ 1`. -/
theorem mem_BQTISP {Q Γ T : Type} [Fintype Q] [Fintype T] [DecidableEq Q] [DecidableEq T]
    {k : ℕ} (M : TwoWayQFA Q Γ T k) {L : Set (List Γ)} {T_bound S : ℕ → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hacc : ∀ w ∈ L, 1 - ε ≤ M.acceptProb w) (hrej : ∀ w ∉ L, M.acceptProb w ≤ ε)
    (htime : ∀ (w : List Γ) (n : ℕ), w.length ≤ n → M.expectedTime w ≤ ENNReal.ofReal (T_bound n))
    (hspace : ∀ n : ℕ, 1 ≤ S n) :
    L ∈ BQTISP T_bound S := by
  refine ⟨Q, Unit, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, k, M.toQTM, ε, ?_, ?_, ?_⟩
  · intro w s hs _ n hn
    rw [M.toQTM_expectedTimeOn_eq w hs]
    exact htime w n hn
  · intro w
    exact ⟨1, one_pos, M.toQTM_runsWithinCells w, fun n _ => by simpa using hspace n⟩
  · refine ⟨hε0, hε, ?_, ?_⟩
    · intro w hw; rw [M.toQTM_acceptProb w]; exact hacc w hw
    · intro w hw; rw [M.toQTM_acceptProb w]; exact hrej w hw

end TwoWayQFA

end CslibFrontier.Computability
