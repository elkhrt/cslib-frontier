module

public import CslibFrontier.Computability.Quantum.TwoWayQFACombinators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Virtual-Tape Simulation and Sequential Sweeps for 2QCFAs

This module formalizes deterministic virtual-tape translation and sequential virtual-tape sweeps
for two-way quantum finite automata (`CslibFrontier.Computability.TwoWayQFA`). A 2QCFA `M_sub` over
alphabet `Γ'` can be simulated on one or more virtual tapes extracted from an actual input
`w : List Γ` by a finite-state deterministic controller, with exact preservation of acceptance
probabilities (product over swept virtual tapes) and linear runtime overhead.

## Main definitions

* `CslibFrontier.Computability.TapeController`: a deterministic finite-state two-way tape controller
  that moves the input head and outputs a value of type `R`.
* `CslibFrontier.Computability.VirtualSweepTranslator`: a finite-state virtual-tape translator
  specifying `initCtrl`, `stepCtrl`, and `nextCtrl` controllers for sweeping a sequence of virtual
  tapes.
* `CslibFrontier.Computability.VirtualSweepSpec`: correctness specification on an input `w` for a
  family of `N` virtual words `v : Fin N → List Γ'` with step bound `B`.
* `CslibFrontier.Computability.TwoWayQFA.sweepVirtual`: the 2QCFA sweeping `M_sub` across the
  virtual
  tapes specified by a `VirtualSweepTranslator`.
* `CslibFrontier.Computability.TwoWayQFA.virtualSim`: single-virtual-tape specialization of
  `sweepVirtual`.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.sweepVirtual_acceptProb`: exact acceptance probability
  `∏ r : Fin N, M_sub.acceptProb (v r)`.
* `CslibFrontier.Computability.TwoWayQFA.sweepVirtual_expectedTime_le`: expected running-time upper
  bound linear in `B` and `∑ r, M_sub.expectedTime (v r)`.
* `CslibFrontier.Computability.TwoWayQFA.virtualSim_acceptProb`,
  `CslibFrontier.Computability.TwoWayQFA.virtualSim_expectedTime_le`: single-virtual-tape
  corollaries.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

/-! ### Deterministic two-way tape controllers -/

/-- A deterministic finite-state two-way tape controller over alphabet `Γ` producing a result
in `R`. At each step, `delta q σ` either continues in `Sum.inl (q', d)` or finishes in
`Sum.inr res` (leaving the head at its current position). -/
structure TapeController (Q_c Γ R : Type*) : Type _ where
  /-- Deterministic transition function. -/
  delta : Q_c → TapeSym Γ → Q_c × HeadDir ⊕ R
  /-- Start state. -/
  qStart : Q_c

namespace TapeController

variable {Q_c Γ R : Type*}

/-- Single-step evolution of a `TapeController` (`Sum.inr` is absorbing). -/
@[expose] def stepState (C : TapeController Q_c Γ R) (w : List Γ) :
    (Q_c × Fin (w.length + 2)) ⊕ (R × Fin (w.length + 2)) →
    (Q_c × Fin (w.length + 2)) ⊕ (R × Fin (w.length + 2))
  | .inl (q, pos) =>
    match C.delta q (inputTapeAt w pos) with
    | .inl (q', d) => .inl (q', d.moveFinClamp pos)
    | .inr r => .inr (r, pos)
  | .inr rp => .inr rp

/-- State of `C` on input `w` starting from `pos` after `t` steps. -/
@[expose] def stateAt (C : TapeController Q_c Γ R) (w : List Γ) (pos : Fin (w.length + 2)) :
    ℕ → (Q_c × Fin (w.length + 2)) ⊕ (R × Fin (w.length + 2))
  | 0 => .inl (C.qStart, pos)
  | t + 1 => C.stepState w (C.stateAt w pos t)

/-- `C` starting at `pos` on `w` finishes in exactly `t` steps (`t ≥ 1`) with result `res` at
head position `pos'`. -/
@[expose] def Finishes (C : TapeController Q_c Γ R) (w : List Γ) (pos : Fin (w.length + 2))
    (t : ℕ) (res : R) (pos' : Fin (w.length + 2)) : Prop :=
  1 ≤ t ∧ (∀ s < t, (C.stateAt w pos s).isLeft) ∧ C.stateAt w pos t = .inr (res, pos')

theorem finishes_unique {C : TapeController Q_c Γ R} {w : List Γ} {pos : Fin (w.length + 2)}
    {t₁ t₂ : ℕ} {r₁ r₂ : R} {p₁ p₂ : Fin (w.length + 2)}
    (h₁ : C.Finishes w pos t₁ r₁ p₁) (h₂ : C.Finishes w pos t₂ r₂ p₂) :
    t₁ = t₂ ∧ r₁ = r₂ ∧ p₁ = p₂ := by
  have ht : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have := h₂.2.1 t₁ hlt; rw [h₁.2.2] at this; simp at this
    · exact heq
    · have := h₁.2.1 t₂ hgt; rw [h₂.2.2] at this; simp at this
  subst ht
  have heq := h₁.2.2.symm.trans h₂.2.2
  cases heq
  exact ⟨rfl, rfl, rfl⟩

end TapeController

/-! ### Virtual-tape sweep translators and specifications -/

/-- A finite-state deterministic translator for sweeping a 2QCFA over a sequence of virtual
tapes extracted from an input over `Γ`. -/
structure VirtualSweepTranslator (Q_mem Q_c Γ Γ' : Type*) : Type _ where
  /-- Initial controller moving from `0` to the start of the first virtual tape (or `none` if
  there are zero virtual tapes). -/
  initCtrl : TapeController Q_c Γ (Option (Q_mem × TapeSym Γ'))
  /-- Step controller moving from a virtual cell `(m, pos)` in direction `d` to the next virtual
  cell `(m', pos')` and reporting the new virtual symbol `σ'`. -/
  stepCtrl : Q_mem → HeadDir → TapeController Q_c Γ (Q_mem × TapeSym Γ')
  /-- Advance controller moving after virtual-tape acceptance from `(m, pos)` to the start of the
  next virtual tape (or `none` if all virtual tapes have been checked). -/
  nextCtrl : Q_mem → TapeController Q_c Γ (Option (Q_mem × TapeSym Γ'))

/-- Correctness specification of a `VirtualSweepTranslator` on input `w : List Γ` for `N` virtual
words `v : Fin N → List Γ'` with per-controller step bound `B > 0`. -/
structure VirtualSweepSpec {Q_mem Q_c Γ Γ' : Type*}
    (V : VirtualSweepTranslator Q_mem Q_c Γ Γ') (w : List Γ) {N : ℕ}
    (v : Fin N → List Γ') (B : ℕ) : Type _ where
  /-- Positive step bound per controller call. -/
  hB : 0 < B
  /-- Injective anchor mapping each virtual cell `(r, j)` to a classical memory tag and real head
  position. -/
  anchor : (r : Fin N) → Fin ((v r).length + 2) → Q_mem × Fin (w.length + 2)
  /-- Anchors for distinct virtual positions within each round `r` are distinct. -/
  anchor_inj : ∀ r : Fin N, Function.Injective (anchor r)
  /-- `initCtrl` either finishes with `none` (when `N = 0`) or starts round `0` at `anchor 0 0`. -/
  init_spec :
    match N with
    | 0 => (∃ t ≤ B, V.initCtrl.Finishes w ⟨0, by omega⟩ t none ⟨0, by omega⟩) ∨
        ∃ pos', ∃ t ≤ B, V.initCtrl.Finishes w ⟨0, by omega⟩ t none pos'
    | _ + 1 =>
      ∃ t ≤ B,
        V.initCtrl.Finishes w ⟨0, by omega⟩ t
          (some ((anchor ⟨0, by omega⟩ ⟨0, by omega⟩).1, .leftEnd))
          (anchor ⟨0, by omega⟩ ⟨0, by omega⟩).2
  /-- `stepCtrl` faithfully implements single virtual head movements on every round `r`. -/
  step_spec : ∀ (r : Fin N) (j : Fin ((v r).length + 2)) (d : HeadDir),
    ∃ t ≤ B,
      (V.stepCtrl (anchor r j).1 d).Finishes w (anchor r j).2 t
        ((anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (anchor r (d.moveFinClamp j)).2
  /-- `nextCtrl` advances from any virtual cell of round `r` to the start of round `r + 1`, or
  finishes with `none` after the final round. -/
  next_spec : ∀ (r : Fin N) (j : Fin ((v r).length + 2)),
    if hr : r.val + 1 < N then
      ∃ t ≤ B,
        (V.nextCtrl (anchor r j).1).Finishes w (anchor r j).2 t
          (some ((anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).1, .leftEnd))
          (anchor ⟨r.val + 1, hr⟩ ⟨0, by omega⟩).2
    else
      ∃ pos', ∃ t ≤ B, (V.nextCtrl (anchor r j).1).Finishes w (anchor r j).2 t none pos'

/-! ### State space and definition of `TwoWayQFA.sweepVirtual` -/

/-- State space of `TwoWayQFA.sweepVirtual`. -/
inductive SweepState (Q_sub Q_mem Q_c Γ' : Type*) : Type _
  | init (qc : Q_c) : SweepState Q_sub Q_mem Q_c Γ'
  | run (q : Q_sub) (m : Q_mem) (σ : TapeSym Γ') : SweepState Q_sub Q_mem Q_c Γ'
  | step (q' : Q_sub) (m : Q_mem) (d : HeadDir) (qc : Q_c) : SweepState Q_sub Q_mem Q_c Γ'
  | reset (m : Q_mem) : SweepState Q_sub Q_mem Q_c Γ'
  | next (m : Q_mem) (qc : Q_c) : SweepState Q_sub Q_mem Q_c Γ'
  | acc : SweepState Q_sub Q_mem Q_c Γ'
  | rej : SweepState Q_sub Q_mem Q_c Γ'
  deriving DecidableEq

/-- Equivalence of `SweepState` with a nested sum for `Fintype`. -/
def SweepState.equivSum (Q_sub Q_mem Q_c Γ' : Type*) :
    SweepState Q_sub Q_mem Q_c Γ' ≃
      Q_c ⊕ (Q_sub × Q_mem × TapeSym Γ') ⊕ (Q_sub × Q_mem × HeadDir × Q_c) ⊕
      Q_mem ⊕ (Q_mem × Q_c) ⊕ Unit ⊕ Unit where
  toFun
    | .init qc => .inl qc
    | .run q m σ => .inr (.inl (q, m, σ))
    | .step q' m d qc => .inr (.inr (.inl (q', m, d, qc)))
    | .reset m => .inr (.inr (.inr (.inl m)))
    | .next m qc => .inr (.inr (.inr (.inr (.inl (m, qc)))))
    | .acc => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .rej => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl qc => .init qc
    | .inr (.inl (q, m, σ)) => .run q m σ
    | .inr (.inr (.inl (q', m, d, qc))) => .step q' m d qc
    | .inr (.inr (.inr (.inl m))) => .reset m
    | .inr (.inr (.inr (.inr (.inl (m, qc))))) => .next m qc
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .acc
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .rej
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | _ | ⟨_, _⟩ | ⟨⟩ | ⟨⟩ <;> rfl

instance instFintypeSweepState {Q_sub Q_mem Q_c Γ' : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] :
    Fintype (SweepState Q_sub Q_mem Q_c Γ') :=
  Fintype.ofEquiv _ (SweepState.equivSum Q_sub Q_mem Q_c Γ').symm

namespace TwoWayQFA

/-- Helper: enter round start `(m, σ)` for `M_sub`, immediately routing `M_sub.q0 = qAcc` to
`reset m` and `M_sub.q0 = qRej` to `rej`. -/
@[expose] def enterVirtualStart {Q_sub Q_mem Q_c Γ' : Type*} [DecidableEq Q_sub]
    (q0 qAcc qRej : Q_sub) (m : Q_mem) (σ : TapeSym Γ') : SweepState Q_sub Q_mem Q_c Γ' :=
  if q0 = qAcc then .reset m
  else if q0 = qRej then .rej
  else .run q0 m σ

/-- Construct the 2QCFA sweeping `M_sub` across the virtual tapes described by `V`. -/
@[expose] noncomputable def sweepVirtual {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype T] [DecidableEq T] [DecidableEq Q_sub] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ') :
    TwoWayQFA (SweepState Q_sub Q_mem Q_c Γ') Γ (Option T) k where
  hk := M_sub.hk
  deltaQ q _ :=
    match q with
    | .run qs _ σ' => (M_sub.deltaQ qs σ').mapOutcome some
    | .reset _ => SelectiveQuantumOp.resetZero none
    | _ => SelectiveQuantumOp.idOp none
  deltaC q σ τ :=
    match q with
    | .init qc =>
      match V.initCtrl.delta qc σ with
      | .inl (qc', d) => (.init qc', d)
      | .inr none => (.acc, .stay)
      | .inr (some (m, σ')) =>
        (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m σ', .stay)
    | .run qs m σ' =>
      match τ with
      | some τ_sub =>
        let res := M_sub.deltaC qs σ' τ_sub
        if res.1 = M_sub.qAcc then (.reset m, .stay)
        else if res.1 = M_sub.qRej then (.rej, .stay)
        else (.step res.1 m res.2 (V.stepCtrl m res.2).qStart, .stay)
      | none => (.rej, .stay)
    | .step q' m d qc =>
      match (V.stepCtrl m d).delta qc σ with
      | .inl (qc', dir) => (.step q' m d qc', dir)
      | .inr (m', σ'') => (.run q' m' σ'', .stay)
    | .reset m => (.next m (V.nextCtrl m).qStart, .stay)
    | .next m qc =>
      match (V.nextCtrl m).delta qc σ with
      | .inl (qc', d) => (.next m qc', d)
      | .inr none => (.acc, .stay)
      | .inr (some (m', σ')) =>
        (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', .stay)
    | .acc => (.acc, .stay)
    | .rej => (.rej, .stay)
  q0 := .init V.initCtrl.qStart
  tau0 := none
  qAcc := .acc
  qRej := .rej
  hAccNeRej := by intro h; cases h

/-! ### Proof of `sweepVirtual` correctness via single-pass + round-by-round convolution -/

/-- Helper: trace of running a deterministic `TapeController` step-by-step inside a 2QCFA state
wrapper `wrap : Q_c → Q` with `idOp none` (keeping the quantum matrix `ρ` unchanged along the
deterministic chain and delivering `ρ` to `dest res` at the finishing position `pos'` after
`t_fin` steps). -/
theorem controller_chain_step {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) :
    -- 1. Single-step evolution of `stepCtrl` from `step q' m d qc`
    (∀ (q' : Q_sub) (m : Q_mem) (d : HeadDir) (qc : Q_c) (pos : Fin (w.length + 2))
        (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (M_sub.sweepVirtual V).stepOp w
        (fun c => if c = (.step q' m d qc, pos) then ρ else 0) =
      match (V.stepCtrl m d).delta qc (inputTapeAt w pos) with
      | .inl (qc', dir) => fun c => if c = (.step q' m d qc', dir.moveFinClamp pos) then ρ else 0
      | .inr (m', σ'') => fun c => if c = (.run q' m' σ'', pos) then ρ else 0) ∧
    -- 2. Single-step evolution of `initCtrl` from `init qc`
    (∀ (qc : Q_c) (pos : Fin (w.length + 2)) (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (M_sub.sweepVirtual V).stepOp w (fun c => if c = (.init qc, pos) then ρ else 0) =
      match V.initCtrl.delta qc (inputTapeAt w pos) with
      | .inl (qc', dir) => fun c => if c = (.init qc', dir.moveFinClamp pos) then ρ else 0
      | .inr none => fun c => if c = (.acc, pos) then ρ else 0
      | .inr (some (m, σ')) =>
        fun c => if c =
          (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m σ', pos) then ρ else 0) ∧
    -- 3. Single-step evolution of `nextCtrl` from `next m qc`
    (∀ (m : Q_mem) (qc : Q_c) (pos : Fin (w.length + 2))
        (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (M_sub.sweepVirtual V).stepOp w (fun c => if c = (.next m qc, pos) then ρ else 0) =
      match (V.nextCtrl m).delta qc (inputTapeAt w pos) with
      | .inl (qc', dir) => fun c => if c = (.next m qc', dir.moveFinClamp pos) then ρ else 0
      | .inr none => fun c => if c = (.acc, pos) then ρ else 0
      | .inr (some (m', σ')) =>
        fun c => if c =
          (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', pos) then ρ else 0) := by
  have hkraus : ∀ (op₁ op₂ : SelectiveQuantumOp k (Option T)) (h : op₁ = op₂) (τ : Option T)
      (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (∑ j : Fin op₁.numKraus, op₁.kraus τ j * ρ * (op₁.kraus τ j)ᴴ) =
        ∑ j : Fin op₂.numKraus, op₂.kraus τ j * ρ * (op₂.kraus τ j)ᴴ := by
    intro op₁ op₂ h; subst h; intros; rfl
  have hid_eq : ∀ (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) (none : Option T)).numKraus,
        (SelectiveQuantumOp.idOp (k := k) (none : Option T)).kraus none j * ρ *
          ((SelectiveQuantumOp.idOp (k := k) (none : Option T)).kraus none j)ᴴ) = ρ := by
    intro ρ; change ∑ _j : Fin 1, _ = ρ; simp [SelectiveQuantumOp.idOp]
  have hid_ne : ∀ {τ : Option T}, τ ≠ none →
      ∀ (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) (none : Option T)).numKraus,
        (SelectiveQuantumOp.idOp (k := k) (none : Option T)).kraus τ j * ρ *
          ((SelectiveQuantumOp.idOp (k := k) (none : Option T)).kraus τ j)ᴴ) = 0 := by
    intro τ hτ ρ; change ∑ _j : Fin 1, _ = 0; simp [SelectiveQuantumOp.idOp, hτ]
  -- Each of the 3 parts is a direct 5-line evaluation of `stepOp` on a point-supported ensemble!
  have hpoint : ∀ (st : SweepState Q_sub Q_mem Q_c Γ') (pos : Fin (w.length + 2))
      (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ),
      st ≠ .acc → st ≠ .rej →
      (M_sub.sweepVirtual V).deltaQ st (inputTapeAt w pos) = SelectiveQuantumOp.idOp none →
      (M_sub.sweepVirtual V).stepOp w (fun c => if c = (st, pos) then ρ else 0) =
        fun c => if c = (M_sub.sweepVirtual V).nextCfg w (st, pos) none then ρ else 0 := by
    intro st pos ρ hna hnr hid
    funext c'
    unfold stepOp
    have h1 : (if c'.1 = (M_sub.sweepVirtual V).qAcc ∨ c'.1 = (M_sub.sweepVirtual V).qRej then
        if c' = (st, pos) then ρ else 0 else 0) = 0 := by
      by_cases hc : c' = (st, pos)
      · subst hc; simp [sweepVirtual, hna, hnr]
      · simp [hc]
    rw [h1, zero_add, Finset.sum_eq_single (st, pos)]
    · have hnh : ¬ (st = (M_sub.sweepVirtual V).qAcc ∨ st = (M_sub.sweepVirtual V).qRej) := by
        simp [sweepVirtual, hna, hnr]
      simp only [hnh, ↓reduceIte]
      rw [Finset.sum_eq_single none]
      · rw [hkraus _ _ hid, hid_eq]
        simp only [eq_comm]
      · intro τ _ hτ
        split_ifs
        · exact hkraus _ _ hid τ _ ▸ hid_ne hτ _
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      split_ifs
      · rfl
      · simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_⟩
  · intro q' m d qc pos ρ
    cases hδ : (V.stepCtrl m d).delta qc (inputTapeAt w pos) with
    | inl p =>
      rw [hpoint (.step q' m d qc) pos ρ (by simp) (by simp) rfl]
      simp only [nextCfg, sweepVirtual, hδ]
    | inr p =>
      rw [hpoint (.step q' m d qc) pos ρ (by simp) (by simp) rfl]
      simp only [nextCfg, sweepVirtual, hδ, HeadDir.moveFinClamp, HeadDir.moveFin?,
        Option.getD_some]
  · intro qc pos ρ
    cases hδ : V.initCtrl.delta qc (inputTapeAt w pos) with
    | inl p =>
      rw [hpoint (.init qc) pos ρ (by simp) (by simp) rfl]
      simp only [nextCfg, sweepVirtual, hδ]
    | inr o =>
      cases o with
      | none =>
        rw [hpoint (.init qc) pos ρ (by simp) (by simp) rfl]
        simp only [nextCfg, sweepVirtual, hδ, HeadDir.moveFinClamp, HeadDir.moveFin?,
          Option.getD_some]
      | some p =>
        rw [hpoint (.init qc) pos ρ (by simp) (by simp) rfl]
        simp only [nextCfg, sweepVirtual, hδ, HeadDir.moveFinClamp, HeadDir.moveFin?,
          Option.getD_some]
  · intro m qc pos ρ
    cases hδ : (V.nextCtrl m).delta qc (inputTapeAt w pos) with
    | inl p =>
      rw [hpoint (.next m qc) pos ρ (by simp) (by simp) rfl]
      simp only [nextCfg, sweepVirtual, hδ]
    | inr o =>
      cases o with
      | none =>
        rw [hpoint (.next m qc) pos ρ (by simp) (by simp) rfl]
        simp only [nextCfg, sweepVirtual, hδ, HeadDir.moveFinClamp, HeadDir.moveFin?,
          Option.getD_some]
      | some p =>
        rw [hpoint (.next m qc) pos ρ (by simp) (by simp) rfl]
        simp only [nextCfg, sweepVirtual, hδ, HeadDir.moveFinClamp, HeadDir.moveFin?,
          Option.getD_some]

/-- Helper: running `stepOp` iteratively for `t_fin` steps along a finishing `TapeController`
chain delivers `ρ` to the destination state at `pos'` and spends `t_fin` non-halting steps with
constant trace `ρ.trace.re`. -/
@[expose] noncomputable def stepOpIter {Q Γ T : Type*} [Fintype Q] [Fintype T]
    [DecidableEq Q] [DecidableEq T] {k : ℕ} (M : TwoWayQFA Q Γ T k) (w : List Γ) :
    ℕ → TwoWayQFAEnsemble Q k w.length → TwoWayQFAEnsemble Q k w.length
  | 0, E => E
  | t + 1, E => M.stepOp w (M.stepOpIter w t E)

theorem stepOpIter_add {Q Γ T : Type*} [Fintype Q] [Fintype T] [DecidableEq Q] [DecidableEq T]
    {k : ℕ} (M : TwoWayQFA Q Γ T k) (w : List Γ) (t : ℕ) (E₁ E₂ : TwoWayQFAEnsemble Q k w.length) :
    M.stepOpIter w t (E₁ + E₂) = M.stepOpIter w t E₁ + M.stepOpIter w t E₂ := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [stepOpIter, ih, M.stepOp_add]

theorem stepOpIter_smul {Q Γ T : Type*} [Fintype Q] [Fintype T] [DecidableEq Q] [DecidableEq T]
    {k : ℕ} (M : TwoWayQFA Q Γ T k) (w : List Γ) (t : ℕ) (a : ℂ)
      (E : TwoWayQFAEnsemble Q k w.length) :
    M.stepOpIter w t (a • E) = a • M.stepOpIter w t E := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [stepOpIter, ih, M.stepOp_smul]

theorem stepOpIter_sum {α Q Γ T : Type*} [Fintype Q] [Fintype T]
    [DecidableEq Q] [DecidableEq T] {k : ℕ} (M : TwoWayQFA Q Γ T k) (w : List Γ) (t : ℕ)
    (S : Finset α) (f : α → TwoWayQFAEnsemble Q k w.length) :
    M.stepOpIter w t (∑ a ∈ S, f a) = ∑ a ∈ S, M.stepOpIter w t (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction t with
    | zero => rfl
    | succ t ih => rw [stepOpIter, ih]; funext c'; simp [stepOp]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.stepOpIter_add, ih]

theorem stepOpIter_step_chain {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (q' : Q_sub) (m : Q_mem) (d : HeadDir) (pos : Fin (w.length + 2))
    {t_fin : ℕ} {m' : Q_mem} {σ' : TapeSym Γ'} {pos' : Fin (w.length + 2)}
    (hfin : (V.stepCtrl m d).Finishes w pos t_fin (m', σ') pos')
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∀ s < t_fin, ∃ qc : Q_c, ∃ p : Fin (w.length + 2),
      (V.stepCtrl m d).stateAt w pos s = .inl (qc, p) ∧
      (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.step q' m d (V.stepCtrl m d).qStart, pos) then ρ else 0) =
      (fun c => if c = (.step q' m d qc, p) then ρ else 0)) ∧
    (M_sub.sweepVirtual V).stepOpIter w t_fin
      (fun c => if c = (.step q' m d (V.stepCtrl m d).qStart, pos) then ρ else 0) =
    (fun c => if c = (.run q' m' σ', pos') then ρ else 0) := by
  have hlt : ∀ s ≤ t_fin,
      (∀ (hs : s < t_fin), ∃ qc p, (V.stepCtrl m d).stateAt w pos s = .inl (qc, p) ∧
        (M_sub.sweepVirtual V).stepOpIter w s
          (fun c => if c = (.step q' m d (V.stepCtrl m d).qStart, pos) then ρ else 0) =
        (fun c => if c = (.step q' m d qc, p) then ρ else 0)) ∧
      (s = t_fin → (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.step q' m d (V.stepCtrl m d).qStart, pos) then ρ else 0) =
        (fun c => if c = (.run q' m' σ', pos') then ρ else 0)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun h0 => ⟨(V.stepCtrl m d).qStart, pos, rfl, rfl⟩, fun h0 => by
        have := hfin.1; omega⟩
    | succ s ih =>
      obtain ⟨ih_lt, _⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨qc, p, hst, hiter⟩ := ih_lt (Nat.lt_of_succ_le hs)
      have hstep := (controller_chain_step M_sub V w).1 q' m d qc p ρ
      have hnext_st : (V.stepCtrl m d).stateAt w pos (s + 1) =
          (V.stepCtrl m d).stepState w (.inl (qc, p)) := by
        rw [TapeController.stateAt, hst]
      rw [stepOpIter, hiter, hstep]
      constructor
      · intro hlt'
        have hleft := hfin.2.1 (s + 1) hlt'
        rw [hnext_st] at hleft
        simp only [TapeController.stepState] at hleft ⊢
        cases hd : (V.stepCtrl m d).delta qc (inputTapeAt w p) with
        | inl qd =>
          refine ⟨qd.1, qd.2.moveFinClamp p, ?_, rfl⟩
          rw [hnext_st, TapeController.stepState, hd]
        | inr res =>
          rw [hd] at hleft; simp at hleft
      · intro heq
        subst heq
        have hdone := hfin.2.2
        rw [hnext_st, TapeController.stepState] at hdone
        cases hd : (V.stepCtrl m d).delta qc (inputTapeAt w p) with
        | inl qd => rw [hd] at hdone; simp at hdone
        | inr res =>
          rw [hd] at hdone
          have hpair : res = (m', σ') ∧ p = pos' := by
            cases hdone; exact ⟨rfl, rfl⟩
          rw [hpair.1, hpair.2]
  exact ⟨fun s hs => (hlt s hs.le).1 hs, (hlt t_fin le_rfl).2 rfl⟩

theorem stepOpIter_init_chain {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (pos : Fin (w.length + 2))
    {t_fin : ℕ} {res : Option (Q_mem × TapeSym Γ')} {pos' : Fin (w.length + 2)}
    (hfin : V.initCtrl.Finishes w pos t_fin res pos')
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∀ s < t_fin, ∃ qc : Q_c, ∃ p : Fin (w.length + 2),
      V.initCtrl.stateAt w pos s = .inl (qc, p) ∧
      (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.init V.initCtrl.qStart, pos) then ρ else 0) =
      (fun c => if c = (.init qc, p) then ρ else 0)) ∧
    (M_sub.sweepVirtual V).stepOpIter w t_fin
      (fun c => if c = (.init V.initCtrl.qStart, pos) then ρ else 0) =
    (match res with
     | none => fun c => if c = (.acc, pos') then ρ else 0
     | some (m', σ') =>
       fun c => if c =
         (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', pos') then ρ else 0) := by
  have hlt : ∀ s ≤ t_fin,
      (∀ (hs : s < t_fin), ∃ qc p, V.initCtrl.stateAt w pos s = .inl (qc, p) ∧
        (M_sub.sweepVirtual V).stepOpIter w s
          (fun c => if c = (.init V.initCtrl.qStart, pos) then ρ else 0) =
        (fun c => if c = (.init qc, p) then ρ else 0)) ∧
      (s = t_fin → (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.init V.initCtrl.qStart, pos) then ρ else 0) =
        (match res with
         | none => fun c => if c = (.acc, pos') then ρ else 0
         | some (m', σ') =>
           fun c => if c =
             (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', pos') then ρ else 0)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun _ => ⟨V.initCtrl.qStart, pos, rfl, rfl⟩, fun h0 => by have := hfin.1; omega⟩
    | succ s ih =>
      obtain ⟨ih_lt, _⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨qc, p, hst, hiter⟩ := ih_lt (Nat.lt_of_succ_le hs)
      have hstep := (controller_chain_step M_sub V w).2.1 qc p ρ
      have hnext_st : V.initCtrl.stateAt w pos (s + 1) = V.initCtrl.stepState w (.inl (qc, p)) := by
        rw [TapeController.stateAt, hst]
      rw [stepOpIter, hiter, hstep]
      constructor
      · intro hlt'
        have hleft := hfin.2.1 (s + 1) hlt'
        rw [hnext_st] at hleft
        cases hd : V.initCtrl.delta qc (inputTapeAt w p) with
        | inl qd =>
          refine ⟨qd.1, qd.2.moveFinClamp p, ?_, rfl⟩
          rw [hnext_st, TapeController.stepState, hd]
        | inr r => rw [TapeController.stepState, hd] at hleft; simp at hleft
      · intro heq
        subst heq
        have hdone := hfin.2.2
        rw [hnext_st, TapeController.stepState] at hdone
        cases hd : V.initCtrl.delta qc (inputTapeAt w p) with
        | inl qd => rw [hd] at hdone; simp at hdone
        | inr r =>
          rw [hd] at hdone
          have hpair : r = res ∧ p = pos' := by cases hdone; exact ⟨rfl, rfl⟩
          rw [hpair.1, hpair.2]
          cases res with
          | none => rfl
          | some mp => rfl
  exact ⟨fun s hs => (hlt s hs.le).1 hs, (hlt t_fin le_rfl).2 rfl⟩

theorem stepOpIter_next_chain {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m : Q_mem) (pos : Fin (w.length + 2))
    {t_fin : ℕ} {res : Option (Q_mem × TapeSym Γ')} {pos' : Fin (w.length + 2)}
    (hfin : (V.nextCtrl m).Finishes w pos t_fin res pos')
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∀ s < t_fin, ∃ qc : Q_c, ∃ p : Fin (w.length + 2),
      (V.nextCtrl m).stateAt w pos s = .inl (qc, p) ∧
      (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.next m (V.nextCtrl m).qStart, pos) then ρ else 0) =
      (fun c => if c = (.next m qc, p) then ρ else 0)) ∧
    (M_sub.sweepVirtual V).stepOpIter w t_fin
      (fun c => if c = (.next m (V.nextCtrl m).qStart, pos) then ρ else 0) =
    (match res with
     | none => fun c => if c = (.acc, pos') then ρ else 0
     | some (m', σ') =>
       fun c => if c =
         (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', pos') then ρ else 0) := by
  have hlt : ∀ s ≤ t_fin,
      (∀ (hs : s < t_fin), ∃ qc p, (V.nextCtrl m).stateAt w pos s = .inl (qc, p) ∧
        (M_sub.sweepVirtual V).stepOpIter w s
          (fun c => if c = (.next m (V.nextCtrl m).qStart, pos) then ρ else 0) =
        (fun c => if c = (.next m qc, p) then ρ else 0)) ∧
      (s = t_fin → (M_sub.sweepVirtual V).stepOpIter w s
        (fun c => if c = (.next m (V.nextCtrl m).qStart, pos) then ρ else 0) =
        (match res with
         | none => fun c => if c = (.acc, pos') then ρ else 0
         | some (m', σ') =>
           fun c => if c =
             (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m' σ', pos') then ρ else 0)) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun _ => ⟨(V.nextCtrl m).qStart, pos, rfl, rfl⟩, fun h0 => by have := hfin.1; omega⟩
    | succ s ih =>
      obtain ⟨ih_lt, _⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨qc, p, hst, hiter⟩ := ih_lt (Nat.lt_of_succ_le hs)
      have hstep := (controller_chain_step M_sub V w).2.2 m qc p ρ
      have hnext_st : (V.nextCtrl m).stateAt w pos (s + 1) =
        (V.nextCtrl m).stepState w (.inl (qc, p)) := by
        rw [TapeController.stateAt, hst]
      rw [stepOpIter, hiter, hstep]
      constructor
      · intro hlt'
        have hleft := hfin.2.1 (s + 1) hlt'
        rw [hnext_st] at hleft
        cases hd : (V.nextCtrl m).delta qc (inputTapeAt w p) with
        | inl qd =>
          refine ⟨qd.1, qd.2.moveFinClamp p, ?_, rfl⟩
          rw [hnext_st, TapeController.stepState, hd]
        | inr r => rw [TapeController.stepState, hd] at hleft; simp at hleft
      · intro heq
        subst heq
        have hdone := hfin.2.2
        rw [hnext_st, TapeController.stepState] at hdone
        cases hd : (V.nextCtrl m).delta qc (inputTapeAt w p) with
        | inl qd => rw [hd] at hdone; simp at hdone
        | inr r =>
          rw [hd] at hdone
          have hpair : r = res ∧ p = pos' := by cases hdone; exact ⟨rfl, rfl⟩
          rw [hpair.1, hpair.2]
          cases res with
          | none => rfl
          | some mp => rfl
  exact ⟨fun s hs => (hlt s hs.le).1 hs, (hlt t_fin le_rfl).2 rfl⟩

/-- Single-pass step operator: identical to `(M_sub.sweepVirtual V).stepOp w`, except that
`reset m` is absorbing (so mass entering `reset m` stops there instead of entering `next`). -/
@[expose] noncomputable def passStepOp {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (E : TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length) :
    TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length :=
  fun c' =>
    (if (match c'.1 with | .reset _ | .acc | .rej => true | _ => false) then E c' else 0) +
    ∑ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      if (match c.1 with | .reset _ | .acc | .rej => true | _ => false) then 0
      else
        let op := (M_sub.sweepVirtual V).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : Option T,
          if (M_sub.sweepVirtual V).nextCfg w c τ = c' then
            ∑ j : Fin op.numKraus, op.kraus τ j * E c * (op.kraus τ j)ᴴ
          else 0

theorem passStepOp_add {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (E₁ E₂ : TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length) :
    passStepOp M_sub V w (E₁ + E₂) = passStepOp M_sub V w E₁ + passStepOp M_sub V w E₂ := by
  funext c'
  simp only [passStepOp, Pi.add_apply]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_add, Matrix.add_mul]
      · simp

theorem passStepOp_smul {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (a : ℂ) (E : TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length) :
    passStepOp M_sub V w (a • E) = a • passStepOp M_sub V w E := by
  funext c'
  simp only [passStepOp, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · simp
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
      · simp

theorem passStepOp_sum {α Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (S : Finset α)
    (f : α → TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length) :
    passStepOp M_sub V w (∑ a ∈ S, f a) = ∑ a ∈ S, passStepOp M_sub V w (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; funext c'; simp [passStepOp]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, passStepOp_add, ih]

/-- Iterated single-pass evolution starting from `(enterVirtualStart m₀ .leftEnd, pos₀)` with
`zeroDensity k`. -/
@[expose] noncomputable def passEnsembleAt {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) :
    ℕ → TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length
  | 0 => fun c =>
    if c = (enterVirtualStart M_sub.q0 M_sub.qAcc M_sub.qRej m₀ .leftEnd, pos₀) then zeroDensity k
    else 0
  | t + 1 => passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t)

theorem passEnsembleAt_posSemidef {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) (t : ℕ)
    (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length) :
    (passEnsembleAt M_sub V w m₀ pos₀ t c).PosSemidef := by
  induction t generalizing c with
  | zero =>
    unfold passEnsembleAt
    split_ifs
    · exact zeroDensity_posSemidef k
    · exact Matrix.PosSemidef.zero
  | succ t ih =>
    unfold passEnsembleAt passStepOp
    refine Matrix.PosSemidef.add ?_ ?_
    · split_ifs
      · exact ih c
      · exact Matrix.PosSemidef.zero
    · refine posSemidef_sum _ _ fun x _ => ?_
      split_ifs
      · exact Matrix.PosSemidef.zero
      · refine posSemidef_sum _ _ fun τ _ => ?_
        split_ifs
        · exact posSemidef_sum _ _ fun j _ => posSemidef_mul_conjTranspose_same (ih x) _
        · exact Matrix.PosSemidef.zero

/-- Graded virtual-step `run` density matrices for a single virtual-tape pass. -/
@[expose] noncomputable def passRunE {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ) :
    ℕ → ℕ → TwoWayQFACfg Q_sub vr.length → Matrix (QubitBasis k) (QubitBasis k) ℂ
  | 0, t, c =>
      if t = 0 ∧ c = M_sub.initCfg vr.length ∧ c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej
      then zeroDensity k else 0
  | u + 1, t, c' =>
      if c'.1 = M_sub.qAcc ∨ c'.1 = M_sub.qRej then 0
      else
        ∑ c : TwoWayQFACfg Q_sub vr.length,
          if c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej then 0
          else
            let op := M_sub.deltaQ c.1 (inputTapeAt vr c.2)
            ∑ τ : T,
              let res := M_sub.deltaC c.1 (inputTapeAt vr c.2) τ
              let td := tStep c.2 res.2
              if (res.1, res.2.moveFinClamp c.2) = c' ∧ 1 + td ≤ t then
                ∑ idx : Fin op.numKraus,
                  op.kraus τ idx * passRunE M_sub vr tStep u (t - (1 + td)) c *
                    (op.kraus τ idx)ᴴ
              else 0

theorem passRunE_zero_of_halt {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ) (u t : ℕ)
    (c : TwoWayQFACfg Q_sub vr.length) (hc : c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej) :
    passRunE M_sub vr tStep u t c = 0 := by
  cases u with
  | zero =>
    simp only [passRunE]
    split_ifs with h
    · tauto
    · rfl
  | succ u => simp [passRunE, hc]

theorem passRunE_bdd {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ) {B : ℕ}
    (htStep_le : ∀ j d, tStep j d ≤ B) (u t : ℕ)
    (c : TwoWayQFACfg Q_sub vr.length) (ht : u * (B + 1) < t) :
    passRunE M_sub vr tStep u t c = 0 := by
  induction u generalizing t c with
  | zero =>
    simp only [Nat.zero_mul] at ht
    have ht0 : t ≠ 0 := by omega
    simp [passRunE, ht0]
  | succ u ih =>
    simp only [passRunE]
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with hc
        · have htd := htStep_le x.2 (M_sub.deltaC x.1 (inputTapeAt vr x.2) τ).2
          have hmul : (u + 1) * (B + 1) = u * (B + 1) + (B + 1) := Nat.succ_mul u (B + 1)
          have hprev : u * (B + 1) <
              t - (1 + tStep x.2 (M_sub.deltaC x.1 (inputTapeAt vr x.2) τ).2) := by omega
          rw [ih _ _ hprev]; simp
        · rfl

theorem passRunE_lt {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ)
    (htStep_pos : ∀ j d, 1 ≤ tStep j d) (u t : ℕ)
    (c : TwoWayQFACfg Q_sub vr.length) (ht : t < u) :
    passRunE M_sub vr tStep u t c = 0 := by
  induction u generalizing t c with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ u ih =>
    simp only [passRunE]
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs with hc
        · have h1 := htStep_pos x.2 (M_sub.deltaC x.1 (inputTapeAt vr x.2) τ).2
          have hprev : t - (1 + tStep x.2 (M_sub.deltaC x.1 (inputTapeAt vr x.2) τ).2) < u := by
            omega
          rw [ih _ _ hprev]; simp
        · rfl

theorem passRunE_posSemidef {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ) (u t : ℕ)
    (c : TwoWayQFACfg Q_sub vr.length) :
    (passRunE M_sub vr tStep u t c).PosSemidef := by
  induction u generalizing t c with
  | zero =>
    simp only [passRunE]
    split_ifs
    · exact zeroDensity_posSemidef k
    · exact Matrix.PosSemidef.zero
  | succ u ih =>
    simp only [passRunE]
    split_ifs
    · exact Matrix.PosSemidef.zero
    · refine posSemidef_sum _ _ fun x _ => ?_
      split_ifs
      · exact Matrix.PosSemidef.zero
      · refine posSemidef_sum _ _ fun τ _ => ?_
        split_ifs
        · exact posSemidef_sum _ _ fun idx _ => posSemidef_mul_conjTranspose_same (ih _ _) _
        · exact Matrix.PosSemidef.zero

theorem passRunE_sum {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ) {B : ℕ}
    (htStep_le : ∀ j d, tStep j d ≤ B) (u : ℕ)
    (c : TwoWayQFACfg Q_sub vr.length) (ha : c.1 ≠ M_sub.qAcc) (hr : c.1 ≠ M_sub.qRej) :
    ∑ t ∈ Finset.range (u * (B + 1) + 1), passRunE M_sub vr tStep u t c =
      M_sub.ensembleAt vr u c := by
  induction u generalizing c with
  | zero =>
    simp only [Nat.zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, passRunE,
      ensembleAt, initEnsemble, true_and, ha, hr, ne_eq, not_false_eq_true, and_true]
  | succ u ih =>
    have hnh : ¬ (c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej) := by tauto
    change _ = M_sub.stepOp vr (M_sub.ensembleAt vr u) c
    unfold stepOp
    simp only [hnh, ↓reduceIte, zero_add]
    have hbody : ∀ t, passRunE M_sub vr tStep (u + 1) t c =
        ∑ x : TwoWayQFACfg Q_sub vr.length,
          if x.1 = M_sub.qAcc ∨ x.1 = M_sub.qRej then 0
          else
            let op := M_sub.deltaQ x.1 (inputTapeAt vr x.2)
            ∑ τ : T,
              let res := M_sub.deltaC x.1 (inputTapeAt vr x.2) τ
              let td := tStep x.2 res.2
              if (res.1, res.2.moveFinClamp x.2) = c ∧ 1 + td ≤ t then
                ∑ idx : Fin op.numKraus,
                  op.kraus τ idx * passRunE M_sub vr tStep u (t - (1 + td)) x *
                    (op.kraus τ idx)ᴴ
              else 0 := fun t => by simp [passRunE, hnh]
    simp_rw [hbody]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · simp
    · push Not at hx
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      set res := M_sub.deltaC x.1 (inputTapeAt vr x.2) τ
      set td := tStep x.2 res.2
      have hnc : M_sub.nextCfg vr x τ = (res.1, res.2.moveFinClamp x.2) := rfl
      rw [hnc]
      by_cases hdest : (res.1, res.2.moveFinClamp x.2) = c
      · simp only [hdest, true_and, ↓reduceIte]
        have htd : td ≤ B := htStep_le x.2 res.2
        let f : ℕ → Matrix (QubitBasis k) (QubitBasis k) ℂ := fun s =>
          ∑ idx : Fin (M_sub.deltaQ x.1 (inputTapeAt vr x.2)).numKraus,
            (M_sub.deltaQ x.1 (inputTapeAt vr x.2)).kraus τ idx * passRunE M_sub vr tStep u s x *
              ((M_sub.deltaQ x.1 (inputTapeAt vr x.2)).kraus τ idx)ᴴ
        have hshift : ∑ t ∈ Finset.range ((u + 1) * (B + 1) + 1),
            (if 1 + td ≤ t then f (t - (1 + td)) else 0) =
            ∑ s ∈ Finset.range (u * (B + 1) + 1), f s := by
          have hmul : (u + 1) * (B + 1) = u * (B + 1) + (B + 1) := Nat.succ_mul u (B + 1)
          have hlen : (u + 1) * (B + 1) + 1 = (1 + td) + (u * (B + 1) + (B - td) + 1) := by omega
          rw [hlen, Finset.sum_range_add]
          have hhead : ∑ t ∈ Finset.range (1 + td),
              (if 1 + td ≤ t then f (t - (1 + td)) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by simp [not_le_of_gt (Finset.mem_range.mp ht)]
          rw [hhead, zero_add]
          have htail : ∀ s ∈ Finset.range (u * (B + 1) + (B - td) + 1),
              (if 1 + td ≤ 1 + td + s then f (1 + td + s - (1 + td)) else 0) = f s := by
            intro s _; simp
          rw [Finset.sum_congr rfl htail]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hnot => ?_
          simp [f, passRunE_bdd M_sub vr tStep htStep_le u s x
            (by simp only [Finset.mem_range, not_lt] at hnot; omega)]
        rw [hshift]
        simp only [f]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, ih x hx.1 hx.2]
      · simp [hdest]


end TwoWayQFA

end CslibFrontier.Computability
