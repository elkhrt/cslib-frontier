module

public import CslibFrontier.Computability.Quantum.TwoWayQFASeq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric Repeat-Until-Exit Loop for Two-Way Quantum Finite Automata

This module defines the geometric repeat-until-exit combinator
`CslibFrontier.Computability.TwoWayQFA.repeatUntilExit` combining a check 2QCFA `M_check` with an
exit-condition 2QCFA `M_exit`, and proves its exact acceptance probability
`p * q / (1 - p * r)` and expected running-time bound.

## Main definitions

* `CslibFrontier.Computability.TwoWayQFA.repeatUntilExit`: geometric repeat-until-exit loop of two
  2QCFAs with quantum reset and head rewind between stages and rounds.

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

/-- Geometric repeat-until-exit loop: run `M_check` (rejecting if `M_check` rejects); on
acceptance of `M_check`, reset and rewind to run `M_exit` (accepting if `M_exit` accepts); on
rejection of `M_exit`, reset and rewind to loop back to `M_check`. -/
@[expose] noncomputable def repeatUntilExit {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] [DecidableEq Q₂] {k₁ k₂ : ℕ}
    (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) :
    TwoWayQFA (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) Γ (T₁ ⊕ T₂ ⊕ Unit) (max k₁ k₂) where
  hk := lt_of_lt_of_le M_check.hk (le_max_left k₁ k₂)
  deltaQ q σ :=
    match q with
    | .inl q₁ =>
      if q₁ = M_check.qAcc then SelectiveQuantumOp.resetZero (.inr (.inr ()))
      else ((M_check.deltaQ q₁ σ).embedQubits (le_max_left k₁ k₂)).mapOutcome .inl
    | .inr (.inl ()) => SelectiveQuantumOp.idOp (.inr (.inr ()))
    | .inr (.inr (.inl q₂)) =>
      if q₂ = M_exit.qRej then SelectiveQuantumOp.resetZero (.inr (.inr ()))
      else ((M_exit.deltaQ q₂ σ).embedQubits (le_max_right k₁ k₂)).mapOutcome (.inr ∘ .inl)
    | .inr (.inr (.inr ())) => SelectiveQuantumOp.idOp (.inr (.inr ()))
  deltaC q σ τ :=
    match q with
    | .inl q₁ =>
      if q₁ = M_check.qAcc then (.inr (.inl ()), .stay)
      else
        match τ with
        | .inl τ₁ =>
          let res := M_check.deltaC q₁ σ τ₁
          (.inl res.1, res.2)
        | .inr _ => (.inl M_check.qRej, .stay)
    | .inr (.inl ()) =>
      match σ with
      | .leftEnd => (.inr (.inr (.inl M_exit.q0)), .stay)
      | _ => (.inr (.inl ()), .left)
    | .inr (.inr (.inl q₂)) =>
      if q₂ = M_exit.qRej then (.inr (.inr (.inr ())), .stay)
      else
        match τ with
        | .inr (.inl τ₂) =>
          let res := M_exit.deltaC q₂ σ τ₂
          (.inr (.inr (.inl res.1)), res.2)
        | _ => (.inl M_check.qRej, .stay)
    | .inr (.inr (.inr ())) =>
      match σ with
      | .leftEnd => (.inl M_check.q0, .stay)
      | _ => (.inr (.inr (.inr ())), .left)
  q0 := .inl M_check.q0
  tau0 := .inr (.inr ())
  qAcc := .inr (.inr (.inl M_exit.qAcc))
  qRej := .inl M_check.qRej
  hAccNeRej := by intro h; cases h

private theorem repeatUntilExit_q0 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] [DecidableEq Q₂] {k₁ k₂ : ℕ}
    (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M_check.repeatUntilExit M_exit).q0 = .inl M_check.q0 := rfl

private theorem repeatUntilExit_qAcc {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] [DecidableEq Q₂] {k₁ k₂ : ℕ}
    (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M_check.repeatUntilExit M_exit).qAcc = .inr (.inr (.inl M_exit.qAcc)) := rfl

private theorem repeatUntilExit_qRej {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] [DecidableEq Q₁] [DecidableEq Q₂] {k₁ k₂ : ℕ}
    (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) :
    (M_check.repeatUntilExit M_exit).qRej = .inl M_check.qRej := rfl

private theorem loop_kraus_sum_eq {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (op₁ op₂ : SelectiveQuantumOp k T) (h : op₁ = op₂) (τ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin op₁.numKraus, op₁.kraus τ j * ρ * (op₁.kraus τ j)ᴴ) =
      ∑ j : Fin op₂.numKraus, op₂.kraus τ j * ρ * (op₂.kraus τ j)ᴴ := by
  subst h; rfl

private theorem loop_idOp_kraus_sum {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T] (τ₀ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ₀ j * ρ *
        ((SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ₀ j)ᴴ) = ρ := by
  change ∑ _j : Fin 1, _ = ρ
  simp [SelectiveQuantumOp.idOp]

private theorem loop_idOp_kraus_sum_ne {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    {τ₀ τ : T} (hτ : τ ≠ τ₀) (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ j * ρ *
        ((SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ j)ᴴ) = 0 := by
  change ∑ _j : Fin 1, _ = 0
  simp [SelectiveQuantumOp.idOp, hτ]

/-- Single-round step operator on `repeatUntilExit`'s ensemble space: identical to `stepOp`,
except that `(.inr (.inr (.inr ())), 0)` exits into the loop outflow instead of re-entering
`(.inl M_check.q0, 0)`. -/
@[expose] noncomputable def stepRoundOp {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂)
    (w : List Γ) (E : TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length) :
    TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length :=
  fun c' =>
    (if c'.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
        c'.1 = (M_check.repeatUntilExit M_exit).qRej then E c' else 0) +
    ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length,
      if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
          (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0
      else
        let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = c' then
            ∑ j : Fin op.numKraus, op.kraus τ j * E c * (op.kraus τ j)ᴴ
          else 0

theorem stepRoundOp_add {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (E₁ E₂ : TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length) :
    stepRoundOp M_check M_exit w (E₁ + E₂) =
      stepRoundOp M_check M_exit w E₁ + stepRoundOp M_check M_exit w E₂ := by
  funext c'
  simp only [stepRoundOp, Pi.add_apply]
  have h1 : (if c'.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
        c'.1 = (M_check.repeatUntilExit M_exit).qRej then E₁ c' + E₂ c' else 0) =
      (if c'.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
        c'.1 = (M_check.repeatUntilExit M_exit).qRej then E₁ c' else 0) +
      (if c'.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
        c'.1 = (M_check.repeatUntilExit M_exit).qRej then E₂ c' else 0) := by
    split_ifs <;> simp
  rw [h1]
  have h2 : ∀ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length,
      (if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
          (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0 else
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = c' then
            ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).numKraus,
              ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j *
                (E₁ c + E₂ c) *
                (((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ
          else 0) =
      (if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
          (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0 else
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = c' then
            ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).numKraus,
              ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j * E₁ c *
                (((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ
          else 0) +
      (if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
          (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0 else
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = c' then
            ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).numKraus,
              ((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j * E₂ c *
                (((M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)).kraus τ j)ᴴ
          else 0) := by
    intro c
    split_ifs
    · simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_add, Matrix.add_mul]
      · simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib]
  abel

theorem stepRoundOp_smul {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (a : ℂ) (E : TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length) :
    stepRoundOp M_check M_exit w (a • E) = a • stepRoundOp M_check M_exit w E := by
  funext c'
  simp only [stepRoundOp, Pi.smul_apply, smul_add, Finset.smul_sum]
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

theorem stepRoundOp_sum {α Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (S : Finset α)
    (f : α → TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length) :
    stepRoundOp M_check M_exit w (∑ a ∈ S, f a) =
      ∑ a ∈ S, stepRoundOp M_check M_exit w (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext c'; simp [stepRoundOp]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stepRoundOp_add, ih]

/-- Single-round ensemble evolution starting from `initEnsemble`. -/
@[expose] noncomputable def round0At {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂)
    (w : List Γ) : ℕ → TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length
  | 0 => (M_check.repeatUntilExit M_exit).initEnsemble w.length
  | t + 1 => stepRoundOp M_check M_exit w (round0At M_check M_exit w t)

theorem round0At_posSemidef {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length) :
    (round0At M_check M_exit w t c).PosSemidef := by
  induction t generalizing c with
  | zero =>
    unfold round0At initEnsemble
    split_ifs
    · exact zeroDensity_posSemidef _
    · exact Matrix.PosSemidef.zero
  | succ t ih =>
    unfold round0At stepRoundOp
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

/-- `stepOp` of `repeatUntilExit` equals `stepRoundOp` plus scalar feedback from
`(.inr (.inr (.inr ())), 0)` into `initEnsemble`. -/
theorem repeatUntilExit_stepOp_eq {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (E : TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length)
    (hrew0 : ∃ r : ℝ, E (.inr (.inr (.inr ())), ⟨0, by omega⟩) =
      (r : ℂ) • zeroDensity (max k₁ k₂)) :
    (M_check.repeatUntilExit M_exit).stepOp w E =
      stepRoundOp M_check M_exit w E +
      ((E (.inr (.inr (.inr ())), ⟨0, by omega⟩)).trace.re : ℂ) •
        (M_check.repeatUntilExit M_exit).initEnsemble w.length := by
  obtain ⟨r, hr⟩ := hrew0
  funext c'
  unfold stepOp stepRoundOp
  simp only [Pi.add_apply, Pi.smul_apply, add_assoc]
  congr 1
  let c0 : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length := (.inr (.inr (.inr ())), ⟨0, by omega⟩)
  let inner : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
      Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ := fun c =>
    let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
    ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
      if (M_check.repeatUntilExit M_exit).nextCfg w c τ = c' then
        ∑ j : Fin op.numKraus, op.kraus τ j * E c * (op.kraus τ j)ᴴ
      else 0
  change (∑ c, if c.1 = _ ∨ c.1 = _ then 0 else inner c) =
    (∑ c, if c.1 = _ ∨ c.1 = _ ∨ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0 else inner c) +
    _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
  have hc0_round : (if c0.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
      c0.1 = (M_check.repeatUntilExit M_exit).qRej ∨
      (c0.1 = .inr (.inr (.inr ())) ∧ c0.2.val = 0) then 0 else inner c0) = 0 := by
    simp only [c0, true_and, or_true, ↓reduceIte]
  rw [hc0_round, zero_add]
  have hrest : ∀ c ∈ Finset.univ.erase c0,
      (if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej then 0 else inner c) =
      (if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
          c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
          (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0 else inner c) := by
    intro c hc
    have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
    have hnot : ¬ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) := by
      rintro ⟨h1, h2⟩; exact hne (Prod.ext h1 (Fin.ext h2))
    simp only [hnot, or_false]
  rw [Finset.sum_congr rfl hrest, add_comm]
  congr 1
  have hnh0 : ¬ ((c0.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
      c0.1 = (M_check.repeatUntilExit M_exit).qRej)) := by
    simp [c0, repeatUntilExit]
  simp only [hnh0, ↓reduceIte, inner, c0]
  have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inr ())))
      (inputTapeAt w ⟨0, by omega⟩) = SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
  have h0 : inputTapeAt w 0 = .leftEnd := inputTapeAt_zero w
  have hnc : (M_check.repeatUntilExit M_exit).nextCfg w
      (.inr (.inr (.inr ())), ⟨0, by omega⟩) (.inr (.inr ())) =
      (.inl M_check.q0, ⟨0, by omega⟩) := by
    simp [nextCfg, repeatUntilExit, h0, HeadDir.moveFinClamp, HeadDir.moveFin?]
  rw [Finset.sum_eq_single (.inr (.inr ()))]
  · rw [hnc, loop_kraus_sum_eq _ _ hdQ, loop_idOp_kraus_sum, hr]
    simp only [initEnsemble, initCfg, repeatUntilExit_q0, Matrix.trace_smul, trace_zeroDensity,
      smul_eq_mul, mul_one, Complex.ofReal_re]
    by_cases hc : c' = (.inl M_check.q0, 0)
    · simp [hc]
    · have hc' : (.inl M_check.q0, (0 : Fin (w.length + 2))) ≠ c' := Ne.symm hc
      simp [hc, hc']
  · intro τ _ hτ
    split_ifs
    · exact loop_kraus_sum_eq _ _ hdQ τ _ ▸ loop_idOp_kraus_sum_ne hτ _
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Driven single-round evolution for a scalar arrival sequence `a : ℕ → ℝ`. -/
@[expose] noncomputable def drivenRound0 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂)
    (w : List Γ) (a : ℕ → ℝ) (t : ℕ) :
    TwoWayQFAEnsemble (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) (max k₁ k₂) w.length :=
  ∑ s ∈ Finset.range (t + 1), (a s : ℂ) • round0At M_check M_exit w (t - s)

theorem drivenRound0_succ {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂)
    (w : List Γ) (a : ℕ → ℝ) (t : ℕ) :
    drivenRound0 M_check M_exit w a (t + 1) =
      stepRoundOp M_check M_exit w (drivenRound0 M_check M_exit w a t) +
      (a (t + 1) : ℂ) • (M_check.repeatUntilExit M_exit).initEnsemble w.length := by
  unfold drivenRound0
  rw [Finset.sum_range_succ, stepRoundOp_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : t + 1 - s = (t - s) + 1 := by omega
    rw [hsub, round0At, stepRoundOp_smul]
  · simp [round0At]

/-! ### Exact single-round analysis of `round0At` -/

@[expose] noncomputable def roundInflow1 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (pos : Fin (w.length + 2)) : ℝ :=
  (round0At M_check M_exit w t (.inl M_check.qAcc, pos)).trace.re

@[expose] noncomputable def roundArrival1 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (s : ℕ) : ℝ :=
  ∑ pos : Fin (w.length + 2),
    if pos.val + 2 ≤ s then roundInflow1 M_check M_exit w (s - pos.val - 2) pos else 0

@[expose] noncomputable def roundInflow2 {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) (pos : Fin (w.length + 2)) : ℝ :=
  (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qRej)), pos)).trace.re

/-- Direct characterization of `round0At` across all four stages (`M_check`, `rewind1`,
`M_exit`, `rewind2`). -/
theorem round0At_structure {Q₁ Q₂ Γ T₁ T₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype T₁] [Fintype T₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq T₁] [DecidableEq T₂]
    {k₁ k₂ : ℕ} (M_check : TwoWayQFA Q₁ Γ T₁ k₁) (M_exit : TwoWayQFA Q₂ Γ T₂ k₂) (w : List Γ)
    (t : ℕ) :
    (∀ (q₁ : Q₁) (pos : Fin (w.length + 2)), q₁ ≠ M_check.qAcc → q₁ ≠ M_check.qRej →
      round0At M_check M_exit w t (.inl q₁, pos) =
        embedDensity (le_max_left k₁ k₂) (M_check.ensembleAt w t (q₁, pos))) ∧
    (∀ (pos : Fin (w.length + 2)),
      embedDensity (le_max_left k₁ k₂) (M_check.ensembleAt w t (M_check.qAcc, pos)) =
        ∑ s ∈ Finset.range (t + 1), round0At M_check M_exit w s (.inl M_check.qAcc, pos)) ∧
    (∀ (pos : Fin (w.length + 2)),
      round0At M_check M_exit w t (.inr (.inl ()), pos) =
        ((∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow1 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 : ℝ) : ℂ) •
          zeroDensity (max k₁ k₂)) ∧
    (∀ (q₂ : Q₂) (pos : Fin (w.length + 2)), q₂ ≠ M_exit.qRej →
      round0At M_check M_exit w t (.inr (.inr (.inl q₂)), pos) =
        embedDensity (le_max_right k₁ k₂)
          (M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t (q₂, pos))) ∧
    (∀ (pos : Fin (w.length + 2)),
      embedDensity (le_max_right k₁ k₂)
        (M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t (M_exit.qRej, pos)) =
        ∑ s ∈ Finset.range (t + 1),
          round0At M_check M_exit w s (.inr (.inr (.inl M_exit.qRej)), pos)) ∧
    (∀ (pos : Fin (w.length + 2)),
      round0At M_check M_exit w t (.inr (.inr (.inr ())), pos) =
        ((∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t then
            roundInflow2 M_check M_exit w (t - (p.val - pos.val + 1)) p else 0 : ℝ) : ℂ) •
          zeroDensity (max k₁ k₂)) := by
  -- Helper: sum splitting across the 4 state sectors of `Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit`.
  have hre : ∀ (f : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
        Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ),
      ∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length, f c =
        (∑ d : TwoWayQFACfg Q₁ w.length, f (.inl d.1, d.2)) +
        (∑ p : Fin (w.length + 2), f (.inr (.inl ()), p)) +
        (∑ d : TwoWayQFACfg Q₂ w.length, f (.inr (.inr (.inl d.1)), d.2)) +
        (∑ p : Fin (w.length + 2), f (.inr (.inr (.inr ())), p)) := by
    intro f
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
    rw [Fintype.sum_equiv e f (fun s => f (e.symm s))
      (fun c => congrArg f (e.symm_apply_apply c).symm)]
    simp only [Fintype.sum_sum_type, e, Equiv.coe_fn_symm_mk, add_assoc]
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q₁ pos _ _
      rw [round0At, ensembleAt, initEnsemble, initEnsemble, initCfg, initCfg, repeatUntilExit_q0]
      by_cases hc : (q₁, pos) = (M_check.q0, ⟨0, by omega⟩)
      · have hc' : ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit), pos) = (.inl M_check.q0, ⟨0, by omega⟩) :=
          Prod.ext (congrArg Sum.inl (Prod.mk.inj hc).1) (Prod.mk.inj hc).2
        simp only [hc, hc', ↓reduceIte, embedDensity_zeroDensity]
      · have hc' : ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit), pos) ≠ (.inl M_check.q0, ⟨0, by omega⟩) := by
          intro h
          have h' := Prod.mk.inj h
          exact hc (Prod.ext (Sum.inl.inj h'.1) h'.2)
        simp only [hc, hc', ↓reduceIte, embedDensity_zero]
    · intro pos
      rw [Finset.range_one, Finset.sum_singleton, round0At, ensembleAt, initEnsemble, initEnsemble,
        initCfg, initCfg, repeatUntilExit_q0]
      by_cases hc : (M_check.qAcc, pos) = (M_check.q0, ⟨0, by omega⟩)
      · have hc' : ((.inl M_check.qAcc : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit), pos) =
            (.inl M_check.q0, ⟨0, by omega⟩) :=
          Prod.ext (congrArg Sum.inl (Prod.mk.inj hc).1) (Prod.mk.inj hc).2
        simp only [hc, hc', ↓reduceIte, embedDensity_zeroDensity]
      · have hc' : ((.inl M_check.qAcc : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit), pos) ≠
            (.inl M_check.q0, ⟨0, by omega⟩) := by
          intro h
          have h' := Prod.mk.inj h
          exact hc (Prod.ext (Sum.inl.inj h'.1) h'.2)
        simp only [hc, hc', ↓reduceIte, embedDensity_zero]
    · intro pos
      have h0 : round0At M_check M_exit w 0 (.inr (.inl ()), pos) = 0 := by
        simp [round0At, initEnsemble, initCfg, repeatUntilExit_q0]
      rw [h0]
      have hs0 : (∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ 0 then
            roundInflow1 M_check M_exit w (0 - (p.val - pos.val + 1)) p else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp
      rw [hs0, Complex.ofReal_zero, zero_smul]
    · intro q₂ pos _
      have h0 : round0At M_check M_exit w 0 (.inr (.inr (.inl q₂)), pos) = 0 := by
        simp [round0At, initEnsemble, initCfg, repeatUntilExit_q0]
      have ha0 : roundArrival1 M_check M_exit w 0 = 0 := by
        unfold roundArrival1; exact Finset.sum_eq_zero fun p _ => by simp
      rw [h0, drivenEnsemble_zero, ha0, Complex.ofReal_zero, zero_smul, Pi.zero_apply,
        embedDensity_zero]
    · intro pos
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have h0 : round0At M_check M_exit w 0 (.inr (.inr (.inl M_exit.qRej)), pos) = 0 := by
        simp [round0At, initEnsemble, initCfg, repeatUntilExit_q0]
      have ha0 : roundArrival1 M_check M_exit w 0 = 0 := by
        unfold roundArrival1; exact Finset.sum_eq_zero fun p _ => by simp
      rw [h0, drivenEnsemble_zero, ha0, Complex.ofReal_zero, zero_smul, Pi.zero_apply,
        embedDensity_zero]
    · intro pos
      have h0 : round0At M_check M_exit w 0 (.inr (.inr (.inr ())), pos) = 0 := by
        simp [round0At, initEnsemble, initCfg, repeatUntilExit_q0]
      rw [h0]
      have hs0 : (∑ p : Fin (w.length + 2),
          if pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ 0 then
            roundInflow2 M_check M_exit w (0 - (p.val - pos.val + 1)) p else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp
      rw [hs0, Complex.ofReal_zero, zero_smul]
  | succ t ih =>
    obtain ⟨ih_q1, ih_acc1, ih_rew1, ih_q2, ih_rej2, ih_rew2⟩ := ih
    -- Reusable helper: `stepRoundOp` applied to `round0At t` at target `c'` for each of the 4
    -- sectors.
    -- 1. Sector `Q₁` (`q₁ ≠ qRej`): receives transitions ONLY from `Q₁ \ {qAcc, qRej}`!
    have hQ1_in : ∀ (q₁ : Q₁) (pos : Fin (w.length + 2)), q₁ ≠ M_check.qRej →
        (∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length,
          if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
              c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
              (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then (0 : Matrix _ _ ℂ)
          else
            let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inl q₁, pos) then
                ∑ j : Fin op.numKraus,
                  op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
              else 0) =
        embedDensity (le_max_left k₁ k₂)
          (∑ d : TwoWayQFACfg Q₁ w.length,
            if d.1 = M_check.qAcc ∨ d.1 = M_check.qRej then 0
            else
              let op := M_check.deltaQ d.1 (inputTapeAt w d.2)
              ∑ τ₁ : T₁,
                if M_check.nextCfg w d τ₁ = (q₁, pos) then
                  ∑ j : Fin op.numKraus, op.kraus τ₁ j * M_check.ensembleAt w t d * (op.kraus τ₁ j)ᴴ
                else 0) := by
      intro q₁ pos hnr
      let inner : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
          Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ := fun c =>
        let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inl q₁, pos) then
            ∑ j : Fin op.numKraus,
              op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
          else 0
      change (∑ c, if c.1 = _ ∨ c.1 = _ ∨ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0
        else inner c) = _
      rw [hre]
      have hz2 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ p.val = 0) then
            0 else inner (.inr (.inl ()), p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
            false_or, false_and, ↓reduceIte, inner]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), p) τ ≠
              (.inl q₁, pos) := by
            intro h; have h1 := congrArg Prod.fst h
            dsimp only [nextCfg, repeatUntilExit] at h1
            cases hσ : inputTapeAt w p <;> rw [hσ] at h1 <;> cases h1
          simp only [hne, ↓reduceIte]
      have hz3 : ∑ d : TwoWayQFACfg Q₂ w.length,
          (if (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                d.2.val = 0) then
            0 else inner (.inr (.inr (.inl d.1)), d.2)) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)), d.2) τ ≠
                (.inl q₁, pos) := by
              intro h; have h1 := congrArg Prod.fst h
              by_cases hr : d.1 = M_exit.qRej
              · simp [nextCfg, repeatUntilExit, hr] at h1
              · rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> simp [nextCfg, repeatUntilExit, hr] at h1
                · exact hnr h1.symm
                · exact hnr h1.symm
            simp only [hne, ↓reduceIte]
      have hz4 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                p.val = 0) then
            0 else inner (.inr (.inr (.inr ())), p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
              hp0, and_false, false_or, ↓reduceIte, inner]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne_le : inputTapeAt w p ≠ .leftEnd := by
              unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inr ())), p) τ ≠
                (.inl q₁, pos) := by
              intro h; have h1 := congrArg Prod.fst h
              dsimp only [nextCfg, repeatUntilExit] at h1
              cases hσ : inputTapeAt w p with
              | leftEnd => exact hne_le hσ
              | sym _ => rw [hσ] at h1; cases h1
              | rightEnd => rw [hσ] at h1; cases h1
            simp only [hne, ↓reduceIte]
      rw [hz2, hz3, hz4, add_zero, add_zero, add_zero, embedDensity_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases ha : d.1 = M_check.qAcc
      · simp only [ha, true_or, ↓reduceIte, embedDensity_zero, repeatUntilExit_qAcc,
          repeatUntilExit_qRej, reduceCtorEq, Sum.inl.injEq, M_check.hAccNeRej, false_and,
          false_or, inner]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inl M_check.qAcc, d.2) τ ≠
            (.inl q₁, pos) := by
          intro h; have := congrArg Prod.fst h; simp [nextCfg, repeatUntilExit] at this
        simp only [hne, ↓reduceIte]
      · by_cases hr : d.1 = M_check.qRej
        · simp [hr, repeatUntilExit_qRej, embedDensity_zero]
        · simp only [ha, hr, or_self, ↓reduceIte, repeatUntilExit_qAcc, repeatUntilExit_qRej,
            reduceCtorEq, Sum.inl.injEq, false_and, inner]
          rw [embedDensity_sum, Fintype.sum_sum_type]
          have hzr : ∑ τr : T₂ ⊕ Unit,
              (if (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) (.inr τr) =
                (.inl q₁, pos) then
                ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ (.inl d.1)
                  (inputTapeAt w d.2)).numKraus,
                  ((M_check.repeatUntilExit M_exit).deltaQ (.inl d.1)
                    (inputTapeAt w d.2)).kraus (.inr τr) j *
                    round0At M_check M_exit w t (.inl d.1, d.2) *
                    (((M_check.repeatUntilExit M_exit).deltaQ (.inl d.1)
                      (inputTapeAt w d.2)).kraus (.inr τr) j)ᴴ
              else 0) = 0 :=
            Finset.sum_eq_zero fun τr _ => by
              have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) (.inr τr) ≠
                  (.inl q₁, pos) := by
                intro h
                have h1 := congrArg Prod.fst h; simp [nextCfg, repeatUntilExit, ha] at h1
                exact hnr h1.symm
              simp only [hne, ↓reduceIte]
          rw [hzr, add_zero]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) (.inl τ₁) =
              (.inl q₁, pos) ↔ M_check.nextCfg w d τ₁ = (q₁, pos) := by
            simp [nextCfg, repeatUntilExit, ha, Prod.mk.injEq]
          simp only [hnc]
          split_ifs
          · have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inl d.1) (inputTapeAt w d.2) =
                ((M_check.deltaQ d.1 (inputTapeAt w d.2)).embedQubits
                  (le_max_left k₁ k₂)).mapOutcome .inl := by
              simp [repeatUntilExit, ha]
            rw [loop_kraus_sum_eq _ _ hdQ, mapOutcome_conj_inj Sum.inl_injective,
              Finset.sum_eq_single τ₁]
            · simp only [↓reduceIte, SelectiveQuantumOp.embedQubits, ih_q1 d.1 d.2 ha hr]
              rw [embedDensity_sum]
              exact Finset.sum_congr rfl fun j _ => liftQubitMatrix_conj_embedDensity _ _ _
            · intro τ' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [embedDensity_zero]
    -- 2. Sector `Q₂` (`q₂ : Q₂`, any!): receives transitions from `Q₂ \ {qAcc, qRej}` + `(rewind1,
    -- 0)`!
    have hQ2_in : ∀ (q₂ : Q₂) (pos : Fin (w.length + 2)),
        (∑ c : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length,
          if c.1 = (M_check.repeatUntilExit M_exit).qAcc ∨
              c.1 = (M_check.repeatUntilExit M_exit).qRej ∨
              (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then (0 : Matrix _ _ ℂ)
          else
            let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
            ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
              if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inr (.inr (.inl q₂)), pos) then
                ∑ j : Fin op.numKraus,
                  op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
              else 0) =
        embedDensity (le_max_right k₁ k₂)
          (∑ d : TwoWayQFACfg Q₂ w.length,
            if d.1 = M_exit.qAcc ∨ d.1 = M_exit.qRej then 0
            else
              let op := M_exit.deltaQ d.1 (inputTapeAt w d.2)
              ∑ τ₂ : T₂,
                if M_exit.nextCfg w d τ₂ = (q₂, pos) then
                  ∑ j : Fin op.numKraus,
                    op.kraus τ₂ j * M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t d *
                      (op.kraus τ₂ j)ᴴ
                else 0) +
        (if (q₂, pos) = M_exit.initCfg w.length then
          (roundArrival1 M_check M_exit w (t + 1) : ℂ) • zeroDensity (max k₁ k₂)
         else 0) := by
      intro q₂ pos
      let inner2 : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
          Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ := fun c =>
        let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inr (.inr (.inl q₂)), pos) then
            ∑ j : Fin op.numKraus,
              op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
          else 0
      change (∑ c, if c.1 = _ ∨ c.1 = _ ∨ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0
        else inner2 c) = _
      rw [hre]
      have hz1 : ∑ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ d.2.val = 0) then
            0 else inner2 (.inl d.1, d.2)) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, reduceCtorEq, false_and, or_false]
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) τ ≠
                (.inr (.inr (.inl q₂)), pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, repeatUntilExit] at h1
              split_ifs at h1
              · cases h1
              · rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
            simp [hne]
      have hz4 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                p.val = 0) then
            0 else inner2 (.inr (.inr (.inr ())), p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
              hp0, and_false, false_or, ↓reduceIte, inner2]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne_le : inputTapeAt w p ≠ .leftEnd := by
              unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inr ())), p) τ ≠
                (.inr (.inr (.inl q₂)), pos) := by
              intro h; have h1 := congrArg Prod.fst h
              dsimp only [nextCfg, repeatUntilExit] at h1
              cases hσ : inputTapeAt w p with
              | leftEnd => exact hne_le hσ
              | sym _ => rw [hσ] at h1; cases h1
              | rightEnd => rw [hσ] at h1; cases h1
            simp only [hne, ↓reduceIte]
      rw [hz1, hz4, zero_add, add_zero, add_comm, embedDensity_sum]
      congr 1
      · refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hda : d.1 = M_exit.qAcc
        · simp [hda, repeatUntilExit_qAcc, embedDensity_zero]
        · by_cases hdr : d.1 = M_exit.qRej
          · simp only [hdr, or_true, ↓reduceIte, embedDensity_zero, repeatUntilExit_qAcc,
              repeatUntilExit_qRej, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
              M_exit.hAccNeRej.symm, false_and, false_or, inner2]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl M_exit.qRej)),
                d.2) τ ≠ (.inr (.inr (.inl q₂)), pos) := by
              intro h; have := congrArg Prod.fst h; simp [nextCfg, repeatUntilExit] at this
            simp only [hne, ↓reduceIte]
          · simp only [hda, hdr, or_self, ↓reduceIte, repeatUntilExit_qAcc, repeatUntilExit_qRej,
              reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, false_and, inner2]
            rw [embedDensity_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
            have hzl : ∑ τ₁ : T₁,
                (if (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                    d.2) (.inl τ₁) = (.inr (.inr (.inl q₂)), pos) then
                  ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                    (inputTapeAt w d.2)).numKraus,
                    ((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                      (inputTapeAt w d.2)).kraus (.inl τ₁) j *
                      round0At M_check M_exit w t (.inr (.inr (.inl d.1)), d.2) *
                      (((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                        (inputTapeAt w d.2)).kraus (.inl τ₁) j)ᴴ
                else 0) = 0 :=
              Finset.sum_eq_zero fun τ₁ _ => by
                have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                    d.2) (.inl τ₁) ≠ (.inr (.inr (.inl q₂)), pos) := by
                  intro h; have := congrArg Prod.fst h; simp [nextCfg, repeatUntilExit, hdr] at this
                simp only [hne, ↓reduceIte]
            have hzr : ∑ u : Unit,
                (if (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                    d.2) (.inr (.inr u)) = (.inr (.inr (.inl q₂)), pos) then
                  ∑ j : Fin ((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                    (inputTapeAt w d.2)).numKraus,
                    ((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                      (inputTapeAt w d.2)).kraus (.inr (.inr u)) j *
                      round0At M_check M_exit w t (.inr (.inr (.inl d.1)), d.2) *
                      (((M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                        (inputTapeAt w d.2)).kraus (.inr (.inr u)) j)ᴴ
                else 0) = 0 :=
              Finset.sum_eq_zero fun _ _ => by
                have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                    d.2) (.inr (.inr ())) ≠ (.inr (.inr (.inl q₂)), pos) := by
                  intro h; have := congrArg Prod.fst h; simp [nextCfg, repeatUntilExit, hdr] at this
                simp only [hne, ↓reduceIte]
            rw [hzl, hzr, zero_add, add_zero]
            refine Finset.sum_congr rfl fun τ₂ _ => ?_
            have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                d.2) (.inr (.inl τ₂)) = (.inr (.inr (.inl q₂)), pos) ↔
                M_exit.nextCfg w d τ₂ = (q₂, pos) := by
              simp [nextCfg, repeatUntilExit, hdr, Prod.mk.injEq]
            simp only [hnc]
            split_ifs
            · have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl d.1)))
                  (inputTapeAt w d.2) =
                  ((M_exit.deltaQ d.1 (inputTapeAt w d.2)).embedQubits
                    (le_max_right k₁ k₂)).mapOutcome (.inr ∘ .inl) := by
                simp [repeatUntilExit, hdr]
              rw [loop_kraus_sum_eq _ _ hdQ,
                mapOutcome_conj_inj (g := Sum.inr ∘ Sum.inl)
                  (fun a b hab => Sum.inl.inj (Sum.inr.inj hab)),
                Finset.sum_eq_single τ₂]
              · simp only [Function.comp_apply, ↓reduceIte, SelectiveQuantumOp.embedQubits,
                  ih_q2 d.1 d.2 hdr]
                rw [embedDensity_sum]
                exact Finset.sum_congr rfl fun j _ => liftQubitMatrix_conj_embedDensity _ _ _
              · intro τ' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [embedDensity_zero]
      · -- `rewind1` contribution: solely from `p = 0`!
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (w.length + 2))]
        · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
            false_and, false_or, ↓reduceIte, inner2]
          have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inl ()))
              (inputTapeAt w ⟨0, by omega⟩) = SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
          have h0 : inputTapeAt w 0 = .leftEnd := inputTapeAt_zero w
          have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), ⟨0, by omega⟩)
              (.inr (.inr ())) = (.inr (.inr (.inl M_exit.q0)), ⟨0, by omega⟩) := by
            simp [nextCfg, repeatUntilExit, h0, HeadDir.moveFinClamp, HeadDir.moveFin?]
          rw [Finset.sum_eq_single (.inr (.inr ()))]
          · rw [hnc, loop_kraus_sum_eq _ _ hdQ, loop_idOp_kraus_sum]
            have hiff : ((.inr (.inr (.inl M_exit.q0)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit),
                (⟨0, by omega⟩ : Fin (w.length + 2))) =
                (.inr (.inr (.inl q₂)), pos) ↔ (q₂, pos) = M_exit.initCfg w.length := by
              simp only [initCfg, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq]; tauto
            simp only [hiff]
            split_ifs
            · rw [ih_rew1 ⟨0, by omega⟩]
              congr 1; norm_cast; unfold roundArrival1
              refine Finset.sum_congr rfl fun p _ => ?_
              simp only [Fin.le_iff_val_le_val]
              by_cases hc : p.val + 2 ≤ t + 1
              · simp only [eq_true (show 0 ≤ p.val ∧ p.val - 0 + 1 ≤ t by omega),
                  eq_true hc, ↓reduceIte]
                rw [show t - (p.val - 0 + 1) = t + 1 - p.val - 2 by omega]
              · simp only [eq_false (show ¬ (0 ≤ p.val ∧ p.val - 0 + 1 ≤ t) by omega),
                  eq_false hc, ↓reduceIte]
            · rfl
          · intro τ _ hτ
            split_ifs
            · exact loop_kraus_sum_eq _ _ hdQ τ _ ▸ loop_idOp_kraus_sum_ne hτ _
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
            false_and, false_or, ↓reduceIte, inner2]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hp0 : p.val ≠ 0 := fun h => hp (Fin.ext h)
          have hne_le : inputTapeAt w p ≠ .leftEnd := by
            unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
          have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), p) τ ≠
              (.inr (.inr (.inl q₂)), pos) := by
            intro h; have h1 := congrArg Prod.fst h; dsimp only [nextCfg, repeatUntilExit] at h1
            cases hσ : inputTapeAt w p with
            | leftEnd => exact hne_le hσ
            | sym _ => rw [hσ] at h1; cases h1
            | rightEnd => rw [hσ] at h1; cases h1
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- 3. Rewind helper for `rewind1` and `rewind2`!
    -- Now assemble all 6 conjuncts!
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q₁ pos ha hr
      change stepRoundOp M_check M_exit w (round0At M_check M_exit w t) (.inl q₁, pos) = _
      unfold stepRoundOp
      have hnh : ¬ ((.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inl q₁ : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej) := by
        simp [repeatUntilExit_qAcc, repeatUntilExit_qRej, hr]
      simp only [hnh, ↓reduceIte, zero_add]
      have := hQ1_in q₁ pos hr
      dsimp only at this
      rw [this]
      change _ = embedDensity (le_max_left k₁ k₂)
        (M_check.stepOp w (M_check.ensembleAt w t) (q₁, pos))
      unfold stepOp
      have hnh1 : ¬ (q₁ = M_check.qAcc ∨ q₁ = M_check.qRej) := by tauto
      simp only [hnh1, ↓reduceIte, zero_add]
    · intro pos
      rw [Finset.sum_range_succ, ← ih_acc1 pos]
      change embedDensity (le_max_left k₁ k₂)
          (M_check.stepOp w (M_check.ensembleAt w t) (M_check.qAcc, pos)) =
        embedDensity (le_max_left k₁ k₂) (M_check.ensembleAt w t (M_check.qAcc, pos)) +
        stepRoundOp M_check M_exit w (round0At M_check M_exit w t) (.inl M_check.qAcc, pos)
      unfold stepRoundOp stepOp
      have hnh : ¬ ((.inl M_check.qAcc : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
          (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inl M_check.qAcc : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej) := by
        simp [repeatUntilExit_qAcc, repeatUntilExit_qRej, M_check.hAccNeRej]
      simp only [hnh, ↓reduceIte, zero_add, true_or, embedDensity_add]
      have := hQ1_in M_check.qAcc pos M_check.hAccNeRej
      dsimp only at this
      rw [this]
    · -- `rewind1`: exact same 2-predecessor calculation as `seq_rewind_and_phase2`!
      intro pos
      change stepRoundOp M_check M_exit w (round0At M_check M_exit w t) (.inr (.inl ()), pos) = _
      unfold stepRoundOp
      have hnh : ¬ ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
          (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej) := by
        simp [repeatUntilExit]
      simp only [hnh, ↓reduceIte, zero_add]
      let innerR1 : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
          Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ := fun c =>
        let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inr (.inl ()), pos) then
            ∑ j : Fin op.numKraus,
              op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
          else 0
      change (∑ c, if c.1 = _ ∨ c.1 = _ ∨ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0
        else innerR1 c) = _
      rw [hre]
      have hz3 : ∑ d : TwoWayQFACfg Q₂ w.length,
          (if (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                d.2.val = 0) then
            0 else innerR1 (.inr (.inr (.inl d.1)), d.2)) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)), d.2) τ ≠
                (.inr (.inl ()), pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, repeatUntilExit] at h1
              split_ifs at h1
              · cases h1
              · rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
            simp [hne]
      have hz4 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                p.val = 0) then
            0 else innerR1 (.inr (.inr (.inr ())), p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
              hp0, and_false, false_or, ↓reduceIte, innerR1]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne_le : inputTapeAt w p ≠ .leftEnd := by
              unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inr ())), p) τ ≠
                (.inr (.inl ()), pos) := by
              intro h; have h1 := congrArg Prod.fst h; dsimp only [nextCfg, repeatUntilExit] at h1
              cases hσ : inputTapeAt w p with
              | leftEnd => exact hne_le hσ
              | sym _ => rw [hσ] at h1; cases h1
              | rightEnd => rw [hσ] at h1; cases h1
            simp only [hne, ↓reduceIte]
      rw [hz3, hz4, add_zero, add_zero]
      have hfrom1 : ∑ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ d.2.val = 0) then
            0 else innerR1 (.inl d.1, d.2)) =
          (roundInflow1 M_check M_exit w t pos : ℂ) • zeroDensity (max k₁ k₂) := by
        rw [Finset.sum_eq_single (M_check.qAcc, pos)]
        · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, reduceCtorEq,
            Sum.inl.injEq, M_check.hAccNeRej, false_and, false_or, ↓reduceIte, innerR1]
          have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inl M_check.qAcc)
              (inputTapeAt w pos) = SelectiveQuantumOp.resetZero (.inr (.inr ())) := by
            simp [repeatUntilExit]
          have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inl M_check.qAcc, pos)
              (.inr (.inr ())) = (.inr (.inl ()), pos) := by
            simp [nextCfg, repeatUntilExit, HeadDir.moveFinClamp, HeadDir.moveFin?]
          rw [Finset.sum_eq_single (.inr (.inr ()))]
          · rw [hnc, loop_kraus_sum_eq _ _ hdQ, resetZero_conj]
            simp only [↓reduceIte]
            have him : (round0At M_check M_exit w t (.inl M_check.qAcc, pos)).trace.im = 0 :=
              posSemidef_trace_im_eq_zero (round0At_posSemidef M_check M_exit w t _)
            have htr : (round0At M_check M_exit w t (.inl M_check.qAcc, pos)).trace =
                (roundInflow1 M_check M_exit w t pos : ℂ) := Complex.ext rfl (by simpa using him)
            rw [htr]
          · intro τ _ hτ
            split_ifs
            · rw [loop_kraus_sum_eq _ _ hdQ, resetZero_conj]; simp [hτ]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, reduceCtorEq, false_and, or_false]
          split_ifs
          · rfl
          · by_cases ha : d.1 = M_check.qAcc
            · have hpos : d.2 ≠ pos := fun hp => hd (Prod.ext ha hp)
              refine Finset.sum_eq_zero fun τ _ => ?_
              simp [nextCfg, repeatUntilExit, ha, HeadDir.moveFinClamp, HeadDir.moveFin?, hpos]
            · refine Finset.sum_eq_zero fun τ _ => ?_
              have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) τ ≠
                  (.inr (.inl ()), pos) := by
                intro h; have h1 :=
                  congrArg Prod.fst h; simp only [nextCfg, repeatUntilExit, ha, ↓reduceIte] at h1
                rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
              simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfromR : ∑ p : Fin (w.length + 2),
          (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ p.val = 0) then
            0 else innerR1 (.inr (.inl ()), p)) =
          if hlt : pos.val + 1 < w.length + 2 then
            round0At M_check M_exit w t (.inr (.inl ()), ⟨pos.val + 1, hlt⟩) else 0 := by
        have hstep : ∀ p : Fin (w.length + 2),
            (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
                (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
                ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ p.val = 0) then
              0 else innerR1 (.inr (.inl ()), p)) =
            if hlt : pos.val + 1 < w.length + 2 then
              if p = ⟨pos.val + 1, hlt⟩ then round0At M_check M_exit w t (.inr (.inl ()), ⟨pos.val +
                1, hlt⟩)
              else 0 else 0 := by
          intro p
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
            false_and, false_or, ↓reduceIte, innerR1]
          have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inl ())) (inputTapeAt w p) =
              SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
          rw [Finset.sum_eq_single (.inr (.inr ()))]
          · rw [loop_kraus_sum_eq _ _ hdQ, loop_idOp_kraus_sum]
            by_cases hp0 : p.val = 0
            · have hle : inputTapeAt w p = .leftEnd := by
                rw [show p = 0 from Fin.ext hp0]; exact inputTapeAt_zero w
              have hne : ∀ hlt : pos.val + 1 < w.length + 2, p ≠ ⟨pos.val + 1, hlt⟩ := fun _ h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), p)
                  (.inr (.inr ())) ≠ (.inr (.inl ()), pos) := by
                intro h; have h1 := congrArg Prod.fst h
                simp [nextCfg, repeatUntilExit, hle] at h1
              simp only [hnc, ↓reduceIte]
              split_ifs with hlt h2
              · exact absurd h2 (hne hlt)
              · rfl
              · rfl
            · have hne_le : inputTapeAt w p ≠ .leftEnd := by
                unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
              have hmv : HeadDir.left.moveFinClamp p = ⟨p.val - 1, by omega⟩ := by
                apply Fin.ext
                simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 < p.val by omega]
              have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), p)
                  (.inr (.inr ())) = (.inr (.inl ()), ⟨p.val - 1, by omega⟩) := by
                dsimp only [nextCfg, repeatUntilExit]
                cases hσ : inputTapeAt w p with
                | leftEnd => exact absurd hσ hne_le
                | sym _ => exact Prod.ext rfl hmv
                | rightEnd => exact Prod.ext rfl hmv
              rw [hnc]
              by_cases hlt : pos.val + 1 < w.length + 2
              · simp only [hlt, ↓reduceDIte]
                have hiff : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit),
                    (⟨p.val - 1, by omega⟩ : Fin (w.length + 2))) = (.inr (.inl ()), pos) ↔
                    p = ⟨pos.val + 1, hlt⟩ := by
                  simp only [Prod.mk.injEq, true_and, Fin.ext_iff]; omega
                simp only [hiff]
                split_ifs with h2
                · rw [h2]
                · rfl
              · simp only [hlt, ↓reduceDIte]
                have hne_mv : ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit),
                    (⟨p.val - 1, by omega⟩ : Fin (w.length + 2))) ≠ (.inr (.inl ()), pos) := by
                  intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega
                simp only [hne_mv, ↓reduceIte]
          · intro τ _ hτ
            split_ifs
            · exact loop_kraus_sum_eq _ _ hdQ τ _ ▸ loop_idOp_kraus_sum_ne hτ _
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep]
        split_ifs with hlt
        · rw [Finset.sum_eq_single ⟨pos.val + 1, hlt⟩]
          · simp
          · intro p _ hp; simp [hp]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp
      rw [hfrom1, hfromR]
      by_cases hlt : pos.val + 1 < w.length + 2
      · simp only [hlt, ↓reduceDIte, ih_rew1 ⟨pos.val + 1, hlt⟩, ← add_smul]
        congr 1; norm_cast
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pos)]
        simp only [le_refl, Nat.sub_self, zero_add, Nat.le_add_left, and_self, ↓reduceIte,
          Nat.add_sub_cancel]
        congr 1
        rw [← Finset.sum_subset (s₁ := Finset.univ.erase pos) (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hne_val : p.val ≠ pos.val := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
          simp only [Fin.le_iff_val_le_val]
          by_cases hc : pos.val + 1 ≤ p.val ∧ p.val - (pos.val + 1) + 1 ≤ t
          · simp only [eq_true hc,
              eq_true (show pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1 by omega), ↓reduceIte]
            rw [show t - (p.val - (pos.val + 1) + 1) = t + 1 - (p.val - pos.val + 1) by omega]
          · simp only [eq_false hc,
              eq_false (show ¬ (pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1) by omega),
              ↓reduceIte]
        · intro p _ hp; have heq : p = pos := by simpa using hp
          subst heq; simp
      · simp only [hlt, ↓reduceDIte, add_zero]
        congr 1; norm_cast
        rw [Finset.sum_eq_single pos]
        · simp
        · intro p _ hne
          have hge : ¬ pos.val ≤ p.val := by
            have hne_val : p.val ≠ pos.val := fun h => hne (Fin.ext h)
            have hp_lt := p.isLt; omega
          simp only [Fin.le_iff_val_le_val,
            eq_false (show ¬ (pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1) by omega),
            ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro q₂ pos hnr
      rw [drivenEnsemble_succ]
      simp only [Pi.add_apply, Pi.smul_apply, embedDensity_add, embedDensity_smul]
      change stepRoundOp M_check M_exit w (round0At M_check M_exit w t)
          (.inr (.inr (.inl q₂)), pos) = _
      unfold stepRoundOp
      have hacc_iff : ((.inr (.inr (.inl q₂)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
          (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inr (.inr (.inl q₂)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
            (M_check.repeatUntilExit M_exit).qRej) ↔
          (q₂ = M_exit.qAcc ∨ q₂ = M_exit.qRej) := by simp [repeatUntilExit, hnr]
      simp only [hacc_iff]
      rw [hQ2_in q₂ pos]
      have h1 : (if q₂ = M_exit.qAcc ∨ q₂ = M_exit.qRej then
            round0At M_check M_exit w t (.inr (.inr (.inl q₂)), pos) else 0) =
          embedDensity (le_max_right k₁ k₂)
            (if q₂ = M_exit.qAcc ∨ q₂ = M_exit.qRej then
              M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t (q₂, pos) else 0) := by
        split_ifs
        · exact ih_q2 q₂ pos hnr
        · simp [embedDensity_zero]
      rw [h1, ← add_assoc]
      congr 1
      · unfold stepOp; rw [embedDensity_add]
      · simp only [initEnsemble]
        split_ifs
        · rw [embedDensity_zeroDensity]
        · simp [embedDensity_zero]
    · intro pos
      rw [Finset.sum_range_succ, ← ih_rej2 pos, drivenEnsemble_succ]
      simp only [Pi.add_apply, Pi.smul_apply, embedDensity_add, embedDensity_smul]
      change _ = _ + stepRoundOp M_check M_exit w (round0At M_check M_exit w t)
        (.inr (.inr (.inl M_exit.qRej)), pos)
      unfold stepRoundOp
      have hnh : ¬ ((.inr (.inr (.inl M_exit.qRej)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
          (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inr (.inr (.inl M_exit.qRej)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
            (M_check.repeatUntilExit M_exit).qRej) := by
        simp [repeatUntilExit, M_exit.hAccNeRej.symm]
      simp only [hnh, ↓reduceIte, zero_add]
      rw [hQ2_in M_exit.qRej pos]
      have h1 : M_exit.stepOp w (M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t)
          (M_exit.qRej, pos) =
          M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t (M_exit.qRej, pos) +
          ∑ d : TwoWayQFACfg Q₂ w.length,
            if d.1 = M_exit.qAcc ∨ d.1 = M_exit.qRej then 0
            else
              let op := M_exit.deltaQ d.1 (inputTapeAt w d.2)
              ∑ τ₂ : T₂,
                if M_exit.nextCfg w d τ₂ = (M_exit.qRej, pos) then
                  ∑ j : Fin op.numKraus,
                    op.kraus τ₂ j * M_exit.drivenEnsemble w (roundArrival1 M_check M_exit w) t d *
                      (op.kraus τ₂ j)ᴴ
                else 0 := by
        unfold stepOp; simp
      rw [h1, embedDensity_add, add_assoc]
      congr 1
      congr 1
      simp only [initEnsemble]
      split_ifs
      · rw [embedDensity_zeroDensity]
      · simp [embedDensity_zero]
    · -- `rewind2`: exact same 2-predecessor calculation from `M_exit.qRej` and `rewind2`!
      intro pos
      change stepRoundOp M_check M_exit w (round0At M_check M_exit w t)
        (.inr (.inr (.inr ())), pos) = _
      unfold stepRoundOp
      have hnh : ¬ ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
          (M_check.repeatUntilExit M_exit).qAcc ∨
          (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
            (M_check.repeatUntilExit M_exit).qRej) := by
        simp [repeatUntilExit]
      simp only [hnh, ↓reduceIte, zero_add]
      let innerR2 : TwoWayQFACfg (Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) w.length →
          Matrix (QubitBasis (max k₁ k₂)) (QubitBasis (max k₁ k₂)) ℂ := fun c =>
        let op := (M_check.repeatUntilExit M_exit).deltaQ c.1 (inputTapeAt w c.2)
        ∑ τ : T₁ ⊕ T₂ ⊕ Unit,
          if (M_check.repeatUntilExit M_exit).nextCfg w c τ = (.inr (.inr (.inr ())), pos) then
            ∑ j : Fin op.numKraus,
              op.kraus τ j * round0At M_check M_exit w t c * (op.kraus τ j)ᴴ
          else 0
      change (∑ c, if c.1 = _ ∨ c.1 = _ ∨ (c.1 = .inr (.inr (.inr ())) ∧ c.2.val = 0) then 0
        else innerR2 c) = _
      rw [hre]
      have hz1 : ∑ d : TwoWayQFACfg Q₁ w.length,
          (if (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inl d.1 : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ d.2.val = 0) then
            0 else innerR2 (.inl d.1, d.2)) = 0 :=
        Finset.sum_eq_zero fun d _ => by
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, reduceCtorEq, false_and, or_false]
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inl d.1, d.2) τ ≠
                (.inr (.inr (.inr ())), pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, repeatUntilExit] at h1
              split_ifs at h1
              · cases h1
              · rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
            simp [hne]
      have hz2 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inl ()) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧ p.val = 0) then
            0 else innerR2 (.inr (.inl ()), p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
            false_and, false_or, ↓reduceIte, innerR2]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inl ()), p) τ ≠
              (.inr (.inr (.inr ())), pos) := by
            intro h; have h1 := congrArg Prod.fst h; dsimp only [nextCfg, repeatUntilExit] at h1
            cases hσ : inputTapeAt w p <;> rw [hσ] at h1 <;> cases h1
          simp only [hne, ↓reduceIte]
      rw [hz1, hz2, zero_add, zero_add]
      have hfrom2 : ∑ d : TwoWayQFACfg Q₂ w.length,
          (if (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inl d.1)) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                d.2.val = 0) then
            0 else innerR2 (.inr (.inr (.inl d.1)), d.2)) =
          (roundInflow2 M_check M_exit w t pos : ℂ) • zeroDensity (max k₁ k₂) := by
        rw [Finset.sum_eq_single (M_exit.qRej, pos)]
        · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, reduceCtorEq,
            Sum.inr.injEq, Sum.inl.injEq, M_exit.hAccNeRej.symm, false_and, false_or,
            ↓reduceIte, innerR2]
          have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inl M_exit.qRej)))
              (inputTapeAt w pos) = SelectiveQuantumOp.resetZero (.inr (.inr ())) := by
            simp [repeatUntilExit]
          have hnc : (M_check.repeatUntilExit M_exit).nextCfg w
              (.inr (.inr (.inl M_exit.qRej)), pos) (.inr (.inr ())) =
              (.inr (.inr (.inr ())), pos) := by
            simp [nextCfg, repeatUntilExit, HeadDir.moveFinClamp, HeadDir.moveFin?]
          rw [Finset.sum_eq_single (.inr (.inr ()))]
          · rw [hnc, loop_kraus_sum_eq _ _ hdQ, resetZero_conj]
            simp only [↓reduceIte]
            have him : (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qRej)),
                pos)).trace.im = 0 :=
              posSemidef_trace_im_eq_zero (round0At_posSemidef M_check M_exit w t _)
            have htr : (round0At M_check M_exit w t (.inr (.inr (.inl M_exit.qRej)), pos)).trace =
                (roundInflow2 M_check M_exit w t pos : ℂ) := Complex.ext rfl (by simpa using him)
            rw [htr]
          · intro τ _ hτ
            split_ifs
            · rw [loop_kraus_sum_eq _ _ hdQ, resetZero_conj]; simp [hτ]
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro d _ hd
          split_ifs
          · rfl
          · by_cases hr : d.1 = M_exit.qRej
            · have hpos : d.2 ≠ pos := fun hp => hd (Prod.ext hr hp)
              refine Finset.sum_eq_zero fun τ _ => ?_
              simp [nextCfg, repeatUntilExit, hr, HeadDir.moveFinClamp, HeadDir.moveFin?, hpos]
            · refine Finset.sum_eq_zero fun τ _ => ?_
              have hne : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inl d.1)),
                  d.2) τ ≠ (.inr (.inr (.inr ())), pos) := by
                intro h; have h1 :=
                  congrArg Prod.fst h; simp only [nextCfg, repeatUntilExit, hr, ↓reduceIte] at h1
                rcases τ with τ₁ | (τ₂ | ⟨⟩) <;> cases h1
              simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfromR2 : ∑ p : Fin (w.length + 2),
          (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
              (M_check.repeatUntilExit M_exit).qAcc ∨
              (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qRej ∨
              ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                p.val = 0) then
            0 else innerR2 (.inr (.inr (.inr ())), p)) =
          if hlt : pos.val + 1 < w.length + 2 then
            round0At M_check M_exit w t (.inr (.inr (.inr ())), ⟨pos.val + 1, hlt⟩) else 0 := by
        have hstep : ∀ p : Fin (w.length + 2),
            (if (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                (M_check.repeatUntilExit M_exit).qAcc ∨
                (.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) =
                  (M_check.repeatUntilExit M_exit).qRej ∨
                ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit) = .inr (.inr (.inr ())) ∧
                  p.val = 0) then
              0 else innerR2 (.inr (.inr (.inr ())), p)) =
            if hlt : pos.val + 1 < w.length + 2 then
              if p = ⟨pos.val + 1, hlt⟩ then
                round0At M_check M_exit w t (.inr (.inr (.inr ())), ⟨pos.val + 1, hlt⟩)
              else 0 else 0 := by
          intro p
          by_cases hp0 : p.val = 0
          · have hne : ∀ hlt : pos.val + 1 < w.length + 2, p ≠ ⟨pos.val + 1, hlt⟩ := fun _ h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [hp0, and_true, or_true, ↓reduceIte]
            split_ifs with hlt h2
            · exact absurd h2 (hne hlt)
            · rfl
            · rfl
          · simp only [repeatUntilExit_qAcc, repeatUntilExit_qRej, Sum.inr.injEq, reduceCtorEq,
              hp0, and_false, false_or, ↓reduceIte, innerR2]
            have hdQ : (M_check.repeatUntilExit M_exit).deltaQ (.inr (.inr (.inr ())))
                (inputTapeAt w p) = SelectiveQuantumOp.idOp (.inr (.inr ())) := rfl
            rw [Finset.sum_eq_single (.inr (.inr ()))]
            · rw [loop_kraus_sum_eq _ _ hdQ, loop_idOp_kraus_sum]
              have hne_le : inputTapeAt w p ≠ .leftEnd := by
                unfold inputTapeAt; simp only [hp0, ↓reduceDIte]; split_ifs <;> simp
              have hmv : HeadDir.left.moveFinClamp p = ⟨p.val - 1, by omega⟩ := by
                apply Fin.ext
                simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 < p.val by omega]
              have hnc : (M_check.repeatUntilExit M_exit).nextCfg w (.inr (.inr (.inr ())), p)
                  (.inr (.inr ())) = (.inr (.inr (.inr ())), ⟨p.val - 1, by omega⟩) := by
                dsimp only [nextCfg, repeatUntilExit]
                cases hσ : inputTapeAt w p with
                | leftEnd => exact absurd hσ hne_le
                | sym _ => exact Prod.ext rfl hmv
                | rightEnd => exact Prod.ext rfl hmv
              rw [hnc]
              by_cases hlt : pos.val + 1 < w.length + 2
              · simp only [hlt, ↓reduceDIte]
                have hiff : ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit),
                    (⟨p.val - 1, by omega⟩ : Fin (w.length + 2))) = (.inr (.inr (.inr ())), pos) ↔
                    p = ⟨pos.val + 1, hlt⟩ := by
                  simp only [Prod.mk.injEq, true_and, Fin.ext_iff]; omega
                simp only [hiff]
                split_ifs with h2
                · rw [h2]
                · rfl
              · simp only [hlt, ↓reduceDIte]
                have hne_mv : ((.inr (.inr (.inr ())) : Q₁ ⊕ Unit ⊕ Q₂ ⊕ Unit),
                    (⟨p.val - 1, by omega⟩ : Fin (w.length + 2))) ≠
                    (.inr (.inr (.inr ())), pos) := by
                  intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega
                simp only [hne_mv, ↓reduceIte]
            · intro τ _ hτ
              split_ifs
              · exact loop_kraus_sum_eq _ _ hdQ τ _ ▸ loop_idOp_kraus_sum_ne hτ _
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun p _ => hstep p]
        split_ifs with hlt
        · rw [Finset.sum_eq_single ⟨pos.val + 1, hlt⟩]
          · simp
          · intro p _ hp; simp [hp]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp
      rw [hfrom2, hfromR2]
      by_cases hlt : pos.val + 1 < w.length + 2
      · simp only [hlt, ↓reduceDIte, ih_rew2 ⟨pos.val + 1, hlt⟩, ← add_smul]
        congr 1; norm_cast
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pos)]
        simp only [le_refl, Nat.sub_self, zero_add, Nat.le_add_left, and_self, ↓reduceIte,
          Nat.add_sub_cancel]
        congr 1
        rw [← Finset.sum_subset (s₁ := Finset.univ.erase pos) (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hne_val : p.val ≠ pos.val := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
          simp only [Fin.le_iff_val_le_val]
          by_cases hc : pos.val + 1 ≤ p.val ∧ p.val - (pos.val + 1) + 1 ≤ t
          · simp only [eq_true hc,
              eq_true (show pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1 by omega), ↓reduceIte]
            rw [show t - (p.val - (pos.val + 1) + 1) = t + 1 - (p.val - pos.val + 1) by omega]
          · simp only [eq_false hc,
              eq_false (show ¬ (pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1) by omega),
              ↓reduceIte]
        · intro p _ hp; have heq : p = pos := by simpa using hp
          subst heq; simp
      · simp only [hlt, ↓reduceDIte, add_zero]
        congr 1; norm_cast
        rw [Finset.sum_eq_single pos]
        · simp
        · intro p _ hne
          have hge : ¬ pos.val ≤ p.val := by
            have hne_val : p.val ≠ pos.val := fun h => hne (Fin.ext h)
            have hp_lt := p.isLt; omega
          simp only [Fin.le_iff_val_le_val,
            eq_false (show ¬ (pos.val ≤ p.val ∧ p.val - pos.val + 1 ≤ t + 1) by omega),
            ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h


end TwoWayQFA

end CslibFrontier.Computability
