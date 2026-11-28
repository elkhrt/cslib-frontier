module

public import CslibFrontier.Computability.Quantum.VirtualTape
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-Pass Sector Invariant for Virtual-Tape 2QCFA Simulation

This module defines the graded virtual-step density-matrix decomposition (`passRunE`,
`passFreshAcc`, `passSimStep`) and proves the exact sector-matching invariant
`CslibFrontier.Computability.TwoWayQFA.single_pass_match` for a single virtual-tape pass of
`TwoWayQFA.sweepVirtual`.

## Main definitions

* `CslibFrontier.Computability.TwoWayQFA.passRunE`: graded density matrix reaching virtual
  configuration `(q, j)` after `u` virtual steps and `t` real steps.
* `CslibFrontier.Computability.TwoWayQFA.passFreshAcc`: fresh acceptance matrix entering `.reset`
  at virtual step `u`, real step `t`, and virtual cell `j`.
* `CslibFrontier.Computability.TwoWayQFA.passSimStep`: in-flight controller density matrix across
  `.step` configurations.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.passRunE_sum`: summing `passRunE u t c` over real steps `t`
  recovers `M_sub.ensembleAt (v r) u c`.
* `CslibFrontier.Computability.TwoWayQFA.single_pass_match`: exact characterization of
  `passEnsembleAt` on all state sectors of `SweepState`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

namespace TwoWayQFA

private theorem pass_kraus_sum_eq {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (op₁ op₂ : SelectiveQuantumOp k T) (h : op₁ = op₂) (τ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin op₁.numKraus, op₁.kraus τ j * ρ * (op₁.kraus τ j)ᴴ) =
    (∑ j : Fin op₂.numKraus, op₂.kraus τ j * ρ * (op₂.kraus τ j)ᴴ) := by
  subst h; rfl

private theorem pass_idOp_kraus_sum {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (τ₀ : T) (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ₀ j * ρ *
        ((SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ₀ j)ᴴ) = ρ := by
  change ∑ _j : Fin 1, _ = ρ; simp [SelectiveQuantumOp.idOp]

private theorem pass_idOp_kraus_sum_ne {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    {τ₀ τ : T} (h : τ ≠ τ₀) (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := k) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ j * ρ *
        ((SelectiveQuantumOp.idOp (k := k) τ₀).kraus τ j)ᴴ) = 0 := by
  change ∑ _j : Fin 1, _ = 0; simp [SelectiveQuantumOp.idOp, h]

private theorem stay_moveFinClamp {n : ℕ} (p : Fin n) :
    HeadDir.stay.moveFinClamp p = p := by
  simp [HeadDir.moveFinClamp, HeadDir.moveFin?]

/-- Fresh acceptance matrix entering `.reset` at virtual step `u`, real step `t`, cell `j`. -/
@[expose] noncomputable def passFreshAcc {Q_sub Γ' T : Type*} [Fintype Q_sub] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq T] {k : ℕ}
    (M_sub : TwoWayQFA Q_sub Γ' T k) (vr : List Γ')
    (tStep : Fin (vr.length + 2) → HeadDir → ℕ)
    (u t : ℕ) (j : Fin (vr.length + 2)) : Matrix (QubitBasis k) (QubitBasis k) ℂ :=
  (if u = 0 ∧ t = 0 ∧ j = ⟨0, by omega⟩ ∧ M_sub.q0 = M_sub.qAcc then zeroDensity k else 0) +
  ∑ q : Q_sub,
    if q = M_sub.qAcc ∨ q = M_sub.qRej ∨ t = 0 then 0
    else
      let op := M_sub.deltaQ q (inputTapeAt vr j)
      ∑ τ : T,
        if (M_sub.deltaC q (inputTapeAt vr j) τ).1 = M_sub.qAcc then
          ∑ idx : Fin op.numKraus,
            op.kraus τ idx * passRunE M_sub vr tStep u (t - 1) (q, j) * (op.kraus τ idx)ᴴ
        else 0

/-- In-flight controller density matrix across `.step` configurations. -/
@[expose] noncomputable def passSimStep {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (t : ℕ) : TwoWayQFAEnsemble (SweepState Q_sub Q_mem Q_c Γ') k w.length := fun c =>
  match c.1 with
  | .step q' m d qc =>
    if q' = M_sub.qAcc ∨ q' = M_sub.qRej then 0
    else
      ∑ j : Fin ((v r).length + 2),
        if (spec.anchor r j).1 = m then
          ∑ s ∈ Finset.range (tStep j d),
            if (V.stepCtrl m d).stateAt w (spec.anchor r j).2 s = .inl (qc, c.2) ∧ s + 1 ≤ t then
              ∑ q : Q_sub,
                if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
                else
                  let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                  ∑ τ : T,
                    if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 1),
                        ∑ idx : Fin op.numKraus,
                          op.kraus τ idx * passRunE M_sub (v r) tStep u (t - 1 - s) (q, j) *
                            (op.kraus τ idx)ᴴ
                    else 0
            else 0
        else 0
  | _ => 0

private theorem pass_step_into_run_pull {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (t : ℕ) (q : Q_sub) (m : Q_mem) (σ : TapeSym Γ') (pos : Fin (w.length + 2))
    (hqh : ¬ (q = M_sub.qAcc ∨ q = M_sub.qRej)) (ms : Q_mem) (d : HeadDir) :
    (∑ qc : Q_c, ∑ px : Fin (w.length + 2),
      (if (V.stepCtrl ms d).delta qc (inputTapeAt w px) = .inr (m, σ) ∧ True ∧
        px = pos then
        passSimStep M_sub V w spec r tStep t (.step q ms d qc, px) else 0)) =
    ∑ j₀ : Fin ((v r).length + 2),
      if (spec.anchor r j₀).1 = ms ∧
         (spec.anchor r (d.moveFinClamp j₀)).1 = m ∧
         inputTapeAt (v r) (d.moveFinClamp j₀) = σ ∧
         (spec.anchor r (d.moveFinClamp j₀)).2 = pos ∧
         1 + tStep j₀ d ≤ t + 1 then
        ∑ qx : Q_sub,
          if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
          else
            let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
            ∑ τ : T,
              if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
                ∑ u ∈ Finset.range (t + 1),
                  ∑ idx : Fin op.numKraus,
                    op.kraus τ idx * passRunE M_sub (v r) tStep u (t + 1 - (1 + tStep j₀ d))
                      (qx, j₀) * (op.kraus τ idx)ᴴ
              else 0
      else 0 := by
  let runE := passRunE M_sub (v r) tStep
  let simStep := passSimStep M_sub V w spec r tStep
  change (∑ qc : Q_c, ∑ px : Fin (w.length + 2),
      (if (V.stepCtrl ms d).delta qc (inputTapeAt w px) = .inr (m, σ) ∧ True ∧
        px = pos then
        simStep t (.step q ms d qc, px) else 0)) = _
  have hcol_px : ∀ qc : Q_c, (∑ px : Fin (w.length + 2),
      (if (V.stepCtrl ms d).delta qc (inputTapeAt w px) = .inr (m, σ) ∧ True ∧
        px = pos then
        simStep t (.step q ms d qc, px) else 0)) =
      if (V.stepCtrl ms d).delta qc (inputTapeAt w pos) = .inr (m, σ) then
        simStep t (.step q ms d qc, pos) else 0 := fun qc => by
    rw [Finset.sum_eq_single pos]
    · simp
    · intro px _ hpx; simp [hpx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_congr rfl fun qc _ => hcol_px qc).trans ?_
  simp only [simStep, passSimStep, hqh, ↓reduceIte]
  let stepBody (j₀ : Fin ((v r).length + 2)) (s : ℕ) :
      Matrix (QubitBasis k) (QubitBasis k) ℂ :=
    ∑ qx : Q_sub,
      if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
      else
        let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
        ∑ τ : T,
          if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
            ∑ u ∈ Finset.range (t + 1),
              ∑ idx : Fin op.numKraus,
                op.kraus τ idx * runE u (t - 1 - s) (qx, j₀) * (op.kraus τ idx)ᴴ
          else 0
  have hpush : ∀ qc : Q_c,
      (if (V.stepCtrl ms d).delta qc (inputTapeAt w pos) = .inr (m, σ) then
        ∑ j₀ : Fin ((v r).length + 2), if (spec.anchor r j₀).1 = ms then
          ∑ s ∈ Finset.range (tStep j₀ d),
            if (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 s = .inl (qc, pos) ∧
              s + 1 ≤ t then stepBody j₀ s else 0
        else 0 else 0) =
      ∑ j₀ : Fin ((v r).length + 2), if (spec.anchor r j₀).1 = ms then
        ∑ s ∈ Finset.range (tStep j₀ d),
          if (V.stepCtrl ms d).delta qc (inputTapeAt w pos) = .inr (m, σ) ∧
             (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 s = .inl (qc, pos) ∧
               s + 1 ≤ t then stepBody j₀ s else 0
      else 0 := fun qc => by split_ifs with h1 <;> simp [h1]
  refine (Finset.sum_congr rfl fun qc _ => hpush qc).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  by_cases hm : (spec.anchor r j₀).1 = ms
  · simp only [hm, true_and, ↓reduceIte]
    rw [Finset.sum_comm]
    have hfin := htStep_fin j₀ d
    rw [hm] at hfin
    have hlast : ∃ qc₀,
        (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 (tStep j₀ d - 1) =
          .inl (qc₀, (spec.anchor r (d.moveFinClamp j₀)).2) ∧
        (V.stepCtrl ms d).delta qc₀
          (inputTapeAt w (spec.anchor r (d.moveFinClamp j₀)).2) =
          .inr ((spec.anchor r (d.moveFinClamp j₀)).1,
            inputTapeAt (v r) (d.moveFinClamp j₀)) := by
      have hlt := hfin.2.1 (tStep j₀ d - 1) (by have := hfin.1; omega)
      cases hst : (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 (tStep j₀ d - 1) with
      | inr _ => rw [hst] at hlt; simp at hlt
      | inl qp =>
        have hnext := hfin.2.2
        have heq : tStep j₀ d = (tStep j₀ d - 1) + 1 := by have := hfin.1; omega
        rw [heq, TapeController.stateAt, hst, TapeController.stepState] at hnext
        cases hd : (V.stepCtrl ms d).delta qp.1 (inputTapeAt w qp.2) with
        | inl _ => rw [hd] at hnext; simp at hnext
        | inr res =>
          rw [hd] at hnext
          have hp : res = ((spec.anchor r (d.moveFinClamp j₀)).1,
                inputTapeAt (v r) (d.moveFinClamp j₀)) ∧
              qp.2 = (spec.anchor r (d.moveFinClamp j₀)).2 := by
            have h1 := Sum.inr.inj hnext
            exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
          exact ⟨qp.1, by rw [← hp.2], by rw [← hp.2, hd, hp.1]⟩
    obtain ⟨qc₀, hqc₀_st, hqc₀_d⟩ := hlast
    rw [Finset.sum_eq_single (tStep j₀ d - 1)]
    · rw [Finset.sum_eq_single qc₀]
      · have hsub : t - 1 - (tStep j₀ d - 1) = t + 1 - (1 + tStep j₀ d) := by
          have := hfin.1; omega
        have hle : tStep j₀ d - 1 + 1 ≤ t ↔ 1 + tStep j₀ d ≤ t + 1 := by
          have := hfin.1; omega
        by_cases hp : (spec.anchor r (d.moveFinClamp j₀)).2 = pos
        · rw [← hp, hqc₀_st, hqc₀_d]
          dsimp only [stepBody, runE]
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, hle, hsub, and_assoc]
        · have hne_st : (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2
              (tStep j₀ d - 1) ≠ .inl (qc₀, pos) := by
            rw [hqc₀_st]; intro h; cases h; exact hp rfl
          simp [hne_st, hp]
      · intro qc _ hqc
        have hne_st : (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 (tStep j₀ d - 1) ≠
            .inl (qc, pos) := by rw [hqc₀_st]; intro h; cases h; exact hqc rfl
        simp [hne_st]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s hs hne_s
      have hs_lt : s + 1 < tStep j₀ d := by have := Finset.mem_range.mp hs; omega
      refine Finset.sum_eq_zero fun qc _ => ?_
      by_cases hst : (V.stepCtrl ms d).stateAt w (spec.anchor r j₀).2 s = .inl (qc, pos)
      · have hleft := hfin.2.1 (s + 1) hs_lt
        rw [TapeController.stateAt, hst, TapeController.stepState] at hleft
        have hnd : (V.stepCtrl ms d).delta qc (inputTapeAt w pos) ≠ .inr (m, σ) := by
          intro hd; rw [hd] at hleft; simp at hleft
        simp [hnd]
      · simp [hst]
    · intro h; exact absurd (Finset.mem_range.mpr (by have := hfin.1; omega)) h
  · simp [hm]

private theorem pass_step_into_run {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) (t : ℕ)
    (ih_step : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .step _ _ _ _ => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = passSimStep M_sub V w spec r tStep t c)
    (ih_dead : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .init _ | .next _ _ | .acc => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = 0)
    (q : Q_sub) (m : Q_mem) (σ : TapeSym Γ') (pos : Fin (w.length + 2)) :
    let runE := passRunE M_sub (v r) tStep
    passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (.run q m σ, pos) =
    if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
    else
      ∑ j₀ : Fin ((v r).length + 2), ∑ d : HeadDir,
        if (spec.anchor r (d.moveFinClamp j₀)).1 = m ∧
           inputTapeAt (v r) (d.moveFinClamp j₀) = σ ∧
           (spec.anchor r (d.moveFinClamp j₀)).2 = pos ∧
           1 + tStep j₀ d ≤ t + 1 then
          ∑ qx : Q_sub,
            if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
            else
              let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
              ∑ τ : T,
                if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
                  ∑ u ∈ Finset.range (t + 1),
                    ∑ idx : Fin op.numKraus,
                      op.kraus τ idx * runE u (t + 1 - (1 + tStep j₀ d)) (qx, j₀) *
                        (op.kraus τ idx)ᴴ
                else 0
        else 0 := by
  intro runE
  change passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t) (.run q m σ, pos) = _
  unfold passStepOp
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  let eStep : (Q_sub × Q_mem × HeadDir × Q_c × Fin (w.length + 2)) →
      TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
    fun x => (.step x.1 x.2.1 x.2.2.1 x.2.2.2.1, x.2.2.2.2)
  have honly : ∀ x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
       else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = (.run q m σ, pos) then
           ∑ idx : Fin op.numKraus,
             op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
         else 0) =
      match x.1 with
      | .step q' ms d qc =>
        if (V.stepCtrl ms d).delta qc (inputTapeAt w x.2) = .inr (m, σ) ∧ q' = q ∧
          x.2 = pos then
          passSimStep M_sub V w spec r tStep t x
        else 0
      | _ => 0 := by
    intro x
    rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', ms, d, qc⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
    · simp [ih_dead (.init qc, px) trivial]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) τ ≠ (.run q m σ, pos) := by
        intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
        cases τ with
        | none => cases h1
        | some _ => dsimp only at h1; split_ifs at h1
      simp [hne]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih_step _ trivial, Finset.sum_eq_single none]
      · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step q' ms d qc) (inputTapeAt w px) =
            SelectiveQuantumOp.idOp none := rfl
        rw [pass_kraus_sum_eq _ _ hdQ, pass_idOp_kraus_sum]
        cases hd : (V.stepCtrl ms d).delta qc (inputTapeAt w px) with
        | inl qd =>
          have hne : (M_sub.sweepVirtual V).nextCfg w (.step q' ms d qc, px) none ≠
              (.run q m σ, pos) := by
            intro h; have h1 := congrArg Prod.fst h
            simp only [nextCfg, sweepVirtual, hd] at h1; cases h1
          simp [hne]
        | inr mσ =>
          have hnc : (M_sub.sweepVirtual V).nextCfg w (.step q' ms d qc, px) none =
              (.run q' mσ.1 mσ.2, px) := by
            simp only [nextCfg, sweepVirtual, hd, stay_moveFinClamp]
          rw [hnc]
          have hiff : ((SweepState.run q' mσ.1 mσ.2 : SweepState Q_sub Q_mem Q_c Γ'), px) =
              (.run q m σ, pos) ↔ (mσ = (m, σ) ∧ q' = q ∧ px = pos) := by
            cases mσ; simp only [Prod.mk.injEq, SweepState.run.injEq]; tauto
          simp only [hiff, Sum.inr.injEq]
      · intro τ _ hτ
        split_ifs
        · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step q' ms d qc) (inputTapeAt w px) =
              SelectiveQuantumOp.idOp none := rfl
          exact pass_kraus_sum_eq _ _ hdQ τ _ ▸ pass_idOp_kraus_sum_ne hτ _
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
    · simp [ih_dead (.next mx qc, px) trivial]
    · simp
    · simp
  refine (Finset.sum_congr rfl fun x _ => honly x).trans ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.image eStep) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ hab => by
      rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
      have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
      cases h1; subst h2; rfl)]
    simp only [Fintype.sum_prod_type, eStep]
    rw [Finset.sum_eq_single q]
    · by_cases hqh : q = M_sub.qAcc ∨ q = M_sub.qRej
      · simp only [hqh, ↓reduceIte]
        refine Finset.sum_eq_zero fun ms _ => Finset.sum_eq_zero fun d _ =>
          Finset.sum_eq_zero fun qc _ => Finset.sum_eq_zero fun px _ => ?_
        simp [passSimStep, hqh]
      · simp only [hqh, ↓reduceIte]
        dsimp only [runE]
        refine Eq.trans
          (Finset.sum_congr rfl fun ms _ => Finset.sum_congr rfl fun d _ =>
            pass_step_into_run_pull M_sub V w spec r tStep htStep_fin t q m σ pos hqh ms d) ?_
        conv_lhs => arg 2; ext ms; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single (spec.anchor r j₀).1]
        · simp
        · intro ms _ hms; simp [Ne.symm hms]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro q' _ hq'; simp [hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', ms, d, qc⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩ <;> try rfl
    exfalso; exact hx (Finset.mem_image.mpr ⟨(q', ms, d, qc, px), Finset.mem_univ _, rfl⟩)

private theorem pass_step_into_step_part_step {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) (t : ℕ)
    (hrunE_lt : ∀ u t' c, t' < u → passRunE M_sub (v r) tStep u t' c = 0)
    (ih_step : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .step _ _ _ _ => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = passSimStep M_sub V w spec r tStep t c)
    (q' : Q_sub) (m : Q_mem) (d : HeadDir) (qc : Q_c) (pos : Fin (w.length + 2))
    (hqh : ¬ (q' = M_sub.qAcc ∨ q' = M_sub.qRej)) :
    let runE := passRunE M_sub (v r) tStep
    let eStep : (Q_sub × Q_mem × HeadDir × Q_c × Fin (w.length + 2)) →
        TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
      fun x => (.step x.1 x.2.1 x.2.2.1 x.2.2.2.1, x.2.2.2.2)
    ∑ x : Q_sub × Q_mem × HeadDir × Q_c × Fin (w.length + 2),
      (if (match (eStep x).1 with | .reset _ | .acc | .rej => true | _ => false) then
        (0 : Matrix _ _ ℂ)
       else let op := (M_sub.sweepVirtual V).deltaQ (eStep x).1 (inputTapeAt w (eStep x).2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eStep x) τ =
           (.step q' m d qc, pos) then
           ∑ idx : Fin op.numKraus,
             op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t (eStep x) * (op.kraus τ idx)ᴴ
         else 0) =
      ∑ j : Fin ((v r).length + 2),
        if (spec.anchor r j).1 = m then
          ∑ s ∈ Finset.range (tStep j d - 1),
            if (V.stepCtrl m d).stateAt w (spec.anchor r j).2 (s + 1) = .inl (qc, pos) ∧
                (s + 1) + 1 ≤ t + 1 then
              ∑ qx : Q_sub,
                if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
                else
                  let op := M_sub.deltaQ qx (inputTapeAt (v r) j)
                  ∑ τ : T,
                    if M_sub.deltaC qx (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 2),
                        ∑ idx : Fin op.numKraus,
                          op.kraus τ idx * runE u (t - 1 - s) (qx, j) * (op.kraus τ idx)ᴴ
                    else 0
            else 0
        else 0 := by
  intro runE eStep
  have hcol : ∀ (qs : Q_sub) (ms : Q_mem) (ds : HeadDir) (qcs : Q_c) (px : Fin (w.length + 2)),
      (if (match (eStep (qs, ms, ds, qcs, px)).1 with
          | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
       else let op := (M_sub.sweepVirtual V).deltaQ (eStep (qs, ms, ds, qcs, px)).1
              (inputTapeAt w px)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eStep (qs, ms, ds, qcs, px)) τ =
             (.step q' m d qc, pos) then
           ∑ idx : Fin op.numKraus,
             op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t (eStep (qs, ms, ds, qcs, px)) *
               (op.kraus τ idx)ᴴ
         else 0) =
      if qs = q' ∧ ms = m ∧ ds = d ∧
          (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos) then
        passSimStep M_sub V w spec r tStep t (.step q' m d qcs, px)
      else 0 := by
    intro qs ms ds qcs px
    simp only [eStep, Bool.false_eq_true, ↓reduceIte]
    rw [ih_step _ trivial, Finset.sum_eq_single none]
    · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step qs ms ds qcs) (inputTapeAt w px) =
          SelectiveQuantumOp.idOp none := rfl
      rw [pass_kraus_sum_eq _ _ hdQ, pass_idOp_kraus_sum]
      cases hd : (V.stepCtrl ms ds).delta qcs (inputTapeAt w px) with
      | inl qd =>
        have hnc : (M_sub.sweepVirtual V).nextCfg w (.step qs ms ds qcs, px) none =
            (.step qs ms ds qd.1, qd.2.moveFinClamp px) := by
          simp only [nextCfg, sweepVirtual, hd]
        rw [hnc]
        by_cases h3 : qs = q' ∧ ms = m ∧ ds = d
        · rcases h3 with ⟨rfl, rfl, rfl⟩
          simp only [TapeController.stepState, hd, true_and, Sum.inl.injEq,
            Prod.mk.injEq, SweepState.step.injEq]
        · have hne : ((SweepState.step qs ms ds qd.1 : SweepState Q_sub Q_mem Q_c Γ'),
              qd.2.moveFinClamp px) ≠ (.step q' m d qc, pos) := fun h => h3 (by
            have := congrArg Prod.fst h; cases this; exact ⟨rfl, rfl, rfl⟩)
          have h3' : ¬(qs = q' ∧ ms = m ∧ ds = d ∧
              (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos)) :=
            fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩
          simp only [h3', hne, ↓reduceIte]
      | inr mσ =>
        have hne : (M_sub.sweepVirtual V).nextCfg w (.step qs ms ds qcs, px) none ≠
            (.step q' m d qc, pos) := by
          intro h; have h1 := congrArg Prod.fst h
          simp only [nextCfg, sweepVirtual, hd] at h1; cases h1
        by_cases h3 : qs = q' ∧ ms = m ∧ ds = d
        · rcases h3 with ⟨rfl, rfl, rfl⟩
          simp [TapeController.stepState, hd, hne]
        · have h3' : ¬(qs = q' ∧ ms = m ∧ ds = d ∧
              (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos)) :=
            fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩
          simp only [h3', hne, ↓reduceIte]
    · intro τ _ hτ
      split_ifs
      · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step qs ms ds qcs)
            (inputTapeAt w px) = SelectiveQuantumOp.idOp none := rfl
        exact pass_kraus_sum_eq _ _ hdQ τ _ ▸ pass_idOp_kraus_sum_ne hτ _
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun qs _ => Finset.sum_congr rfl fun ms _ =>
    Finset.sum_congr rfl fun ds _ => Finset.sum_congr rfl fun qcs _ =>
    Finset.sum_congr rfl fun px _ => hcol qs ms ds qcs px).trans ?_
  rw [Finset.sum_eq_single q']
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single d]
      · simp only [true_and, passSimStep, hqh, ↓reduceIte]
        let stepBody (j : Fin ((v r).length + 2)) (s : ℕ) :
            Matrix (QubitBasis k) (QubitBasis k) ℂ :=
          ∑ qx : Q_sub,
            if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
            else
              let op := M_sub.deltaQ qx (inputTapeAt (v r) j)
              ∑ τ : T,
                if M_sub.deltaC qx (inputTapeAt (v r) j) τ = (q', d) then
                  ∑ u ∈ Finset.range (t + 1),
                    ∑ idx : Fin op.numKraus,
                      op.kraus τ idx * runE u (t - 1 - s) (qx, j) * (op.kraus τ idx)ᴴ
                else 0
        have hpush : ∀ qcs px,
            (if (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos) then
              ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (tStep j d),
                  if (V.stepCtrl m d).stateAt w (spec.anchor r j).2 s = .inl (qcs, px) ∧
                    s + 1 ≤ t then stepBody j s else 0
              else 0 else 0) =
            ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
              ∑ s ∈ Finset.range (tStep j d),
                if (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos) ∧
                   (V.stepCtrl m d).stateAt w (spec.anchor r j).2 s = .inl (qcs, px) ∧
                     s + 1 ≤ t then stepBody j s else 0
            else 0 := fun qcs px => by split_ifs with h1 <;> simp [h1]
        refine (Finset.sum_congr rfl fun qcs _ => Finset.sum_congr rfl fun px _ =>
          hpush qcs px).trans ?_
        conv_lhs => arg 2; ext qcs; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hm : (spec.anchor r j).1 = m
        · simp only [hm, ↓reduceIte]
          conv_lhs => arg 2; ext px; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          have hfin := htStep_fin j d
          rw [hm] at hfin
          have htpos : 1 ≤ tStep j d := hfin.1
          have hrng : tStep j d = (tStep j d - 1) + 1 := by omega
          conv_lhs => rw [hrng, Finset.sum_range_succ]
          have hlast0 : ∑ qcs : Q_c, ∑ px : Fin (w.length + 2),
              (if (V.stepCtrl m d).stepState w (.inl (qcs, px)) = .inl (qc, pos) ∧
                  (V.stepCtrl m d).stateAt w (spec.anchor r j).2 (tStep j d - 1) =
                    .inl (qcs, px) ∧
                  tStep j d - 1 + 1 ≤ t then stepBody j (tStep j d - 1) else 0) = 0 := by
            refine Finset.sum_eq_zero fun qcs _ => Finset.sum_eq_zero fun px _ => ?_
            by_cases hst : (V.stepCtrl m d).stateAt w (spec.anchor r j).2 (tStep j d - 1) =
                .inl (qcs, px)
            · have hdone := hfin.2.2
              rw [hrng, TapeController.stateAt, hst] at hdone
              rw [hdone]; simp
            · simp [hst]
          rw [hlast0, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_lt : s < tStep j d - 1 := Finset.mem_range.mp hs
          have hleft := hfin.2.1 s (by omega)
          cases hst : (V.stepCtrl m d).stateAt w (spec.anchor r j).2 s with
          | inr _ => rw [hst] at hleft; simp at hleft
          | inl qp =>
            rw [Finset.sum_eq_single qp.1]
            · rw [Finset.sum_eq_single qp.2]
              · have hnext : (V.stepCtrl m d).stateAt w (spec.anchor r j).2 (s + 1) =
                    (V.stepCtrl m d).stepState w (.inl qp) := by
                  rw [TapeController.stateAt, hst]
                rw [← hnext]
                have hle : s + 1 ≤ t ↔ (s + 1) + 1 ≤ t + 1 := by omega
                simp only [true_and, hle]
                split_ifs
                · refine Finset.sum_congr rfl fun qx _ => ?_
                  split_ifs
                  · rfl
                  · refine Finset.sum_congr rfl fun τ _ => ?_
                    split_ifs
                    · rw [Finset.sum_range_succ (n := t + 1)]
                      have hz : ∑ idx : Fin (M_sub.deltaQ qx (inputTapeAt (v r) j)).numKraus,
                          (M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx *
                            runE (t + 1) (t - 1 - s) (qx, j) *
                            ((M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx)ᴴ = 0 := by
                        rw [show runE (t + 1) (t - 1 - s) (qx, j) = 0 from
                          hrunE_lt (t + 1) (t - 1 - s) (qx, j) (by omega)]; simp
                      rw [hz, add_zero]
                    · rfl
                · rfl
              · intro px _ hpx
                have hne : (Sum.inl qp :
                    (Q_c × Fin (w.length + 2)) ⊕ (Q_mem × TapeSym Γ') × Fin (w.length + 2)) ≠
                    .inl (qp.1, px) := fun h => hpx (congrArg Prod.snd (Sum.inl.inj h)).symm
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro qcs _ hqcs
              refine Finset.sum_eq_zero fun px _ => ?_
              have hne : (Sum.inl qp :
                  (Q_c × Fin (w.length + 2)) ⊕ (Q_mem × TapeSym Γ') × Fin (w.length + 2)) ≠
                  .inl (qcs, px) := fun h => hqcs (congrArg Prod.fst (Sum.inl.inj h)).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hm]
      · intro ds _ hds; simp [hds]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ms _ hms; simp [hms]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro qs _ hqs; simp [hqs]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pass_step_into_step {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (m₀ : Q_mem) (pos₀ : Fin (w.length + 2)) (t : ℕ)
    (hrunE_zero_of_halt : ∀ u t c, (c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej) →
      passRunE M_sub (v r) tStep u t c = 0)
    (hrunE_lt : ∀ u t c, t < u → passRunE M_sub (v r) tStep u t c = 0)
    (ih_run : ∀ q j,
      passEnsembleAt M_sub V w m₀ pos₀ t
        (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2) =
      ∑ u ∈ Finset.range (t + 1), passRunE M_sub (v r) tStep u t (q, j))
    (ih_run0 : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .run _ _ _ => True | _ => False) →
      (∀ q j, c ≠ (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2)) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = 0)
    (ih_step : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .step _ _ _ _ => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = passSimStep M_sub V w spec r tStep t c)
    (ih_dead : ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .init _ | .next _ _ | .acc => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c = 0) :
    ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .step _ _ _ _ => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ (t + 1) c =
        passSimStep M_sub V w spec r tStep (t + 1) c := by
  let runE := passRunE M_sub (v r) tStep
  let simStep := passSimStep M_sub V w spec r tStep
  intro c hc
  rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
    pos⟩ <;> try exact False.elim hc
  change passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t) (.step q' m d qc, pos) = _
  unfold passStepOp
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  -- Helper: split incoming sum into `.run` (anchored) and `.step`!
  have hstep_from_run : ∀ x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match x.1 with | .run _ _ _ => True | _ => False) →
      (if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
       else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
         ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ = (.step q' m d qc, pos) then
           ∑ idx : Fin op.numKraus,
             op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
         else 0) =
      if q' = M_sub.qAcc ∨ q' = M_sub.qRej then 0
      else match x.1 with
        | .run qx mx σx =>
          if mx = m ∧ x.2 = pos ∧ qc = (V.stepCtrl m d).qStart then
            let op := M_sub.deltaQ qx σx
            ∑ τ : T, if M_sub.deltaC qx σx τ = (q', d) then
              ∑ idx : Fin op.numKraus,
                op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
            else 0
          else 0
        | _ => 0 := by
    intro x hx
    rcases x with ⟨_ | ⟨qx, mx, σx⟩ | _ | _ | _ | _ | _, px⟩ <;> try exact False.elim hx
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Fintype.sum_option]
    have hnone_ne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) none ≠
      (.step q' m d qc, pos) := by
      intro h; cases (congrArg Prod.fst h)
    simp only [hnone_ne, ↓reduceIte, zero_add]
    by_cases hqh : q' = M_sub.qAcc ∨ q' = M_sub.qRej
    · simp only [hqh, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) (some τ) ≠
        (.step q' m d qc, pos) := by
        intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
        split_ifs at h1 with ha hr
        cases h1; rcases hqh with h | h <;> contradiction
      simp [hne]
    · simp only [hqh, ↓reduceIte]
      by_cases hcond : mx = m ∧ px = pos ∧ qc = (V.stepCtrl m d).qStart
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        simp only [true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have hiff : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) (some τ) =
          (.step q' mx d (V.stepCtrl mx d).qStart, px) ↔
            M_sub.deltaC qx σx τ = (q', d) := by
          simp only [nextCfg, sweepVirtual, Prod.mk.injEq]
          constructor
          · intro h
            have h1 := h.1; split_ifs at h1 with ha hr
            cases h1; exact Prod.ext rfl rfl
          · intro h
            have h1 : (M_sub.deltaC qx σx τ).1 = q' := congrArg Prod.fst h
            have h2 : (M_sub.deltaC qx σx τ).2 = d := congrArg Prod.snd h
            have hna : q' ≠ M_sub.qAcc := by tauto
            have hnr : q' ≠ M_sub.qRej := by tauto
            simp only [h1, h2, hna, hnr, ↓reduceIte, stay_moveFinClamp, and_self]
        by_cases hδ : M_sub.deltaC qx σx τ = (q', d)
        · simp only [hδ, hiff.mpr hδ, ↓reduceIte]
          have hdQ : (M_sub.sweepVirtual V).deltaQ (.run qx mx σx) (inputTapeAt w px) =
              (M_sub.deltaQ qx σx).mapOutcome some := rfl
          rw [pass_kraus_sum_eq _ _ hdQ, mapOutcome_conj_inj (Option.some_injective T),
            Finset.sum_eq_single τ]
          · simp only [↓reduceIte]
          · intro τ' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hδ, mt hiff.mp hδ, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) (some τ) ≠
          (.step q' m d qc, pos) := by
          intro h; apply hcond
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          simp only [nextCfg, sweepVirtual] at h1 h2
          split_ifs at h1 h2; simp only [stay_moveFinClamp] at h2; cases h1; exact ⟨rfl, h2, rfl⟩
        simp [hne]
  -- Partition total sum into `.run` + `.step`!
  let eRun : (Q_sub × Fin ((v r).length + 2)) →
      TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
    fun x => (.run x.1 (spec.anchor r x.2).1 (inputTapeAt (v r) x.2), (spec.anchor r x.2).2)
  let eStep : (Q_sub × Q_mem × HeadDir × Q_c × Fin (w.length + 2)) →
      TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
    fun x => (.step x.1 x.2.1 x.2.2.1 x.2.2.2.1, x.2.2.2.2)
  have hrun_plus_step :
      (∑ x : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
        if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
        else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
          ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ =
            (.step q' m d qc, pos) then
            ∑ idx : Fin op.numKraus,
              op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
          else 0) =
      (∑ x ∈ Finset.univ.image eRun,
        if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
        else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
          ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ =
            (.step q' m d qc, pos) then
            ∑ idx : Fin op.numKraus,
              op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
          else 0) +
      (∑ x ∈ Finset.univ.image eStep,
        if (match x.1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
        else let op := (M_sub.sweepVirtual V).deltaQ x.1 (inputTapeAt w x.2)
          ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w x τ =
            (.step q' m d qc, pos) then
            ∑ idx : Fin op.numKraus,
              op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t x * (op.kraus τ idx)ᴴ
          else 0) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
      cases (congrArg Prod.fst h2))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    rcases x with ⟨qcx | ⟨qx, mx, σx⟩ | ⟨qs, ms, ds, qcs⟩ | mx | ⟨mx, qcx⟩ | _ | _, px⟩
    · simp [ih_dead (.init qcx, px) trivial]
    · have h0 : passEnsembleAt M_sub V w m₀ pos₀ t (.run qx mx σx, px) = 0 :=
        ih_run0 _ trivial fun q j h => hx (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(q, j), Finset.mem_univ _, h.symm⟩))
      simp [h0]
    · exfalso; exact hx (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(qs, ms, ds, qcs, px), Finset.mem_univ _, rfl⟩))
    · simp
    · simp [ih_dead (.next mx qcx, px) trivial]
    · simp
    · simp
  refine hrun_plus_step.trans ?_
  -- Simplify the `eRun` sum (gives `s = 0` term of `simStep (t + 1)`)!
  have heRun_inj : Function.Injective eRun := fun a b h => by
    have h1 := SweepState.run.inj (Prod.mk.inj h).1
    have h2 : (spec.anchor r a.2).2 = (spec.anchor r b.2).2 := (Prod.mk.inj h).2
    exact Prod.ext h1.1 (spec.anchor_inj r (Prod.ext h1.2.1 h2))
  have heStep_inj : Function.Injective eStep := fun a b h => by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    cases h1; subst h2; rfl
  rw [Finset.sum_image (fun a _ b _ h => heRun_inj h),
    Finset.sum_image (fun a _ b _ h => heStep_inj h)]
  by_cases hqh : q' = M_sub.qAcc ∨ q' = M_sub.qRej
  · simp only [passSimStep, hqh, ↓reduceIte]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · refine Finset.sum_eq_zero fun x _ => ?_
      have h := hstep_from_run (eRun x) trivial
      dsimp only [eRun] at h ⊢
      rw [h]; simp [hqh]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rcases x with ⟨qs, ms, ds, qcs, px⟩
      simp only [eStep, Bool.false_eq_true, ↓reduceIte]
      rw [ih_step _ trivial, Finset.sum_eq_single none]
      · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step qs ms ds qcs) (inputTapeAt w px) =
            SelectiveQuantumOp.idOp none := rfl
        rw [pass_kraus_sum_eq _ _ hdQ, pass_idOp_kraus_sum]
        cases hd : (V.stepCtrl ms ds).delta qcs (inputTapeAt w px) with
        | inl qd =>
          have hnc : (M_sub.sweepVirtual V).nextCfg w (.step qs ms ds qcs, px) none =
              (.step qs ms ds qd.1, qd.2.moveFinClamp px) := by
            simp only [nextCfg, sweepVirtual, hd]
          rw [hnc]
          by_cases hqs : qs = q'
          · subst hqs; simp [passSimStep, hqh]
          · have hne : ((SweepState.step qs ms ds qd.1 : SweepState Q_sub Q_mem Q_c Γ'),
                qd.2.moveFinClamp px) ≠ (.step q' m d qc, pos) := fun h => hqs (by
              have := congrArg Prod.fst h; cases this; rfl)
            simp only [hne, ↓reduceIte]
        | inr mσ =>
          have hne : (M_sub.sweepVirtual V).nextCfg w (.step qs ms ds qcs, px) none ≠
              (.step q' m d qc, pos) := by
            intro h; have h1 := congrArg Prod.fst h
            simp only [nextCfg, sweepVirtual, hd] at h1; cases h1
          simp only [hne, ↓reduceIte]
      · intro τ _ hτ
        split_ifs
        · have hdQ : (M_sub.sweepVirtual V).deltaQ (.step qs ms ds qcs) (inputTapeAt w px) =
              SelectiveQuantumOp.idOp none := rfl
          exact pass_kraus_sum_eq _ _ hdQ τ _ ▸ pass_idOp_kraus_sum_ne hτ _
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [passSimStep, hqh, ↓reduceIte]
    -- Evaluate the `eRun` part (`s = 0` term) and the `eStep` part (`s' ≥ 1` terms)!
    have hpart_run : ∑ x : Q_sub × Fin ((v r).length + 2),
        (if (match (eRun x).1 with | .reset _ | .acc | .rej => true | _ => false) then
          (0 : Matrix _ _ ℂ)
         else let op := (M_sub.sweepVirtual V).deltaQ (eRun x).1 (inputTapeAt w (eRun x).2)
           ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eRun x) τ =
             (.step q' m d qc, pos) then
             ∑ idx : Fin op.numKraus,
               op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t (eRun x) * (op.kraus τ idx)ᴴ
           else 0) =
        ∑ j : Fin ((v r).length + 2),
          if (spec.anchor r j).1 = m then
            if (V.stepCtrl m d).stateAt w (spec.anchor r j).2 0 = .inl (qc, pos) ∧
              0 + 1 ≤ t + 1 then
              ∑ qx : Q_sub,
                if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
                else
                  let op := M_sub.deltaQ qx (inputTapeAt (v r) j)
                  ∑ τ : T,
                    if M_sub.deltaC qx (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 2),
                        ∑ idx : Fin op.numKraus,
                          op.kraus τ idx * runE u t (qx, j) * (op.kraus τ idx)ᴴ
                    else 0
            else 0
          else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpt : ∀ qx : Q_sub,
          (if (match (eRun (qx,
            j)).1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
           else let op := (M_sub.sweepVirtual V).deltaQ (eRun (qx,
             j)).1 (inputTapeAt w (eRun (qx, j)).2)
             ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eRun (qx, j)) τ =
               (.step q' m d qc, pos) then
               ∑ idx : Fin op.numKraus,
                 op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t (eRun (qx, j)) *
                   (op.kraus τ idx)ᴴ
             else 0) =
          if (spec.anchor r j).1 = m ∧ (spec.anchor r j).2 = pos ∧
            qc = (V.stepCtrl m d).qStart then
            if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
            else
              let op := M_sub.deltaQ qx (inputTapeAt (v r) j)
              ∑ τ : T,
                if M_sub.deltaC qx (inputTapeAt (v r) j) τ = (q', d) then
                  ∑ u ∈ Finset.range (t + 2),
                    ∑ idx : Fin op.numKraus, op.kraus τ idx * runE u t (qx,
                      j) * (op.kraus τ idx)ᴴ
                else 0
          else 0 := by
        intro qx
        have hfr := hstep_from_run (eRun (qx, j)) trivial
        dsimp only [eRun] at hfr ⊢
        rw [hfr]
        simp only [hqh, ↓reduceIte]
        split_ifs with h1 h2
        · rw [ih_run qx j]
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs
          · refine Finset.sum_eq_zero fun idx _ => ?_
            have hz : ∑ u ∈ Finset.range (t + 1), runE u t (qx, j) = 0 :=
              Finset.sum_eq_zero fun u _ => hrunE_zero_of_halt u t (qx, j) h2
            rw [hz, Matrix.mul_zero, Matrix.zero_mul]
          · rfl
        · rw [ih_run qx j]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs
          · rw [Finset.sum_range_succ (n := t + 1)]
            have hlast : ∑ idx : Fin (M_sub.deltaQ qx (inputTapeAt (v r) j)).numKraus,
                (M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx * runE (t + 1) t (qx, j) *
                  ((M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx)ᴴ = 0 := by
              dsimp only [runE]
              rw [hrunE_lt (t + 1) t (qx, j) (Nat.lt_succ_self t)]
              simp
            rw [hlast, add_zero, Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
          · rfl
        · rfl
      refine (Finset.sum_congr rfl fun qx _ => hpt qx).trans ?_
      by_cases hm : (spec.anchor r j).1 = m
      · simp only [hm, true_and, ↓reduceIte, TapeController.stateAt, Sum.inl.injEq,
          Prod.mk.injEq, Nat.le_add_left, and_true]
        have hiff : ((spec.anchor r j).2 = pos ∧ qc = (V.stepCtrl m d).qStart) ↔
            ((V.stepCtrl m d).qStart = qc ∧ (spec.anchor r j).2 = pos) := by tauto
        simp_rw [hiff]
        split_ifs <;> simp
      · simp [hm]
    -- Evaluate the `eStep` part (`s' ≥ 1` terms)!
    have hpart_step := pass_step_into_step_part_step M_sub V w spec r tStep htStep_fin m₀ pos₀ t
      hrunE_lt ih_step q' m d qc pos hqh
    dsimp only [eStep, runE] at hpart_run hpart_step ⊢
    rw [hpart_run, hpart_step, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : (spec.anchor r j).1 = m
    · simp only [hm, ↓reduceIte]
      have htpos : 1 ≤ tStep j d := (htStep_fin j d).1
      have hrng : tStep j d = (tStep j d - 1) + 1 := by omega
      conv_rhs => rw [hrng, Finset.sum_range_succ']
      rw [add_comm]
      refine congrArg (· + _) (Finset.sum_congr rfl fun s _ => ?_)
      have hsub : t + 1 - 1 - (s + 1) = t - 1 - s := by omega
      simp only [hsub]
    · simp [hm]

/-- Exact sector-matching invariant and graded properties for a single virtual-tape pass. -/
theorem single_pass_match {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_le : ∀ j d, tStep j d ≤ B)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2) :
    let m₀ := (spec.anchor r ⟨0, by omega⟩).1
    let pos₀ := (spec.anchor r ⟨0, by omega⟩).2
    let runE := passRunE M_sub (v r) tStep
    let freshAcc := passFreshAcc M_sub (v r) tStep
    let simStep := passSimStep M_sub V w spec r tStep
    (∀ u t c, (c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej) → runE u t c = 0) ∧
    (∀ u t c, u * (B + 1) < t → runE u t c = 0) ∧
    (∀ u t c, t < u → runE u t c = 0) ∧
    (∀ u t c, (runE u t c).PosSemidef) ∧
    (∀ u (c : TwoWayQFACfg Q_sub (v r).length),
      c.1 ≠ M_sub.qAcc → c.1 ≠ M_sub.qRej →
      ∑ t ∈ Finset.range (u * (B + 1) + 1), runE u t c = M_sub.ensembleAt (v r) u c) ∧
    (∀ t : ℕ,
      (∀ (q : Q_sub) (j : Fin ((v r).length + 2)),
        passEnsembleAt M_sub V w m₀ pos₀ t
          (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2) =
          ∑ u ∈ Finset.range (t + 1), runE u t (q, j)) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .run _ _ _ => True | _ => False) →
        (∀ (q : Q_sub) (j : Fin ((v r).length + 2)),
          c ≠ (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2)) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .step _ _ _ _ => True | _ => False) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = simStep t c) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .init _ | .next _ _ | .acc => True | _ => False) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0) ∧
      (∀ (j : Fin ((v r).length + 2)),
        passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1, (spec.anchor r j).2) =
          ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1), freshAcc u t' j) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .reset _ => True | _ => False) →
        (∀ j : Fin ((v r).length + 2), c ≠ (.reset (spec.anchor r j).1, (spec.anchor r j).2)) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0)) := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  set runE := passRunE M_sub (v r) tStep
  set freshAcc := passFreshAcc M_sub (v r) tStep
  set simStep := passSimStep M_sub V w spec r tStep
  have hrunE_zero_of_halt : ∀ u t (c : TwoWayQFACfg Q_sub (v r).length),
      (c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej) → runE u t c = 0 :=
    passRunE_zero_of_halt M_sub (v r) tStep
  have hrunE_bdd : ∀ u t c, u * (B + 1) < t → runE u t c = 0 :=
    passRunE_bdd M_sub (v r) tStep htStep_le
  have hrunE_lt : ∀ u t c, t < u → runE u t c = 0 :=
    passRunE_lt M_sub (v r) tStep (fun j d => (htStep_fin j d).1)
  have hrunE_psd : ∀ u t c, (runE u t c).PosSemidef :=
    passRunE_posSemidef M_sub (v r) tStep
  have hrunE_sum : ∀ u (c : TwoWayQFACfg Q_sub (v r).length),
      c.1 ≠ M_sub.qAcc → c.1 ≠ M_sub.qRej →
      ∑ t ∈ Finset.range (u * (B + 1) + 1), runE u t c = M_sub.ensembleAt (v r) u c :=
    passRunE_sum M_sub (v r) tStep htStep_le
  have hmatch : ∀ t : ℕ,
      (∀ (q : Q_sub) (j : Fin ((v r).length + 2)),
        passEnsembleAt M_sub V w m₀ pos₀ t
          (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2) =
          ∑ u ∈ Finset.range (t + 1), runE u t (q, j)) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .run _ _ _ => True | _ => False) →
        (∀ (q : Q_sub) (j : Fin ((v r).length + 2)),
          c ≠ (.run q (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2)) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .step _ _ _ _ => True | _ => False) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = simStep t c) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .init _ | .next _ _ | .acc => True | _ => False) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0) ∧
      (∀ (j : Fin ((v r).length + 2)),
        passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1, (spec.anchor r j).2) =
          ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1), freshAcc u t' j) ∧
      (∀ (c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length),
        (match c.1 with | .reset _ => True | _ => False) →
        (∀ j : Fin ((v r).length + 2), c ≠ (.reset (spec.anchor r j).1, (spec.anchor r j).2)) →
        passEnsembleAt M_sub V w m₀ pos₀ t c = 0) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q j
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, passEnsembleAt, runE,
          passRunE, enterVirtualStart, true_and]
        by_cases h0a : M_sub.q0 = M_sub.qAcc
        · simp only [h0a, ↓reduceIte]
          by_cases hqa : q = M_sub.qAcc <;> simp [h0a, hqa, initCfg]
        · by_cases h0r : M_sub.q0 = M_sub.qRej
          · simp only [h0r, M_sub.hAccNeRej.symm, ↓reduceIte]
            by_cases hqr : q = M_sub.qRej <;> simp [h0r, hqr, initCfg]
          · simp only [h0a, h0r, ↓reduceIte]
            by_cases hc : (q, j) = M_sub.initCfg (v r).length
            · have hq0 : q = M_sub.q0 := congrArg Prod.fst hc
              have hj0 : j = ⟨0, by omega⟩ := congrArg Prod.snd hc
              subst hq0; subst hj0
              have hle : inputTapeAt (v r) 0 = .leftEnd := inputTapeAt_zero (v r)
              simp [h0a, h0r, m₀, pos₀, initCfg, hle]
            · have hne : ((SweepState.run q (spec.anchor r j).1 (inputTapeAt (v r) j) :
                  SweepState Q_sub Q_mem Q_c Γ'), (spec.anchor r j).2) ≠
                  (.run M_sub.q0 m₀ .leftEnd, pos₀) := by
                intro h
                have hfst := SweepState.run.inj (Prod.mk.inj h).1
                have hsnd : (spec.anchor r j).2 = pos₀ := (Prod.mk.inj h).2
                have hanc : spec.anchor r j = spec.anchor r ⟨0, by omega⟩ :=
                  Prod.ext hfst.2.1 hsnd
                exact hc (Prod.ext hfst.1 (spec.anchor_inj r hanc))
              simp [hc, hne]
      · intro c hc hnot
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        simp only [passEnsembleAt, enterVirtualStart]
        by_cases h0a : M_sub.q0 = M_sub.qAcc
        · simp [h0a]
        · by_cases h0r : M_sub.q0 = M_sub.qRej
          · simp [h0r, M_sub.hAccNeRej.symm]
          · simp only [h0a, h0r, ↓reduceIte]
            split_ifs with hEq
            · exfalso
              have hfst := SweepState.run.inj (congrArg Prod.fst hEq)
              have h4 : pos = pos₀ := congrArg Prod.snd hEq
              have hle : inputTapeAt (v r) 0 = .leftEnd := inputTapeAt_zero (v r)
              exact hnot M_sub.q0 ⟨0, by omega⟩ (by
                simp [hfst.1, hfst.2.1, hfst.2.2, h4, m₀, pos₀, hle])
            · rfl
      · intro c hc
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        have h1 : passEnsembleAt M_sub V w m₀ pos₀ 0 (.step q' m d qc, pos) = 0 := by
          simp only [passEnsembleAt, enterVirtualStart]
          by_cases h0a : M_sub.q0 = M_sub.qAcc
          · simp [h0a]
          · by_cases h0r : M_sub.q0 = M_sub.qRej
            · simp [h0r, M_sub.hAccNeRej.symm]
            · simp [h0a, h0r]
        rw [h1]; symm
        simp only [simStep, passSimStep]; split_ifs
        · rfl
        · refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs
          · exact Finset.sum_eq_zero fun s _ => by simp
          · rfl
      · intro c hc
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        all_goals
          (simp only [passEnsembleAt, enterVirtualStart]
           by_cases h0a : M_sub.q0 = M_sub.qAcc
           · simp [h0a]
           · by_cases h0r : M_sub.q0 = M_sub.qRej
             · simp [h0r, M_sub.hAccNeRej.symm]
             · simp [h0a, h0r])
      · intro j
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, passEnsembleAt,
          enterVirtualStart, freshAcc, passFreshAcc, true_and]
        rw [Finset.sum_eq_zero (fun _ _ => by simp only [or_true, ↓reduceIte]), add_zero]
        by_cases h0a : M_sub.q0 = M_sub.qAcc
        · simp only [h0a, ↓reduceIte, and_true]
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; simp [m₀, pos₀]
          · have hne : ((SweepState.reset (spec.anchor r j).1 : SweepState Q_sub Q_mem Q_c Γ'),
                (spec.anchor r j).2) ≠ (.reset m₀, pos₀) := by
              intro h; apply hj; apply spec.anchor_inj r
              exact Prod.ext_iff.mpr ⟨SweepState.reset.inj (Prod.mk.inj h).1,
                (Prod.mk.inj h).2⟩
            have hj0 : j ≠ 0 := hj
            simp [hj0, hne]
        · by_cases h0r : M_sub.q0 = M_sub.qRej
          · simp [h0r, M_sub.hAccNeRej.symm]
          · simp [h0a, h0r]
      · intro c hc hnot
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        simp only [passEnsembleAt, enterVirtualStart]
        by_cases h0a : M_sub.q0 = M_sub.qAcc
        · simp only [h0a, ↓reduceIte]
          split_ifs with hEq
          · exfalso
            have h1 : m = m₀ := SweepState.reset.inj (congrArg Prod.fst hEq)
            have h2 : pos = pos₀ := congrArg Prod.snd hEq
            exact hnot ⟨0, by omega⟩ (by simp [h1, h2, m₀, pos₀])
          · rfl
        · by_cases h0r : M_sub.q0 = M_sub.qRej
          · simp [h0r, M_sub.hAccNeRej.symm]
          · simp [h0a, h0r]
    | succ t ih =>
      obtain ⟨ih_run, ih_run0, ih_step, ih_dead, ih_reset, ih_reset0⟩ := ih
      -- Helper: any `.step` transition into `.run q m σ` at `pos` from `simStep t`!
      have hstep_into_run := pass_step_into_run M_sub V w spec r tStep htStep_fin m₀ pos₀ t ih_step
        ih_dead
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (1) Anchored `.run q j`
        intro q j
        rw [hstep_into_run q (spec.anchor r j).1 (inputTapeAt (v r) j) (spec.anchor r j).2]
        rw [Finset.sum_range_succ']
        have h0 : runE 0 (t + 1) (q, j) = 0 := by simp [runE, passRunE]
        rw [h0, add_zero]
        by_cases hqh : q = M_sub.qAcc ∨ q = M_sub.qRej
        · simp only [hqh, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun u _ => hrunE_zero_of_halt (u + 1) (t + 1) (q, j) hqh
        · simp only [hqh, ↓reduceIte]
          have hpull_u : ∀ u ∈ Finset.range (t + 1),
              runE (u + 1) (t + 1) (q, j) =
              ∑ j₀ : Fin ((v r).length + 2), ∑ d : HeadDir,
                if d.moveFinClamp j₀ = j ∧ 1 + tStep j₀ d ≤ t + 1 then
                  ∑ qx : Q_sub,
                    if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
                    else
                      let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
                      ∑ τ : T,
                        if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
                          ∑ idx : Fin op.numKraus,
                            op.kraus τ idx * runE u (t + 1 - (1 +
                              tStep j₀ d)) (qx, j₀) * (op.kraus τ idx)ᴴ
                        else 0
                else 0 := by
            intro u _
            simp only [runE, passRunE, hqh, ↓reduceIte]
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₀ _ => ?_
            -- Sum over `qx` and `d` matches!
            have hswap : ∀ qx : Q_sub,
                (if qx = M_sub.qAcc ∨ qx = M_sub.qRej then (0 : Matrix _ _ ℂ)
                 else let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
                   ∑ τ : T,
                     if ((M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).1,
                         (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2.moveFinClamp j₀) = (q, j) ∧
                        1 + tStep j₀ (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2 ≤ t + 1 then
                       ∑ idx : Fin op.numKraus,
                         op.kraus τ idx * runE u (t + 1 - (1 +
                           tStep j₀ (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2)) (qx, j₀) *
                           (op.kraus τ idx)ᴴ
                     else 0) =
                ∑ d : HeadDir,
                  if d.moveFinClamp j₀ = j ∧ 1 + tStep j₀ d ≤ t + 1 then
                    if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
                    else
                      let op := M_sub.deltaQ qx (inputTapeAt (v r) j₀)
                      ∑ τ : T,
                        if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
                          ∑ idx : Fin op.numKraus,
                            op.kraus τ idx * runE u (t + 1 - (1 +
                              tStep j₀ d)) (qx, j₀) * (op.kraus τ idx)ᴴ
                        else 0
                  else 0 := by
              intro qx
              by_cases hqxh : qx = M_sub.qAcc ∨ qx = M_sub.qRej
              · simp [hqxh]
              · simp only [hqxh, ↓reduceIte]
                have hsplit_d : ∀ τ : T,
                    (if ((M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).1,
                        (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2.moveFinClamp j₀) = (q, j) ∧
                       1 + tStep j₀ (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2 ≤ t + 1 then
                      ∑ idx : Fin (M_sub.deltaQ qx (inputTapeAt (v r) j₀)).numKraus,
                        (M_sub.deltaQ qx (inputTapeAt (v r) j₀)).kraus τ idx *
                          runE u (t + 1 - (1 +
                            tStep j₀ (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2)) (qx, j₀) *
                          ((M_sub.deltaQ qx (inputTapeAt (v r) j₀)).kraus τ idx)ᴴ
                     else 0) =
                    ∑ d : HeadDir,
                      if d.moveFinClamp j₀ = j ∧ 1 + tStep j₀ d ≤ t + 1 then
                        if M_sub.deltaC qx (inputTapeAt (v r) j₀) τ = (q, d) then
                          ∑ idx : Fin (M_sub.deltaQ qx (inputTapeAt (v r) j₀)).numKraus,
                            (M_sub.deltaQ qx (inputTapeAt (v r) j₀)).kraus τ idx *
                              runE u (t + 1 - (1 + tStep j₀ d)) (qx, j₀) *
                              ((M_sub.deltaQ qx (inputTapeAt (v r) j₀)).kraus τ idx)ᴴ
                        else 0
                      else 0 := by
                  intro τ
                  rw [Finset.sum_eq_single (M_sub.deltaC qx (inputTapeAt (v r) j₀) τ).2]
                  · simp only [Prod.ext_iff, and_true]
                    split_ifs <;> tauto
                  · intro d _ hd
                    have hne : M_sub.deltaC qx (inputTapeAt (v r) j₀) τ ≠ (q, d) := fun h =>
                      hd (congrArg Prod.snd h).symm
                    simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hsplit_d]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
            rw [Finset.sum_congr rfl fun qx _ => hswap qx]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd : d.moveFinClamp j₀ = j ∧ 1 + tStep j₀ d ≤ t + 1
            · simp only [hd, and_self, ↓reduceIte]; rfl
            · simp only [hd, ↓reduceIte, Finset.sum_const_zero]
          conv_rhs => rw [Finset.sum_congr rfl hpull_u, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₀ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hanc : ((spec.anchor r (d.moveFinClamp j₀)).1 = (spec.anchor r j).1 ∧
              inputTapeAt (v r) (d.moveFinClamp j₀) = inputTapeAt (v r) j ∧
              (spec.anchor r (d.moveFinClamp j₀)).2 = (spec.anchor r j).2 ∧
              1 + tStep j₀ d ≤ t + 1) ↔
              (d.moveFinClamp j₀ = j ∧ 1 + tStep j₀ d ≤ t + 1) := by
            constructor
            · rintro ⟨h1, -, h2, h3⟩; exact ⟨spec.anchor_inj r (Prod.ext h1 h2), h3⟩
            · rintro ⟨h, h3⟩; simp [h, h3]
          simp only [hanc]
          split_ifs
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qx _ => ?_
            split_ifs
            · simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp [runE]
          · simp
      · -- (2) Non-anchored `.run` is `0`!
        intro c hc hnot
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        rw [hstep_into_run q m σ pos]
        split_ifs
        · rfl
        · refine Finset.sum_eq_zero fun j₀ _ => Finset.sum_eq_zero fun d _ => ?_
          have hne : ¬ ((spec.anchor r (d.moveFinClamp j₀)).1 = m ∧
              inputTapeAt (v r) (d.moveFinClamp j₀) = σ ∧
              (spec.anchor r (d.moveFinClamp j₀)).2 = pos ∧ 1 + tStep j₀ d ≤ t + 1) := by
            rintro ⟨h1, h2, h3, -⟩
            exact hnot q (d.moveFinClamp j₀) (by simp [h1, h2, h3])
          simp only [hne, ↓reduceIte]
      · exact pass_step_into_step M_sub V w spec r tStep htStep_fin m₀ pos₀ t hrunE_zero_of_halt
          hrunE_lt ih_run ih_run0 ih_step ih_dead
      · -- (4) `.init`, `.next`, `.acc` remain `0`!
        have hdead_step : ∀ (qt : SweepState Q_sub Q_mem Q_c Γ'),
            (match qt with | .init _ | .next _ _ | .acc => True | _ => False) →
            ∀ (pos : Fin (w.length + 2)),
            passEnsembleAt M_sub V w m₀ pos₀ t (qt, pos) = 0 →
            passEnsembleAt M_sub V w m₀ pos₀ (t + 1) (qt, pos) = 0 := by
          intro qt hqt pos hprev
          change passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t) (qt, pos) = 0
          unfold passStepOp
          have hstay : (if (match qt with | .reset _ | .acc | .rej => true | _ => false) then
              passEnsembleAt M_sub V w m₀ pos₀ t (qt, pos) else 0) = 0 := by
            cases qt <;> try exact False.elim hqt
            · rfl
            · rfl
            · simp only [↓reduceIte, hprev]
          dsimp only
          refine (congrArg₂ (· + ·) hstay ?_).trans (add_zero 0)
          refine Finset.sum_eq_zero fun x _ => ?_
          rcases x with ⟨qcx | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qcx⟩ | _ | _, px⟩
          · simp [ih_dead (.init qcx, px) trivial]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) τ ≠ (qt, pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
              cases τ with
              | none => cases qt <;> (try exact False.elim hqt) <;> cases h1
              | some _ =>
                dsimp only at h1; split_ifs at h1 <;>
                  (cases qt <;> (try exact False.elim hqt) <;> cases h1)
            simp only [hne, ↓reduceIte]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_sub.sweepVirtual V).nextCfg w (.step q' mx dx qcx, px) τ ≠ (qt, pos) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
              cases hd : (V.stepCtrl mx dx).delta qcx (inputTapeAt w px) with
              | inl _ => rw [hd] at h1; cases qt <;> (try exact False.elim hqt) <;> cases h1
              | inr _ => rw [hd] at h1; cases qt <;> (try exact False.elim hqt) <;> cases h1
            simp only [hne, ↓reduceIte]
          · simp
          · simp [ih_dead (.next mx qcx, px) trivial]
          · simp
          · simp
        intro c hc
        exact hdead_step c.1 hc c.2 (ih_dead c hc)
      · -- (5) Anchored `.reset j`
        intro j
        rw [Finset.sum_range_succ, ← ih_reset j]
        change passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t)
          (.reset (spec.anchor r j).1, (spec.anchor r j).2) = _
        unfold passStepOp
        simp only [↓reduceIte]
        congr 1
        let eRun : (Q_sub × Fin ((v r).length + 2)) →
            TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
          fun x => (.run x.1 (spec.anchor r x.2).1 (inputTapeAt (v r) x.2), (spec.anchor r x.2).2)
        have heRun_inj : Function.Injective eRun := fun a b h => by
          have h1 := SweepState.run.inj (Prod.mk.inj h).1
          have h2 : (spec.anchor r a.2).2 = (spec.anchor r b.2).2 := (Prod.mk.inj h).2
          exact Prod.ext h1.1 (spec.anchor_inj r (Prod.ext h1.2.1 h2))
        rw [← Finset.sum_subset (s₁ := Finset.univ.image eRun) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => heRun_inj h), Fintype.sum_prod_type,
          Finset.sum_comm]
          rw [Finset.sum_eq_single j]
          · -- Expand `freshAcc` at `t + 1`!
            have hpt : ∀ qx : Q_sub,
                (if (match (eRun (qx,
                  j)).1 with | .reset _ | .acc | .rej => true | _ => false) then (0 : Matrix _ _ ℂ)
                 else let op := (M_sub.sweepVirtual V).deltaQ (eRun (qx,
                   j)).1 (inputTapeAt w (eRun (qx, j)).2)
                   ∑ τ : Option T, if (M_sub.sweepVirtual V).nextCfg w (eRun (qx, j)) τ =
                       (.reset (spec.anchor r j).1, (spec.anchor r j).2) then
                     ∑ idx : Fin op.numKraus,
                       op.kraus τ idx * passEnsembleAt M_sub V w m₀ pos₀ t (eRun (qx,
                         j)) * (op.kraus τ idx)ᴴ
                   else 0) =
                if qx = M_sub.qAcc ∨ qx = M_sub.qRej then 0
                else
                  let op := M_sub.deltaQ qx (inputTapeAt (v r) j)
                  ∑ τ : T, if (M_sub.deltaC qx (inputTapeAt (v r) j) τ).1 = M_sub.qAcc then
                    ∑ u ∈ Finset.range (t + 2),
                      ∑ idx : Fin op.numKraus, op.kraus τ idx * runE u t (qx, j) * (op.kraus τ idx)ᴴ
                  else 0 := by
              intro qx
              simp only [eRun, Bool.false_eq_true, ↓reduceIte]
              rw [Fintype.sum_option]
              have hnone_ne : (M_sub.sweepVirtual V).nextCfg w
                  (.run qx (spec.anchor r j).1 (inputTapeAt (v r) j), (spec.anchor r j).2) none ≠
                  (.reset (spec.anchor r j).1, (spec.anchor r j).2) := by
                intro h; cases (congrArg Prod.fst h)
              simp only [hnone_ne, ↓reduceIte, zero_add]
              rw [ih_run qx j]
              by_cases hqh : qx = M_sub.qAcc ∨ qx = M_sub.qRej
              · simp only [hqh, ↓reduceIte]
                refine Finset.sum_eq_zero fun τ _ => ?_
                have hz : ∑ u ∈ Finset.range (t + 1), runE u t (qx, j) = 0 :=
                  Finset.sum_eq_zero fun u _ => hrunE_zero_of_halt u t (qx, j) hqh
                simp [hz]
              · simp only [hqh, ↓reduceIte]
                refine Finset.sum_congr rfl fun τ _ => ?_
                have hiff : (M_sub.sweepVirtual V).nextCfg w
                    (.run qx (spec.anchor r j).1 (inputTapeAt (v r) j),
                      (spec.anchor r j).2) (some τ) =
                    (.reset (spec.anchor r j).1, (spec.anchor r j).2) ↔
                    (M_sub.deltaC qx (inputTapeAt (v r) j) τ).1 = M_sub.qAcc := by
                  simp only [nextCfg, sweepVirtual, Prod.mk.injEq]
                  constructor
                  · intro h; have h1 := h.1; split_ifs at h1 with ha hr; exact ha
                  · intro h; simp only [h, ↓reduceIte, stay_moveFinClamp, and_self]
                simp only [hiff]
                split_ifs
                · have hdQ : (M_sub.sweepVirtual V).deltaQ
                      (.run qx (spec.anchor r j).1 (inputTapeAt (v r) j))
                      (inputTapeAt w (spec.anchor r j).2) =
                      (M_sub.deltaQ qx (inputTapeAt (v r) j)).mapOutcome some := rfl
                  rw [pass_kraus_sum_eq _ _ hdQ, mapOutcome_conj_inj (Option.some_injective T),
                    Finset.sum_eq_single τ]
                  · simp only [↓reduceIte]
                    rw [Finset.sum_range_succ (n := t + 1)]
                    have hlast : ∑ idx : Fin (M_sub.deltaQ qx (inputTapeAt (v r) j)).numKraus,
                        (M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx * runE (t +
                          1) t (qx, j) *
                          ((M_sub.deltaQ qx (inputTapeAt (v r) j)).kraus τ idx)ᴴ = 0 := by
                      simp [hrunE_lt (t + 1) t (qx, j) (Nat.lt_succ_self t)]
                    rw [hlast, add_zero, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun idx _ => by rw [Finset.mul_sum, Finset.sum_mul]
                  · intro τ' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rfl
            refine (Finset.sum_congr rfl fun qx _ => hpt qx).trans ?_
            simp only [freshAcc, passFreshAcc, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              false_and, ↓reduceIte,
              zero_add, add_tsub_cancel_right, or_false]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qx _ => ?_
            split_ifs
            · simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp [runE]
          · intro jx _ hjx
            refine Finset.sum_eq_zero fun qx _ => ?_
            simp only [eRun, Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_sub.sweepVirtual V).nextCfg w
                (.run qx (spec.anchor r jx).1 (inputTapeAt (v r) jx), (spec.anchor r jx).2) τ ≠
                (.reset (spec.anchor r j).1, (spec.anchor r j).2) := by
              intro h
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              simp only [nextCfg, sweepVirtual] at h1 h2
              cases τ with
              | none => cases h1
              | some _ =>
                dsimp only at h1 h2; split_ifs at h1 h2
                exact hjx (spec.anchor_inj r (Prod.ext (SweepState.reset.inj h1) h2))
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
          · simp [ih_dead (.init qc, px) trivial]
          · have h0 : passEnsembleAt M_sub V w m₀ pos₀ t (.run qx mx σx, px) = 0 :=
              ih_run0 _ trivial fun q jx h => hx (Finset.mem_image.mpr ⟨(q, jx), Finset.mem_univ _,
                h.symm⟩)
            simp [h0]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_sub.sweepVirtual V).nextCfg w (.step q' mx dx qcx, px) τ ≠
                (.reset (spec.anchor r j).1, (spec.anchor r j).2) := by
              intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
              cases hd : (V.stepCtrl mx dx).delta qcx (inputTapeAt w px) <;>
                (rw [hd] at h1; cases h1)
            simp only [hne, ↓reduceIte]
          · simp
          · simp [ih_dead (.next mx qc, px) trivial]
          · simp
          · simp
      · -- (6) Non-anchored `.reset` is `0`!
        intro c hc hnot
        rcases c with ⟨qc | ⟨q, m, σ⟩ | ⟨q', m, d, qc⟩ | m | ⟨m, qc⟩ | _ | _,
          pos⟩ <;> try exact False.elim hc
        change passStepOp M_sub V w (passEnsembleAt M_sub V w m₀ pos₀ t) (.reset m, pos) = _
        unfold passStepOp
        simp only [↓reduceIte, ih_reset0 (.reset m, pos) trivial hnot, zero_add]
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases x with ⟨qc | ⟨qx, mx, σx⟩ | ⟨q', mx, dx, qcx⟩ | mx | ⟨mx, qc⟩ | _ | _, px⟩
        · simp [ih_dead (.init qc, px) trivial]
        · by_cases hanc : ∃ jx : Fin ((v r).length + 2),
              (mx, px) = spec.anchor r jx ∧ σx = inputTapeAt (v r) jx
          · obtain ⟨jx, hjx1, hjx2⟩ := hanc
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : (M_sub.sweepVirtual V).nextCfg w (.run qx mx σx, px) τ ≠
              (.reset m, pos) := by
              intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              simp only [nextCfg, sweepVirtual] at h1 h2
              cases τ with
              | none => cases h1
              | some _ =>
                dsimp only at h1 h2; split_ifs at h1 h2
                simp only [stay_moveFinClamp] at h2
                have hm := SweepState.reset.inj h1
                have hmx : mx = (spec.anchor r jx).1 := congrArg Prod.fst hjx1
                have hpx : px = (spec.anchor r jx).2 := congrArg Prod.snd hjx1
                exact hnot jx (Prod.ext (by rw [← hm, hmx]) (by rw [← h2, hpx]))
            simp only [hne, ↓reduceIte]
          · have h0 : passEnsembleAt M_sub V w m₀ pos₀ t (.run qx mx σx, px) = 0 :=
              ih_run0 _ trivial fun q j h => by
                have hfst := SweepState.run.inj (congrArg Prod.fst h)
                have hsnd : px = (spec.anchor r j).2 := congrArg Prod.snd h
                exact hanc ⟨j, Prod.ext hfst.2.1 hsnd, hfst.2.2⟩
            simp [h0]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : (M_sub.sweepVirtual V).nextCfg w (.step q' mx dx qcx, px) τ ≠
            (.reset m, pos) := by
            intro h; have h1 := congrArg Prod.fst h; simp only [nextCfg, sweepVirtual] at h1
            cases hd : (V.stepCtrl mx dx).delta qcx (inputTapeAt w px) <;>
              (rw [hd] at h1; cases h1)
          simp only [hne, ↓reduceIte]
        · simp
        · simp [ih_dead (.next mx qc, px) trivial]
        · simp
        · simp
  exact ⟨hrunE_zero_of_halt, hrunE_bdd, hrunE_lt, hrunE_psd, hrunE_sum, hmatch⟩

end TwoWayQFA

end CslibFrontier.Computability
