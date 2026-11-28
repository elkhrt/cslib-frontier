module

public import CslibFrontier.Computability.Quantum.VirtualPassMatch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Single-Pass Virtual-Tape Simulation Theorem for 2QCFAs

This module proves `CslibFrontier.Computability.TwoWayQFA.single_pass_summary`, establishing that a
single virtual-tape pass of `TwoWayQFA.sweepVirtual` faithfully reproduces the acceptance
probability and linear expected-time bound of the simulated 2QCFA `M_sub` on the virtual word
`v r`.

## Main results

* `CslibFrontier.Computability.TwoWayQFA.single_pass_summary`: exact `reset` acceptance mass
  `M_sub.acceptProb (v r)`, anchor support invariant, and expected `run ∪ step` runtime bound
  `(B + 1) * M_sub.expectedTime (v r)`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix ComplexOrder

namespace TwoWayQFA

private theorem tsum_ite_sub_eq (d : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' t : ℕ, if d ≤ t then f (t - d) else 0) = ∑' t₀ : ℕ, f t₀ := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  apply le_antisymm
  · refine iSup_le fun S => ?_
    refine le_iSup_of_le (S.image (· - d)) ?_
    calc ∑ t ∈ S, (if d ≤ t then f (t - d) else 0)
        = ∑ t ∈ S.filter (fun t => d ≤ t), f (t - d) := by rw [Finset.sum_filter]
      _ = ∑ u ∈ (S.filter (fun t => d ≤ t)).image (· - d), f u := by
          symm
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
      _ ≤ ∑ u ∈ S.image (· - d), f u :=
          Finset.sum_le_sum_of_subset
            (Finset.image_subset_image (Finset.filter_subset _ _))
  · refine iSup_le fun S => ?_
    refine le_iSup_of_le (S.image (· + d)) ?_
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    refine Finset.sum_le_sum fun t₀ _ => ?_
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; exact le_rfl

/-- Exact single-pass per-step time bound for `step` states during round `r`. -/
private theorem pass_step_at_le {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (hrunE_psd : ∀ u t c, (passRunE M_sub (v r) tStep u t c).PosSemidef) (t : ℕ) :
    (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
      ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
      (passSimStep M_sub V w spec r tStep t c).trace.re) ≤
    ∑ u ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
      if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
      else
        let op := M_sub.deltaQ q (inputTapeAt (v r) j)
        ∑ τ : T,
          let d := (M_sub.deltaC q (inputTapeAt (v r) j) τ).2
          ∑ s ∈ Finset.range (tStep j d),
            if s + 1 ≤ t then
              ∑ idx : Fin op.numKraus, (op.kraus τ idx * passRunE M_sub (v r) tStep u (t - 1 -
                s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
            else 0 := by
  let runE := passRunE M_sub (v r) tStep
  let simStep := passSimStep M_sub V w spec r tStep
  change (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
      ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
      (simStep t c).trace.re) ≤ _
  have hstep_at :
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (simStep t c).trace.re) ≤
      ∑ u ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
        if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
        else
          let op := M_sub.deltaQ q (inputTapeAt (v r) j)
          ∑ τ : T,
            let d := (M_sub.deltaC q (inputTapeAt (v r) j) τ).2
            ∑ s ∈ Finset.range (tStep j d),
              if s + 1 ≤ t then
                ∑ idx : Fin op.numKraus, (op.kraus τ idx * runE u (t - 1 -
                  s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
              else 0 := by
    let eStep : (Q_sub × Q_mem × HeadDir × Q_c × Fin (w.length + 2)) →
        TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
      fun x => (.step x.1 x.2.1 x.2.2.1 x.2.2.2.1, x.2.2.2.2)
    have heStep_inj : Function.Injective eStep := fun a b h => by
      rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      cases h1; subst h2; rfl
    have hrew : ∑ c ∈ Finset.univ.filter
      (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (simStep t c).trace.re =
        ∑ q' : Q_sub, ∑ m : Q_mem, ∑ d : HeadDir, ∑ qc : Q_c, ∑ pos : Fin (w.length + 2),
          (simStep t (.step q' m d qc, pos)).trace.re := by
      rw [Finset.sum_filter, ← Finset.sum_subset (s₁ :=
        Finset.univ.image eStep) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => heStep_inj h)]
        simp only [Fintype.sum_prod_type, eStep, ↓reduceIte]
      · intro x _ hx
        rcases x with ⟨_ | _ | ⟨qs, ms, ds, qcs⟩ | _ | _ | _ | _, px⟩ <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        exfalso; exact hx (Finset.mem_image.mpr ⟨(qs, ms, ds, qcs, px), Finset.mem_univ _, rfl⟩)
    rw [hrew]
    -- Expand `simStep`, collapse `m = (anchor r j).1` and `(qc, pos) = stateAt s`, collapse
    -- `(q', d) = deltaC`!
    have hcol_qcp : ∀ q' m d,
        ∑ qc : Q_c, ∑ pos : Fin (w.length + 2), (simStep t (.step q' m d qc, pos)).trace.re =
        if q' = M_sub.qAcc ∨ q' = M_sub.qRej then 0
        else
          ∑ j : Fin ((v r).length + 2),
            if (spec.anchor r j).1 = m then
              ∑ s ∈ Finset.range (tStep j d),
                if s + 1 ≤ t then
                  ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                    let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                    ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                        (op.kraus τ idx * runE u (t - 1 -
                          s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                    else 0
                else 0
            else 0 := by
      intro q' m d
      simp only [simStep, passSimStep]
      by_cases hqh : q' = M_sub.qAcc ∨ q' = M_sub.qRej
      · simp only [hqh, ↓reduceIte, Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero]
      · simp only [hqh, ↓reduceIte]
        dsimp only [runE]
        simp_rw [Matrix.trace_sum, Complex.re_sum]
        conv_lhs => arg 2; ext qc; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hm : (spec.anchor r j).1 = m
        · simp only [hm, ↓reduceIte]
          simp_rw [Matrix.trace_sum, Complex.re_sum]
          conv_lhs => arg 2; ext qc; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hfin := htStep_fin j d
          rw [hm] at hfin
          have hleft := hfin.2.1 s (Finset.mem_range.mp hs)
          cases hst : (V.stepCtrl m d).stateAt w (spec.anchor r j).2 s with
          | inr _ => rw [hst] at hleft; simp at hleft
          | inl qp =>
            rw [Finset.sum_eq_single qp.1]
            · rw [Finset.sum_eq_single qp.2]
              · simp only [true_and]
                split_ifs
                · simp_rw [Matrix.trace_sum, Complex.re_sum]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  split_ifs
                  · simp
                  · simp_rw [Matrix.trace_sum, Complex.re_sum]
                    refine Finset.sum_congr rfl fun τ _ => ?_
                    split_ifs
                    · simp_rw [Matrix.trace_sum, Complex.re_sum]
                    · simp
                · simp
              · intro pos _ hpos
                have hne : qp ≠ (qp.1, pos) := fun h => hpos (congrArg Prod.snd h).symm
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro qc _ hqc
              refine Finset.sum_eq_zero fun pos _ => ?_
              have hne : qp ≠ (qc, pos) := fun h => hqc (congrArg Prod.fst h).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hm]
    simp_rw [hcol_qcp]
    -- Drop the `if q' = qAcc ∨ qRej` guard (giving `≤`) and collapse `m` and `(q', d)`!
    calc
      ∑ q' : Q_sub, ∑ m : Q_mem, ∑ d : HeadDir,
          (if q' = M_sub.qAcc ∨ q' = M_sub.qRej then 0
           else ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
             ∑ s ∈ Finset.range (tStep j d), if s + 1 ≤ t then
               ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                 let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                 ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                   ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                     (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                 else 0 else 0 else 0)
          ≤ ∑ q' : Q_sub, ∑ m : Q_mem, ∑ d : HeadDir,
              ∑ j : Fin ((v r).length + 2), if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (tStep j d), if s + 1 ≤ t then
                  ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                    let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                    ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                        (op.kraus τ idx * runE u (t - 1 -
                          s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                    else 0 else 0 else 0 := by
        refine Finset.sum_le_sum fun q' _ => Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun d _ => ?_
        by_cases hqh : q' = M_sub.qAcc ∨ q' = M_sub.qRej
        · simp only [hqh, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact Finset.sum_nonneg fun s _ => by
                split_ifs
                · exact Finset.sum_nonneg fun q _ => by
                    split_ifs
                    · exact le_rfl
                    · exact Finset.sum_nonneg fun τ _ => by
                        split_ifs
                        · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun idx _ =>
                            posSemidef_trace_re_nonneg (posSemidef_mul_conjTranspose_same
                              (hrunE_psd _ _ _) _)
                        · exact le_rfl
                · exact le_rfl
            · exact le_rfl
        · simp only [hqh, ↓reduceIte]; exact le_rfl
      _ = ∑ u ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
            if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
            else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T,
                let d := (M_sub.deltaC q (inputTapeAt (v r) j) τ).2
                ∑ s ∈ Finset.range (tStep j d),
                  if s + 1 ≤ t then
                    ∑ idx : Fin op.numKraus,
                      (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                  else 0 := by
        -- Collapse `m` to `(anchor r j).1` and `(q', d)` to `M_sub.deltaC q _ τ`!
        have hcol_m : ∀ (q' : Q_sub) (d : HeadDir),
            ∑ m : Q_mem, ∑ j : Fin ((v r).length + 2),
              (if (spec.anchor r j).1 = m then
                ∑ s ∈ Finset.range (tStep j d), if s + 1 ≤ t then
                  ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                    let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                    ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                      ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                        (op.kraus τ idx * runE u (t - 1 -
                          s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                    else 0 else 0 else (0 : ℝ)) =
            ∑ j : Fin ((v r).length + 2),
              ∑ s ∈ Finset.range (tStep j d), if s + 1 ≤ t then
                ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                  let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                  ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                    ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                      (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                  else 0 else 0 := fun q' d => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (spec.anchor r j).1]
          · simp
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_lhs => arg 2; ext q'; rw [Finset.sum_comm]
        simp_rw [hcol_m]
        -- Swap `q', d` inside `j, q, τ` and collapse!
        conv_lhs => arg 2; ext q'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        have hswap_qd : ∀ (j : Fin ((v r).length + 2)),
            ∑ q' : Q_sub, ∑ d : HeadDir, ∑ s ∈ Finset.range (tStep j d),
              (if s + 1 ≤ t then
                ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                  let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                  ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                    ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                      (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                  else 0 else 0) =
            ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then
                  ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                    (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                else 0 := by
          intro j
          have hpull_q : ∀ q' d, ∑ s ∈ Finset.range (tStep j d),
              (if s + 1 ≤ t then ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                  ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                    (op.kraus τ idx * runE u (t - 1 - s) (q, j) * (op.kraus τ idx)ᴴ).trace.re
                else 0 else (0 : ℝ)) =
              ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                  ∑ s ∈ Finset.range (tStep j d), if s + 1 ≤ t then
                    ∑ u ∈ Finset.range (t + 1),
                      ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                        ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                          s) (q, j) *
                          ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re
                  else 0 else 0 := by
            intro q' d
            have h1 : ∀ s, (if s + 1 ≤ t then ∑ q : Q_sub, if q = M_sub.qAcc ∨
              q = M_sub.qRej then 0 else
                ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                  ∑ u ∈ Finset.range (t + 1),
                    ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                      ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                        s) (q, j) *
                        ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re
                else 0 else (0 : ℝ)) =
                ∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                  ∑ τ : T, if M_sub.deltaC q (inputTapeAt (v r) j) τ = (q', d) then
                    if s + 1 ≤ t then ∑ u ∈ Finset.range (t + 1),
                      ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                        ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                          s) (q, j) *
                          ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re
                    else 0 else 0 := by
              intro s; split_ifs with hs
              · rfl
              · simp
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
          simp_rw [hpull_q]
          conv_lhs => arg 2; ext q'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs
          · simp
          · conv_lhs => arg 2; ext q'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_eq_single (M_sub.deltaC q (inputTapeAt (v r) j) τ).1]
            · rw [Finset.sum_eq_single (M_sub.deltaC q (inputTapeAt (v r) j) τ).2]
              · simp
              · intro d _ hd
                have hne : M_sub.deltaC q (inputTapeAt (v r) j) τ ≠
                    ((M_sub.deltaC q (inputTapeAt (v r) j) τ).1, d) :=
                  fun h => hd (congrArg Prod.snd h).symm
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro q' _ hq'
              refine Finset.sum_eq_zero fun d _ => ?_
              have hne : M_sub.deltaC q (inputTapeAt (v r) j) τ ≠ (q', d) :=
                fun h => hq' (congrArg Prod.fst h).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hswap_qd]
        -- Finally pull `u ∈ range (t + 1)` to the outermost sum!
        have hpull_u : ∀ j : Fin ((v r).length + 2),
            (∑ q : Q_sub, if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then ∑ u ∈ Finset.range (t + 1), ∑ idx : Fin op.numKraus,
                  (op.kraus τ idx * runE u (t - 1 -
                    s) (q, j) * (op.kraus τ idx)ᴴ).trace.re else 0) =
            ∑ u ∈ Finset.range (t + 1), ∑ q : Q_sub, if q = M_sub.qAcc ∨
              q = M_sub.qRej then 0 else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then ∑ idx : Fin op.numKraus,
                  (op.kraus τ idx * runE u (t - 1 -
                    s) (q, j) * (op.kraus τ idx)ᴴ).trace.re else 0 := by
          intro j
          have h1 : ∀ q, (if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ) else
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then ∑ u ∈ Finset.range (t +
                  1), ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                    s) (q, j) *
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re else 0) =
              ∑ u ∈ Finset.range (t + 1), if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                  if s + 1 ≤ t then ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                      s) (q, j) *
                      ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re else 0 := by
            intro q
            split_ifs
            · simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
          simp_rw [h1]; exact Finset.sum_comm
        simp_rw [hpull_u]; rw [Finset.sum_comm]
  exact hstep_at

/-- Exact single-pass step-state time bound: total expected time spent in `step` states during
round `r` is at most `B * M_sub.expectedTime (v r)`. -/
private theorem pass_step_tsum_le {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N)
    (tStep : Fin ((v r).length + 2) → HeadDir → ℕ)
    (htStep_le : ∀ j d, tStep j d ≤ B)
    (htStep_fin : ∀ j d,
      (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 (tStep j d)
        ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
        (spec.anchor r (d.moveFinClamp j)).2)
    (hrunE_bdd : ∀ u t c, u * (B + 1) < t → passRunE M_sub (v r) tStep u t c = 0)
    (hrunE_lt : ∀ u t c, t < u → passRunE M_sub (v r) tStep u t c = 0)
    (hrunE_psd : ∀ u t c, (passRunE M_sub (v r) tStep u t c).PosSemidef)
    (hrunE_sum : ∀ u c, c.1 ≠ M_sub.qAcc → c.1 ≠ M_sub.qRej →
      ∑ t ∈ Finset.range (u * (B + 1) + 1), passRunE M_sub (v r) tStep u t c =
        M_sub.ensembleAt (v r) u c) :
    (∑' t : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passSimStep M_sub V w spec r tStep t c).trace.re)) ≤
    ENNReal.ofReal (B : ℝ) * M_sub.expectedTime (v r) := by
  let runE := passRunE M_sub (v r) tStep
  let simStep := passSimStep M_sub V w spec r tStep
  have hstep_at := pass_step_at_le M_sub V w spec r tStep htStep_fin hrunE_psd
  -- Now sum `ENNReal.ofReal` of the RHS over `t : ℕ`, swap with `u`, shift `t` by `s + 1`, and
  -- use `op.complete`!
  calc
    (∑' t : ℕ, ENNReal.ofReal
        (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
          ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
          (simStep t c).trace.re))
        ≤ ∑' t : ℕ, ENNReal.ofReal
            (∑ u ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
              if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
                let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                  if s + 1 ≤ t then ∑ idx : Fin op.numKraus,
                    (op.kraus τ idx * runE u (t - 1 -
                      s) (q, j) * (op.kraus τ idx)ᴴ).trace.re else 0) :=
      tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal (hstep_at t)
    _ = ∑' u : ℕ, ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
          if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ≥0∞) else
            let op := M_sub.deltaQ q (inputTapeAt (v r) j)
            ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
              ∑' t₀ : ℕ, ENNReal.ofReal (∑ idx : Fin op.numKraus,
                (op.kraus τ idx * runE u t₀ (q, j) * (op.kraus τ idx)ᴴ).trace.re) := by
      have hterm : ∀ t : ℕ,
          ENNReal.ofReal (∑ u ∈ Finset.range (t + 1), ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
            if q = M_sub.qAcc ∨ q = M_sub.qRej then 0 else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then ∑ idx : Fin op.numKraus,
                  (op.kraus τ idx * runE u (t - 1 -
                    s) (q, j) * (op.kraus τ idx)ᴴ).trace.re else 0) =
          ∑' u : ℕ, ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
            if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ≥0∞) else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ∑ s ∈ Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2),
                if s + 1 ≤ t then ENNReal.ofReal (∑ idx : Fin op.numKraus,
                  (op.kraus τ idx * runE u (t - 1 -
                    s) (q, j) * (op.kraus τ idx)ᴴ).trace.re) else 0 := by
        intro t
        have hnn_idx : ∀ u j q τ s, 0 ≤
          ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
            ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 - s) (q, j) *
              ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re :=
                fun u j q τ s =>
          Finset.sum_nonneg fun idx _ =>
            posSemidef_trace_re_nonneg (posSemidef_mul_conjTranspose_same (hrunE_psd _ _ _) _)
        rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun j _ =>
          Finset.sum_nonneg fun q _ => by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun s _ => by
                split_ifs
                · exact hnn_idx _ _ _ _ _
                · exact le_rfl)]
        symm
        rw [tsum_eq_sum (s := Finset.range (t + 1))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun q _ => by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun s _ => by
                split_ifs
                · exact hnn_idx _ _ _ _ _
                · exact le_rfl)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun s _ => by
                split_ifs
                · exact hnn_idx _ _ _ _ _
                · exact le_rfl)]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs
          · simp
          · rw [ENNReal.ofReal_sum_of_nonneg (fun τ _ => Finset.sum_nonneg fun s _ => by
              split_ifs
              · exact hnn_idx _ _ _ _ _
              · exact le_rfl)]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by
              split_ifs
              · exact hnn_idx _ _ _ _ _
              · exact le_rfl)]
            refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
        · intro u hu
          have htu : t < u := by simp only [Finset.mem_range, not_lt] at hu; omega
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
          split_ifs
          · rfl
          · refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun s _ => ?_
            split_ifs
            · have hz : ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u (t - 1 -
                    s) (q, j) *
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re = 0 :=
                Finset.sum_eq_zero fun idx _ => by simp [runE, hrunE_lt u (t - 1 -
                  s) (q, j) (by omega)]
              simp [hz]
            · rfl
      rw [tsum_congr hterm]
      rw [tsum_comm]
      refine tsum_congr fun u => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs
      · simp
      · rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsub_eq : ∀ t : ℕ,
            (if s + 1 ≤ t then ENNReal.ofReal
              (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx *
                  runE u (t - 1 - s) (q, j) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re)
              else 0) =
            (if s + 1 ≤ t then ENNReal.ofReal
              (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx *
                  runE u (t - (s + 1)) (q, j) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re)
              else 0) := fun t => by
          have hsub : t - 1 - s = t - (s + 1) := by omega
          rw [hsub]
        rw [tsum_congr hsub_eq]
        exact tsum_ite_sub_eq (s + 1) (fun t₀ => ENNReal.ofReal
          (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
            ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u t₀ (q, j) *
              ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re))
    _ ≤ ∑' u : ℕ, ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
          if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ≥0∞) else
            let op := M_sub.deltaQ q (inputTapeAt (v r) j)
            ∑ τ : T, ENNReal.ofReal (B : ℝ) *
              ∑' t₀ : ℕ, ENNReal.ofReal (∑ idx : Fin op.numKraus,
                (op.kraus τ idx * runE u t₀ (q, j) * (op.kraus τ idx)ᴴ).trace.re) := by
      refine tsum_le_tsum fun u =>
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => ?_
      split_ifs
      · exact le_rfl
      · refine Finset.sum_le_sum fun τ _ => ?_
        have hcard :
            (Finset.range (tStep j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2)).card ≤
            B := by
          simpa using htStep_le j (M_sub.deltaC q (inputTapeAt (v r) j) τ).2
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
    _ = ENNReal.ofReal (B : ℝ) * M_sub.expectedTime (v r) := by
      -- Collapse `∑ τ` via `op.complete` and `∑ t₀` via `hrunE_sum`!
      have hu_term : ∀ u : ℕ,
          (∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
            if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ≥0∞) else
              let op := M_sub.deltaQ q (inputTapeAt (v r) j)
              ∑ τ : T, ENNReal.ofReal (B : ℝ) *
                ∑' t₀ : ℕ, ENNReal.ofReal (∑ idx : Fin op.numKraus,
                  (op.kraus τ idx * runE u t₀ (q, j) * (op.kraus τ idx)ᴴ).trace.re)) =
          ENNReal.ofReal (B : ℝ) * ENNReal.ofReal (M_sub.nonHaltProbAt (v r) u) := by
        intro u
        have hpull_if : ∀ (P : Prop) [Decidable P] (a b : ℝ≥0∞),
            (if P then (0 : ℝ≥0∞) else a * b) = a * (if P then 0 else b) := by
          intro P _ a b; split_ifs <;> simp
        simp_rw [← Finset.mul_sum, hpull_if, ← Finset.mul_sum]
        congr 1
        have hq_term : ∀ j q,
            (if q = M_sub.qAcc ∨ q = M_sub.qRej then (0 : ℝ≥0∞) else
              ∑ τ : T, ∑' t₀ : ℕ,
                ENNReal.ofReal (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u t₀ (q, j) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re)) =
            if q ≠ M_sub.qAcc ∧ q ≠ M_sub.qRej then
              ENNReal.ofReal (M_sub.ensembleAt (v r) u (q, j)).trace.re else 0 := by
          intro j q
          by_cases hqh : q = M_sub.qAcc ∨ q = M_sub.qRej
          · have hn : ¬ (q ≠ M_sub.qAcc ∧ q ≠ M_sub.qRej) := by tauto
            simp [hqh, hn]
          · have hn : q ≠ M_sub.qAcc ∧ q ≠ M_sub.qRej := by tauto
            rw [ite_eq_right (fun h => absurd h hqh), ite_eq_left_iff.mpr (fun h => absurd hn h)]
            have hts : ∀ τ, (∑' t₀ : ℕ,
              ENNReal.ofReal (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u t₀ (q, j) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re)) =
                ENNReal.ofReal (∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * M_sub.ensembleAt (v r) u (q,
                    j) *
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re) := by
              intro τ
              rw [tsum_eq_sum (s := Finset.range (u * (B + 1) + 1))]
              · rw [← ENNReal.ofReal_sum_of_nonneg (fun t₀ _ => Finset.sum_nonneg fun idx _ =>
                  posSemidef_trace_re_nonneg (posSemidef_mul_conjTranspose_same (hrunE_psd _ _ _)
                    _))]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
                  hrunE_sum u (q, j) hn.1 hn.2]
              · intro t₀ ht₀
                have hgt : u * (B + 1) < t₀ := by
                  simp only [Finset.mem_range, not_lt] at ht₀; omega
                simp [runE, hrunE_bdd u t₀ (q, j) hgt]
            simp_rw [hts]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ => Finset.sum_nonneg fun idx _ =>
              posSemidef_trace_re_nonneg (posSemidef_mul_conjTranspose_same
                (M_sub.ensembleAt_posSemidef _ _ _) _))]
            congr 1
            set op := M_sub.deltaQ q (inputTapeAt (v r) j)
            have hcyc : ∀ τ idx, (op.kraus τ idx * M_sub.ensembleAt (v r) u (q,
              j) * (op.kraus τ idx)ᴴ).trace =
                ((op.kraus τ idx)ᴴ * op.kraus τ idx * M_sub.ensembleAt (v r) u (q, j)).trace :=
                  fun τ idx => by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
            simp_rw [← Complex.re_sum, hcyc, ← Matrix.trace_sum, ← Finset.sum_mul]
            rw [op.complete, one_mul]
        simp_rw [hq_term]
        have hsum_q : ∀ j : Fin ((v r).length + 2),
            (∑ q : Q_sub, if q ≠ M_sub.qAcc ∧ q ≠ M_sub.qRej then
              ENNReal.ofReal (M_sub.ensembleAt (v r) u (q, j)).trace.re else 0) =
            ENNReal.ofReal (∑ q : Q_sub, if q ≠ M_sub.qAcc ∧ q ≠ M_sub.qRej then
              (M_sub.ensembleAt (v r) u (q, j)).trace.re else 0) := fun j => by
          rw [ENNReal.ofReal_sum_of_nonneg (fun q _ => by
            split_ifs
            · exact posSemidef_trace_re_nonneg (M_sub.ensembleAt_posSemidef _ _ _)
            · exact le_rfl)]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        simp_rw [hsum_q]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun q _ => by
          split_ifs
          · exact posSemidef_trace_re_nonneg (M_sub.ensembleAt_posSemidef _ _ _)
          · exact le_rfl)]
        congr 1
        unfold nonHaltProbAt
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hu_term]
      rw [ENNReal.tsum_mul_left]; rfl

theorem single_pass_summary {Q_sub Q_mem Q_c Γ Γ' T : Type*}
    [Fintype Q_sub] [Fintype Q_mem] [Fintype Q_c] [Fintype Γ'] [Fintype T]
    [DecidableEq Q_sub] [DecidableEq Q_mem] [DecidableEq Q_c] [DecidableEq Γ'] [DecidableEq T]
    {k : ℕ} (M_sub : TwoWayQFA Q_sub Γ' T k) (V : VirtualSweepTranslator Q_mem Q_c Γ Γ')
    (w : List Γ) {N B : ℕ} {v : Fin N → List Γ'} (spec : VirtualSweepSpec V w v B) (r : Fin N) :
    let m₀ := (spec.anchor r ⟨0, by omega⟩).1
    let pos₀ := (spec.anchor r ⟨0, by omega⟩).2
    (⨆ t : ℕ, ∑ j : Fin ((v r).length + 2),
      (passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1,
        (spec.anchor r j).2)).trace.re) =
      M_sub.acceptProb (v r) ∧
    (∀ t : ℕ, ∀ c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length,
      (match c.1 with | .reset _ => True | _ => False) →
      passEnsembleAt M_sub V w m₀ pos₀ t c ≠ 0 →
      ∃ j : Fin ((v r).length + 2), c = (.reset (spec.anchor r j).1, (spec.anchor r j).2)) ∧
    (∑' t : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passEnsembleAt M_sub V w m₀ pos₀ t c).trace.re)) ≤
      ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r) := by
  set m₀ := (spec.anchor r ⟨0, by omega⟩).1
  set pos₀ := (spec.anchor r ⟨0, by omega⟩).2
  have hstep_ex : ∀ (j : Fin ((v r).length + 2)) (d : HeadDir),
      ∃ t : ℕ, t ≤ B ∧
        (V.stepCtrl (spec.anchor r j).1 d).Finishes w (spec.anchor r j).2 t
          ((spec.anchor r (d.moveFinClamp j)).1, inputTapeAt (v r) (d.moveFinClamp j))
          (spec.anchor r (d.moveFinClamp j)).2 := fun j d => spec.step_spec r j d
  choose tStep htStep_le htStep_fin using hstep_ex
  -- Graded virtual-step `run` density matrices `runE u t (q, j)`.
  set runE := passRunE M_sub (v r) tStep
  set freshAcc := passFreshAcc M_sub (v r) tStep
  set simStep := passSimStep M_sub V w spec r tStep
  obtain ⟨hrunE_zero_of_halt, hrunE_bdd, hrunE_lt, hrunE_psd, hrunE_sum, hmatch⟩ :=
    single_pass_match M_sub V w spec r tStep htStep_le htStep_fin
  -- Now extract all three conclusions of `single_pass_summary` from `hmatch`!
  -- First, note `freshAcc u t' j` is `PosSemidef` and `= 0` for `t' > u * (B + 1) + 1`.
  have hfresh_psd : ∀ u t' j, (freshAcc u t' j).PosSemidef := by
    intro u t' j
    refine Matrix.PosSemidef.add (by
        split_ifs
        · exact zeroDensity_posSemidef k
        · exact Matrix.PosSemidef.zero)
      (posSemidef_sum _ _ fun q _ => by
        split_ifs
        · exact Matrix.PosSemidef.zero
        · refine posSemidef_sum _ _ fun τ _ => by
            split_ifs
            · exact posSemidef_sum _ _ fun idx _ =>
              posSemidef_mul_conjTranspose_same (hrunE_psd _ _ _) _
            · exact Matrix.PosSemidef.zero)
  have hfresh_bdd : ∀ u t' j, u * (B + 1) + 1 < t' → freshAcc u t' j = 0 := by
    intro u t' j ht'
    have ht0 : t' ≠ 0 := by omega
    simp only [freshAcc, passFreshAcc, ht0, false_and, and_false, ↓reduceIte, zero_add, or_false]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun τ _ => ?_
      split_ifs
      · simp [hrunE_bdd u (t' - 1) (q, j) (by omega)]
      · rfl
  -- Summing `freshAcc u t' j` over `t'` and `j` telescopes `M_sub.acceptProbAt (v r)`!
  have hfresh_telescope : ∀ U : ℕ,
      ∑ u ∈ Finset.range (U + 1), ∑ t' ∈ Finset.range (U * (B + 1) + 2),
        ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re =
      M_sub.acceptProbAt (v r) (U + 1) := by
    intro U
    -- For each `u ≤ U`:
    have hu_eq : ∀ u ∈ Finset.range (U + 1),
        ∑ t' ∈ Finset.range (U * (B + 1) + 2), ∑ j : Fin ((v r).length +
          2), (freshAcc u t' j).trace.re =
        (if u = 0 then M_sub.acceptProbAt (v r) 0 else 0) +
          (M_sub.acceptProbAt (v r) (u + 1) - M_sub.acceptProbAt (v r) u) := by
      intro u hu
      have huU : u ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hsplit_t0 : ∑ t' ∈ Finset.range (U * (B + 1) + 2),
          ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re =
          (∑ j : Fin ((v r).length + 2), (freshAcc u 0 j).trace.re) +
          ∑ s ∈ Finset.range (U * (B + 1) + 1),
            ∑ j : Fin ((v r).length + 2), (freshAcc u (s + 1) j).trace.re := by
        rw [Finset.sum_range_succ']
        rw [add_comm]
      rw [hsplit_t0]
      congr 1
      · -- `t' = 0`: equals `M_sub.acceptProbAt (v r) 0` if `u = 0`, else `0`!
        by_cases hu0 : u = 0
        · subst hu0
          simp only [↓reduceIte, freshAcc, passFreshAcc, true_and, or_true, Finset.sum_const_zero,
            add_zero]
          unfold acceptProbAt ensembleAt initEnsemble initCfg
          by_cases h0a : M_sub.q0 = M_sub.qAcc
          · simp only [h0a]
            rw [Finset.sum_eq_single (0 : Fin ((v r).length + 2)),
              Finset.sum_eq_single (M_sub.qAcc, (0 : Fin ((v r).length + 2)))]
            · simp [trace_zeroDensity]
            · intro c _ hc; simp [hc]
            · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [h0a, and_false, ↓reduceIte]
            symm
            rw [Finset.sum_eq_zero fun c hc => ?_]
            · simp
            · have hst : c.1 = M_sub.qAcc := (Finset.mem_filter.mp hc).2
              have hne : c ≠ (M_sub.q0, (0 : Fin ((v r).length + 2))) :=
                fun h => h0a (by rw [← hst, h])
              simp [hne]
        · simp [hu0, freshAcc, passFreshAcc]
      · -- `t' = s + 1`: equals `M_sub.acceptProbAt (v r) (u + 1) - M_sub.acceptProbAt (v r) u`!
        -- Express `M_sub.acceptProbAt (v r) (u + 1) - M_sub.acceptProbAt (v r) u` via `stepOp`.
        have hdiff : M_sub.acceptProbAt (v r) (u + 1) - M_sub.acceptProbAt (v r) u =
            ∑ j : Fin ((v r).length + 2), ∑ q : Q_sub,
              if q = M_sub.qAcc ∨ q = M_sub.qRej then 0
              else
                let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                ∑ τ : T, if (M_sub.deltaC q (inputTapeAt (v r) j) τ).1 = M_sub.qAcc then
                  ∑ idx : Fin op.numKraus, (op.kraus τ idx * M_sub.ensembleAt (v r) u (q,
                    j) * (op.kraus τ idx)ᴴ).trace.re
                else 0 := by
          unfold acceptProbAt
          conv_lhs => arg 1; simp only [ensembleAt]; unfold stepOp
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 =
            M_sub.qAcc),
              ((M_sub.ensembleAt (v r) u c + ∑ x, if x.1 = M_sub.qAcc ∨ x.1 = M_sub.qRej then 0 else
                  let op := M_sub.deltaQ x.1 (inputTapeAt (v r) x.2)
                  ∑ τ : T, if M_sub.nextCfg (v r) x τ = c then
                    ∑ idx : Fin op.numKraus,
                      op.kraus τ idx * M_sub.ensembleAt (v r) u x
                        * (op.kraus τ idx)ᴴ else 0).trace.re) -
              (M_sub.ensembleAt (v r) u c).trace.re =
              ∑ x : TwoWayQFACfg Q_sub (v r).length,
                if x.1 = M_sub.qAcc ∨ x.1 = M_sub.qRej then 0 else
                  let op := M_sub.deltaQ x.1 (inputTapeAt (v r) x.2)
                  ∑ τ : T, if M_sub.nextCfg (v r) x τ = c then
                    ∑ idx : Fin op.numKraus,
                      (op.kraus τ idx * M_sub.ensembleAt (v r) u x
                        * (op.kraus τ idx)ᴴ).trace.re else 0 := by
            intro c _
            rw [Matrix.trace_add, Complex.add_re, add_sub_cancel_left, Matrix.trace_sum,
              Complex.re_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · simp
            · rw [Matrix.trace_sum, Complex.re_sum]
              refine Finset.sum_congr rfl fun τ _ => ?_
              split_ifs
              · rw [Matrix.trace_sum, Complex.re_sum]
              · simp
          have hacc_simp : ∀ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q_sub (v r).length =>
            c.1 = M_sub.qAcc),
              (if c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej then M_sub.ensembleAt (v r) u c else 0) =
              M_sub.ensembleAt (v r) u c := fun c hc => by simp [(Finset.mem_filter.mp hc).2]
          rw [Finset.sum_congr rfl fun c hc => by rw [hacc_simp c hc, hterm c hc]]
          rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
          split_ifs
          · simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            have hnext_sum : ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q_sub (v r).length =>
              c.1 = M_sub.qAcc),
                (if M_sub.nextCfg (v r) (q, j) τ = c then
                  ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx *
                      M_sub.ensembleAt (v r) u (q, j) *
                      ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re else 0) =
                if (M_sub.deltaC q (inputTapeAt (v r) j) τ).1 = M_sub.qAcc then
                  ∑ idx : Fin (M_sub.deltaQ q (inputTapeAt (v r) j)).numKraus,
                    ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx *
                      M_sub.ensembleAt (v r) u (q, j) *
                      ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re else 0 := by
              by_cases ha : (M_sub.deltaC q (inputTapeAt (v r) j) τ).1 = M_sub.qAcc
              · simp only [ha, ↓reduceIte]
                rw [Finset.sum_eq_single (M_sub.nextCfg (v r) (q, j) τ)]
                · simp
                · intro c _ hc; simp [Ne.symm hc]
                · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
              · simp only [ha, ↓reduceIte]
                refine Finset.sum_eq_zero fun c hc => ?_
                have hne : M_sub.nextCfg (v r) (q, j) τ ≠ c :=
                  fun h => ha (by rw [← (Finset.mem_filter.mp hc).2, ← h]; rfl)
                simp [hne]
            exact hnext_sum
        rw [hdiff, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [freshAcc, passFreshAcc, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
          ↓reduceIte,
          zero_add, add_tsub_cancel_right, or_false]
        simp_rw [Matrix.trace_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hqh
        · simp
        · push Not at hqh
          simp_rw [Matrix.trace_sum, Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs
          · simp_rw [Matrix.trace_sum, Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            have hlin : ∑ s ∈ Finset.range (U * (B + 1) + 1),
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx * runE u s (q, j) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re =
                ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx *
                  (∑ s ∈ Finset.range (U * (B + 1) + 1), runE u s (q, j)) *
                  ((M_sub.deltaQ q (inputTapeAt (v r) j)).kraus τ idx)ᴴ).trace.re := by
              rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
            rw [hlin]
            have hsub_sum : ∑ s ∈ Finset.range (U * (B + 1) + 1), runE u s (q, j) =
                ∑ s ∈ Finset.range (u * (B + 1) + 1), runE u s (q, j) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun s _ hnot => ?_
              exact hrunE_bdd u s (q, j) (by simp only [Finset.mem_range, not_lt] at hnot; omega)
            rw [hsub_sum, hrunE_sum u (q, j) hqh.1 hqh.2]
          · simp
    rw [Finset.sum_congr rfl hu_eq, Finset.sum_add_distrib]
    have h0 : ∑ u ∈ Finset.range (U + 1), (if u = 0 then M_sub.acceptProbAt (v r) 0 else 0) =
        M_sub.acceptProbAt (v r) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ U)) h
    rw [h0, Finset.sum_range_sub (M_sub.acceptProbAt (v r)) (U + 1)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Conclusion 1: `⨆ t, ∑ j, (passEnsembleAt t (.reset ...)).trace.re = M_sub.acceptProb (v r)`
    have hsum_eq : ∀ t, ∑ j : Fin ((v r).length + 2),
        (passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1,
          (spec.anchor r j).2)).trace.re =
        ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1),
          ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := by
      intro t
      dsimp only [m₀, pos₀]
      simp_rw [(hmatch t).2.2.2.2.1, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => Finset.sum_comm
    simp_rw [hsum_eq]
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      have hle : ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1),
            ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re ≤
          ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t * (B + 1) + 2),
            ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := by
        calc
          ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1),
              ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re
              ≤ ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t + 1),
                ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re :=
            Finset.sum_le_sum fun t' ht' => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht'))))
              fun _ _ _ => Finset.sum_nonneg fun j _ =>
                posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
          _ = ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t + 1),
                ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := Finset.sum_comm
          _ ≤ ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t * (B + 1) + 2),
                ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by nlinarith [spec.hB]))
              fun _ _ _ => Finset.sum_nonneg fun j _ =>
                posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
      rw [hfresh_telescope t] at hle
      exact hle.trans (le_ciSup ⟨1, Set.forall_mem_range.mpr (M_sub.acceptProbAt_le_one (v r))⟩ (t +
        1))
    · refine ciSup_le fun U => ?_
      cases U with
      | zero =>
        refine le_trans ?_ (le_ciSup ⟨1, Set.forall_mem_range.mpr fun t => ?_⟩ 0)
        · have h0 := hfresh_telescope 0
          have hle : M_sub.acceptProbAt (v r) 0 ≤ M_sub.acceptProbAt (v r) 1 :=
            M_sub.acceptProbAt_mono (v r) (Nat.zero_le 1)
          -- Directly show `acceptProbAt 0 ≤ ∑ j, (passEnsembleAt 0 (.reset ...)).trace.re`.
          rw [Finset.range_one, Finset.sum_singleton, Finset.range_one, Finset.sum_singleton]
          unfold acceptProbAt ensembleAt initEnsemble initCfg
          by_cases h0a : M_sub.q0 = M_sub.qAcc
          · simp only [h0a, ↓reduceIte, freshAcc, passFreshAcc, true_and, or_true,
              Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single (0 : Fin ((v r).length + 2)),
              Finset.sum_eq_single (M_sub.qAcc, (0 : Fin ((v r).length + 2)))]
            · simp [trace_zeroDensity]
            · intro c _ hc; simp [hc]
            · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have h0z : ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg Q_sub (v r).length =>
                c.1 = M_sub.qAcc),
                (if c = (M_sub.q0, (0 : Fin ((v r).length + 2))) then
                  zeroDensity k else 0).trace.re = 0 :=
              Finset.sum_eq_zero fun c hc => by
                have hne : c ≠ (M_sub.q0, (0 : Fin ((v r).length + 2))) :=
                  fun h => h0a (by rw [← (Finset.mem_filter.mp hc).2, h])
                simp [hne]
            rw [show (⟨0, by omega⟩ : Fin ((v r).length + 2)) = 0 from rfl, h0z]
            exact Finset.sum_nonneg fun j _ => posSemidef_trace_re_nonneg (hfresh_psd 0 0 j)
        · rw [← hsum_eq t]
          have hle1 : ∑ j : Fin ((v r).length + 2),
              (passEnsembleAt M_sub V w m₀ pos₀ t (.reset (spec.anchor r j).1,
                (spec.anchor r j).2)).trace.re ≤
              ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t * (B + 1) + 2),
                ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := by
            rw [hsum_eq t]
            calc
              _ ≤ ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t + 1),
                    ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re :=
                Finset.sum_le_sum fun t' ht' => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp
                    ht'))))
                  fun _ _ _ => Finset.sum_nonneg fun j _ =>
                    posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
              _ = ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t + 1),
                    ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := Finset.sum_comm
              _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by nlinarith [spec.hB]))
                fun _ _ _ => Finset.sum_nonneg fun j _ =>
                  posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
          rw [hfresh_telescope t] at hle1
          exact hle1.trans (M_sub.acceptProbAt_le_one (v r) (t + 1))
      | succ U =>
        rw [← hfresh_telescope U]
        have hbdd : BddAbove (Set.range fun t => ∑ t' ∈ Finset.range (t + 1),
            ∑ u ∈ Finset.range (t' + 1), ∑ j : Fin ((v r).length +
              2), (freshAcc u t' j).trace.re) := by
          refine ⟨1, Set.forall_mem_range.mpr fun t => ?_⟩
          have h1 : ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t' + 1),
              ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re ≤
              M_sub.acceptProbAt (v r) (t + 1) := by
            rw [← hfresh_telescope t]
            calc
              _ ≤ ∑ t' ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (t + 1),
                    ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re :=
                Finset.sum_le_sum fun t' ht' => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp
                    ht'))))
                  fun _ _ _ => Finset.sum_nonneg fun j _ =>
                    posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
              _ = ∑ u ∈ Finset.range (t + 1), ∑ t' ∈ Finset.range (t + 1),
                    ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re := Finset.sum_comm
              _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by nlinarith [spec.hB]))
                fun _ _ _ => Finset.sum_nonneg fun j _ =>
                  posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
          exact h1.trans (M_sub.acceptProbAt_le_one (v r) (t + 1))
        refine le_trans ?_ (le_ciSup hbdd (U * (B + 1) + 1))
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun t' ht' => ?_
        have ht'_le : t' ≤ U * (B + 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
        -- `freshAcc u t' = 0` for `u > t'` because `runE u (t' - 1) = 0`!
        by_cases hUt : U ≤ t'
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hUt))
            fun _ _ _ => Finset.sum_nonneg fun j _ => posSemidef_trace_re_nonneg (hfresh_psd _ _ _)
        · have hzero_hi : ∀ u ∈ Finset.range (U + 1), u ∉ Finset.range (t' + 1) →
              ∑ j : Fin ((v r).length + 2), (freshAcc u t' j).trace.re = 0 := by
            intro u _ hu
            have hut : t' < u := by simp only [Finset.mem_range, not_lt] at hu; omega
            refine Finset.sum_eq_zero fun j _ => ?_
            have hu0 : u ≠ 0 := by omega
            simp only [freshAcc, passFreshAcc, hu0, false_and, ↓reduceIte, zero_add]
            have hzero_q : ∑ q : Q_sub, (if q = M_sub.qAcc ∨ q = M_sub.qRej ∨
              t' = 0 then (0 : Matrix _ _ ℂ) else
                let op := M_sub.deltaQ q (inputTapeAt (v r) j)
                ∑ τ : T, if (M_sub.deltaC q (inputTapeAt (v r) j) τ).1 = M_sub.qAcc then
                  ∑ idx : Fin op.numKraus, op.kraus τ idx * runE u (t' -
                    1) (q, j) * (op.kraus τ idx)ᴴ else 0) = 0 := by
              refine Finset.sum_eq_zero fun q _ => ?_
              split_ifs
              · rfl
              · refine Finset.sum_eq_zero fun τ _ => ?_
                split_ifs
                · simp [runE, hrunE_lt u (t' - 1) (q, j) (by omega)]
                · rfl
            rw [hzero_q, Matrix.trace_zero, Complex.zero_re]
          exact le_of_eq (Finset.sum_subset (Finset.range_mono (by omega)) hzero_hi).symm
  · -- Conclusion 2: support of `.reset`
    intro t c hc hne
    by_contra hnot
    push Not at hnot
    exact hne ((hmatch t).2.2.2.2.2 c hc hnot)
  · -- Conclusion 3: expected non-halting time in `run ∪ step` ≤ `(B + 1) * expectedTime (v r)`
    have hsplit_rs : ∀ t,
        (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
          (passEnsembleAt M_sub V w m₀ pos₀ t c).trace.re) =
        (∑ u ∈ Finset.range (t + 1), ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
          (runE u t c).trace.re) +
        (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
          (simStep t c).trace.re) := by
      intro t
      have hpart : ∀ f : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length → ℝ,
          (∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
              ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) =
                true), f c) =
          (∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
              ((match c.1 with | .run _ _ _ => true | _ => false) : Bool) = true), f c) +
          (∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
              ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true), f c) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> simp
      rw [hpart]
      congr 1
      · -- `run` part!
        let eRun : (Q_sub × Fin ((v r).length + 2)) →
            TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length :=
          fun x => (.run x.1 (spec.anchor r x.2).1 (inputTapeAt (v r) x.2), (spec.anchor r x.2).2)
        have heRun_inj : Function.Injective eRun := fun a b h => by
          rcases a with ⟨qa, ja⟩; rcases b with ⟨qb, jb⟩
          dsimp only [eRun] at h
          have h1 := SweepState.run.inj (congrArg Prod.fst h)
          have h2 := congrArg Prod.snd h
          exact Prod.ext h1.1 (spec.anchor_inj r (Prod.ext h1.2.1 h2))
        rw [Finset.sum_filter, ← Finset.sum_subset (s₁ :=
          Finset.univ.image eRun) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => heRun_inj h)]
          dsimp only [m₀, pos₀]
          simp only [eRun, ↓reduceIte, (hmatch t).1, Matrix.trace_sum, Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej
          · simp [hc, runE]
          · have hhalt : c.1 = M_sub.qAcc ∨ c.1 = M_sub.qRej := by tauto
            simp [hc, hrunE_zero_of_halt u t c hhalt]
        · intro x _ hx
          rcases x with ⟨_ | ⟨qx, mx, σx⟩ | _ | _ | _ | _ | _, px⟩ <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [m₀, pos₀]
          rw [(hmatch t).2.1 _ trivial fun q j h => hx (Finset.mem_image.mpr ⟨(q, j),
            Finset.mem_univ _, h.symm⟩)]
          simp
      · -- `step` part!
        refine Finset.sum_congr rfl fun c hc => ?_
        have hst : match c.1 with | .step _ _ _ _ => True | _ => False := by
          have h1 := (Finset.mem_filter.mp hc).2
          rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> trivial
        dsimp only [m₀, pos₀]
        rw [(hmatch t).2.2.1 c hst]
    -- Bound the `run` sum over `t` by `M_sub.expectedTime (v r)` and the `step` sum over `t` by `B
    -- * M_sub.expectedTime (v r)`!
    have hrun_tsum : (∑' t : ℕ, ENNReal.ofReal
          (∑ u ∈ Finset.range (t + 1), ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
            (runE u t c).trace.re)) = M_sub.expectedTime (v r) := by
      have hterm : ∀ t, ENNReal.ofReal
          (∑ u ∈ Finset.range (t + 1), ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
            (runE u t c).trace.re) =
          ∑' u : ℕ, ENNReal.ofReal (∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
            (runE u t c).trace.re) := by
        intro t
        rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun c _ =>
          posSemidef_trace_re_nonneg (hrunE_psd _ _ _))]
        symm
        refine tsum_eq_sum fun u hu => ?_
        have htu : t < u := by simp only [Finset.mem_range, not_lt] at hu; omega
        have hz : ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
            (runE u t c).trace.re = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [runE, hrunE_lt u t c htu]
        simp [hz]
      rw [tsum_congr hterm]
      rw [tsum_comm]
      unfold expectedTime nonHaltProbAt
      refine tsum_congr fun u => ?_
      rw [tsum_eq_sum (s := Finset.range (u * (B + 1) + 1))]
      · rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun c _ =>
        posSemidef_trace_re_nonneg (hrunE_psd _ _ _))]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hnh := (Finset.mem_filter.mp hc).2
        rw [← Complex.re_sum, ← Matrix.trace_sum, hrunE_sum u c hnh.1 hnh.2]
      · intro t ht
        have hgt : u * (B + 1) < t := by simp only [Finset.mem_range, not_lt] at ht; omega
        have hz : ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
            (runE u t c).trace.re = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [runE, hrunE_bdd u t c hgt]
        simp [hz]
    have hstep_tsum := pass_step_tsum_le M_sub V w spec r tStep htStep_le htStep_fin
      hrunE_bdd hrunE_lt hrunE_psd hrunE_sum
    have hsum_ofReal : ∀ t,
        ENNReal.ofReal (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
          (passEnsembleAt M_sub V w m₀ pos₀ t c).trace.re) =
        ENNReal.ofReal (∑ u ∈ Finset.range (t + 1), ∑ c ∈ Finset.univ.filter
            (fun c : TwoWayQFACfg Q_sub (v r).length => c.1 ≠ M_sub.qAcc ∧ c.1 ≠ M_sub.qRej),
          (runE u t c).trace.re) +
        ENNReal.ofReal (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
          (simStep t c).trace.re) := by
      intro t
      rw [hsplit_rs t, ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          posSemidef_trace_re_nonneg (hrunE_psd _ _ _))
        (Finset.sum_nonneg fun c hc => by
          have hst : match c.1 with | .step _ _ _ _ => True | _ => False := by
            have h1 := (Finset.mem_filter.mp hc).2
            rcases c with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> trivial
          rw [show simStep t c = passEnsembleAt M_sub V w (spec.anchor r ⟨0, by omega⟩).1
            (spec.anchor r ⟨0, by omega⟩).2 t c from ((hmatch t).2.2.1 c hst).symm]
          exact posSemidef_trace_re_nonneg (passEnsembleAt_posSemidef _ _ _ _ _ _ _))]
    change (∑' t : ℕ, ENNReal.ofReal
      (∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
        ((match c.1 with | .run _ _ _ | .step _ _ _ _ => true | _ => false) : Bool) = true),
        (passEnsembleAt M_sub V w m₀ pos₀ t c).trace.re)) ≤ _
    simp_rw [hsum_ofReal]
    rw [tsum_add, hrun_tsum]
    calc
      M_sub.expectedTime (v r) +
        (∑' t, ENNReal.ofReal (∑ c ∈ Finset.univ.filter
          (fun c : TwoWayQFACfg (SweepState Q_sub Q_mem Q_c Γ') w.length =>
            ((match c.1 with | .step _ _ _ _ => true | _ => false) : Bool) = true),
            (simStep t c).trace.re))
          ≤ M_sub.expectedTime (v r) + ENNReal.ofReal (B : ℝ) * M_sub.expectedTime (v r) :=
        add_le_add le_rfl hstep_tsum
      _ = ENNReal.ofReal ((B + 1 : ℕ) : ℝ) * M_sub.expectedTime (v r) := by
        rw [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg B) zero_le_one,
          ENNReal.ofReal_one, add_mul, one_mul, add_comm]

end TwoWayQFA

end CslibFrontier.Computability
