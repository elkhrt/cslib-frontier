module

public import CslibFrontier.Computability.Complexity.ProbabilisticTuringMachine
public import CslibFrontier.Probability.MarkovChain.AbsorptionBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Collapse for Two-Way Probabilistic Turing Machines

This module represents a space-bounded probabilistic Turing machine on an input `u ++ w ++ v` as a
finite-state Markov chain and proves the exact block-collapse identity expressing the acceptance
probability on `u ++ w ++ v` in terms of the `w`-dependent boundary summary matrix
`wordSummary M w hw s` (size `2 K × (2 K + 3)`) and the `w`-independent context summary
`outsideSummary M u v s hs`.

## Main definitions

* `CslibFrontier.Computability.PTMIntState`, `CslibFrontier.Computability.PTMNHInt`: internal and
  non-halting internal configurations of a space-`s` PTM.
* `CslibFrontier.Computability.ptmKernel`: the full space-`s` Markov kernel of `M` on `x`.
* `CslibFrontier.Computability.insideKernel`, `CslibFrontier.Computability.wordSummary`: the
  inside-`w`
  Markov kernel and boundary summary matrix depending only on `M, w, s`.
* `CslibFrontier.Computability.outsideIdxKernel`, `CslibFrontier.Computability.outsideSummary`: the
  `w`-independent outside-`w` Markov kernel and summary matrix.
* `CslibFrontier.Computability.composedKernel`, `CslibFrontier.Computability.composedAcceptProb`:
  the
  `2 K`-state boundary Markov chain and its acceptance probability.

## Main results

* `CslibFrontier.Computability.ptm_acceptProbOn_eq_absorbProb`: exact identity between
  `M.acceptProbOn x s hs` and `absorbProb (ptmKernel M x s)`.
* `CslibFrontier.Computability.wordSummary_min_nonzero`: every nonzero entry of `wordSummary M w hw
  s`
  is at least `(1 / 2) ^ (K_nh * w.length)`.
* `CslibFrontier.Computability.ptm_acceptProbOn_eq_composed`: exact block-collapse identity
  `M.acceptProbOn (u ++ w ++ v) s hs = composedAcceptProb M u w v hw s hs`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators
open CslibFrontier.Probability.MarkovChain

variable {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]

/-- Internal (non-input-position) configuration of a space-`s` PTM. -/
abbrev PTMIntState (Q K : Type*) (s : ℕ) := Q × Fin s × (Fin s → K)

/-- Non-halting space-`s` PTM configurations on input of length `n`. -/
abbrev PTMTransient (M : PTM Q Γ K) (n s : ℕ) :=
  {c : PTMCfg Q K n s // c.state ≠ M.qAcc ∧ c.state ≠ M.qRej}

/-- Non-halting internal state of a space-`s` PTM. -/
abbrev PTMNHInt (M : PTM Q Γ K) (s : ℕ) :=
  {c : PTMIntState Q K s // c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej}

/-- Absorbing outcomes for the inside-`w` Markov chain. -/
abbrev WordOut (Q K : Type*) (s : ℕ) := (Bool × PTMIntState Q K s) ⊕ Bool

/-- Absorbing outcomes for the outside-`w` Markov chain. -/
abbrev OutsideOut (M : PTM Q Γ K) (s : ℕ) := (Bool × PTMNHInt M s) ⊕ Bool

/-- `w`-independent outside position index for `u ++ w ++ v`. -/
abbrev OutsideIdx (u v : List Γ) := Fin (u.length + 1) ⊕ Fin (v.length + 1)

/-- Full space-`s` Markov kernel of `M` on input `x` with absorbing outcomes `Bool`. -/
noncomputable def ptmKernel (M : PTM Q Γ K) (x : List Γ) (s : ℕ) :
    PTMTransient M x.length s → PTMTransient M x.length s ⊕ Bool → ℝ
  | v, Sum.inl v' => M.stepProb x s v.1 v'.1
  | v, Sum.inr true => ∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc, M.stepProb x s v.1 c'
  | v, Sum.inr false => ∑ c' : PTMCfg Q K x.length s with c'.state = M.qRej, M.stepProb x s v.1 c'

theorem ptmKernel_nonneg (M : PTM Q Γ K) (x : List Γ) (s : ℕ) (v : PTMTransient M x.length s)
    (o : PTMTransient M x.length s ⊕ Bool) : 0 ≤ ptmKernel M x s v o := by
  rcases o with v' | (⟨⟩ | ⟨⟩)
  · exact M.stepProb_nonneg x s v.1 v'.1
  · exact Finset.sum_nonneg fun c' _ => M.stepProb_nonneg x s v.1 c'
  · exact Finset.sum_nonneg fun c' _ => M.stepProb_nonneg x s v.1 c'

theorem ptmKernel_row (M : PTM Q Γ K) (x : List Γ) (s : ℕ) (v : PTMTransient M x.length s) :
    ∑ o : PTMTransient M x.length s ⊕ Bool, ptmKernel M x s v o = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [ptmKernel]
  have hpart : ∑ c' : PTMCfg Q K x.length s, M.stepProb x s v.1 c' =
      (∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc, M.stepProb x s v.1 c') +
      (∑ c' : PTMCfg Q K x.length s with c'.state = M.qRej, M.stepProb x s v.1 c') +
      (∑ c' : PTMCfg Q K x.length s with c'.state ≠ M.qAcc ∧ c'.state ≠ M.qRej,
        M.stepProb x s v.1 c') := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c' : PTMCfg Q K x.length s => c'.state = M.qAcc) (fun c' => M.stepProb x s v.1 c')
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun c' : PTMCfg Q K x.length s => c'.state ≠ M.qAcc))
      (fun c' => c'.state = M.qRej) (fun c' => M.stepProb x s v.1 c')
    have hf1 : (Finset.univ.filter (fun c' : PTMCfg Q K x.length s => c'.state ≠ M.qAcc)).filter
        (fun c' => c'.state = M.qRej) =
        Finset.univ.filter (fun c' : PTMCfg Q K x.length s => c'.state = M.qRej) := by
      ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact M.qAcc_ne_qRej.symm
    have hf2 : (Finset.univ.filter (fun c' : PTMCfg Q K x.length s => c'.state ≠ M.qAcc)).filter
        (fun c' => c'.state ≠ M.qRej) =
        Finset.univ.filter (fun c' : PTMCfg Q K x.length s => c'.state ≠ M.qAcc ∧
          c'.state ≠ M.qRej) := by
      ext c'; simp [Finset.mem_filter]
    rw [hf1, hf2] at h2
    linarith
  have hsub : ∑ v' : PTMTransient M x.length s, M.stepProb x s v.1 v'.1 =
      ∑ c' : PTMCfg Q K x.length s with c'.state ≠ M.qAcc ∧ c'.state ≠ M.qRej,
        M.stepProb x s v.1 c' := by
    refine Finset.sum_bij (fun v' _ => v'.1) ?_ ?_ ?_ ?_
    · intro v' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v'.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro c' hc'; exact ⟨⟨c', (Finset.mem_filter.mp hc').2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  linarith [M.sum_stepProb_eq_one x s v.1]

/-- Forward-backward relation equating `PTM.acceptProbAt` with `absorbProbAt (ptmKernel ...)`. -/
theorem ptm_acceptProbAt_eq_absorbProbAt (M : PTM Q Γ K) (x : List Γ) (s : ℕ) (hs : 0 < s)
    (hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej) (t : ℕ) :
    M.acceptProbAt x s hs t =
      absorbProbAt (ptmKernel M x s) t ⟨M.initCfg x s hs, hq0⟩ true := by
  have hfb : ∀ t₂ t₁ : ℕ,
      (∑ v : PTMTransient M x.length s,
        M.distAt x s hs t₁ v.1 * absorbProbAt (ptmKernel M x s) t₂ v true) +
        M.acceptProbAt x s hs t₁ = M.acceptProbAt x s hs (t₁ + t₂) := by
    intro t₂
    induction t₂ with
    | zero => intro t₁; simp [absorbProbAt]
    | succ t₂ ih =>
      intro t₁
      simp only [absorbProbAt, ptmKernel, mul_add, Finset.sum_add_distrib]
      have hcomm :
          (∑ v : PTMTransient M x.length s,
            M.distAt x s hs t₁ v.1 *
              ∑ w : PTMTransient M x.length s,
                M.stepProb x s v.1 w.1 * absorbProbAt (ptmKernel M x s) t₂ w true) =
          ∑ w : PTMTransient M x.length s,
            M.distAt x s hs (t₁ + 1) w.1 * absorbProbAt (ptmKernel M x s) t₂ w true := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hdist_w : M.distAt x s hs (t₁ + 1) w.1 =
            ∑ v : PTMTransient M x.length s, M.distAt x s hs t₁ v.1 * M.stepProb x s v.1 w.1 := by
          simp only [PTM.distAt]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun c : PTMCfg Q K x.length s => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej)]
          have hhalt_zero :
              ∑ c : PTMCfg Q K x.length s with ¬ (c.state ≠ M.qAcc ∧ c.state ≠ M.qRej),
                M.distAt x s hs t₁ c * M.stepProb x s c w.1 = 0 :=
            Finset.sum_eq_zero fun c hc => by
              have hst : c.state = M.qAcc ∨ c.state = M.qRej := by
                have := (Finset.mem_filter.mp hc).2; tauto
              have hne : w.1 ≠ c := fun he => by
                rcases hst with ha | hr
                · exact w.2.1 (he ▸ ha)
                · exact w.2.2 (he ▸ hr)
              simp [PTM.stepProb, hst, hne]
          rw [hhalt_zero, add_zero]
          symm
          refine Finset.sum_bij (fun (v : PTMTransient M x.length s) _ => v.1) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro c hc; exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hdist_w, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by ring
      have hacc_step :
          (∑ v : PTMTransient M x.length s,
            M.distAt x s hs t₁ v.1 *
              ∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc, M.stepProb x s v.1 c') +
            M.acceptProbAt x s hs t₁ = M.acceptProbAt x s hs (t₁ + 1) := by
        unfold PTM.acceptProbAt
        simp only [PTM.distAt]
        rw [Finset.sum_comm]
        have hsplit_c : ∀ c' : PTMCfg Q K x.length s, c'.state = M.qAcc →
            (∑ c : PTMCfg Q K x.length s, M.distAt x s hs t₁ c * M.stepProb x s c c') =
              M.distAt x s hs t₁ c' +
                ∑ v : PTMTransient M x.length s,
                  M.distAt x s hs t₁ v.1 * M.stepProb x s v.1 c' := by
          intro c' hc'
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun c : PTMCfg Q K x.length s => c.state ≠ M.qAcc ∧ c.state ≠ M.qRej), add_comm]
          congr 1
          · have hmem : c' ∈ Finset.univ.filter
                (fun c : PTMCfg Q K x.length s => ¬ (c.state ≠ M.qAcc ∧ c.state ≠ M.qRej)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h.1 hc'⟩
            symm
            rw [Finset.sum_eq_single c']
            · simp [PTM.stepProb, hc']
            · intro c hc hne
              have hst : c.state = M.qAcc ∨ c.state = M.qRej := by
                have := (Finset.mem_filter.mp hc).2; tauto
              simp [PTM.stepProb, hst, Ne.symm hne]
            · intro hnot; exact absurd hmem hnot
          · refine (Finset.sum_bij (fun (v : PTMTransient M x.length s) _ => v.1) ?_ ?_ ?_ ?_).symm
            · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro c hc; exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
        have hsum_acc :
            (∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc,
              ∑ c : PTMCfg Q K x.length s, M.distAt x s hs t₁ c * M.stepProb x s c c') =
            (∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc, M.distAt x s hs t₁ c') +
              ∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc,
                ∑ v : PTMTransient M x.length s,
                  M.distAt x s hs t₁ v.1 * M.stepProb x s v.1 c' := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c' hc' => hsplit_c c' (Finset.mem_filter.mp hc').2
        rw [Finset.sum_comm, hsum_acc]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        linarith
      have hih := ih (t₁ + 1)
      rw [show t₁ + 1 + t₂ = t₁ + t₂ + 1 from by omega] at hih
      rw [show t₁ + (t₂ + 1) = t₁ + t₂ + 1 from by omega]
      linarith
  have h0 := hfb t 0
  have hacc0 : M.acceptProbAt x s hs 0 = 0 := by
    unfold PTM.acceptProbAt
    refine Finset.sum_eq_zero fun c hc => ?_
    have hne : c ≠ M.initCfg x s hs := fun he =>
      hq0.1 (by rw [← (Finset.mem_filter.mp hc).2, he]; rfl)
    simp [PTM.distAt, hne]
  have hsum0 :
      (∑ v : PTMTransient M x.length s,
        M.distAt x s hs 0 v.1 * absorbProbAt (ptmKernel M x s) t v true) =
        absorbProbAt (ptmKernel M x s) t ⟨M.initCfg x s hs, hq0⟩ true := by
    rw [Finset.sum_eq_single ⟨M.initCfg x s hs, hq0⟩]
    · simp [PTM.distAt]
    · intro v _ hne
      have hne' : v.1 ≠ M.initCfg x s hs := fun he => hne (Subtype.ext he)
      simp [PTM.distAt, hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum0, hacc0, add_zero, zero_add] at h0
  exact h0.symm

theorem ptm_acceptProbOn_eq_absorbProb (M : PTM Q Γ K) (x : List Γ) (s : ℕ) (hs : 0 < s)
    (hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej) :
    M.acceptProbOn x s hs = absorbProb (ptmKernel M x s) ⟨M.initCfg x s hs, hq0⟩ true := by
  unfold PTM.acceptProbOn absorbProb
  congr 1; funext t
  exact ptm_acceptProbAt_eq_absorbProbAt M x s hs hq0 t

/-! ### Inside-`w` and outside-`w` kernels and summaries -/

/-- Inside-`w` transition target function. -/
noncomputable def insideNext {Q Γ K : Type*} (M : PTM Q Γ K) (w : List Γ) (s : ℕ)
    (c : PTMNHInt M s) (i : Fin w.length) (t : Q × K × HeadDir × HeadDir) :
    (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s :=
  open scoped Classical in
  let c' : PTMIntState Q K s :=
    (t.1, t.2.2.2.moveFinClamp c.1.2.1, Function.update c.1.2.2 c.1.2.1 t.2.1)
  if hacc : t.1 = M.qAcc then Sum.inr (Sum.inr true)
  else if hrej : t.1 = M.qRej then Sum.inr (Sum.inr false)
  else match t.2.2.1 with
    | .left =>
      if h0 : 0 < i.val then Sum.inl (⟨c', hacc, hrej⟩, ⟨i.val - 1, by omega⟩)
      else Sum.inr (Sum.inl (false, c'))
    | .stay => Sum.inl (⟨c', hacc, hrej⟩, i)
    | .right =>
      if h1 : i.val + 1 < w.length then Sum.inl (⟨c', hacc, hrej⟩, ⟨i.val + 1, h1⟩)
      else Sum.inr (Sum.inl (true, c'))

/-- Inside-`w` Markov kernel. -/
noncomputable def insideKernel (M : PTM Q Γ K) (w : List Γ) (s : ℕ) :
    (PTMNHInt M s × Fin w.length) → (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s → ℝ :=
  fun ⟨c, i⟩ o =>
    open scoped Classical in
    (((M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1)).filter
      (fun t => insideNext M w s c i t = o)).card : ℝ) /
    ((M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1)).card : ℝ)

theorem insideKernel_nonneg {Q Γ K : Type*} (M : PTM Q Γ K) (w : List Γ) (s : ℕ)
    (v : PTMNHInt M s × Fin w.length) (o : (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s) :
    0 ≤ insideKernel M w s v o := by
  unfold insideKernel; positivity

theorem insideKernel_row {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ)
    (v : PTMNHInt M s × Fin w.length) :
    ∑ o : (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s, insideKernel M w s v o = 1 := by
  classical
  unfold insideKernel
  have h12 := M.card_delta v.1.1.1 (TapeSym.sym (w.get v.2)) (v.1.1.2.2 v.1.1.2.1) v.1.2.1 v.1.2.2
  have hpos : 0 < (M.delta v.1.1.1 (TapeSym.sym (w.get v.2)) (v.1.1.2.2 v.1.1.2.1)).card := by omega
  rw [← Finset.sum_div]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (s := M.delta v.1.1.1 (TapeSym.sym (w.get v.2)) (v.1.1.2.2 v.1.1.2.1))
    (t := (Finset.univ : Finset ((PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s)))
    (g := insideNext M w s v.1 v.2)
  have hsumR :
      (∑ o : (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s,
        (((M.delta v.1.1.1 (TapeSym.sym (w.get v.2)) (v.1.1.2.2 v.1.1.2.1)).filter
          (fun t => insideNext M w s v.1 v.2 t = o)).card : ℝ)) =
        ((M.delta v.1.1.1 (TapeSym.sym (w.get v.2)) (v.1.1.2.2 v.1.1.2.1)).card : ℝ) := by
    exact_mod_cast (by simpa using hsum)
  rw [hsumR, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))]

theorem insideKernel_min_step {Q Γ K : Type*} (M : PTM Q Γ K) (w : List Γ) (s : ℕ)
    (v : PTMNHInt M s × Fin w.length) (o : (PTMNHInt M s × Fin w.length) ⊕ WordOut Q K s)
    (hpos : 0 < insideKernel M w s v o) :
    (1 / 2 : ℝ) ≤ insideKernel M w s v o := by
  classical
  rcases v with ⟨c, i⟩
  unfold insideKernel at hpos ⊢
  dsimp only at hpos ⊢
  have h12 := M.card_delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1) c.2.1 c.2.2
  set outs := M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1)
  have hc_pos : (0 : ℝ) < ((outs.filter (fun t => insideNext M w s c i t = o)).card : ℝ) := by
    by_contra hle
    have h0 : ((outs.filter (fun t => insideNext M w s c i t = o)).card : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (by positivity)
    rw [h0, zero_div] at hpos; linarith
  have hc_ge1 : (1 : ℝ) ≤ ((outs.filter (fun t => insideNext M w s c i t = o)).card : ℝ) := by
    have : 0 < (outs.filter (fun t => insideNext M w s c i t = o)).card := by
      exact_mod_cast hc_pos
    exact_mod_cast this
  have hden : (outs.card : ℝ) ≤ 2 := by rcases h12 with h1 | h2 <;> norm_cast <;> omega
  have hden_pos : (0 : ℝ) < (outs.card : ℝ) := by rcases h12 with h1 | h2 <;> norm_cast <;> omega
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  nlinarith

/-- The word summary matrix of `w` (`0 < w.length`). -/
noncomputable def wordSummary (M : PTM Q Γ K) (w : List Γ) (hw : 0 < w.length) (s : ℕ) :
    (Bool × PTMNHInt M s) → WordOut Q K s ⊕ Unit → ℝ
  | (side, c), Sum.inl o =>
    absorbProb (insideKernel M w s) (c, if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩) o
  | (side, c), Sum.inr () =>
    1 - ∑ o : WordOut Q K s,
      absorbProb (insideKernel M w s) (c, if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩) o

theorem wordSummary_nonneg {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q]
    (M : PTM Q Γ K) (w : List Γ) (hw : 0 < w.length) (s : ℕ)
    (e : Bool × PTMNHInt M s) (o : WordOut Q K s ⊕ Unit) :
    0 ≤ wordSummary M w hw s e o := by
  classical
  rcases e with ⟨side, c⟩
  rcases o with o | ⟨⟩
  · exact absorbProb_nonneg (insideKernel_nonneg M w s)
      (fun v => le_of_eq (insideKernel_row M w s v)) _ _
  · simp only [wordSummary]
    linarith [sum_absorbProb_le_one (insideKernel_nonneg M w s)
      (fun v => le_of_eq (insideKernel_row M w s v))
      (c, if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)]

theorem wordSummary_row {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q]
    (M : PTM Q Γ K) (w : List Γ) (hw : 0 < w.length) (s : ℕ)
    (e : Bool × PTMNHInt M s) :
    ∑ o : WordOut Q K s ⊕ Unit, wordSummary M w hw s e o = 1 := by
  rcases e with ⟨side, c⟩
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [wordSummary]; ring

theorem wordSummary_min_nonzero {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q]
    (M : PTM Q Γ K) (w : List Γ) (hw : 0 < w.length) (s : ℕ)
    (e : Bool × PTMNHInt M s) (o : WordOut Q K s ⊕ Unit)
    (hpos : 0 < wordSummary M w hw s e o) :
    ((1 / 2 : ℝ) ^ (Fintype.card (PTMNHInt M s) * w.length)) ≤ wordSummary M w hw s e o := by
  classical
  have hcard : Fintype.card (PTMNHInt M s × Fin w.length) =
    Fintype.card (PTMNHInt M s) * w.length := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases e with ⟨side, c⟩
  rcases o with o | ⟨⟩
  · exact pow_le_absorbProb_of_pos (insideKernel_nonneg M w s)
      (fun v => le_of_eq (insideKernel_row M w s v)) (by norm_num) (by norm_num)
      (insideKernel_min_step M w s) hpos
  · exact pow_le_loopProb_of_pos (insideKernel_nonneg M w s) (insideKernel_row M w s)
      (by norm_num) (by norm_num) (insideKernel_min_step M w s) hpos

/-- Tape symbol at an `OutsideIdx u v` position (independent of `w`). -/
def outsideTapeAt (u v : List Γ) : OutsideIdx u v → TapeSym Γ
  | Sum.inl i => if h0 : i.val = 0 then .leftEnd else .sym (u.get ⟨i.val - 1, by omega⟩)
  | Sum.inr j => if hj : j.val < v.length then .sym (v.get ⟨j.val, hj⟩) else .rightEnd

/-- Map `OutsideIdx u v` to a tape position in `u ++ w ++ v`. -/
def outsideIdxToPos (u w v : List Γ) : OutsideIdx u v → Fin ((u ++ w ++ v).length + 2)
  | Sum.inl i => ⟨i.val, by simp [List.length_append]; omega⟩
  | Sum.inr j => ⟨u.length + w.length + 1 + j.val, by simp [List.length_append]; omega⟩

theorem inputTapeAt_outsideIdxToPos (u w v : List Γ) (idx : OutsideIdx u v) :
    inputTapeAt (u ++ w ++ v) (outsideIdxToPos u w v idx) = outsideTapeAt u v idx := by
  rcases idx with i | j
  · simp only [outsideIdxToPos, outsideTapeAt, inputTapeAt]
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : i.val ≤ (u ++ w ++ v).length := by simp [List.length_append]; omega
      simp only [h0, h1, ↓reduceDIte]
      congr 1
      have hlt : i.val - 1 < u.length := by omega
      simp [List.getElem_append_left, hlt]
  · simp only [outsideIdxToPos, outsideTapeAt, inputTapeAt]
    have h0 : u.length + w.length + 1 + j.val ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    by_cases hj : j.val < v.length
    · have h1 : u.length + w.length + 1 + j.val ≤ (u ++ w ++ v).length := by
        simp [List.length_append]; omega
      simp only [h1, hj, ↓reduceDIte]
      congr 1
      have hge2 : u.length + w.length + 1 + j.val - 1 = u.length + w.length + j.val := by omega
      simp only [List.get_eq_getElem, hge2, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show u.length + w.length + j.val - u.length - w.length = j.val from by omega]
    · have h1 : ¬ (u.length + w.length + 1 + j.val ≤ (u ++ w ++ v).length) := by
        simp [List.length_append]; omega
      simp only [h1, hj, ↓reduceDIte]

/-- Outside-`w` transition target function (independent of `w`). -/
noncomputable def outsideNext {Q Γ K : Type*} (M : PTM Q Γ K) (u v : List Γ) (s : ℕ)
    (c : PTMNHInt M s) (idx : OutsideIdx u v) (t : Q × K × HeadDir × HeadDir) :
    (PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s :=
  open scoped Classical in
  let c' : PTMIntState Q K s :=
    (t.1, t.2.2.2.moveFinClamp c.1.2.1, Function.update c.1.2.2 c.1.2.1 t.2.1)
  if hacc : t.1 = M.qAcc then Sum.inr (Sum.inr true)
  else if hrej : t.1 = M.qRej then Sum.inr (Sum.inr false)
  else match idx with
    | Sum.inl i =>
      match t.2.2.1 with
      | .left =>
        if h0 : 0 < i.val then Sum.inl (⟨c', hacc, hrej⟩, Sum.inl ⟨i.val - 1, by omega⟩)
        else Sum.inl (⟨c', hacc, hrej⟩, Sum.inl i)
      | .stay => Sum.inl (⟨c', hacc, hrej⟩, Sum.inl i)
      | .right =>
        if h1 : i.val + 1 < u.length + 1 then
          Sum.inl (⟨c', hacc, hrej⟩, Sum.inl ⟨i.val + 1, h1⟩)
        else Sum.inr (Sum.inl (false, ⟨c', hacc, hrej⟩))
    | Sum.inr j =>
      match t.2.2.1 with
      | .left =>
        if h0 : 0 < j.val then Sum.inl (⟨c', hacc, hrej⟩, Sum.inr ⟨j.val - 1, by omega⟩)
        else Sum.inr (Sum.inl (true, ⟨c', hacc, hrej⟩))
      | .stay => Sum.inl (⟨c', hacc, hrej⟩, Sum.inr j)
      | .right =>
        if h1 : j.val + 1 < v.length + 1 then
          Sum.inl (⟨c', hacc, hrej⟩, Sum.inr ⟨j.val + 1, h1⟩)
        else Sum.inl (⟨c', hacc, hrej⟩, Sum.inr j)

/-- `w`-independent outside Markov kernel. -/
noncomputable def outsideIdxKernel (M : PTM Q Γ K) (u v : List Γ) (s : ℕ) :
    (PTMNHInt M s × OutsideIdx u v) → (PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s → ℝ :=
  fun ⟨c, idx⟩ o =>
    open scoped Classical in
    (((M.delta c.1.1 (outsideTapeAt u v idx) (c.1.2.2 c.1.2.1)).filter
      (fun t => outsideNext M u v s c idx t = o)).card : ℝ) /
    ((M.delta c.1.1 (outsideTapeAt u v idx) (c.1.2.2 c.1.2.1)).card : ℝ)

theorem outsideIdxKernel_nonneg {Q Γ K : Type*} (M : PTM Q Γ K) (u v : List Γ) (s : ℕ)
    (z : PTMNHInt M s × OutsideIdx u v) (o : (PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s) :
    0 ≤ outsideIdxKernel M u v s z o := by
  unfold outsideIdxKernel; positivity

theorem outsideIdxKernel_row {Q Γ K : Type*} [Fintype Q] [Fintype K] [DecidableEq Q]
    (M : PTM Q Γ K) (u v : List Γ) (s : ℕ)
    (z : PTMNHInt M s × OutsideIdx u v) :
    ∑ o : (PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s, outsideIdxKernel M u v s z o = 1 := by
  classical
  unfold outsideIdxKernel
  have h12 := M.card_delta z.1.1.1 (outsideTapeAt u v z.2) (z.1.1.2.2 z.1.1.2.1) z.1.2.1 z.1.2.2
  have hpos : 0 < (M.delta z.1.1.1 (outsideTapeAt u v z.2) (z.1.1.2.2 z.1.1.2.1)).card := by omega
  rw [← Finset.sum_div]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (s := M.delta z.1.1.1 (outsideTapeAt u v z.2) (z.1.1.2.2 z.1.1.2.1))
    (t := (Finset.univ : Finset ((PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s)))
    (g := outsideNext M u v s z.1 z.2)
  have hsumR :
      (∑ o : (PTMNHInt M s × OutsideIdx u v) ⊕ OutsideOut M s,
        (((M.delta z.1.1.1 (outsideTapeAt u v z.2) (z.1.1.2.2 z.1.1.2.1)).filter
          (fun t => outsideNext M u v s z.1 z.2 t = o)).card : ℝ)) =
        ((M.delta z.1.1.1 (outsideTapeAt u v z.2) (z.1.1.2.2 z.1.1.2.1)).card : ℝ) := by
    exact_mod_cast (by simpa using hsum)
  rw [hsumR, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))]

/-- The `w`-independent outside summary `P_out(u, v)`. -/
noncomputable def outsideSummary (M : PTM Q Γ K) (u v : List Γ) (s : ℕ) (hs : 0 < s) :
    Option (Bool × PTMIntState Q K s) → OutsideOut M s ⊕ Unit → ℝ
  | none, Sum.inl o =>
    if hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej then
      absorbProb (outsideIdxKernel M u v s)
        (⟨(M.q0, ⟨0, hs⟩, fun _ => M.blank), hq0⟩, Sum.inl ⟨0, by omega⟩) o
    else 0
  | none, Sum.inr () =>
    if hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej then
      1 - ∑ o : OutsideOut M s,
        absorbProb (outsideIdxKernel M u v s)
          (⟨(M.q0, ⟨0, hs⟩, fun _ => M.blank), hq0⟩, Sum.inl ⟨0, by omega⟩) o
    else 1
  | some (side, c), Sum.inl o =>
    if hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej then
      absorbProb (outsideIdxKernel M u v s)
        (⟨c, hc⟩, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩) o
    else if c.1 = M.qAcc then if o = Sum.inr true then 1 else 0
    else if o = Sum.inr false then 1 else 0
  | some (side, c), Sum.inr () =>
    if hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej then
      1 - ∑ o : OutsideOut M s, absorbProb (outsideIdxKernel M u v s)
        (⟨c, hc⟩, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩) o
    else 0

theorem outsideSummary_nonneg (M : PTM Q Γ K) (u v : List Γ) (s : ℕ) (hs : 0 < s)
    (e : Option (Bool × PTMIntState Q K s)) (o : OutsideOut M s ⊕ Unit) :
    0 ≤ outsideSummary M u v s hs e o := by
  rcases e with _ | ⟨side, c⟩
  · rcases o with o | ⟨⟩ <;> simp only [outsideSummary] <;> split_ifs
    · exact absorbProb_nonneg (outsideIdxKernel_nonneg M u v s)
        (fun z => le_of_eq (outsideIdxKernel_row M u v s z)) _ _
    · exact le_rfl
    · linarith [sum_absorbProb_le_one (outsideIdxKernel_nonneg M u v s)
        (fun z => le_of_eq (outsideIdxKernel_row M u v s z))
        (⟨(M.q0, ⟨0, hs⟩, fun _ => M.blank), ‹_›⟩, Sum.inl ⟨0, by omega⟩)]
    · norm_num
  · rcases o with o | ⟨⟩
    · simp only [outsideSummary]
      by_cases hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        exact absorbProb_nonneg (outsideIdxKernel_nonneg M u v s)
          (fun z => le_of_eq (outsideIdxKernel_row M u v s z)) _ _
      · rw [dite_eq_right_of_eq_false (eq_false hc)]; split_ifs <;> norm_num
    · simp only [outsideSummary]
      by_cases hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        linarith [sum_absorbProb_le_one (outsideIdxKernel_nonneg M u v s)
          (fun z => le_of_eq (outsideIdxKernel_row M u v s z))
          (⟨c, hc⟩, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩)]
      · rw [dite_eq_right_of_eq_false (eq_false hc)]

theorem outsideSummary_row (M : PTM Q Γ K) (u v : List Γ) (s : ℕ) (hs : 0 < s)
    (e : Option (Bool × PTMIntState Q K s)) :
    ∑ o : OutsideOut M s ⊕ Unit, outsideSummary M u v s hs e o = 1 := by
  rcases e with _ | ⟨side, c⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [outsideSummary]
    by_cases hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej
    · simp only [dite_eq_left_of_eq_true (eq_true hq0)]; ring
    · simp [dite_eq_right_of_eq_false (eq_false hq0)]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [outsideSummary]
    by_cases hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej
    · simp only [dite_eq_left_of_eq_true (eq_true hc)]; ring
    · simp only [dite_eq_right_of_eq_false (eq_false hc), add_zero]
      by_cases hacc : c.1 = M.qAcc
      · simp only [hacc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hacc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The composed boundary Markov chain on `Bool × PTMNHInt M s`. -/
@[expose] noncomputable def composedKernel (M : PTM Q Γ K) (u w v : List Γ) (hw : 0 < w.length)
    (s : ℕ) (hs : 0 < s) :
    (Bool × PTMNHInt M s) → (Bool × PTMNHInt M s) ⊕ (Bool ⊕ Unit) → ℝ
  | e, Sum.inl e' =>
    ∑ x : Bool × PTMIntState Q K s,
      wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
        outsideSummary M u v s hs (some x) (Sum.inl (Sum.inl e'))
  | e, Sum.inr (Sum.inl b) =>
    wordSummary M w hw s e (Sum.inl (Sum.inr b)) +
      ∑ x : Bool × PTMIntState Q K s,
        wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
          outsideSummary M u v s hs (some x) (Sum.inl (Sum.inr b))
  | e, Sum.inr (Sum.inr ()) =>
    wordSummary M w hw s e (Sum.inr ()) +
      ∑ x : Bool × PTMIntState Q K s,
        wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
          outsideSummary M u v s hs (some x) (Sum.inr ())

theorem composedKernel_nonneg (M : PTM Q Γ K) (u w v : List Γ) (hw : 0 < w.length)
    (s : ℕ) (hs : 0 < s) (e : Bool × PTMNHInt M s)
    (o : (Bool × PTMNHInt M s) ⊕ (Bool ⊕ Unit)) :
    0 ≤ composedKernel M u w v hw s hs e o := by
  rcases o with e' | (b | ⟨⟩)
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (wordSummary_nonneg M w hw s e _)
      (outsideSummary_nonneg M u v s hs (some x) _)
  · exact add_nonneg (wordSummary_nonneg M w hw s e _)
      (Finset.sum_nonneg fun x _ => mul_nonneg (wordSummary_nonneg M w hw s e _)
        (outsideSummary_nonneg M u v s hs (some x) _))
  · exact add_nonneg (wordSummary_nonneg M w hw s e _)
      (Finset.sum_nonneg fun x _ => mul_nonneg (wordSummary_nonneg M w hw s e _)
        (outsideSummary_nonneg M u v s hs (some x) _))

theorem composedKernel_row (M : PTM Q Γ K) (u w v : List Γ) (hw : 0 < w.length)
    (s : ℕ) (hs : 0 < s) (e : Bool × PTMNHInt M s) :
    ∑ o : (Bool × PTMNHInt M s) ⊕ (Bool ⊕ Unit), composedKernel M u w v hw s hs e o = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [composedKernel, Finset.sum_add_distrib]
  have hcomb :
      (∑ e' : Bool × PTMNHInt M s, ∑ x : Bool × PTMIntState Q K s,
        wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
          outsideSummary M u v s hs (some x) (Sum.inl (Sum.inl e'))) +
      (∑ b : Bool, ∑ x : Bool × PTMIntState Q K s,
        wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
          outsideSummary M u v s hs (some x) (Sum.inl (Sum.inr b))) +
      (∑ x : Bool × PTMIntState Q K s,
        wordSummary M w hw s e (Sum.inl (Sum.inl x)) *
          outsideSummary M u v s hs (some x) (Sum.inr ())) =
      ∑ x : Bool × PTMIntState Q K s, wordSummary M w hw s e (Sum.inl (Sum.inl x)) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
    have hrow_out := outsideSummary_row M u v s hs (some x)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hrow_out
    rw [hrow_out, mul_one]
  have hrow_w := wordSummary_row M w hw s e
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hrow_w
  linarith

/-- Composed acceptance probability starting from the initial configuration. -/
@[expose] noncomputable def composedAcceptProb (M : PTM Q Γ K) (u w v : List Γ) (hw : 0 < w.length)
    (s : ℕ) (hs : 0 < s) : ℝ :=
  outsideSummary M u v s hs none (Sum.inl (Sum.inr true)) +
    ∑ e : Bool × PTMNHInt M s,
      outsideSummary M u v s hs none (Sum.inl (Sum.inl e)) *
        absorbProb (composedKernel M u w v hw s hs) e (Sum.inl true)

/-! ### Clean factored one-step expectation helper for block-collapse -/

private theorem ptm_step_expect_eq {s : ℕ} (M : PTM Q Γ K) (x : List Γ)
    (c : PTMTransient M x.length s) (y : PTMTransient M x.length s → ℝ) :
    ptmKernel M x s c (Sum.inr true) +
      ∑ c' : PTMTransient M x.length s, ptmKernel M x s c (Sum.inl c') * y c' =
    (∑ t ∈ M.delta c.1.state (inputTapeAt x c.1.inPos) (c.1.workTape c.1.workPos),
      if t.1 = M.qAcc then (1 : ℝ)
      else if hnh : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
          (PTM.applyTransition c.1 t).state ≠ M.qRej then y ⟨PTM.applyTransition c.1 t, hnh⟩
      else 0) /
    ((M.delta c.1.state (inputTapeAt x c.1.inPos) (c.1.workTape c.1.workPos)).card : ℝ) := by
  set outs := M.delta c.1.state (inputTapeAt x c.1.inPos) (c.1.workTape c.1.workPos)
  simp only [ptmKernel, PTM.stepProb, c.2.1, c.2.2, or_self, ↓reduceIte,
    div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  congr 1
  have h1 := Finset.sum_fiberwise_of_maps_to (s := outs)
    (t := (Finset.univ : Finset (PTMCfg Q K x.length s)))
    (g := PTM.applyTransition c.1) (fun _ _ => Finset.mem_univ _)
    (f := fun t => if t.1 = M.qAcc then (1 : ℝ) else 0)
  have h2 := Finset.sum_fiberwise_of_maps_to (s := outs)
    (t := (Finset.univ : Finset (PTMCfg Q K x.length s)))
    (g := PTM.applyTransition c.1) (fun _ _ => Finset.mem_univ _)
    (f := fun t => if h : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
        (PTM.applyTransition c.1 t).state ≠ M.qRej then y ⟨PTM.applyTransition c.1 t, h⟩ else 0)
  have ha : (∑ c' : PTMCfg Q K x.length s with c'.state = M.qAcc,
      ((outs.filter (fun t => PTM.applyTransition c.1 t = c')).card : ℝ)) =
      ∑ t ∈ outs, if t.1 = M.qAcc then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    trans ∑ c' : PTMCfg Q K x.length s,
      ∑ t ∈ outs with PTM.applyTransition c.1 t = c', if t.1 = M.qAcc then (1 : ℝ) else 0
    · refine Finset.sum_congr rfl fun c' _ => ?_
      have hcongr : ∑ t ∈ outs with PTM.applyTransition c.1 t = c',
          (if t.1 = M.qAcc then (1 : ℝ) else 0) =
          ∑ t ∈ outs with PTM.applyTransition c.1 t = c',
          (if c'.state = M.qAcc then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun t ht => by
          rw [← (Finset.mem_filter.mp ht).2]; rfl
      rw [hcongr]
      split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
    · rw [h1]
  have hb : (∑ c' : PTMTransient M x.length s,
      ((outs.filter (fun t => PTM.applyTransition c.1 t = c'.1)).card : ℝ) * y c') =
      ∑ t ∈ outs, if hnh : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
          (PTM.applyTransition c.1 t).state ≠ M.qRej then
        y ⟨PTM.applyTransition c.1 t, hnh⟩ else 0 := by
    trans ∑ c' : PTMCfg Q K x.length s,
      ∑ t ∈ outs with PTM.applyTransition c.1 t = c',
        if h : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
            (PTM.applyTransition c.1 t).state ≠ M.qRej then
          y ⟨PTM.applyTransition c.1 t, h⟩ else 0
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c' : PTMCfg Q K x.length s => c'.state ≠ M.qAcc ∧ c'.state ≠ M.qRej)]
      have h0 : ∑ c' : PTMCfg Q K x.length s with ¬ (c'.state ≠ M.qAcc ∧ c'.state ≠ M.qRej),
          ∑ t ∈ outs with PTM.applyTransition c.1 t = c',
            (if h : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
                (PTM.applyTransition c.1 t).state ≠ M.qRej then
              y ⟨PTM.applyTransition c.1 t, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun c' hc' => Finset.sum_eq_zero fun t ht => by
          have hnot : ¬ ((PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
              (PTM.applyTransition c.1 t).state ≠ M.qRej) :=
            (Finset.mem_filter.mp ht).2.symm ▸ (Finset.mem_filter.mp hc').2
          simp [hnot]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (c' : PTMTransient M x.length s) _ => c'.1) ?_ ?_ ?_ ?_
      · intro c' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c'.2⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro c' hc'; exact ⟨⟨c', (Finset.mem_filter.mp hc').2⟩, Finset.mem_univ _, rfl⟩
      · intro c' _
        have hcongr : ∑ t ∈ outs with PTM.applyTransition c.1 t = c'.1,
            (if h : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
                (PTM.applyTransition c.1 t).state ≠ M.qRej then
              y ⟨PTM.applyTransition c.1 t, h⟩ else 0) =
            ∑ t ∈ outs with PTM.applyTransition c.1 t = c'.1, y c' :=
          Finset.sum_congr rfl fun t ht => by
            have heq : PTM.applyTransition c.1 t = c'.1 := (Finset.mem_filter.mp ht).2
            have hnh : (PTM.applyTransition c.1 t).state ≠ M.qAcc ∧
                (PTM.applyTransition c.1 t).state ≠ M.qRej := by rw [heq]; exact c'.2
            rw [dite_eq_left_of_eq_true (eq_true hnh)]
            congr 1; exact Subtype.ext heq
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    · rw [h2]
  rw [ha, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by
    by_cases hacc : t.1 = M.qAcc
    · simp [PTM.applyTransition, hacc]
    · simp [PTM.applyTransition, hacc]

private noncomputable def kernelOf {α β γ : Type*} (outs : Finset γ) (g : γ → α ⊕ β)
    (o : α ⊕ β) : ℝ :=
  open scoped Classical in
  ((outs.filter (fun t => g t = o)).card : ℝ) / (outs.card : ℝ)

private theorem kernel_step_expect_eq {α β : Type*} [Fintype α] [Fintype β] {γ : Type*}
    (outs : Finset γ) (g : γ → α ⊕ β) (fIn : α → ℝ) (fOut : β → ℝ) :
    (∑ b : β, kernelOf outs g (Sum.inr b) * fOut b) +
      (∑ a : α, kernelOf outs g (Sum.inl a) * fIn a) =
    (∑ t ∈ outs, match g t with | Sum.inl a => fIn a | Sum.inr b => fOut b) / (outs.card : ℝ) := by
  classical
  unfold kernelOf
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  congr 1
  have h1 := Finset.sum_fiberwise_of_maps_to (s := outs) (t := (Finset.univ : Finset (α ⊕ β)))
    (g := g) (fun _ _ => Finset.mem_univ _)
    (f := fun t => match g t with | Sum.inl a => fIn a | Sum.inr b => fOut b)
  rw [add_comm, ← h1, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hcongr : ∑ t ∈ outs with g t = Sum.inl a,
        (match g t with | Sum.inl a' => fIn a' | Sum.inr b => fOut b) =
        ∑ t ∈ outs with g t = Sum.inl a, fIn a :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hcongr : ∑ t ∈ outs with g t = Sum.inr b,
        (match g t with | Sum.inl a => fIn a | Sum.inr b' => fOut b') =
        ∑ t ∈ outs with g t = Sum.inr b, fOut b :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- **Block-collapse theorem**:
`M.acceptProbOn (u ++ w ++ v) s hs = composedAcceptProb M u w v hw s hs`. -/
theorem ptm_acceptProbOn_eq_composed (M : PTM Q Γ K) (u w v : List Γ) (hw : 0 < w.length)
    (s : ℕ) (hs : 0 < s) (hq0 : M.q0 ≠ M.qAcc ∧ M.q0 ≠ M.qRej) :
    M.acceptProbOn (u ++ w ++ v) s hs = composedAcceptProb M u w v hw s hs := by
  let x := u ++ w ++ v
  rw [ptm_acceptProbOn_eq_absorbProb M x s hs hq0]
  let pFull : PTMTransient M x.length s → ℝ := fun c => absorbProb (ptmKernel M x s) c true
  let pComp : (Bool × PTMNHInt M s) → ℝ :=
    fun e => absorbProb (composedKernel M u w v hw s hs) e (Sum.inl true)
  let inPosOf (i : Fin w.length) : Fin (x.length + 2) :=
    ⟨u.length + 1 + i.val, by simp [x, List.length_append]; omega⟩
  let inToFull (ci : PTMNHInt M s × Fin w.length) : PTMTransient M x.length s :=
    ⟨⟨ci.1.1.1, inPosOf ci.2, ci.1.1.2.1, ci.1.1.2.2⟩, ci.1.2⟩
  let outToFull (ci : PTMNHInt M s × OutsideIdx u v) : PTMTransient M x.length s :=
    ⟨⟨ci.1.1.1, outsideIdxToPos u w v ci.2, ci.1.1.2.1, ci.1.1.2.2⟩, ci.1.2⟩
  have htape_in : ∀ i : Fin w.length, inputTapeAt x (inPosOf i) = TapeSym.sym (w.get i) := by
    intro i
    simp only [inPosOf, inputTapeAt, x]
    have h0 : u.length + 1 + i.val ≠ 0 := by omega
    have h1 : u.length + 1 + i.val ≤ (u ++ w ++ v).length := by simp [List.length_append]; omega
    simp only [h0, h1, ↓reduceDIte]
    congr 1; simp only [List.get_eq_getElem, List.append_assoc]
    simp only [show u.length + 1 + i.val - 1 = u.length + i.val from by omega,
      List.getElem_append_right (by omega : u.length ≤ u.length + i.val),
      show u.length + i.val - u.length = i.val from by omega,
      List.getElem_append_left i.isLt]
  -- Core one-step matching lemmas for ANY `F : PTMTransient M x.length s → ℝ`:
  have hmatch_in : ∀ (z : PTMNHInt M s × Fin w.length) (F : PTMTransient M x.length s → ℝ)
      (fOut : WordOut Q K s → ℝ),
      (fOut (Sum.inr true) = 1 ∧ fOut (Sum.inr false) = 0) →
      (∀ (side : Bool) (c : PTMNHInt M s),
        fOut (Sum.inl (side, c.1)) =
          F (outToFull (c, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩))) →
      (∑ b : WordOut Q K s, insideKernel M w s z (Sum.inr b) * fOut b) +
        (∑ z' : PTMNHInt M s × Fin w.length, insideKernel M w s z (Sum.inl z') * F (inToFull z')) =
      ptmKernel M x s (inToFull z) (Sum.inr true) +
        ∑ c' : PTMTransient M x.length s, ptmKernel M x s (inToFull z) (Sum.inl c') * F c' := by
    rintro ⟨c, i⟩ F fOut ⟨hfT, hfF⟩ hfExit
    rw [ptm_step_expect_eq M x (inToFull (c, i)) F]
    have hker := kernel_step_expect_eq
      (M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1))
      (insideNext M w s c i) (fun z' => F (inToFull z')) fOut
    have hlhs :
        (∑ b : WordOut Q K s, insideKernel M w s (c, i) (Sum.inr b) * fOut b) +
          (∑ z' : PTMNHInt M s × Fin w.length,
            insideKernel M w s (c, i) (Sum.inl z') * F (inToFull z')) =
        (∑ b : WordOut Q K s, kernelOf (M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1))
          (insideNext M w s c i) (Sum.inr b) * fOut b) +
        (∑ a : PTMNHInt M s × Fin w.length,
          kernelOf (M.delta c.1.1 (TapeSym.sym (w.get i)) (c.1.2.2 c.1.2.1))
            (insideNext M w s c i) (Sum.inl a) * F (inToFull a)) := by
      unfold insideKernel kernelOf; dsimp only; congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine congrArg (· * _) (congrArg (· / _) (congrArg Nat.cast (congrArg Finset.card ?_)))
        ext _; simp only [Finset.mem_filter]
      · refine Finset.sum_congr rfl fun a _ => ?_
        refine congrArg (· * _) (congrArg (· / _) (congrArg Nat.cast (congrArg Finset.card ?_)))
        ext _; simp only [Finset.mem_filter]
    rw [hlhs, hker]
    dsimp only [inToFull]
    rw [htape_in i]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hacc : t.1 = M.qAcc
    · simp [insideNext, hacc, hfT]
    · by_cases hrej : t.1 = M.qRej
      · have hnot : ¬ ((PTM.applyTransition
            ⟨c.1.1, inPosOf i, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qAcc ∧
            (PTM.applyTransition ⟨c.1.1, inPosOf i, c.1.2.1, c.1.2.2⟩ t).state ≠
              M.qRej) := fun h => h.2 hrej
        simp only [insideNext, hrej, hnot, M.qAcc_ne_qRej.symm, ↓reduceDIte, ↓reduceIte, hfF]
      · have hnh : (PTM.applyTransition
            ⟨c.1.1, inPosOf i, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qAcc ∧
            (PTM.applyTransition ⟨c.1.1, inPosOf i, c.1.2.1, c.1.2.2⟩ t).state ≠
              M.qRej := ⟨hacc, hrej⟩
        rw [dite_eq_left_of_eq_true (eq_true hnh)]
        simp only [insideNext, hacc, hrej, ↓reduceDIte, ↓reduceIte]
        cases td : t.2.2.1
        · by_cases h0 : 0 < i.val
          · simp only [h0, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
            · rfl
            · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                inPosOf]; omega
            · rfl
            · rfl
          · simp only [h0, ↓reduceDIte]
            rw [hfExit false ⟨_, hacc, hrej⟩]
            congr 1; apply Subtype.ext; ext
            · rfl
            · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?, inPosOf,
                outToFull, outsideIdxToPos]; omega
            · rfl
            · rfl
        · dsimp only; congr 1; apply Subtype.ext; ext
          · rfl
          · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?, inPosOf]
          · rfl
          · rfl
        · by_cases h1 : i.val + 1 < w.length
          · simp only [h1, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
            · rfl
            · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                inPosOf, x, List.length_append]; split_ifs <;> simp <;> omega
            · rfl
            · rfl
          · simp only [h1, ↓reduceDIte]
            rw [hfExit true ⟨_, hacc, hrej⟩]
            congr 1; apply Subtype.ext; ext
            · rfl
            · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?, inPosOf,
                outToFull, outsideIdxToPos, x, List.length_append]; split_ifs <;> simp <;> omega
            · rfl
            · rfl
  have hmatch_out : ∀ (z : PTMNHInt M s × OutsideIdx u v) (F : PTMTransient M x.length s → ℝ)
      (fOut : OutsideOut M s → ℝ),
      (fOut (Sum.inr true) = 1 ∧ fOut (Sum.inr false) = 0) →
      (∀ (side : Bool) (c : PTMNHInt M s),
        fOut (Sum.inl (side, c)) =
          F (inToFull (c, if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩))) →
      (∑ b : OutsideOut M s, outsideIdxKernel M u v s z (Sum.inr b) * fOut b) +
        (∑ z' : PTMNHInt M s × OutsideIdx u v,
          outsideIdxKernel M u v s z (Sum.inl z') * F (outToFull z')) =
      ptmKernel M x s (outToFull z) (Sum.inr true) +
        ∑ c' : PTMTransient M x.length s, ptmKernel M x s (outToFull z) (Sum.inl c') * F c' := by
    rintro ⟨c, idx⟩ F fOut ⟨hfT, hfF⟩ hfEnt
    rw [ptm_step_expect_eq M x (outToFull (c, idx)) F]
    have hker := kernel_step_expect_eq
      (M.delta c.1.1 (outsideTapeAt u v idx) (c.1.2.2 c.1.2.1))
      (outsideNext M u v s c idx) (fun z' => F (outToFull z')) fOut
    have hlhs :
        (∑ b : OutsideOut M s, outsideIdxKernel M u v s (c, idx) (Sum.inr b) * fOut b) +
          (∑ z' : PTMNHInt M s × OutsideIdx u v,
            outsideIdxKernel M u v s (c, idx) (Sum.inl z') * F (outToFull z')) =
        (∑ b : OutsideOut M s, kernelOf (M.delta c.1.1 (outsideTapeAt u v idx) (c.1.2.2 c.1.2.1))
          (outsideNext M u v s c idx) (Sum.inr b) * fOut b) +
        (∑ a : PTMNHInt M s × OutsideIdx u v,
          kernelOf (M.delta c.1.1 (outsideTapeAt u v idx) (c.1.2.2 c.1.2.1))
            (outsideNext M u v s c idx) (Sum.inl a) * F (outToFull a)) := by
      unfold outsideIdxKernel kernelOf; dsimp only; congr 1
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine congrArg (· * _) (congrArg (· / _) (congrArg Nat.cast (congrArg Finset.card ?_)))
        ext _; simp only [Finset.mem_filter]
      · refine Finset.sum_congr rfl fun a _ => ?_
        refine congrArg (· * _) (congrArg (· / _) (congrArg Nat.cast (congrArg Finset.card ?_)))
        ext _; simp only [Finset.mem_filter]
    rw [hlhs, hker]
    dsimp only [outToFull]
    rw [inputTapeAt_outsideIdxToPos u w v idx]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hacc : t.1 = M.qAcc
    · simp [outsideNext, hacc, hfT]
    · by_cases hrej : t.1 = M.qRej
      · have hnot : ¬ ((PTM.applyTransition
            ⟨c.1.1, outsideIdxToPos u w v idx, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qAcc ∧
            (PTM.applyTransition
              ⟨c.1.1, outsideIdxToPos u w v idx, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qRej) :=
          fun h => h.2 hrej
        simp only [outsideNext, hrej, hnot, M.qAcc_ne_qRej.symm, ↓reduceDIte, ↓reduceIte, hfF]
      · have hnh : (PTM.applyTransition
            ⟨c.1.1, outsideIdxToPos u w v idx, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qAcc ∧
            (PTM.applyTransition
              ⟨c.1.1, outsideIdxToPos u w v idx, c.1.2.1, c.1.2.2⟩ t).state ≠ M.qRej :=
          ⟨hacc, hrej⟩
        rw [dite_eq_left_of_eq_true (eq_true hnh)]
        simp only [outsideNext, hacc, hrej, ↓reduceDIte, ↓reduceIte]
        rcases idx with i | j
        · cases td : t.2.2.1
          · by_cases h0 : 0 < i.val
            · simp only [h0, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, h0]
              · rfl
              · rfl
            · simp only [h0, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, h0]
              · rfl
              · rfl
          · dsimp only; congr 1; apply Subtype.ext; ext <;>
              simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                outsideIdxToPos]
          · by_cases h1 : i.val + 1 < u.length + 1
            · simp only [h1, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · have hlt : i.val + 1 < x.length + 2 := by simp [x, List.length_append]; omega
                simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, hlt]
              · rfl
              · rfl
            · simp only [h1, ↓reduceDIte]
              rw [hfEnt false ⟨_, hacc, hrej⟩]
              congr 1; apply Subtype.ext; ext
              · rfl
              · have hlt : i.val + 1 < x.length + 2 := by simp [x, List.length_append]; omega
                simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, inToFull, inPosOf, hlt]; omega
              · rfl
              · rfl
        · cases td : t.2.2.1
          · by_cases h0 : 0 < j.val
            · simp only [h0, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos]; omega
              · rfl
              · rfl
            · simp only [h0, ↓reduceDIte]
              rw [hfEnt true ⟨_, hacc, hrej⟩]
              congr 1; apply Subtype.ext; ext
              · rfl
              · simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, inToFull, inPosOf]; omega
              · rfl
              · rfl
          · dsimp only; congr 1; apply Subtype.ext; ext <;>
              simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                outsideIdxToPos]
          · by_cases h1 : j.val + 1 < v.length + 1
            · simp only [h1, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · have hlt : u.length + w.length + 1 + j.val + 1 < x.length + 2 := by
                  simp [x, List.length_append]; omega
                simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, hlt]; omega
              · rfl
              · rfl
            · simp only [h1, ↓reduceDIte]; congr 1; apply Subtype.ext; ext
              · rfl
              · have hnot : ¬ (u.length + w.length + 1 + j.val + 1 < x.length + 2) := by
                  simp [x, List.length_append]; omega
                simp [td, PTM.applyTransition, HeadDir.moveFinClamp, HeadDir.moveFin?,
                  outsideIdxToPos, hnot]
              · rfl
              · rfl
  -- Now both directions (`composedAcceptProb ≤ pFull init` and `pFull init ≤ composedAcceptProb`)
  -- are 25-line corollaries of `hmatch_in` and `hmatch_out`!
  let evalWordOutFull : WordOut Q K s → ℝ
    | Sum.inl (side, c) =>
      if hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej then
        pFull (outToFull (⟨c, hc⟩, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length,
          by omega⟩))
      else if c.1 = M.qAcc then 1 else 0
    | Sum.inr true => 1
    | Sum.inr false => 0
  let evalOutsideOutFull : OutsideOut M s → ℝ
    | Sum.inl (side, c) => pFull (inToFull (c, if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩))
    | Sum.inr true => 1
    | Sum.inr false => 0
  have hfull_harm : ∀ c : PTMTransient M x.length s,
      ptmKernel M x s c (Sum.inr true) + ∑ c' : PTMTransient M x.length s,
        ptmKernel M x s c (Sum.inl c') * pFull c' = pFull c :=
    fun c => (absorbProb_eq_add_sum (ptmKernel_nonneg M x s)
      (fun z => le_of_eq (ptmKernel_row M x s z)) c true).symm
  have hin_le : ∀ z, ∑ o : WordOut Q K s, absorbProb (insideKernel M w s) z o * evalWordOutFull o ≤
    pFull (inToFull z) := by
    intro z
    refine sum_absorbProb_mul_le_of_superharmonic (y := evalWordOutFull)
      (x := fun z' => pFull (inToFull z')) (insideKernel_nonneg M w s)
      (fun v' => le_of_eq (insideKernel_row M w s v')) ?_ ?_ ?_ z
    · rintro (⟨side, c⟩ | (⟨⟩ | ⟨⟩)) <;> simp only [evalWordOutFull]
      · by_cases hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej
        · rw [dite_eq_left_of_eq_true (eq_true hc)]
          exact absorbProb_nonneg (ptmKernel_nonneg M x s)
            (fun z' => le_of_eq (ptmKernel_row M x s z')) _ _
        · rw [dite_eq_right_of_eq_false (eq_false hc)]; split_ifs <;> norm_num
      · exact le_rfl
      · norm_num
    · intro z'; exact absorbProb_nonneg (ptmKernel_nonneg M x s)
        (fun z'' => le_of_eq (ptmKernel_row M x s z'')) _ _
    · intro z'
      rw [hmatch_in z' pFull evalWordOutFull ⟨rfl, rfl⟩ (fun side c => by simp [evalWordOutFull,
        c.2])]
      exact le_of_eq (hfull_harm (inToFull z'))
  have hout_le : ∀ z, ∑ o : OutsideOut M s,
    absorbProb (outsideIdxKernel M u v s) z o * evalOutsideOutFull o ≤ pFull (outToFull z) := by
    intro z
    refine sum_absorbProb_mul_le_of_superharmonic (y := evalOutsideOutFull)
      (x := fun z' => pFull (outToFull z')) (outsideIdxKernel_nonneg M u v s)
      (fun z' => le_of_eq (outsideIdxKernel_row M u v s z')) ?_ ?_ ?_ z
    · rintro (⟨side, c⟩ | (⟨⟩ | ⟨⟩)) <;> simp only [evalOutsideOutFull]
      · exact absorbProb_nonneg (ptmKernel_nonneg M x s)
          (fun z' => le_of_eq (ptmKernel_row M x s z')) _ _
      · exact le_rfl
      · norm_num
    · intro z'; exact absorbProb_nonneg (ptmKernel_nonneg M x s)
        (fun z'' => le_of_eq (ptmKernel_row M x s z'')) _ _
    · intro z'
      rw [hmatch_out z' pFull evalOutsideOutFull ⟨rfl, rfl⟩ (fun _ _ => rfl)]
      exact le_of_eq (hfull_harm (outToFull z'))
  -- Direction 1: `composedAcceptProb ≤ pFull init`
  have hle1 : composedAcceptProb M u w v hw s hs ≤ pFull ⟨M.initCfg x s hs, hq0⟩ := by
    let entryToFull : Bool × PTMNHInt M s → PTMTransient M x.length s := fun e =>
      inToFull (e.2, if e.1 then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)
    have hcomp_le : ∀ e, pComp e ≤ pFull (entryToFull e) := by
      intro e
      refine absorbProb_le_of_superharmonic (composedKernel_nonneg M u w v hw s hs)
        (fun e' => absorbProb_nonneg (ptmKernel_nonneg M x s)
          (fun z => le_of_eq (ptmKernel_row M x s z)) _ _) ?_ e
      intro e₀
      have h1 := hin_le (e₀.2, if e₀.1 then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at h1
      have hT : evalWordOutFull (Sum.inr true) = 1 := rfl
      have hF : evalWordOutFull (Sum.inr false) = 0 := rfl
      simp only [hT, hF, mul_one, mul_zero, add_zero] at h1
      have hexit_le : ∀ y : Bool × PTMIntState Q K s,
          outsideSummary M u v s hs (some y) (Sum.inl (Sum.inr true)) +
            ∑ e' : Bool × PTMNHInt M s,
              outsideSummary M u v s hs (some y) (Sum.inl (Sum.inl e')) * pFull (entryToFull e') ≤
          evalWordOutFull (Sum.inl y) := by
        rintro ⟨side, c⟩
        simp only [outsideSummary, evalWordOutFull]
        by_cases hc : c.1 ≠ M.qAcc ∧ c.1 ≠ M.qRej
        · simp only [dite_eq_left_of_eq_true (eq_true hc)]
          have h2 := hout_le (⟨c, hc⟩, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length,
            by omega⟩)
          rw [Fintype.sum_sum_type, Fintype.sum_bool] at h2
          simp only [evalOutsideOutFull, mul_one, mul_zero, add_zero] at h2
          linarith
        · simp only [dite_eq_right_of_eq_false (eq_false hc)]
          by_cases hacc : c.1 = M.qAcc <;> simp [hacc]
      have hcomb_sum :
          composedKernel M u w v hw s hs e₀ (Sum.inr (Sum.inl true)) +
            ∑ e' : Bool × PTMNHInt M s,
              composedKernel M u w v hw s hs e₀ (Sum.inl e') * pFull (entryToFull e') ≤
            wordSummary M w hw s e₀ (Sum.inl (Sum.inr true)) +
              ∑ y : Bool × PTMIntState Q K s,
                wordSummary M w hw s e₀ (Sum.inl (Sum.inl y)) * evalWordOutFull (Sum.inl y) := by
        simp only [composedKernel, Finset.sum_mul]
        have hswap :
            (∑ e' : Bool × PTMNHInt M s, ∑ y : Bool × PTMIntState Q K s,
              wordSummary M w hw s e₀ (Sum.inl (Sum.inl y)) *
                outsideSummary M u v s hs (some y)
                  (Sum.inl (Sum.inl e')) * pFull (entryToFull e')) =
            ∑ y : Bool × PTMIntState Q K s,
              wordSummary M w hw s e₀ (Sum.inl (Sum.inl y)) *
                ∑ e' : Bool × PTMNHInt M s,
                  outsideSummary M u v s hs (some y) (Sum.inl (Sum.inl e')) * pFull (entryToFull e')
                    := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e' _ => by ring
        rw [add_assoc, hswap, ← Finset.sum_add_distrib]
        gcongr with y
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hexit_le y) (wordSummary_nonneg M w hw s e₀ _)
      rcases e₀ with ⟨side, c⟩
      exact hcomb_sum.trans (by simpa [wordSummary, entryToFull, add_comm] using h1)
    have hinit := hout_le (⟨(M.q0, ⟨0, hs⟩, fun _ => M.blank), hq0⟩, Sum.inl ⟨0, by omega⟩)
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at hinit
    simp only [evalOutsideOutFull, mul_one, mul_zero, add_zero] at hinit
    have hinit_eq : outToFull (⟨(M.q0, ⟨0, hs⟩, fun _ => M.blank), hq0⟩, Sum.inl ⟨0, by omega⟩) =
        ⟨M.initCfg x s hs, hq0⟩ := by apply Subtype.ext; ext <;> rfl
    rw [hinit_eq] at hinit
    calc
      composedAcceptProb M u w v hw s hs
        ≤ outsideSummary M u v s hs none (Sum.inl (Sum.inr true)) +
            ∑ e : Bool × PTMNHInt M s,
              outsideSummary M u v s hs none (Sum.inl (Sum.inl e)) * pFull (entryToFull e) := by
          unfold composedAcceptProb; gcongr with e
          · exact outsideSummary_nonneg M u v s hs none _
          · exact hcomp_le e
      _ ≤ pFull ⟨M.initCfg x s hs, hq0⟩ := by
        simpa [outsideSummary, hq0, entryToFull, add_comm] using hinit
  -- Direction 2: `pFull init ≤ composedAcceptProb`
  have hle2 : pFull ⟨M.initCfg x s hs, hq0⟩ ≤ composedAcceptProb M u w v hw s hs := by
    let evalOutComp : OutsideOut M s → ℝ
      | Sum.inl e => pComp e
      | Sum.inr true => 1
      | Sum.inr false => 0
    let evalWordComp : WordOut Q K s → ℝ
      | Sum.inl y =>
        outsideSummary M u v s hs (some y) (Sum.inl (Sum.inr true)) +
          ∑ e : Bool × PTMNHInt M s,
            outsideSummary M u v s hs (some y) (Sum.inl (Sum.inl e)) * pComp e
      | Sum.inr true => 1
      | Sum.inr false => 0
    let y : PTMTransient M x.length s → ℝ := fun c =>
      if h : c.1.inPos.val ≤ u.length ∨ u.length + w.length < c.1.inPos.val then
        let idx : OutsideIdx u v :=
          if hL : c.1.inPos.val ≤ u.length then Sum.inl ⟨c.1.inPos.val, by omega⟩
          else Sum.inr ⟨c.1.inPos.val - (u.length + w.length + 1), by
            have := c.1.inPos.isLt; simp [x, List.length_append] at this; omega⟩
        ∑ o : OutsideOut M s,
          absorbProb (outsideIdxKernel M u v s) (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩,
            idx) o *
            evalOutComp o
      else
        let pos : Fin w.length := ⟨c.1.inPos.val - (u.length + 1), by omega⟩
        ∑ o : WordOut Q K s,
          absorbProb (insideKernel M w s) (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos) o *
            evalWordComp o
    have hy_nn : ∀ c, 0 ≤ y c := by
      intro c; simp only [y]
      by_cases h : c.1.inPos.val ≤ u.length ∨ u.length + w.length < c.1.inPos.val
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        refine Finset.sum_nonneg fun o _ => mul_nonneg
          (absorbProb_nonneg (outsideIdxKernel_nonneg M u v s)
            (fun z => le_of_eq (outsideIdxKernel_row M u v s z)) _ _) ?_
        rcases o with e | (⟨⟩ | ⟨⟩)
        · exact absorbProb_nonneg (composedKernel_nonneg M u w v hw s hs)
            (fun z => le_of_eq (composedKernel_row M u w v hw s hs z)) _ _
        · exact le_rfl
        · norm_num
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        refine Finset.sum_nonneg fun o _ => mul_nonneg
          (absorbProb_nonneg (insideKernel_nonneg M w s)
            (fun z => le_of_eq (insideKernel_row M w s z)) _ _) ?_
        rcases o with z | (⟨⟩ | ⟨⟩)
        · exact add_nonneg (outsideSummary_nonneg M u v s hs (some z) _)
            (Finset.sum_nonneg fun e _ => mul_nonneg (outsideSummary_nonneg M u v s hs (some z) _)
              (absorbProb_nonneg (composedKernel_nonneg M u w v hw s hs)
                (fun e' => le_of_eq (composedKernel_row M u w v hw s hs e')) _ _))
        · exact le_rfl
        · norm_num
    have hy_entry : ∀ e : Bool × PTMNHInt M s,
        y (inToFull (e.2, if e.1 then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)) = pComp e := by
      rintro ⟨side, c⟩
      have hnotout : ¬ ((inPosOf (if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)).val ≤
        u.length ∨
          u.length + w.length < (inPosOf (if side then ⟨w.length -
            1, by omega⟩ else ⟨0, hw⟩)).val) := by
        cases side <;> simp only [inPosOf, Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [y, inToFull, hnotout, ↓reduceDIte]
      have hpos_eq : (⟨(inPosOf (if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩)).val -
        (u.length + 1), by
          cases side <;> simp [inPosOf] <;> omega⟩ : Fin w.length) =
          if side then ⟨w.length - 1, by omega⟩ else ⟨0, hw⟩ := by
        cases side <;> ext <;> simp [inPosOf]
      rw [hpos_eq, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [evalWordComp, mul_one, mul_zero, add_zero]
      dsimp only [pComp]
      rw [absorbProb_eq_add_sum (composedKernel_nonneg M u w v hw s hs)
        (fun e' => le_of_eq (composedKernel_row M u w v hw s hs e')) (side, c) (Sum.inl true)]
      simp only [composedKernel, wordSummary, Finset.sum_mul]
      have hswap :
          (∑ z : Bool × PTMIntState Q K s,
            absorbProb (insideKernel M w s) (c, if side then ⟨w.length -
              1, by omega⟩ else ⟨0, hw⟩) (Sum.inl z) *
              (outsideSummary M u v s hs (some z) (Sum.inl (Sum.inr true)) +
                ∑ e' : Bool × PTMNHInt M s,
                  outsideSummary M u v s hs (some z) (Sum.inl (Sum.inl e')) * pComp e')) =
          (∑ z : Bool × PTMIntState Q K s,
            absorbProb (insideKernel M w s) (c, if side then ⟨w.length -
              1, by omega⟩ else ⟨0, hw⟩) (Sum.inl z) *
              outsideSummary M u v s hs (some z) (Sum.inl (Sum.inr true))) +
          ∑ e' : Bool × PTMNHInt M s,
            (∑ z : Bool × PTMIntState Q K s,
              absorbProb (insideKernel M w s) (c, if side then ⟨w.length -
                1, by omega⟩ else ⟨0, hw⟩) (Sum.inl z) *
                outsideSummary M u v s hs (some z) (Sum.inl (Sum.inl e'))) * pComp e' := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun z _ => by ring
      dsimp only [pComp] at hswap ⊢
      rw [hswap]; simp_rw [Finset.sum_mul]; ring
    have hy_exit : ∀ (side : Bool) (c : PTMNHInt M s),
        y (outToFull (c, if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩)) =
          evalWordComp (Sum.inl (side, c.1)) := by
      intro side c
      have hout : (outsideIdxToPos u w v (if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length,
        by omega⟩)).val ≤ u.length ∨
          u.length + w.length < (outsideIdxToPos u w v (if side then Sum.inr ⟨0,
            by omega⟩ else Sum.inl ⟨u.length, by omega⟩)).val := by
        cases side <;> simp [outsideIdxToPos]
      simp only [y, outToFull, hout, ↓reduceDIte]
      have hidx_eq :
          (if hL : (outsideIdxToPos u w v (if side then Sum.inr ⟨0,
            by omega⟩ else Sum.inl ⟨u.length, by omega⟩)).val ≤ u.length
            then (Sum.inl ⟨(outsideIdxToPos u w v (if side then Sum.inr ⟨0,
              by omega⟩ else Sum.inl ⟨u.length, by omega⟩)).val, by omega⟩ : OutsideIdx u v)
            else Sum.inr ⟨(outsideIdxToPos u w v (if side then Sum.inr ⟨0,
              by omega⟩ else Sum.inl ⟨u.length, by omega⟩)).val - (u.length + w.length + 1), by
                cases side <;> simp [outsideIdxToPos] at hL ⊢⟩) =
          if side then Sum.inr ⟨0, by omega⟩ else Sum.inl ⟨u.length, by omega⟩ := by
        cases side
        · simp [outsideIdxToPos]
        · have hnot : ¬ (u.length + w.length + 1 + 0 ≤ u.length) := by omega
          simp [outsideIdxToPos, hnot]
      rw [hidx_eq, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [evalWordComp, evalOutComp, outsideSummary,
        dite_eq_left_of_eq_true (eq_true c.2), mul_one, mul_zero, add_zero]
      rw [add_comm]
    have hy_super : ∀ c : PTMTransient M x.length s,
        ptmKernel M x s c (Sum.inr true) + ∑ c' : PTMTransient M x.length s,
          ptmKernel M x s c (Sum.inl c') * y c' ≤ y c := by
      intro c; apply le_of_eq
      by_cases hout : c.1.inPos.val ≤ u.length ∨ u.length + w.length < c.1.inPos.val
      · let idx : OutsideIdx u v :=
          if hL : c.1.inPos.val ≤ u.length then Sum.inl ⟨c.1.inPos.val, by omega⟩
          else Sum.inr ⟨c.1.inPos.val - (u.length + w.length + 1), by
            have := c.1.inPos.isLt; simp [x, List.length_append] at this; omega⟩
        have hc_eq : c = outToFull (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, idx) := by
          apply Subtype.ext; ext <;> simp only [outToFull, outsideIdxToPos, idx]
          by_cases hL : c.1.inPos.val ≤ u.length
          · simp [hL]
          · simp [hL]; omega
        rw [hc_eq, ← hmatch_out _ y evalOutComp ⟨rfl, rfl⟩
          (fun side c' => by simp only [evalOutComp]; exact (hy_entry (side, c')).symm)]
        have hy_c : y (outToFull (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, idx)) =
            ∑ o : OutsideOut M s, absorbProb (outsideIdxKernel M u v s)
              (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, idx) o * evalOutComp o := by
          rw [← hc_eq]; simp [y, hout, idx]
        rw [hy_c]
        have h1 : ∀ o, absorbProb (outsideIdxKernel M u v s)
            (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, idx) o =
            outsideIdxKernel M u v s (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩,
              idx) (Sum.inr o) +
              ∑ z', outsideIdxKernel M u v s (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩,
                idx) (Sum.inl z') *
                absorbProb (outsideIdxKernel M u v s) z' o :=
          fun o => absorbProb_eq_add_sum (outsideIdxKernel_nonneg M u v s)
            (fun z => le_of_eq (outsideIdxKernel_row M u v s z)) _ o
        symm; simp_rw [h1, add_mul, Finset.sum_add_distrib]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        have hyz' : y (outToFull z') =
          ∑ o : OutsideOut M s, absorbProb (outsideIdxKernel M u v s) z' o * evalOutComp o := by
          rcases z' with ⟨c', i | j⟩
          · have hi : (outsideIdxToPos u w v (Sum.inl i)).val ≤ u.length := by
              simp [outsideIdxToPos]; omega
            simp only [y, outToFull, hi, true_or, ↓reduceDIte]
            rfl
          · have hgt : u.length + w.length < (outsideIdxToPos u w v (Sum.inr j)).val := by
              simp [outsideIdxToPos]; omega
            have hnot : ¬ (outsideIdxToPos u w v (Sum.inr j)).val ≤ u.length := by
              simp [outsideIdxToPos]; omega
            simp only [y, outToFull, hgt, hnot, or_true, ↓reduceDIte]
            have hjeq : (⟨(outsideIdxToPos u w v (Sum.inr j)).val - (u.length + w.length + 1), by
                simp [outsideIdxToPos]; omega⟩ : Fin (v.length + 1)) = j := by
              ext; simp [outsideIdxToPos]
            rw [hjeq]
        rw [hyz', Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring
      · let pos : Fin w.length := ⟨c.1.inPos.val - (u.length + 1), by omega⟩
        have hc_eq : c = inToFull (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos) := by
          apply Subtype.ext; ext <;> simp only [inToFull, inPosOf, pos]
          omega
        rw [hc_eq, ← hmatch_in _ y evalWordComp ⟨rfl, rfl⟩
          (fun side c' => (hy_exit side c').symm)]
        have hy_c : y (inToFull (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos)) =
            ∑ o : WordOut Q K s, absorbProb (insideKernel M w s)
              (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos) o * evalWordComp o := by
          rw [← hc_eq]; simp [y, hout, pos]
        rw [hy_c]
        have h1 : ∀ o, absorbProb (insideKernel M w s)
            (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos) o =
            insideKernel M w s (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩, pos) (Sum.inr o) +
              ∑ z', insideKernel M w s (⟨(c.1.state, c.1.workPos, c.1.workTape), c.2⟩,
                pos) (Sum.inl z') *
                absorbProb (insideKernel M w s) z' o :=
          fun o => absorbProb_eq_add_sum (insideKernel_nonneg M w s)
            (fun z => le_of_eq (insideKernel_row M w s z)) _ o
        symm; simp_rw [h1, add_mul, Finset.sum_add_distrib]; congr 1
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        have hyz' : y (inToFull z') =
          ∑ o : WordOut Q K s, absorbProb (insideKernel M w s) z' o * evalWordComp o := by
          have hnot' : ¬ ((inPosOf z'.2).val ≤ u.length ∨
            u.length + w.length < (inPosOf z'.2).val) := by
            simp [inPosOf]; omega
          simp only [y, inToFull, hnot', ↓reduceDIte]
          rw [show (⟨(inPosOf z'.2).val - (u.length + 1), by omega⟩ : Fin w.length) =
            z'.2 from by ext; simp [inPosOf]]
        rw [hyz', Finset.mul_sum]; exact Finset.sum_congr rfl fun o _ => by ring
    have hle_y := absorbProb_le_of_superharmonic (ptmKernel_nonneg M x s) hy_nn hy_super
      ⟨M.initCfg x s hs, hq0⟩
    have hy_init : y ⟨M.initCfg x s hs, hq0⟩ = composedAcceptProb M u w v hw s hs := by
      have h0le : (M.initCfg x s hs).inPos.val ≤ u.length := Nat.zero_le _
      simp only [y, h0le, true_or, ↓reduceDIte]
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [evalOutComp, mul_one, mul_zero, add_zero, composedAcceptProb, outsideSummary,
        dite_eq_left_of_eq_true (eq_true hq0)]
      rw [add_comm]
      rfl
    exact hy_init ▸ hle_y
  exact le_antisymm hle2 hle1

end CslibFrontier.Computability
