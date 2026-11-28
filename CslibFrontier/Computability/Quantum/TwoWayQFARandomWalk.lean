module

public import CslibFrontier.Computability.Quantum.TwoWayQFACombinators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Symmetric Random Walk Exit 2QCFA (Gambler's Ruin)

This module constructs an explicit 1-qubit algebraic-amplitude two-way quantum finite automaton
`randomWalkExitQFA` performing a 1D symmetric random walk on the input tape `▷ w ◁`: starting at
position `0`, stepping right to position `1`, and flipping a fair coin at each interior tape cell
to move left or right until hitting the left endmarker `▷` (reject) or the right endmarker `◁`
(accept). Using martingale potentials for Gambler's Ruin, we prove that its acceptance probability
is exactly `1 / (w.length + 1)` and its expected running time is at most `w.length + 2`.

## Main definitions

* `CslibFrontier.Computability.randomWalkExitQFA`: 1-qubit 2QCFA implementing a 1D symmetric random
  walk on `▷ w ◁`.

## Main results

* `CslibFrontier.Computability.randomWalkExitQFA_props`: `randomWalkExitQFA` accepts `w` with exact
  probability `1 / (w.length + 1)` and expected running time at most `w.length + 2`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix

private theorem rw_kraus_one {op₁ op₂ : SelectiveQuantumOp 1 Bool} (h : op₁ = op₂)
    (h1 : op₂.numKraus = 1) (τ : Bool) (ρ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (∑ idx : Fin op₁.numKraus, op₁.kraus τ idx * ρ * (op₁.kraus τ idx)ᴴ) =
      op₂.kraus τ ⟨0, by omega⟩ * ρ * (op₂.kraus τ ⟨0, by omega⟩)ᴴ := by
  subst h
  have heq : (Finset.univ : Finset (Fin op₁.numKraus)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
  rw [heq, Finset.sum_singleton]

/-- 1D symmetric random walk on `▷ w ◁`: starts at `0`, moves to `1`, then flips a fair coin
moving left/right until hitting `0` (`qRej`) or `w.length + 1` (`qAcc`). -/
noncomputable def randomWalkExitQFA {Γ : Type*} : TwoWayQFA (Fin 4) Γ Bool 1 where
  hk := one_pos
  deltaQ q σ :=
    match q.val, σ with
    | 1, .sym _ => SelectiveQuantumOp.fairCoin true false (by decide)
    | _, _ => SelectiveQuantumOp.idOp true
  deltaC q σ τ :=
    match q.val, σ with
    | 0, _ => (1, .right)
    | 1, .leftEnd => (3, .stay)
    | 1, .rightEnd => (2, .stay)
    | 1, .sym _ => (1, if τ then .right else .left)
    | _, _ => (q, .stay)
  q0 := 0
  tau0 := true
  qAcc := 2
  qRej := 3
  hAccNeRej := by decide

/-- Gambler's Ruin for `randomWalkExitQFA`: exact acceptance probability `1 / (w.length + 1)`
and linear expected running time `≤ w.length + 2`. -/
theorem randomWalkExitQFA_props {Γ : Type*} (w : List Γ) :
    (randomWalkExitQFA (Γ := Γ)).acceptProb w = 1 / ((w.length : ℝ) + 1) ∧
    (randomWalkExitQFA (Γ := Γ)).expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) + 2) := by
  set M := randomWalkExitQFA (Γ := Γ)
  set n := w.length
  let pAt : ℕ → Fin (n + 2) → ℝ := fun t i => (M.ensembleAt w t (1, i)).trace.re
  have hp_nonneg : ∀ t i, 0 ≤ pAt t i := fun t i =>
    posSemidef_trace_re_nonneg (M.ensembleAt_posSemidef w t (1, i))
  have h0_zero : ∀ t ≥ 1, ∀ i, M.ensembleAt w t (0, i) = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro i
      have hnh0 : ¬ ((0 : Fin 4) = M.qAcc ∨ (0 : Fin 4) = M.qRej) := by simp [M, randomWalkExitQFA]
      simp only [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp, hnh0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (0, ⟨0, by omega⟩)]
      · simp only [hnh0, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : M.nextCfg w (0, ⟨0, by omega⟩) τ ≠ (0, i) := by
          intro h; cases (congrArg Prod.fst h)
        simp only [hne, ↓reduceIte]
      · intro y _ hy
        split_ifs
        · rfl
        · simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M, randomWalkExitQFA, hy,
            ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ t _ iht =>
      intro i; unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      have hnh0 : ¬ ((0 : Fin 4) = M.qAcc ∨ (0 : Fin 4) = M.qRej) := by simp [M, randomWalkExitQFA]
      simp only [hnh0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
      · simp only [hyh, ↓reduceIte]
      · simp only [hyh, ↓reduceIte]
        by_cases hy0 : y.1 = 0
        · rw [show y = (0, y.2) from Prod.ext hy0 rfl, iht y.2]; simp
        · refine Finset.sum_eq_zero fun τ _ => ?_
          have hy1 : y.1 = 1 := by
            have h23 : ¬ (y.1 = 2 ∨ y.1 = 3) := hyh
            generalize hyq : y.1 = q at h23 hy0
            fin_cases q <;> simp_all
          have hne : M.nextCfg w y τ ≠ (0, i) := by
            intro h; have h1 := congrArg Prod.fst h
            simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, hy1] at h1
            cases hσ : inputTapeAt w y.2 <;> rw [hσ] at h1 <;> simp at h1
          simp only [hne, ↓reduceIte]
  have h1_at1 : ∀ i : Fin (n + 2), pAt 1 i = if i.val = 1 then 1 else 0 := by
    intro i; simp only [pAt]
    have hnh1 : ¬ ((1 : Fin 4) = M.qAcc ∨ (1 : Fin 4) = M.qRej) := by simp [M, randomWalkExitQFA]
    simp only [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp, hnh1, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single (0, ⟨0, by omega⟩)]
    · have hdQ : M.deltaQ 0 (inputTapeAt w ⟨0, by omega⟩) = SelectiveQuantumOp.idOp true := by
        rw [inputTapeAt_zero]; rfl
      have hnh0 : ¬ ((0 : Fin 4) = M.qAcc ∨ (0 : Fin 4) = M.qRej) := by simp [M, randomWalkExitQFA]
      simp only [hnh0, ↓reduceIte]
      rw [Finset.sum_eq_single true]
      · have hmv : HeadDir.right.moveFinClamp (⟨0, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := by
          apply Fin.ext
          simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 + 1 < n + 2 by omega]
        have hnc : M.nextCfg w (0, ⟨0, by omega⟩) true = (1, ⟨1, by omega⟩) := by
          simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, Fin.val_zero, hmv]
        rw [rw_kraus_one hdQ rfl, hnc]
        simp only [SelectiveQuantumOp.idOp, ↓reduceIte, Matrix.one_mul, Matrix.conjTranspose_one,
          Matrix.mul_one, TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M, randomWalkExitQFA]
        have hiff : ((1 : Fin 4), (⟨1, by omega⟩ : Fin (n + 2))) = (1, i) ↔ i.val = 1 := by
          simp [Prod.mk.injEq, Fin.ext_iff, eq_comm]
        simp only [hiff]; split_ifs <;> simp [trace_zeroDensity]
      · intro τ _ hτ
        rw [rw_kraus_one hdQ rfl]
        simp only [SelectiveQuantumOp.idOp, hτ, Bool.false_eq_true, ↓reduceIte,
          Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      split_ifs
      · rfl
      · simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M, randomWalkExitQFA, hy,
          ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfilt_q : ∀ (q : Fin 4) (f : TwoWayQFACfg (Fin 4) n → ℝ),
      ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg (Fin 4) n => c.1 = q), f c =
        ∑ pos : Fin (n + 2), f (q, pos) := fun q f => by
    let g : Fin (n + 2) → TwoWayQFACfg (Fin 4) n := fun pos => (q, pos)
    have hset : Finset.univ.filter (fun c : TwoWayQFACfg (Fin 4) n => c.1 = q) =
        Finset.univ.image g := by
      apply Finset.ext; intro c; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, g]
      exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
    rw [hset, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  have hstep_rec : ∀ t ≥ 1,
      (∀ i : Fin (n + 2), pAt (t + 1) i =
        (if h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n then
          (1 / 2 : ℝ) * pAt t ⟨i.val + 1, by omega⟩ else 0) +
        (if h : 1 ≤ i.val - 1 ∧ 1 ≤ i.val ∧ i.val - 1 ≤ n then
          (1 / 2 : ℝ) * pAt t ⟨i.val - 1, by omega⟩ else 0)) ∧
      M.acceptProbAt w (t + 1) = M.acceptProbAt w t + pAt t ⟨n + 1, by omega⟩ := by
    intro t ht
    have hfair_tr : ∀ (ρ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) (τ : Bool),
        ((SelectiveQuantumOp.fairCoin (k := 1) true false (by decide)).kraus τ
            ⟨0, by simp [SelectiveQuantumOp.fairCoin]⟩ * ρ *
          ((SelectiveQuantumOp.fairCoin (k := 1) true false (by decide)).kraus τ
            ⟨0, by simp [SelectiveQuantumOp.fairCoin]⟩)ᴴ).trace.re =
        (1 / 2 : ℝ) * ρ.trace.re := by
      intro ρ τ
      have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      cases τ <;> simp only [SelectiveQuantumOp.fairCoin, Bool.false_eq_true, or_true, true_or,
        ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, hconj, hsq,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re] <;> norm_num
    constructor
    · intro i
      simp only [pAt]
      change (M.stepOp w (M.ensembleAt w t) (1, i)).trace.re = _
      unfold TwoWayQFA.stepOp
      have hnh1 : ¬ ((1 : Fin 4) = M.qAcc ∨ (1 : Fin 4) = M.qRej) := by simp [M, randomWalkExitQFA]
      simp only [hnh1, ↓reduceIte, zero_add, Matrix.trace_sum, Complex.re_sum]
      have hy_filt : ∀ y : TwoWayQFACfg (Fin 4) n,
          (if y.1 = M.qAcc ∨ y.1 = M.qRej then (0 : Matrix _ _ ℂ)
           else ∑ τ : Bool, if M.nextCfg w y τ = (1, i) then
             ∑ j : Fin (M.deltaQ y.1 (inputTapeAt w y.2)).numKraus,
               (M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j * M.ensembleAt w t y *
                 ((M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j)ᴴ else 0).trace.re =
          if y.1 = 1 ∧ 1 ≤ y.2.val ∧ y.2.val ≤ n then
            (if HeadDir.right.moveFinClamp y.2 = i then (1 / 2 : ℝ) * pAt t y.2 else 0) +
            (if HeadDir.left.moveFinClamp y.2 = i then (1 / 2 : ℝ) * pAt t y.2 else 0)
          else 0 := by
        intro y
        by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
        · have hn1 : y.1 ≠ 1 := by
            rcases hyh with h | h <;> simp [M, randomWalkExitQFA] at h <;> simp [h]
          simp [hyh, hn1]
        · by_cases hy0 : y.1 = 0
          · rw [show y = (0, y.2) from Prod.ext hy0 rfl, h0_zero t ht y.2]; simp
          · have hy1 : y.1 = 1 := by
              have h23 : ¬ (y.1 = 2 ∨ y.1 = 3) := hyh
              generalize hyq : y.1 = q at h23 hy0; fin_cases q <;> simp_all
            simp only [hyh, ↓reduceIte]
            simp only [hy1, true_and]
            by_cases hy_in : 1 ≤ y.2.val ∧ y.2.val ≤ n
            · have hsym : inputTapeAt w y.2 = .sym (w.get ⟨y.2.val - 1, by omega⟩) := by
                have h1 := inputTapeAt_succ w ⟨y.2.val - 1, by omega⟩
                have h2 : (⟨y.2.val - 1 + 1, by omega⟩ : Fin (n + 2)) = y.2 :=
                  Fin.ext (by dsimp; omega)
                rwa [h2] at h1
              have hdQ : M.deltaQ y.1 (inputTapeAt w y.2) =
                  SelectiveQuantumOp.fairCoin true false (by decide) := by
                rw [hy1, hsym]; rfl
              simp only [hy_in, and_self, ↓reduceIte, Fintype.sum_bool, Matrix.trace_add,
                Complex.add_re]
              have htr_τ : ∀ τ : Bool,
                  (if M.nextCfg w y τ = (1, i) then
                    ∑ j : Fin (M.deltaQ y.1 (inputTapeAt w y.2)).numKraus,
                      (M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j * M.ensembleAt w t y *
                        ((M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j)ᴴ else 0).trace.re =
                  if (if τ then HeadDir.right else HeadDir.left).moveFinClamp y.2 = i then
                    (1 / 2 : ℝ) * pAt t y.2 else 0 := by
                intro τ
                have hnc : M.nextCfg w y τ =
                    (1, (if τ then HeadDir.right else HeadDir.left).moveFinClamp y.2) := by
                  simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, hy1, Fin.val_one, hsym]
                rw [hnc, rw_kraus_one hdQ rfl]
                simp only [Prod.mk.injEq, true_and]
                by_cases hc : (if τ then HeadDir.right else HeadDir.left).moveFinClamp y.2 = i
                · simp only [hc, ↓reduceIte]
                  rw [show y = (1, y.2) from Prod.ext hy1 rfl]
                  simpa [pAt] using hfair_tr (M.ensembleAt w t (1, y.2)) τ
                · simp only [hc, ↓reduceIte, Matrix.trace_zero, Complex.zero_re]
              rw [htr_τ true, htr_τ false]; simp
            · simp only [hy_in, ↓reduceIte]
              by_cases hy0' : y.2.val = 0
              · have hle : inputTapeAt w y.2 = .leftEnd := by
                  rw [show y.2 = ⟨0, by omega⟩ from Fin.ext hy0']; exact inputTapeAt_zero w
                have hzero : ∀ τ : Bool, M.nextCfg w y τ ≠ (1, i) := fun τ h => by
                  have := congrArg Prod.fst h
                  simp [TwoWayQFA.nextCfg, M, randomWalkExitQFA, hy1, hle] at this
                simp [hzero]
              · have hre : inputTapeAt w y.2 = .rightEnd := by
                  have hlt := y.2.isLt
                  simp only [not_and_or, not_le] at hy_in
                  have hy_eq : y.2.val = n + 1 := by omega
                  rw [show y.2 = ⟨n + 1, by omega⟩ from Fin.ext hy_eq]
                  exact inputTapeAt_last w
                have hzero : ∀ τ : Bool, M.nextCfg w y τ ≠ (1, i) := fun τ h => by
                  have := congrArg Prod.fst h
                  simp [TwoWayQFA.nextCfg, M, randomWalkExitQFA, hy1, hre] at this
                simp [hzero]
      simp_rw [hy_filt]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 4)]
      · simp only [true_and]
        have hsplit : ∀ x : Fin (n + 2),
            (if 1 ≤ x.val ∧ x.val ≤ n then
              (if HeadDir.right.moveFinClamp x = i then (1 / 2 : ℝ) * pAt t x else 0) +
              (if HeadDir.left.moveFinClamp x = i then (1 / 2 : ℝ) * pAt t x else 0)
             else 0) =
            (if 1 ≤ x.val ∧ x.val ≤ n then
              if HeadDir.right.moveFinClamp x = i then (1 / 2 : ℝ) * pAt t x else 0 else 0) +
            (if 1 ≤ x.val ∧ x.val ≤ n then
              if HeadDir.left.moveFinClamp x = i then (1 / 2 : ℝ) * pAt t x else 0 else 0) :=
          fun x => by split_ifs <;> simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · have hmvL : ∀ p : Fin (n + 2), 1 ≤ p.val →
              (HeadDir.left.moveFinClamp p).val = p.val - 1 := fun p hp => by
            simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 < p.val by omega]
          by_cases hcond : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
          · simp only [hcond, and_self, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
            · have hmv : HeadDir.left.moveFinClamp (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i :=
                Fin.ext (by rw [hmvL _ (by dsimp; omega)]; dsimp)
              simp [hcond, hmv, pAt]
            · intro p _ hp
              split_ifs with h1 h2
              · exfalso; apply hp; apply Fin.ext
                have := congrArg Fin.val h2; rw [hmvL p h1.1] at this; dsimp; omega
              · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hcond, ↓reduceDIte]
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with h1 h2
            · exfalso; apply hcond
              have := congrArg Fin.val h2; rw [hmvL p h1.1] at this; omega
            · rfl
            · rfl
        · have hmvR : ∀ p : Fin (n + 2), p.val ≤ n →
              (HeadDir.right.moveFinClamp p).val = p.val + 1 := fun p hp => by
            simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show p.val + 1 < n + 2 by omega]
          by_cases hcond : 1 ≤ i.val - 1 ∧ 1 ≤ i.val ∧ i.val - 1 ≤ n
          · simp only [hcond, and_self, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
            · have hmv : HeadDir.right.moveFinClamp (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = i :=
                Fin.ext (by rw [hmvR _ (by dsimp; omega)]; dsimp; omega)
              simp [hcond.1, hcond.2.2, hmv, pAt]
            · intro p _ hp
              split_ifs with h1 h2
              · exfalso; apply hp; apply Fin.ext
                have := congrArg Fin.val h2; rw [hmvR p h1.2] at this; dsimp; omega
              · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hcond, ↓reduceDIte]
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs with h1 h2
            · exfalso; apply hcond
              have := congrArg Fin.val h2; rw [hmvR p h1.2] at this; omega
            · rfl
            · rfl
      · intro q _ hq; refine Finset.sum_eq_zero fun p _ => by simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · unfold TwoWayQFA.acceptProbAt
      rw [hfilt_q M.qAcc, hfilt_q M.qAcc]
      have hterm : ∀ pos : Fin (n + 2),
          (M.ensembleAt w (t + 1) (2, pos)).trace.re =
            (M.ensembleAt w t (2, pos)).trace.re +
            if pos.val = n + 1 then pAt t ⟨n + 1, by omega⟩ else 0 := by
        intro pos
        change (M.stepOp w (M.ensembleAt w t) (2, pos)).trace.re = _
        unfold TwoWayQFA.stepOp
        have hh2 : (2 : Fin 4) = M.qAcc ∨ (2 : Fin 4) = M.qRej := by simp [M, randomWalkExitQFA]
        simp only [hh2, ↓reduceIte, Matrix.trace_add, Complex.add_re,
          Matrix.trace_sum, Complex.re_sum]
        congr 1
        rw [Finset.sum_eq_single (1, ⟨n + 1, by omega⟩)]
        · have hlast : inputTapeAt w ⟨n + 1, by omega⟩ = .rightEnd := inputTapeAt_last w
          have hdQ : M.deltaQ 1 (inputTapeAt w ⟨n + 1, by omega⟩) =
              SelectiveQuantumOp.idOp true := by rw [hlast]; rfl
          have hnh1 : ¬ ((1 : Fin 4) = M.qAcc ∨ (1 : Fin 4) = M.qRej) := by
            simp [M, randomWalkExitQFA]
          simp only [hnh1, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · have hnc : M.nextCfg w (1, ⟨n + 1, by omega⟩) true = (2, ⟨n + 1, by omega⟩) := by
              simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, Fin.val_one, hlast,
                HeadDir.moveFinClamp, HeadDir.moveFin?, Option.getD_some]
            rw [rw_kraus_one hdQ rfl, hnc]
            simp only [SelectiveQuantumOp.idOp, ↓reduceIte, Matrix.one_mul,
              Matrix.conjTranspose_one, Matrix.mul_one]
            have hiff : ((2 : Fin 4), (⟨n + 1, by omega⟩ : Fin (n + 2))) = (2, pos) ↔
                pos.val = n + 1 := by simp [Prod.mk.injEq, Fin.ext_iff, eq_comm]
            simp only [hiff]; split_ifs <;> simp [pAt]
          · intro τ _ hτ
            rw [rw_kraus_one hdQ rfl]
            simp only [SelectiveQuantumOp.idOp, hτ, Bool.false_eq_true, ↓reduceIte,
              Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hyh : y.1 = 2 ∨ y.1 = 3
          · simp [M, randomWalkExitQFA, hyh]
          · by_cases hy0 : y.1 = 0
            · rw [show y = (0, y.2) from Prod.ext hy0 rfl, h0_zero t ht y.2]
              simp [M, randomWalkExitQFA]
            · have hy1 : y.1 = 1 := by
                generalize hyq : y.1 = q at hyh hy0
                fin_cases q <;> simp_all
              have hzero : ∀ τ : Bool, M.nextCfg w y τ ≠ (2, pos) := fun τ h => by
                have h1 := congrArg Prod.fst h
                simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, hy1] at h1
                cases hσ : inputTapeAt w y.2
                · rw [hσ] at h1; simp at h1
                · rw [hσ] at h1; simp at h1
                · apply hy; refine Prod.ext hy1 ?_
                  have hy_end : y.2.val = n + 1 := by
                    by_contra hlt; unfold inputTapeAt at hσ
                    by_cases h0 : y.2.val = 0
                    · simp [h0] at hσ
                    · have hle : y.2.val ≤ n := by have := y.2.isLt; omega
                      simp [h0] at hσ; omega
                  exact Fin.ext hy_end
              rw [Finset.sum_eq_zero fun τ _ => by simp [hzero τ]]
              simp [M, randomWalkExitQFA, hyh]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ pos : Fin (n + 2), (M.ensembleAt w (t + 1) (2, pos)).trace.re =
        ∑ pos : Fin (n + 2), (M.ensembleAt w t (2, pos)).trace.re + pAt t ⟨n + 1, by omega⟩
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨n + 1, by omega⟩]
      · simp
      · intro pos _ hpos; have : pos.val ≠ n + 1 := fun h => hpos (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hnh_eq : ∀ t ≥ 1, M.nonHaltProbAt w t = ∑ i : Fin (n + 2), pAt t i := by
    intro t ht; unfold TwoWayQFA.nonHaltProbAt
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Fin 4)]
    · refine Finset.sum_congr rfl fun i _ => by simp [M, randomWalkExitQFA, pAt]
    · intro q _ hq
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hqh : q = 2 ∨ q = 3
      · rcases hqh with rfl | rfl <;> simp [M, randomWalkExitQFA]
      · have hq0 : q = 0 := by fin_cases q <;> simp_all
        simp [hq0, h0_zero t ht i]
    · intro h; exact absurd (Finset.mem_univ _) h
  let hTime : Fin (n + 2) → ℝ := fun i => (i.val : ℝ) * ((n + 1 - i.val : ℕ) : ℝ)
  let hAcc : Fin (n + 2) → ℝ := fun i => (i.val : ℝ) / ((n : ℝ) + 1)
  have hreindex : ∀ (t : ℕ) (_ : t ≥ 1) (f : Fin (n + 2) → ℝ),
      ∑ i : Fin (n + 2), pAt (t + 1) i * f i =
      ∑ j : Fin (n + 2),
        if h : 1 ≤ j.val ∧ j.val ≤ n then
          (1 / 2 : ℝ) * pAt t j * f ⟨j.val - 1, by omega⟩ +
          (1 / 2 : ℝ) * pAt t j * f ⟨j.val + 1, by omega⟩
        else 0 := by
    intro t ht f
    simp_rw [(hstep_rec t ht).1, add_mul, Finset.sum_add_distrib]
    have hbij : ∀ (p q : Fin (n + 2) → Prop) [DecidablePred p] [DecidablePred q]
        (φ ψ : Fin (n + 2) → Fin (n + 2)) (g h : Fin (n + 2) → ℝ),
        (∀ i, p i → q (φ i)) → (∀ j, q j → p (ψ j)) →
        (∀ i, p i → ψ (φ i) = i) → (∀ j, q j → φ (ψ j) = j) →
        (∀ i, p i → g i = h (φ i)) →
        (∑ i : Fin (n + 2), if p i then g i else 0) =
        ∑ j : Fin (n + 2), if q j then h j else 0 := by
      intro p q _ _ φ ψ g h hpq hqp hψφ hφψ hgh
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_bij' (fun i _ => φ i) (fun j _ => ψ j)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq i (Finset.mem_filter.mp hi).2⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp j (Finset.mem_filter.mp hj).2⟩)
        (fun i hi => hψφ i (Finset.mem_filter.mp hi).2)
        (fun j hj => hφψ j (Finset.mem_filter.mp hj).2)
        (fun i hi => hgh i (Finset.mem_filter.mp hi).2)
    have hmvR : ∀ i : Fin (n + 2), i.val ≤ n →
        (HeadDir.right.moveFinClamp i).val = i.val + 1 := fun i hi => by
      simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show i.val + 1 < n + 2 by omega]
    have hmvL : ∀ j : Fin (n + 2), 1 ≤ j.val →
        (HeadDir.left.moveFinClamp j).val = j.val - 1 := fun j hj => by
      simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show 0 < j.val by omega]
    have hs1 : ∑ i : Fin (n + 2),
        (if h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n then
          (1 / 2 : ℝ) * pAt t ⟨i.val + 1, by omega⟩ else 0) * f i =
        ∑ j : Fin (n + 2), if h : 1 ≤ j.val ∧ j.val ≤ n then
          (1 / 2 : ℝ) * pAt t j * f ⟨j.val - 1, by omega⟩ else 0 := by
      trans ∑ i : Fin (n + 2), if i.val + 1 ≤ n then
          (1 / 2 : ℝ) * pAt t (HeadDir.right.moveFinClamp i) * f i else 0
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val + 1 ≤ n
        · have h1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n := ⟨by omega, hi⟩
          simp only [h1, and_self, ↓reduceDIte, ↓reduceIte]
          rw [show (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = HeadDir.right.moveFinClamp i from
            Fin.ext (hmvR i (by omega)).symm]
        · simp [hi]
      · refine (hbij _ (fun j => 1 ≤ j.val ∧ j.val ≤ n)
          HeadDir.right.moveFinClamp HeadDir.left.moveFinClamp
          (fun i => (1 / 2 : ℝ) * pAt t (HeadDir.right.moveFinClamp i) * f i)
          (fun j => (1 / 2 : ℝ) * pAt t j * f (HeadDir.left.moveFinClamp j))
          (fun i hi => by rw [hmvR i (by omega)]; omega)
          (fun j hj => by rw [hmvL j hj.1]; omega)
          (fun i hi => Fin.ext (by
            rw [hmvL _ (by rw [hmvR i (by omega)]; omega), hmvR i (by omega)]; omega))
          (fun j hj => Fin.ext (by
            rw [hmvR _ (by rw [hmvL j hj.1]; omega), hmvL j hj.1]; omega))
          (fun i hi => by
            congr 1; exact congrArg f (Fin.ext (by
              rw [hmvL _ (by rw [hmvR i (by omega)]; omega), hmvR i (by omega)]
              omega)).symm)).trans ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : 1 ≤ j.val ∧ j.val ≤ n
        · simp only [hj, and_self, ↓reduceIte, ↓reduceDIte]
          rw [show HeadDir.left.moveFinClamp j = ⟨j.val - 1, by omega⟩ from Fin.ext (hmvL j hj.1)]
        · simp [hj]
    have hs2 : ∑ i : Fin (n + 2),
        (if h : 1 ≤ i.val - 1 ∧ 1 ≤ i.val ∧ i.val - 1 ≤ n then
          (1 / 2 : ℝ) * pAt t ⟨i.val - 1, by omega⟩ else 0) * f i =
        ∑ j : Fin (n + 2), if h : 1 ≤ j.val ∧ j.val ≤ n then
          (1 / 2 : ℝ) * pAt t j * f ⟨j.val + 1, by omega⟩ else 0 := by
      trans ∑ i : Fin (n + 2), if 2 ≤ i.val then
          (1 / 2 : ℝ) * pAt t (HeadDir.left.moveFinClamp i) * f i else 0
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hlt := i.isLt
        by_cases hi : 2 ≤ i.val
        · have h1 : 1 ≤ i.val - 1 ∧ 1 ≤ i.val ∧ i.val - 1 ≤ n := by omega
          simp only [h1, and_self, ↓reduceDIte, hi, ↓reduceIte]
          rw [show (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = HeadDir.left.moveFinClamp i from
            Fin.ext (hmvL i (by omega)).symm]
        · have h1 : ¬ (1 ≤ i.val - 1 ∧ 1 ≤ i.val ∧ i.val - 1 ≤ n) := by omega
          simp only [hi, ↓reduceIte, h1, ↓reduceDIte, zero_mul]
      · refine (hbij _ (fun j => 1 ≤ j.val ∧ j.val ≤ n)
          HeadDir.left.moveFinClamp HeadDir.right.moveFinClamp
          (fun i => (1 / 2 : ℝ) * pAt t (HeadDir.left.moveFinClamp i) * f i)
          (fun j => (1 / 2 : ℝ) * pAt t j * f (HeadDir.right.moveFinClamp j))
          (fun i hi => by have := i.isLt; rw [hmvL i (by omega)]; omega)
          (fun j hj => by rw [hmvR j hj.2]; omega)
          (fun i hi => Fin.ext (by
            have := i.isLt; rw [hmvR _ (by rw [hmvL i (by omega)]; omega), hmvL i (by omega)]
            omega))
          (fun j hj => Fin.ext (by
            rw [hmvL _ (by rw [hmvR j hj.2]; omega), hmvR j hj.2]; omega))
          (fun i hi => by
            have := i.isLt; congr 1; exact congrArg f (Fin.ext (by
              rw [hmvR _ (by rw [hmvL i (by omega)]; omega), hmvL i (by omega)]
              omega)).symm)).trans ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : 1 ≤ j.val ∧ j.val ≤ n
        · simp only [hj, and_self, ↓reduceIte, ↓reduceDIte]
          rw [show HeadDir.right.moveFinClamp j = ⟨j.val + 1, by omega⟩ from
            Fin.ext (hmvR j hj.2)]
        · simp [hj]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have htime_step : ∀ t ≥ 1,
      (∑ i : Fin (n + 2), pAt (t + 1) i * hTime i) +
      (∑ i : Fin (n + 2), if 1 ≤ i.val ∧ i.val ≤ n then pAt t i else 0) =
      ∑ i : Fin (n + 2), pAt t i * hTime i := by
    intro t ht
    rw [hreindex t ht hTime, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 1 ≤ j.val ∧ j.val ≤ n
    · simp only [hj, and_self, ↓reduceDIte, ↓reduceIte, hTime]
      have h1 : ((n + 1 - (j.val - 1) : ℕ) : ℝ) = (n : ℝ) + 2 - (j.val : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (show j.val - 1 ≤ n + 1 by omega)
        have := Nat.cast_sub (R := ℝ) (show 1 ≤ j.val by omega); push_cast at *; linarith
      have h2 : ((n + 1 - (j.val + 1) : ℕ) : ℝ) = (n : ℝ) - (j.val : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (show j.val + 1 ≤ n + 1 by omega); push_cast at *; linarith
      have h3 : ((n + 1 - j.val : ℕ) : ℝ) = (n : ℝ) + 1 - (j.val : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (show j.val ≤ n + 1 by omega); push_cast at *; linarith
      have h4 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
        have := Nat.cast_sub (R := ℝ) (show 1 ≤ j.val by omega); push_cast at *; linarith
      have h5 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by push_cast; rfl
      rw [h1, h2, h3, h4, h5]; ring
    · have h0 : hTime j = 0 := by
        have hjlt := j.isLt
        have hcase : j.val = 0 ∨ j.val = n + 1 := by omega
        rcases hcase with h | h <;> simp [hTime, h]
      simp [hj, h0]
  have hsum_mid : ∀ T : ℕ, ∑ t ∈ Finset.range T, ∑ i : Fin (n + 2), (if 1 ≤ i.val ∧
      i.val ≤ n then pAt (t + 1) i else 0) ≤ (n : ℝ) := by
    intro T
    have htele : ∑ t ∈ Finset.range T, ∑ i : Fin (n + 2), (if 1 ≤ i.val ∧
        i.val ≤ n then pAt (t + 1) i else 0) =
        (∑ i : Fin (n + 2), pAt 1 i * hTime i) - (∑ i : Fin (n + 2), pAt (T + 1) i * hTime i) := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, ih]
        have h := htime_step (T + 1) (by omega)
        linarith
    rw [htele]
    have h1 : ∑ i : Fin (n + 2), pAt 1 i * hTime i = (n : ℝ) := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp [h1_at1, hTime]
      · intro i _ hi; have : i.val ≠ 1 := fun h => hi (Fin.ext h); simp [h1_at1, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : 0 ≤ ∑ i : Fin (n + 2), pAt (T + 1) i * hTime i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp_nonneg _ _) (by dsimp only [hTime]; positivity)
    linarith
  have hsum_end : ∀ T : ℕ, ∑ t ∈ Finset.range T, (pAt (t + 1) ⟨0, by omega⟩ +
      pAt (t + 1) ⟨n + 1, by omega⟩) ≤ 1 := by
    intro T
    have hstep_halt : ∀ t ≥ 1,
        M.acceptProbAt w (t + 1) + M.rejectProbAt w (t + 1) ≥
          M.acceptProbAt w t + M.rejectProbAt w t + pAt t ⟨0, by omega⟩ +
          pAt t ⟨n + 1, by omega⟩ := by
      intro t ht
      have hacc := (hstep_rec t ht).2
      have hrej : M.rejectProbAt w (t + 1) ≥ M.rejectProbAt w t + pAt t ⟨0, by omega⟩ := by
        unfold TwoWayQFA.rejectProbAt
        rw [hfilt_q M.qRej, hfilt_q M.qRej]
        have hterm_nn : ∀ (pos : Fin (n + 2)) (y : TwoWayQFACfg (Fin 4) n),
            0 ≤ (if y.1 = M.qAcc ∨ y.1 = M.qRej then 0
              else ∑ τ : Bool, if M.nextCfg w y τ = (3, pos) then
                ∑ j : Fin (M.deltaQ y.1 (inputTapeAt w y.2)).numKraus,
                  (M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j * M.ensembleAt w t y *
                    ((M.deltaQ y.1 (inputTapeAt w y.2)).kraus τ j)ᴴ else 0).trace.re :=
          fun pos y => by
            split_ifs
            · simp
            · exact posSemidef_trace_re_nonneg (posSemidef_sum _ _ fun τ _ => by
                split_ifs
                · exact posSemidef_sum _ _ fun j _ =>
                    posSemidef_mul_conjTranspose_same (M.ensembleAt_posSemidef _ _ _) _
                · exact ⟨Matrix.isHermitian_zero, fun x => by simp⟩)
        have hle_pt : ∀ pos : Fin (n + 2),
            (M.ensembleAt w t (3, pos)).trace.re +
              (if pos.val = 0 then pAt t ⟨0, by omega⟩ else 0) ≤
              (M.ensembleAt w (t + 1) (3, pos)).trace.re := by
          intro pos
          change _ ≤ (M.stepOp w (M.ensembleAt w t) (3, pos)).trace.re
          unfold TwoWayQFA.stepOp
          have hh3 : (3 : Fin 4) = M.qAcc ∨ (3 : Fin 4) = M.qRej := by simp [M, randomWalkExitQFA]
          simp only [hh3, ↓reduceIte, Matrix.trace_add, Complex.add_re,
            Matrix.trace_sum, Complex.re_sum, add_le_add_iff_left]
          split_ifs with h0
          · have hp0 : pos = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0; rw [hp0]
            have hle1 := Finset.single_le_sum (fun y _ => hterm_nn ⟨0, by omega⟩ y)
              (Finset.mem_univ (1, ⟨0, by omega⟩))
            refine le_trans ?_ hle1
            have hdQ : M.deltaQ 1 (inputTapeAt w ⟨0, by omega⟩) =
                SelectiveQuantumOp.idOp true := by rw [inputTapeAt_zero]; rfl
            have hnh1 : ¬ ((1 : Fin 4) = M.qAcc ∨ (1 : Fin 4) = M.qRej) := by
              simp [M, randomWalkExitQFA]
            simp only [hnh1, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · have hnc : M.nextCfg w (1, ⟨0, by omega⟩) true = (3, ⟨0, by omega⟩) := by
                simp only [TwoWayQFA.nextCfg, M, randomWalkExitQFA, Fin.val_one, inputTapeAt_zero,
                  HeadDir.moveFinClamp, HeadDir.moveFin?, Option.getD_some]
              rw [rw_kraus_one hdQ rfl, hnc]
              simp only [SelectiveQuantumOp.idOp, ↓reduceIte, Matrix.one_mul,
                Matrix.conjTranspose_one, Matrix.mul_one, pAt]
              exact le_rfl
            · intro τ _ hτ
              rw [rw_kraus_one hdQ rfl]
              simp only [SelectiveQuantumOp.idOp, hτ, Bool.false_eq_true, ↓reduceIte,
                Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, ite_self]
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact Finset.sum_nonneg fun y _ => hterm_nn pos y
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun pos _ => hle_pt pos
        rw [Finset.sum_add_distrib] at hsum_le
        have h0_sum : ∑ pos : Fin (n + 2), (if pos.val = 0 then pAt t ⟨0, by omega⟩ else 0) =
            pAt t ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro p _ hp
            have hne : p.val ≠ 0 := fun h => hp (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        change ∑ pos : Fin (n + 2), (M.ensembleAt w t (3, pos)).trace.re +
            pAt t ⟨0, by omega⟩ ≤
          ∑ pos : Fin (n + 2), (M.ensembleAt w (t + 1) (3, pos)).trace.re
        linarith
      linarith
    have htele : ∑ t ∈ Finset.range T, (pAt (t + 1) ⟨0, by omega⟩ + pAt (t + 1) ⟨n + 1, by omega⟩) ≤
        (M.acceptProbAt w (T + 1) + M.rejectProbAt w (T + 1)) -
        (M.acceptProbAt w 1 + M.rejectProbAt w 1) := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ]
        have h := hstep_halt (T + 1) (by omega)
        linarith
    have h1 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (T + 1)
    have hn := M.nonHaltProbAt_nonneg w (T + 1)
    have ha1 := M.acceptProbAt_nonneg w 1
    have hr1 := M.rejectProbAt_nonneg w 1
    linarith
  have hexp : M.expectedTime w ≤ ENNReal.ofReal ((n : ℝ) + 2) := by
    unfold TwoWayQFA.expectedTime
    have hshift : (∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w t)) =
        ENNReal.ofReal (M.nonHaltProbAt w 0) +
        ∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w (t + 1)) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
      refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
      · cases N with
        | zero => simp
        | succ N => rw [Finset.sum_range_succ', add_comm]; exact le_iSup_of_le N le_rfl
      · exact le_iSup_of_le (N + 1) (by rw [Finset.sum_range_succ', add_comm])
    rw [hshift]
    have h0_le : ENNReal.ofReal (M.nonHaltProbAt w 0) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (by
        have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w 0
        have ha := M.acceptProbAt_nonneg w 0; have hr := M.rejectProbAt_nonneg w 0; linarith)
    have htail_le : (∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w (t + 1))) ≤
        ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun T => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => M.nonHaltProbAt_nonneg w _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdecomp : ∀ t : ℕ, M.nonHaltProbAt w (t + 1) =
          (∑ i : Fin (n + 2), if 1 ≤ i.val ∧ i.val ≤ n then pAt (t + 1) i else 0) +
          (pAt (t + 1) ⟨0, by omega⟩ + pAt (t + 1) ⟨n + 1, by omega⟩) := by
        intro t; rw [hnh_eq (t + 1) (by omega)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 2))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
            Finset.mem_univ (⟨n + 1, by omega⟩ : Fin (n + 2))⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 2))).erase ⟨n +
          1, by omega⟩, pAt (t + 1) i =
            ∑ i : Fin (n + 2), if 1 ≤ i.val ∧ i.val ≤ n then pAt (t + 1) i else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext i
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and,
            ne_eq, Fin.ext_iff]
          have := i.isLt; omega
        rw [hrest]; ring
      simp_rw [hdecomp]; rw [Finset.sum_add_distrib]
      linarith [hsum_mid T, hsum_end T]
    calc
      ENNReal.ofReal (M.nonHaltProbAt w 0) + ∑' t, ENNReal.ofReal (M.nonHaltProbAt w (t + 1))
          ≤ 1 + ENNReal.ofReal ((n : ℝ) + 1) := add_le_add h0_le htail_le
      _ = ENNReal.ofReal ((n : ℝ) + 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]; congr 1; ring
  have hmart : ∀ t ≥ 1, M.acceptProbAt w t + ∑ i : Fin (n + 2), pAt t i * hAcc i =
      1 / ((n : ℝ) + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have ha1 : M.acceptProbAt w 1 = 0 := by
        unfold TwoWayQFA.acceptProbAt
        refine Finset.sum_eq_zero fun x hx => ?_
        have hst : x.1 = 2 := (Finset.mem_filter.mp hx).2
        simp only [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
        have hself :
            (if x.1 = M.qAcc ∨ x.1 = M.qRej then M.initEnsemble w.length x else 0) = 0 := by
          split_ifs with h1
          · simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M, randomWalkExitQFA]
            have hne : x ≠ (0, ⟨0, by omega⟩) := fun h => by rw [h] at hst; simp at hst
            simp only [hne, ↓reduceIte]
          · rfl
        rw [hself, zero_add, Finset.sum_eq_single (0, ⟨0, by omega⟩)]
        · have hnh0 : ¬ ((0 : Fin 4) = M.qAcc ∨ (0 : Fin 4) = M.qRej) := by
            simp [M, randomWalkExitQFA]
          simp only [hnh0, ↓reduceIte]
          have hzero : ∀ τ : Bool, M.nextCfg w (0, (0 : Fin (n + 2))) τ ≠ x := fun τ h => by
            have := congrArg Prod.fst h
            have h1 : (M.nextCfg w (0, (0 : Fin (n + 2))) τ).1 = 1 := by
              simp [TwoWayQFA.nextCfg, M, randomWalkExitQFA]
            rw [h1, hst] at this; exact absurd this (by decide)
          rw [Finset.sum_eq_zero fun τ _ => by simp [hzero τ]]; simp
        · intro y _ hy
          split_ifs
          · rfl
          · simp only [TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M, randomWalkExitQFA, hy,
              ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, ite_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [ha1, zero_add, Finset.sum_eq_single ⟨1, by omega⟩]
      · simp [h1_at1, hAcc]
      · intro i _ hi; have : i.val ≠ 1 := fun h => hi (Fin.ext h); simp [h1_at1, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ t hle iht =>
      obtain ⟨_, hacc_rec⟩ := hstep_rec t hle
      rw [← iht, hacc_rec]
      suffices h : pAt t ⟨n + 1, by omega⟩ + ∑ i : Fin (n + 2), pAt (t + 1) i * hAcc i =
          ∑ i : Fin (n + 2), pAt t i * hAcc i by linarith
      rw [hreindex t hle hAcc]
      have hp_end : pAt t ⟨n + 1, by omega⟩ = pAt t ⟨n + 1, by omega⟩ * hAcc ⟨n + 1, by omega⟩ := by
        simp only [hAcc]; have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      rw [hp_end, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n + 1, by omega⟩ : Fin (n + 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n + 1, by omega⟩ : Fin (n + 2)))]
      have h0_end : (if h : 1 ≤ n + 1 ∧ n + 1 ≤ n then
          (1 / 2 : ℝ) * pAt t ⟨n + 1, by omega⟩ * hAcc ⟨n + 1 - 1, by omega⟩ +
          (1 / 2 : ℝ) * pAt t ⟨n + 1, by omega⟩ * hAcc ⟨n + 1 + 1, by omega⟩ else 0) = 0 := by
        simp
      rw [h0_end, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_ne : j.val ≠ n + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hj0 : j.val = 0
      · simp [hj0, hAcc]
      · have hjin : 1 ≤ j.val ∧ j.val ≤ n := by have := j.isLt; omega
        simp only [hjin, and_self, ↓reduceDIte, hAcc]
        have h1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
          have := Nat.cast_sub (R := ℝ) (show 1 ≤ j.val by omega); push_cast at *; linarith
        have h2 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by push_cast; rfl
        rw [h1, h2]; ring
  refine ⟨?_, hexp⟩
  have ha_tend : Filter.Tendsto (M.acceptProbAt w) Filter.atTop (nhds (M.acceptProb w)) :=
    tendsto_atTop_ciSup (M.acceptProbAt_mono w) ⟨1,
      Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩
  have hsum_nh : Summable (M.nonHaltProbAt w) := by
    have hfin : M.expectedTime w ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hexp ENNReal.ofReal_lt_top)
    exact (ENNReal.summable_toReal hfin).congr fun t =>
      ENNReal.toReal_ofReal (M.nonHaltProbAt_nonneg w t)
  have hrem_tend : Filter.Tendsto (fun t => ∑ i : Fin (n + 2), pAt t i * hAcc i)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun t _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp_nonneg t i) (by dsimp only [hAcc]; positivity)⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩) hsum_nh.tendsto_atTop_zero
    rw [hnh_eq t ht]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle1 : hAcc i ≤ 1 := by
      simp only [hAcc]; rw [div_le_one (by positivity)]
      exact_mod_cast (show i.val ≤ n + 1 by have := i.isLt; omega)
    exact mul_le_of_le_one_right (hp_nonneg t i) hle1
  have hsum_tend := ha_tend.add hrem_tend
  rw [add_zero] at hsum_tend
  have hconst_tend : Filter.Tendsto (fun t => M.acceptProbAt w t +
      ∑ i : Fin (n + 2), pAt t i * hAcc i) Filter.atTop (nhds (1 / ((n : ℝ) + 1))) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => (hmart t ht).symm⟩)
  exact tendsto_nhds_unique hsum_tend hconst_tend

end CslibFrontier.Computability
