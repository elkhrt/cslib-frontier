module

public import CslibFrontier.Computability.Quantum.TwoWayQFASeq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coin-Flip Exit and Sequential Iteration Gadgets for 2QCFAs

This module provides reusable coin-flip exit 2QCFAs (`coinExitQFA`, `constCoinQFA`) and `K`-fold
sequential iteration (`iterSeqQFA`) together with their exact acceptance probabilities and expected
running-time bounds.

## Main definitions

* `CslibFrontier.Computability.coinExitQFA`: scans the input flipping `perSym` fair coins per
  symbol and
  `k_eps` fair coins at the right endmarker, accepting with probability
  `2^{-(perSym * |w| + k_eps)}`.
* `CslibFrontier.Computability.constCoinQFA`: flips `k_eps` fair coins without scanning, accepting
  with
  probability `2^{-k_eps}`.
* `CslibFrontier.Computability.iterSeqQFA`: `K`-fold sequential composition of a 2QCFA.

## Main results

* `CslibFrontier.Computability.coinExitQFA_props`: exact acceptance probability and linear step
  bound.
* `CslibFrontier.Computability.constCoinQFA_props`: exact acceptance probability and constant step
  bound.
* `CslibFrontier.Computability.iterSeqQFA_props`: exact acceptance probability `(M.acceptProb
  w)^{K+1}`
  and linear expected-time bound.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal Matrix

/-! ### Coin-flip exit machine `M_pal_exit` (`q = 2^{-k} * 2^{-8 * w.length}`) -/

/-- Coin-flip exit 2QCFA scanning `w` flipping `perSym` fair coins per symbol and `k_eps` fair
coins on `◁`: accepts with probability `2^{-(perSym * w.length + k_eps)}` and halts within
`perSym * w.length + k_eps + 2` steps. -/
noncomputable def coinExitQFA {Γ : Type*} (perSym k_eps : ℕ) :
    TwoWayQFA (Fin (perSym + k_eps + 3)) Γ Bool 1 where
  hk := one_pos
  deltaQ q σ :=
    if q.val < perSym then
      match σ with
      | .sym _ => SelectiveQuantumOp.fairCoin true false (by decide)
      | _ => SelectiveQuantumOp.idOp true
    else if q.val < perSym + k_eps then
      SelectiveQuantumOp.fairCoin true false (by decide)
    else SelectiveQuantumOp.idOp true
  deltaC q σ τ :=
    if h1 : q.val < perSym then
      match σ with
      | .leftEnd => (⟨0, by omega⟩, .right)
      | .sym _ =>
        if τ then
          if h2 : q.val + 1 < perSym then (⟨q.val + 1, by omega⟩, .stay)
          else (⟨0, by omega⟩, .right)
        else (⟨perSym + k_eps + 2, by omega⟩, .stay)
      | .rightEnd =>
        if hk : 0 < k_eps then (⟨perSym, by omega⟩, .stay)
        else (⟨perSym + k_eps + 1, by omega⟩, .stay)
    else if h2 : q.val < perSym + k_eps then
      if τ then
        if h3 : q.val + 1 < perSym + k_eps then (⟨q.val + 1, by omega⟩, .stay)
        else (⟨perSym + k_eps + 1, by omega⟩, .stay)
      else (⟨perSym + k_eps + 2, by omega⟩, .stay)
    else (q, .stay)
  q0 := ⟨0, by omega⟩
  tau0 := true
  qAcc := ⟨perSym + k_eps + 1, by omega⟩
  qRej := ⟨perSym + k_eps + 2, by omega⟩
  hAccNeRej := by intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem coin_kraus_sum_eq {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
    (op₁ op₂ : SelectiveQuantumOp k T) (h : op₁ = op₂) (τ : T)
    (ρ : Matrix (QubitBasis k) (QubitBasis k) ℂ) :
    (∑ j : Fin op₁.numKraus, op₁.kraus τ j * ρ * (op₁.kraus τ j)ᴴ) =
      ∑ j : Fin op₂.numKraus, op₂.kraus τ j * ρ * (op₂.kraus τ j)ᴴ := by
  subst h; rfl

private theorem fairCoin_kraus_sum (ρ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) (τ : Bool) :
    (∑ j : Fin (SelectiveQuantumOp.fairCoin (k := 1) true false (by decide)).numKraus,
      (SelectiveQuantumOp.fairCoin (k := 1) true false (by decide)).kraus τ j * ρ *
        ((SelectiveQuantumOp.fairCoin (k := 1) true false (by decide)).kraus τ j)ᴴ) =
      ((1 / 2 : ℝ) : ℂ) • ρ := by
  have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  change ∑ _j : Fin 1, _ = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  cases τ <;> simp only [SelectiveQuantumOp.fairCoin, Bool.false_eq_true, or_true, true_or,
    ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul, hconj, hsq] <;>
    (push_cast; rfl)

private theorem idOp_kraus_sum {T : Type*} [Fintype T] [DecidableEq T] (τ₀ : T)
    (ρ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := 1) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := 1) τ₀).kraus τ₀ j * ρ *
        ((SelectiveQuantumOp.idOp (k := 1) τ₀).kraus τ₀ j)ᴴ) = ρ := by
  change ∑ _j : Fin 1, _ = ρ
  simp [SelectiveQuantumOp.idOp]

private theorem idOp_kraus_sum_ne {T : Type*} [Fintype T] [DecidableEq T] {τ₀ τ : T}
    (hτ : τ ≠ τ₀) (ρ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) :
    (∑ j : Fin (SelectiveQuantumOp.idOp (k := 1) τ₀).numKraus,
      (SelectiveQuantumOp.idOp (k := 1) τ₀).kraus τ j * ρ *
        ((SelectiveQuantumOp.idOp (k := 1) τ₀).kraus τ j)ᴴ) = 0 := by
  change ∑ _j : Fin 1, _ = 0
  simp [SelectiveQuantumOp.idOp, hτ]

/-- Exact acceptance probability and step bound for `coinExitQFA`. -/
theorem coinExitQFA_props {Γ : Type*} (perSym k_eps : ℕ) (hper : 0 < perSym) (w : List Γ) :
    (coinExitQFA (Γ := Γ) perSym k_eps).acceptProb w =
      ((1 : ℝ) / 2) ^ (perSym * w.length + k_eps) ∧
    (coinExitQFA (Γ := Γ) perSym k_eps).expectedTime w ≤
      ENNReal.ofReal ((perSym * w.length + k_eps + 2 : ℕ) : ℝ) := by
  set M := coinExitQFA (Γ := Γ) perSym k_eps
  have hqAcc : M.qAcc = ⟨perSym + k_eps + 1, by omega⟩ := rfl
  have hqRej : M.qRej = ⟨perSym + k_eps + 2, by omega⟩ := rfl
  have hq0 : M.q0 = ⟨0, by omega⟩ := rfl
  have h1_step : M.ensembleAt w 1 = fun x =>
      if x = (⟨0, by omega⟩, ⟨1, by omega⟩) then zeroDensity 1 else 0 := by
    funext x
    rw [TwoWayQFA.ensembleAt, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
    have hinit_cfg : M.initCfg w.length = (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
    have hself : (if x.1 = M.qAcc ∨ x.1 = M.qRej then M.initEnsemble w.length x else 0) = 0 := by
      simp only [TwoWayQFA.initEnsemble, hinit_cfg]
      split_ifs with h1 h2
      · subst h2
        have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
            (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
          simp only [hqAcc, hqRej, Fin.ext_iff]; omega
        exact absurd h1 hnh0
      · rfl
      · rfl
    rw [hself, zero_add, Finset.sum_eq_single (⟨0, by omega⟩, ⟨0, by omega⟩)]
    · have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
          (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
        simp only [hqAcc, hqRej, Fin.ext_iff]; omega
      have h0 : inputTapeAt w 0 = .leftEnd := inputTapeAt_zero w
      have hdQ : M.deltaQ ⟨0, by omega⟩ (inputTapeAt w ⟨0, by omega⟩) =
          SelectiveQuantumOp.idOp true := by
        simp [M, coinExitQFA, hper, h0]
      have hnc : M.nextCfg w (⟨0, by omega⟩, ⟨0, by omega⟩) true =
          (⟨0, by omega⟩, ⟨1, by omega⟩) := by
        simp [TwoWayQFA.nextCfg, M, coinExitQFA, hper, h0, HeadDir.moveFinClamp, HeadDir.moveFin?]
      have hinit0 : M.initEnsemble w.length (⟨0, by omega⟩, ⟨0, by omega⟩) = zeroDensity 1 := by
        simp [TwoWayQFA.initEnsemble, hinit_cfg]
      simp only [hnh0, ↓reduceIte]
      rw [Finset.sum_eq_single true]
      · rw [hnc, coin_kraus_sum_eq _ _ hdQ, idOp_kraus_sum, hinit0]
        simp only [eq_comm]
      · intro τ _ hτ
        split_ifs
        · exact coin_kraus_sum_eq _ _ hdQ τ _ ▸ idOp_kraus_sum_ne hτ _
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun τ _ => ?_
        simp only [TwoWayQFA.initEnsemble, hinit_cfg, hy, ↓reduceIte, Matrix.mul_zero,
          Matrix.zero_mul, Finset.sum_const_zero, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hphase1 : ∀ (j c : ℕ) (hj : j < w.length) (hc : c < perSym),
      M.ensembleAt w (1 + perSym * j + c) (⟨c, by omega⟩, ⟨j + 1, by omega⟩) =
        ((((1 / 2 : ℝ) ^ (perSym * j + c) : ℝ) : ℂ)) • zeroDensity 1 ∧
      (∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
        x.1 ≠ M.qAcc → x.1 ≠ M.qRej → x ≠ (⟨c, by omega⟩, ⟨j + 1, by omega⟩) →
        M.ensembleAt w (1 + perSym * j + c) x = 0) := by
    intro j
    induction j with
    | zero =>
      intro c hj hc
      induction c with
      | zero =>
        refine ⟨?_, fun x _ _ hx => ?_⟩
        · simp only [mul_zero, add_zero, pow_zero, Complex.ofReal_one, one_smul]
          rw [h1_step]; simp
        · simp only [mul_zero, add_zero]
          simp only [Nat.zero_add] at hx
          rw [h1_step]; simp only [hx, ↓reduceIte]
      | succ c ihc =>
        obtain ⟨ih_v, ih_z⟩ := ihc (by omega)
        have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
            x.1 ≠ M.qAcc → x.1 ≠ M.qRej →
            M.ensembleAt w (1 + perSym * 0 + (c + 1)) x =
              if x = (⟨c + 1, by omega⟩, ⟨1, by omega⟩) then
                ((((1 / 2 : ℝ) ^ (c + 1) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
          intro x hna hnr
          have heq : 1 + perSym * 0 + (c + 1) = (1 + perSym * 0 + c) + 1 := by omega
          rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
          simp only [hnh, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (⟨c, by omega⟩, ⟨1, by omega⟩)]
          · have hsym : inputTapeAt w 1 = .sym (w.get ⟨0, hj⟩) := by
              simpa using inputTapeAt_succ w ⟨0, hj⟩
            have hlt : c < perSym := by omega
            have hnhc : ¬ ((⟨c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            have hdQ : M.deltaQ ⟨c, by omega⟩ (inputTapeAt w ⟨1, by omega⟩) =
                SelectiveQuantumOp.fairCoin true false (by decide) := by
              simp [M, coinExitQFA, hlt, hsym]
            have hnc : M.nextCfg w (⟨c, by omega⟩, ⟨1, by omega⟩) true =
                (⟨c + 1, by omega⟩, ⟨1, by omega⟩) := by
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hc, HeadDir.moveFinClamp,
                HeadDir.moveFin?]
            simp only [hnhc, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
                ← Complex.ofReal_mul]
              have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * 0 + c) =
                  (1 / 2 : ℝ) ^ (c + 1) := by simp [pow_succ']
              rw [hpow]
              simp only [eq_comm]
            · intro τ _ hτ
              have hne : M.nextCfg w (⟨c, by omega⟩, ⟨1, by omega⟩) τ ≠ x := by
                intro h; have h1 := congrArg Prod.fst h
                simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hτ] at h1
                exact hnr (by rw [hqRej]; exact h1.symm)
              simp only [hne, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh
              have hz : M.ensembleAt w (1 + perSym * 0 + c) y = 0 := ih_z y hyh.1 hyh.2 hy
              simp only [hyh.1, hyh.2, or_self, ↓reduceIte, hz, Matrix.mul_zero, Matrix.zero_mul,
                Finset.sum_const_zero, ite_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨?_, fun x hna hnr hx => by
          simp only [Nat.zero_add] at hx
          rw [hstep x hna hnr]; simp only [hx, ↓reduceIte]⟩
        have hna' : (⟨c + 1, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qAcc := by
          rw [hqAcc]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hnr' : (⟨c + 1, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
          rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hstep _ hna' hnr']; simp
    | succ j ihj =>
      intro c hj hc
      induction c with
      | zero =>
        obtain ⟨ih_v, ih_z⟩ := ihj (perSym - 1) (by omega) (by omega)
        have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
            x.1 ≠ M.qAcc → x.1 ≠ M.qRej →
            M.ensembleAt w (1 + perSym * (j + 1) + 0) x =
              if x = (⟨0, by omega⟩, ⟨j + 2, by omega⟩) then
                ((((1 / 2 : ℝ) ^ (perSym * (j + 1)) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
          intro x hna hnr
          have heq : 1 + perSym * (j + 1) + 0 = (1 + perSym * j + (perSym - 1)) + 1 := by
            have : perSym * (j + 1) = perSym * j + perSym := by ring
            omega
          rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
          simp only [hnh, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (⟨perSym - 1, by omega⟩, ⟨j + 1, by omega⟩)]
          · have hsym := inputTapeAt_succ w ⟨j, by omega⟩
            have hlt : perSym - 1 < perSym := by omega
            have hnlt : ¬ (perSym - 1 + 1 < perSym) := by omega
            have hnhc : ¬ ((⟨perSym - 1, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨perSym - 1, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp [hqAcc, hqRej, Fin.ext_iff]; omega
            have hdQ : M.deltaQ ⟨perSym - 1, by omega⟩ (inputTapeAt w ⟨j + 1, by omega⟩) =
                SelectiveQuantumOp.fairCoin true false (by decide) := by
              simp [M, coinExitQFA, hlt, hsym]
            have hmv : HeadDir.right.moveFinClamp (⟨j + 1, by omega⟩ : Fin (w.length + 2)) =
                ⟨j + 2, by omega⟩ := by
              apply Fin.ext
              simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show j + 2 < w.length + 2 by omega]
            have hnc : M.nextCfg w (⟨perSym - 1, by omega⟩, ⟨j + 1, by omega⟩) true =
                (⟨0, by omega⟩, ⟨j + 2, by omega⟩) := by
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hnlt, hmv]
            simp only [hnhc, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
                ← Complex.ofReal_mul]
              have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * j + (perSym - 1)) =
                  (1 / 2 : ℝ) ^ (perSym * (j + 1)) := by
                rw [← pow_succ']; congr 1
                have : perSym * (j + 1) = perSym * j + perSym := by ring
                omega
              rw [hpow]
              simp only [eq_comm]
            · intro τ _ hτ
              have hne : M.nextCfg w (⟨perSym - 1, by omega⟩, ⟨j + 1, by omega⟩) τ ≠ x := by
                intro h; have h1 := congrArg Prod.fst h
                simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hτ] at h1
                exact hnr (by rw [hqRej]; exact h1.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [ih_z y hyh.1 hyh.2 hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨?_, fun x hna hnr hx => by rw [hstep x hna hnr]; simp only [hx, ↓reduceIte]⟩
        have hna' : (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qAcc := by
          rw [hqAcc]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hnr' : (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
          rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hstep _ hna' hnr']; simp
      | succ c ihc =>
        obtain ⟨ih_v, ih_z⟩ := ihc (by omega)
        have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
            x.1 ≠ M.qAcc → x.1 ≠ M.qRej →
            M.ensembleAt w (1 + perSym * (j + 1) + (c + 1)) x =
              if x = (⟨c + 1, by omega⟩, ⟨j + 2, by omega⟩) then
                ((((1 / 2 : ℝ) ^ (perSym * (j + 1) + (c + 1)) : ℝ) : ℂ)) • zeroDensity 1
              else 0 := by
          intro x hna hnr
          have heq : 1 + perSym * (j + 1) + (c + 1) = (1 + perSym * (j + 1) + c) + 1 := by omega
          rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
          simp only [hnh, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single (⟨c, by omega⟩, ⟨j + 2, by omega⟩)]
          · have hsym := inputTapeAt_succ w ⟨j + 1, hj⟩
            have hlt : c < perSym := by omega
            have hnhc : ¬ ((⟨c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            have hdQ : M.deltaQ ⟨c, by omega⟩ (inputTapeAt w ⟨j + 2, by omega⟩) =
                SelectiveQuantumOp.fairCoin true false (by decide) := by
              simp [M, coinExitQFA, hlt, hsym]
            have hnc : M.nextCfg w (⟨c, by omega⟩, ⟨j + 2, by omega⟩) true =
                (⟨c + 1, by omega⟩, ⟨j + 2, by omega⟩) := by
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hc, HeadDir.moveFinClamp,
                HeadDir.moveFin?]
            simp only [hnhc, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
                ← Complex.ofReal_mul]
              have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * (j + 1) + c) =
                  (1 / 2 : ℝ) ^ (perSym * (j + 1) + (c + 1)) := by rw [← pow_succ']; ring_nf
              rw [hpow]
              simp only [eq_comm]
            · intro τ _ hτ
              have hne : M.nextCfg w (⟨c, by omega⟩, ⟨j + 2, by omega⟩) τ ≠ x := by
                intro h; have h1 := congrArg Prod.fst h
                simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hτ] at h1
                exact hnr (by rw [hqRej]; exact h1.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [ih_z y hyh.1 hyh.2 hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨?_, fun x hna hnr hx => by rw [hstep x hna hnr]; simp [hx]⟩
        have hna' : (⟨c + 1, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qAcc := by
          simp [hqAcc, Fin.ext_iff]; omega
        have hnr' : (⟨c + 1, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
          simp [hqRej, Fin.ext_iff]; omega
        rw [hstep _ hna' hnr']; simp
  have hat_end : M.ensembleAt w (1 + perSym * w.length) (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) =
      ((((1 / 2 : ℝ) ^ (perSym * w.length) : ℝ) : ℂ)) • zeroDensity 1 ∧
      (∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
        x.1 ≠ M.qAcc → x.1 ≠ M.qRej → x ≠ (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) →
        M.ensembleAt w (1 + perSym * w.length) x = 0) := by
    by_cases hw : w.length = 0
    · refine ⟨?_, fun x _ _ hx => ?_⟩
      · simp only [hw, mul_zero, add_zero, pow_zero, Complex.ofReal_one, one_smul]
        rw [h1_step]
        have hpos : ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)),
            (⟨0 + 1, by omega⟩ : Fin (w.length + 2))) =
            ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)), ⟨1, by omega⟩) := rfl
        rw [hpos]; simp
      · simp only [hw, mul_zero, add_zero] at hx ⊢
        rw [h1_step]; simp only [hx, ↓reduceIte]
    · set m := w.length - 1
      have hmw : m + 1 = w.length := by omega
      obtain ⟨ih_v, ih_z⟩ := hphase1 m (perSym - 1) (by omega) (by omega)
      have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
          x.1 ≠ M.qAcc → x.1 ≠ M.qRej →
          M.ensembleAt w (1 + perSym * w.length) x =
            if x = (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) then
              ((((1 / 2 : ℝ) ^ (perSym * w.length) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
        intro x hna hnr
        have heq : 1 + perSym * w.length = (1 + perSym * m + (perSym - 1)) + 1 := by
          rw [← hmw]
          have : perSym * (m + 1) = perSym * m + perSym := by ring
          omega
        rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
        have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
        simp only [hnh, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨perSym - 1, by omega⟩, ⟨m + 1, by omega⟩)]
        · have hsym := inputTapeAt_succ w ⟨m, by omega⟩
          have hlt : perSym - 1 < perSym := by omega
          have hnlt : ¬ (perSym - 1 + 1 < perSym) := by omega
          have hnhc : ¬ ((⟨perSym - 1, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
              (⟨perSym - 1, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
            simp only [hqAcc, hqRej, Fin.ext_iff]; omega
          have hdQ : M.deltaQ ⟨perSym - 1, by omega⟩ (inputTapeAt w ⟨m + 1, by omega⟩) =
              SelectiveQuantumOp.fairCoin true false (by decide) := by
            simp [M, coinExitQFA, hlt, hsym]
          have hmv : HeadDir.right.moveFinClamp (⟨m + 1, by omega⟩ : Fin (w.length + 2)) =
              ⟨w.length + 1, by omega⟩ := by
            apply Fin.ext
            simp [HeadDir.moveFinClamp, HeadDir.moveFin?, show m + 2 < w.length + 2 by omega]
            omega
          have hnc : M.nextCfg w (⟨perSym - 1, by omega⟩, ⟨m + 1, by omega⟩) true =
              (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) := by
            simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hnlt, hmv]
          simp only [hnhc, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
              ← Complex.ofReal_mul]
            have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * m + (perSym - 1)) =
                (1 / 2 : ℝ) ^ (perSym * w.length) := by
              rw [← pow_succ', ← hmw]; congr 1
              have : perSym * (m + 1) = perSym * m + perSym := by ring
              omega
            rw [hpow]
            simp only [eq_comm]
          · intro τ _ hτ
            have hne : M.nextCfg w (⟨perSym - 1, by omega⟩, ⟨m + 1, by omega⟩) τ ≠ x := by
              intro h; have h1 := congrArg Prod.fst h
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hlt, hsym, hτ] at h1
              exact hnr (by rw [hqRej]; exact h1.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
          · simp [hyh]
          · push Not at hyh; simp [ih_z y hyh.1 hyh.2 hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨?_, fun x hna hnr hx => by rw [hstep x hna hnr]; simp only [hx, ↓reduceIte]⟩
      have hna' : (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qAcc := by
        rw [hqAcc]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hnr' : (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
        rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hstep _ hna' hnr']; simp
  -- Phase 1 never reaches `qAcc` (for `t ≤ 1 + perSym * w.length`)!
  have hno_acc1 : ∀ t ≤ 1 + perSym * w.length, ∀ pos, M.ensembleAt w t (M.qAcc, pos) = 0 := by
    intro t ht
    induction t with
    | zero =>
      intro pos
      rw [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble,
        show M.initCfg w.length = (⟨0, by omega⟩, ⟨0, by omega⟩) from rfl]
      have hne : (M.qAcc, pos) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        intro h; have := congrArg (fun p => p.1.val) h; rw [hqAcc] at this; dsimp at this; omega
      simp only [hne, ↓reduceIte]
    | succ t ih =>
      intro pos
      unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      rw [ih (by omega) pos]
      simp only [true_or, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxh : x.1 = M.qAcc ∨ x.1 = M.qRej
      · simp [hxh]
      · push Not at hxh
        by_cases ht0 : t = 0
        · subst ht0
          by_cases hx0 : x = (⟨0, by omega⟩, ⟨0, by omega⟩)
          · subst hx0
            have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            simp only [hnh0, ↓reduceIte]
            refine Finset.sum_eq_zero fun τ _ => ?_
            have h0 : inputTapeAt w 0 = .leftEnd := inputTapeAt_zero w
            have hne : M.nextCfg w (⟨0, by omega⟩, ⟨0, by omega⟩) τ ≠ (M.qAcc, pos) := by
              intro h; have := congrArg (fun p => p.1.val) h
              rw [hqAcc] at this
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hper, h0] at this
            simp only [hne, ↓reduceIte]
          · have hz : M.ensembleAt w 0 x = 0 := by
              rw [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble,
                show M.initCfg w.length = (⟨0, by omega⟩, ⟨0, by omega⟩) from rfl]
              simp only [hx0, ↓reduceIte]
            simp only [hxh.1, hxh.2, or_self, ↓reduceIte, hz, Matrix.mul_zero, Matrix.zero_mul,
              Finset.sum_const_zero, ite_self]
        · have hj_lt : (t - 1) / perSym < w.length :=
            Nat.div_lt_of_lt_mul (by omega)
          have hc_lt : (t - 1) % perSym < perSym := Nat.mod_lt _ hper
          have ht_eq : t = 1 + perSym * ((t - 1) / perSym) + (t - 1) % perSym := by
            have := Nat.div_add_mod (t - 1) perSym; omega
          by_cases hxp : x = (⟨(t - 1) % perSym, by omega⟩, ⟨(t - 1) / perSym + 1, by omega⟩)
          · subst hxp
            have hnhc : ¬ ((⟨(t - 1) % perSym, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨(t - 1) % perSym, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            simp only [hnhc, ↓reduceIte]
            have hsym := inputTapeAt_succ w ⟨(t - 1) / perSym, hj_lt⟩
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : M.nextCfg w (⟨(t - 1) % perSym, by omega⟩, ⟨(t - 1) / perSym +
              1, by omega⟩) τ ≠ (M.qAcc, pos) := by
              intro h; have := congrArg (fun p => p.1.val) h
              rw [hqAcc] at this
              simp only [TwoWayQFA.nextCfg, M, coinExitQFA, hc_lt, ↓reduceDIte, hsym] at this
              cases τ <;> split_ifs at this <;> dsimp at this <;> omega
            simp only [hne, ↓reduceIte]
          · have hz := (hphase1 ((t - 1) / perSym) ((t - 1) % perSym) hj_lt hc_lt).2
              x hxh.1 hxh.2 hxp
            rw [← ht_eq] at hz
            simp only [hxh.1, hxh.2, or_self, ↓reduceIte, hz, Matrix.mul_zero, Matrix.zero_mul,
              Finset.sum_const_zero, ite_self]
  -- Phase 2: `k_eps` coin flips on `◁`!
  by_cases hk : k_eps = 0
  · -- At step `2 + perSym * w.length`: `M` jumps immediately to `qAcc` with prob `(1/2)^(perSym *
    -- w.length)`!
    have hfin_nh : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
        x.1 ≠ M.qAcc → x.1 ≠ M.qRej →
        M.ensembleAt w (2 + perSym * w.length) x = 0 := by
      intro x hna hnr
      have heq : 2 + perSym * w.length = (1 + perSym * w.length) + 1 := by omega
      rw [heq]; unfold TwoWayQFA.ensembleAt TwoWayQFA.stepOp
      have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
      simp only [hnh, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩)]
      · have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
            (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
          simp only [hqAcc, hqRej, Fin.ext_iff]; omega
        simp only [hnh0, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        have hne : M.nextCfg w (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) τ ≠ x := by
          intro h; have h1 := congrArg (fun p => p.1.val) h
          simp [TwoWayQFA.nextCfg, M, coinExitQFA, hk, hper, inputTapeAt_last] at h1
          exact hna (Fin.ext (by rw [hqAcc]; dsimp; omega))
        simp only [hne, ↓reduceIte]
      · intro y _ hy
        by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
        · simp [hyh]
        · push Not at hyh; simp [hat_end.2 y hyh.1 hyh.2 hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hacc_fin : M.acceptProbAt w (2 + perSym * w.length) =
      ((1 / 2 : ℝ) ^ (perSym * w.length)) := by
      unfold TwoWayQFA.acceptProbAt
      have heq : 2 + perSym * w.length = (1 + perSym * w.length) + 1 := by omega
      rw [heq]
      have hfilt : ∀ f : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length → ℝ,
          ∑ c ∈ Finset.univ.filter (fun c : TwoWayQFACfg _ w.length => c.1 = M.qAcc), f c =
            ∑ pos : Fin (w.length + 2), f (M.qAcc, pos) := by
        intro f; let g : Fin (w.length + 2) → TwoWayQFACfg _ w.length := fun pos => (M.qAcc, pos)
        have hset : Finset.univ.filter (fun c : TwoWayQFACfg _ w.length => c.1 = M.qAcc) =
          Finset.univ.image g := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
          exact ⟨fun hc => ⟨c.2, Prod.ext hc.symm rfl⟩, fun ⟨pos, h⟩ => by rw [← h]⟩
        rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
      rw [hfilt, Finset.sum_eq_single (⟨w.length + 1, by omega⟩ : Fin (w.length + 2))]
      · rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp,
          hno_acc1 (1 + perSym * w.length) le_rfl ⟨w.length + 1, by omega⟩]
        simp only [true_or, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩)]
        · have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
              (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
            simp only [hqAcc, hqRej, Fin.ext_iff]; omega
          have hdQ : M.deltaQ ⟨0, by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩) =
              SelectiveQuantumOp.idOp true := by
            simp [M, coinExitQFA, hper, inputTapeAt_last]
          have hnc : M.nextCfg w (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) true =
              (M.qAcc, ⟨w.length + 1, by omega⟩) := by
            simp [TwoWayQFA.nextCfg, M, coinExitQFA, hk, hper, inputTapeAt_last,
              HeadDir.moveFinClamp, HeadDir.moveFin?]
          simp only [hnh0, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · rw [hnc, coin_kraus_sum_eq _ _ hdQ, idOp_kraus_sum, hat_end.1]
            simp only [↓reduceIte, Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one,
              Complex.ofReal_re]
          · intro τ _ hτ
            split_ifs
            · exact coin_kraus_sum_eq _ _ hdQ τ _ ▸ idOp_kraus_sum_ne hτ _
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
          · simp [hyh]
          · push Not at hyh; simp [hat_end.2 y hyh.1 hyh.2 hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro pos _ hpos
        rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp,
          hno_acc1 (1 + perSym * w.length) le_rfl pos]
        simp only [true_or, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩)]
        · have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
              (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
            simp only [hqAcc, hqRej, Fin.ext_iff]; omega
          simp only [hnh0, ↓reduceIte]
          have hsum0 : (∑ τ : Bool,
              if M.nextCfg w (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) τ = (M.qAcc, pos) then
                ∑ j : Fin (M.deltaQ ⟨0, by omega⟩
                    (inputTapeAt w ⟨w.length + 1, by omega⟩)).numKraus,
                  (M.deltaQ ⟨0, by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩)).kraus τ j *
                    M.ensembleAt w (1 + perSym * w.length)
                      (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) *
                    ((M.deltaQ ⟨0, by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩)).kraus τ j)ᴴ
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            have hne : M.nextCfg w (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) τ ≠ (M.qAcc, pos) := by
              intro h; have h2 := congrArg Prod.snd h
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hk, hper, inputTapeAt_last,
                HeadDir.moveFinClamp, HeadDir.moveFin?] at h2
              exact hpos h2.symm
            simp only [hne, ↓reduceIte]
          rw [hsum0, Matrix.trace_zero, Complex.zero_re]
        · intro y _ hy
          by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
          · simp [hyh]
          · push Not at hyh; simp [hat_end.2 y hyh.1 hyh.2 hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnh_zero : ∀ t, 2 + perSym * w.length ≤ t → M.nonHaltProbAt w t = 0 := by
      intro t ht
      have h0 : ∀ x, x.1 ≠ M.qAcc → x.1 ≠ M.qRej → M.ensembleAt w t x = 0 := by
        induction t, ht using Nat.le_induction with
        | base =>
          intro x hna hnr
          exact hfin_nh x (by simpa [hk] using hna) (by simpa [hk] using hnr)
        | succ t _ iht =>
          intro x hna hnr; rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
          simp only [hnh, ↓reduceIte, zero_add]
          exact Finset.sum_eq_zero fun y _ => by
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [iht y hyh.1 hyh.2]
      unfold TwoWayQFA.nonHaltProbAt
      exact Finset.sum_eq_zero fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2; rw [h0 x hm.1 hm.2, Matrix.trace_zero,
          Complex.zero_re]
    have hacc_const : ∀ t, 2 + perSym * w.length ≤ t →
        M.acceptProbAt w t = M.acceptProbAt w (2 + perSym * w.length) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t hle iht =>
        have h1 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
        have h2 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (t + 1)
        have ha := M.acceptProbAt_mono w (Nat.le_succ t)
        have hr := M.rejectProbAt_mono w (Nat.le_succ t)
        rw [hnh_zero t hle] at h1
        rw [hnh_zero (t + 1) (by omega)] at h2
        linarith
    refine ⟨?_, ?_⟩
    · have hexp : perSym * w.length + k_eps = perSym * w.length := by omega
      rw [hexp, ← hacc_fin]
      apply le_antisymm
      · refine ciSup_le fun t => ?_
        by_cases ht : t ≤ 2 + perSym * w.length
        · exact M.acceptProbAt_mono w ht
        · rw [hacc_const t (by omega)]
      · exact le_ciSup ⟨1, Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩ (2 +
        perSym * w.length)
    · unfold TwoWayQFA.expectedTime
      rw [tsum_eq_sum (s := Finset.range (2 + perSym * w.length))]
      · calc
          ∑ t ∈ Finset.range (2 + perSym * w.length), ENNReal.ofReal (M.nonHaltProbAt w t)
              ≤ ∑ _t ∈ Finset.range (2 + perSym * w.length), (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun t _ =>
                ENNReal.ofReal_le_one.mpr (by
                  have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
                  have ha := M.acceptProbAt_nonneg w t; have hr :=
                    M.rejectProbAt_nonneg w t; linarith)
          _ = ENNReal.ofReal ((perSym * w.length + k_eps + 2 : ℕ) : ℝ) := by
            have hlen : 2 + perSym * w.length = perSym * w.length + k_eps + 2 := by omega
            rw [hlen, ENNReal.ofReal_natCast]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro t ht; simp [hnh_zero t (not_lt.mp (by simpa [Finset.mem_range] using ht))]
  · -- Phase 2 for `k_eps = k' + 1 > 0`: step from `(0, w.length + 1)` to `(perSym, w.length + 1)`,
    -- then `k'` coin steps to `(perSym + k', w.length + 1)`, then final coin step to `qAcc`!
    set k' := k_eps - 1
    have hk' : k_eps = k' + 1 := by omega
    have hphase2 : ∀ (c : ℕ) (hc : c ≤ k'),
        M.ensembleAt w (2 + perSym * w.length + c) (⟨perSym + c, by omega⟩, ⟨w.length +
          1, by omega⟩) =
          ((((1 / 2 : ℝ) ^ (perSym * w.length + c) : ℝ) : ℂ)) • zeroDensity 1 ∧
        (∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
          x.1 ≠ M.qAcc → x.1 ≠ M.qRej → x ≠ (⟨perSym + c, by omega⟩, ⟨w.length + 1, by omega⟩) →
          M.ensembleAt w (2 + perSym * w.length + c) x = 0) ∧
        (∀ pos, M.ensembleAt w (2 + perSym * w.length + c) (M.qAcc, pos) = 0) := by
      intro c
      induction c with
      | zero =>
        intro _
        have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
            x.1 ≠ M.qRej →
            M.ensembleAt w (2 + perSym * w.length) x =
              if x = (⟨perSym, by omega⟩, ⟨w.length + 1, by omega⟩) then
                ((((1 / 2 : ℝ) ^ (perSym * w.length) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
          intro x hnr
          have heq : 2 + perSym * w.length = (1 + perSym * w.length) + 1 := by omega
          rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hself : (if x.1 = M.qAcc ∨
            x.1 = M.qRej then M.ensembleAt w (1 + perSym * w.length) x else 0) = 0 := by
            split_ifs with h1
            · rcases h1 with ha | hr
              · rcases x with ⟨x1, x2⟩; dsimp at ha; rw [ha]; exact hno_acc1 _ le_rfl x2
              · exact absurd hr hnr
            · rfl
          rw [hself, zero_add, Finset.sum_eq_single (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩)]
          · have hnh0 : ¬ ((⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨0, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            have hdQ : M.deltaQ ⟨0, by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩) =
                SelectiveQuantumOp.idOp true := by
              simp [M, coinExitQFA, hper, inputTapeAt_last]
            have hnc : M.nextCfg w (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) true =
                (⟨perSym, by omega⟩, ⟨w.length + 1, by omega⟩) := by
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hk', hper, inputTapeAt_last,
                HeadDir.moveFinClamp, HeadDir.moveFin?]
            simp only [hnh0, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · rw [hnc, coin_kraus_sum_eq _ _ hdQ, idOp_kraus_sum]
              rw [show M.ensembleAt w (1 + perSym * w.length)
                  (⟨0, by omega⟩, ⟨w.length + 1, by omega⟩) =
                  ((((1 / 2 : ℝ) ^ (perSym * w.length) : ℝ) : ℂ)) • zeroDensity 1 from hat_end.1]
              simp only [eq_comm]
            · intro τ _ hτ
              split_ifs
              · exact coin_kraus_sum_eq _ _ hdQ τ _ ▸ idOp_kraus_sum_ne hτ _
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [hat_end.2 y hyh.1 hyh.2 hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨by
            have hnr' : (⟨perSym, by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
              rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [add_zero]; rw [hstep _ hnr']; simp,
          fun x _ hnr hx => by
            simp only [add_zero] at hx ⊢
            rw [hstep x hnr]; simp only [hx, ↓reduceIte],
          fun pos => by
            simp only [add_zero]
            rw [hstep _ M.hAccNeRej]
            have hne : (M.qAcc, pos) ≠ (⟨perSym, by omega⟩, ⟨w.length + 1, by omega⟩) := by
              intro h; have := congrArg (fun p => p.1.val) h
              rw [hqAcc] at this; dsimp at this; omega
            simp only [hne, ↓reduceIte]⟩
      | succ c ihc =>
        intro hc
        obtain ⟨ih_v, ih_z, ih_a⟩ := ihc (by omega)
        have hstep : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
            x.1 ≠ M.qRej →
            M.ensembleAt w (2 + perSym * w.length + (c + 1)) x =
              if x = (⟨perSym + (c + 1), by omega⟩, ⟨w.length + 1, by omega⟩) then
                ((((1 / 2 : ℝ) ^ (perSym * w.length + (c +
                  1)) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
          intro x hnr
          have heq : 2 + perSym * w.length + (c + 1) = (2 + perSym * w.length + c) + 1 := by omega
          rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hself : (if x.1 = M.qAcc ∨
            x.1 = M.qRej then M.ensembleAt w (2 + perSym * w.length + c) x else 0) = 0 := by
            split_ifs with h1
            · rcases h1 with ha | hr
              · rcases x with ⟨x1, x2⟩; dsimp at ha; rw [ha]; exact ih_a x2
              · exact absurd hr hnr
            · rfl
          rw [hself, zero_add, Finset.sum_eq_single (⟨perSym + c, by omega⟩, ⟨w.length +
            1, by omega⟩)]
          · have hnl : ¬ (perSym + c < perSym) := by omega
            have hlt : perSym + c < perSym + k_eps := by omega
            have hlt1 : perSym + c + 1 < perSym + k_eps := by omega
            have hnhc : ¬ ((⟨perSym + c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
                (⟨perSym + c, by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
              simp only [hqAcc, hqRej, Fin.ext_iff]; omega
            have hdQ : M.deltaQ ⟨perSym + c, by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩) =
                SelectiveQuantumOp.fairCoin true false (by decide) := by
              simp [M, coinExitQFA, hnl, hlt]
            have hnc : M.nextCfg w (⟨perSym + c, by omega⟩, ⟨w.length + 1, by omega⟩) true =
                (⟨perSym + (c + 1), by omega⟩, ⟨w.length + 1, by omega⟩) := by
              have heq_s : (⟨perSym + c + 1, by omega⟩ : Fin (perSym + k_eps + 3)) =
                  ⟨perSym + (c + 1), by omega⟩ := by apply Fin.ext; dsimp; omega
              simp [TwoWayQFA.nextCfg, M, coinExitQFA, hnl, hlt, hlt1, HeadDir.moveFinClamp,
                HeadDir.moveFin?, heq_s]
            simp only [hnhc, ↓reduceIte]
            rw [Finset.sum_eq_single true]
            · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
                ← Complex.ofReal_mul]
              have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * w.length + c) =
                  (1 / 2 : ℝ) ^ (perSym * w.length + (c + 1)) := by rw [← pow_succ']; ring_nf
              rw [hpow]
              simp only [eq_comm]
            · intro τ _ hτ
              have hne : M.nextCfg w (⟨perSym + c, by omega⟩, ⟨w.length + 1, by omega⟩) τ ≠ x := by
                intro h; have h1 := congrArg Prod.fst h
                simp [TwoWayQFA.nextCfg, M, coinExitQFA, hnl, hlt, hτ] at h1
                exact hnr (by rw [hqRej]; exact h1.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [ih_z y hyh.1 hyh.2 hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨by
            have hnr' : (⟨perSym + (c + 1), by omega⟩ : Fin (perSym + k_eps + 3)) ≠ M.qRej := by
              rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
            rw [hstep _ hnr']; simp,
          fun x _ hnr hx => by rw [hstep x hnr]; simp [hx],
          fun pos => by
            rw [hstep _ M.hAccNeRej]
            have hne : (M.qAcc, pos) ≠
                (⟨perSym + (c + 1), by omega⟩, ⟨w.length + 1, by omega⟩) := by
              intro h; have := congrArg (fun p => p.1.val) h
              rw [hqAcc] at this; dsimp at this; omega
            simp [hne]⟩
    -- Final coin step at `2 + perSym * w.length + k' + 1 = perSym * w.length + k_eps + 2`!
    obtain ⟨ih_v, ih_z, ih_a⟩ := hphase2 k' le_rfl
    have hfin_step : ∀ x : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length,
        x.1 ≠ M.qRej →
        M.ensembleAt w (perSym * w.length + k_eps + 2) x =
          if x = (M.qAcc, ⟨w.length + 1, by omega⟩) then
            ((((1 / 2 : ℝ) ^ (perSym * w.length + k_eps) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
      intro x hnr
      have heq : perSym * w.length + k_eps + 2 = (2 + perSym * w.length + k') + 1 := by omega
      rw [heq, TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
      have hself : (if x.1 = M.qAcc ∨
        x.1 = M.qRej then M.ensembleAt w (2 + perSym * w.length + k') x else 0) = 0 := by
        split_ifs with h1
        · rcases h1 with ha | hr
          · rcases x with ⟨x1, x2⟩; dsimp at ha; rw [ha]; exact ih_a x2
          · exact absurd hr hnr
        · rfl
      rw [hself, zero_add, Finset.sum_eq_single (⟨perSym + k', by omega⟩, ⟨w.length + 1, by omega⟩)]
      · have hnl : ¬ (perSym + k' < perSym) := by omega
        have hlt : perSym + k' < perSym + k_eps := by omega
        have hnlt : ¬ (perSym + k' + 1 < perSym + k_eps) := by omega
        have hnhc : ¬ ((⟨perSym + k', by omega⟩ : Fin (perSym + k_eps + 3)) = M.qAcc ∨
            (⟨perSym + k', by omega⟩ : Fin (perSym + k_eps + 3)) = M.qRej) := by
          simp only [hqAcc, hqRej, Fin.ext_iff]; omega
        have hdQ : M.deltaQ ⟨perSym + k', by omega⟩ (inputTapeAt w ⟨w.length + 1, by omega⟩) =
            SelectiveQuantumOp.fairCoin true false (by decide) := by
          simp [M, coinExitQFA, hnl, hlt]
        have hnc : M.nextCfg w (⟨perSym + k', by omega⟩, ⟨w.length + 1, by omega⟩) true =
            (M.qAcc, ⟨w.length + 1, by omega⟩) := by
          simp [TwoWayQFA.nextCfg, M, coinExitQFA, hnl, hlt, hnlt, HeadDir.moveFinClamp,
            HeadDir.moveFin?]
        simp only [hnhc, ↓reduceIte]
        rw [Finset.sum_eq_single true]
        · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
            ← Complex.ofReal_mul]
          have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (perSym * w.length + k') =
              (1 / 2 : ℝ) ^ (perSym * w.length + k_eps) := by rw [← pow_succ', hk']; ring_nf
          rw [hpow]
          simp only [eq_comm]
        · intro τ _ hτ
          have hne : M.nextCfg w (⟨perSym + k', by omega⟩, ⟨w.length + 1, by omega⟩) τ ≠ x := by
            intro h; have h1 := congrArg Prod.fst h
            simp [TwoWayQFA.nextCfg, M, coinExitQFA, hnl, hlt, hτ] at h1
            exact hnr (by rw [hqRej]; exact h1.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
        · simp [hyh]
        · push Not at hyh; simp [ih_z y hyh.1 hyh.2 hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnh_zero : ∀ t, perSym * w.length + k_eps + 2 ≤ t → M.nonHaltProbAt w t = 0 := by
      intro t ht
      have h0 : ∀ x, x.1 ≠ M.qAcc → x.1 ≠ M.qRej → M.ensembleAt w t x = 0 := by
        induction t, ht using Nat.le_induction with
        | base =>
          intro x hna hnr; rw [hfin_step x hnr]
          have hne : x ≠ (M.qAcc, ⟨w.length + 1, by omega⟩) := fun h => hna (congrArg Prod.fst h)
          simp [hne]
        | succ t _ iht =>
          intro x hna hnr; rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
          have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
          simp only [hnh, ↓reduceIte, zero_add]
          exact Finset.sum_eq_zero fun y _ => by
            by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
            · simp [hyh]
            · push Not at hyh; simp [iht y hyh.1 hyh.2]
      unfold TwoWayQFA.nonHaltProbAt
      exact Finset.sum_eq_zero fun x hx => by
        have hm := (Finset.mem_filter.mp hx).2; rw [h0 x hm.1 hm.2, Matrix.trace_zero,
          Complex.zero_re]
    have hacc_fin : M.acceptProbAt w (perSym * w.length + k_eps + 2) =
        ((1 / 2 : ℝ) ^ (perSym * w.length + k_eps)) := by
      unfold TwoWayQFA.acceptProbAt
      rw [Finset.sum_eq_single (M.qAcc, ⟨w.length + 1, by omega⟩)]
      · rw [hfin_step _ M.hAccNeRej]
        simp only [↓reduceIte, Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one,
          Complex.ofReal_re]
      · intro x hx hne
        have hst : x.1 = M.qAcc := (Finset.mem_filter.mp hx).2
        rw [hfin_step x (by rw [hst]; exact M.hAccNeRej)]; simp [hne]
      · intro h
        exact absurd (show (M.qAcc, (⟨w.length + 1, by omega⟩ : Fin (w.length + 2))) ∈
          Finset.univ.filter
            (fun c : TwoWayQFACfg (Fin (perSym + k_eps + 3)) w.length => c.1 = M.qAcc) from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) h
    have hacc_const : ∀ t, perSym * w.length + k_eps + 2 ≤ t →
        M.acceptProbAt w t = M.acceptProbAt w (perSym * w.length + k_eps + 2) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t hle iht =>
        have h1 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
        have h2 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (t + 1)
        have ha := M.acceptProbAt_mono w (Nat.le_succ t)
        have hr := M.rejectProbAt_mono w (Nat.le_succ t)
        rw [hnh_zero t hle] at h1
        rw [hnh_zero (t + 1) (by omega)] at h2
        linarith
    refine ⟨?_, ?_⟩
    · rw [← hacc_fin]
      apply le_antisymm
      · refine ciSup_le fun t => ?_
        by_cases ht : t ≤ perSym * w.length + k_eps + 2
        · exact M.acceptProbAt_mono w ht
        · rw [hacc_const t (by omega)]
      · exact le_ciSup ⟨1, Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩ (perSym * w.length +
        k_eps + 2)
    · unfold TwoWayQFA.expectedTime
      rw [tsum_eq_sum (s := Finset.range (perSym * w.length + k_eps + 2))]
      · calc
          ∑ t ∈ Finset.range (perSym * w.length + k_eps + 2), ENNReal.ofReal (M.nonHaltProbAt w t)
              ≤ ∑ _t ∈ Finset.range (perSym * w.length + k_eps + 2), (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun t _ =>
                ENNReal.ofReal_le_one.mpr (by
                  have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
                  have ha := M.acceptProbAt_nonneg w t; have hr :=
                    M.rejectProbAt_nonneg w t; linarith)
          _ = ENNReal.ofReal ((perSym * w.length + k_eps + 2 : ℕ) : ℝ) := by
            rw [ENNReal.ofReal_natCast]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro t ht; simp [hnh_zero t (not_lt.mp (by simpa [Finset.mem_range] using ht))]


/-! ### Constant coin-flip machine and `K`-fold sequential iteration -/

/-- Constant `k_eps`-coin-flip 2QCFA accepting with probability `2^{-k_eps}`
in at most `k_eps + 1` steps. -/
noncomputable def constCoinQFA {Γ : Type*} (k_eps : ℕ) :
    TwoWayQFA (Fin (k_eps + 2)) Γ Bool 1 where
  hk := one_pos
  deltaQ q _ :=
    if q.val < k_eps then SelectiveQuantumOp.fairCoin true false (by decide)
    else SelectiveQuantumOp.idOp true
  deltaC q _ τ :=
    if h : q.val < k_eps then
      if τ then (⟨q.val + 1, by omega⟩, .stay) else (⟨k_eps + 1, by omega⟩, .stay)
    else (q, .stay)
  q0 := ⟨0, by omega⟩
  tau0 := true
  qAcc := ⟨k_eps, by omega⟩
  qRej := ⟨k_eps + 1, by omega⟩
  hAccNeRej := by intro h; have := congrArg Fin.val h; dsimp at this; omega

theorem constCoinQFA_props {Γ : Type*} (k_eps : ℕ) (w : List Γ) :
    (constCoinQFA (Γ := Γ) k_eps).acceptProb w = ((1 : ℝ) / 2) ^ k_eps ∧
    (constCoinQFA (Γ := Γ) k_eps).expectedTime w ≤ ENNReal.ofReal ((k_eps + 1 : ℕ) : ℝ) := by
  set M := constCoinQFA (Γ := Γ) k_eps
  have hqAcc : M.qAcc = ⟨k_eps, by omega⟩ := rfl
  have hqRej : M.qRej = ⟨k_eps + 1, by omega⟩ := rfl
  have hind : ∀ (c : ℕ) (hc : c ≤ k_eps),
      M.ensembleAt w c (⟨c, by omega⟩, ⟨0, by omega⟩) =
        ((((1 / 2 : ℝ) ^ c : ℝ) : ℂ)) • zeroDensity 1 ∧
      (∀ x : TwoWayQFACfg (Fin (k_eps + 2)) w.length,
        x.1 ≠ M.qRej → x ≠ (⟨c, by omega⟩, ⟨0, by omega⟩) → M.ensembleAt w c x = 0) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨by simp [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble, TwoWayQFA.initCfg, M,
        constCoinQFA],
        fun x _ hx => by
          rw [TwoWayQFA.ensembleAt, TwoWayQFA.initEnsemble,
            show M.initCfg w.length = (⟨0, by omega⟩, ⟨0, by omega⟩) from rfl]
          simp only [hx, ↓reduceIte]⟩
    | succ c ih =>
      intro hc
      obtain ⟨ih_v, ih_z⟩ := ih (by omega)
      have hstep : ∀ x : TwoWayQFACfg (Fin (k_eps + 2)) w.length, x.1 ≠ M.qRej →
          M.ensembleAt w (c + 1) x =
            if x = (⟨c + 1, by omega⟩, ⟨0, by omega⟩) then
              ((((1 / 2 : ℝ) ^ (c + 1) : ℝ) : ℂ)) • zeroDensity 1 else 0 := by
        intro x hnr
        rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
        have hself : (if x.1 = M.qAcc ∨ x.1 = M.qRej then M.ensembleAt w c x else 0) = 0 := by
          split_ifs with h1
          · rcases h1 with ha | hr
            · exact ih_z x (by rw [ha]; exact M.hAccNeRej) fun h => by
                have hv := congrArg (fun p => p.1.val) h
                rw [ha, hqAcc] at hv; dsimp at hv; omega
            · exact absurd hr hnr
          · rfl
        rw [hself, zero_add, Finset.sum_eq_single (⟨c, by omega⟩, ⟨0, by omega⟩)]
        · have hlt : c < k_eps := by omega
          have hnhc : ¬ ((⟨c, by omega⟩ : Fin (k_eps + 2)) = M.qAcc ∨
              (⟨c, by omega⟩ : Fin (k_eps + 2)) = M.qRej) := by
            simp only [hqAcc, hqRej, Fin.ext_iff]; omega
          have hdQ : M.deltaQ ⟨c, by omega⟩ (inputTapeAt w ⟨0, by omega⟩) =
              SelectiveQuantumOp.fairCoin true false (by decide) := by
            simp [M, constCoinQFA, hlt]
          have hnc : M.nextCfg w (⟨c, by omega⟩, ⟨0, by omega⟩) true =
              (⟨c + 1, by omega⟩, ⟨0, by omega⟩) := by
            simp [TwoWayQFA.nextCfg, M, constCoinQFA, hlt, HeadDir.moveFinClamp, HeadDir.moveFin?]
          simp only [hnhc, ↓reduceIte]
          rw [Finset.sum_eq_single true]
          · rw [hnc, coin_kraus_sum_eq _ _ hdQ, fairCoin_kraus_sum, ih_v, smul_smul,
              ← Complex.ofReal_mul]
            have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ c = (1 / 2 : ℝ) ^ (c + 1) := by
              rw [← pow_succ']
            rw [hpow]
            simp only [eq_comm]
          · intro τ _ hτ
            have hne : M.nextCfg w (⟨c, by omega⟩, ⟨0, by omega⟩) τ ≠ x := by
              intro h; have h1 := congrArg Prod.fst h
              simp [TwoWayQFA.nextCfg, M, constCoinQFA, hlt, hτ] at h1
              exact hnr (by rw [hqRej]; exact h1.symm)
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
          · simp [hyh]
          · push Not at hyh; simp [ih_z y hyh.2 hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨?_, fun x hnr hx => by rw [hstep x hnr]; simp only [hx, ↓reduceIte]⟩
      have hnr' : (⟨c + 1, by omega⟩ : Fin (k_eps + 2)) ≠ M.qRej := by
        rw [hqRej]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hstep _ hnr']; simp
  obtain ⟨hv, hz⟩ := hind k_eps le_rfl
  have hnh0 : ∀ t, k_eps ≤ t → M.nonHaltProbAt w t = 0 := by
    intro t ht
    have h0 : ∀ x, x.1 ≠ M.qAcc → x.1 ≠ M.qRej → M.ensembleAt w t x = 0 := by
      induction t, ht using Nat.le_induction with
      | base => intro x hna hnr; exact hz x hnr (fun h => hna (congrArg Prod.fst h))
      | succ t _ iht =>
        intro x hna hnr; rw [TwoWayQFA.ensembleAt, TwoWayQFA.stepOp]
        have hnh : ¬ (x.1 = M.qAcc ∨ x.1 = M.qRej) := by tauto
        simp only [hnh, ↓reduceIte, zero_add]
        exact Finset.sum_eq_zero fun y _ => by
          by_cases hyh : y.1 = M.qAcc ∨ y.1 = M.qRej
          · simp [hyh]
          · push Not at hyh; simp [iht y hyh.1 hyh.2]
    unfold TwoWayQFA.nonHaltProbAt
    exact Finset.sum_eq_zero fun x hx => by
      have hm := (Finset.mem_filter.mp hx).2; rw [h0 x hm.1 hm.2, Matrix.trace_zero,
        Complex.zero_re]
  have hacc_at : M.acceptProbAt w k_eps = ((1 / 2 : ℝ) ^ k_eps) := by
    unfold TwoWayQFA.acceptProbAt
    rw [Finset.sum_eq_single (M.qAcc, ⟨0, by omega⟩)]
    · rw [hqAcc, hv, Matrix.trace_smul, trace_zeroDensity, smul_eq_mul, mul_one, Complex.ofReal_re]
    · intro x hx hne
      have hst : x.1 = M.qAcc := (Finset.mem_filter.mp hx).2
      rw [hz x (by rw [hst]; exact M.hAccNeRej) (by rw [← hqAcc]; exact hne),
        Matrix.trace_zero, Complex.zero_re]
    · intro h
      exact absurd (show (M.qAcc, (⟨0, by omega⟩ : Fin (w.length + 2))) ∈
        Finset.univ.filter (fun c : TwoWayQFACfg (Fin (k_eps + 2)) w.length => c.1 = M.qAcc) from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) h
  have hacc_const : ∀ t, k_eps ≤ t → M.acceptProbAt w t = M.acceptProbAt w k_eps := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t hle iht =>
      have h1 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
      have h2 := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w (t + 1)
      have ha := M.acceptProbAt_mono w (Nat.le_succ t)
      have hr := M.rejectProbAt_mono w (Nat.le_succ t)
      rw [hnh0 t hle] at h1
      rw [hnh0 (t + 1) (by omega)] at h2
      linarith
  refine ⟨?_, ?_⟩
  · rw [← hacc_at]
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      by_cases ht : t ≤ k_eps
      · exact M.acceptProbAt_mono w ht
      · rw [hacc_const t (by omega)]
    · exact le_ciSup ⟨1, Set.forall_mem_range.mpr (M.acceptProbAt_le_one w)⟩ k_eps
  · unfold TwoWayQFA.expectedTime
    rw [tsum_eq_sum (s := Finset.range k_eps)]
    · calc
        ∑ t ∈ Finset.range k_eps, ENNReal.ofReal (M.nonHaltProbAt w t)
            ≤ ∑ _t ∈ Finset.range k_eps, (1 : ℝ≥0∞) := Finset.sum_le_sum fun t _ =>
              ENNReal.ofReal_le_one.mpr (by
                have h := M.acceptProbAt_add_rejectProbAt_add_nonHaltProbAt w t
                have ha := M.acceptProbAt_nonneg w t; have hr :=
                  M.rejectProbAt_nonneg w t; linarith)
        _ = ENNReal.ofReal (k_eps : ℝ) := by simp [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((k_eps + 1 : ℕ) : ℝ) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.le_succ k_eps)
    · intro t ht; simp [hnh0 t (not_lt.mp (by simpa [Finset.mem_range] using ht))]

/-- Classical state type for `(K + 1)`-fold sequential iteration of a 2QCFA. -/
@[expose] def IterSeqState (Q : Type*) : ℕ → Type _
  | 0 => Q
  | K + 1 => Q ⊕ Unit ⊕ IterSeqState Q K

/-- Measurement outcome type for `(K + 1)`-fold sequential iteration of a 2QCFA. -/
@[expose] def IterSeqOutcome (T : Type*) : ℕ → Type _
  | 0 => T
  | K + 1 => T ⊕ IterSeqOutcome T K ⊕ Unit

/-- Qubit count for `(K + 1)`-fold sequential iteration of a 2QCFA. -/
@[expose] def IterSeqQubits (k : ℕ) : ℕ → ℕ
  | 0 => k
  | K + 1 => max k (IterSeqQubits k K)

instance instFintypeIterSeqState (Q : Type*) [Fintype Q] : (K : ℕ) → Fintype (IterSeqState Q K)
  | 0 => inferInstanceAs (Fintype Q)
  | K + 1 =>
    letI := instFintypeIterSeqState Q K
    inferInstanceAs (Fintype (Q ⊕ Unit ⊕ IterSeqState Q K))

instance instDecidableEqIterSeqState (Q : Type*) [DecidableEq Q] :
    (K : ℕ) → DecidableEq (IterSeqState Q K)
  | 0 => inferInstanceAs (DecidableEq Q)
  | K + 1 =>
    letI := instDecidableEqIterSeqState Q K
    inferInstanceAs (DecidableEq (Q ⊕ Unit ⊕ IterSeqState Q K))

instance instFintypeIterSeqOutcome (T : Type*) [Fintype T] :
    (K : ℕ) → Fintype (IterSeqOutcome T K)
  | 0 => inferInstanceAs (Fintype T)
  | K + 1 =>
    letI := instFintypeIterSeqOutcome T K
    inferInstanceAs (Fintype (T ⊕ IterSeqOutcome T K ⊕ Unit))

instance instDecidableEqIterSeqOutcome (T : Type*) [DecidableEq T] :
    (K : ℕ) → DecidableEq (IterSeqOutcome T K)
  | 0 => inferInstanceAs (DecidableEq T)
  | K + 1 =>
    letI := instDecidableEqIterSeqOutcome T K
    inferInstanceAs (DecidableEq (T ⊕ IterSeqOutcome T K ⊕ Unit))

/-- `(K + 1)`-fold sequential iteration of a 2QCFA `M`. -/
noncomputable def iterSeqQFA {Q Γ T : Type*} [Fintype Q] [Fintype T]
    [DecidableEq Q] [DecidableEq T] {k : ℕ} (M : TwoWayQFA Q Γ T k) :
    (K : ℕ) → TwoWayQFA (IterSeqState Q K) Γ (IterSeqOutcome T K) (IterSeqQubits k K)
  | 0 => M
  | K + 1 => M.seq (iterSeqQFA M K)

theorem iterSeqQFA_props {Q Γ T : Type*} [Fintype Q] [Fintype T]
    [DecidableEq Q] [DecidableEq T] {k : ℕ} (M : TwoWayQFA Q Γ T k) (K : ℕ) (w : List Γ) :
    (iterSeqQFA M K).acceptProb w = (M.acceptProb w) ^ (K + 1) ∧
    (iterSeqQFA M K).expectedTime w ≤
      ENNReal.ofReal ((K + 1 : ℕ) : ℝ) * (M.expectedTime w + ENNReal.ofReal ((w.length +
        3 : ℕ) : ℝ)) := by
  induction K with
  | zero =>
    simp only [pow_one, Nat.zero_add, Nat.cast_one, ENNReal.ofReal_one, one_mul]
    exact ⟨rfl, le_self_add⟩
  | succ K ih =>
    obtain ⟨iha, iht⟩ := ih
    change (M.seq (iterSeqQFA M K)).acceptProb w = (M.acceptProb w) ^ (K + 1 + 1) ∧
      (M.seq (iterSeqQFA M K)).expectedTime w ≤ _
    refine ⟨?_, ?_⟩
    · rw [TwoWayQFA.seq_acceptProb, iha]; ring
    · refine (TwoWayQFA.seq_expectedTime_le M (iterSeqQFA M K) w).trans ?_
      have hpa : M.acceptProb w ≤ 1 := M.acceptProb_le_one w
      have h1 : ENNReal.ofReal (((w.length + 3 : ℕ) : ℝ) * M.acceptProb w) ≤
          ENNReal.ofReal ((w.length + 3 : ℕ) : ℝ) :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hpa)
      have h2 : ENNReal.ofReal (M.acceptProb w) * (iterSeqQFA M K).expectedTime w ≤
          1 * (ENNReal.ofReal ((K + 1 : ℕ) : ℝ) * (M.expectedTime w + ENNReal.ofReal ((w.length +
            3 : ℕ) : ℝ))) :=
        mul_le_mul' (ENNReal.ofReal_le_one.mpr hpa) iht
      calc
        _ ≤ (M.expectedTime w + ENNReal.ofReal ((w.length + 3 : ℕ) : ℝ)) +
            ENNReal.ofReal ((K + 1 : ℕ) : ℝ) * (M.expectedTime w + ENNReal.ofReal ((w.length +
              3 : ℕ) : ℝ)) :=
          add_le_add (add_le_add le_rfl h1) (by simpa using h2)
        _ = ENNReal.ofReal ((K + 1 + 1 : ℕ) : ℝ) * (M.expectedTime w + ENNReal.ofReal ((w.length +
          3 : ℕ) : ℝ)) := by
          rw [← one_add_mul, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _)]
          congr 2; push_cast; ring


end CslibFrontier.Computability
