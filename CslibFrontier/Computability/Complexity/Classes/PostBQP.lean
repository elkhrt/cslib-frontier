module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PostBQP.Basic
import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Complexity.Classes.QMA.NP
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PostBQP.Gadgets

/-!
# Characterization `PostBQP = PP`

This module completes the proof of the complexity-class equality `PostBQP = PP` and its
promise-problem counterpart `PromisePostBQP = promiseClass PP` over `CslibFrontier`'s
polynomial-time uniform quantum circuit families (`Cslib.Quantum.UniformCircuitFamily`) and
`Cslib.Complexity.PP`.

## Main results

* `CslibFrontier.Complexity.PP_subset_PostBQP`: `PP enc ⊆ PostBQP enc`.
* `CslibFrontier.Complexity.PostBQP_eq_PP`: `PostBQP enc = PP enc`.
* `CslibFrontier.Complexity.PromisePostBQP_eq_promiseClass_PP`:
  `PromisePostBQP enc = promiseClass (PP enc)`.
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Finset Turing.MultiTapeTM

namespace CslibFrontier.Complexity

variable {α : Type}

private theorem getD_of_len_le {β : Type*} (l : List β) (d : β) {n : ℕ} (h : l.length ≤ n) :
    l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- Acceptance probability bound for the product Bernoulli experiment over `m_n + 1` scales
`k ∈ {0, ..., m_n}` with `R_n = 4 * r_n` independent repetitions per scale, when some scale
`k_star` has success probability `pk k_star ≥ 9 / 10`. -/
private theorem product_bernoulli_yes_ge {m_n r_n : ℕ} (hr4 : 4 ≤ r_n)
    (pk : ℕ → ℝ) (hpk0 : ∀ k, 0 ≤ pk k) (hpk1 : ∀ k, pk k ≤ 1)
    (k_star : Fin (m_n + 1)) (hpk_star : 9 / 10 ≤ pk k_star.1) :
    let R_n := 4 * r_n
    let w_k : Fin (m_n + 1) → (Fin R_n → Bool) → ℝ := fun k v =>
      ∏ j : Fin R_n, if v j then 1 - pk k.1 else pk k.1
    let goodK : (Fin R_n → Bool) → Prop := fun v =>
      3 * r_n ≤ (univ.filter fun j => v j = false).card
    (2 / 3 : ℝ) ≤
      ∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, goodK (u k)) then ∏ k : Fin (m_n + 1), w_k k (u k) else 0 := by
  intro R_n w_k goodK
  have hwk_nonneg (k : Fin (m_n + 1)) (v : Fin R_n → Bool) : 0 ≤ w_k k v :=
    Finset.prod_nonneg fun j _ => by
      cases v j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hpk0 k.1
      · linarith [hpk1 k.1]
  have hwk_sum (k : Fin (m_n + 1)) : ∑ v : Fin R_n → Bool, w_k k v = 1 := by
    rw [show (∑ v : Fin R_n → Bool, w_k k v) =
      ∏ _j : Fin R_n, (pk k.1 + (1 - pk k.1)) by
        simpa [w_k] using sum_prod_bool_eq (fun _ : Fin R_n => fun b : Bool =>
          if b then 1 - pk k.1 else pk k.1)]
    simp
  have htotal : (∑ u : Fin (m_n + 1) → Fin R_n → Bool, ∏ k, w_k k (u k)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ => hwk_sum k
  have hbad_le : 1 - (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, goodK (u k)) then ∏ k : Fin (m_n + 1), w_k k (u k) else 0) ≤
      ∑ v : Fin R_n → Bool with (univ.filter fun j => v j = false).card < 3 * r_n,
        w_k k_star v := by
    rw [← htotal, ← Finset.sum_sub_distrib]
    have hsub : ∀ u : Fin (m_n + 1) → Fin R_n → Bool,
        (∏ k, w_k k (u k)) - (if ∃ k, goodK (u k) then ∏ k, w_k k (u k) else 0) ≤
          if ¬goodK (u k_star) then ∏ k, w_k k (u k) else 0 := by
      intro u
      by_cases h1 : ∃ k, goodK (u k)
      · rw [ite_eq_left h1, sub_self]
        by_cases h2 : goodK (u k_star)
        · simp [h2]
        · simpa [h2] using Finset.prod_nonneg fun k _ => hwk_nonneg k (u k)
      · rw [ite_eq_right h1, sub_zero, ite_eq_left (fun hk => h1 ⟨k_star, hk⟩)]
    refine (Finset.sum_le_sum fun u _ => hsub u).trans_eq ?_
    have hmarg : (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if ¬goodK (u k_star) then ∏ k, w_k k (u k) else 0) =
        ∑ u : Fin (m_n + 1) → Fin R_n → Bool,
          ∏ k, (if k = k_star then (if ¬goodK (u k) then w_k k (u k) else 0)
            else w_k k (u k)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hg : ¬goodK (u k_star)
      · rw [ite_eq_left hg]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hk : k = k_star
        · subst hk; simp [hg]
        · simp [hk]
      · rw [ite_eq_right hg]
        symm
        exact Finset.prod_eq_zero (mem_univ k_star) (by simp [hg])
    rw [hmarg, ← Fintype.prod_sum
      (fun k v => if k = k_star then (if ¬goodK v then w_k k v else 0) else w_k k v),
      Finset.prod_eq_single k_star]
    · simp only [↓reduceIte, goodK, not_le, Finset.sum_filter]
    · intro k _ hk
      simpa [hk] using hwk_sum k
    · intro h; exact (h (mem_univ k_star)).elim
  have htail := sum_prod_lt_three_quarters_le r_n hpk_star (hpk1 k_star.1)
  have hpow4 : (3 / 4 : ℝ) ^ r_n ≤ 1 / 3 := by
    calc (3 / 4 : ℝ) ^ r_n ≤ (3 / 4 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hr4
      _ ≤ 1 / 3 := by norm_num
  linarith [hbad_le.trans htail]

/-- Acceptance probability bound for the product Bernoulli experiment over `m_n + 1` scales
with `r_n = 4 * (m_n + 1)` and `R_n = 4 * r_n`, when every scale satisfies `pk k ≤ 1 / 2`. -/
private theorem product_bernoulli_no_le (m_n : ℕ)
    (pk : ℕ → ℝ) (hpk0 : ∀ k, 0 ≤ pk k) (hpk_half : ∀ k, pk k ≤ 1 / 2) :
    let r_n := 4 * (m_n + 1)
    let R_n := 4 * r_n
    let w_k : Fin (m_n + 1) → (Fin R_n → Bool) → ℝ := fun k v =>
      ∏ j : Fin R_n, if v j then 1 - pk k.1 else pk k.1
    let goodK : (Fin R_n → Bool) → Prop := fun v =>
      3 * r_n ≤ (univ.filter fun j => v j = false).card
    (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, goodK (u k)) then ∏ k : Fin (m_n + 1), w_k k (u k) else 0) ≤ 1 / 3 := by
  intro r_n R_n w_k goodK
  have hwk_nonneg (k : Fin (m_n + 1)) (v : Fin R_n → Bool) : 0 ≤ w_k k v :=
    Finset.prod_nonneg fun j _ => by
      cases v j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hpk0 k.1
      · linarith [hpk_half k.1]
  have hwk_sum (k : Fin (m_n + 1)) : ∑ v : Fin R_n → Bool, w_k k v = 1 := by
    rw [show (∑ v : Fin R_n → Bool, w_k k v) =
      ∏ _j : Fin R_n, (pk k.1 + (1 - pk k.1)) by
        simpa [w_k] using sum_prod_bool_eq (fun _ : Fin R_n => fun b : Bool =>
          if b then 1 - pk k.1 else pk k.1)]
    simp
  have hunion : (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, goodK (u k)) then ∏ k : Fin (m_n + 1), w_k k (u k) else 0) ≤
      ∑ k : Fin (m_n + 1),
        ∑ v : Fin R_n → Bool with 3 * r_n ≤ (univ.filter fun j => v j = false).card,
          w_k k v := by
    have hpt (u : Fin (m_n + 1) → Fin R_n → Bool) :
        (if ∃ k, goodK (u k) then ∏ k, w_k k (u k) else 0) ≤
          ∑ k : Fin (m_n + 1), if goodK (u k) then ∏ j, w_k j (u j) else 0 := by
      by_cases h : ∃ k, goodK (u k)
      · obtain ⟨k₀, hk₀⟩ := h
        rw [ite_eq_left ⟨k₀, hk₀⟩]
        calc
          ∏ j, w_k j (u j)
            = (if goodK (u k₀) then ∏ j, w_k j (u j) else 0) := (ite_eq_left hk₀).symm
          _ ≤ ∑ k : Fin (m_n + 1), if goodK (u k) then ∏ j, w_k j (u j) else 0 :=
            Finset.single_le_sum
              (f := fun k : Fin (m_n + 1) => if goodK (u k) then ∏ j, w_k j (u j) else 0)
              (fun k _ => by
                split_ifs
                · exact Finset.prod_nonneg fun j _ => hwk_nonneg j (u j)
                · exact le_rfl) (mem_univ k₀)
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun k _ => by
          split_ifs
          · exact Finset.prod_nonneg fun j _ => hwk_nonneg j (u j)
          · exact le_rfl
    refine (Finset.sum_le_sum fun u _ => hpt u).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmarg : (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if goodK (u k) then ∏ j, w_k j (u j) else 0) =
        ∑ u : Fin (m_n + 1) → Fin R_n → Bool,
          ∏ j, (if j = k then (if goodK (u j) then w_k j (u j) else 0) else w_k j (u j)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hg : goodK (u k)
      · rw [ite_eq_left hg]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · subst hjk; simp [hg]
        · simp [hjk]
      · rw [ite_eq_right hg]
        symm
        exact Finset.prod_eq_zero (mem_univ k) (by simp [hg])
    rw [hmarg, ← Fintype.prod_sum
      (fun j v => if j = k then (if goodK v then w_k j v else 0) else w_k j v),
      Finset.prod_eq_single k]
    · simp only [↓reduceIte, goodK, Finset.sum_filter]
    · intro j _ hjk
      simpa [hjk] using hwk_sum j
    · intro h; exact (h (mem_univ k)).elim
  calc
    (∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, goodK (u k)) then ∏ k : Fin (m_n + 1), w_k k (u k) else 0)
      ≤ ∑ k : Fin (m_n + 1),
          ∑ v : Fin R_n → Bool with 3 * r_n ≤ (univ.filter fun j => v j = false).card,
            w_k k v := hunion
    _ ≤ ∑ _k : Fin (m_n + 1), (2 / 3 : ℝ) ^ r_n :=
        Finset.sum_le_sum fun k _ =>
          sum_prod_ge_three_quarters_le r_n (hpk0 k.1) (hpk_half k.1)
    _ = ((m_n + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (4 * (m_n + 1)) := by
        simp [r_n]
    _ ≤ 1 / 3 := succ_mul_two_thirds_pow_le m_n

private theorem evalOutput_circuit_eq {L : ℕ}
    (circuits : (n : ℕ) → Circuits.Circuit Circuits.Boolean.signature n 1)
    (w : List Bool) (hL : w.length = L) (b : Bool)
    (hcor : (circuits w.length).eval Circuits.Boolean.interpretation (fun i => w[i]) 0 = b) :
    Circuits.Boolean.evalOutput w (circuits L).code.1 ((circuits L).code.2.getD 0 0) = b := by
  subst hL
  rw [← hcor, Circuits.Circuit.eval_eq_evalOutput]
  have hof : (List.ofFn fun i : Fin w.length => w[i]) = w :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hof]
  simp [Circuits.Circuit.code]

/-- Layout and gate-list parameters for the `PP ⊆ PostBQP` circuit family. -/
private structure PPParams where
  m : ℕ → ℕ
  codeAt : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ

namespace PPParams

private def r (P : PPParams) (n : ℕ) : ℕ := 4 * (P.m n + 1)
private def R (P : PPParams) (n : ℕ) : ℕ := 4 * P.r n
private def K (P : PPParams) (n : ℕ) : ℕ := (P.m n + 1) * P.R n
private def L_in (P : PPParams) (n : ℕ) : ℕ := 2 * n + 1 + P.m n
private def W_b (P : PPParams) (n : ℕ) : ℕ :=
  P.L_in n + (P.codeAt n).1.length + 2 + 2 * P.m n
private def base (n : ℕ) : ℕ := n + 2
private def blockOff (P : PPParams) (n t : ℕ) : ℕ := base n + t * P.W_b n
private def blockB (P : PPParams) (n t : ℕ) : ℕ :=
  P.blockOff n t + (P.L_in n + (P.codeAt n).1.length + 1)
private def postSrc (P : PPParams) (n idx : ℕ) : ℕ :=
  let t := idx / (3 * P.m n)
  let j := idx % (3 * P.m n)
  if j < P.m n then P.blockOff n t + (2 * n + 1) + j
  else P.blockOff n t + (P.L_in n + (P.codeAt n).1.length + 2) + (j - P.m n)
private def numPost (P : PPParams) (n : ℕ) : ℕ := P.K n * (3 * P.m n)
private def postBase (P : PPParams) (n : ℕ) : ℕ := base n + P.K n * P.W_b n
private def postOut (P : PPParams) (n : ℕ) : ℕ := Counter.level (P.postBase n) 1 (P.numPost n) 0
private def countBase (P : PPParams) (n : ℕ) : ℕ := P.postBase n + 1 + (P.numPost n + 1) * 1
private def C_s (P : PPParams) (n : ℕ) : ℕ := 1 + (P.R n + 1) * (3 * P.r n)
private def cntOff (P : PPParams) (n k : ℕ) : ℕ := P.countBase n + k * P.C_s n
private def cntOut (P : PPParams) (n k : ℕ) : ℕ :=
  Counter.level (P.cntOff n k) (3 * P.r n) (P.R n) (3 * P.r n - 1)
private def orBase (P : PPParams) (n : ℕ) : ℕ := P.countBase n + (P.m n + 1) * P.C_s n
private def orOut (P : PPParams) (n : ℕ) : ℕ := Counter.level (P.orBase n) 1 (P.m n + 1) 0
private def totalW (P : PPParams) (n : ℕ) : ℕ := P.orBase n + 1 + (P.m n + 2) * 1

private def flipB (P : PPParams) (n : ℕ) : List GateCode :=
  (List.range (P.K n)).map fun t => (false, P.blockB n t, [])
private def parBlocks (P : PPParams) (n : ℕ) : List GateCode :=
  (List.range (P.K n)).flatMap fun t =>
    (ppBlockCodes n (P.m n) (t / P.R n) (P.codeAt n)).map (GateCode.shift (P.blockOff n t))
private def postCounter (P : PPParams) (n : ℕ) : List GateCode :=
  Counter.codes (P.postBase n) 1 (P.postSrc n) (P.numPost n) ++ [(false, P.postOut n, [])]
private def kCounters (P : PPParams) (n : ℕ) : List GateCode :=
  (List.range (P.m n + 1)).flatMap fun k =>
    Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j)) (P.R n)
private def orCounter (P : PPParams) (n : ℕ) : List GateCode :=
  Counter.codes (P.orBase n) 1 (P.cntOut n) (P.m n + 1)
private def finalSwaps (P : PPParams) (n : ℕ) : List GateCode :=
  GateCode.swapWireCodes 0 (P.orOut n) ++ GateCode.swapWireCodes 1 (P.postOut n)
private def postCirc (P : PPParams) (n : ℕ) : List GateCode :=
  P.flipB n ++ P.postCounter n ++ P.kCounters n ++ P.orCounter n ++ P.finalSwaps n
private def allGates (P : PPParams) (n : ℕ) : List GateCode :=
  copyFrameBlocksCodes n (base n) (P.W_b n) (P.K n) ++ P.parBlocks n ++ P.postCirc n

private theorem blockB_inj (P : PPParams) (n t₁ t₂ : ℕ)
    (h : P.blockB n t₁ = P.blockB n t₂) : t₁ = t₂ := by
  have hWb0 : 0 < P.W_b n := by dsimp only [W_b, L_in]; omega
  dsimp only [blockB, blockOff] at h
  have hmul : t₁ * P.W_b n = t₂ * P.W_b n := by omega
  exact Nat.eq_of_mul_eq_mul_right hWb0 hmul

private theorem blockB_lt_postBase (P : PPParams) (n t : ℕ) (ht : t < P.K n) :
    P.blockB n t < P.postBase n := by
  have h1 : (t + 1) * P.W_b n ≤ P.K n * P.W_b n := Nat.mul_le_mul_right (P.W_b n) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  dsimp only [blockB, blockOff, postBase, W_b] at h1 ⊢
  omega

private theorem postSrc_lt_postBase (P : PPParams) (n idx : ℕ) (hm : 0 < P.m n)
    (hidx : idx < P.numPost n) : P.postSrc n idx < P.postBase n := by
  have hmpos : 0 < 3 * P.m n := by omega
  have ht : idx / (3 * P.m n) < P.K n :=
    Nat.div_lt_of_lt_mul (by simpa [numPost, mul_comm] using hidx)
  have hj : idx % (3 * P.m n) < 3 * P.m n := Nat.mod_lt idx hmpos
  have h1 : (idx / (3 * P.m n) + 1) * P.W_b n ≤ P.K n * P.W_b n :=
    Nat.mul_le_mul_right (P.W_b n) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  dsimp only [postSrc, blockOff, postBase, W_b, L_in] at h1 ⊢
  split_ifs <;> omega

private theorem postSrc_ne_blockB (P : PPParams) (n idx t : ℕ) (hm : 0 < P.m n) :
    P.postSrc n idx ≠ P.blockB n t := by
  intro h
  have hmpos : 0 < 3 * P.m n := by omega
  have hj : idx % (3 * P.m n) < 3 * P.m n := Nat.mod_lt idx hmpos
  set Wb := P.W_b n
  dsimp only [postSrc, blockB, blockOff, L_in] at h hj ⊢
  split_ifs at h with hj'
  · have hmod := congrArg (fun z => (z - base n) % Wb) h
    have h1 : (base n + idx / (3 * P.m n) * Wb + (2 * n + 1) + idx % (3 * P.m n) - base n) % Wb =
        (2 * n + 1) + idx % (3 * P.m n) := by
      rw [show base n + idx / (3 * P.m n) * Wb + (2 * n + 1) + idx % (3 * P.m n) - base n =
        ((2 * n + 1) + idx % (3 * P.m n)) + idx / (3 * P.m n) * Wb by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b, L_in]; omega)]
    have h2 : (base n + t * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) - base n) % Wb =
        2 * n + 1 + P.m n + (P.codeAt n).1.length + 1 := by
      rw [show base n + t * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) - base n =
        (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) + t * Wb by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b, L_in]; omega)]
    rw [h1, h2] at hmod; omega
  · have hmod := congrArg (fun z => (z - base n) % Wb) h
    have h1 : (base n + idx / (3 * P.m n) * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 2) +
        (idx % (3 * P.m n) - P.m n) - base n) % Wb =
        (2 * n + 1 + P.m n + (P.codeAt n).1.length + 2) + (idx % (3 * P.m n) - P.m n) := by
      rw [show base n + idx / (3 * P.m n) * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 2) +
        (idx % (3 * P.m n) - P.m n) - base n =
        ((2 * n + 1 + P.m n + (P.codeAt n).1.length + 2) + (idx % (3 * P.m n) - P.m n)) +
          idx / (3 * P.m n) * Wb by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b, L_in]; omega)]
    have h2 : (base n + t * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) - base n) % Wb =
        2 * n + 1 + P.m n + (P.codeAt n).1.length + 1 := by
      rw [show base n + t * Wb + (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) - base n =
        (2 * n + 1 + P.m n + (P.codeAt n).1.length + 1) + t * Wb by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b, L_in]; omega)]
    rw [h1, h2] at hmod; omega

private theorem isClassical_postCirc (P : PPParams) (n : ℕ) (hm : 0 < P.m n) :
    GateCode.IsClassical (P.totalW n) (P.postCirc n) := by
  have hpostOut_lt : P.postOut n < P.countBase n := by
    dsimp only [postOut, Counter.level, countBase]; omega
  have hcountBase_le : P.countBase n ≤ P.orBase n := by dsimp only [orBase]; omega
  have horBase_le : P.orBase n + 1 + (P.m n + 2) * 1 ≤ P.totalW n := le_rfl
  have hpostBase_lt : P.postBase n + 1 + (P.numPost n + 1) * 1 ≤ P.totalW n := by
    dsimp only [totalW, orBase, countBase]; omega
  have hflip : GateCode.IsClassical (P.totalW n) (P.flipB n) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have ht := List.mem_range.mp ht
    have := P.blockB_lt_postBase n t ht
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  have hpostC : GateCode.IsClassical (P.totalW n) (P.postCounter n) := by
    refine GateCode.IsClassical.append.mpr
      ⟨Counter.isClassical_codes (fun idx hidx => P.postSrc_lt_postBase n idx hm hidx)
        hpostBase_lt, ?_⟩
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  have hkC : GateCode.IsClassical (P.totalW n) (P.kCounters n) := by
    refine GateCode.IsClassical.flatMap fun k hk => ?_
    have hk := List.mem_range.mp hk
    have hkc : (k + 1) * P.C_s n ≤ (P.m n + 1) * P.C_s n :=
      Nat.mul_le_mul_right (P.C_s n) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hkc
    refine Counter.isClassical_codes (fun j hj => ?_) (by
      dsimp only [cntOff, C_s, orBase, totalW] at hkc ⊢; omega)
    have hlt : k * P.R n + j < P.K n := by
      have h1 : (k + 1) * P.R n ≤ (P.m n + 1) * P.R n := Nat.mul_le_mul_right (P.R n) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [K]; omega
    have := P.blockB_lt_postBase n _ hlt
    dsimp only [cntOff, countBase]; omega
  have horC : GateCode.IsClassical (P.totalW n) (P.orCounter n) := by
    refine Counter.isClassical_codes (fun k hk => ?_) horBase_le
    have hkc : (k + 1) * P.C_s n ≤ (P.m n + 1) * P.C_s n :=
      Nat.mul_le_mul_right (P.C_s n) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hkc
    dsimp only [cntOut, Counter.level, cntOff, C_s, orBase] at hkc ⊢
    have hrpos : 1 ≤ 3 * P.r n := by dsimp only [r]; omega
    have hmul : P.R n * (3 * P.r n) + (3 * P.r n - 1) < (P.R n + 1) * (3 * P.r n) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hsw : GateCode.IsClassical (P.totalW n) (P.finalSwaps n) := by
    have hor_pos : 0 < P.orOut n := by
      dsimp only [orOut, Counter.level, orBase, countBase, postBase, base]; omega
    have hor_lt : P.orOut n < P.totalW n := by
      dsimp only [orOut, Counter.level, totalW]; omega
    have hpost_gt1 : 1 < P.postOut n := by
      dsimp only [postOut, Counter.level, postBase, base]; omega
    exact GateCode.IsClassical.append.mpr
      ⟨GateCode.isClassical_swapWireCodes (by omega) (by omega) hor_lt,
       GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)⟩
  exact GateCode.IsClassical.append.mpr
    ⟨GateCode.IsClassical.append.mpr
      ⟨GateCode.IsClassical.append.mpr
        ⟨GateCode.IsClassical.append.mpr ⟨hflip, hpostC⟩, hkC⟩, horC⟩, hsw⟩

private def toUniformCircuitFamily (P : PPParams)
    (hm_pos : ∀ n, 0 < P.m n)
    (hm_pt : ComputableInPolyTime P.m encUnary encUnary)
    (hcode_pt : ComputableInPolyTime P.codeAt encUnary Circuits.Boolean.encCode) :
    UniformCircuitFamily := by
  have hr_pt : ComputableInPolyTime P.r encUnary encUnary := by unfold r; fun_prop
  have hR_pt : ComputableInPolyTime P.R encUnary encUnary := by unfold R; fun_prop
  have hK_pt : ComputableInPolyTime P.K encUnary encUnary := by unfold K; fun_prop
  have hLin_pt : ComputableInPolyTime P.L_in encUnary encUnary := by unfold L_in; fun_prop
  have hWb_pt : ComputableInPolyTime P.W_b encUnary encUnary := by unfold W_b; fun_prop
  have hbase_pt : ComputableInPolyTime base encUnary encUnary := by unfold base; fun_prop
  have hnumPost_pt : ComputableInPolyTime P.numPost encUnary encUnary := by unfold numPost; fun_prop
  have hpostBase_pt : ComputableInPolyTime P.postBase encUnary encUnary := by
    unfold postBase; fun_prop
  have hpostOut_pt : ComputableInPolyTime P.postOut encUnary encUnary := by
    unfold postOut Counter.level; fun_prop
  have hcountBase_pt : ComputableInPolyTime P.countBase encUnary encUnary := by
    unfold countBase; fun_prop
  have hCs_pt : ComputableInPolyTime P.C_s encUnary encUnary := by unfold C_s; fun_prop
  have horBase_pt : ComputableInPolyTime P.orBase encUnary encUnary := by unfold orBase; fun_prop
  have horOut_pt : ComputableInPolyTime P.orOut encUnary encUnary := by
    unfold orOut Counter.level; fun_prop
  have htotalW_pt : ComputableInPolyTime P.totalW encUnary encUnary := by unfold totalW; fun_prop
  have hcopy_pt : ComputableInPolyTime
      (fun n => copyFrameBlocksCodes n (base n) (P.W_b n) (P.K n)) encUnary (encList encGateCode) :=
    computableInPolyTime_copyFrameBlocksCodes (by fun_prop) hbase_pt hWb_pt hK_pt
  have hpar_pt : ComputableInPolyTime P.parBlocks encUnary (encList encGateCode) := by
    have hpp : ComputableInPolyTime
        (fun q : ℕ × ℕ => ppBlockCodes q.1 (P.m q.1) (q.2 / P.R q.1) (P.codeAt q.1))
        (encPair encUnary encUnary) (encList encGateCode) :=
      computableInPolyTime_ppBlockCodes (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hshift : ∀ o : ℕ, GateCode.shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) :=
      fun _ => rfl
    unfold parBlocks
    simp only [hshift, blockOff]
    fun_prop
  have hflipB_pt : ComputableInPolyTime P.flipB encUnary (encList encGateCode) := by
    unfold flipB blockB blockOff; fun_prop
  have hpostSrc_pt : ComputableInPolyTime (fun q : ℕ × ℕ => P.postSrc q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
    unfold postSrc blockOff; fun_prop
  have hpostC_pt : ComputableInPolyTime P.postCounter encUnary (encList encGateCode) := by
    have hc := computableInPolyTime_counterCodes hpostBase_pt (ComputableInPolyTime.const 1)
      hnumPost_pt hpostSrc_pt
    unfold postCounter; fun_prop
  have hkC_pt : ComputableInPolyTime P.kCounters encUnary (encList encGateCode) := by
    have hinner := computableInPolyTime_counterCodes (eγ := encPair encUnary encUnary)
      (bs := fun q : ℕ × ℕ => P.cntOff q.1 q.2)
      (T := fun q => 3 * P.r q.1) (k := fun q => P.R q.1)
      (src := fun q j => P.blockB q.1 (q.2 * P.R q.1 + j))
      (by unfold cntOff; fun_prop) (by fun_prop) (by fun_prop)
      (by unfold blockB blockOff; fun_prop)
    unfold kCounters; fun_prop
  have horC_pt : ComputableInPolyTime P.orCounter encUnary (encList encGateCode) :=
    computableInPolyTime_counterCodes horBase_pt (ComputableInPolyTime.const 1) (by fun_prop)
      (by unfold cntOut cntOff Counter.level; fun_prop)
  have hswaps_pt : ComputableInPolyTime P.finalSwaps encUnary (encList encGateCode) := by
    unfold finalSwaps GateCode.swapWireCodes; fun_prop
  have hpostCirc_pt : ComputableInPolyTime P.postCirc encUnary (encList encGateCode) := by
    unfold postCirc; fun_prop
  have hallGates_pt : ComputableInPolyTime P.allGates encUnary (encList encGateCode) := by
    unfold allGates; fun_prop
  exact
    { width := P.totalW
      gates := P.allGates
      computableInPolyTime_width := htotalW_pt
      computableInPolyTime_gates := hallGates_pt
      le_width := fun n => by dsimp only [totalW, orBase, countBase, postBase, base]; omega
      width_pos := fun n => by dsimp only [totalW, orBase, countBase, postBase, base]; omega
      wellFormed := fun n g hg => by
        have hWb_ge : 2 * n + 1 ≤ P.W_b n := by dsimp only [W_b, L_in]; omega
        have hpost_le : base n + P.K n * P.W_b n ≤ P.totalW n := by
          dsimp only [totalW, orBase, countBase, postBase]; omega
        have hcopy_cl := isClassical_copyFrameBlocksCodes (N := P.totalW n) (n := n)
          (base := base n) (W_b := P.W_b n) (K := P.K n) (by dsimp only [base]; omega)
          hWb_ge hpost_le
        unfold allGates at hg
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (hcopy_cl g hg).2
          · obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
            obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
            have ht := List.mem_range.mp ht
            have h1 : (t + 1) * P.W_b n ≤ P.K n * P.W_b n :=
              Nat.mul_le_mul_right (P.W_b n) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hk_le : t / P.R n ≤ P.m n := by
              have hlt : t / P.R n < P.m n + 1 :=
                Nat.div_lt_of_lt_mul (by simpa [K, mul_comm] using ht)
              omega
            exact (wellFormed_ppBlockCodes hk_le (P.codeAt n) g' hg').shift (by
              have hWb_def : P.W_b n = 2 * n + 1 + P.m n + (P.codeAt n).1.length + 2 + 2 * P.m n :=
                rfl
              dsimp only [blockOff]; omega)
        · exact (P.isClassical_postCirc n (hm_pos n) g hg).2 }

private theorem eval_postCirc (P : PPParams) (n : ℕ) (hm : 0 < P.m n)
    (Y : Fin (P.totalW n) → Bool)
    (hYhigh : ∀ p, P.postBase n ≤ p → readBit Y p = false) :
    readBit (GateCode.classicalRun (P.postCirc n) Y) 1 =
      decide (∀ idx < P.numPost n, readBit Y (P.postSrc n idx) = false) ∧
    readBit (GateCode.classicalRun (P.postCirc n) Y) 0 =
      decide (∃ k < P.m n + 1, 3 * P.r n ≤
        ((Finset.range (P.R n)).filter
          fun j => readBit Y (P.blockB n (k * P.R n + j)) = false).card) := by
  let N := P.totalW n
  let m_n := P.m n
  let r_n := P.r n
  let R_n := P.R n
  let K_n := P.K n
  let Wb := P.W_b n
  have hWb_ge : 2 * n + 1 ≤ Wb := by dsimp only [Wb, W_b, L_in]; omega
  let Y1 := GateCode.classicalRun (P.flipB n) Y
  have hY1_B (t : ℕ) (ht : t < K_n) : readBit Y1 (P.blockB n t) = !readBit Y (P.blockB n t) := by
    have hnd : ((P.flipB n).map GateCode.target).Nodup := by
      simp only [flipB, List.map_map, Function.comp_def, GateCode.target_mk]
      refine List.nodup_range.map fun t₁ t₂ h => ?_
      dsimp only [blockB, blockOff] at h
      have hWb0 : 0 < P.W_b n := by dsimp only [Wb] at hWb_ge; omega
      exact Nat.eq_of_mul_eq_mul_right hWb0 (by omega)
    have hmem := GateCode.readBit_classicalRun_of_mem
      (fun g hg => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hg
        have := P.blockB_lt_postBase n t' (List.mem_range.mp ht')
        dsimp only [GateCode.target_mk, N, totalW, orBase, countBase]; omega)
      hnd (fun _ _ g' hg' => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp)
      Y (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    simpa using hmem
  have hY1_other (p : ℕ) (hp : ∀ t < K_n, p ≠ P.blockB n t) : readBit Y1 p = readBit Y p := by
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    exact (hp t (List.mem_range.mp ht)).symm
  have hY1_src (idx : ℕ) : readBit Y1 (P.postSrc n idx) = readBit Y (P.postSrc n idx) :=
    hY1_other _ fun t _ => P.postSrc_ne_blockB n idx t hm
  have hY1_high (p : ℕ) (hp : P.postBase n ≤ p) : readBit Y1 p = false := by
    rw [hY1_other p (fun t ht h => by have := P.blockB_lt_postBase n t ht; omega), hYhigh p hp]
  let Y2 := GateCode.classicalRun (P.postCounter n) Y1
  have hY2_cnt := Counter.readBit_classicalRun_codes (N := N) (T := 1)
    (fun idx hidx => P.postSrc_lt_postBase n idx hm hidx)
    (by dsimp only [N, totalW, orBase, countBase]; omega) Y1 hY1_high
  have hpostOut_lt : P.postOut n < P.countBase n := by
    dsimp only [postOut, Counter.level, countBase]; omega
  have hY2_low (p : ℕ) (hp : p < P.postBase n) : readBit Y2 p = readBit Y1 p := by
    rw [show Y2 = GateCode.classicalRun [(false, P.postOut n, [])]
      (GateCode.classicalRun (Counter.codes (P.postBase n) 1 (P.postSrc n) (P.numPost n)) Y1) by
        simp [Y2, postCounter, GateCode.classicalRun_append]]
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => by
      rw [List.mem_singleton.mp hg]
      dsimp only [GateCode.target_mk, postOut, Counter.level]; omega)]
    exact hY2_cnt.1 p hp
  have hY2_postOut : readBit Y2 (P.postOut n) =
      decide (∀ idx < P.numPost n, readBit Y (P.postSrc n idx) = false) := by
    rw [show Y2 = GateCode.classicalRun [(false, P.postOut n, [])]
      (GateCode.classicalRun (Counter.codes (P.postBase n) 1 (P.postSrc n) (P.numPost n)) Y1) by
        simp [Y2, postCounter, GateCode.classicalRun_append]]
    simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
      List.all_nil, Bool.and_true, true_and]
    rw [decide_eq_true (show P.postOut n < N by dsimp only [N, totalW, orBase]; omega),
      show P.postOut n = Counter.level (P.postBase n) 1 (P.numPost n) 0 from rfl,
      hY2_cnt.2 0 Nat.zero_lt_one]
    have hcount_iff : 0 < Counter.count Y1 (P.postSrc n) (P.numPost n) ↔
        ¬∀ idx < P.numPost n, readBit Y (P.postSrc n idx) = false := by
      simp only [Counter.count, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
        Finset.mem_range, not_forall, Bool.not_eq_false]
      constructor
      · rintro ⟨idx, hlt, h1⟩
        exact ⟨idx, hlt, by rwa [← hY1_src idx]⟩
      · rintro ⟨idx, hlt, h1⟩
        exact ⟨idx, hlt, by rwa [hY1_src idx]⟩
    by_cases h : ∀ idx < P.numPost n, readBit Y (P.postSrc n idx) = false
    · have h0 : ¬(0 < Counter.count Y1 (P.postSrc n) (P.numPost n)) :=
        mt hcount_iff.mp (not_not.mpr h)
      rw [decide_eq_false h0, decide_eq_true h]; rfl
    · have h1 : 0 < Counter.count Y1 (P.postSrc n) (P.numPost n) := hcount_iff.mpr h
      rw [decide_eq_true h1, decide_eq_false h]; rfl
  have hY2_high (p : ℕ) (hp : P.countBase n ≤ p) : readBit Y2 p = false := by
    rw [show Y2 = GateCode.classicalRun (P.postCounter n) Y1 from rfl,
      GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_), hY1_high p (by
        dsimp only [countBase] at hp; omega)]
    simp only [postCounter, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · simp only [Counter.codes, List.mem_cons, List.mem_flatMap, List.mem_range,
        Counter.stage, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | ⟨s, hs, i, hi, rfl | rfl | rfl⟩ <;>
        dsimp only [GateCode.target_mk, Counter.level, countBase] at hp ⊢ <;> omega
    · dsimp only [GateCode.target_mk]; omega
  let Y3 := GateCode.classicalRun (P.kCounters n) Y2
  have hY3_ind : ∀ l ≤ P.m n + 1,
      (∀ p < P.countBase n, readBit (GateCode.classicalRun ((List.range l).flatMap fun k =>
        Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j)) (P.R n)) Y2)
          p = readBit Y2 p) ∧
      (∀ k < l, readBit (GateCode.classicalRun ((List.range l).flatMap fun k =>
        Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j)) (P.R n)) Y2)
          (P.cntOut n k) =
        decide (3 * P.r n ≤ ((Finset.range (P.R n)).filter fun j =>
          readBit Y (P.blockB n (k * P.R n + j)) = false).card)) ∧
      (∀ p, P.countBase n + l * P.C_s n ≤ p →
        readBit (GateCode.classicalRun ((List.range l).flatMap fun k =>
          Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j)) (P.R n))
            Y2) p = false) := by
    intro l hl
    induction l with
    | zero =>
      rw [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil]
      refine ⟨fun _ _ => rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim, fun p hp => ?_⟩
      exact hY2_high p (by omega)
    | succ l ih =>
      obtain ⟨ih_low, ih_k, ih_high⟩ := ih (by omega)
      set Zl := GateCode.classicalRun ((List.range l).flatMap fun k =>
        Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j)) (P.R n)) Y2
      have hstep : ((List.range (l + 1)).flatMap fun k =>
          Counter.codes (P.cntOff n k) (3 * P.r n)
            (fun j => P.blockB n (k * P.R n + j)) (P.R n)) =
          ((List.range l).flatMap fun k =>
            Counter.codes (P.cntOff n k) (3 * P.r n) (fun j => P.blockB n (k * P.R n + j))
              (P.R n)) ++
          Counter.codes (P.cntOff n l) (3 * P.r n) (fun j => P.blockB n (l * P.R n +
            j)) (P.R n) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hstep, GateCode.classicalRun_append]
      have hl_bound : (l + 1) * P.C_s n ≤ (P.m n + 1) * P.C_s n :=
        Nat.mul_le_mul_right (P.C_s n) hl
      rw [Nat.add_mul, Nat.one_mul] at hl_bound
      have hsrc_lt : ∀ j < P.R n, P.blockB n (l * P.R n + j) < P.cntOff n l := by
        intro j hj
        have hlt : l * P.R n + j < K_n := by
          have h1 : (l + 1) * P.R n ≤ (P.m n + 1) * P.R n := Nat.mul_le_mul_right (P.R n) hl
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [K_n, K]; omega
        have := P.blockB_lt_postBase n _ hlt
        dsimp only [cntOff, countBase]; omega
      have hcnt := Counter.readBit_classicalRun_codes (N := N) (T := 3 * P.r n) hsrc_lt
        (by dsimp only [cntOff, C_s, N, totalW, orBase] at hl_bound ⊢; omega) Zl ih_high
      refine ⟨fun p hp => (hcnt.1 p (by dsimp only [cntOff]; omega)).trans (ih_low p hp),
        fun k hk => ?_, fun p hp => ?_⟩
      · by_cases hkl : k < l
        · have hlt_off : P.cntOut n k < P.cntOff n l := by
            have h1 : (k + 1) * P.C_s n ≤ l * P.C_s n := Nat.mul_le_mul_right (P.C_s n) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hrpos : 1 ≤ 3 * P.r n := by dsimp only [r]; omega
            have hmul : P.R n * (3 * P.r n) + (3 * P.r n - 1) < (P.R n + 1) * (3 * P.r n) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            dsimp only [cntOut, Counter.level, cntOff, C_s] at h1 ⊢; omega
          exact (hcnt.1 _ hlt_off).trans (ih_k k hkl)
        · have rfl_k : k = l := by omega
          subst rfl_k
          have hrpos : 1 ≤ 3 * P.r n := by dsimp only [r]; omega
          rw [show P.cntOut n k = Counter.level (P.cntOff n k) (3 * P.r n) (P.R n) (3 * P.r n - 1)
                from rfl,
            hcnt.2 (3 * P.r n - 1) (by omega)]
          have hcnt_eq : Counter.count Zl (fun j => P.blockB n (k * P.R n + j)) (P.R n) =
              ((Finset.range (P.R n)).filter fun j =>
                readBit Y (P.blockB n (k * P.R n + j)) = false).card := by
            unfold Counter.count
            congr 1
            refine Finset.filter_congr fun j hj => ?_
            have hj := Finset.mem_range.mp hj
            have hlt : k * P.R n + j < K_n := by
              have h1 : (k + 1) * P.R n ≤ (P.m n + 1) * P.R n := Nat.mul_le_mul_right (P.R n) hl
              rw [Nat.add_mul, Nat.one_mul] at h1
              dsimp only [K_n, K]; omega
            have hblt := P.blockB_lt_postBase n _ hlt
            rw [ih_low _ (by dsimp only [countBase]; omega), hY2_low _ hblt, hY1_B _ hlt]
            simp
          rw [hcnt_eq]
          exact decide_eq_decide.mpr (by omega)
      · rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_),
          ih_high p (by rw [Nat.add_mul, Nat.one_mul] at hp; omega)]
        simp only [Counter.codes, List.mem_cons, List.mem_flatMap, List.mem_range,
          Counter.stage, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | ⟨s, hs, i, hi, rfl | rfl | rfl⟩
        · dsimp only [GateCode.target_mk, cntOff, C_s] at hp ⊢
          rw [Nat.add_mul, Nat.one_mul] at hp; omega
        all_goals
          dsimp only [GateCode.target_mk, Counter.level, cntOff, C_s] at hp ⊢
          rw [Nat.add_mul, Nat.one_mul] at hp
          have h1 : (s + 1) * (3 * P.r n) + i < (P.R n + 1) * (3 * P.r n) := by
            have h2 : (s + 2) * (3 * P.r n) ≤ (P.R n + 1) * (3 * P.r n) :=
              Nat.mul_le_mul_right (3 * P.r n) (by omega)
            rw [show s + 2 = s + 1 + 1 by omega, Nat.add_mul, Nat.one_mul] at h2
            omega
          omega
  obtain ⟨hY3_low, hY3_k, hY3_high⟩ := hY3_ind (P.m n + 1) le_rfl
  let Y4 := GateCode.classicalRun (P.orCounter n) Y3
  have hY4_cnt := Counter.readBit_classicalRun_codes (N := N) (base := P.orBase n) (T := 1)
    (src := P.cntOut n) (k := P.m n + 1)
    (fun k hk => by
      have hkc : (k + 1) * P.C_s n ≤ (P.m n + 1) * P.C_s n :=
        Nat.mul_le_mul_right (P.C_s n) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hkc
      have hrpos : 1 ≤ 3 * P.r n := by dsimp only [r]; omega
      have hmul : P.R n * (3 * P.r n) + (3 * P.r n - 1) < (P.R n + 1) * (3 * P.r n) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      dsimp only [cntOut, Counter.level, cntOff, C_s, orBase] at hkc ⊢; omega)
    (by dsimp only [N, totalW]; omega) Y3 hY3_high
  have hY4_postOut : readBit Y4 (P.postOut n) =
      decide (∀ idx < P.numPost n, readBit Y (P.postSrc n idx) = false) := by
    dsimp only [Y4, orCounter]
    rw [hY4_cnt.1 _ (by dsimp only [orBase, postOut, Counter.level, countBase]; omega)]
    dsimp only [Y3, kCounters]
    rw [hY3_low _ hpostOut_lt, hY2_postOut]
  have hY4_orOut : readBit Y4 (P.orOut n) =
      decide (∃ k < m_n + 1, 3 * r_n ≤
        ((Finset.range R_n).filter
          fun j => readBit Y (P.blockB n (k * R_n + j)) = false).card) := by
    dsimp only [Y4, orCounter]
    rw [show P.orOut n = Counter.level (P.orBase n) 1 (P.m n + 1) 0 from rfl,
      hY4_cnt.2 0 Nat.zero_lt_one]
    refine decide_eq_decide.mpr ?_
    simp only [Counter.count, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
      Finset.mem_range]
    exact exists_congr fun k => and_congr_right fun hk => by
      dsimp only [Y3, kCounters]; rw [hY3_k k hk]; simp; rfl
  have hor_gt1 : 1 < P.orOut n := by
    dsimp only [orOut, Counter.level, orBase, countBase, postBase, base]; omega
  have hpost_gt1 : 1 < P.postOut n := by
    dsimp only [postOut, Counter.level, postBase, base]; omega
  have hpost_ne_or : P.postOut n ≠ P.orOut n := by
    dsimp only [orOut, Counter.level, orBase]; omega
  have hpostOut_lt_N : P.postOut n < N := by
    dsimp only [N, totalW, orBase]; omega
  have horOut_lt_N : P.orOut n < N := by
    dsimp only [N, totalW, orOut, Counter.level]; omega
  have hpostCirc_eq : GateCode.classicalRun (P.postCirc n) Y =
      GateCode.classicalRun (GateCode.swapWireCodes 1 (P.postOut n))
        (GateCode.classicalRun (GateCode.swapWireCodes 0 (P.orOut n)) Y4) := by
    simp [postCirc, finalSwaps, Y1, Y2, Y3, Y4, GateCode.classicalRun_append]
  rw [hpostCirc_eq]
  constructor
  · rw [GateCode.readBit_classicalRun_swapWireCodes (by omega) (by omega) hpostOut_lt_N,
      GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) hpost_ne_or, hY4_postOut]
  · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne (by omega) (by omega),
      GateCode.readBit_classicalRun_swapWireCodes (by omega) (by omega) horOut_lt_N, hY4_orOut]

private theorem postselectedAcceptProb_eq (P : PPParams)
    (hm_pos : ∀ n, 0 < P.m n)
    (hm_pt : ComputableInPolyTime P.m encUnary encUnary)
    (hcode_pt : ComputableInPolyTime P.codeAt encUnary Circuits.Boolean.encCode)
    (x : List Bool) :
    let F := P.toUniformCircuitFamily hm_pos hm_pt hcode_pt
    let n := x.length
    let m_n := P.m n
    let r_n := P.r n
    let R_n := P.R n
    let s_val : ℕ := (univ.filter fun r : Fin m_n → Bool =>
      Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) (P.codeAt n).1
        ((P.codeAt n).2.getD 0 0) = true).card
    let Δ_real : ℝ := ((2 * (s_val : ℤ) - (2 ^ m_n : ℤ) : ℤ) : ℝ)
    let M_real : ℝ := (2 : ℝ) ^ m_n
    let amp : ℕ → Bool → ℝ := fun k c =>
      if c then ((2 : ℝ)⁻¹ ^ k - Δ_real / M_real) / 2
      else ((2 : ℝ)⁻¹ ^ k + Δ_real / M_real) / 2
    let Z_k : ℕ → ℝ := fun k => (amp k false) ^ 2 + (amp k true) ^ 2
    let pk : ℕ → ℝ := fun k => (amp k false) ^ 2 / Z_k k
    0 < F.onesProb [1] x ∧
    F.postselectedAcceptProb x =
      ∑ u : Fin (m_n + 1) → Fin R_n → Bool,
        if (∃ k, 3 * r_n ≤ (univ.filter fun j => u k j = false).card) then
          ∏ k : Fin (m_n + 1), ∏ j : Fin R_n, (if u k j then 1 - pk k.1 else pk k.1)
        else 0 := by
  intro F n m_n r_n R_n s_val Δ_real M_real amp Z_k pk
  let N := P.totalW n
  let K_n := P.K n
  let Wb := P.W_b n
  have hm_n : 0 < m_n := hm_pos n
  have hWb_ge : 2 * n + 1 ≤ Wb := by dsimp only [Wb, W_b, L_in]; omega
  have hpost_le : base n + K_n * Wb ≤ N := by
    dsimp only [N, totalW, orBase, countBase, postBase, K_n, Wb]; omega
  have hcopy_cl := isClassical_copyFrameBlocksCodes (N := N) (n := n) (base := base n)
    (W_b := Wb) (K := K_n) (by dsimp only [base]; omega) hWb_ge hpost_le
  have hpost_cl_n : GateCode.IsClassical N (P.postCirc n) := P.isClassical_postCirc n hm_n
  let X_prep := GateCode.classicalRun (copyFrameBlocksCodes n (base n) Wb K_n) (inputState N x)
  let ψ_par := Circuit.eval (Circuit.ofCodes N (P.parBlocks n)) (ket X_prep)
  have hones_eq (S : List ℕ) :
      F.onesProb S x =
        ∑ Y : Fin N → Bool,
          if GateCode.classicalRun (P.postCirc n) Y ∈ onesAt N S then
            ‖ψ_par.ofLp Y‖ ^ 2
          else 0 := by
    change measureProb (Circuit.eval (Circuit.ofCodes N (P.allGates n)) (ket (inputState N x)))
      (onesAt N S) = _
    rw [allGates, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_append, Circuit.eval_ofCodes_ket hcopy_cl,
      Circuit.measureProb_eval_ofCodes hpost_cl_n]
  let emb (t : Fin K_n) : Fin Wb ↪ Fin N :=
    blockEmb (P.blockOff n t.1) (by
      have h1 : (t.1 + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [blockOff, Wb] at h1 hpost_le ⊢; omega)
  let blockCirc (t : Fin K_n) : Circuit Wb :=
    Circuit.ofCodes Wb (ppBlockCodes n m_n (t.1 / R_n) (P.codeAt n))
  have hk_le_of_fin (t : Fin K_n) : t.1 / R_n ≤ m_n := by
    have hlt : t.1 / R_n < m_n + 1 := Nat.div_lt_of_lt_mul (by
      have ht := t.2
      dsimp only [K_n, K, m_n, R_n] at ht ⊢
      linarith [mul_comm (P.m n + 1) (P.R n)])
    omega
  have hpar_eq : Circuit.ofCodes N (P.parBlocks n) =
      (List.finRange K_n).flatMap fun t => Circuit.mapWires (emb t) (blockCirc t) := by
    have hfin_range : (List.finRange K_n).map Fin.val = List.range K_n :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hrange : P.parBlocks n = (List.finRange K_n).flatMap fun t =>
        (ppBlockCodes n m_n (t.1 / R_n) (P.codeAt n)).map (GateCode.shift (P.blockOff n t.1)) := by
      unfold parBlocks
      rw [← hfin_range, List.flatMap_map]
    rw [hrange, Circuit.ofCodes_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    exact Circuit.ofCodes_map_shift _ (wellFormed_ppBlockCodes (hk_le_of_fin t) (P.codeAt n))
  have hpair : ((List.finRange K_n).map emb).Pairwise fun e e' => ∀ i i', e i ≠ e' i' := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange K_n).pairwise_of_forall_ne fun t₁ _ t₂ _ hne i i' heq => ?_
    have hval : i.1 + (base n + t₁.1 * Wb) = i'.1 + (base n + t₂.1 * Wb) := congrArg Fin.val heq
    have ht_eq : t₁.1 = t₂.1 := by
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq' | hgt
      · have hle : (t₁.1 + 1) * Wb ≤ t₂.1 * Wb := Nat.mul_le_mul_right Wb hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        have := i.2; omega
      · exact heq'
      · have hle : (t₂.1 + 1) * Wb ≤ t₁.1 * Wb := Nat.mul_le_mul_right Wb hgt
        rw [Nat.add_mul, Nat.one_mul] at hle
        have := i'.2; omega
    exact hne (Fin.ext ht_eq)
  have hψ_par_apply (Y : Fin N → Bool) :
      ψ_par.ofLp Y =
        if ∀ j : Fin N, (∀ t : Fin K_n, ∀ i : Fin Wb, emb t i ≠ j) → Y j = X_prep j then
          ∏ t : Fin K_n, (Circuit.eval (blockCirc t) (ket (X_prep ∘ emb t))).ofLp (Y ∘ emb t)
        else 0 := by
    change (Circuit.eval (Circuit.ofCodes N (P.parBlocks n)) (ket X_prep)).ofLp Y = _
    rw [Circuit.eval_ket_apply, hpar_eq]
    have hL : ((List.finRange K_n).flatMap fun t => Circuit.mapWires (emb t) (blockCirc t)) =
        ((List.finRange K_n).map fun t => (emb t, blockCirc t)).flatMap
          fun p => Circuit.mapWires p.1 p.2 := by rw [List.flatMap_map]
    have hpair' : (((List.finRange K_n).map fun t => (emb t, blockCirc t)).map Prod.fst).Pairwise
        fun e e' => ∀ i i', e i ≠ e' i' := by
      rw [List.map_map]; exact hpair
    rw [hL, matrix_flatMap_mapWires_hetero _ hpair']
    have hiff : (∀ j : Fin N, (∀ p ∈ (List.finRange K_n).map fun t => (emb t, blockCirc t),
        ∀ i : Fin Wb, p.1 i ≠ j) → Y j = X_prep j) ↔
        ∀ j : Fin N, (∀ t : Fin K_n, ∀ i : Fin Wb, emb t i ≠ j) → Y j = X_prep j := by
      simp [List.mem_finRange]
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [List.map_map, ← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun t _ => (Circuit.eval_ket_apply _ _ _).symm
    · rfl
  have hX_prep_block (t : Fin K_n) : X_prep ∘ emb t = inputState Wb (frame x) := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X_prep,
      show (emb t i : ℕ) = i.1 + (base n + t.1 * Wb) from rfl,
      readBit_classicalRun_copyFrameBlocksCodes (by dsimp only [base]; omega) hWb_ge hpost_le rfl]
    by_cases hi : i.1 < 2 * n + 1
    · rw [ite_eq_left ⟨t.1, t.2, by omega, by omega⟩]
      have hmod : (i.1 + (base n + t.1 * Wb) - base n) % Wb = i.1 := by
        rw [show i.1 + (base n + t.1 * Wb) - base n = i.1 + t.1 * Wb by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      rw [hmod]; rfl
    · rw [ite_eq_right]
      · rw [readBit_inputState_of_le (by dsimp only [base]; omega)]
        exact (getD_of_len_le (frame x) false (by simp [length_frame]; omega)).symm
      · rintro ⟨t', ht', h1, h2⟩
        have ht_eq : t' = t.1 := by
          have h1' : t' * Wb ≤ i.1 + t.1 * Wb := by omega
          have h2' : i.1 + t.1 * Wb < (t' + 1) * Wb := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hWb0 : 0 < Wb := by omega
          have hd1 : t' ≤ (i.1 + t.1 * Wb) / Wb := (Nat.le_div_iff_mul_le hWb0).mpr h1'
          have hd2 : (i.1 + t.1 * Wb) / Wb < t' + 1 := Nat.div_lt_of_lt_mul (by linarith)
          rw [Nat.add_mul_div_right _ _ hWb0, Nat.div_eq_of_lt i.2, zero_add] at hd1 hd2
          omega
        subst ht_eq; omega
  have hX_prep_high (p : ℕ) (hp : P.postBase n ≤ p) : readBit X_prep p = false := by
    rw [readBit_classicalRun_copyFrameBlocksCodes (by dsimp only [base]; omega) hWb_ge hpost_le rfl,
      ite_eq_right]
    · exact readBit_inputState_of_le (by dsimp only [postBase, base] at hp; omega)
    · rintro ⟨t, ht, h1, h2⟩
      have h1' : (t + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1'
      dsimp only [postBase, K_n, Wb] at hp h1' h1 h2 ⊢; omega
  let Y_of (u : Fin K_n → Bool) : Fin N → Bool :=
    fun j =>
      if h : ∃ t : Fin K_n, j.1 = P.blockB n t.1 then u h.choose else X_prep j
  have hY_of_readBit_blockB (u : Fin K_n → Bool) (t : Fin K_n) :
      readBit (Y_of u) (P.blockB n t.1) = u t := by
    have hbt : P.blockB n t.1 < N := by
      have := P.blockB_lt_postBase n t.1 t.2
      dsimp only [N, totalW, orBase, countBase]; omega
    rw [readBit_of_lt _ hbt]
    dsimp only [Y_of]
    split_ifs with h
    · exact congrArg u (Fin.ext (P.blockB_inj n _ _ h.choose_spec).symm)
    · exact absurd ⟨t, rfl⟩ h
  have hY_of_inj : Function.Injective Y_of := by
    intro u₁ u₂ h
    funext t
    rw [← hY_of_readBit_blockB u₁ t, ← hY_of_readBit_blockB u₂ t, h]
  have hY_of_amp (u : Fin K_n → Bool) :
      ‖ψ_par.ofLp (Y_of u)‖ ^ 2 = ∏ t : Fin K_n, (amp (t.1 / R_n) (u t)) ^ 2 := by
    have hblockB_in (t : Fin K_n) :
        emb t ⟨P.L_in n + (P.codeAt n).1.length + 1, by dsimp only [Wb, W_b]; omega⟩ =
          ⟨P.blockB n t.1, by
            have := P.blockB_lt_postBase n t.1 t.2
            dsimp only [N, totalW, orBase, countBase]; omega⟩ := by
      apply Fin.ext
      simp only [emb, blockEmb_apply_val, blockB, blockOff]
      omega
    have hoff : ∀ j : Fin N, (∀ t : Fin K_n, ∀ i : Fin Wb, emb t i ≠ j) →
        Y_of u j = X_prep j := by
      intro j hj
      dsimp only [Y_of]
      have hnot : ¬∃ t : Fin K_n, j.1 = P.blockB n t.1 := by
        rintro ⟨t, htj⟩
        exact hj t ⟨P.L_in n + (P.codeAt n).1.length + 1, by dsimp only [Wb, W_b]; omega⟩
          (Fin.ext (by have := congrArg Fin.val (hblockB_in t); simpa [htj] using this))
      simp only [hnot, ↓reduceDIte]
    rw [hψ_par_apply, ite_eq_left hoff, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hX_prep_block t]
    have hY_block_eq (i : Fin Wb) (hi : i.1 ≠ P.L_in n + (P.codeAt n).1.length + 1) :
        (Y_of u ∘ emb t) i = inputState Wb (frame x) i := by
      rw [Function.comp_apply]
      dsimp only [Y_of]
      have hnot : ¬∃ t' : Fin K_n, (emb t i).1 = P.blockB n t'.1 := by
        rintro ⟨t', ht'⟩
        simp only [emb, blockEmb_apply_val, blockB, blockOff] at ht'
        have hmod := congrArg (fun z => (z - base n) % Wb) ht'
        rw [show i.1 + (base n + t.1 * Wb) - base n = i.1 + t.1 * Wb by omega,
          show base n + t'.1 * Wb + (P.L_in n + (P.codeAt n).1.length + 1) - base n =
            (P.L_in n + (P.codeAt n).1.length + 1) + t'.1 * Wb by omega,
          Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b]; omega)] at hmod
        exact hi hmod
      simp only [hnot, ↓reduceDIte]
      exact congrFun (hX_prep_block t) i
    have hY_block_b : (Y_of u ∘ emb t)
        ⟨P.L_in n + (P.codeAt n).1.length + 1, by dsimp only [Wb, W_b]; omega⟩ = u t := by
      rw [Function.comp_apply, hblockB_in t, ← readBit_fin (Y_of u)]
      exact hY_of_readBit_blockB u t
    have hYr : ∀ i : Fin m_n,
        (Y_of u ∘ emb t) ⟨2 * n + 1 + i.1, by dsimp only [Wb, W_b, L_in, m_n]; omega⟩ =
        false := fun i => by
      rw [hY_block_eq _ (by dsimp only [L_in, m_n]; omega),
        ← readBit_fin (inputState Wb (frame x)),
        readBit_inputState_of_le (by simp [length_frame, n])]
    have hYs : ∀ (j : ℕ) (hj : j < 2 * m_n),
        (Y_of u ∘ emb t) ⟨2 * n + 1 + m_n + (P.codeAt n).1.length + 2 + j,
          by dsimp only [Wb, W_b, L_in, m_n, n] at hj ⊢; omega⟩ = false := fun j hj => by
      rw [hY_block_eq _ (by dsimp only [L_in, m_n, n]; omega),
        ← readBit_fin (inputState Wb (frame x)),
        readBit_inputState_of_le (by simp [length_frame]; omega)]
    have hev := eval_ppBlockCodes_apply (hk_le_of_fin t) (P.codeAt n) x rfl (Y_of u ∘ emb t)
      hYr hYs
    change ‖(Circuit.eval
      (Circuit.ofCodes (2 * x.length + 1 + m_n + (P.codeAt n).1.length + 2 + 2 * m_n)
        (ppBlockCodes x.length m_n (t.1 / R_n) (P.codeAt n)))
      (ket (inputState _ (frame x)))).ofLp (Y_of u ∘ emb t)‖ ^ 2 = _
    rw [hev]
    have hnorm (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with h1 h2
    · have hu : u t = true := hY_block_b.symm.trans h2
      rw [hu, ← hnorm (amp (t.1 / R_n) true)]
      congr 2; simp [amp, Δ_real, M_real, s_val]
    · have hu : u t = false := Bool.eq_false_iff.mpr fun ht => h2 (hY_block_b.trans ht)
      rw [hu, ← hnorm (amp (t.1 / R_n) false)]
      congr 2; simp [amp, Δ_real, M_real, s_val]
    · exact absurd (fun q hq => hY_block_eq q hq) h1
  have hY_char (Y : Fin N → Bool) (hne : ψ_par.ofLp Y ≠ 0)
      (hpost : readBit (GateCode.classicalRun (P.postCirc n) Y) 1 = true) :
      ∃ u : Fin K_n → Bool, Y = Y_of u := by
    rw [hψ_par_apply] at hne
    have hoff : ∀ j : Fin N, (∀ t : Fin K_n, ∀ i : Fin Wb, emb t i ≠ j) → Y j = X_prep j := by
      by_contra h
      rw [ite_eq_right h] at hne; exact hne rfl
    have hYhigh : ∀ p, P.postBase n ≤ p → readBit Y p = false := by
      intro p hp
      by_cases hpN : p < N
      · rw [readBit_of_lt Y hpN, hoff ⟨p, hpN⟩ (fun t i h => by
          have hval := congrArg Fin.val h
          simp only [emb, blockEmb_apply_val, blockOff] at hval
          have h1 : (t.1 + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [postBase, K_n, Wb] at hp h1 hval ⊢; omega)]
        rw [← readBit_of_lt X_prep hpN]; exact hX_prep_high p hp
      · exact readBit_of_le _ (not_lt.mp hpN)
    have hpe := (P.eval_postCirc n hm_n Y hYhigh).1
    rw [hpost, eq_comm, decide_eq_true_eq] at hpe
    refine ⟨fun t =>
      (Y ∘ emb t) ⟨P.L_in n + (P.codeAt n).1.length + 1, by dsimp only [Wb, W_b]; omega⟩, ?_⟩
    funext j
    by_cases hmem : ∃ t : Fin K_n, ∃ i : Fin Wb, emb t i = j
    · obtain ⟨t, i, rfl⟩ := hmem
      have hYr : ∀ q : Fin m_n,
          (Y ∘ emb t) ⟨2 * n + 1 + q.1, by dsimp only [Wb, W_b, L_in, m_n]; omega⟩ =
          false := fun q => by
        have hidx : t.1 * (3 * m_n) + q.1 < P.numPost n := by
          have h1 : (t.1 + 1) * (3 * m_n) ≤ K_n * (3 * m_n) :=
            Nat.mul_le_mul_right (3 * m_n) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [numPost, K_n, m_n] at h1 ⊢; omega
        have h0 := hpe _ hidx
        have hdiv : (t.1 * (3 * m_n) + q.1) / (3 * m_n) = t.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (t.1 * (3 * m_n) + q.1) % (3 * m_n) = q.1 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [postSrc] at h0
        change readBit Y (if (t.1 * (3 * m_n) + q.1) % (3 * m_n) < m_n then
            P.blockOff n ((t.1 * (3 * m_n) + q.1) / (3 * m_n)) + (2 * n + 1) +
              (t.1 * (3 * m_n) + q.1) % (3 * m_n)
          else _) = false at h0
        rw [hdiv, hmod, ite_eq_left q.2] at h0
        have hlt : P.blockOff n t.1 + (2 * n + 1) + q.1 < N := by
          have h1 : (t.1 + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [blockOff, Wb, W_b, L_in, m_n, N, totalW, orBase, countBase, postBase, K_n]
            at h1 ⊢
          omega
        rw [readBit_of_lt Y hlt] at h0
        rw [Function.comp_apply]
        convert h0 using 2
        apply Fin.ext; simp only [emb, blockEmb_apply_val, blockOff]; omega
      have hYs : ∀ (q : ℕ) (hq : q < 2 * m_n),
          (Y ∘ emb t) ⟨2 * n + 1 + m_n + (P.codeAt n).1.length + 2 + q,
            by dsimp only [Wb, W_b, L_in, m_n, n] at hq ⊢; omega⟩ = false := fun q hq => by
        have hidx : t.1 * (3 * m_n) + (m_n + q) < P.numPost n := by
          have h1 : (t.1 + 1) * (3 * m_n) ≤ K_n * (3 * m_n) :=
            Nat.mul_le_mul_right (3 * m_n) (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [numPost, K_n, m_n] at h1 ⊢; omega
        have h0 := hpe _ hidx
        have hdiv : (t.1 * (3 * m_n) + (m_n + q)) / (3 * m_n) = t.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (t.1 * (3 * m_n) + (m_n + q)) % (3 * m_n) = m_n + q := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        dsimp only [postSrc] at h0
        change readBit Y (if (t.1 * (3 * m_n) + (m_n + q)) % (3 * m_n) < m_n then _
          else P.blockOff n ((t.1 * (3 * m_n) + (m_n + q)) / (3 * m_n)) +
            (P.L_in n + (P.codeAt n).1.length + 2) +
            ((t.1 * (3 * m_n) + (m_n + q)) % (3 * m_n) - m_n)) = false at h0
        rw [hdiv, hmod, ite_eq_right (by omega), Nat.add_sub_cancel_left] at h0
        have hlt : P.blockOff n t.1 + (P.L_in n + (P.codeAt n).1.length + 2) + q < N := by
          have h1 : (t.1 + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [blockOff, Wb, W_b, L_in, m_n, N, totalW, orBase, countBase, postBase, K_n]
            at h1 ⊢
          omega
        rw [readBit_of_lt Y hlt] at h0
        rw [Function.comp_apply]
        convert h0 using 2
        apply Fin.ext; simp only [emb, blockEmb_apply_val, blockOff, L_in, m_n]; omega
      have hne_t : (Circuit.eval (blockCirc t) (ket (X_prep ∘ emb t))).ofLp (Y ∘ emb t) ≠ 0 := by
        rw [ite_eq_left hoff] at hne
        exact fun h0 => hne (Finset.prod_eq_zero (mem_univ t) h0)
      rw [hX_prep_block t] at hne_t
      have hev := eval_ppBlockCodes_apply (hk_le_of_fin t) (P.codeAt n) x rfl (Y ∘ emb t) hYr hYs
      change (Circuit.eval
        (Circuit.ofCodes (2 * x.length + 1 + m_n + (P.codeAt n).1.length + 2 + 2 * m_n)
          (ppBlockCodes x.length m_n (t.1 / R_n) (P.codeAt n)))
        (ket (inputState _ (frame x)))).ofLp (Y ∘ emb t) ≠ 0 at hne_t
      rw [hev] at hne_t
      have hrest : ∀ q : Fin Wb, q.1 ≠ P.L_in n + (P.codeAt n).1.length + 1 →
          (Y ∘ emb t) q = inputState Wb (frame x) q := by
        split_ifs at hne_t with hc
        · exact fun q hq => hc q hq
        · exact fun q hq => hc q hq
        · exact (hne_t rfl).elim
      by_cases hi : i.1 = P.L_in n + (P.codeAt n).1.length + 1
      · dsimp only [Y_of]
        split_ifs with h
        · have hspec : P.blockB n t.1 = P.blockB n h.choose.1 := by
            rw [← h.choose_spec]; simp only [emb, blockEmb_apply_val, blockB, blockOff]; omega
          have hch : h.choose = t := Fin.ext (P.blockB_inj n _ _ hspec).symm
          rw [hch]
          exact congrArg (Y ∘ emb t) (Fin.ext hi)
        · exact absurd ⟨t, by simp only [emb, blockEmb_apply_val, blockB, blockOff]; omega⟩ h
      · have hnot : ¬∃ t' : Fin K_n, (emb t i).1 = P.blockB n t'.1 := by
          rintro ⟨t', ht'⟩
          simp only [emb, blockEmb_apply_val, blockB, blockOff] at ht'
          have hmod := congrArg (fun z => (z - base n) % Wb) ht'
          rw [show i.1 + (base n + t.1 * Wb) - base n = i.1 + t.1 * Wb by omega,
            show base n + t'.1 * Wb + (P.L_in n + (P.codeAt n).1.length + 1) - base n =
              (P.L_in n + (P.codeAt n).1.length + 1) + t'.1 * Wb by omega,
            Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt (by dsimp only [Wb, W_b]; omega)] at hmod
          exact hi hmod
        dsimp only [Y_of]
        simp only [hnot, ↓reduceDIte]
        exact (hrest i hi).trans (congrFun (hX_prep_block t) i).symm
    · push Not at hmem
      have hnot : ¬∃ t' : Fin K_n, j.1 = P.blockB n t'.1 := by
        rintro ⟨t', ht'⟩
        exact hmem t' ⟨P.L_in n + (P.codeAt n).1.length + 1, by dsimp only [Wb, W_b]; omega⟩
          (Fin.ext (by
            simp only [emb, blockEmb_apply_val, blockOff]
            dsimp only [blockB, blockOff] at ht'; omega))
      dsimp only [Y_of]
      simp only [hnot, ↓reduceDIte]
      exact hoff j hmem
  let goodPred (u : Fin K_n → Bool) : Prop :=
    ∃ k : Fin (m_n + 1), 3 * r_n ≤
      (univ.filter fun j : Fin R_n =>
        u ⟨k.1 * R_n + j.1, by
          have h1 : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [K_n, K, m_n, R_n] at h1 ⊢; omega⟩ = false).card
  have hY_of_post (u : Fin K_n → Bool) :
      GateCode.classicalRun (P.postCirc n) (Y_of u) ∈ onesAt N [1] ∧
      (GateCode.classicalRun (P.postCirc n) (Y_of u) ∈ onesAt N [0, 1] ↔ goodPred u) := by
    have hY_high : ∀ p, P.postBase n ≤ p → readBit (Y_of u) p = false := by
      intro p hp
      by_cases hpN : p < N
      · rw [readBit_of_lt (Y_of u) hpN]
        dsimp only [Y_of]
        have hnot : ¬∃ t : Fin K_n, p = P.blockB n t.1 := by
          rintro ⟨t, ht⟩
          have := P.blockB_lt_postBase n t.1 t.2; omega
        simp only [hnot, ↓reduceDIte]
        rw [← readBit_of_lt X_prep hpN]; exact hX_prep_high p hp
      · exact readBit_of_le _ (not_lt.mp hpN)
    obtain ⟨h1, h0⟩ := P.eval_postCirc n hm_n (Y_of u) hY_high
    have hall0 : ∀ idx < P.numPost n, readBit (Y_of u) (P.postSrc n idx) = false := by
      intro idx hidx
      have hmpos : 0 < 3 * m_n := by omega
      have ht : idx / (3 * m_n) < K_n :=
        Nat.div_lt_of_lt_mul (by simpa [numPost, K_n, m_n, mul_comm] using hidx)
      have hj : idx % (3 * m_n) < 3 * m_n := Nat.mod_lt idx hmpos
      have h1' : (idx / (3 * m_n) + 1) * Wb ≤ K_n * Wb := Nat.mul_le_mul_right Wb (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1'
      have hltN : P.postSrc n idx < N := by
        dsimp only [postSrc, blockOff, Wb, W_b, L_in, m_n, N, totalW, orBase, countBase, postBase,
          K_n] at h1' hj ⊢
        split_ifs <;> omega
      rw [readBit_of_lt (Y_of u) hltN]
      dsimp only [Y_of]
      have hnot : ¬∃ t' : Fin K_n, P.postSrc n idx = P.blockB n t'.1 := by
        rintro ⟨t', ht'⟩; exact P.postSrc_ne_blockB n idx t'.1 hm_n ht'
      simp only [hnot, ↓reduceDIte]
      rw [← readBit_of_lt X_prep hltN]
      let t : Fin K_n := ⟨idx / (3 * m_n), ht⟩
      have hloc : ∃ i : Fin Wb, (emb t i).1 = P.postSrc n idx ∧ 2 * n + 1 ≤ i.1 := by
        dsimp only [m_n] at hj
        dsimp only [postSrc, m_n]
        split_ifs with hj'
        · refine ⟨⟨2 * n + 1 + idx % (3 * P.m n), by dsimp only [Wb, W_b, L_in]; omega⟩, ?_,
            by dsimp; omega⟩
          simp only [emb, blockEmb_apply_val, blockOff, t, m_n, Wb]
          omega
        · refine ⟨⟨P.L_in n + (P.codeAt n).1.length + 2 + (idx % (3 * P.m n) - P.m n),
            by dsimp only [Wb, W_b, L_in]; omega⟩, ?_, by dsimp only [L_in]; omega⟩
          simp only [emb, blockEmb_apply_val, blockOff, t, m_n, Wb]
          omega
      obtain ⟨i, hi, hi2⟩ := hloc
      rw [← hi, readBit_fin X_prep, ← Function.comp_apply (f := X_prep) (g := emb t),
        hX_prep_block t, ← readBit_fin (inputState Wb (frame x)),
        readBit_inputState_of_le (by simp [length_frame]; omega)]
    have h1_true : readBit (GateCode.classicalRun (P.postCirc n) (Y_of u)) 1 = true := by
      rw [h1]; exact decide_eq_true hall0
    have hN1 : 1 < N := by dsimp only [N, totalW, orBase, countBase, postBase, base]; omega
    have hmem1 : GateCode.classicalRun (P.postCirc n) (Y_of u) ∈ onesAt N [1] := by
      rw [mem_onesAt_iff]; simp [hN1, h1_true]
    refine ⟨hmem1, ?_⟩
    rw [mem_onesAt_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      show 0 < N by omega, hN1, h1_true, true_and, and_true, h0, decide_eq_true_eq]
    have hcard_eq (k : Fin (m_n + 1)) :
        ((Finset.range R_n).filter fun j =>
          readBit (Y_of u) (P.blockB n (k.1 * R_n + j)) = false).card =
        (univ.filter fun j : Fin R_n =>
          u ⟨k.1 * R_n + j.1, by
            have h1' : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
            rw [Nat.add_mul, Nat.one_mul] at h1'
            dsimp only [K_n, K, m_n, R_n] at h1' ⊢; omega⟩ = false).card := by
      refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
        (fun j hj => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun j hj => ?_)
      · simp only [mem_filter, mem_range, mem_univ, true_and] at hj ⊢
        have hlt : k.1 * R_n + j < K_n := by
          have h1' : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
          rw [Nat.add_mul, Nat.one_mul] at h1'
          dsimp only [K_n, K, m_n, R_n] at h1' ⊢; omega
        exact (hY_of_readBit_blockB u ⟨k.1 * R_n + j, hlt⟩).symm.trans hj.2
      · simp only [mem_filter, mem_univ, true_and] at hj
        refine ⟨j.1, ?_, rfl⟩
        simp only [mem_filter, mem_range, j.2, true_and]
        have hlt : k.1 * R_n + j.1 < K_n := by
          have h1' : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
          rw [Nat.add_mul, Nat.one_mul] at h1'
          dsimp only [K_n, K, m_n, R_n] at h1' ⊢; omega
        exact (hY_of_readBit_blockB u ⟨k.1 * R_n + j.1, hlt⟩).trans hj
    exact ⟨fun ⟨k, hk, hc⟩ => ⟨⟨k, hk⟩, by rwa [← hcard_eq ⟨k, hk⟩]⟩,
      fun ⟨k, hc⟩ => ⟨k.1, k.2, by rwa [hcard_eq k]⟩⟩
  have hsum_on_image (Q : (Fin N → Bool) → Prop) [DecidablePred Q]
      (hQ_sub : ∀ Y, Q Y → ψ_par.ofLp Y ≠ 0 → ∃ u, Y = Y_of u) :
      (∑ Y : Fin N → Bool, if Q Y then ‖ψ_par.ofLp Y‖ ^ 2 else 0) =
        ∑ u : Fin K_n → Bool, if Q (Y_of u) then ‖ψ_par.ofLp (Y_of u)‖ ^ 2 else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Y_of))]
    · rw [Finset.sum_image (fun u₁ _ u₂ _ h => hY_of_inj h)]
    · intro Y _ hnot
      by_cases hQY : Q Y
      · by_cases hne : ψ_par.ofLp Y = 0
        · simp [hQY, hne]
        · obtain ⟨u, rfl⟩ := hQ_sub Y hQY hne
          exact (hnot (Finset.mem_image_of_mem Y_of (mem_univ u))).elim
      · simp [hQY]
  have hZ_eq : F.onesProb [1] x =
      ∑ u : Fin K_n → Bool, ∏ t : Fin K_n, (amp (t.1 / R_n) (u t)) ^ 2 := by
    rw [hones_eq [1], hsum_on_image _ (fun Y hY hne => hY_char Y hne (by
      rw [mem_onesAt_iff] at hY; exact (hY 1 (by simp)).2))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ite_eq_left (hY_of_post u).1, hY_of_amp u]
  have hNum_eq : F.onesProb [0, 1] x =
      ∑ u : Fin K_n → Bool,
        if goodPred u then ∏ t : Fin K_n, (amp (t.1 / R_n) (u t)) ^ 2 else 0 := by
    rw [hones_eq [0, 1], hsum_on_image _ (fun Y hY hne => hY_char Y hne (by
      rw [mem_onesAt_iff] at hY; exact (hY 1 (by simp)).2))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [if_congr (hY_of_post u).2 (hY_of_amp u) rfl]
  have hZk_pos (k : ℕ) : 0 < Z_k k := by
    have hsum : Z_k k = ((2 : ℝ)⁻¹ ^ k) ^ 2 / 2 + (Δ_real / M_real) ^ 2 / 2 := by
      simp only [Z_k, amp, Bool.false_eq_true, ↓reduceIte]; ring
    rw [hsum]
    have h1 : 0 < ((2 : ℝ)⁻¹ ^ k) ^ 2 / 2 := by positivity
    have h2 : 0 ≤ (Δ_real / M_real) ^ 2 / 2 := by positivity
    linarith
  have hZ_prod : F.onesProb [1] x = ∏ t : Fin K_n, Z_k (t.1 / R_n) := by
    rw [hZ_eq, sum_prod_bool_eq (fun t b => (amp (t.1 / R_n) b) ^ 2)]
  have hZ_pos : 0 < F.onesProb [1] x := by
    rw [hZ_prod]
    exact Finset.prod_pos fun t _ => hZk_pos _
  have hone_sub_pk (k : ℕ) : 1 - pk k = (amp k true) ^ 2 / Z_k k := by
    have hne := (hZk_pos k).ne'
    dsimp only [pk, Z_k] at hne ⊢
    field_simp
    ring
  have hRpos : 0 < R_n := by dsimp only [R_n, R, r]; omega
  let eKR : Fin K_n ≃ Fin (m_n + 1) × Fin R_n :=
    { toFun := fun t => (⟨t.1 / R_n, Nat.div_lt_of_lt_mul (by
          have ht := t.2; dsimp only [K_n, K, m_n, R_n] at ht ⊢; linarith [mul_comm (P.m n +
            1) (P.R n)])⟩,
        ⟨t.1 % R_n, Nat.mod_lt _ hRpos⟩)
      invFun := fun p => ⟨p.1.1 * R_n + p.2.1, by
        have h1 : (p.1.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n p.1.2
        rw [Nat.add_mul, Nat.one_mul] at h1
        dsimp only [K_n, K, m_n, R_n] at h1 ⊢; omega⟩
      left_inv := fun t => Fin.ext (by
        dsimp only; rw [mul_comm]; exact Nat.div_add_mod t.1 R_n)
      right_inv := fun ⟨k, j⟩ => Prod.ext
        (Fin.ext (by
          dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ hRpos, Nat.div_eq_of_lt j.2, zero_add]))
        (Fin.ext (by
          dsimp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2])) }
  have heKR_symm (k : Fin (m_n + 1)) (j : Fin R_n) :
      (eKR.symm (k, j)).1 = k.1 * R_n + j.1 := rfl
  have heKR_div (t : Fin K_n) : t.1 / R_n = (eKR t).1.1 := rfl
  refine ⟨hZ_pos, ?_⟩
  rw [UniformCircuitFamily.postselectedAcceptProb, hNum_eq, hZ_prod, Finset.sum_div]
  let eFun : (Fin K_n → Bool) ≃ (Fin (m_n + 1) → Fin R_n → Bool) :=
    (Equiv.arrowCongr eKR (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  refine Fintype.sum_equiv eFun _ _ fun u => ?_
  have hgood_iff : goodPred u ↔
      ∃ k, 3 * r_n ≤ (univ.filter fun j => eFun u k j = false).card := by
    refine exists_congr fun k => ?_
    have hfilt : (univ.filter fun j : Fin R_n =>
        u ⟨k.1 * R_n + j.1, by
          have h1 : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [K_n, K, m_n, R_n] at h1 ⊢; omega⟩ = false) =
        univ.filter fun j => eFun u k j = false := by
      ext j
      simp only [mem_filter, mem_univ, true_and, eFun, Equiv.trans_apply, Equiv.curry_apply]
      have hidx : (⟨k.1 * R_n + j.1, by
          have h1 : (k.1 + 1) * R_n ≤ (m_n + 1) * R_n := Nat.mul_le_mul_right R_n k.2
          rw [Nat.add_mul, Nat.one_mul] at h1
          dsimp only [K_n, K, m_n, R_n] at h1 ⊢; omega⟩ : Fin K_n) = eKR.symm (k, j) :=
        Fin.ext (heKR_symm k j).symm
      rw [hidx]
      rfl
    rw [hfilt]
  rw [ite_div, zero_div, if_congr hgood_iff ?_ rfl]
  rw [← Finset.prod_div_distrib]
  have hterm (t : Fin K_n) :
      (amp (t.1 / R_n) (u t)) ^ 2 / Z_k (t.1 / R_n) =
        if u t then 1 - pk (t.1 / R_n) else pk (t.1 / R_n) := by
    cases u t
    · simp [pk]
    · simp [hone_sub_pk]
  simp_rw [hterm, heKR_div]
  rw [Fintype.prod_equiv eKR _ (fun q : Fin (m_n + 1) × Fin R_n =>
    if eFun u q.1 q.2 then 1 - pk q.1.1 else pk q.1.1) (fun t => by simp [eFun])]
  exact Fintype.prod_prod_type _

end PPParams

/-- `PP ⊆ PostBQP`: every language in `PP` is decided by a
polynomial-time uniform family of postselected Hadamard–Toffoli quantum circuits. -/
theorem PP_subset_PostBQP (enc : α ↪ List Bool) : PP enc ⊆ PostBQP enc := by
  rintro A ⟨p, V, hV, hA⟩
  let V' := shiftedPPVerifier V
  have hV' : ComputableInPolyTime V' (encPair enc encBits) encBool :=
    computableInPolyTime_shiftedPPVerifier hV
  obtain ⟨circuits, hcode_poly, hcorrect⟩ := CircuitValue.exists_uniformCircuits hV'
  let P : PPParams :=
    { m := fun n => p.eval n + 3
      codeAt := fun n => (circuits (2 * n + 1 + (p.eval n + 3))).code }
  have hm_pos : ∀ n, 0 < P.m n := fun n => by dsimp only [P]; omega
  have hm_pt : ComputableInPolyTime P.m encUnary encUnary := by dsimp only [P]; fun_prop
  have hLin_pt : ComputableInPolyTime (fun n => 2 * n + 1 + (p.eval n + 3)) encUnary encUnary := by
    fun_prop
  have hcode_pt : ComputableInPolyTime P.codeAt encUnary Circuits.Boolean.encCode :=
    hcode_poly.comp hLin_pt
  let F := P.toUniformCircuitFamily hm_pos hm_pt hcode_pt
  refine mem_PostBQP.mpr ⟨F, fun a => ?_⟩
  set x := enc a
  set n := x.length
  set m_n := P.m n
  set r_n := P.r n
  set R_n := P.R n
  set s_val : ℕ := (univ.filter fun r : Fin m_n → Bool =>
    Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) (P.codeAt n).1
      ((P.codeAt n).2.getD 0 0) = true).card
  set Δ_real : ℝ := ((2 * (s_val : ℤ) - (2 ^ m_n : ℤ) : ℤ) : ℝ)
  set M_real : ℝ := (2 : ℝ) ^ m_n
  have hMpos : 0 < M_real := by positivity
  let amp : ℕ → Bool → ℝ := fun k c =>
    if c then ((2 : ℝ)⁻¹ ^ k - Δ_real / M_real) / 2
    else ((2 : ℝ)⁻¹ ^ k + Δ_real / M_real) / 2
  let Z_k (k : ℕ) : ℝ := (amp k false) ^ 2 + (amp k true) ^ 2
  let pk (k : ℕ) : ℝ := (amp k false) ^ 2 / Z_k k
  have hZk_pos (k : ℕ) : 0 < Z_k k := by
    have hsum : Z_k k = ((2 : ℝ)⁻¹ ^ k) ^ 2 / 2 + (Δ_real / M_real) ^ 2 / 2 := by
      simp only [Z_k, amp, Bool.false_eq_true, ↓reduceIte]; ring
    rw [hsum]
    have h1 : 0 < ((2 : ℝ)⁻¹ ^ k) ^ 2 / 2 := by positivity
    have h2 : 0 ≤ (Δ_real / M_real) ^ 2 / 2 := by positivity
    linarith
  have hpk_nonneg (k : ℕ) : 0 ≤ pk k := div_nonneg (sq_nonneg _) (hZk_pos k).le
  have hpk_le_one (k : ℕ) : pk k ≤ 1 := by
    dsimp only [pk]
    rw [div_le_one (hZk_pos k)]
    dsimp only [Z_k]
    linarith [sq_nonneg (amp k true)]
  obtain ⟨hZ_pos, hpost_prob⟩ := P.postselectedAcceptProb_eq hm_pos hm_pt hcode_pt x
  have hs_eq : s_val = acceptCount V' a m_n := by
    unfold acceptCount
    dsimp only [s_val]
    congr 1
    refine Finset.filter_congr fun r _ => ?_
    have henc : encPair enc encBits (a, List.ofFn r) = frame x ++ List.ofFn r := rfl
    have hlen : (encPair enc encBits (a, List.ofFn r)).length = 2 * n + 1 + (p.eval n + 3) := by
      rw [henc]; simp [length_frame, n, m_n, P]
    have hres := evalOutput_circuit_eq circuits (encPair enc encBits (a, List.ofFn r)) hlen
      (V' (a, List.ofFn r)) (hcorrect (a, List.ofFn r))
    rw [henc] at hres
    change Circuits.Boolean.evalOutput (frame x ++ List.ofFn r) (P.codeAt n).1
      ((P.codeAt n).2.getD 0 0) = true ↔ V' (a, List.ofFn r) = true
    rw [hres]
  have hs_shift : s_val = 4 * acceptCount V a (p.eval n) + 2 * 2 ^ (p.eval n) - 1 := by
    rw [hs_eq]
    exact acceptCount_shiftedPPVerifier V a (p.eval n)
  have h2m : (2 : ℤ) ^ m_n = 8 * (2 : ℤ) ^ (p.eval n) := by
    dsimp only [m_n, P]; rw [pow_add]; ring
  have hΔ_int : (2 * (s_val : ℤ) - (2 ^ m_n : ℤ)) =
      4 * (2 * (acceptCount V a (p.eval n) : ℤ) - (2 ^ (p.eval n) : ℤ)) - 2 := by
    have hpow1 : 1 ≤ 4 * acceptCount V a (p.eval n) + 2 * 2 ^ (p.eval n) := by
      have := Nat.one_le_two_pow (n := p.eval n); omega
    have hcast_s : (s_val : ℤ) =
        4 * (acceptCount V a (p.eval n) : ℤ) + 2 * (2 : ℤ) ^ (p.eval n) - 1 := by
      rw [hs_shift, Nat.cast_sub hpow1]; push_cast; ring
    rw [hcast_s, h2m]
    ring
  refine ⟨hZ_pos, fun ha => ?_, fun ha => ?_⟩
  · have hgt : 2 ^ p.eval n < 2 * acceptCount V a (p.eval n) := (hA a).mp ha
    set Δ_nat : ℕ := 2 * s_val - 2 ^ m_n
    have hΔ_nat_ge2 : 2 ≤ Δ_nat := by
      have hgtZ : (2 ^ p.eval n : ℤ) < 2 * (acceptCount V a (p.eval n) : ℤ) := by exact_mod_cast hgt
      have h1 : (2 : ℤ) ≤ 2 * (s_val : ℤ) - (2 ^ m_n : ℤ) := by rw [hΔ_int]; omega
      have h2 : 2 + 2 ^ m_n ≤ 2 * s_val := by
        exact_mod_cast (show ((2 + 2 ^ m_n : ℕ) : ℤ) ≤ ((2 * s_val : ℕ) : ℤ) by
          push_cast; linarith)
      omega
    have hΔ_nat_le : Δ_nat ≤ 2 ^ m_n := by
      have hsle : s_val ≤ 2 ^ m_n := by
        calc s_val ≤ (univ : Finset (Fin m_n → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ m_n := by simp
      omega
    have hΔ_cast : (Δ_nat : ℝ) = Δ_real := by
      have hge : 2 ^ m_n ≤ 2 * s_val := by omega
      dsimp only [Δ_real, Δ_nat]
      rw [Nat.cast_sub hge]
      push_cast
      ring
    set L_log := Nat.log 2 Δ_nat
    have hL_le : L_log ≤ m_n :=
      (Nat.log_mono_right hΔ_nat_le).trans_eq (Nat.log_pow (by norm_num) m_n)
    have hpow_le : 2 ^ L_log ≤ Δ_nat := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : Δ_nat < 2 ^ (L_log + 1) := Nat.lt_pow_succ_log_self (by norm_num) Δ_nat
    set k_star : Fin (m_n + 1) := ⟨m_n - L_log, by omega⟩
    have hpk_star : 9 / 10 ≤ pk k_star.1 := by
      have hpow_eq : (2 : ℝ)⁻¹ ^ k_star.1 = (2 : ℝ) ^ L_log / M_real := by
        dsimp only [M_real, k_star]
        rw [inv_pow, eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ (by positivity),
          ← pow_add, show m_n - L_log + L_log = m_n by omega]
      set t : ℝ := Δ_real / (2 : ℝ) ^ L_log
      have ht1 : 1 ≤ t := by
        rw [le_div_iff₀ (by positivity), one_mul, ← hΔ_cast]
        exact_mod_cast hpow_le
      have ht2 : t ≤ 2 := by
        rw [div_le_iff₀ (by positivity), ← hΔ_cast]
        have : (Δ_nat : ℝ) ≤ (2 ^ (L_log + 1) : ℕ) := by exact_mod_cast hlt_pow.le
        simpa [pow_succ, mul_comm] using this
      have hamp_f : amp k_star.1 false = ((2 : ℝ) ^ L_log / M_real) * (1 + t) / 2 := by
        simp only [amp, Bool.false_eq_true, ↓reduceIte, hpow_eq, t]
        have : (2 : ℝ) ^ L_log ≠ 0 := by positivity
        field_simp
      have hamp_t : amp k_star.1 true = ((2 : ℝ) ^ L_log / M_real) * (1 - t) / 2 := by
        simp only [amp, ↓reduceIte, hpow_eq, t]
        have : (2 : ℝ) ^ L_log ≠ 0 := by positivity
        field_simp
      dsimp only [pk]
      rw [le_div_iff₀ (hZk_pos _)]
      dsimp only [Z_k]
      rw [hamp_f, hamp_t]
      have hscale : 0 < ((2 : ℝ) ^ L_log / M_real / 2) ^ 2 := by positivity
      have hquad : 0 ≤ 4 * (t - 1 / 2) * (2 - t) := by nlinarith
      nlinarith
    rw [hpost_prob]
    exact product_bernoulli_yes_ge (by dsimp only [r_n, PPParams.r]; omega) pk hpk_nonneg
      hpk_le_one k_star hpk_star
  · have hle : 2 * acceptCount V a (p.eval n) ≤ 2 ^ p.eval n := by
      have hnot := (hA a).not.mp ha
      change ¬(2 ^ p.eval n < 2 * acceptCount V a (p.eval n)) at hnot
      omega
    have hΔ_neg : Δ_real < 0 := by
      have hleZ : 2 * (acceptCount V a (p.eval n) : ℤ) ≤ (2 ^ p.eval n : ℤ) := by exact_mod_cast hle
      have hneg : 2 * (s_val : ℤ) - (2 ^ m_n : ℤ) ≤ -2 := by rw [hΔ_int]; omega
      have hneg' : Δ_real ≤ -2 := by dsimp only [Δ_real]; exact_mod_cast hneg
      linarith
    have hpk_le_half (k : ℕ) : pk k ≤ 1 / 2 := by
      dsimp only [pk]
      rw [div_le_iff₀ (hZk_pos k)]
      dsimp only [Z_k, amp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
      have hneg : Δ_real / M_real < 0 := div_neg_of_neg_of_pos hΔ_neg hMpos
      nlinarith
    rw [hpost_prob]
    exact product_bernoulli_no_le m_n pk hpk_nonneg hpk_le_half

/-! ### Equality `PostBQP = PP` and `PromisePostBQP = promiseClass PP` -/

/-- Characterization of postselected bounded-error quantum polynomial time: `PostBQP = PP`. -/
theorem PostBQP_eq_PP (enc : α ↪ List Bool) : PostBQP enc = PP enc :=
  Set.Subset.antisymm (PostBQP_subset_PP enc) (PP_subset_PostBQP enc)

/-- Promise-problem characterization: `PromisePostBQP = promiseClass PP`. -/
theorem PromisePostBQP_eq_promiseClass_PP (enc : α ↪ List Bool) :
    PromisePostBQP enc = promiseClass (PP enc) := by
  refine Set.Subset.antisymm (PromisePostBQP_subset_promiseClass_PP enc) ?_
  rintro Q ⟨A, hA, hyes, hno⟩
  obtain ⟨F, hF⟩ := mem_PostBQP.mp (PP_subset_PostBQP enc hA)
  refine mem_PromisePostBQP.mpr ⟨F, isPostBQPDecider_iff.mpr fun a =>
    ⟨fun ha => ⟨(hF a).1, (hF a).2.1 (hyes ha)⟩, fun ha => ?_⟩⟩
  have hnotA : a ∉ A := Set.disjoint_right.mp hno ha
  exact ⟨(hF a).1, (hF a).2.2 hnotA⟩

end CslibFrontier.Complexity
