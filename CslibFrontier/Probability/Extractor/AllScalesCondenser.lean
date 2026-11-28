module

public import CslibFrontier.Probability.Extractor.StepExtractor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial-Time All-Scales Condenser

Iterates the depth-2 strong seeded extractor `stepExt` across `O(log m)` geometrically decaying
thresholds to build an explicit polynomial-time condenser `allScalesCond` with output length `≤ m`,
seed length `O(log m · (log n + (log log m + eLog)²))`, and entropy loss
`O(log n + (log m + eLog)² + log m · eLog)` simultaneously for EVERY min-entropy scale `k ≤ m`.

## Main definitions

* `CslibFrontier.Probability.Extractor.allScalesSeedLen`, `allScalesOutLen`, `allScalesLoss`:
  parameters.
* `CslibFrontier.Probability.Extractor.allScalesCond`, `allScalesCondBits`: mathematical and
  bit-list
  all-scales condenser.

## Main results

* `CslibFrontier.Probability.Extractor.allScalesOutLen_le`: output length is always `≤ m`.
* `CslibFrontier.Probability.Extractor.isSource_allScalesCond`: simultaneous min-entropy condensing
  across
  all scales `k ≤ m`.
* `CslibFrontier.Probability.Extractor.allScalesSeedLen_add_loss_le`: explicit `O(log m · (log n +
  eLog²))`
  bound on seed length plus entropy loss when `m ≤ 4 * n + 20`.
* `CslibFrontier.Probability.Extractor.allScalesCondBits_ofFn`,
  `computableInPolyTime_allScalesCondBits`,
  `computableInPolyTime_allScalesSeedLen`: exact agreement and polynomial-time certificates.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

attribute [local irreducible] ComputableInPolyTime

/-- Number of recursion levels `R = 24 * (⌈log₂(m + 2)⌉ + 1)` of `allScalesCond`. -/
@[expose] def allScalesDepth (m : ℕ) : ℕ :=
  24 * (Nat.clog 2 (m + 2) + 1)

/-- Per-level error parameter `e'` so `6 * R * 2 ^ (-e') ≤ 2 ^ (-eLog)`. -/
@[expose] def allScalesELog (m eLog : ℕ) : ℕ :=
  eLog + Nat.clog 2 (8 * allScalesDepth m + 8) + 2

/-- Entropy threshold `stepMinK n m e'` for `allScalesCond`. -/
@[expose] def allScalesThresh (n m eLog : ℕ) : ℕ :=
  stepMinK n m (allScalesELog m eLog)

/-- Remaining entropy budget `cur t` at level `t` of `allScalesCond`. -/
@[expose] def levelCur (n m eLog : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 =>
    let cur := levelCur n m eLog t
    if cur ≤ 2 * allScalesThresh n m eLog then cur else cur - cur / 16

/-- Output length at level `t` of `allScalesCond`. -/
@[expose] def levelOutLen (n m eLog t : ℕ) : ℕ :=
  let cur := levelCur n m eLog t
  if cur ≤ 2 * allScalesThresh n m eLog then 0 else cur / 16

/-- Seed length at level `t` of `allScalesCond`. -/
@[expose] def levelSeedLen (n m eLog t : ℕ) : ℕ :=
  let cur := levelCur n m eLog t
  if cur ≤ 2 * allScalesThresh n m eLog then 0
  else stepExtSeedLen n (cur / 2) (allScalesELog m eLog)

/-- Suffix seed length from level `t` to `allScalesDepth m`. -/
@[expose] def tailSeedLen (n m eLog t : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico t (allScalesDepth m), levelSeedLen n m eLog i

/-- Suffix output length from level `t` to `allScalesDepth m`. -/
@[expose] def tailOutLen (n m eLog t : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico t (allScalesDepth m), levelOutLen n m eLog i

/-- Total seed length of `allScalesCond`. -/
@[expose] def allScalesSeedLen (n m eLog : ℕ) : ℕ :=
  tailSeedLen n m eLog 0

/-- Total output length of `allScalesCond`. -/
@[expose] def allScalesOutLen (n m eLog : ℕ) : ℕ :=
  tailOutLen n m eLog 0

/-- Total entropy loss `Δ_loss` of `allScalesCond`. -/
@[expose] def allScalesLoss (n m eLog : ℕ) : ℕ :=
  2 * allScalesThresh n m eLog + allScalesDepth m * (allScalesELog m eLog + 2)

private theorem allScalesThresh_ge_128 (n m eLog : ℕ) : 128 ≤ allScalesThresh n m eLog :=
  stepMinK_ge_128 n m (allScalesELog m eLog)

private theorem levelCur_succ_add_out (n m eLog t : ℕ) :
    levelCur n m eLog (t + 1) + levelOutLen n m eLog t = levelCur n m eLog t := by
  change (if levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog then levelCur n m eLog t
      else levelCur n m eLog t - levelCur n m eLog t / 16) +
    (if levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog then 0
      else levelCur n m eLog t / 16) = levelCur n m eLog t
  split_ifs <;> omega

private theorem levelCur_le_m (n m eLog t : ℕ) : levelCur n m eLog t ≤ m := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have := levelCur_succ_add_out n m eLog t
    omega

private theorem tailOutLen_add_cur (n m eLog : ℕ) :
    ∀ k : ℕ, k ≤ allScalesDepth m →
      tailOutLen n m eLog (allScalesDepth m - k) + levelCur n m eLog (allScalesDepth m) =
        levelCur n m eLog (allScalesDepth m - k) := by
  intro k
  induction k with
  | zero => intro _; simp [tailOutLen]
  | succ k ih =>
    intro hk
    set R := allScalesDepth m
    have hlt : R - (k + 1) < R := by omega
    have hsucc : R - (k + 1) + 1 = R - k := by omega
    have hico : Finset.Ico (R - (k + 1)) R = insert (R - (k + 1)) (Finset.Ico (R - k) R) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : R - (k + 1) ∉ Finset.Ico (R - k) R := by simp; omega
    have hsum : tailOutLen n m eLog (R - (k + 1)) =
        levelOutLen n m eLog (R - (k + 1)) + tailOutLen n m eLog (R - k) := by
      unfold tailOutLen
      rw [hico, Finset.sum_insert hnotmem]
    have hstep := levelCur_succ_add_out n m eLog (R - (k + 1))
    rw [hsucc] at hstep
    have ih' := ih (by omega)
    omega

/-- Output length of `allScalesCond` is always at most `m`. -/
theorem allScalesOutLen_le (n m eLog : ℕ) : allScalesOutLen n m eLog ≤ m := by
  have h := tailOutLen_add_cur n m eLog (allScalesDepth m) le_rfl
  simp only [Nat.sub_self, levelCur] at h
  unfold allScalesOutLen
  omega

private theorem two_mul_31_pow_24_lt : 2 * 31 ^ 24 < 32 ^ 24 := by decide

private theorem levelCur_depth_le (n m eLog : ℕ) :
    levelCur n m eLog (allScalesDepth m) ≤ 2 * allScalesThresh n m eLog := by
  by_contra hgt
  push Not at hgt
  have hall : ∀ t ≤ allScalesDepth m, 2 * allScalesThresh n m eLog < levelCur n m eLog t := by
    intro t ht
    have hmono : levelCur n m eLog (allScalesDepth m) ≤ levelCur n m eLog t := by
      have h1 := tailOutLen_add_cur n m eLog (allScalesDepth m - t) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self ht] at h1
      omega
    omega
  have hdecay : ∀ t ≤ allScalesDepth m, 32 ^ t * levelCur n m eLog t ≤ 31 ^ t * m := by
    intro t ht
    induction t with
    | zero => simp [levelCur]
    | succ t ih =>
      have ht_gt := hall t (by omega)
      have hthr : 128 ≤ allScalesThresh n m eLog := stepMinK_ge_128 ..
      have hcur_ge : 32 ≤ levelCur n m eLog t := by omega
      have hstep : 32 * levelCur n m eLog (t + 1) ≤ 31 * levelCur n m eLog t := by
        have hnot : ¬ levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog := by omega
        have heq : levelCur n m eLog (t + 1) = levelCur n m eLog t - levelCur n m eLog t / 16 := by
          simp [levelCur, hnot]
        rw [heq]
        omega
      calc 32 ^ (t + 1) * levelCur n m eLog (t + 1)
          = 32 ^ t * (32 * levelCur n m eLog (t + 1)) := by rw [pow_succ]; ring
        _ ≤ 32 ^ t * (31 * levelCur n m eLog t) := Nat.mul_le_mul_left _ hstep
        _ = 31 * (32 ^ t * levelCur n m eLog t) := by ring
        _ ≤ 31 * (31 ^ t * m) := Nat.mul_le_mul_left 31 (ih (by omega))
        _ = 31 ^ (t + 1) * m := by rw [pow_succ]; ring
  set c := Nat.clog 2 (m + 2) + 1
  have hd := hdecay (24 * c) le_rfl
  have hpow_gt : 2 ^ c * 31 ^ (24 * c) < 32 ^ (24 * c) := by
    have h2 : 2 ^ c * 31 ^ (24 * c) = (2 * 31 ^ 24) ^ c := by rw [mul_pow, ← pow_mul]
    have h3 : 32 ^ (24 * c) = (32 ^ 24) ^ c := by rw [← pow_mul]
    rw [h2, h3]
    exact Nat.pow_lt_pow_left two_mul_31_pow_24_lt (by omega)
  have hm_lt : m < 2 ^ c := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (m + 2)
    have : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpos_cur : 1 ≤ levelCur n m eLog (24 * c) := by
    have := hall (24 * c) le_rfl; omega
  have h1 : 32 ^ (24 * c) ≤ 32 ^ (24 * c) * levelCur n m eLog (24 * c) :=
    Nat.le_mul_of_pos_right _ hpos_cur
  have h2 : 31 ^ (24 * c) * m ≤ 31 ^ (24 * c) * 2 ^ c := Nat.mul_le_mul_left _ hm_lt.le
  nlinarith

theorem tailSeedLen_succ (n m eLog t : ℕ) (ht : t < allScalesDepth m) :
    tailSeedLen n m eLog t = levelSeedLen n m eLog t + tailSeedLen n m eLog (t + 1) := by
  unfold tailSeedLen
  have hico : Finset.Ico t (allScalesDepth m) =
      insert t (Finset.Ico (t + 1) (allScalesDepth m)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp)]

theorem tailOutLen_succ (n m eLog t : ℕ) (ht : t < allScalesDepth m) :
    tailOutLen n m eLog t = levelOutLen n m eLog t + tailOutLen n m eLog (t + 1) := by
  unfold tailOutLen
  have hico : Finset.Ico t (allScalesDepth m) =
      insert t (Finset.Ico (t + 1) (allScalesDepth m)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp)]

/-- Recursive suffix condenser on bit strings. -/
noncomputable def tailCond (n m eLog : ℕ) :
    (t : ℕ) → BitString n → BitString (tailSeedLen n m eLog t) → BitString (tailOutLen n m eLog t)
  | t, x, s =>
    if ht : t < allScalesDepth m then
      let sl := levelSeedLen n m eLog t
      let ml := levelOutLen n m eLog t
      let st : BitString (sl + tailSeedLen n m eLog (t + 1)) :=
        s ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm
      let sp := splitEquiv sl (tailSeedLen n m eLog (t + 1)) st
      let y_tail := tailCond n m eLog (t + 1) x sp.2
      let y_head : BitString ml :=
        if hc : levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog then
          fun i => absurd i.2 (by simp [ml, levelOutLen, hc])
        else
          have hthr : 128 ≤ allScalesThresh n m eLog := allScalesThresh_ge_128 n m eLog
          have hk8 : 8 ≤ levelCur n m eLog t / 2 := by omega
          have hsl : sl = stepExtSeedLen n (levelCur n m eLog t / 2) (allScalesELog m eLog) := by
            simp [sl, levelSeedLen, hc]
          have hml : ml = (levelCur n m eLog t / 2) / 8 := by
            simp only [ml, levelOutLen, hc, ↓reduceIte, Nat.div_div_eq_div_mul]
          stepExt n (levelCur n m eLog t / 2) (allScalesELog m eLog) hk8 x
            (sp.1 ∘ finCongr hsl.symm) ∘ finCongr hml
      ((splitEquiv ml (tailOutLen n m eLog (t + 1))).symm (y_head, y_tail)) ∘
        finCongr (tailOutLen_succ n m eLog t ht)
    else
      fun i => absurd i.2 (by
        have hge : allScalesDepth m ≤ t := by omega
        simp [tailOutLen, Finset.Ico_eq_empty_of_le hge])
termination_by t _ _ => allScalesDepth m - t

/-- Single fold step of the executable bit-list realization `allScalesCondBits`. -/
@[expose] def allScalesStep (par : ((ℕ × ℕ) × ℕ) × List Bool)
    (acc : (ℕ × List Bool) × List Bool) (_ : Bool) : (ℕ × List Bool) × List Bool :=
  let cur := acc.1.1
  if cur ≤ 2 * par.1.2 then acc
  else
    let k := cur / 2
    let sl := stepExtSeedLen par.1.1.1 k par.1.1.2
    let y := stepExtBits par.1.1.1 k par.1.1.2 par.2 (acc.1.2.take sl)
    ((cur - cur / 16, acc.1.2.drop sl), acc.2 ++ y)

/-- Executable bit-list realization of `allScalesCond` via a single `foldl`. -/
@[expose] def allScalesCondBits (n m eLog : ℕ) (x s : List Bool) : List Bool :=
  ((List.replicate (allScalesDepth m) true).foldl
    (allScalesStep (((n, allScalesELog m eLog), allScalesThresh n m eLog), x))
    ((m, s), [])).2

/-- Mathematical all-scales condenser `allScalesCond`. -/
noncomputable def allScalesCond (n m eLog : ℕ)
    (x : BitString n) (s : BitString (allScalesSeedLen n m eLog)) :
    BitString (allScalesOutLen n m eLog) :=
  tailCond n m eLog 0 x s

private theorem ofFn_comp_finCongr {a b : ℕ} (h : a = b) (f : BitString b) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'; simp

private theorem tailCond_eq_of_eq (n m eLog : ℕ) (x : BitString n) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (s₁ : BitString (tailSeedLen n m eLog t₁)) (s₂ : BitString (tailSeedLen n m eLog t₂))
    (hs : List.ofFn s₁ = List.ofFn s₂) :
    List.ofFn (tailCond n m eLog t₁ x s₁) = List.ofFn (tailCond n m eLog t₂ x s₂) := by
  subst ht
  have : s₁ = s₂ := List.ofFn_injective hs
  subst this
  rfl

private theorem allScalesCondBits_foldl_tail (n m eLog : ℕ) (x : BitString n) :
    ∀ k : ℕ, (hk : k ≤ allScalesDepth m) →
      ∀ (s : BitString (tailSeedLen n m eLog (allScalesDepth m - k))) (pref : List Bool),
      ((List.replicate k true).foldl
        (allScalesStep (((n, allScalesELog m eLog), allScalesThresh n m eLog), List.ofFn x))
        ((levelCur n m eLog (allScalesDepth m - k), List.ofFn s), pref)).2 =
        pref ++ List.ofFn (tailCond n m eLog (allScalesDepth m - k) x s) := by
  intro k
  induction k with
  | zero =>
    intro _ s pref
    have h0 : tailOutLen n m eLog (allScalesDepth m) = 0 := by simp [tailOutLen]
    have hnil : List.ofFn (tailCond n m eLog (allScalesDepth m) x s) = [] := by
      rw [← List.length_eq_zero_iff, List.length_ofFn, h0]
    simp [hnil]
  | succ k ih =>
    intro hk s pref
    let R := allScalesDepth m
    let t := R - (k + 1)
    have ht : t < R := by dsimp only [R, t]; omega
    have ht1 : t + 1 = R - k := by dsimp only [R, t]; omega
    rw [List.replicate_succ, List.foldl_cons]
    dsimp only [allScalesStep]
    rw [tailCond]
    rw [dite_eq_left ht]
    let sl := levelSeedLen n m eLog t
    let ml := levelOutLen n m eLog t
    let st : BitString (sl + tailSeedLen n m eLog (t + 1)) :=
      s ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm
    let sp := splitEquiv sl (tailSeedLen n m eLog (t + 1)) st
    have hs_eq : List.ofFn s = List.ofFn st := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using tailSeedLen_succ n m eLog t ht)
      intro i hi hi'; simp [st]
    have htake : (List.ofFn s).take sl = List.ofFn sp.1 := by
      rw [hs_eq, ofFn_splitEquiv_fst]
    have hdrop : (List.ofFn s).drop sl = List.ofFn sp.2 := by
      rw [hs_eq, ofFn_splitEquiv_snd]
    by_cases hc : levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog
    · have hc' : levelCur n m eLog (allScalesDepth m - (k + 1)) ≤ 2 * allScalesThresh n m eLog := hc
      dsimp only
      rw [ite_eq_left hc', dite_eq_left hc']
      have hcur_eq : levelCur n m eLog t = levelCur n m eLog (R - k) := by
        rw [← ht1]; simp [levelCur, hc]
      have hsl0 : sl = 0 := by simp [sl, levelSeedLen, hc]
      have hml0 : ml = 0 := by simp [ml, levelOutLen, hc]
      have hsp2_eq : List.ofFn s = List.ofFn sp.2 := by
        rw [← hdrop, hsl0, List.drop_zero]
      let s' : BitString (tailSeedLen n m eLog (R - k)) := sp.2 ∘ finCongr (by rw [ht1])
      have hs'1 : List.ofFn s' = List.ofFn s := by
        rw [hsp2_eq]
        apply List.ext_getElem (by simp [s', ht1])
        intro i hi hi'; simp [s']
      have hs'2 : List.ofFn (tailCond n m eLog (t + 1) x sp.2) =
          List.ofFn (tailCond n m eLog (R - k) x s') :=
        tailCond_eq_of_eq n m eLog x ht1 sp.2 s' (by rw [hs'1, hsp2_eq])
      rw [hcur_eq, ← hs'1, ih (by omega) s' pref, ← hs'2]
      refine congrArg (pref ++ ·) ?_
      have hhead_nil : List.ofFn (fun i : Fin ml =>
          (absurd i.2 (by simp [ml, levelOutLen, hc]) : Bool)) = [] := by
        rw [← List.length_eq_zero_iff, List.length_ofFn, hml0]
      symm
      rw [ofFn_comp_finCongr, ofFn_splitEquiv_symm, hhead_nil, List.nil_append]
    · have hc' : ¬ levelCur n m eLog (allScalesDepth m - (k + 1)) ≤
          2 * allScalesThresh n m eLog := hc
      dsimp only
      rw [ite_eq_right hc', dite_eq_right hc']
      have hcur_eq : levelCur n m eLog t - levelCur n m eLog t / 16 =
          levelCur n m eLog (R - k) := by
        rw [← ht1]; simp [levelCur, hc]
      have hsl : sl = stepExtSeedLen n (levelCur n m eLog t / 2) (allScalesELog m eLog) := by
        simp [sl, levelSeedLen, hc]
      have hml : ml = (levelCur n m eLog t / 2) / 8 := by
        simp only [ml, levelOutLen, hc, ↓reduceIte, Nat.div_div_eq_div_mul]
      have hthr : 128 ≤ allScalesThresh n m eLog := allScalesThresh_ge_128 n m eLog
      have hk8 : 8 ≤ levelCur n m eLog t / 2 := by omega
      have hsp1_eq : (List.ofFn s).take (stepExtSeedLen n (levelCur n m eLog t / 2)
          (allScalesELog m eLog)) = List.ofFn (sp.1 ∘ finCongr hsl.symm) := by
        conv_lhs => rw [← hsl, htake]
        apply List.ext_getElem (by simp [hsl])
        intro i hi hi'; simp
      have hhead_eq : stepExtBits n (levelCur n m eLog t / 2) (allScalesELog m eLog) (List.ofFn x)
          ((List.ofFn s).take (stepExtSeedLen n (levelCur n m eLog t / 2)
            (allScalesELog m eLog))) =
          List.ofFn (stepExt n (levelCur n m eLog t / 2) (allScalesELog m eLog) hk8 x
            (sp.1 ∘ finCongr hsl.symm) ∘ finCongr hml) := by
        rw [hsp1_eq, stepExtBits_ofFn _ _ _ hk8]
        apply List.ext_getElem (by simp [hml])
        intro i hi hi'; simp
      have hsp2_drop : (List.ofFn s).drop (stepExtSeedLen n (levelCur n m eLog t / 2)
          (allScalesELog m eLog)) = List.ofFn sp.2 := by
        conv_lhs => rw [← hsl, hdrop]
      let s' : BitString (tailSeedLen n m eLog (R - k)) := sp.2 ∘ finCongr (by rw [ht1])
      have hs'1 : List.ofFn s' = List.ofFn sp.2 := by
        apply List.ext_getElem (by simp [s', ht1])
        intro i hi hi'; simp [s']
      have hs'2 : List.ofFn (tailCond n m eLog (t + 1) x sp.2) =
          List.ofFn (tailCond n m eLog (R - k) x s') :=
        tailCond_eq_of_eq n m eLog x ht1 sp.2 s' hs'1.symm
      rw [hcur_eq, hsp2_drop, ← hs'1, hhead_eq, ih (by omega) s', ← hs'2, List.append_assoc]
      refine congrArg (pref ++ ·) ?_
      symm
      rw [ofFn_comp_finCongr, ofFn_splitEquiv_symm]

/-- Exact agreement between `allScalesCondBits` and `allScalesCond` on `List.ofFn`. -/
theorem allScalesCondBits_ofFn (n m eLog : ℕ) (x : BitString n)
    (s : BitString (allScalesSeedLen n m eLog)) :
    allScalesCondBits n m eLog (List.ofFn x) (List.ofFn s) =
      List.ofFn (allScalesCond n m eLog x s) := by
  have hsub : allScalesDepth m - allScalesDepth m = 0 := Nat.sub_self _
  let s0 : BitString (tailSeedLen n m eLog (allScalesDepth m - allScalesDepth m)) :=
    s ∘ finCongr (show tailSeedLen n m eLog (allScalesDepth m - allScalesDepth m) =
      allScalesSeedLen n m eLog by rw [hsub]; rfl)
  have hs0 : List.ofFn s0 = List.ofFn s := by
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hsub]; rfl)
    intro i hi hi'; simp [s0]
  have h0_eq : List.ofFn (tailCond n m eLog (allScalesDepth m - allScalesDepth m) x s0) =
      List.ofFn (tailCond n m eLog 0 x s) :=
    tailCond_eq_of_eq n m eLog x hsub s0 s hs0
  have h := allScalesCondBits_foldl_tail n m eLog x (allScalesDepth m) le_rfl s0 []
  rw [h0_eq, hs0, hsub, List.nil_append] at h
  exact h

theorem length_allScalesCondBits (n m eLog : ℕ) (x s : List Bool) :
    (allScalesCondBits n m eLog x s).length ≤ m := by
  unfold allScalesCondBits
  have hinv : ∀ (par : ((ℕ × ℕ) × ℕ) × List Bool) (r : ℕ) (st : (ℕ × List Bool) × List Bool),
      st.1.1 + st.2.length ≤ m →
      (((List.replicate r true).foldl (allScalesStep par) st).2).length ≤ m := by
    intro par r
    induction r with
    | zero => intro st hst; simp; omega
    | succ r ih =>
      intro st hst
      rw [List.replicate_succ, List.foldl_cons]
      dsimp only [allScalesStep]
      split_ifs with hc
      · exact ih st hst
      · apply ih
        simp only [List.length_append, length_stepExtBits, Nat.div_div_eq_div_mul]
        omega
  exact hinv _ (allScalesDepth m) ((m, s), []) (by simp)

private theorem isSource_tailCond_cast (n m eLog : ℕ) {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (src : PMF (BitString n)) (H : ℝ) (δ : ℝ≥0)
    (h : IsSource
      (src.bind fun x =>
        (PMF.uniformOfFintype (BitString (tailSeedLen n m eLog t₁))).map fun s =>
          (s, tailCond n m eLog t₁ x s)) H δ) :
    IsSource
      (src.bind fun x =>
        (PMF.uniformOfFintype (BitString (tailSeedLen n m eLog t₂))).map fun s =>
          (s, tailCond n m eLog t₂ x s)) H δ := by
  subst ht
  exact h

/-- Backward induction proving the simultaneous all-scales min-entropy guarantee on `tailCond`. -/
private theorem isSource_tailCond (n m eLog : ℕ) (heLog : 1 ≤ eLog) :
    ∀ k_rem : ℕ, k_rem ≤ allScalesDepth m →
      ∀ (k : ℝ), k ≤ (levelCur n m eLog (allScalesDepth m - k_rem) : ℝ) →
        ∀ src : PMF (BitString n), k ≤ minEntropy src →
          IsSource
            (src.bind fun x =>
              (PMF.uniformOfFintype
                (BitString (tailSeedLen n m eLog (allScalesDepth m - k_rem)))).map fun s =>
                  (s, tailCond n m eLog (allScalesDepth m - k_rem) x s))
            ((tailSeedLen n m eLog (allScalesDepth m - k_rem) : ℝ) + k -
              (2 * allScalesThresh n m eLog : ℝ) -
              (k_rem : ℝ) * ((allScalesELog m eLog : ℝ) + 2))
            ⟨(k_rem : ℝ) * (6 * (2 : ℝ) ^ (-(allScalesELog m eLog : ℤ))), by positivity⟩ := by
  classical
  set R := allScalesDepth m
  set e' := allScalesELog m eLog
  set thr := allScalesThresh n m eLog
  set ε' : ℝ := (2 : ℝ) ^ (-(e' : ℤ))
  have hε'_pos : 0 < ε' := by positivity
  have hlog_ε' : Real.logb 2 ε'⁻¹ = (e' : ℝ) := by
    simp only [ε', zpow_neg, zpow_natCast, inv_inv, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have h5ε' : 5 * ε' < 1 / 2 := by
    have he'_ge : 4 ≤ e' := by
      unfold e' allScalesELog
      have : 1 ≤ Nat.clog 2 (8 * allScalesDepth m + 8) := Nat.clog_pos (by decide) (by omega)
      omega
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ e' := by
      have : 16 ≤ 2 ^ e' :=
        (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) he'_ge)
      exact_mod_cast this
    have hε'_eq : ε' = ((2 : ℝ) ^ e')⁻¹ := by simp [ε', zpow_neg, zpow_natCast]
    rw [hε'_eq]
    have hinv : ((2 : ℝ) ^ e')⁻¹ ≤ 1 / 16 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpow
    linarith
  intro k_rem
  induction k_rem with
  | zero =>
    intro _ k hk src _
    have hcur_le : levelCur n m eLog R ≤ 2 * thr := levelCur_depth_le n m eLog
    have hcur_r : (levelCur n m eLog R : ℝ) ≤ (2 * thr : ℝ) := by exact_mod_cast hcur_le
    have h0 : tailSeedLen n m eLog R = 0 := by simp [tailSeedLen, R]
    have hk_le : k ≤ (2 * thr : ℝ) := by simpa only [Nat.sub_zero] using hk.trans hcur_r
    refine isSource_of_le_minEntropy ?_ _
    rw [le_minEntropy_iff]
    intro a
    simp only [Nat.sub_zero, h0, Nat.cast_zero, zero_mul]
    have hle1 : ((src.bind fun x =>
        (PMF.uniformOfFintype (BitString (tailSeedLen n m eLog R))).map fun s =>
          (s, tailCond n m eLog R x s)) a).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ a)).trans_eq ENNReal.toReal_one
    have hneg : 0 ≤ -((0 : ℝ) + k - (2 * thr : ℝ) - 0) := by linarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-((0 : ℝ) + k - (2 * thr : ℝ) - 0)) :=
      Real.one_le_rpow one_le_two hneg
    linarith
  | succ k_rem ih =>
    intro hk_rem k hk_cur src hsrc
    set t := R - (k_rem + 1)
    have ht : t < R := by omega
    have ht1 : t + 1 = R - k_rem := by omega
    set J := src.bind fun x =>
      (PMF.uniformOfFintype (BitString (tailSeedLen n m eLog t))).map fun s =>
        (s, tailCond n m eLog t x s)
    by_cases hk_small : k ≤ (2 * thr : ℝ)
    · refine isSource_of_le_minEntropy ?_ _
      have hfst : J.map Prod.fst = PMF.uniformOfFintype (BitString (tailSeedLen n m eLog t)) := by
        simp only [J, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
        exact PMF.map_id _
      have hJ_ent : (tailSeedLen n m eLog t : ℝ) ≤ minEntropy J := by
        rw [le_minEntropy_iff]
        rintro ⟨s, y⟩
        have hle : (J (s, y)).toReal ≤ ((J.map Prod.fst) s).toReal :=
          ENNReal.toReal_mono (PMF.apply_ne_top _ _) (apply_le_map_fst J s y)
        rw [hfst, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
          at hle
        exact hle.trans_eq (by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast])
      have hdrop : (tailSeedLen n m eLog t : ℝ) + k - (2 * thr : ℝ) -
          ((k_rem + 1 : ℕ) : ℝ) * ((e' : ℝ) + 2) ≤ (tailSeedLen n m eLog t : ℝ) := by
        have : (0 : ℝ) ≤ ((k_rem + 1 : ℕ) : ℝ) * ((e' : ℝ) + 2) := by positivity
        linarith
      exact hdrop.trans hJ_ent
    · push Not at hk_small
      have hc : ¬ levelCur n m eLog t ≤ 2 * thr := by
        intro hle
        have : (levelCur n m eLog t : ℝ) ≤ (2 * thr : ℝ) := by exact_mod_cast hle
        linarith
      set sl := levelSeedLen n m eLog t
      set ml := levelOutLen n m eLog t
      have hsl : sl = stepExtSeedLen n (levelCur n m eLog t / 2) e' := by
        simp [sl, levelSeedLen, hc, e', thr]
      have hml : ml = (levelCur n m eLog t / 2) / 8 := by
        simp only [ml, levelOutLen, hc, ↓reduceIte, Nat.div_div_eq_div_mul, thr]
      have hthr128 : 128 ≤ thr := stepMinK_ge_128 ..
      have hk8 : 8 ≤ levelCur n m eLog t / 2 := by omega
      have hsl_sum : tailSeedLen n m eLog t = sl + tailSeedLen n m eLog (t + 1) :=
        tailSeedLen_succ n m eLog t ht
      have hml_sum : tailOutLen n m eLog t = ml + tailOutLen n m eLog (t + 1) :=
        tailOutLen_succ n m eLog t ht
      let eS : BitString (tailSeedLen n m eLog t) ≃
          BitString sl × BitString (tailSeedLen n m eLog (t + 1)) :=
        (Equiv.arrowCongr (finCongr hsl_sum) (Equiv.refl Bool)).trans
          (splitEquiv sl (tailSeedLen n m eLog (t + 1)))
      let eO : BitString (tailOutLen n m eLog t) ≃
          BitString ml × BitString (tailOutLen n m eLog (t + 1)) :=
        (Equiv.arrowCongr (finCongr hml_sum) (Equiv.refl Bool)).trans
          (splitEquiv ml (tailOutLen n m eLog (t + 1)))
      let eTot : BitString (tailSeedLen n m eLog t) × BitString (tailOutLen n m eLog t) ≃
          (BitString sl × BitString ml) ×
            (BitString (tailSeedLen n m eLog (t + 1)) ×
              BitString (tailOutLen n m eLog (t + 1))) :=
        (eS.prodCongr eO).trans (Equiv.prodProdProdComm _ _ _ _)
      let headExt : BitString n → BitString sl → BitString ml := fun x s₁ =>
        stepExt n (levelCur n m eLog t / 2) e' hk8 x (s₁ ∘ finCongr hsl.symm) ∘ finCongr hml
      let tailK : BitString n →
          PMF (BitString (tailSeedLen n m eLog (t + 1)) ×
            BitString (tailOutLen n m eLog (t + 1))) :=
        fun x => (PMF.uniformOfFintype (BitString (tailSeedLen n m eLog (t + 1)))).map fun s₂ =>
          (s₂, tailCond n m eLog (t + 1) x s₂)
      have hJe : J.map eTot = src.bind fun x =>
          (PMF.uniformOfFintype (BitString sl)).bind fun s₁ =>
            (tailK x).map fun z => ((s₁, headExt x s₁), z) := by
        simp only [J, PMF.map_bind]
        refine congrArg (PMF.bind src) (funext fun x => ?_)
        rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS.symm, PMF.map_comp,
          ← uniformOfFintype_prod, PMF.map_bind]
        refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString sl))) (funext fun s₁ => ?_)
        simp only [tailK, PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · (PMF.uniformOfFintype _)) (funext fun s₂ => ?_)
        simp only [eTot, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.prodProdProdComm_apply, Equiv.apply_symm_apply]
        have htc : eO (tailCond n m eLog t x (eS.symm (s₁, s₂))) =
            (headExt x s₁, tailCond n m eLog (t + 1) x s₂) := by
          have hc' : ¬ levelCur n m eLog t ≤ 2 * allScalesThresh n m eLog := hc
          rw [tailCond, dite_eq_left ht]
          dsimp only
          rw [dite_eq_right hc']
          have hs_sp : splitEquiv sl (tailSeedLen n m eLog (t + 1))
              (eS.symm (s₁, s₂) ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm) = (s₁, s₂) := by
            have h1 : eS.symm (s₁, s₂) ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm =
                ((finCongr hsl_sum).arrowCongr (Equiv.refl Bool)) (eS.symm (s₁, s₂)) := by
              funext i; rfl
            rw [h1]
            exact eS.apply_symm_apply (s₁, s₂)
          have hfin : eO ((splitEquiv ml (tailOutLen n m eLog (t + 1))).symm
              (headExt x s₁, tailCond n m eLog (t + 1) x s₂) ∘
              finCongr (tailOutLen_succ n m eLog t ht)) =
              (headExt x s₁, tailCond n m eLog (t + 1) x s₂) := by
            have h1 : ((finCongr hml_sum).arrowCongr (Equiv.refl Bool))
                ((splitEquiv ml (tailOutLen n m eLog (t + 1))).symm
                  (headExt x s₁, tailCond n m eLog (t + 1) x s₂) ∘
                  finCongr (tailOutLen_succ n m eLog t ht)) =
                (splitEquiv ml (tailOutLen n m eLog (t + 1))).symm
                  (headExt x s₁, tailCond n m eLog (t + 1) x s₂) := by
              funext i
              exact congrArg _ (Fin.ext rfl)
            change splitEquiv ml (tailOutLen n m eLog (t + 1)) _ = _
            rw [h1]
            exact (splitEquiv ml (tailOutLen n m eLog (t + 1))).apply_symm_apply _
          change eO ((splitEquiv ml (tailOutLen n m eLog (t + 1))).symm
            (headExt x (splitEquiv sl (tailSeedLen n m eLog (t + 1))
              (eS.symm (s₁, s₂) ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm)).1,
             tailCond n m eLog (t + 1) x (splitEquiv sl (tailSeedLen n m eLog (t + 1))
              (eS.symm (s₁, s₂) ∘ finCongr (tailSeedLen_succ n m eLog t ht).symm)).2) ∘
            finCongr (tailOutLen_succ n m eLog t ht)) = _
          rw [hs_sp]
          exact hfin
        rw [htc]
      by_cases hk_half : k < ((levelCur n m eLog t / 2 : ℕ) : ℝ)
      · have hk_next : k ≤ (levelCur n m eLog (R - k_rem) : ℝ) := by
          have hstep_nat : levelCur n m eLog t / 2 ≤ levelCur n m eLog (R - k_rem) := by
            rw [← ht1]; simp only [levelCur, hc, ↓reduceIte, thr]; omega
          exact hk_half.le.trans (by exact_mod_cast hstep_nat)
        have hih := ih (by omega) k hk_next src hsrc
        have hih_t1 : IsSource (src.bind tailK)
            ((tailSeedLen n m eLog (t + 1) : ℝ) + k - (2 * thr : ℝ) -
              (k_rem : ℝ) * ((e' : ℝ) + 2))
            ⟨(k_rem : ℝ) * (6 * ε'), by positivity⟩ := by
          have hcast := isSource_tailCond_cast n m eLog ht1.symm src _ _ hih
          simpa only [ht1, tailK] using hcast
        have hprod := isSource_prod_uniform_left (α := BitString sl) hih_t1
        let π : (BitString sl × BitString ml) ×
            (BitString (tailSeedLen n m eLog (t + 1)) ×
              BitString (tailOutLen n m eLog (t + 1))) →
            BitString sl ×
              (BitString (tailSeedLen n m eLog (t + 1)) ×
                BitString (tailOutLen n m eLog (t + 1))) :=
          fun p => (p.1.1, p.2)
        have hπ_surj : Function.Surjective π := fun ⟨s₁, z⟩ => ⟨((s₁, fun _ => false), z), rfl⟩
        have hmap_π : (J.map eTot).map π =
            (PMF.uniformOfFintype (BitString sl)).bind fun s₁ => (src.bind tailK).map (s₁, ·) := by
          rw [hJe, PMF.map_bind]
          simp only [π, PMF.map_bind, PMF.map_comp, Function.comp_def]
          rw [PMF.bind_comm]
        have hsrc_eTot : IsSource (J.map eTot)
            (Real.logb 2 (Fintype.card (BitString sl)) +
              ((tailSeedLen n m eLog (t + 1) : ℝ) + k - (2 * thr : ℝ) -
                (k_rem : ℝ) * ((e' : ℝ) + 2)))
            ⟨(k_rem : ℝ) * (6 * ε'), by positivity⟩ :=
          isSource_of_map_surjective (J.map eTot) hπ_surj (hmap_π.symm ▸ hprod)
        have hsrc_J := isSource_of_map_surjective J eTot.surjective hsrc_eTot
        refine hsrc_J.mono ?_ ?_
        · rw [card_bitString_logb, hsl_sum]; push_cast; linarith
        · change (k_rem : ℝ) * (6 * ε') ≤ ((k_rem + 1 : ℕ) : ℝ) * (6 * ε')
          push_cast
          have : (0 : ℝ) ≤ 6 * ε' := by positivity
          linarith
      · push Not at hk_half
        have hmid_lo : stepMinK n m e' ≤ levelCur n m eLog t / 2 := by
          change thr ≤ levelCur n m eLog t / 2; omega
        have hmid_hi : levelCur n m eLog t / 2 ≤ m :=
          (Nat.div_le_self _ _).trans (levelCur_le_m n m eLog t)
        have hstep_ext := isStrongExtractor_stepExt hmid_lo hmid_hi
        let H : PMF ((BitString sl × BitString ml) × BitString n) :=
          src.bind fun x => (PMF.uniformOfFintype (BitString sl)).map fun s₁ =>
            ((s₁, headExt x s₁), x)
        have hH_ent : (sl : ℝ) + k ≤ minEntropy H := by
          have hprod_ent : (sl : ℝ) + k ≤
              minEntropy ((PMF.uniformOfFintype (BitString sl)).bind fun s₁ =>
                src.map fun x => (s₁, x)) := by
            rw [le_minEntropy_iff] at hsrc ⊢
            rintro ⟨s₁, x⟩
            rw [bind_map_prodMk_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            calc ((2 : ℝ) ^ sl)⁻¹ * (src x).toReal
                ≤ ((2 : ℝ) ^ sl)⁻¹ * (2 : ℝ) ^ (-k) :=
                  mul_le_mul_of_nonneg_left (hsrc x) (by positivity)
              _ = (2 : ℝ) ^ (-((sl : ℝ) + k)) := by
                  rw [neg_add, Real.rpow_add two_pos]
                  congr 1
                  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
          have hH_eq : H = ((PMF.uniformOfFintype (BitString sl)).bind fun s₁ =>
              src.map fun x => (s₁, x)).map fun p => ((p.1, headExt p.2 p.1), p.2) := by
            ext a
            simp only [H, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
              PMF.map_apply]
            simp_rw [← ENNReal.tsum_mul_left]
            rw [tsum_comm]
            refine tsum_congr fun s₁ => tsum_congr fun x => ?_
            split_ifs <;> ring
          rw [hH_eq]
          refine le_minEntropy_map_of_injOn _ ?_ hprod_ent
          rintro ⟨s₁, x⟩ _ ⟨s₁', x'⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1.1 heq.2
        have hH_fst_dist : dist (H.map Prod.fst)
            (PMF.uniformOfFintype (BitString sl × BitString ml)) ≤ ε' := by
          have hfst_eq : H.map Prod.fst = src.bind fun x =>
              (PMF.uniformOfFintype (BitString sl)).map fun s₁ => (s₁, headExt x s₁) := by
            simp only [H, PMF.map_bind, PMF.map_comp, Function.comp_def]
          rw [hfst_eq]
          have hraw := hstep_ext src (hk_half.trans hsrc)
          let ePair : BitString (stepExtSeedLen n (levelCur n m eLog t / 2) e') ×
              BitString ((levelCur n m eLog t / 2) / 8) ≃ BitString sl × BitString ml :=
            (Equiv.arrowCongr (finCongr hsl.symm) (Equiv.refl Bool)).prodCongr
              (Equiv.arrowCongr (finCongr hml.symm) (Equiv.refl Bool))
          have hm1 : (src.bind fun x =>
                (PMF.uniformOfFintype
                  (BitString (stepExtSeedLen n (levelCur n m eLog t / 2) e'))).map fun s =>
                    (s, stepExt n (levelCur n m eLog t / 2) e' hk8 x s)).map ePair =
              src.bind fun x => (PMF.uniformOfFintype (BitString sl)).map fun s₁ =>
                (s₁, headExt x s₁) := by
            rw [PMF.map_bind]
            refine congrArg (PMF.bind src) (funext fun x => ?_)
            rw [PMF.map_comp,
              ← uniformOfFintype_map_equiv
                (Equiv.arrowCongr (finCongr hsl) (Equiv.refl Bool)),
              PMF.map_comp]
            refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString sl))) (funext fun s₁ => ?_)
            ext i
            · simp [ePair, Equiv.arrowCongr_apply]
            · simp only [ePair, headExt, Equiv.prodCongr_apply, Prod.map_apply,
                Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_def, finCongr_apply]
              rfl
          have hm2 : (PMF.uniformOfFintype
              (BitString (stepExtSeedLen n (levelCur n m eLog t / 2) e') ×
                BitString ((levelCur n m eLog t / 2) / 8))).map ePair =
              PMF.uniformOfFintype (BitString sl × BitString ml) :=
            uniformOfFintype_map_equiv ePair
          rw [← hm1, ← hm2]
          exact (dist_map_le _ _ ePair).trans hraw
        have hJe_eq_H : J.map eTot = H.bind fun p => (tailK p.2).map fun z => (p.1, z) := by
          rw [hJe]
          simp only [H, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        have hstage := isSource_bind_pair_of_close_uniform H tailK
          (H_tail := (tailSeedLen n m eLog (t + 1) : ℝ) + (k - (ml : ℝ) - (e' : ℝ)) -
            (2 * thr : ℝ) - (k_rem : ℝ) * ((e' : ℝ) + 2))
          (δ_tail := (k_rem : ℝ) * (6 * ε'))
          hε'_pos h5ε' (by positivity) hH_fst_dist fun w hw => by
            have hcond_ent := minEntropy_conditionalSnd_ge_of_joint H hε'_pos hH_ent hw
            rw [hlog_ε'] at hcond_ent
            have hcard_w : Real.logb 2 (Fintype.card (BitString sl × BitString ml) : ℝ) =
                (sl : ℝ) + (ml : ℝ) := by
              rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
                card_bitString_logb, card_bitString_logb]
            have hk_next_ent : k - (ml : ℝ) - (e' : ℝ) ≤ minEntropy (conditionalSnd H w) := by
              linarith
            have hk_next_cur : k - (ml : ℝ) - (e' : ℝ) ≤ (levelCur n m eLog (R - k_rem) : ℝ) := by
              have hstep_nat := levelCur_succ_add_out n m eLog t
              rw [ht1] at hstep_nat
              have hr : (levelCur n m eLog (R - k_rem) : ℝ) + (ml : ℝ) =
                  (levelCur n m eLog t : ℝ) := by exact_mod_cast hstep_nat
              linarith
            have hih_w := ih (by omega) (k - (ml : ℝ) - (e' : ℝ)) hk_next_cur
              (conditionalSnd H w) hk_next_ent
            have hcast := isSource_tailCond_cast n m eLog ht1.symm (conditionalSnd H w) _ _ hih_w
            simpa only [ht1, tailK] using hcast
        rw [← hJe_eq_H] at hstage
        have hsrc_J := isSource_of_map_surjective J eTot.surjective hstage
        refine hsrc_J.mono ?_ ?_
        · have hcard_w : Real.logb 2 (Fintype.card (BitString sl × BitString ml) : ℝ) =
              (sl : ℝ) + (ml : ℝ) := by
            rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
              card_bitString_logb, card_bitString_logb]
          rw [hcard_w, hsl_sum]; push_cast; linarith
        · change 5 * ε' + (k_rem : ℝ) * (6 * ε') ≤ ((k_rem + 1 : ℕ) : ℝ) * (6 * ε')
          push_cast
          linarith

/-- **All-Scales Condenser Min-Entropy Theorem**: simultaneously for EVERY `k ≤ m` and EVERY
`k`-source `src` on `BitString n`, `(S, allScalesCond n m eLog src S)` is a
`(allScalesSeedLen n m eLog + k - allScalesLoss n m eLog, 2 ^ (-eLog))`-source. -/
theorem isSource_allScalesCond {n m eLog : ℕ} (heLog : 1 ≤ eLog) {k : ℝ} (hk : k ≤ (m : ℝ))
    (src : PMF (BitString n)) (hsrc : k ≤ minEntropy src) :
    IsSource
      (src.bind fun x =>
        (PMF.uniformOfFintype (BitString (allScalesSeedLen n m eLog))).map fun s =>
          (s, allScalesCond n m eLog x s))
      ((allScalesSeedLen n m eLog : ℝ) + k - (allScalesLoss n m eLog : ℝ))
      ⟨(2 : ℝ) ^ (-(eLog : ℤ)), by positivity⟩ := by
  have hraw := isSource_tailCond n m eLog heLog (allScalesDepth m) le_rfl k
    (by simpa [levelCur] using hk) src hsrc
  have h := isSource_tailCond_cast n m eLog (Nat.sub_self (allScalesDepth m)) src _ _ hraw
  rw [Nat.sub_self] at h
  unfold allScalesCond allScalesSeedLen
  refine h.mono ?_ ?_
  · unfold allScalesLoss
    push_cast
    linarith
  · change (allScalesDepth m : ℝ) * (6 * (2 : ℝ) ^ (-(allScalesELog m eLog : ℤ))) ≤
      (2 : ℝ) ^ (-(eLog : ℤ))
    set R := allScalesDepth m
    have hpow : 6 * R ≤ 2 ^ (Nat.clog 2 (8 * R + 8) + 2) := by
      have h1 : 8 * R + 8 ≤ 2 ^ Nat.clog 2 (8 * R + 8) := Nat.le_pow_clog (by decide) _
      have h2 : 2 ^ Nat.clog 2 (8 * R + 8) ≤ 2 ^ (Nat.clog 2 (8 * R + 8) + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow_r : 6 * (R : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (8 * R + 8) + 2) := by exact_mod_cast hpow
    have hsplit : (2 : ℝ) ^ (-(allScalesELog m eLog : ℤ)) =
        (2 : ℝ) ^ (-(eLog : ℤ)) * ((2 : ℝ) ^ (Nat.clog 2 (8 * R + 8) + 2))⁻¹ := by
      unfold allScalesELog
      simp only [zpow_neg, zpow_natCast, R]
      rw [show eLog + Nat.clog 2 (8 * R + 8) + 2 = eLog + (Nat.clog 2 (8 * R + 8) + 2) by omega,
        pow_add, mul_inv]
    rw [hsplit]
    calc (R : ℝ) * (6 * ((2 : ℝ) ^ (-(eLog : ℤ)) * ((2 : ℝ) ^ (Nat.clog 2 (8 * R + 8) + 2))⁻¹))
        = (2 : ℝ) ^ (-(eLog : ℤ)) *
            ((6 * (R : ℝ)) * ((2 : ℝ) ^ (Nat.clog 2 (8 * R + 8) + 2))⁻¹) := by ring
      _ ≤ (2 : ℝ) ^ (-(eLog : ℤ)) * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity), one_mul]
          exact hpow_r
      _ = (2 : ℝ) ^ (-(eLog : ℤ)) := mul_one _

/-! ### Asymptotic bounds and polynomial-time certificates -/

private theorem add_three_sq_le (a b c : ℕ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]

private theorem clog_two_sq_le_linear {a : ℕ} (ha : 1 ≤ a) :
    (Nat.clog 2 (a + 2)) ^ 2 ≤ 64 * a := by
  have h16 : ∀ t : ℕ, 1 ≤ t → Nat.clog 2 (t + 2) ≤ 4 * Nat.sqrt t + 4 := by
    intro t _
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hpow : ∀ s : ℕ, (s + 1) ^ 2 + 2 ≤ 2 ^ (4 * s + 4) := by
      intro s
      induction s with
      | zero => decide
      | succ s ih =>
        rw [show 4 * (s + 1) + 4 = (4 * s + 4) + 4 by omega, pow_add]
        have h16 : (2 : ℕ) ^ 4 = 16 := by decide
        rw [h16]
        nlinarith
    have hsq : t < (Nat.sqrt t + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt t
    exact (by omega : t + 2 ≤ (Nat.sqrt t + 1) ^ 2 + 2).trans (hpow (Nat.sqrt t))
  have hle := h16 a ha
  have hsq : (Nat.sqrt a) ^ 2 ≤ a := by simpa only [sq] using Nat.sqrt_le a
  have hself : Nat.sqrt a ≤ a := Nat.sqrt_le_self a
  have hpow := Nat.pow_le_pow_left hle 2
  have hexp : (4 * Nat.sqrt a + 4) ^ 2 = 16 * (Nat.sqrt a) ^ 2 + 32 * Nat.sqrt a + 16 := by ring
  omega

/-- Explicit upper bound on `allScalesSeedLen + allScalesLoss`:
there exists an absolute constant `C : ℕ` such that for all `n, m, eLog` with `1 ≤ eLog` and
`m ≤ 4 * n + 20`, `allScalesSeedLen n m eLog + allScalesLoss n m eLog ≤
C * (Nat.clog 2 (m + 2) * (Nat.clog 2 (n + 2) + eLog ^ 2))`. -/
theorem allScalesSeedLen_add_loss_le :
    ∃ C : ℕ, ∀ n m eLog : ℕ, 1 ≤ eLog → m ≤ 4 * n + 20 →
      allScalesSeedLen n m eLog + allScalesLoss n m eLog ≤
        C * (Nat.clog 2 (m + 2) * (Nat.clog 2 (n + 2) + eLog ^ 2)) := by
  refine ⟨10 ^ 12, fun n m eLog heLog hmn => ?_⟩
  let L := Nat.clog 2 (n + 2)
  let M := Nat.clog 2 (m + 2)
  have hL1 : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hM1 : 1 ≤ M := Nat.clog_pos (by decide) (by omega)
  have hML : M ≤ L + 5 := by
    change Nat.clog 2 (m + 2) ≤ Nat.clog 2 (n + 2) + 5
    rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
    have hn := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have h32 : 2 ^ 5 = 32 := by decide
    rw [h32]; omega
  have hR_le : allScalesDepth m ≤ 48 * M := by unfold allScalesDepth; omega
  have hclogR : Nat.clog 2 (8 * allScalesDepth m + 8) ≤ Nat.clog 2 (M + 2) + 9 := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
    have hMp := Nat.le_pow_clog (by decide : 1 < 2) (M + 2)
    have h512 : 2 ^ 9 = 512 := by decide
    rw [h512]; omega
  have he'_le : allScalesELog m eLog ≤ eLog + Nat.clog 2 (M + 2) + 11 := by
    unfold allScalesELog; omega
  have hclogM_sq : (Nat.clog 2 (M + 2)) ^ 2 ≤ 64 * M := clog_two_sq_le_linear hM1
  have hclogM_le : Nat.clog 2 (M + 2) ≤ 64 * M :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hclogM_sq
  have he2 : eLog ≤ eLog ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) eLog
  have h1_le_base : 1 ≤ L + eLog ^ 2 := by omega
  have h1_le_prod : 1 ≤ M * (L + eLog ^ 2) := Nat.mul_pos hM1 h1_le_base
  have hbase_le_prod : L + eLog ^ 2 ≤ M * (L + eLog ^ 2) := Nat.le_mul_of_pos_left _ hM1
  have he'_sq : (allScalesELog m eLog + 4) ^ 2 ≤ 1000 * (L + eLog ^ 2) := by
    have h1 : allScalesELog m eLog + 4 ≤ eLog + Nat.clog 2 (M + 2) + 15 := by omega
    have h2 : (allScalesELog m eLog + 4) ^ 2 ≤ (eLog + Nat.clog 2 (M + 2) + 15) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 := add_three_sq_le eLog (Nat.clog 2 (M + 2)) 15
    have h64M : 64 * M ≤ 384 * L := by omega
    omega
  have hclog2m : Nat.clog 2 (2 * m + 2) ≤ M + 2 := by
    change Nat.clog 2 (2 * m + 2) ≤ Nat.clog 2 (m + 2) + 2
    rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
    have hm := Nat.le_pow_clog (by decide : 1 < 2) (m + 2)
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4]; omega
  have hclog_le_self : ∀ x : ℕ, Nat.clog 2 (x + 2) ≤ x + 2 := fun x => by
    rw [Nat.clog_le_iff_le_pow (by decide)]; exact Nat.lt_two_pow_self.le
  have hM_sq : M ^ 2 ≤ 6 * (M * L) := by
    have hM6 : M ≤ 6 * L := by omega
    calc M ^ 2 = M * M := sq M
      _ ≤ M * (6 * L) := Nat.mul_le_mul_left M hM6
      _ = 6 * (M * L) := by ring
  have hML_le_prod : M * L ≤ M * (L + eLog ^ 2) := Nat.mul_le_mul_left M (by omega)
  let e₁ := allScalesELog m eLog + 4
  have he1_sq : e₁ ^ 2 ≤ 1000 * (L + eLog ^ 2) := he'_sq
  have he1_le_sq : e₁ ≤ 1000 * (L + eLog ^ 2) :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) e₁).trans he1_sq
  have hu1M : Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8 ≤ 1020 * (L + eLog ^ 2) := by
    change L + M + e₁ + 8 ≤ 1020 * (L + eLog ^ 2); omega
  let uT1 := 1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * e₁
  have huT1M : uT1 ≤ 3 * M + 2 * e₁ + 3 := by
    change 1 + Nat.clog 2 (2 * m + 2) + 2 * M + 2 * e₁ ≤ 3 * M + 2 * e₁ + 3; omega
  have huT1M_sq : uT1 ^ 2 ≤ 20000 * (M * (L + eLog ^ 2)) := by
    have h1 := Nat.pow_le_pow_left huT1M 2
    have h2 := add_three_sq_le (3 * M) (2 * e₁) 3
    have h3 : (3 * M) ^ 2 = 9 * M ^ 2 := by ring
    have h4 : (2 * e₁) ^ 2 = 4 * e₁ ^ 2 := by ring
    omega
  let d₁M := 576 * uT1 ^ 2
  have hd1M_le : d₁M ≤ 12000000 * (M * (L + eLog ^ 2)) := by
    change 576 * uT1 ^ 2 ≤ _; omega
  let kT2M := 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + e₁) + 4
  have hkt2M_le : kT2M ≤ 100000000 * (M * (L + eLog ^ 2)) := by
    have := hclog_le_self d₁M
    change 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + e₁) + 4 ≤ _; omega
  have hclog_d1M : Nat.clog 2 (d₁M + 2) ≤ 25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have h2 : uT1 ≤ 3 * (M + 2) + 2 * (eLog + Nat.clog 2 (M + 2) + 15) := by omega
    have h3 : uT1 ≤ 32 * (M + 2) * 2 ^ eLog := by
      have he_pow : eLog + 15 ≤ 16 * 2 ^ eLog := by
        have := Nat.lt_two_pow_self (n := eLog); omega
      have hcm : Nat.clog 2 (M + 2) ≤ M + 2 := hclog_le_self M
      have h2e : 1 ≤ 2 ^ eLog := Nat.one_le_two_pow
      have hmul1 : 5 * (M + 2) ≤ 5 * (M + 2) * 2 ^ eLog := Nat.le_mul_of_pos_right _ h2e
      have hmul2 : 2 * (eLog + 15) ≤ 27 * (M + 2) * 2 ^ eLog := by
        calc 2 * (eLog + 15) ≤ 32 * 2 ^ eLog := by omega
          _ ≤ 27 * 2 * 2 ^ eLog := by omega
          _ ≤ 27 * (M + 2) * 2 ^ eLog := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 (by omega))
      have hsum : 5 * (M + 2) * 2 ^ eLog + 27 * (M + 2) * 2 ^ eLog = 32 * (M + 2) * 2 ^ eLog := by
        ring
      omega
    have h4 : d₁M + 2 ≤ 576 * (32 * (M + 2) * 2 ^ eLog) ^ 2 + 2 := by
      have := Nat.pow_le_pow_left h3 2
      change 576 * uT1 ^ 2 + 2 ≤ _; omega
    have h5 : 576 * (32 * (M + 2) * 2 ^ eLog) ^ 2 + 2 ≤
        2 ^ 25 * ((M + 2) ^ 2 * (2 ^ eLog) ^ 2) := by
      have h225 : 2 ^ 25 = 33554432 := by decide
      have h1 : 1 ≤ (M + 2) ^ 2 * (2 ^ eLog) ^ 2 :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hexp : 576 * (32 * (M + 2) * 2 ^ eLog) ^ 2 =
          589824 * ((M + 2) ^ 2 * (2 ^ eLog) ^ 2) := by ring
      rw [h225, hexp]; omega
    have hMp := Nat.le_pow_clog (by decide : 1 < 2) (M + 2)
    calc d₁M + 2 ≤ 2 ^ 25 * ((M + 2) ^ 2 * (2 ^ eLog) ^ 2) := h4.trans h5
      _ ≤ 2 ^ 25 * ((2 ^ Nat.clog 2 (M + 2)) ^ 2 * (2 ^ eLog) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMp 2))
      _ = 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
          rw [← pow_mul, ← pow_mul, mul_comm (Nat.clog 2 (M + 2)) 2, mul_comm eLog 2,
            ← pow_add, ← pow_add, add_assoc]
  have hclog_kT2M : Nat.clog 2 (kT2M + 2) ≤ 32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hd_bound : d₁M + 2 ≤ 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) :=
      (Nat.le_pow_clog (by decide : 1 < 2) (d₁M + 2)).trans
        (Nat.pow_le_pow_right (by decide) hclog_d1M)
    have he1_le_d : e₁ ≤ 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
      have hMp := Nat.le_pow_clog (by decide : 1 < 2) (M + 2)
      have he_p : eLog ≤ 2 ^ eLog := Nat.lt_two_pow_self.le
      have hcm : Nat.clog 2 (M + 2) ≤ M + 2 := hclog_le_self M
      have hge1 : 2 ^ 25 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) ≤
          2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
        rw [← pow_add, ← pow_add, ← add_assoc]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2e : 1 ≤ 2 ^ eLog := Nat.one_le_two_pow
      have h2m : 1 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.one_le_two_pow
      have hprod : eLog + (M + 2) + 15 ≤ 16 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := by
        have ha : eLog ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog :=
          he_p.trans (Nat.le_mul_of_pos_left _ h2m)
        have hb : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog :=
          hMp.trans (Nat.le_mul_of_pos_right _ h2e)
        have hc : 1 ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog := Nat.mul_pos h2m h2e
        omega
      have h225 : 16 ≤ 2 ^ 25 := by decide
      calc e₁ ≤ eLog + (M + 2) + 15 := by omega
        _ ≤ 16 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := hprod
        _ ≤ 2 ^ 25 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := Nat.mul_le_mul_right _ h225
        _ ≤ 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := hge1
    have h27 : 2 ^ 7 = 128 := by decide
    have hkt_le : kT2M + 2 ≤ 128 * 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
      have := hclog_le_self d₁M
      change 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + e₁) + 4 + 2 ≤ _; omega
    calc kT2M + 2 ≤ 2 ^ 7 * 2 ^ (25 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
          rw [h27]; exact hkt_le
      _ = 2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by rw [← pow_add]; congr 1; omega
  let A₂M := Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + e₁ + 32
  have hA2M_le : A₂M ≤ 1100 * (L + eLog ^ 2) := by
    have : Nat.clog 2 (M + 2) ≤ M + 2 := hclog_le_self M
    change Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + e₁ + 32 ≤ _; omega
  let k₂M := 2 * kT2M + 200 * A₂M
  have hclog_2k2M : Nat.clog 2 (2 * k₂M + 2) ≤ 44 + 2 * Nat.clog 2 (M + 2) + 2 * eLog := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hk_pow := (Nat.le_pow_clog (by decide : 1 < 2) (kT2M + 2)).trans
      (Nat.pow_le_pow_right (by decide) hclog_kT2M)
    have hA_pow : A₂M ≤ 2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
      have hMp := Nat.le_pow_clog (by decide : 1 < 2) (M + 2)
      have he_p : eLog ≤ 2 ^ eLog := Nat.lt_two_pow_self.le
      have hcm : Nat.clog 2 (M + 2) ≤ M + 2 := hclog_le_self M
      have hA_M : A₂M ≤ 80 + 4 * (M + 2) + 3 * eLog := by
        change Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + e₁ + 32 ≤ _; omega
      have h2e : 1 ≤ 2 ^ eLog := Nat.one_le_two_pow
      have h2m : 1 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.one_le_two_pow
      have hprod : 80 + 4 * (M + 2) + 3 * eLog ≤ 100 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := by
        have ha : eLog ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog :=
          he_p.trans (Nat.le_mul_of_pos_left _ h2m)
        have hb : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog :=
          hMp.trans (Nat.le_mul_of_pos_right _ h2e)
        have hc : 1 ≤ 2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog := Nat.mul_pos h2m h2e
        omega
      have h232 : 100 ≤ 2 ^ 32 := by decide
      have hge : 2 ^ 32 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) ≤
          2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
        rw [← pow_add, ← pow_add, ← add_assoc]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc A₂M ≤ 80 + 4 * (M + 2) + 3 * eLog := hA_M
        _ ≤ 100 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := hprod
        _ ≤ 2 ^ 32 * (2 ^ Nat.clog 2 (M + 2) * 2 ^ eLog) := Nat.mul_le_mul_right _ h232
        _ ≤ 2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := hge
    have h212 : 2 ^ 12 = 4096 := by decide
    have hle : 2 * k₂M + 2 ≤ 4096 * 2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
      change 2 * (2 * kT2M + 200 * A₂M) + 2 ≤ _; omega
    calc 2 * k₂M + 2 ≤ 2 ^ 12 * 2 ^ (32 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by
          rw [h212]; exact hle
      _ = 2 ^ (44 + 2 * Nat.clog 2 (M + 2) + 2 * eLog) := by rw [← pow_add]; congr 1; omega
  have hlevel_seed (i : ℕ) : levelSeedLen n m eLog i ≤ 2 * 10 ^ 8 * (L + eLog ^ 2) := by
    unfold levelSeedLen
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · have hkm_i : levelCur n m eLog i / 2 ≤ m :=
        (Nat.div_le_self _ _).trans (levelCur_le_m n m eLog i)
      have hs' : stepExtSeedLen n (levelCur n m eLog i / 2) (allScalesELog m eLog) ≤
          60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) +
            (120 * A₂M +
              576 * (1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * e₁) ^ 2) :=
        stepExtSeedLen_le_bound (n := n) (eLog := allScalesELog m eLog) hkm_i
      have h1 : 60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) ≤
          10 ^ 5 * (L + eLog ^ 2) := by omega
      have h2 : 120 * A₂M ≤ 2 * 10 ^ 5 * (L + eLog ^ 2) := by omega
      have hu2 : 1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * e₁ ≤
          130 + 8 * Nat.clog 2 (M + 2) + 8 * eLog := by omega
      have h3 : 576 * (1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * e₁) ^ 2 ≤
          10 ^ 8 * (L + eLog ^ 2) := by
        have hsq1 := Nat.pow_le_pow_left hu2 2
        have hsq2 := add_three_sq_le 130 (8 * Nat.clog 2 (M + 2)) (8 * eLog)
        have h8a : (8 * Nat.clog 2 (M + 2)) ^ 2 = 64 * (Nat.clog 2 (M + 2)) ^ 2 := by ring
        have h8b : (8 * eLog) ^ 2 = 64 * eLog ^ 2 := by ring
        have h64M : 64 * M ≤ 384 * L := by omega
        omega
      omega
  have hseed_total : allScalesSeedLen n m eLog ≤ 10 ^ 10 * (M * (L + eLog ^ 2)) := by
    unfold allScalesSeedLen tailSeedLen
    calc ∑ i ∈ Finset.Ico 0 (allScalesDepth m), levelSeedLen n m eLog i
        ≤ ∑ _i ∈ Finset.Ico 0 (allScalesDepth m), (2 * 10 ^ 8 * (L + eLog ^ 2)) :=
          Finset.sum_le_sum fun i _ => hlevel_seed i
      _ = allScalesDepth m * (2 * 10 ^ 8 * (L + eLog ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul]
      _ ≤ (48 * M) * (2 * 10 ^ 8 * (L + eLog ^ 2)) := Nat.mul_le_mul_right _ hR_le
      _ = 96 * 10 ^ 8 * (M * (L + eLog ^ 2)) := by ring
      _ ≤ 10 ^ 10 * (M * (L + eLog ^ 2)) := Nat.mul_le_mul_right _ (by decide)
  have hthr_total : allScalesThresh n m eLog ≤ 2 * 10 ^ 9 * (M * (L + eLog ^ 2)) := by
    have hthr_eq : allScalesThresh n m eLog =
        max 128 (40 * (60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) + 4 * e₁ + 8) +
          6 * k₂M) := rfl
    rw [hthr_eq]
    have h1 : 40 * (60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) + 4 * e₁ + 8) ≤
        10 ^ 7 * (M * (L + eLog ^ 2)) := by omega
    have h2 : 6 * k₂M ≤ 19 * 10 ^ 8 * (M * (L + eLog ^ 2)) := by
      change 6 * (2 * kT2M + 200 * A₂M) ≤ _; omega
    have h128 : 128 ≤ 2 * 10 ^ 9 * (M * (L + eLog ^ 2)) := by omega
    have hsum : 40 * (60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) + 4 * e₁ + 8) +
        6 * k₂M ≤ 2 * 10 ^ 9 * (M * (L + eLog ^ 2)) :=
      (Nat.add_le_add h1 h2).trans (by omega)
    exact max_le h128 hsum
  have hloss_total : allScalesLoss n m eLog ≤ 5 * 10 ^ 9 * (M * (L + eLog ^ 2)) := by
    unfold allScalesLoss
    have hRe : allScalesDepth m * (allScalesELog m eLog + 2) ≤
        10 ^ 6 * (M * (L + eLog ^ 2)) := by
      calc allScalesDepth m * (allScalesELog m eLog + 2)
          ≤ (48 * M) * (1000 * (L + eLog ^ 2)) :=
            Nat.mul_le_mul hR_le (by omega)
        _ = 48000 * (M * (L + eLog ^ 2)) := by ring
        _ ≤ 10 ^ 6 * (M * (L + eLog ^ 2)) := Nat.mul_le_mul_right _ (by decide)
    omega
  exact (Nat.add_le_add hseed_total hloss_total).trans (by
    change _ ≤ 10 ^ 12 * (M * (L + eLog ^ 2)); omega)

private theorem computableInPolyTime_allScalesDepth :
    ComputableInPolyTime allScalesDepth encUnary encUnary := by
  unfold allScalesDepth; fun_prop

private theorem computableInPolyTime_allScalesELog :
    ComputableInPolyTime (fun p : ℕ × ℕ => allScalesELog p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold allScalesELog allScalesDepth; fun_prop

private theorem computableInPolyTime_allScalesThresh :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => allScalesThresh p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold allScalesThresh
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
  have he' := computableInPolyTime_allScalesELog.comp (hm.prod (snd _ _))
  simpa only [Function.comp_def] using
    computableInPolyTime_stepMinK.comp ((hn.prod hm).prod he')

private theorem computableInPolyTime_allScalesStep :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        allScalesStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encBits)
        (encPair (encPair encUnary encBits) encBits)) encBool)
      (encPair (encPair encUnary encBits) encBits) := by
  unfold allScalesStep
  set encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encBits
  set encState := encPair (encPair encUnary encBits) encBits
  set encQ := encPair (encPair encPar encState) encBool
  have hcur : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.1.1) encQ encUnary := by fun_prop
  have hthrQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        2 * q.1.1.1.2) encQ encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        decide (q.1.2.1.1 ≤ 2 * q.1.1.1.2)) encQ encBool :=
    unary_le.comp (hcur.prod hthrQ)
  have hacc : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool => q.1.2)
      encQ encState := by fun_prop
  have hnQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.1.1.1.1) encQ encUnary := by fun_prop
  have heQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.1.1.1.2) encQ encUnary := by fun_prop
  have hxQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.1.2) encQ encBits := by fun_prop
  have hsQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.1.2) encQ encBits := by fun_prop
  have hoQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.2) encQ encBits := by fun_prop
  have hkQ : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.1.1 / 2) encQ encUnary := by fun_prop
  have hslQ := computableInPolyTime_stepExtSeedLen.comp ((hnQ.prod hkQ).prod heQ)
  have htakeQ := bitsTakeWithInput hsQ hslQ
  have hdropQ := bitsDropWithInput hsQ hslQ
  have hyQ := computableInPolyTime_stepExtBits.comp
    (((hnQ.prod hkQ).prod heQ).prod (hxQ.prod htakeQ))
  have hnewCur : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.1.1 - q.1.2.1.1 / 16) encQ encUnary := by fun_prop
  have hnewOut : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × Bool =>
        q.1.2.2 ++ stepExtBits q.1.1.1.1.1 (q.1.2.1.1 / 2) q.1.1.1.1.2 q.1.1.2
          (q.1.2.1.2.take (stepExtSeedLen q.1.1.1.1.1 (q.1.2.1.1 / 2) q.1.1.1.1.2)))
      encQ encBits := by
    simpa only [Function.comp_def] using bitsAppend hoQ hyQ
  convert ComputableInPolyTime.ite hcond hacc ((hnewCur.prod hdropQ).prod hnewOut) using 1
  funext q
  simp only [Function.comp_def, decide_eq_true_eq]

private theorem allScalesStep_inv (par : ((ℕ × ℕ) × ℕ) × List Bool) (m sLen : ℕ) :
    ∀ (r : ℕ) (st : (ℕ × List Bool) × List Bool),
      st.1.1 + st.2.length ≤ m → st.1.2.length ≤ sLen →
      let res := (List.replicate r true).foldl (allScalesStep par) st
      res.1.1 + res.2.length ≤ m ∧ res.1.2.length ≤ sLen := by
  intro r
  induction r with
  | zero => intro st h1 h2; exact ⟨h1, h2⟩
  | succ r ih =>
    intro st h1 h2
    rw [List.replicate_succ, List.foldl_cons]
    dsimp only [allScalesStep]
    split_ifs with hc
    · exact ih st h1 h2
    · apply ih
      · simp only [List.length_append, length_stepExtBits, Nat.div_div_eq_div_mul]; omega
      · rw [List.length_drop]; omega

private theorem allScalesStep_encState_le (par : ((ℕ × ℕ) × ℕ) × List Bool)
    (m : ℕ) (s : List Bool) (r : ℕ) :
    (encPair (encPair encUnary encBits) encBits
      ((List.replicate r true).foldl (allScalesStep par) ((m, s), []))).length ≤
      6 * m + 2 * s.length + 10 := by
  have hres := allScalesStep_inv par m s.length r ((m, s), []) (by simp) le_rfl
  simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
  omega

/-- **Polynomial-time certificate for `allScalesCondBits`**: computable in polynomial time
uniformly in unary `(n, m, eLog)` and bit strings `(x, s)`. -/
@[fun_prop]
theorem computableInPolyTime_allScalesCondBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        allScalesCondBits p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
      encBits := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  let encIn := encPair encP (encPair encBits encBits)
  let encPar := encPair (encPair (encPair encUnary encUnary) encUnary) encBits
  let encState := encPair (encPair encUnary encBits) encBits
  have hP : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1) encIn encP := fst _ _
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.1) encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.2) encIn encUnary := by fun_prop
  have he : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.2) encIn encUnary := by fun_prop
  have hx : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2.1) encIn encBits := by fun_prop
  have hs : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2.2) encIn encBits := by fun_prop
  have he' : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => allScalesELog p.1.1.2 p.1.2)
      encIn encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_allScalesELog.comp (hm.prod he)
  have hthr : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => allScalesThresh p.1.1.1 p.1.1.2 p.1.2)
      encIn encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_allScalesThresh.comp hP
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        (((p.1.1.1, allScalesELog p.1.1.2 p.1.2), allScalesThresh p.1.1.1 p.1.1.2 p.1.2), p.2.1))
      encIn encPar := ((hn.prod he').prod hthr).prod hx
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        List.replicate (allScalesDepth p.1.1.2) true) encIn encBits := by
    simpa only [Function.comp_def] using
      (bitsReplicate true).comp (computableInPolyTime_allScalesDepth.comp hm)
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        ((p.1.1.2, p.2.2), ([] : List Bool))) encIn encState :=
    (hm.prod hs).prod (const [])
  have hB : PolyBounded (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => (encIn p).length)
      (fun p => 6 * p.1.1.2 + 2 * p.2.2.length + 10) := by
    refine PolyBounded.of_forall_le 16 1 fun p => ?_
    have henc : (encIn p).length =
        2 * (2 * (2 * p.1.1.1 + 1 + p.1.1.2) + 1 + p.1.2) + 1 +
          (2 * p.2.1.length + 1 + p.2.2.length) := by
      simp [encIn, encP, encUnary_apply, encBits_apply]
    simp only [pow_one]
    omega
  have hfold := foldlWith (encA := encBool) (encL := encBits) (encP := encPar) (encB := encState)
    hpar hlist hinit computableInPolyTime_allScalesStep hB fun p i _ => by
      rw [List.take_replicate]
      exact allScalesStep_encState_le _ p.1.1.2 p.2.2 (min i (allScalesDepth p.1.1.2))
  exact hfold.snd'

/-- `allScalesSeedLen` is computable in polynomial time on unary `(n, m, eLog)`. -/
@[fun_prop]
theorem computableInPolyTime_allScalesSeedLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => allScalesSeedLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  set encP := encPair (encPair encUnary encUnary) encUnary
  set encPar := encPair (encPair encUnary encUnary) encUnary
  set encState := encPair encUnary encUnary
  let step : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ) → Bool → (ℕ × ℕ) := fun par acc _ =>
    if acc.1 ≤ 2 * par.2 then acc
    else (acc.1 - acc.1 / 16, acc.2 + stepExtSeedLen par.1.1 (acc.1 / 2) par.1.2)
  have hspec : ∀ (n m eLog k : ℕ),
      (List.replicate k true).foldl
        (step ((n, allScalesELog m eLog), allScalesThresh n m eLog)) (m, 0) =
        (levelCur n m eLog k, ∑ i ∈ Finset.range k, levelSeedLen n m eLog i) := by
    intro n m eLog k
    induction k with
    | zero => simp [levelCur]
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
      dsimp only [step]
      split_ifs with hc
      · ext
        · simp [levelCur, hc]
        · simp [levelSeedLen, hc]
      · ext
        · simp [levelCur, hc]
        · simp [levelSeedLen, hc]
  have hpar : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        ((p.1.1, allScalesELog p.1.2 p.2), allScalesThresh p.1.1 p.1.2 p.2)) encP encPar := by
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
    have he : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary := by fun_prop
    exact (hn.prod (computableInPolyTime_allScalesELog.comp (hm.prod he))).prod
      computableInPolyTime_allScalesThresh
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => List.replicate (allScalesDepth p.1.2) true) encP encBits := by
    have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
    exact (bitsReplicate true).comp (computableInPolyTime_allScalesDepth.comp hm)
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.2, 0)) encP encState := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => step q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encState) encBool) encState := by
    unfold step
    set encQ := encPair (encPair encPar encState) encBool
    have hcur : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.2.1)
        encQ encUnary := by fun_prop
    have hthr : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => 2 * q.1.1.2)
        encQ encUnary := by fun_prop
    have hcond := unary_le.comp (hcur.prod hthr)
    have hacc : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.2)
        encQ encState := by fun_prop
    have hnQ : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.1.1.1)
        encQ encUnary := by fun_prop
    have heQ : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.1.1.2)
        encQ encUnary := by fun_prop
    have hkQ : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.2.1 / 2)
        encQ encUnary := by fun_prop
    have hsumQ : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.2.2)
        encQ encUnary := by fun_prop
    have hslQ := computableInPolyTime_stepExtSeedLen.comp ((hnQ.prod hkQ).prod heQ)
    have hnewCur : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × Bool => q.1.2.1 - q.1.2.1 / 16) encQ encUnary := by
      fun_prop
    convert ComputableInPolyTime.ite hcond hacc (hnewCur.prod (unary_add' hsumQ hslQ)) using 1
    funext q
    simp only [Function.comp_def, decide_eq_true_eq]
  obtain ⟨boundS, hboundS_pb, hboundS_le⟩ := computableInPolyTime_stepExtSeedLen.polyBounded
  obtain ⟨cS, dS, hS_bound⟩ := polynomiallyBounded_iff_le.mp hboundS_pb
  have hlevel_poly (p : (ℕ × ℕ) × ℕ) (j : ℕ) :
      levelSeedLen p.1.1 p.1.2 p.2 j ≤ cS * (300 * ((encP p).length + 1)) ^ dS := by
    unfold levelSeedLen
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · have h1 := (hboundS_le ((p.1.1, levelCur p.1.1 p.1.2 p.2 j / 2),
        allScalesELog p.1.2 p.2)).trans (hS_bound _)
      have henc_p : (encP p).length = 2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2 := by
        simp [encP, encUnary_apply]
      have henc_q :
          (encP ((p.1.1, levelCur p.1.1 p.1.2 p.2 j / 2), allScalesELog p.1.2 p.2)).length =
          2 * (2 * p.1.1 + 1 + levelCur p.1.1 p.1.2 p.2 j / 2) + 1 + allScalesELog p.1.2 p.2 := by
        simp [encP, encUnary_apply]
      have hcur_le : levelCur p.1.1 p.1.2 p.2 j / 2 ≤ p.1.2 :=
        (Nat.div_le_self _ _).trans (levelCur_le_m ..)
      have hclog_le (x : ℕ) : Nat.clog 2 x ≤ x := by
        rw [Nat.clog_le_iff_le_pow (by decide)]; exact Nat.lt_two_pow_self.le
      have he'_le : allScalesELog p.1.2 p.2 ≤ p.2 + 8 * (24 * (p.1.2 + 3)) + 10 := by
        unfold allScalesELog allScalesDepth
        have h1 := hclog_le (p.1.2 + 2)
        have h2 := hclog_le (8 * (24 * (Nat.clog 2 (p.1.2 + 2) + 1)) + 8)
        omega
      have hq_le :
          (encP ((p.1.1, levelCur p.1.1 p.1.2 p.2 j / 2), allScalesELog p.1.2 p.2)).length + 1 ≤
            300 * ((encP p).length + 1) := by omega
      exact h1.trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hq_le dS))
  have hB : PolyBounded (fun p : (ℕ × ℕ) × ℕ => (encP p).length)
      (fun p => 2 * p.1.2 + 1 +
        allScalesDepth p.1.2 * (cS * (300 * ((encP p).length + 1)) ^ dS)) := by
    refine PolyBounded.of_forall_le (72 * cS * 300 ^ dS + 10) (dS + 1) fun p => ?_
    have henc : (encP p).length = 2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2 := by
      simp [encP, encUnary_apply]
    set N := (encP p).length
    have hR : allScalesDepth p.1.2 ≤ 72 * (N + 1) := by
      unfold allScalesDepth
      have : Nat.clog 2 (p.1.2 + 2) ≤ p.1.2 + 2 := by
        rw [Nat.clog_le_iff_le_pow (by decide)]; exact Nat.lt_two_pow_self.le
      omega
    have hlin : 2 * p.1.2 + 1 ≤ 10 * (N + 1) ^ (dS + 1) := by
      have : N + 1 ≤ (N + 1) ^ (dS + 1) := Nat.le_self_pow (Nat.succ_ne_zero dS) _
      omega
    have hmul : allScalesDepth p.1.2 * (cS * (300 * (N + 1)) ^ dS) ≤
        72 * cS * 300 ^ dS * (N + 1) ^ (dS + 1) := by
      calc allScalesDepth p.1.2 * (cS * (300 * (N + 1)) ^ dS)
          ≤ (72 * (N + 1)) * (cS * (300 ^ dS * (N + 1) ^ dS)) := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ hR
        _ = 72 * cS * 300 ^ dS * ((N + 1) ^ dS * (N + 1)) := by ring
        _ = 72 * cS * 300 ^ dS * (N + 1) ^ (dS + 1) := by rw [pow_succ]
    calc 2 * p.1.2 + 1 + allScalesDepth p.1.2 * (cS * (300 * (N + 1)) ^ dS)
        ≤ 10 * (N + 1) ^ (dS + 1) + 72 * cS * 300 ^ dS * (N + 1) ^ (dS + 1) :=
          Nat.add_le_add hlin hmul
      _ = (72 * cS * 300 ^ dS + 10) * (N + 1) ^ (dS + 1) := by ring
  have hfold := foldlWith (encA := encBool) (encL := encBits) (encP := encPar) (encB := encState)
    hpar hlist hinit hstep hB (by
      intro p i _
      have htake : (List.replicate (allScalesDepth p.1.2) true).take i =
          List.replicate (min i (allScalesDepth p.1.2)) true := List.take_replicate
      rw [htake, hspec]
      simp only [encState, length_encPair, encUnary_apply, List.length_replicate]
      have hcur : levelCur p.1.1 p.1.2 p.2 (min i (allScalesDepth p.1.2)) ≤ p.1.2 :=
        levelCur_le_m ..
      have hsum : ∑ j ∈ Finset.range (min i (allScalesDepth p.1.2)),
          levelSeedLen p.1.1 p.1.2 p.2 j ≤
          allScalesDepth p.1.2 * (cS * (300 * ((encP p).length + 1)) ^ dS) := by
        calc ∑ j ∈ Finset.range (min i (allScalesDepth p.1.2)), levelSeedLen p.1.1 p.1.2 p.2 j
            ≤ ∑ _j ∈ Finset.range (min i (allScalesDepth p.1.2)),
                (cS * (300 * ((encP p).length + 1)) ^ dS) :=
              Finset.sum_le_sum fun j _ => hlevel_poly p j
          _ = min i (allScalesDepth p.1.2) * (cS * (300 * ((encP p).length + 1)) ^ dS) := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ allScalesDepth p.1.2 * (cS * (300 * ((encP p).length + 1)) ^ dS) :=
              Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      omega)
  convert hfold.snd' using 1
  funext p
  simp only [hspec, allScalesSeedLen, tailSeedLen, Finset.range_eq_Ico]

/-- `allScalesLoss` is computable in polynomial time on unary `(n, m, eLog)`. -/
@[fun_prop]
theorem computableInPolyTime_allScalesLoss :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => allScalesLoss p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold allScalesLoss
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
  have he : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary := by fun_prop
  have hthr := computableInPolyTime_allScalesThresh
  have hdep := computableInPolyTime_allScalesDepth.comp hm
  have he' := computableInPolyTime_allScalesELog.comp (hm.prod he)
  exact unary_add' (unary_mul' (const 2) hthr) (unary_mul' hdep (unary_add' he' (const 2)))

end CslibFrontier.Probability.Extractor
