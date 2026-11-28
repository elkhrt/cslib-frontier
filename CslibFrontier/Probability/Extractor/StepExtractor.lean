module

public import CslibFrontier.Probability.Extractor.CondenserCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-2 Polynomial-Time Strong Seeded Extractor (`stepExt`)

Constructs a depth-2 strong seeded extractor `stepExt` combining two GUV condensers and two
polynomial-time Trevisan extractors (`GUV₁ → split 3/4 : 1/4 → GUV₂ + Trev₂ → Trev₁`).
From any `k`-source on `{0, 1}^n` with `k ≥ stepMinK n m eLog`, `stepExt` extracts `k / 8` bits
with error `≤ 2 ^ (-eLog)` using seed length `O(log n + log k + (log log k + eLog)²)`.

## Main definitions

* `CslibFrontier.Probability.Extractor.stepExtSeedLen`, `stepMinK`: seed length and entropy
  threshold.
* `CslibFrontier.Probability.Extractor.stepExt`, `stepExtBits`: mathematical and bit-list depth-2
  extractor.

## Main results

* `CslibFrontier.Probability.Extractor.isStrongExtractor_stepExt`: strong extraction guarantee.
* `CslibFrontier.Probability.Extractor.stepExtBits_ofFn`, `computableInPolyTime_stepExtBits`: exact
  agreement and polynomial-time certificate.
* `CslibFrontier.Probability.Extractor.stepExtSeedLen_le_bound`: explicit seed-length upper bound.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-- Left half length `L_left = 3 * L₁ / 4` after `GUV₁` in `stepExt`. -/
@[expose] def stepLeftLen (n k eLog : ℕ) : ℕ :=
  3 * guvStdOutLen n k (eLog + 4) / 4

/-- Right half length `L_right = L₁ - L_left` after `GUV₁` in `stepExt`. -/
@[expose] def stepRightLen (n k eLog : ℕ) : ℕ :=
  guvStdOutLen n k (eLog + 4) - stepLeftLen n k eLog

/-- Intermediate seed length `d₁` of `Trev₁` in `stepExt`. -/
@[expose] def stepD1 (n k eLog : ℕ) : ℕ :=
  trevStdSeedLen (stepLeftLen n k eLog) (k / 8) (eLog + 4)

/-- Min-entropy required by `Trev₂` in `stepExt`. -/
@[expose] def stepKT2 (n k eLog : ℕ) : ℕ :=
  let d₁ := stepD1 n k eLog
  4 * d₁ + 3 * (Nat.clog 2 (d₁ + 2) + (eLog + 4)) + 4

/-- Target min-entropy `k₂_cap` for `GUV₂` in `stepExt`. -/
@[expose] def stepK2Cap (n k eLog : ℕ) : ℕ :=
  let lr := stepRightLen n k eLog
  let kt := stepKT2 n k eLog
  let A := Nat.clog 2 (lr + 2) + Nat.clog 2 (kt + 2) + (eLog + 4) + 32
  2 * kt + 200 * A

/-- Output length `L₂` of `GUV₂` in `stepExt`. -/
@[expose] def stepL2 (n k eLog : ℕ) : ℕ :=
  guvStdOutLen (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4)

/-- Seed length of `stepExt` at `(n, k, eLog)`: `w₁ + (w₂ + d₂)`. -/
@[expose] def stepExtSeedLen (n k eLog : ℕ) : ℕ :=
  guvStdW n k (eLog + 4) +
    (guvStdW (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4) +
      trevStdSeedLen (stepL2 n k eLog) (stepD1 n k eLog) (eLog + 4))

/-- Uniform sufficient min-entropy threshold `stepMinK n m eLog` covering all `k ≤ m`. -/
@[expose] def stepMinK (n m eLog : ℕ) : ℕ :=
  let e₁ := eLog + 4
  let u₁Max := Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8
  let uT1Max := 1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * e₁
  let d₁Max := 576 * uT1Max ^ 2
  let kT2Max := 4 * d₁Max + 3 * (Nat.clog 2 (d₁Max + 2) + e₁) + 4
  let A₂Max := Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2Max + 2) + e₁ + 32
  let k₂Max := 2 * kT2Max + 200 * A₂Max
  max 128 (40 * (60 * u₁Max + 4 * e₁ + 8) + 6 * k₂Max)

theorem stepLeft_add_right (n k eLog : ℕ) :
    stepLeftLen n k eLog + stepRightLen n k eLog = guvStdOutLen n k (eLog + 4) := by
  have hle : stepLeftLen n k eLog ≤ guvStdOutLen n k (eLog + 4) := by
    unfold stepLeftLen; omega
  unfold stepRightLen; omega

/-- Executable bit-list realization of `stepExt`. -/
@[expose] def stepExtBits (n k eLog : ℕ) (x s : List Bool) : List Bool :=
  let e₁ := eLog + 4
  let w₁ := guvStdW n k e₁
  let lr := stepRightLen n k eLog
  let k₂ := stepK2Cap n k eLog
  let w₂ := guvStdW lr k₂ e₁
  let ll := stepLeftLen n k eLog
  let d₁ := stepD1 n k eLog
  let l₂ := stepL2 n k eLog
  let sA := s.take w₁
  let sRem := s.drop w₁
  let sB := sRem.take w₂
  let sC := sRem.drop w₂
  let c₁ := guvStdBits n k e₁ x sA
  let x₁ := c₁.take ll
  let x₂ := c₁.drop ll
  let c₂ := guvStdBits lr k₂ e₁ x₂ sB
  let s₁ := trevStdBits l₂ d₁ e₁ c₂ sC
  trevStdBits ll (k / 8) e₁ x₁ s₁

theorem length_stepExtBits (n k eLog : ℕ) (x s : List Bool) :
    (stepExtBits n k eLog x s).length = k / 8 := by
  simp [stepExtBits, length_trevStdBits]

/-- Mathematical depth-2 strong seeded extractor `stepExt`. -/
@[expose] noncomputable def stepExt (n k eLog : ℕ) (hk : 8 ≤ k)
    (x : BitString n) (s : BitString (stepExtSeedLen n k eLog)) : BitString (k / 8) :=
  let e₁ := eLog + 4
  let w₁ := guvStdW n k e₁
  let lr := stepRightLen n k eLog
  let k₂ := stepK2Cap n k eLog
  let w₂ := guvStdW lr k₂ e₁
  let ll := stepLeftLen n k eLog
  let d₁ := stepD1 n k eLog
  let l₂ := stepL2 n k eLog
  let sp1 := splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ e₁) s
  let sp2 := splitEquiv w₂ (trevStdSeedLen l₂ d₁ e₁) sp1.2
  let c₁ := guvStd n k e₁ x sp1.1
  let c₁' : BitString (ll + lr) := c₁ ∘ finCongr (stepLeft_add_right n k eLog)
  let xpair := splitEquiv ll lr c₁'
  let c₂ := guvStd lr k₂ e₁ xpair.2 sp2.1
  let s₁ := trevStd l₂ d₁ e₁ (trevStdSeedLen_pos _ _ _) c₂ sp2.2
  trevStd ll (k / 8) e₁ (Nat.div_pos hk (by decide)) xpair.1 s₁

theorem stepExtBits_ofFn (n k eLog : ℕ) (hk : 8 ≤ k)
    (x : BitString n) (s : BitString (stepExtSeedLen n k eLog)) :
    stepExtBits n k eLog (List.ofFn x) (List.ofFn s) =
      List.ofFn (stepExt n k eLog hk x s) := by
  let w₁ := guvStdW n k (eLog + 4)
  let lr := stepRightLen n k eLog
  let k₂ := stepK2Cap n k eLog
  let w₂ := guvStdW lr k₂ (eLog + 4)
  let ll := stepLeftLen n k eLog
  let d₁ := stepD1 n k eLog
  let l₂ := stepL2 n k eLog
  let s' : BitString (w₁ + (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4))) := s
  have hsA : (List.ofFn s').take w₁ =
      List.ofFn (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').1 :=
    (ofFn_splitEquiv_fst s').symm
  have hsRem : (List.ofFn s').drop w₁ =
      List.ofFn (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2 :=
    (ofFn_splitEquiv_snd s').symm
  have hsB : ((List.ofFn s').drop w₁).take w₂ =
      List.ofFn (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
        (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).1 := by
    rw [hsRem, ofFn_splitEquiv_fst]
  have hsC : ((List.ofFn s').drop w₁).drop w₂ =
      List.ofFn (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
        (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).2 := by
    rw [hsRem]
    exact (ofFn_splitEquiv_snd _).symm
  have hd1_pos : 0 < d₁ := trevStdSeedLen_pos ll (k / 8) (eLog + 4)
  let c₁ := guvStd n k (eLog + 4) x (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').1
  let c₁' : BitString (ll + lr) := c₁ ∘ finCongr (stepLeft_add_right n k eLog)
  have hc₁_eq : List.ofFn c₁ = List.ofFn c₁' := by
    apply List.ext_getElem (by simp [stepLeft_add_right, ll, lr])
    intro i hi hi'; simp [c₁']
  have h1 : guvStdBits n k (eLog + 4) (List.ofFn x) ((List.ofFn s').take w₁) = List.ofFn c₁' := by
    rw [hsA, guvStdBits_ofFn, hc₁_eq]
  have h2 : guvStdBits lr k₂ (eLog + 4) ((List.ofFn c₁').drop ll)
        (((List.ofFn s').drop w₁).take w₂) =
      List.ofFn (guvStd lr k₂ (eLog + 4) (splitEquiv ll lr c₁').2
        (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
          (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).1) := by
    rw [← ofFn_splitEquiv_snd c₁', hsB, guvStdBits_ofFn]
  have h3 : trevStdBits l₂ d₁ (eLog + 4)
        (List.ofFn (guvStd lr k₂ (eLog + 4) (splitEquiv ll lr c₁').2
          (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
            (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).1))
        (((List.ofFn s').drop w₁).drop w₂) =
      List.ofFn (trevStd l₂ d₁ (eLog + 4) hd1_pos
        (guvStd lr k₂ (eLog + 4) (splitEquiv ll lr c₁').2
          (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
            (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).1)
        (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
          (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).2) := by
    rw [hsC]
    exact trevStdBits_ofFn l₂ d₁ (eLog + 4) hd1_pos _ _
  have h4 : trevStdBits ll (k / 8) (eLog + 4) ((List.ofFn c₁').take ll)
      (List.ofFn (trevStd l₂ d₁ (eLog + 4) hd1_pos
        (guvStd lr k₂ (eLog + 4) (splitEquiv ll lr c₁').2
          (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
            (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).1)
        (splitEquiv w₂ (trevStdSeedLen l₂ d₁ (eLog + 4))
          (splitEquiv w₁ (w₂ + trevStdSeedLen l₂ d₁ (eLog + 4)) s').2).2)) =
      List.ofFn (stepExt n k eLog hk x s) := by
    rw [← ofFn_splitEquiv_fst c₁']
    exact trevStdBits_ofFn ll (k / 8) (eLog + 4) (Nat.div_pos hk (by decide)) _ _
  calc stepExtBits n k eLog (List.ofFn x) (List.ofFn s)
      = trevStdBits ll (k / 8) (eLog + 4)
          ((guvStdBits n k (eLog + 4) (List.ofFn x) ((List.ofFn s').take w₁)).take ll)
          (trevStdBits l₂ d₁ (eLog + 4)
            (guvStdBits lr k₂ (eLog + 4)
              ((guvStdBits n k (eLog + 4) (List.ofFn x) ((List.ofFn s').take w₁)).drop ll)
              (((List.ofFn s').drop w₁).take w₂))
            (((List.ofFn s').drop w₁).drop w₂)) := rfl
    _ = _ := by rw [h1, h2, h3, h4]

private theorem clog_two_le_quarter {A : ℕ} (hA : 32 ≤ A) : Nat.clog 2 A ≤ A / 4 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  set q := A / 4
  have hq : 8 ≤ q := by omega
  have hA_le : A ≤ 4 * q + 3 := by omega
  have hpow : ∀ t : ℕ, 8 ≤ t → 4 * t + 3 ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (show 8 ≤ t + 1 from ht) with h8 | hgt
      · have ht7 : t = 7 := by omega
        subst ht7; decide
      · have ih' := ih (by omega)
        rw [pow_succ]
        omega
  exact hA_le.trans (hpow q hq)

private theorem guvStdU_stepK2Cap_le (n k eLog : ℕ) :
    guvStdU (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4) ≤
      2 * (Nat.clog 2 (stepRightLen n k eLog + 2) + Nat.clog 2 (stepKT2 n k eLog + 2) +
        (eLog + 4) + 32) := by
  set lr := stepRightLen n k eLog
  set kt := stepKT2 n k eLog
  set A := Nat.clog 2 (lr + 2) + Nat.clog 2 (kt + 2) + (eLog + 4) + 32
  have hA32 : 32 ≤ A := by omega
  have hclog_k2 : Nat.clog 2 (stepK2Cap n k eLog + 2) ≤ 8 + Nat.clog 2 (kt + 2) + Nat.clog 2 A := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hkt : kt + 2 ≤ 2 ^ Nat.clog 2 (kt + 2) := Nat.le_pow_clog (by decide) _
    have hAp : A ≤ 2 ^ Nat.clog 2 A := Nat.le_pow_clog (by decide) _
    have h1 : 2 * kt ≤ 2 * ((kt + 2) * A) := by nlinarith
    have h2 : 200 * A ≤ 200 * ((kt + 2) * A) := by nlinarith
    have h3 : 2 ≤ 2 * ((kt + 2) * A) := by nlinarith
    have hprod : stepK2Cap n k eLog + 2 ≤ 256 * ((kt + 2) * A) := by
      change 2 * kt + 200 * A + 2 ≤ 256 * ((kt + 2) * A)
      linarith
    calc stepK2Cap n k eLog + 2 ≤ 256 * ((kt + 2) * A) := hprod
      _ ≤ 2 ^ 8 * (2 ^ Nat.clog 2 (kt + 2) * 2 ^ Nat.clog 2 A) := by
          rw [show (256 : ℕ) = 2 ^ 8 by decide]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hkt hAp)
      _ = 2 ^ (8 + Nat.clog 2 (kt + 2) + Nat.clog 2 A) := by
          rw [← pow_add, ← pow_add, add_assoc]
  have hq := clog_two_le_quarter hA32
  rw [guvStdU_eq_sum]
  omega

private theorem stepK2Cap_sub_ge (n k eLog : ℕ) :
    (stepKT2 n k eLog : ℝ) ≤
      (stepK2Cap n k eLog : ℝ) -
        (guvStdB (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4) : ℝ) -
        3 * ((eLog + 4 : ℕ) : ℝ) - 5 := by
  let lr := stepRightLen n k eLog
  let kt := stepKT2 n k eLog
  let A := Nat.clog 2 (lr + 2) + Nat.clog 2 (kt + 2) + (eLog + 4) + 32
  have hu2 : guvStdU lr (stepK2Cap n k eLog) (eLog + 4) ≤ 2 * A := guvStdU_stepK2Cap_le n k eLog
  have hw2 := guvStdW_le lr (stepK2Cap n k eLog) (eLog + 4)
  have hb2 : guvStdB lr (stepK2Cap n k eLog) (eLog + 4) ≤ 120 * A := by
    have := guvStdB_le_guvStdW lr (stepK2Cap n k eLog) (eLog + 4); omega
  have he1 : eLog + 4 ≤ A := by dsimp only [A]; omega
  have hk2_def : stepK2Cap n k eLog = 2 * kt + 200 * A := rfl
  have hnat : kt + guvStdB lr (stepK2Cap n k eLog) (eLog + 4) + 3 * (eLog + 4) + 5 ≤
      stepK2Cap n k eLog := by omega
  have hreal : (kt : ℝ) + (guvStdB lr (stepK2Cap n k eLog) (eLog + 4) : ℝ) +
      3 * ((eLog + 4 : ℕ) : ℝ) + 5 ≤ (stepK2Cap n k eLog : ℝ) := by exact_mod_cast hnat
  linarith

private theorem stepK2Cap_le_max {n k m eLog : ℕ} (hkm : k ≤ m) :
    stepD1 n k eLog ≤
        576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4)) ^ 2 ∧
      stepKT2 n k eLog ≤
        4 * (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4)) ^ 2) +
          3 * (Nat.clog 2 (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
            2 * (eLog + 4)) ^ 2 + 2) + (eLog + 4)) + 4 ∧
      stepK2Cap n k eLog ≤
        2 * (4 * (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
            2 * (eLog + 4)) ^ 2) +
            3 * (Nat.clog 2 (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
              2 * (eLog + 4)) ^ 2 + 2) + (eLog + 4)) + 4) +
          200 * (Nat.clog 2 (2 * m + 2) +
            Nat.clog 2 (4 * (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
              2 * (eLog + 4)) ^ 2) +
              3 * (Nat.clog 2 (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
                2 * (eLog + 4)) ^ 2 + 2) + (eLog + 4)) + 4 + 2) + (eLog + 4) + 32) := by
  have hL1 : guvStdOutLen n k (eLog + 4) ≤ 2 * m := by
    have := guvStdOutLen_le n k (eLog + 4); omega
  have hlr_sum := stepLeft_add_right n k eLog
  have hll : stepLeftLen n k eLog ≤ 2 * m := by omega
  have hlr : stepRightLen n k eLog ≤ 2 * m := by omega
  have huT1 : trevStdU (stepLeftLen n k eLog) (k / 8) (eLog + 4) ≤
      1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4) := by
    rw [trevStdU_eq_sum]
    have h1 := Nat.clog_mono_right 2 (show stepLeftLen n k eLog + 2 ≤ 2 * m + 2 by omega)
    have h2 := Nat.clog_mono_right 2 (show k / 8 + 2 ≤ m + 2 by omega)
    omega
  set d₁M := 576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4)) ^ 2
  have hd1 : stepD1 n k eLog ≤ d₁M :=
    (trevStdSeedLen_le _ _ _).trans (Nat.mul_le_mul_left 576 (Nat.pow_le_pow_left huT1 2))
  set kT2M := 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + (eLog + 4)) + 4
  have hkt : stepKT2 n k eLog ≤ kT2M := by
    have hcl := Nat.clog_mono_right 2 (show stepD1 n k eLog + 2 ≤ d₁M + 2 by omega)
    unfold stepKT2; dsimp only; omega
  have hk2 : stepK2Cap n k eLog ≤
      2 * kT2M + 200 * (Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + (eLog + 4) + 32) := by
    have hc1 := Nat.clog_mono_right 2 (show stepRightLen n k eLog + 2 ≤ 2 * m + 2 by omega)
    have hc2 := Nat.clog_mono_right 2 (show stepKT2 n k eLog + 2 ≤ kT2M + 2 by omega)
    unfold stepK2Cap; dsimp only; omega
  exact ⟨hd1, hkt, hk2⟩

theorem stepMinK_ge_128 (n m eLog : ℕ) : 128 ≤ stepMinK n m eLog := by
  unfold stepMinK; dsimp only; exact le_max_left _ _

private theorem dist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : PMF α) : dist (p.map e) (q.map e) = dist p q := by
  apply le_antisymm (dist_map_le p q e)
  have hp : ∀ r : PMF α, (r.map e).map e.symm = r := fun r => by
    rw [PMF.map_comp]; simp [PMF.map_id]
  conv_lhs => rw [← hp p, ← hp q]
  exact dist_map_le (p.map e) (q.map e) e.symm

private theorem isStrongExtractor_reparam {X S₁ S₂ Y : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype Y] [Nonempty S₁] [Nonempty S₂] [Nonempty Y]
    {ext₁ : X → S₁ → Y} {ext₂ : X → S₂ → Y} {k ε : ℝ}
    (eS : S₁ ≃ S₂) (hfg : ∀ x s, ext₁ x s = ext₂ x (eS s))
    (h : IsStrongExtractor ext₂ k ε) : IsStrongExtractor ext₁ k ε := by
  intro src hsrc
  have hres := h src hsrc
  let eAll := eS.prodCongr (Equiv.refl Y)
  have hm1 : (src.bind fun x => (PMF.uniformOfFintype S₁).map fun s => (s, ext₁ x s)).map eAll =
      src.bind fun x => (PMF.uniformOfFintype S₂).map fun s => (s, ext₂ x s) := by
    rw [PMF.map_bind]
    refine congrArg (PMF.bind src) (funext fun x => ?_)
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype S₁)) (funext fun s => ?_)
    exact Prod.ext rfl (hfg x s)
  have hm2 : (PMF.uniformOfFintype (S₁ × Y)).map eAll = PMF.uniformOfFintype (S₂ × Y) :=
    uniformOfFintype_map_equiv eAll
  rw [← dist_map_equiv eAll, hm1, hm2]
  exact hres

private theorem isStrongExtractor_reparam_dom {X₁ X₂ S Y : Type*}
    [Fintype S] [Fintype Y] [Nonempty S] [Nonempty Y]
    {ext₁ : X₁ → S → Y} {ext₂ : X₂ → S → Y} {k ε : ℝ}
    (eX : X₁ ≃ X₂) (hfg : ∀ x s, ext₁ x s = ext₂ (eX x) s)
    (h : IsStrongExtractor ext₂ k ε) : IsStrongExtractor ext₁ k ε := by
  intro src hsrc
  have hmap : k ≤ minEntropy (src.map eX) := by
    rw [le_minEntropy_iff] at hsrc ⊢
    intro y
    have hy : (src.map eX) y = src (eX.symm y) := by
      rw [PMF.map_apply, tsum_eq_single (eX.symm y)]
      · simp
      · intro x hx
        rw [ite_eq_right fun h' => hx (by rw [h', Equiv.symm_apply_apply])]
    rw [hy]
    exact hsrc (eX.symm y)
  have hres := h (src.map eX) hmap
  have heq : (src.bind fun x => (PMF.uniformOfFintype S).map fun s => (s, ext₁ x s)) =
      (src.map eX).bind fun y => (PMF.uniformOfFintype S).map fun s => (s, ext₂ y s) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind src) (funext fun x => ?_)
    refine congrArg (PMF.map · (PMF.uniformOfFintype S)) (funext fun s => ?_)
    exact Prod.ext rfl (hfg x s)
  rw [heq]
  exact hres

private theorem stepK2Cap_bound_of_stepMinK {n k m eLog : ℕ}
    (hk_lo : stepMinK n m eLog ≤ k) (hkm : k ≤ m) :
    40 * (guvStdB n k (eLog + 4) + 4 * (eLog + 4) + 8) + 6 * stepK2Cap n k eLog ≤ k := by
  have hu1_le : guvStdU n k (eLog + 4) ≤
      Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + (eLog + 4) + 8 := by
    rw [guvStdU_eq_sum]
    have := Nat.clog_mono_right 2 (show k + 2 ≤ m + 2 by omega)
    omega
  have hb1_le : guvStdB n k (eLog + 4) ≤
      60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + (eLog + 4) + 8) := by
    have := guvStdW_le n k (eLog + 4)
    have := guvStdB_le_guvStdW n k (eLog + 4); omega
  have hk2_le := (stepK2Cap_le_max (n := n) (eLog := eLog) hkm).2.2
  have hmax : 40 * (60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + (eLog + 4) + 8) +
      4 * (eLog + 4) + 8) + 6 * (2 * (4 * (576 * (1 + Nat.clog 2 (2 * m + 2) +
        2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4)) ^ 2) +
        3 * (Nat.clog 2 (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
          2 * (eLog + 4)) ^ 2 + 2) + (eLog + 4)) + 4) +
        200 * (Nat.clog 2 (2 * m + 2) +
          Nat.clog 2 (4 * (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
            2 * (eLog + 4)) ^ 2) +
            3 * (Nat.clog 2 (576 * (1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) +
              2 * (eLog + 4)) ^ 2 + 2) + (eLog + 4)) + 4 + 2) + (eLog + 4) + 32)) ≤ k := by
    unfold stepMinK at hk_lo
    dsimp only at hk_lo
    exact le_trans (le_max_right _ _) hk_lo
  omega

/-- **Strong extraction theorem for `stepExt`**: for every `k` with `stepMinK n m eLog ≤ k ≤ m`,
`stepExt n k eLog` is a strong `(k, 2 ^ (-eLog))`-extractor outputting `k / 8` bits. -/
theorem isStrongExtractor_stepExt {n k m eLog : ℕ} (hk_lo : stepMinK n m eLog ≤ k)
    (hkm : k ≤ m) :
    IsStrongExtractor (stepExt n k eLog (by have := stepMinK_ge_128 n m eLog; omega))
      (k : ℝ) ((2 : ℝ) ^ (-(eLog : ℤ))) := by
  have he₁ : 1 ≤ eLog + 4 := by omega
  have hk128 : 128 ≤ k := (stepMinK_ge_128 n m eLog).trans hk_lo
  have hk8 : 8 ≤ k := by omega
  let w₁ := guvStdW n k (eLog + 4)
  let lr := stepRightLen n k eLog
  let k₂ := stepK2Cap n k eLog
  let w₂ := guvStdW lr k₂ (eLog + 4)
  let ll := stepLeftLen n k eLog
  let d₁ := stepD1 n k eLog
  let l₂ := stepL2 n k eLog
  let d₂ := trevStdSeedLen l₂ d₁ (eLog + 4)
  have hd1_pos : 0 < d₁ := trevStdSeedLen_pos ll (k / 8) (eLog + 4)
  let ε₁ : ℝ := (2 : ℝ) ^ (-((eLog + 4 : ℕ) : ℤ))
  have h40_le : 40 * (guvStdB n k (eLog + 4) + 4 * (eLog + 4) + 8) + 6 * k₂ ≤ k :=
    stepK2Cap_bound_of_stepMinK hk_lo hkm
  have hk2_lo : (eLog + 4) + 2 ≤ k₂ := by
    change (eLog + 4) + 2 ≤ 2 * stepKT2 n k eLog +
      200 * (Nat.clog 2 (lr + 2) + Nat.clog 2 (stepKT2 n k eLog + 2) + (eLog + 4) + 32)
    omega
  have hk_lo_guv1 : (eLog + 4) + 2 ≤ k := by omega
  have htrev2 : IsStrongExtractor (trevStd l₂ d₁ (eLog + 4) hd1_pos)
      ((k₂ : ℝ) - (guvStdB lr k₂ (eLog + 4) : ℝ) - 2 * ((eLog + 4 : ℕ) : ℝ) - 5 -
        ((eLog + 4 : ℕ) : ℝ)) ε₁ := by
    refine isStrongExtractor_trevStd hd1_pos ?_
    have hcap : (stepKT2 n k eLog : ℝ) ≤
        (k₂ : ℝ) - (guvStdB lr k₂ (eLog + 4) : ℝ) - 3 * ((eLog + 4 : ℕ) : ℝ) - 5 :=
      stepK2Cap_sub_ge n k eLog
    have hkt : (stepKT2 n k eLog : ℝ) =
        4 * (d₁ : ℝ) + 3 * ((Nat.clog 2 (d₁ + 2) : ℝ) + ((eLog + 4 : ℕ) : ℝ)) + 4 := by
      have : stepKT2 n k eLog = 4 * d₁ + 3 * (Nat.clog 2 (d₁ + 2) + (eLog + 4)) + 4 := rfl
      rw [this]; push_cast; ring
    change 4 * (d₁ : ℝ) + 3 * ((Nat.clog 2 (d₁ + 2) : ℝ) + ((eLog + 4 : ℕ) : ℝ)) + 2 ≤ _
    linarith
  have hguvTrev2 : IsStrongExtractor
      (fun (x₂ : BitString lr) (s : BitString w₂ × BitString d₂) =>
        trevStd l₂ d₁ (eLog + 4) hd1_pos (guvStd lr k₂ (eLog + 4) x₂ s.1) s.2)
      (k₂ : ℝ) (3 * ε₁ + ε₁) :=
    isStrongExtractor_comp_cond (e₁ := eLog + 4) (by positivity)
      (fun src hsrc => isSource_guvStd he₁ hk2_lo src hsrc) htrev2
  let k_mid : ℝ := (k : ℝ) - (guvStdB n k (eLog + 4) : ℝ) - 2 * ((eLog + 4 : ℕ) : ℝ) - 5 -
    ((eLog + 4 : ℕ) : ℝ)
  have hL1_le : 19 * guvStdOutLen n k (eLog + 4) ≤ 20 * k := guvStdOutLen_le n k (eLog + 4)
  have hll_le : (ll : ℝ) ≤ (15 / 19 : ℝ) * (k : ℝ) := by
    have hnat : 19 * ll ≤ 15 * k := by
      change 19 * (3 * guvStdOutLen n k (eLog + 4) / 4) ≤ 15 * k
      omega
    have hr : 19 * (ll : ℝ) ≤ 15 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hlr_le : (lr : ℝ) ≤ (5 / 19 : ℝ) * (k : ℝ) + 1 := by
    have hnat : 19 * lr ≤ 5 * k + 19 := by
      have hsum := stepLeft_add_right n k eLog
      have hll_def : stepLeftLen n k eLog = 3 * guvStdOutLen n k (eLog + 4) / 4 := rfl
      omega
    have hr : 19 * (lr : ℝ) ≤ 5 * (k : ℝ) + 19 := by exact_mod_cast hnat
    linarith
  have hclog_k_le : Nat.clog 2 (k / 8 + 2) ≤ guvStdB n k (eLog + 4) := by
    have h1 : Nat.clog 2 (k / 8 + 2) ≤ Nat.clog 2 (k + 2) := Nat.clog_mono_right 2 (by omega)
    have h2 : guvStdU n k (eLog + 4) ≤ guvStdB n k (eLog + 4) := by
      have := guvStdB_ge n k (eLog + 4); omega
    rw [guvStdU_eq_sum] at h2; omega
  have hk_real : 40 * ((guvStdB n k (eLog + 4) : ℝ) + 4 * ((eLog + 4 : ℕ) : ℝ) + 8) +
      6 * (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h40_le
  have hk1_need :
      (4 * ((k / 8 : ℕ) : ℝ) + 3 * ((Nat.clog 2 (k / 8 + 2) : ℝ) + ((eLog + 4 : ℕ) : ℝ)) + 2) +
        Real.logb 2 (Fintype.card (BitString lr)) ≤ k_mid := by
    rw [card_bitString_logb]
    have hdiv8 : ((k / 8 : ℕ) : ℝ) ≤ (k : ℝ) / 8 := by
      have : 8 * (k / 8) ≤ k := Nat.mul_div_le k 8
      have hr : 8 * ((k / 8 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hclog_r : (Nat.clog 2 (k / 8 + 2) : ℝ) ≤ (guvStdB n k (eLog + 4) : ℝ) := by
      exact_mod_cast hclog_k_le
    dsimp only [k_mid]
    linarith
  have hk2_need :
      (k₂ : ℝ) + Real.logb 2 (Fintype.card (BitString ll)) + ((eLog + 4 : ℕ) : ℝ) ≤ k_mid := by
    rw [card_bitString_logb]
    dsimp only [k_mid]
    linarith
  have htrev1 : IsStrongExtractor
      (trevStd ll (k / 8) (eLog + 4) (Nat.div_pos hk8 (by decide)))
      (4 * ((k / 8 : ℕ) : ℝ) + 3 * ((Nat.clog 2 (k / 8 + 2) : ℝ) + ((eLog + 4 : ℕ) : ℝ)) + 2) ε₁ :=
    isStrongExtractor_trevStd (Nat.div_pos hk8 (by decide)) le_rfl
  have hsplit_pair : IsStrongExtractor
      (fun (p : BitString ll × BitString lr) (s : BitString w₂ × BitString d₂) =>
        trevStd ll (k / 8) (eLog + 4) (Nat.div_pos hk8 (by decide)) p.1
          (trevStd l₂ d₁ (eLog + 4) hd1_pos
            (guvStd lr k₂ (eLog + 4) p.2 s.1) s.2))
      k_mid (6 * ε₁) := by
    have hsp := isStrongExtractor_split (e := eLog + 4) (by positivity) hk1_need hk2_need
      htrev1 hguvTrev2
    have h6 : ε₁ + (3 * ε₁ + ε₁) + ε₁ = 6 * ε₁ := by ring
    rwa [h6] at hsp
  let eOut : BitString (guvStdOutLen n k (eLog + 4)) ≃ BitString ll × BitString lr :=
    (Equiv.arrowCongr (finCongr (stepLeft_add_right n k eLog)).symm (Equiv.refl Bool)).trans
      (splitEquiv ll lr)
  let eS2 : BitString (w₂ + d₂) ≃ BitString w₂ × BitString d₂ := splitEquiv w₂ d₂
  let inner : BitString (guvStdOutLen n k (eLog + 4)) → BitString (w₂ + d₂) → BitString (k / 8) :=
    fun c₁ s₂ =>
      let p := eOut c₁
      let q := eS2 s₂
      trevStd ll (k / 8) (eLog + 4) (Nat.div_pos hk8 (by decide)) p.1
        (trevStd l₂ d₁ (eLog + 4) hd1_pos (guvStd lr k₂ (eLog + 4) p.2 q.1) q.2)
  have hinner_dom : IsStrongExtractor
      (fun (c₁ : BitString (guvStdOutLen n k (eLog + 4))) (q : BitString w₂ × BitString d₂) =>
        trevStd ll (k / 8) (eLog + 4) (Nat.div_pos hk8 (by decide)) (eOut c₁).1
          (trevStd l₂ d₁ (eLog + 4) hd1_pos (guvStd lr k₂ (eLog + 4) (eOut c₁).2 q.1) q.2))
      k_mid (6 * ε₁) :=
    isStrongExtractor_reparam_dom eOut (fun _ _ => rfl) hsplit_pair
  have hinner : IsStrongExtractor inner k_mid (6 * ε₁) :=
    isStrongExtractor_reparam eS2 (fun _ _ => rfl) hinner_dom
  have hcomp := isStrongExtractor_comp_cond (e₁ := eLog + 4) (by positivity)
    (fun src hsrc => isSource_guvStd he₁ hk_lo_guv1 src hsrc) hinner
  have hstep_9 : IsStrongExtractor (stepExt n k eLog hk8) (k : ℝ) (3 * ε₁ + 6 * ε₁) :=
    isStrongExtractor_reparam (splitEquiv w₁ (w₂ + d₂))
      (fun x s => by
        dsimp only [stepExt, inner, eOut, eS2]
        rfl) hcomp
  have h9 : 3 * ε₁ + 6 * ε₁ ≤ (2 : ℝ) ^ (-(eLog : ℤ)) := by
    have hε₁_eq : ε₁ = (2 : ℝ) ^ (-(eLog : ℤ)) / 16 := by
      simp only [ε₁, zpow_neg, zpow_natCast, pow_add]
      norm_num; ring
    rw [hε₁_eq]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(eLog : ℤ)) := by positivity
    linarith
  exact fun src hsrc => (hstep_9 src hsrc).trans h9

/-- Explicit upper bound on `stepExtSeedLen n k eLog` uniform over `k ≤ m`. -/
theorem stepExtSeedLen_le_bound {n k m eLog : ℕ} (hkm : k ≤ m) :
    let e₁ := eLog + 4
    let uT1M := 1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * e₁
    let d₁M := 576 * uT1M ^ 2
    let kT2M := 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + e₁) + 4
    let A₂M := Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + e₁ + 32
    let k₂M := 2 * kT2M + 200 * A₂M
    stepExtSeedLen n k eLog ≤
      60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + e₁ + 8) +
        (120 * A₂M +
          576 * (1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * e₁) ^ 2) := by
  dsimp only
  let uT1M := 1 + Nat.clog 2 (2 * m + 2) + 2 * Nat.clog 2 (m + 2) + 2 * (eLog + 4)
  let d₁M := 576 * uT1M ^ 2
  let kT2M := 4 * d₁M + 3 * (Nat.clog 2 (d₁M + 2) + (eLog + 4)) + 4
  let A₂M := Nat.clog 2 (2 * m + 2) + Nat.clog 2 (kT2M + 2) + (eLog + 4) + 32
  let k₂M := 2 * kT2M + 200 * A₂M
  have hkm_b := stepK2Cap_le_max (n := n) (eLog := eLog) hkm
  have hd1_le : stepD1 n k eLog ≤ d₁M := hkm_b.1
  have hkt_le : stepKT2 n k eLog ≤ kT2M := hkm_b.2.1
  have hk2_le : stepK2Cap n k eLog ≤ k₂M := hkm_b.2.2
  have hw1 : guvStdW n k (eLog + 4) ≤
      60 * (Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + (eLog + 4) + 8) := by
    have h1 := guvStdW_le n k (eLog + 4)
    have h2 : guvStdU n k (eLog + 4) ≤
        Nat.clog 2 (n + 2) + Nat.clog 2 (m + 2) + (eLog + 4) + 8 := by
      rw [guvStdU_eq_sum]
      have := Nat.clog_mono_right 2 (show k + 2 ≤ m + 2 by omega)
      omega
    omega
  have hw2 : guvStdW (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4) ≤ 120 * A₂M := by
    have hlr : stepRightLen n k eLog ≤ 2 * m := by
      have := stepLeft_add_right n k eLog
      have := guvStdOutLen_le n k (eLog + 4)
      omega
    have hA : Nat.clog 2 (stepRightLen n k eLog + 2) + Nat.clog 2 (stepKT2 n k eLog + 2) +
        (eLog + 4) + 32 ≤ A₂M := by
      have h1 := Nat.clog_mono_right 2 (show stepRightLen n k eLog + 2 ≤ 2 * m + 2 by omega)
      have h2 := Nat.clog_mono_right 2 (show stepKT2 n k eLog + 2 ≤ kT2M + 2 by omega)
      dsimp only [A₂M]; omega
    have hu2 := guvStdU_stepK2Cap_le n k eLog
    have := guvStdW_le (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4)
    omega
  have hd2 : trevStdSeedLen (stepL2 n k eLog) (stepD1 n k eLog) (eLog + 4) ≤
      576 * (1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * (eLog + 4)) ^ 2 := by
    have hL2 : stepL2 n k eLog ≤ 2 * k₂M := by
      have h1 := guvStdOutLen_le (stepRightLen n k eLog) (stepK2Cap n k eLog) (eLog + 4)
      unfold stepL2; omega
    have hu : trevStdU (stepL2 n k eLog) (stepD1 n k eLog) (eLog + 4) ≤
        1 + Nat.clog 2 (2 * k₂M + 2) + 2 * Nat.clog 2 (d₁M + 2) + 2 * (eLog + 4) := by
      rw [trevStdU_eq_sum]
      have h1 := Nat.clog_mono_right 2 (show stepL2 n k eLog + 2 ≤ 2 * k₂M + 2 by omega)
      have h2 := Nat.clog_mono_right 2 (show stepD1 n k eLog + 2 ≤ d₁M + 2 by omega)
      omega
    exact (trevStdSeedLen_le _ _ _).trans (Nat.mul_le_mul_left 576 (Nat.pow_le_pow_left hu 2))
  unfold stepExtSeedLen
  exact Nat.add_le_add hw1 (Nat.add_le_add hw2 hd2)

theorem computableInPolyTime_stepLeftLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepLeftLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepLeftLen
  set encP := encPair (encPair encUnary encUnary) encUnary
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), p.2 + 4))
      encP encP := by fun_prop
  have hL1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdOutLen p.1.1 p.1.2 (p.2 + 4))
      encP encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_guvStdOutLen.comp he4
  simpa only [Function.comp_def] using unary_div.comp ((unary_mul' (const 3) hL1).prod (const 4))

theorem computableInPolyTime_stepRightLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepRightLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepRightLen
  set encP := encPair (encPair encUnary encUnary) encUnary
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), p.2 + 4))
      encP encP := by fun_prop
  have hL1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => guvStdOutLen p.1.1 p.1.2 (p.2 + 4))
      encP encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_guvStdOutLen.comp he4
  simpa only [Function.comp_def] using
    unary_sub.comp (hL1.prod computableInPolyTime_stepLeftLen)

theorem computableInPolyTime_stepD1 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepD1 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepD1
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hk8 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 / 8) encP encUnary := by fun_prop
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 4) encP encUnary := by fun_prop
  simpa only [Function.comp_def] using
    computableInPolyTime_trevStdSeedLen.comp
      ((computableInPolyTime_stepLeftLen.prod hk8).prod he4)

theorem computableInPolyTime_stepKT2 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepKT2 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepKT2
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hd1 := computableInPolyTime_stepD1
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 4) encP encUnary := by fun_prop
  have hclog := (unary_clog_const 2).comp (unary_add' hd1 (const 2))
  simpa only [Function.comp_def] using
    unary_add' (unary_add' (unary_mul' (const 4) hd1)
      (unary_mul' (const 3) (unary_add' hclog he4))) (const 4)

theorem computableInPolyTime_stepK2Cap :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepK2Cap p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepK2Cap
  set encP := encPair (encPair encUnary encUnary) encUnary
  have hlr := computableInPolyTime_stepRightLen
  have hkt := computableInPolyTime_stepKT2
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 4) encP encUnary := by fun_prop
  have hc1 := (unary_clog_const 2).comp (unary_add' hlr (const 2))
  have hc2 := (unary_clog_const 2).comp (unary_add' hkt (const 2))
  have hA := unary_add' (unary_add' (unary_add' hc1 hc2) he4) (const 32)
  simpa only [Function.comp_def] using
    unary_add' (unary_mul' (const 2) hkt) (unary_mul' (const 200) hA)

theorem computableInPolyTime_stepL2 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepL2 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepL2
  set encP := encPair (encPair encUnary encUnary) encUnary
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 4) encP encUnary := by fun_prop
  simpa only [Function.comp_def] using
    computableInPolyTime_guvStdOutLen.comp
      ((computableInPolyTime_stepRightLen.prod computableInPolyTime_stepK2Cap).prod he4)

theorem computableInPolyTime_stepExtSeedLen :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepExtSeedLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepExtSeedLen
  set encP := encPair (encPair encUnary encUnary) encUnary
  have he4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + 4) encP encUnary := by fun_prop
  have hp1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), p.2 + 4))
      encP encP := by fun_prop
  have hw1 := computableInPolyTime_guvStdW.comp hp1
  have hw2 := computableInPolyTime_guvStdW.comp
    ((computableInPolyTime_stepRightLen.prod computableInPolyTime_stepK2Cap).prod he4)
  have hd2 := computableInPolyTime_trevStdSeedLen.comp
    ((computableInPolyTime_stepL2.prod computableInPolyTime_stepD1).prod he4)
  simpa only [Function.comp_def] using unary_add' hw1 (unary_add' hw2 hd2)

theorem computableInPolyTime_stepMinK :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => stepMinK p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold stepMinK; fun_prop

@[fun_prop]
theorem computableInPolyTime_stepExtBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
        stepExtBits p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits))
      encBits := by
  unfold stepExtBits
  set encP := encPair (encPair encUnary encUnary) encUnary
  set encIn := encPair encP (encPair encBits encBits)
  have hP : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1) encIn encP := fst _ _
  have hx : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2.1) encIn encBits := by fun_prop
  have hs : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.2.2) encIn encBits := by fun_prop
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.1) encIn encUnary := by fun_prop
  have hk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.2) encIn encUnary := by fun_prop
  have hk8 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.1.2 / 8) encIn encUnary := by
    fun_prop
  have he4 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => p.1.2 + 4) encIn encUnary := by
    fun_prop
  have hw1 := computableInPolyTime_guvStdW.comp ((hn.prod hk).prod he4)
  have hlr := computableInPolyTime_stepRightLen.comp hP
  have hk2 := computableInPolyTime_stepK2Cap.comp hP
  have hw2 := computableInPolyTime_guvStdW.comp ((hlr.prod hk2).prod he4)
  have hll := computableInPolyTime_stepLeftLen.comp hP
  have hd1 := computableInPolyTime_stepD1.comp hP
  have hl2 := computableInPolyTime_stepL2.comp hP
  have hsA := bitsTakeWithInput hs hw1
  have hsRem := bitsDropWithInput hs hw1
  have hsB := bitsTakeWithInput hsRem hw2
  have hsC := bitsDropWithInput hsRem hw2
  have hc1 := computableInPolyTime_guvStdBits.comp (((hn.prod hk).prod he4).prod (hx.prod hsA))
  have hx1 := bitsTakeWithInput hc1 hll
  have hx2 := bitsDropWithInput hc1 hll
  have hc2 := computableInPolyTime_guvStdBits.comp (((hlr.prod hk2).prod he4).prod (hx2.prod hsB))
  have hs1 := computableInPolyTime_trevStdBits.comp (((hl2.prod hd1).prod he4).prod (hc2.prod hsC))
  simpa only [Function.comp_def] using
    computableInPolyTime_trevStdBits.comp (((hll.prod hk8).prod he4).prod (hx1.prod hs1))

end CslibFrontier.Probability.Extractor
