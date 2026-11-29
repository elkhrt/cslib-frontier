module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CRRToBinaryQM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Space CRR-to-Binary Conversion

Proves logarithmic-space Chinese remainder representation to binary conversion
using the unified query machine `crrLogSpaceQM` from `CRRToBinaryLogSpaceQM.lean`.

## Main results

* `CslibFrontier.CRR.crrToBinary_computableInLogSpace`: full multi-bit CRR-to-binary
  conversion is computable in deterministic logarithmic space.
* `CslibFrontier.CRR.crrBitLanguage_decidableInLogSpace`: `crrBitLanguage` is decidable
  in deterministic logarithmic space.
* `CslibFrontier.CRR.crrBitLanguage_mem_DSPACE_log`: membership in `DSPACE(O(log n))`
  (`crrBitLanguage ∈ Cslib.Complexity.DSPACE encBits (fun n => Nat.log2 n + 1)`).
-/

public section

namespace CslibFrontier.CRR

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- Classical Boolean indicator of `crrBitLanguage`. -/
@[expose] noncomputable def crrBitIndicator (u : List Bool) : Bool :=
  @decide (u ∈ crrBitLanguage) (Classical.propDecidable _)

private theorem step_stage2 (singleBit : Bool) (u : List Bool)
    (n m K b i rem acc c s out bst) :
    (crrLogSpaceQM singleBit).step u ((2, n, m, K), (b, i, rem, acc), (c, s, out), bst) =
      crrLogStep2 singleBit ((2, n, m, K), (b, i, rem, acc), (c, s, out), bst)
        (u[if i < m then i * crrWordWidth m + (rem - 1) else m * crrWordWidth m + (rem - 1)]?) :=
  rfl

private theorem step_stage3 (singleBit : Bool) (u : List Bool)
    (n m K b i rem acc c s out bst) :
    (crrLogSpaceQM singleBit).step u ((3, n, m, K), (b, i, rem, acc), (c, s, out), bst) =
      crrLogStep3 ((3, n, m, K), (b, i, rem, acc), (c, s, out), bst)
        (u[i * crrWordWidth m + (rem - 1)]?) := rfl

private theorem step_stage4 (singleBit : Bool) (u : List Bool)
    (n m K b i rem acc c s out bst) :
    (crrLogSpaceQM singleBit).step u ((4, n, m, K), (b, i, rem, acc), (c, s, out), bst) =
      crrLogStep4 singleBit ((4, n, m, K), (b, i, rem, acc), (c, s, out), bst)
        (u[i * crrWordWidth m + (rem - 1)]?) := rfl

private theorem step_stage5 (singleBit : Bool) (u : List Bool)
    (n m K b i rem acc c s out bst) :
    (crrLogSpaceQM singleBit).step u ((5, n, m, K), (b, i, rem, acc), (c, s, out), bst) =
      crrLogStep5 ((5, n, m, K), (b, i, rem, acc), (c, s, out), bst) := rfl

private theorem halted_of_stage_ne_six {singleBit : Bool} {st : CrrLogState} (h : st.1.1 ≠ 6) :
    (crrLogSpaceQM singleBit).halted st = false := by
  simp [crrLogSpaceQM_halted, h]

private theorem emit_of_stage_ne_five {singleBit : Bool} {st : CrrLogState} {o : Option Bool}
    (h : st.1.1 ≠ 5) : (crrLogSpaceQM singleBit).emit (st, o) = [] := by
  simp [crrLogSpaceQM_emit, h]

private theorem outWidth_le_targetLen (singleBit : Bool) (m : ℕ) :
    crrOutWidth m ≤ crrTargetLen singleBit m := by
  cases singleBit <;> simp [crrTargetLen_eq]

private theorem two_pow_wordWidth_le_cap {m n : ℕ} (hm : m ≤ n) :
    2 ^ crrWordWidth m ≤ crrFieldCap n := by
  have h1 := two_pow_wordWidth_le m
  have h2 : oddPrimeBound m ≤ oddPrimeBound n := oddPrimeBound_mono hm
  have h3 := (crrLogCap_arith n).2.2.2.1
  omega

/-- Helper: reading `k < width` MSB-to-LSB bits inside Stage 2 keeps `rem = width - k` and
`acc = readWordPart u offset width k`. -/
private theorem stage2_read_word_prefix (singleBit : Bool) (u : List Bool) (m i width : ℕ)
    (hi : i < m) (hwidth : width = crrWordWidth m) (k : ℕ) (hk : k < width) :
    (crrLogSpaceQM singleBit).runFrom u
        ((2, u.length, m, 0), (0, i, width, 0), (0, 0, false), crrBitZero) k =
      ((2, u.length, m, 0), (0, i, width - k, readWordPart u (i * width) width k),
        (0, 0, false), crrBitZero) := by
  induction k with
  | zero => simp [readWordPart_zero]
  | succ k ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), step_stage2]
    have hgt1 : 1 < width - k := by omega
    simp only [crrLogStep2_eq, hi, hgt1, ← hwidth, ↓reduceIte]
    have hsub : width - k - 1 = width - (k + 1) := by omega
    rw [readWordPart_succ u (i * width) width k (by omega), hsub]

private theorem stage2_read_K_prefix (u : List Bool) (m : ℕ) (k : ℕ)
    (hk : k < Nat.clog 2 (crrOutWidth m + 1)) :
    let kW := Nat.clog 2 (crrOutWidth m + 1)
    (crrLogSpaceQM true).runFrom u
        ((2, u.length, m, 0), (0, m, kW, 0), (0, 0, false), crrBitZero) k =
      ((2, u.length, m, 0), (0, m, kW - k, readWordPart u (crrOutWidth m) kW k),
        (0, 0, false), crrBitZero) := by
  dsimp only
  set kW := Nat.clog 2 (crrOutWidth m + 1)
  induction k with
  | zero => simp [readWordPart_zero]
  | succ k ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), step_stage2]
    have hgt1 : 1 < kW - k := by omega
    simp only [crrLogStep2_eq, lt_irrefl, hgt1, ↓reduceIte]
    have hsub : kW - k - 1 = kW - (k + 1) := by omega
    rw [show m * crrWordWidth m = crrOutWidth m from rfl,
      readWordPart_succ u (crrOutWidth m) kW k (by omega), hsub]

/-- Trace Stage 2 validation of residues (and reading `K` in single-bit mode). -/
private theorem stage2_run (singleBit : Bool) (u : List Bool) {m : ℕ}
    (hm : 0 < m) (hL : crrTargetLen singleBit m = u.length) :
    let M := crrLogSpaceQM singleBit
    let n := u.length
    let w := crrWordWidth m
    let W := crrOutWidth m
    let kW := Nat.clog 2 (W + 1)
    let s2 : CrrLogState := ((2, n, m, 0), (0, 0, w, 0), (0, 0, false), crrBitZero)
    if _hvalid : ∀ i < m, crrReadWord u (i * w) w < oddPrime i then
      if singleBit then
        let K := crrReadWord u W kW
        (∀ t < m * w + kW, (M.runFrom u s2 t).1.1 = 2 ∧
          CrrLogBounded (crrFieldCap n) (M.runFrom u s2 t)) ∧
        M.runFrom u s2 (m * w + kW) =
          if K < W then ((3, n, m, K), (0, 0, w, 0), (m, 0, false), crrBitZero)
          else ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
      else
        (∀ t < m * w, (M.runFrom u s2 t).1.1 = 2 ∧
          CrrLogBounded (crrFieldCap n) (M.runFrom u s2 t)) ∧
        M.runFrom u s2 (m * w) = ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero)
    else
      ∃ d, (∀ t < d, (M.runFrom u s2 t).1.1 = 2 ∧
          CrrLogBounded (crrFieldCap n) (M.runFrom u s2 t)) ∧
        M.runFrom u s2 d = ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  set s2 : CrrLogState := ((2, n, m, 0), (0, 0, w, 0), (0, 0, false), crrBitZero)
  have hw_pos : 1 ≤ w := crrWordWidth_pos' m
  have hW_le_n : W ≤ n := hL ▸ outWidth_le_targetLen singleBit m
  have hm_le_n : m ≤ n := (Nat.le_mul_of_pos_right m hw_pos).trans hW_le_n
  have hw_le_n : w ≤ n := (Nat.le_mul_of_pos_left w hm).trans hW_le_n
  have hcap := crrLogCap_arith n
  have h2w_cap : 2 ^ w ≤ crrFieldCap n := two_pow_wordWidth_le_cap hm_le_n
  -- Step lemma for advancing through one valid residue `i < m` when `i + 1 < m`.
  have hword_prefix : ∀ i < m, ∀ r < w,
      (M.runFrom u ((2, n, m, 0), (0, i, w, 0), (0, 0, false), crrBitZero) r).1.1 = 2 ∧
      CrrLogBounded (crrFieldCap n)
        (M.runFrom u ((2, n, m, 0), (0, i, w, 0), (0, 0, false), crrBitZero) r) := by
    intro i hi r hr
    rw [stage2_read_word_prefix singleBit u m i w hi rfl r hr]
    have hacc : readWordPart u (i * w) w r < 2 ^ w :=
      (readWordPart_lt u (i * w) w r).trans (Nat.pow_lt_pow_right one_lt_two hr)
    exact ⟨rfl, by rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega⟩
  have hword_done : ∀ i < m,
      M.runFrom u ((2, n, m, 0), (0, i, w, 0), (0, 0, false), crrBitZero) w =
        if crrReadWord u (i * w) w < oddPrime i then
          if i + 1 < m then ((2, n, m, 0), (0, i + 1, w, 0), (0, 0, false), crrBitZero)
          else if singleBit then ((2, n, m, 0), (0, m, kW, 0), (0, 0, false), crrBitZero)
          else ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero)
        else ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
    intro i hi
    have hrun1 := QueryMachine.runFrom_succ M u
      ((2, n, m, 0), (0, i, w, 0), (0, 0, false), crrBitZero) (w - 1)
    rw [Nat.sub_add_cancel hw_pos] at hrun1
    rw [hrun1, stage2_read_word_prefix singleBit u m i w hi rfl (w - 1) (by omega), step_stage2]
    have h1 : ¬ 1 < w - (w - 1) := by omega
    have hread : 2 * readWordPart u (i * w) w (w - 1) +
        optBitNat (u[i * w + (w - (w - 1) - 1)]?) = crrReadWord u (i * w) w := by
      have := readWordPart_succ u (i * w) w (w - 1) (by omega)
      rw [show w - 1 + 1 = w by omega, readWordPart_full] at this
      simpa [show w - (w - 1) - 1 = 0 by omega] using this
    simp only [crrLogStep2_eq, hi, h1, ↓reduceIte, nthOddPrime_eq, natClog2_eq]
    change (if 2 * readWordPart u (i * w) w (w - 1) +
        optBitNat (u[i * w + (w - (w - 1) - 1)]?) < oddPrime i then _ else _) = _
    rw [hread]
  have hprefix_valid : ∀ k ≤ m, (∀ i < k, crrReadWord u (i * w) w < oddPrime i) →
      (∀ t < k * w, (M.runFrom u s2 t).1.1 = 2 ∧
        CrrLogBounded (crrFieldCap n) (M.runFrom u s2 t)) ∧
      (k < m → M.runFrom u s2 (k * w) =
        ((2, n, m, 0), (0, k, w, 0), (0, 0, false), crrBitZero)) := by
    intro k hk hok
    induction k with
    | zero => exact ⟨fun t ht => by simp at ht, fun _ => by simp [s2]⟩
    | succ k ih =>
      obtain ⟨ihb, ihs⟩ := ih (by omega) (fun i hi => hok i (by omega))
      have hsk := ihs (by omega)
      refine ⟨fun t ht => ?_, fun hkm => ?_⟩
      · rcases lt_or_ge t (k * w) with hlt | hge
        · exact ihb t hlt
        · have htEq : t = k * w + (t - k * w) := by omega
          rw [htEq, QueryMachine.runFrom_add, hsk]
          exact hword_prefix k (by omega) (t - k * w) (by rw [Nat.succ_mul] at ht; omega)
      · rw [Nat.succ_mul, QueryMachine.runFrom_add, hsk, hword_done k (by omega),
          ite_eq_left (hok k (by omega)), ite_eq_left hkm]
  by_cases hvalid : ∀ i < m, crrReadWord u (i * w) w < oddPrime i
  · rw [dite_eq_left hvalid]
    obtain ⟨hb_pre, hs_pre⟩ := hprefix_valid (m - 1) (by omega) (fun i hi => hvalid i (by omega))
    have hs_last := hs_pre (by omega)
    have hmw_split : m * w = (m - 1) * w + w := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    have hmw_bnd : ∀ t < m * w, (M.runFrom u s2 t).1.1 = 2 ∧
        CrrLogBounded (crrFieldCap n) (M.runFrom u s2 t) := by
      intro t ht
      rcases lt_or_ge t ((m - 1) * w) with hlt | hge
      · exact hb_pre t hlt
      · rw [show t = (m - 1) * w + (t - (m - 1) * w) by omega, QueryMachine.runFrom_add, hs_last]
        exact hword_prefix (m - 1) (by omega) (t - (m - 1) * w) (by omega)
    have hmw_end : M.runFrom u s2 (m * w) =
        if singleBit then ((2, n, m, 0), (0, m, kW, 0), (0, 0, false), crrBitZero)
        else ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero) := by
      rw [hmw_split, QueryMachine.runFrom_add, hs_last, hword_done (m - 1) (by omega),
        ite_eq_left (hvalid (m - 1) (by omega)), ite_eq_right (by omega)]
    cases singleBit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmw_end ⊢
      exact ⟨hmw_bnd, hmw_end⟩
    · simp only [↓reduceIte] at hmw_end ⊢
      have hkW_pos : 1 ≤ kW := by
        have hWpos : 1 ≤ W := Nat.mul_pos hm hw_pos
        rw [show kW = Nat.clog 2 (W + 1) from rfl]
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
      have hkW_le_n : kW ≤ n := by
        have hL' : W + kW = n := by
          simpa [crrTargetLen_eq, natClog2_eq, W, kW] using hL
        omega
      have h2kW_cap : 2 ^ kW ≤ crrFieldCap n := by
        have h1 : 2 ^ kW ≤ 2 * (W + 1) := two_pow_clog_le (W + 1) (by omega)
        have hcap2 := hcap.2.2.1
        omega
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases lt_or_ge t (m * w) with hlt | hge
        · exact hmw_bnd t hlt
        · have htK : t - m * w < kW := by omega
          rw [show t = m * w + (t - m * w) by omega, QueryMachine.runFrom_add, hmw_end,
            stage2_read_K_prefix u m (t - m * w) htK]
          have hacc : readWordPart u W kW (t - m * w) < 2 ^ kW :=
            (readWordPart_lt u W kW (t - m * w)).trans (Nat.pow_lt_pow_right one_lt_two htK)
          refine ⟨rfl, ?_⟩
          rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only
          dsimp only [kW, W, n] at h2kW_cap hkW_le_n hcap hm_le_n hacc ⊢
          omega
      · rw [QueryMachine.runFrom_add, hmw_end]
        have hrun1 := QueryMachine.runFrom_succ M u
          ((2, n, m, 0), (0, m, kW, 0), (0, 0, false), crrBitZero) (kW - 1)
        rw [Nat.sub_add_cancel hkW_pos] at hrun1
        rw [hrun1, stage2_read_K_prefix u m (kW - 1) (show kW - 1 < kW by omega), step_stage2]
        have h1 : ¬ 1 < Nat.clog 2 (crrOutWidth m + 1) - (kW - 1) := by dsimp only [kW, W]; omega
        have hread : 2 * readWordPart u W kW (kW - 1) +
            optBitNat (u[W + (kW - (kW - 1) - 1)]?) = crrReadWord u W kW := by
          have := readWordPart_succ u W kW (kW - 1) (by omega)
          rw [show kW - 1 + 1 = kW by omega, readWordPart_full] at this
          simpa [show kW - (kW - 1) - 1 = 0 by omega] using this
        simp only [crrLogStep2_eq, lt_irrefl, h1, ↓reduceIte]
        change (if 2 * readWordPart u W kW (kW - 1) +
            optBitNat (u[W + (kW - (kW - 1) - 1)]?) < W then _ else _) = _
        rw [hread]
  · rw [dite_eq_right hvalid]
    push Not at hvalid
    classical
    set i0 := Nat.find hvalid
    have hi0 := Nat.find_spec hvalid
    have hmin : ∀ i < i0, crrReadWord u (i * w) w < oddPrime i := fun i hi => by
      by_contra h
      exact Nat.find_min hvalid hi ⟨by omega, by omega⟩
    obtain ⟨hb_pre, hs_pre⟩ := hprefix_valid i0 hi0.1.le hmin
    have hs_i0 := hs_pre hi0.1
    refine ⟨(i0 + 1) * w, fun t ht => ?_, ?_⟩
    · rcases lt_or_ge t (i0 * w) with hlt | hge
      · exact hb_pre t hlt
      · rw [show t = i0 * w + (t - i0 * w) by omega, QueryMachine.runFrom_add, hs_i0]
        exact hword_prefix i0 hi0.1 (t - i0 * w) (by rw [Nat.succ_mul] at ht; omega)
    · rw [Nat.succ_mul, QueryMachine.runFrom_add, hs_i0, hword_done i0 hi0.1,
        ite_eq_right (not_lt_of_ge hi0.2)]

/-- Helper: reading `k < w` bits inside Stage 3. -/
private theorem stage3_read_word_prefix (singleBit : Bool) (u : List Bool)
    (m K b i carry colSum : ℕ) (k : ℕ) (hk : k < crrWordWidth m) :
    let w := crrWordWidth m
    (crrLogSpaceQM singleBit).runFrom u
        ((3, u.length, m, K), (b, i, w, 0), (carry, colSum, false), crrBitZero) k =
      ((3, u.length, m, K), (b, i, w - k, readWordPart u (i * w) w k),
        (carry, colSum, false), crrBitZero) := by
  dsimp only
  set w := crrWordWidth m
  induction k with
  | zero => simp [readWordPart_zero]
  | succ k ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), step_stage3]
    have hgt1 : 1 < w - k := by omega
    simp only [crrLogStep3_eq, hgt1, ↓reduceIte]
    have hsub : w - k - 1 = w - (k + 1) := by omega
    rw [readWordPart_succ u (i * w) w k (by omega), hsub]

/-- Trace Stage 3 ripple-carry computation of `rank = crtRank (oddPrime) r (W + m + 2)`. -/
private theorem stage3_run (singleBit : Bool) (u : List Bool) {m x K : ℕ}
    (hm : 0 < m) (hW_le : crrOutWidth m ≤ u.length) (hK_le : K ≤ crrOutWidth m)
    (hx : x < ∏ i : Fin m, oddPrime i)
    (hres : ∀ i : Fin m, crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m) =
      x % oddPrime i) :
    let M := crrLogSpaceQM singleBit
    let n := u.length
    let w := crrWordWidth m
    let W := crrOutWidth m
    let B0 := W + m + 2
    let r : Fin m → ℕ := fun i => crrReadWord u (i.val * w) w
    let rank := crtRank (fun i : Fin m => oddPrime i) r B0
    let s3 : CrrLogState := ((3, n, m, K), (0, 0, w, 0), (m, 0, false), crrBitZero)
    rank < m ∧
    (∀ t < B0 * (m * w), (M.runFrom u s3 t).1.1 = 3 ∧
      CrrLogBounded (crrFieldCap n) (M.runFrom u s3 t)) ∧
    M.runFrom u s3 (B0 * (m * w)) =
      ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), crrBitInit m W K) := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  set w := crrWordWidth m
  set W := crrOutWidth m
  set B0 := W + m + 2
  set r : Fin m → ℕ := fun i => crrReadWord u (i.val * w) w
  set ps : Fin m → ℕ := fun i => oddPrime i
  set s3 : CrrLogState := ((3, n, m, K), (0, 0, w, 0), (m, 0, false), crrBitZero)
  have hw_pos : 1 ≤ w := crrWordWidth_pos' m
  have hm_le_n : m ≤ n := (Nat.le_mul_of_pos_right m hw_pos).trans hW_le
  have hw_le_n : w ≤ n := (Nat.le_mul_of_pos_left w hm).trans hW_le
  have hcap := crrLogCap_arith n
  have h2w_cap : 2 ^ w ≤ crrFieldCap n := two_pow_wordWidth_le_cap hm_le_n
  have hcolBit : ∀ b < B0, ∀ i : Fin m,
      sliceDyadicBit 0 m i.val (r i) B0 b = ((crtDyadicTerm ps r B0 i).testBit b).toNat := by
    intro b hb i
    have h := sliceDyadicBit_eq (base := 0) (len := m) (idx := i.val) (r := r) (B := B0) (b := b)
      i.isLt hb
    simpa [ps] using h
  let colPart : ℕ → ℕ → ℕ := fun b k =>
    ∑ j ∈ Finset.range k,
      if h : j < m then ((crtDyadicTerm ps r B0 ⟨j, h⟩).testBit b).toNat else 0
  have hcolPart_le : ∀ b k, colPart b k ≤ k := by
    intro b k
    calc colPart b k ≤ ∑ _j ∈ Finset.range k, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs <;> [cases Nat.testBit .. <;> simp; omega]
      _ = k := by simp
  have hrow : ∀ b < B0, ∀ carry ≤ m, ∀ k ≤ m,
      (∀ t < k * w,
        (M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) t).1.1 = 3 ∧
        CrrLogBounded (crrFieldCap n)
          (M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) t)) ∧
      (k < m → M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) (k * w) =
        ((3, n, m, K), (b, k, w, 0), (carry, colPart b k, false), crrBitZero)) := by
    intro b hb carry hcarry k hk
    induction k with
    | zero => exact ⟨fun t ht => by simp at ht, fun _ => by simp [colPart]⟩
    | succ k ih =>
      obtain ⟨ihb, ihs⟩ := ih (by omega)
      have hsk := ihs (by omega)
      refine ⟨fun t ht => ?_, fun hkm => ?_⟩
      · rcases lt_or_ge t (k * w) with hlt | hge
        · exact ihb t hlt
        · rw [show t = k * w + (t - k * w) by omega, QueryMachine.runFrom_add, hsk,
            stage3_read_word_prefix singleBit u m K b k carry (colPart b k) (t - k * w)
              (by rw [Nat.succ_mul] at ht; omega)]
          have hacc : readWordPart u (k * w) w (t - k * w) < 2 ^ w :=
            (readWordPart_lt u (k * w) w (t - k * w)).trans
              (Nat.pow_lt_pow_right one_lt_two (by rw [Nat.succ_mul] at ht; omega))
          have hcs := hcolPart_le b k
          have hB0_le : B0 ≤ 2 * n + 4 := by dsimp only [B0]; omega
          have hcap2 := hcap.2.2.1
          refine ⟨rfl, ?_⟩
          rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only
          dsimp only [w, W, n, B0] at hw_le_n h2w_cap hB0_le hcap2 hcap hm_le_n hK_le hW_le ⊢
          dsimp only [w, W, n, B0] at hacc hcs
          omega
      · rw [Nat.succ_mul, QueryMachine.runFrom_add, hsk]
        have hrun1 := QueryMachine.runFrom_succ M u
          ((3, n, m, K), (b, k, w, 0), (carry, colPart b k, false), crrBitZero) (w - 1)
        rw [Nat.sub_add_cancel hw_pos] at hrun1
        rw [hrun1,
          stage3_read_word_prefix singleBit u m K b k carry (colPart b k) (w - 1) (by omega),
          step_stage3]
        have h1 : ¬ 1 < crrWordWidth m - (w - 1) := by dsimp only [w]; omega
        have hread : 2 * readWordPart u (k * w) w (w - 1) +
            optBitNat (u[k * w + (w - (w - 1) - 1)]?) = r ⟨k, by omega⟩ := by
          have := readWordPart_succ u (k * w) w (w - 1) (by omega)
          rw [show w - 1 + 1 = w by omega, readWordPart_full] at this
          simpa [show w - (w - 1) - 1 = 0 by omega, r] using this
        simp only [crrLogStep3_eq, h1, hkm, ↓reduceIte]
        change ((3, n, m, K), (b, k + 1, w, 0),
          (carry, colPart b k + sliceDyadicBit 0 m k
            (2 * readWordPart u (k * w) w (w - 1) +
              optBitNat (u[k * w + (w - (w - 1) - 1)]?)) B0 b, false), crrBitZero) = _
        rw [hread, hcolBit b hb ⟨k, by omega⟩]
        simp only [colPart, Finset.sum_range_succ, show k < m by omega, ↓reduceDIte]
  let fullCol : ℕ → ℕ := fun b => ∑ i : Fin m, ((crtDyadicTerm ps r B0 i).testBit b).toNat
  have hfullCol_le : ∀ b, fullCol b ≤ m := fun b => by
    calc fullCol b ≤ ∑ _i : Fin m, 1 :=
          Finset.sum_le_sum fun i _ => by cases Nat.testBit .. <;> simp
      _ = m := by simp
  have hcol_done : ∀ b < B0, ∀ carry ≤ m,
      (∀ t < m * w,
        (M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) t).1.1 = 3 ∧
        CrrLogBounded (crrFieldCap n)
          (M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) t)) ∧
      M.runFrom u ((3, n, m, K), (b, 0, w, 0), (carry, 0, false), crrBitZero) (m * w) =
        if b + 1 < B0 then
          ((3, n, m, K), (b + 1, 0, w, 0), ((carry + fullCol b) / 2, 0, false), crrBitZero)
        else
          ((4, n, m, K), (0, 0, w, 0), ((carry + fullCol b) / 2, 0, false), crrBitInit m W K) := by
    intro b hb carry hcarry
    obtain ⟨hb_pre, hs_pre⟩ := hrow b hb carry hcarry (m - 1) (by omega)
    have hs_last := hs_pre (by omega)
    have hmw : m * w = (m - 1) * w + w := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases lt_or_ge t ((m - 1) * w) with hlt | hge
      · exact hb_pre t hlt
      · rw [show t = (m - 1) * w + (t - (m - 1) * w) by omega, QueryMachine.runFrom_add, hs_last,
          stage3_read_word_prefix singleBit u m K b (m - 1) carry (colPart b (m - 1))
            (t - (m - 1) * w) (by omega)]
        have hacc : readWordPart u ((m - 1) * w) w (t - (m - 1) * w) < 2 ^ w :=
          (readWordPart_lt ..).trans (Nat.pow_lt_pow_right one_lt_two (by omega))
        have hcs := hcolPart_le b (m - 1)
        have hB0_le : B0 ≤ 2 * n + 4 := by dsimp only [B0]; omega
        have hcap2 := hcap.2.2.1
        refine ⟨rfl, ?_⟩
        rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only
        dsimp only [w, W, n, B0] at hw_le_n h2w_cap hB0_le hcap2 hcap hm_le_n hK_le hW_le hacc hcs ⊢
        omega
    · rw [hmw, QueryMachine.runFrom_add, hs_last]
      have hrun1 := QueryMachine.runFrom_succ M u
        ((3, n, m, K), (b, m - 1, w, 0), (carry, colPart b (m - 1), false), crrBitZero) (w - 1)
      rw [Nat.sub_add_cancel hw_pos] at hrun1
      rw [hrun1,
        stage3_read_word_prefix singleBit u m K b (m - 1) carry (colPart b (m - 1)) (w - 1)
          (by omega), step_stage3]
      have h1 : ¬ 1 < crrWordWidth m - (w - 1) := by dsimp only [w]; omega
      have hnotm : ¬ (m - 1) + 1 < m := by omega
      have hread : 2 * readWordPart u ((m - 1) * w) w (w - 1) +
          optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?) = r ⟨m - 1, by omega⟩ := by
        have := readWordPart_succ u ((m - 1) * w) w (w - 1) (by omega)
        rw [show w - 1 + 1 = w by omega, readWordPart_full] at this
        simpa [show w - (w - 1) - 1 = 0 by omega, r] using this
      have hsum_eq : colPart b (m - 1) +
          sliceDyadicBit 0 m (m - 1) (r ⟨m - 1, by omega⟩) B0 b = fullCol b := by
        rw [hcolBit b hb ⟨m - 1, by omega⟩]
        dsimp only [fullCol, colPart]
        have hsplit := Finset.sum_range_succ
          (f := fun j => if h : j < m then ((crtDyadicTerm ps r B0 ⟨j, h⟩).testBit b).toNat else 0)
          (m - 1)
        rw [Nat.sub_add_cancel hm] at hsplit
        simp only [show m - 1 < m by omega, ↓reduceDIte] at hsplit
        rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
      simp only [crrLogStep3_eq, h1, hnotm, ↓reduceIte]
      change (if b + 1 < B0 then
        ((3, n, m, K), (b + 1, 0, w, 0),
          ((carry + (colPart b (m - 1) + sliceDyadicBit 0 m (m - 1)
            (2 * readWordPart u ((m - 1) * w) w (w - 1) +
              optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?)) B0 b)) / 2, 0, false), crrBitZero)
        else ((4, n, m, K), (0, 0, w, 0),
          ((carry + (colPart b (m - 1) + sliceDyadicBit 0 m (m - 1)
            (2 * readWordPart u ((m - 1) * w) w (w - 1) +
              optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?)) B0 b)) / 2, 0, false),
          crrBitInit m W K)) = _
      rw [hread, hsum_eq]
  let ripStep : ℕ × ℕ → ℕ × ℕ := fun st => (st.1 + 1, (st.2 + fullCol st.1) / 2)
  have hrip_fst : ∀ k, (ripStep^[k] (0, m)).1 = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; dsimp only [ripStep]; rw [ih]
  have hrip_le : ∀ k, (ripStep^[k] (0, m)).2 ≤ m := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((ripStep^[k] (0, m)).2 + fullCol (ripStep^[k] (0, m)).1) / 2 ≤ m
      have := hfullCol_le (ripStep^[k] (0, m)).1
      omega
  have hcols : ∀ k ≤ B0,
      (∀ t < k * (m * w), (M.runFrom u s3 t).1.1 = 3 ∧
        CrrLogBounded (crrFieldCap n) (M.runFrom u s3 t)) ∧
      M.runFrom u s3 (k * (m * w)) =
        if k < B0 then ((3, n, m, K), (k, 0, w, 0), ((ripStep^[k] (0, m)).2, 0, false), crrBitZero)
        else ((4, n, m, K), (0, 0, w, 0),
          ((ripStep^[B0] (0, m)).2, 0, false), crrBitInit m W K) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun t ht => by simp at ht, by simp [s3, show 0 < B0 by omega]⟩
    | succ k ih =>
      obtain ⟨ihb, ihs⟩ := ih (by omega)
      have hklt : k < B0 := by omega
      rw [ite_eq_left hklt] at ihs
      obtain ⟨hcb, hce⟩ := hcol_done k hklt (ripStep^[k] (0, m)).2 (hrip_le k)
      have hrip_succ : (ripStep^[k + 1] (0, m)).2 = ((ripStep^[k] (0, m)).2 + fullCol k) / 2 := by
        rw [Function.iterate_succ_apply']; dsimp only [ripStep]; rw [hrip_fst]
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases lt_or_ge t (k * (m * w)) with hlt | hge
        · exact ihb t hlt
        · rw [show t = k * (m * w) + (t - k * (m * w)) by omega, QueryMachine.runFrom_add, ihs]
          exact hcb (t - k * (m * w)) (by rw [Nat.succ_mul] at ht; omega)
      · rw [Nat.succ_mul, QueryMachine.runFrom_add, ihs, hce]
        by_cases hlt1 : k + 1 < B0
        · rw [ite_eq_left hlt1, ite_eq_left hlt1, hrip_succ]
        · have hkeq : k + 1 = B0 := by omega
          rw [ite_eq_right hlt1, ite_eq_right hlt1, ← hkeq, hrip_succ]
  have hrip_val : (ripStep^[B0] (0, m)).2 = crtRank ps r B0 := by
    have hrip := rippleAddDiv2Pow_eq Finset.univ (fun i : Fin m => crtDyadicTerm ps r B0 i)
      (fun i _ => crtDyadicTerm_lt (oddPrime_prime i).pos) m
    exact hrip
  have hrank_lt : crtRank ps r B0 < m :=
    (crt_exact_identity hm (fun i => oddPrime_prime i) (fun a b h => Fin.ext (oddPrime_injective h))
      hx hres (mul_prod_oddPrime_lt_two_pow m)).2.1
  obtain ⟨hb_all, hend⟩ := hcols B0 le_rfl
  rw [ite_eq_right (lt_irrefl B0), hrip_val] at hend
  exact ⟨hrank_lt, hb_all, hend⟩

/-- Helper: reading `k < w` bits inside Stage 4. -/
private theorem stage4_read_word_prefix (singleBit : Bool) (u : List Bool)
    (m K i rank beSum : ℕ) (bst : CRRBitState) (k : ℕ) (hk : k < crrWordWidth m) :
    let w := crrWordWidth m
    (crrLogSpaceQM singleBit).runFrom u
        ((4, u.length, m, K), (0, i, w, 0), (rank, beSum, false), bst) k =
      ((4, u.length, m, K), (0, i, w - k, readWordPart u (i * w) w k),
        (rank, beSum, false), bst) := by
  dsimp only
  set w := crrWordWidth m
  induction k with
  | zero => simp [readWordPart_zero]
  | succ k ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), step_stage4]
    have hgt1 : 1 < w - k := by omega
    simp only [crrLogStep4_eq, hgt1, ↓reduceIte]
    have hsub : w - k - 1 = w - (k + 1) := by omega
    rw [readWordPart_succ u (i * w) w k (by omega), hsub]

/-- Helper for Stage 4: one full base-extension pass over all `m` residues computes `x % q` and
executes one `crrBitStep`. -/
private theorem stage4_baseExt_step (singleBit : Bool) (u : List Bool) {m x K rank : ℕ}
    (hm : 0 < m) (hx : x < ∏ i : Fin m, oddPrime i)
    (hres : ∀ i : Fin m, crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m) =
      x % oddPrime i)
    (hrank : rank = crtRank (fun i : Fin m => oddPrime i)
      (fun i => crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m)) (crrOutWidth m + m + 2))
    (bst : CRRBitState) :
    let M := crrLogSpaceQM singleBit
    let w := crrWordWidth m
    let q := oddPrime (m + bst.2.1.2.2.2)
    let bst' := crrBitStep bst (x % q)
    let start : CrrLogState := ((4, u.length, m, K), (0, 0, w, 0), (rank, 0, false), bst)
    (∀ t < m * w,
      (M.runFrom u start t).1 = (4, u.length, m, K) ∧
      (M.runFrom u start t).2.1.1 = 0 ∧
      (M.runFrom u start t).2.1.2.1 < m ∧
      (M.runFrom u start t).2.1.2.2.1 ≤ w ∧
      (M.runFrom u start t).2.1.2.2.2 < 2 ^ w ∧
      (M.runFrom u start t).2.2.1.1 = rank ∧
      (M.runFrom u start t).2.2.1.2.1 < q ∧
      (M.runFrom u start t).2.2.2 = bst) ∧
    M.runFrom u start (m * w) =
      if crrBitHalted bst' then
        if singleBit then ((6, u.length, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
        else ((5, u.length, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
      else
        ((4, u.length, m, K), (0, 0, w, 0), (rank, 0, false), bst') := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  set w := crrWordWidth m
  set ps : Fin m → ℕ := fun i => oddPrime i
  set r : Fin m → ℕ := fun i => crrReadWord u (i.val * w) w
  set q := oddPrime (m + bst.2.1.2.2.2)
  set start : CrrLogState := ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), bst)
  have hw_pos : 1 ≤ w := crrWordWidth_pos' m
  have hq_pos : 0 < q := (oddPrime_prime _).pos
  let termQ : ℕ → ℕ := fun i =>
    if h : i < m then
      (crtCoeff ps r ⟨i, h⟩ * ((∏ j ∈ Finset.univ.erase (⟨i, h⟩ : Fin m), ps j) % q)) % q
    else 0
  let sumQ : ℕ → ℕ := fun k => (∑ i ∈ Finset.range k, termQ i) % q
  have hterm_eq : ∀ (i : ℕ) (hi : i < m),
      (((r ⟨i, hi⟩ * sliceInv 0 m i) % nthOddPrime i) *
        ((sliceProdMod 0 i q * sliceProdMod (i + 1) (m - 1 - i) q) % q)) % q = termQ i := by
    intro i hi
    rw [nthOddPrime_eq, sliceInv_eq (base := 0) hi, sliceProdMod_eq hq_pos, sliceProdMod_eq hq_pos]
    have hcof : ((∏ j ∈ Finset.range i, oddPrime (0 + j)) % q *
        ((∏ j ∈ Finset.range (m - 1 - i), oddPrime (i + 1 + j)) % q)) % q =
        (∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), ps j) % q := by
      rw [← Nat.mul_mod]
      simp only [zero_add]
      rw [prod_erase_eq_mul_range hi]
    rw [hcof]
    simp only [termQ, hi, ↓reduceDIte, crtCoeff_eq_mod, ps, zero_add]
  have hrow : ∀ k ≤ m,
      (∀ t < k * w,
        (M.runFrom u start t).1 = (4, n, m, K) ∧
        (M.runFrom u start t).2.1.1 = 0 ∧
        (M.runFrom u start t).2.1.2.1 < m ∧
        (M.runFrom u start t).2.1.2.2.1 ≤ w ∧
        (M.runFrom u start t).2.1.2.2.2 < 2 ^ w ∧
        (M.runFrom u start t).2.2.1.1 = rank ∧
        (M.runFrom u start t).2.2.1.2.1 < q ∧
        (M.runFrom u start t).2.2.2 = bst) ∧
      (k < m → M.runFrom u start (k * w) =
        ((4, n, m, K), (0, k, w, 0), (rank, sumQ k, false), bst)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun t ht => by simp at ht, fun _ => by simp [sumQ, start]⟩
    | succ k ih =>
      obtain ⟨ihb, ihs⟩ := ih (by omega)
      have hsk := ihs (by omega)
      refine ⟨fun t ht => ?_, fun hkm => ?_⟩
      · rcases lt_or_ge t (k * w) with hlt | hge
        · exact ihb t hlt
        · rw [show t = k * w + (t - k * w) by omega, QueryMachine.runFrom_add, hsk,
            stage4_read_word_prefix singleBit u m K k rank (sumQ k) bst (t - k * w)
              (by rw [Nat.succ_mul] at ht; omega)]
          have hacc : readWordPart u (k * w) w (t - k * w) < 2 ^ w :=
            (readWordPart_lt ..).trans (Nat.pow_lt_pow_right one_lt_two
              (by rw [Nat.succ_mul] at ht; omega))
          dsimp only
          exact ⟨rfl, rfl, by omega, by omega, hacc, rfl, Nat.mod_lt _ hq_pos, rfl⟩
      · rw [Nat.succ_mul, QueryMachine.runFrom_add, hsk]
        have hrun1 := QueryMachine.runFrom_succ M u
          ((4, n, m, K), (0, k, w, 0), (rank, sumQ k, false), bst) (w - 1)
        rw [Nat.sub_add_cancel hw_pos] at hrun1
        rw [hrun1,
          stage4_read_word_prefix singleBit u m K k rank (sumQ k) bst (w - 1) (by omega),
          step_stage4]
        have h1 : ¬ 1 < crrWordWidth m - (w - 1) := by dsimp only [w]; omega
        have hread : 2 * readWordPart u (k * w) w (w - 1) +
            optBitNat (u[k * w + (w - (w - 1) - 1)]?) = r ⟨k, by omega⟩ := by
          have := readWordPart_succ u (k * w) w (w - 1) (by omega)
          rw [show w - 1 + 1 = w by omega, readWordPart_full] at this
          simpa [show w - (w - 1) - 1 = 0 by omega, r] using this
        simp only [crrLogStep4_eq, h1, hkm, ↓reduceIte]
        change ((4, n, m, K), (0, k + 1, w, 0), (rank,
          (sumQ k + (((2 * readWordPart u (k * w) w (w - 1) +
              optBitNat (u[k * w + (w - (w - 1) - 1)]?)) * sliceInv 0 m k % nthOddPrime k) *
            ((sliceProdMod 0 k (nthOddPrime (m + bst.2.1.2.2.2)) *
              sliceProdMod (k + 1) (m - 1 - k) (nthOddPrime (m + bst.2.1.2.2.2))) %
              nthOddPrime (m + bst.2.1.2.2.2))) % nthOddPrime (m + bst.2.1.2.2.2)) %
            nthOddPrime (m + bst.2.1.2.2.2), false), bst) = _
        rw [hread, nthOddPrime_eq (m + bst.2.1.2.2.2), hterm_eq k (by omega)]
        congr 1; congr 1; congr 1; congr 1
        dsimp only [sumQ]
        rw [Finset.sum_range_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  obtain ⟨hb_pre, hs_pre⟩ := hrow (m - 1) (by omega)
  have hs_last := hs_pre (by omega)
  have hmw : m * w = (m - 1) * w + w := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases lt_or_ge t ((m - 1) * w) with hlt | hge
    · exact hb_pre t hlt
    · rw [show t = (m - 1) * w + (t - (m - 1) * w) by omega, QueryMachine.runFrom_add, hs_last,
        stage4_read_word_prefix singleBit u m K (m - 1) rank (sumQ (m - 1)) bst (t - (m - 1) * w)
          (by omega)]
      have hacc : readWordPart u ((m - 1) * w) w (t - (m - 1) * w) < 2 ^ w :=
        (readWordPart_lt ..).trans (Nat.pow_lt_pow_right one_lt_two (by omega))
      dsimp only
      exact ⟨rfl, rfl, by omega, by omega, hacc, rfl, Nat.mod_lt _ hq_pos, rfl⟩
  · rw [hmw, QueryMachine.runFrom_add, hs_last]
    have hrun1 := QueryMachine.runFrom_succ M u
      ((4, n, m, K), (0, m - 1, w, 0), (rank, sumQ (m - 1), false), bst) (w - 1)
    rw [Nat.sub_add_cancel hw_pos] at hrun1
    rw [hrun1,
      stage4_read_word_prefix singleBit u m K (m - 1) rank (sumQ (m - 1)) bst (w - 1) (by omega),
      step_stage4]
    have h1 : ¬ 1 < crrWordWidth m - (w - 1) := by dsimp only [w]; omega
    have hnotm : ¬ (m - 1) + 1 < m := by omega
    have hread : 2 * readWordPart u ((m - 1) * w) w (w - 1) +
        optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?) = r ⟨m - 1, by omega⟩ := by
      have := readWordPart_succ u ((m - 1) * w) w (w - 1) (by omega)
      rw [show w - 1 + 1 = w by omega, readWordPart_full] at this
      simpa [show w - (w - 1) - 1 = 0 by omega, r] using this
    have hxModQ_eq : ((sumQ (m - 1) + termQ (m - 1)) % q +
        (q - (rank * sliceProdMod 0 m q) % q)) % q = x % q := by
      have hsumAll : (sumQ (m - 1) + termQ (m - 1)) % q =
          (∑ i : Fin m, (crtCoeff ps r i * ((∏ j ∈ Finset.univ.erase i, ps j) % q)) % q) % q := by
        dsimp only [sumQ]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          ← Finset.sum_range_succ (f := termQ) (m - 1), Nat.sub_add_cancel hm,
          ← Fin.sum_univ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by simp [termQ, i.isLt]
      have hprodAll : sliceProdMod 0 m q = (∏ i : Fin m, ps i) % q := by
        rw [sliceProdMod_eq hq_pos, Fin.prod_univ_eq_prod_range]
        simp
      rw [hsumAll, hprodAll, hrank]
      exact crtBaseExt_eq hm (fun i => oddPrime_prime i)
        (fun a b h => Fin.ext (oddPrime_injective h))
        hx hres (mul_prod_oddPrime_lt_two_pow m) hq_pos
    simp only [crrLogStep4_eq, h1, hnotm, ↓reduceIte]
    have hcalc : (sumQ (m - 1) + (((2 * readWordPart u ((m - 1) * w) w (w - 1) +
        optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?)) * sliceInv 0 m (m - 1) %
          nthOddPrime (m - 1)) *
        ((sliceProdMod 0 (m - 1) (nthOddPrime (m + bst.2.1.2.2.2)) *
          sliceProdMod ((m - 1) + 1) (m - 1 - (m - 1)) (nthOddPrime (m + bst.2.1.2.2.2))) %
          nthOddPrime (m + bst.2.1.2.2.2))) % nthOddPrime (m + bst.2.1.2.2.2)) %
        nthOddPrime (m + bst.2.1.2.2.2) = (sumQ (m - 1) + termQ (m - 1)) % q := by
      rw [hread, nthOddPrime_eq (m + bst.2.1.2.2.2), hterm_eq (m - 1) (by omega)]
    -- Substitute `xModQ = x % q`.
    have hfinal : ((sumQ (m - 1) + (((2 * readWordPart u ((m - 1) * w) w (w - 1) +
        optBitNat (u[(m - 1) * w + (w - (w - 1) - 1)]?)) * sliceInv 0 m (m - 1) %
          nthOddPrime (m - 1)) *
        ((sliceProdMod 0 (m - 1) (nthOddPrime (m + bst.2.1.2.2.2)) *
          sliceProdMod ((m - 1) + 1) (m - 1 - (m - 1)) (nthOddPrime (m + bst.2.1.2.2.2))) %
          nthOddPrime (m + bst.2.1.2.2.2))) % nthOddPrime (m + bst.2.1.2.2.2)) %
        nthOddPrime (m + bst.2.1.2.2.2) +
        (nthOddPrime (m + bst.2.1.2.2.2) -
          (rank * sliceProdMod 0 m (nthOddPrime (m + bst.2.1.2.2.2))) %
            nthOddPrime (m + bst.2.1.2.2.2))) %
        nthOddPrime (m + bst.2.1.2.2.2) = x % q := by
      rw [hcalc, nthOddPrime_eq (m + bst.2.1.2.2.2), hxModQ_eq]
    rw [hfinal]

/-- Trace one complete Stage 4 bit extraction (`crrBitSteps m W K * (m * w)` steps) extracting
`x.testBit K`. -/
private theorem stage4_extract_bit (singleBit : Bool) (u : List Bool) {m x K rank : ℕ}
    (hm : 0 < m) (hW_le : crrOutWidth m ≤ u.length) (hK_lt : K < crrOutWidth m)
    (hx : x < ∏ i : Fin m, oddPrime i)
    (hres : ∀ i : Fin m, crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m) =
      x % oddPrime i)
    (hrank : rank = crtRank (fun i : Fin m => oddPrime i)
      (fun i => crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m)) (crrOutWidth m + m + 2))
    (hrank_lt : rank < m) :
    let M := crrLogSpaceQM singleBit
    let n := u.length
    let w := crrWordWidth m
    let W := crrOutWidth m
    let Tbit := crrBitSteps m W K * (m * w)
    let start : CrrLogState := ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), crrBitInit m W K)
    ∃ bstEnd,
      (∀ t < Tbit, (M.runFrom u start t).1.1 = 4 ∧
        CrrLogBounded (crrFieldCap n) (M.runFrom u start t)) ∧
      CrrLogBounded (crrFieldCap n)
        (if singleBit then ((6, n, m, K), (0, 0, 0, 0), (rank, 0, x.testBit K), bstEnd)
         else ((5, n, m, K), (0, 0, 0, 0), (rank, 0, x.testBit K), bstEnd)) ∧
      M.runFrom u start Tbit =
        if singleBit then ((6, n, m, K), (0, 0, 0, 0), (rank, 0, x.testBit K), bstEnd)
        else ((5, n, m, K), (0, 0, 0, 0), (rank, 0, x.testBit K), bstEnd) := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  set w := crrWordWidth m
  set W := crrOutWidth m
  set Tsteps := crrBitSteps m W K
  set start : CrrLogState := ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), crrBitInit m W K)
  have hw_pos : 1 ≤ w := crrWordWidth_pos' m
  have hm_le_n : m ≤ n := (Nat.le_mul_of_pos_right m hw_pos).trans hW_le
  have hw_le_n : w ≤ n := (Nat.le_mul_of_pos_left w hm).trans hW_le
  have hcap := crrLogCap_arith n
  have h2w_cap : 2 ^ w ≤ crrFieldCap n := two_pow_wordWidth_le_cap hm_le_n
  have hx2W : x < 2 ^ W := lt_of_lt_of_le hx (prod_oddPrime_le_two_pow_outWidth m)
  let resFn : ℕ → ℕ := fun idx => x % oddPrime (m + idx)
  let bStep : CRRBitState → CRRBitState := fun st => crrBitStep st (resFn st.2.1.2.2.2)
  obtain ⟨hpreH, hHalt, hOut, hBnd⟩ :=
    crrBitEngine_correct (base := m) (N := W) (K := K) (x := x) (res := resFn) hx2W (fun _ _ => rfl)
  have hTsteps_pos : 0 < Tsteps := by
    dsimp only [Tsteps]; rw [crrBitSteps_eq]
    have hBpos : 0 < crrBitPrec m W K := lt_of_lt_of_le (by omega) (crrBitPrec_ge m W K)
    have hcolpos : 0 < crrBitColLen W K := by
      rw [crrBitColLen_eq]
      have h0 : 0 ∈ Finset.range (W + 4) := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun j => (j + 1) * (K + 1)) (fun _ _ => Nat.zero_le _) h0
      omega
    positivity
  have hbst_cap : ∀ k ≤ Tsteps,
      let bst := bStep^[k] (crrBitInit m W K)
      bst.1.1 ≤ crrFieldCap n ∧ bst.1.2.1 ≤ crrFieldCap n ∧ bst.1.2.2.1 ≤ crrFieldCap n ∧
      bst.1.2.2.2 ≤ crrFieldCap n ∧ bst.2.1.1 ≤ crrFieldCap n ∧ bst.2.1.2.1 ≤ crrFieldCap n ∧
      bst.2.1.2.2.1 ≤ crrFieldCap n ∧ bst.2.1.2.2.2 ≤ crrFieldCap n ∧
      bst.2.2.1 ≤ crrFieldCap n ∧ bst.2.2.2.1 ≤ crrFieldCap n ∧
      oddPrime (m + bst.2.1.2.2.2) ≤ crrFieldCap n := by
    intro k hk
    dsimp only
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hBnd k hk
    have hprec : crrBitPrec m W K ≤ crrFieldCap n :=
      (crrBitPrec_le_poly m W K).trans
        ((Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega) 3)).trans hcap.2.2.2.2.2.1)
    have hcol : crrBitColLen W K + 2 ≤ crrFieldCap n := by
      have hc := crrBitColLen_le W K
      have h1' : (W + 4) ^ 2 * (K + 1) ≤ (n + 4) ^ 2 * (n + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      omega
    have hidx_le : (bStep^[k] (crrBitInit m W K)).2.1.2.2.2 ≤ (n + 4) * (n + 1) :=
      h5.trans (Nat.mul_le_mul (by omega) (by omega))
    have hq_le : oddPrime (m + (bStep^[k] (crrBitInit m W K)).2.1.2.2.2) ≤ crrFieldCap n := by
      have h1' := oddPrime_le_bound (m + (bStep^[k] (crrBitInit m W K)).2.1.2.2.2)
      have h2' : oddPrimeBound (m + (bStep^[k] (crrBitInit m W K)).2.1.2.2.2) ≤
          oddPrimeBound (n + (n + 4) * (n + 1)) := oddPrimeBound_mono (by omega)
      exact (h1'.trans h2').trans hcap.2.2.2.2.1
    rw [h1]
    dsimp only [bStep] at h2 h3 h4 h5 h6 h7 hidx_le hq_le ⊢
    have hidx_cap : (n + 4) * (n + 1) ≤ crrFieldCap n := by
      have : (n + 4) * (n + 1) ≤ (n + 4) ^ 2 * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      omega
    exact ⟨by omega, by omega, by omega, hprec, by omega, by omega, by omega, by omega,
      by omega, by omega, hq_le⟩
  have hiter : ∀ k < Tsteps,
      (∀ t < k * (m * w), (M.runFrom u start t).1.1 = 4 ∧
        CrrLogBounded (crrFieldCap n) (M.runFrom u start t)) ∧
      M.runFrom u start (k * (m * w)) =
        ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), bStep^[k] (crrBitInit m W K)) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun t ht => by simp at ht, by simp [start]⟩
    | succ k ih =>
      obtain ⟨ihb, ihs⟩ := ih (by omega)
      obtain ⟨hstep_b, hstep_e⟩ :=
        stage4_baseExt_step singleBit u hm hx hres hrank (bStep^[k] (crrBitInit m W K))
      have hnotH : crrBitHalted (bStep^[k + 1] (crrBitInit m W K)) = false := hpreH (k + 1) hk
      have hbst_next : crrBitStep (bStep^[k] (crrBitInit m W K))
          (x % oddPrime (m + (bStep^[k] (crrBitInit m W K)).2.1.2.2.2)) =
          bStep^[k + 1] (crrBitInit m W K) :=
        (Function.iterate_succ_apply' bStep k (crrBitInit m W K)).symm
      rw [hbst_next, hnotH] at hstep_e
      have hbc := hbst_cap k (by omega)
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases lt_or_ge t (k * (m * w)) with hlt | hge
        · exact ihb t hlt
        · rw [show t = k * (m * w) + (t - k * (m * w)) by omega, QueryMachine.runFrom_add, ihs]
          have ht' : t - k * (m * w) < m * w := by rw [Nat.succ_mul] at ht; omega
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hstep_b (t - k * (m * w)) ht'
          refine ⟨by rw [e1], ?_⟩
          rcases hst_eq : M.runFrom u ((4, n, m, K), (0, 0, w, 0), (rank, 0, false),
              bStep^[k] (crrBitInit m W K)) (t - k * (m * w)) with
            ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, bst0⟩
          rw [hst_eq] at e1 e2 e3 e4 e5 e6 e7 e8
          dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
          rcases e1 with ⟨rfl, rfl, rfl, rfl⟩
          subst e2 e6 e8
          have hq_cap := hbc.2.2.2.2.2.2.2.2.2.2
          rw [CrrLogBounded_iff]; dsimp only
          dsimp only [w, W, n] at e4 e5 e7 hw_le_n h2w_cap hK_lt hW_le hm_le_n hcap hq_cap ⊢
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1, hbc.2.2.2.2.1,
            hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.1,
            hbc.2.2.2.2.2.2.2.2.2.1⟩
      · rw [Nat.succ_mul, QueryMachine.runFrom_add, ihs, hstep_e]; rfl
  obtain ⟨hb_pre, hs_pre⟩ := hiter (Tsteps - 1) (by omega)
  obtain ⟨hstep_b, hstep_e⟩ :=
    stage4_baseExt_step singleBit u hm hx hres hrank (bStep^[Tsteps - 1] (crrBitInit m W K))
  have hbst_last : crrBitStep (bStep^[Tsteps - 1] (crrBitInit m W K))
      (x % oddPrime (m + (bStep^[Tsteps - 1] (crrBitInit m W K)).2.1.2.2.2)) =
      bStep^[Tsteps] (crrBitInit m W K) := by
    conv_rhs => rw [show Tsteps = (Tsteps - 1) + 1 by omega, Function.iterate_succ_apply']
  rw [hbst_last, hHalt, hOut] at hstep_e
  have hbc_pre := hbst_cap (Tsteps - 1) (by omega)
  have hbc_end := hbst_cap Tsteps le_rfl
  refine ⟨bStep^[Tsteps] (crrBitInit m W K), fun t ht => ?_, ?_, ?_⟩
  · rcases lt_or_ge t ((Tsteps - 1) * (m * w)) with hlt | hge
    · exact hb_pre t hlt
    · rw [show t = (Tsteps - 1) * (m * w) + (t - (Tsteps - 1) * (m * w)) by omega,
        QueryMachine.runFrom_add, hs_pre]
      have ht' : t - (Tsteps - 1) * (m * w) < m * w := by
        have : Tsteps * (m * w) = (Tsteps - 1) * (m * w) + m * w := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hTsteps_pos]
        omega
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hstep_b _ ht'
      refine ⟨by rw [e1], ?_⟩
      rcases hst_eq : M.runFrom u ((4, n, m, K), (0, 0, w, 0), (rank, 0, false),
          bStep^[Tsteps - 1] (crrBitInit m W K)) (t - (Tsteps - 1) * (m * w)) with
        ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, bst0⟩
      rw [hst_eq] at e1 e2 e3 e4 e5 e6 e7 e8
      dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
      rcases e1 with ⟨rfl, rfl, rfl, rfl⟩
      subst e2 e6 e8
      have hq_cap := hbc_pre.2.2.2.2.2.2.2.2.2.2
      rw [CrrLogBounded_iff]; dsimp only
      dsimp only [w, W, n] at e4 e5 e7 hw_le_n h2w_cap hK_lt hW_le hm_le_n hcap hq_cap ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, hbc_pre.1, hbc_pre.2.1, hbc_pre.2.2.1, hbc_pre.2.2.2.1,
        hbc_pre.2.2.2.2.1, hbc_pre.2.2.2.2.2.1, hbc_pre.2.2.2.2.2.2.1, hbc_pre.2.2.2.2.2.2.2.1,
        hbc_pre.2.2.2.2.2.2.2.2.1, hbc_pre.2.2.2.2.2.2.2.2.2.1⟩
  · cases singleBit <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; rw [CrrLogBounded_iff]; dsimp only;
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, hbc_end.1, hbc_end.2.1, hbc_end.2.2.1, hbc_end.2.2.2.1,
          hbc_end.2.2.2.2.1, hbc_end.2.2.2.2.2.1, hbc_end.2.2.2.2.2.2.1, hbc_end.2.2.2.2.2.2.2.1,
          hbc_end.2.2.2.2.2.2.2.2.1, hbc_end.2.2.2.2.2.2.2.2.2.1⟩)
  · rw [show Tsteps * (m * w) = (Tsteps - 1) * (m * w) + m * w by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hTsteps_pos],
      QueryMachine.runFrom_add, hs_pre, hstep_e]
    rfl

/-- Splitting `QueryMachine.outputFrom` across two consecutive unhalted segments. -/
private theorem outputFrom_add {σ : Type*} (M : QueryMachine σ) (u : List Bool) (s : σ)
    (t1 t2 : ℕ) (hpre : ∀ t < t1, M.halted (M.runFrom u s t) = false) :
    M.outputFrom u s (t1 + t2) =
      ((List.range t1).map fun i =>
        M.emit (M.runFrom u s i, M.read u (M.runFrom u s i))).flatten ++
      M.outputFrom u (M.runFrom u s t1) t2 := by
  unfold QueryMachine.outputFrom QueryMachine.output
  change ((List.range (t1 + t2)).map fun i =>
      if M.halted (M.runFrom u s i) then []
      else M.emit (M.runFrom u s i, M.read u (M.runFrom u s i))).flatten ++
      M.finish (M.runFrom u s (t1 + t2)) =
    ((List.range t1).map fun i => M.emit (M.runFrom u s i, M.read u (M.runFrom u s i))).flatten ++
      (((List.range t2).map fun i =>
        if M.halted (M.runFrom u (M.runFrom u s t1) i) then []
        else M.emit (M.runFrom u (M.runFrom u s t1) i,
          M.read u (M.runFrom u (M.runFrom u s t1) i))).flatten ++
        M.finish (M.runFrom u (M.runFrom u s t1) t2))
  rw [List.range_add, List.map_append, List.flatten_append, List.append_assoc,
    QueryMachine.runFrom_add]
  congr 1
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [hpre i (List.mem_range.mp hi)]; rfl
  · congr 1; congr 1
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, QueryMachine.runFrom_add]

private theorem outputFrom_add_silent {σ : Type*} (M : QueryMachine σ) (u : List Bool) (s : σ)
    (t1 t2 : ℕ) (hpre : ∀ t < t1, M.halted (M.runFrom u s t) = false)
    (hsilent : ∀ t < t1, M.emit (M.runFrom u s t, M.read u (M.runFrom u s t)) = []) :
    M.outputFrom u s (t1 + t2) = M.outputFrom u (M.runFrom u s t1) t2 := by
  rw [outputFrom_add M u s t1 t2 hpre]
  have hnil : ((List.range t1).map fun i =>
      M.emit (M.runFrom u s i, M.read u (M.runFrom u s i))).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact hsilent i (List.mem_range.mp hi)
  rw [hnil, List.nil_append]

/-- Trace Stages 4 & 5 in full mode (`singleBit = false`) over bits `K, K + 1, ..., W - 1`. -/
private theorem stage45_full_run (u : List Bool) {m x rank : ℕ}
    (hm : 0 < m) (hW_eq : u.length = crrOutWidth m)
    (hx : x < ∏ i : Fin m, oddPrime i)
    (hres : ∀ i : Fin m, crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m) =
      x % oddPrime i)
    (hrank : rank = crtRank (fun i : Fin m => oddPrime i)
      (fun i => crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m)) (crrOutWidth m + m + 2))
    (hrank_lt : rank < m) :
    let M := crrLogSpaceQM false
    let w := crrWordWidth m
    let W := crrOutWidth m
    ∀ rem ≤ W, rem > 0 →
      let K := W - rem
      let start : CrrLogState :=
        ((4, u.length, m, K), (0, 0, w, 0), (rank, 0, false), crrBitInit m W K)
      ∃ d, M.halted (M.runFrom u start d) = true ∧
        (∀ t < d, M.halted (M.runFrom u start t) = false) ∧
        (∀ t ≤ d, CrrLogBounded (crrFieldCap u.length) (M.runFrom u start t)) ∧
        M.outputFrom u start d =
          (List.range rem).map fun j => x.testBit (K + j) := by
  dsimp only
  set M := crrLogSpaceQM false
  set w := crrWordWidth m
  set W := crrOutWidth m
  intro rem hremW hremPos
  induction rem with
  | zero => omega
  | succ rem ih =>
    set K := W - (rem + 1)
    have hK_lt : K < W := by omega
    set start : CrrLogState :=
      ((4, u.length, m, K), (0, 0, w, 0), (rank, 0, false), crrBitInit m W K)
    obtain ⟨bstEnd, hb4, hb5, hend4⟩ :=
      stage4_extract_bit false u hm hW_eq.ge hK_lt hx hres hrank hrank_lt
    simp only [Bool.false_eq_true, ↓reduceIte] at hb4 hb5 hend4
    set Tbit := crrBitSteps m W K * (m * w)
    have hpre4 : ∀ t < Tbit, M.halted (M.runFrom u start t) = false := fun t ht =>
      halted_of_stage_ne_six (by rw [(hb4 t ht).1]; decide)
    have hsil4 : ∀ t < Tbit, M.emit (M.runFrom u start t, M.read u (M.runFrom u start t)) = [] :=
      fun t ht => emit_of_stage_ne_five (by rw [(hb4 t ht).1]; decide)
    set s5 : CrrLogState := ((5, u.length, m, K), (0, 0, 0, 0), (rank, 0, x.testBit K), bstEnd)
    have hend4' : M.runFrom u start Tbit = s5 := hend4
    rcases Nat.eq_zero_or_pos rem with rfl | hremPos'
    · -- Last bit: `K + 1 = W`, Stage 5 halts in 1 step.
      have hnotlt : ¬ K + 1 < W := by omega
      have hs5_step : M.runFrom u s5 1 =
          ((6, u.length, m, K + 1), (0, 0, 0, 0), (rank, 0, false), bstEnd) := by
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, step_stage5]
        simp only [crrLogStep5_eq, show m * crrWordWidth m = W from rfl, hnotlt, ↓reduceIte]
      have hcap := crrLogCap_arith u.length
      have hb6 : CrrLogBounded (crrFieldCap u.length)
          ((6, u.length, m, K + 1), (0, 0, 0, 0), (rank, 0, false), bstEnd) := by
        rw [CrrLogBounded_iff] at hb5 ⊢; dsimp only at hb5 ⊢
        rcases hb5 with ⟨_, h2, h3, _, _, _, _, _, h9, _, d1, d2, d3, d4, e1, e2, e3, e4, f1, f2⟩
        exact ⟨by omega, h2, h3, by omega, by omega, by omega, by omega, by omega, h9, by omega,
          d1, d2, d3, d4, e1, e2, e3, e4, f1, f2⟩
      refine ⟨Tbit + 1, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
      · rw [QueryMachine.runFrom_add, hend4', hs5_step]; rfl
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
        · exact hpre4 t hlt
        · rw [hend4']; rfl
      · rcases lt_or_eq_of_le ht with hlt | rfl
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact (hb4 t hlt').2
          · rw [hend4']; exact hb5
        · rw [QueryMachine.runFrom_add, hend4', hs5_step]; exact hb6
      · rw [outputFrom_add_silent M u start Tbit 1 hpre4 hsil4, hend4',
          outputFrom_add M u s5 1 0 (fun t ht => by
            have : t = 0 := by omega
            subst this; rfl)]
        simp [M, crrLogSpaceQM_emit, crrLogSpaceQM_finish, QueryMachine.outputFrom,
          QueryMachine.output, s5]
    · -- More bits remain: `K + 1 < W`, Stage 5 transitions to Stage 4 at `K + 1 = W - rem`.
      have hK1lt : K + 1 < W := by omega
      have hK1eq : K + 1 = W - rem := by omega
      have hs5_step : M.runFrom u s5 1 =
          ((4, u.length, m, W - rem), (0, 0, w, 0),
            (rank, 0, false), crrBitInit m W (W - rem)) := by
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, step_stage5, crrLogStep5_eq]
        dsimp only
        rw [ite_eq_left (show K + 1 < m * crrWordWidth m from hK1lt), hK1eq]
      obtain ⟨dRest, hHaltR, hPreR, hBndR, hOutR⟩ := ih (by omega) hremPos'
      refine ⟨Tbit + 1 + dRest, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
      · rw [QueryMachine.runFrom_add, QueryMachine.runFrom_add, hend4', hs5_step]
        exact hHaltR
      · rcases lt_or_ge t Tbit with hlt | hge
        · exact hpre4 t hlt
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hend4']; rfl
          · rw [show t = Tbit + 1 + (t - (Tbit + 1)) by omega,
              QueryMachine.runFrom_add, QueryMachine.runFrom_add, hend4', hs5_step]
            exact hPreR _ (by omega)
      · rcases lt_or_ge t Tbit with hlt | hge
        · exact (hb4 t hlt).2
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hend4']; exact hb5
          · rw [show t = Tbit + 1 + (t - (Tbit + 1)) by omega,
              QueryMachine.runFrom_add, QueryMachine.runFrom_add, hend4', hs5_step]
            exact hBndR _ (by omega)
      · rw [add_assoc, outputFrom_add_silent M u start Tbit (1 + dRest) hpre4 hsil4, hend4',
          outputFrom_add M u s5 1 dRest (fun t ht => by
            have : t = 0 := by omega
            subst this; rfl), hs5_step, hOutR]
        simp only [List.range_one, List.map_singleton, QueryMachine.runFrom_zero, M,
          crrLogSpaceQM_emit, s5, Bool.not_false, Bool.true_and, decide_true, ↓reduceIte,
          List.flatten_singleton, List.singleton_append]
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply]
        congr 1; omega

/-- Master correctness and logarithmic-space state bound for `crrLogSpaceQM singleBit`. -/
private theorem crrLogSpaceQM_correct (singleBit : Bool) (u : List Bool) :
    let M := crrLogSpaceQM singleBit
    ∃ T, M.halted (M.run u T) = true ∧
      (∀ t < T, M.halted (M.run u t) = false) ∧
      (∀ t ≤ T, CrrLogBounded (crrFieldCap u.length) (M.run u t)) ∧
      M.output u T =
        if singleBit then encBool (crrBitIndicator u) else crrToBinary u := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  have hcap := crrLogCap_arith n
  -- Stage 0 (`n + 1` steps).
  obtain ⟨hs0_pre, hs0_end⟩ := stage0_run singleBit u
  set s1 : CrrLogState := ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
  have hs0_end' : M.runFrom u crrLogInit (n + 1) = s1 := hs0_end
  have h0_pre : ∀ t < n + 1, M.halted (M.run u t) = false := fun t ht =>
    halted_of_stage_ne_six (by rw [hs0_pre t (Nat.lt_succ_iff.mp ht)]; dsimp only; omega)
  have h0_sil : ∀ t < n + 1, M.emit (M.run u t, M.read u (M.run u t)) = [] := fun t ht =>
    emit_of_stage_ne_five (by rw [hs0_pre t (Nat.lt_succ_iff.mp ht)]; dsimp only; omega)
  have h0_bnd : ∀ t < n + 1, CrrLogBounded (crrFieldCap n) (M.run u t) := fun t ht => by
    rw [hs0_pre t (Nat.lt_succ_iff.mp ht)]
    rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega
  -- Stage 1 (`d1` steps).
  obtain ⟨d1, m, hm1, hm_le, hs1_pre, hs1_end⟩ := stage1_run singleBit u
  have h1_pre : ∀ t < d1, M.halted (M.runFrom u s1 t) = false := fun t ht =>
    halted_of_stage_ne_six (by rw [(hs1_pre t ht).1]; dsimp only; omega)
  have h1_sil : ∀ t < d1, M.emit (M.runFrom u s1 t, M.read u (M.runFrom u s1 t)) = [] :=
    fun t ht => emit_of_stage_ne_five (by rw [(hs1_pre t ht).1]; dsimp only; omega)
  have h1_bnd : ∀ t < d1, CrrLogBounded (crrFieldCap n) (M.runFrom u s1 t) := fun t ht => by
    obtain ⟨heq, hle⟩ := hs1_pre t ht
    rw [heq]; rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega
  have h01_pre : ∀ t < n + 1 + d1, M.halted (M.runFrom u crrLogInit t) = false := fun t ht => by
    rcases lt_or_ge t (n + 1) with ht0 | ht0
    · exact h0_pre t ht0
    · rw [show t = (n + 1) + (t - (n + 1)) by omega, QueryMachine.runFrom_add, hs0_end']
      exact h1_pre _ (by omega)
  have h01_bnd : ∀ t < n + 1 + d1, CrrLogBounded (crrFieldCap n) (M.runFrom u crrLogInit t) :=
    fun t ht => by
      rcases lt_or_ge t (n + 1) with ht0 | ht0
      · exact h0_bnd t ht0
      · rw [show t = (n + 1) + (t - (n + 1)) by omega, QueryMachine.runFrom_add, hs0_end']
        exact h1_bnd _ (by omega)
  -- Branch on whether `crrTargetLen singleBit m = n`.
  by_cases hL : crrTargetLen singleBit m = n
  · rw [ite_eq_left hL] at hs1_end
    set w := crrWordWidth m
    set W := crrOutWidth m
    set kW := Nat.clog 2 (W + 1)
    set s2 : CrrLogState := ((2, n, m, 0), (0, 0, w, 0), (0, 0, false), crrBitZero)
    have hs2_reach : M.runFrom u crrLogInit (n + 1 + d1) = s2 := by
      rw [QueryMachine.runFrom_add, hs0_end', hs1_end]
    have hW_le : W ≤ n := hL ▸ outWidth_le_targetLen singleBit m
    have h2_all := stage2_run singleBit u hm1 hL
    dsimp only at h2_all
    by_cases hvalid : ∀ i < m, crrReadWord u (i * w) w < oddPrime i
    · rw [dite_eq_left hvalid] at h2_all
      obtain ⟨x, hxlt, hxmod⟩ :=
        exists_crt_oddPrime (fun i : Fin m => crrReadWord u (i.val * w) w)
          (fun i => hvalid i.val i.isLt)
      have hres : ∀ i : Fin m, crrReadWord u (i.val * w) w = x % oddPrime i :=
        fun i => (hxmod i).symm
      cases singleBit
      · -- Full mode (`singleBit = false`), valid CRR input!
        simp only [Bool.false_eq_true, ↓reduceIte] at h2_all ⊢
        obtain ⟨h2_bnd_st, h2_end⟩ := h2_all
        have hW_eq : n = W := by rw [← hL]; rfl
        have h2_pre : ∀ t < m * w, M.halted (M.runFrom u s2 t) = false := fun t ht =>
          halted_of_stage_ne_six (by rw [(h2_bnd_st t ht).1]; decide)
        have h2_sil : ∀ t < m * w, M.emit (M.runFrom u s2 t, M.read u (M.runFrom u s2 t)) = [] :=
          fun t ht => emit_of_stage_ne_five (by rw [(h2_bnd_st t ht).1]; decide)
        set s3 : CrrLogState := ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero)
        have hs3_reach : M.runFrom u crrLogInit (n + 1 + d1 + m * w) = s3 := by
          rw [QueryMachine.runFrom_add, hs2_reach, h2_end]
        obtain ⟨hrank_lt, h3_bnd_st, h3_end⟩ :=
          stage3_run false u hm1 hW_le (Nat.zero_le W) hxlt hres
        set B0 := W + m + 2
        have h3_pre : ∀ t < B0 * (m * w), M.halted (M.runFrom u s3 t) = false := fun t ht =>
          halted_of_stage_ne_six (by rw [(h3_bnd_st t ht).1]; decide)
        have h3_sil : ∀ t < B0 * (m * w),
            M.emit (M.runFrom u s3 t, M.read u (M.runFrom u s3 t)) = [] := fun t ht =>
          emit_of_stage_ne_five (by rw [(h3_bnd_st t ht).1]; decide)
        have hWpos : 0 < W := Nat.mul_pos hm1 (crrWordWidth_pos' m)
        obtain ⟨d45, h45_halt, h45_pre, h45_bnd, h45_out⟩ :=
          stage45_full_run u hm1 hW_eq hxlt hres rfl hrank_lt W le_rfl hWpos
        rw [Nat.sub_self] at h45_halt h45_pre h45_bnd h45_out
        set Tpre := n + 1 + d1 + m * w + B0 * (m * w)
        have hreach : M.runFrom u crrLogInit Tpre =
            ((4, n, m, 0), (0, 0, w, 0),
              (crtRank (fun i : Fin m => oddPrime i) (fun i => crrReadWord u (i.val * w) w) B0,
                0, false), crrBitInit m W 0) := by
          rw [QueryMachine.runFrom_add, hs3_reach, h3_end]
        refine ⟨Tpre + d45, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
        · change M.halted (M.runFrom u crrLogInit _) = true
          rw [QueryMachine.runFrom_add, hreach]; exact h45_halt
        · change M.halted (M.runFrom u crrLogInit t) = false
          rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
          · exact h01_pre t ht1
          · rcases lt_or_ge t (n + 1 + d1 + m * w) with ht2 | ht2
            · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                QueryMachine.runFrom_add, hs2_reach]; exact h2_pre _ (by omega)
            · rcases lt_or_ge t Tpre with ht3 | ht3
              · rw [show t = (n + 1 + d1 + m * w) + (t - (n + 1 + d1 + m * w)) by omega,
                  QueryMachine.runFrom_add, hs3_reach]; exact h3_pre _ (by omega)
              · rw [show t = Tpre + (t - Tpre) by omega, QueryMachine.runFrom_add, hreach]
                exact h45_pre _ (by omega)
        · change CrrLogBounded (crrFieldCap n) (M.runFrom u crrLogInit t)
          rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
          · exact h01_bnd t ht1
          · rcases lt_or_ge t (n + 1 + d1 + m * w) with ht2 | ht2
            · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                QueryMachine.runFrom_add, hs2_reach]
              exact (h2_bnd_st _ (show t - (n + 1 + d1) < m * w by omega)).2
            · rcases lt_or_ge t Tpre with ht3 | ht3
              · rw [show t = (n + 1 + d1 + m * w) + (t - (n + 1 + d1 + m * w)) by omega,
                  QueryMachine.runFrom_add, hs3_reach]
                exact (h3_bnd_st _ (show t - (n + 1 + d1 + m * w) < B0 * (m * w) by omega)).2
              · rw [show t = Tpre + (t - Tpre) by omega, QueryMachine.runFrom_add, hreach]
                exact h45_bnd _ (by omega)
        · change M.outputFrom u crrLogInit (Tpre + d45) = crrToBinary u
          rw [show Tpre + d45 = (n + 1) + (d1 + (m * w + (B0 * (m * w) + d45))) by omega,
            outputFrom_add_silent M u crrLogInit (n + 1) _ h0_pre h0_sil, hs0_end',
            outputFrom_add_silent M u s1 d1 _ h1_pre h1_sil, hs1_end,
            outputFrom_add_silent M u s2 (m * w) _ h2_pre h2_sil, h2_end,
            outputFrom_add_silent M u s3 (B0 * (m * w)) d45 h3_pre h3_sil, h3_end, h45_out,
            crrToBinary_eq_of_valid hm1 hW_eq hxlt hres]
          refine List.ext_getElem (by simp [W]) fun j hj1 hj2 => ?_
          simp
      · -- Single-bit mode (`singleBit = true`), valid residues!
        simp only [↓reduceIte] at h2_all ⊢
        obtain ⟨h2_bnd_st, h2_end⟩ := h2_all
        set K := crrReadWord u W kW
        have hL_slice : n = crrSliceLen m := by
          rw [← hL, crrTargetLen_true]
        have hW_kW : W + kW = u.length := by
          simpa [crrSliceLen_eq, W, kW] using hL_slice.symm
        have hKeq : (BitString.equivFin kW
            (BitString.sndBits (fun j : Fin (crrSliceLen m) => u[j.val]'(by omega))) : ℕ) = K := by
          simpa [BitString.sndBits, K, W, kW] using
            equivFin_eq_crrReadWord (u := u) (offset := W) (width := kW) hW_kW.le
        have hreq_fn : ∀ i : Fin m, (BitString.equivFin w (fun b : Fin w =>
            BitString.fstBits (fun j : Fin (crrSliceLen m) => u[j.val]'(by omega))
              (crrResWire m w i b)) : ℕ) = crrReadWord u (i.val * w) w := fun i => by
          have hle : i.val * w + w ≤ u.length := by
            have h1 : (i.val + 1) * w ≤ m * w := Nat.mul_le_mul_right w i.isLt
            rw [Nat.succ_mul] at h1; have hW_le' : m * w ≤ u.length := hW_le; omega
          simpa [BitString.fstBits, crrResWire_val] using
            equivFin_eq_crrReadWord (u := u) (offset := i.val * w) (width := w) hle
        have hmem_iff : u ∈ crrBitLanguage ↔ K < W ∧ x.testBit K = true := by
          rw [mem_crrBitLanguage_iff]
          constructor
          · rintro ⟨m', hm', heq, hK', x', hx', hres', hbit'⟩
            have hmm : m' = m := crrSliceLen_strictMono'.injective (heq.symm.trans hL_slice)
            subst m'; rw [hKeq] at hK' hbit'
            have hxx : x' = x := crt_unique_oddPrime hx' hxlt fun i => by
              have hri := hres' i; rw [hreq_fn i, hres i] at hri; exact hri.symm
            subst x'; exact ⟨hK', hbit'⟩
          · rintro ⟨hKlt, hbit⟩
            refine ⟨m, hm1, hL_slice, by rwa [hKeq], x, hxlt, fun i => ?_, by rwa [hKeq]⟩
            rw [hreq_fn i, hres i]
        have h2_pre : ∀ t < m * w + kW, M.halted (M.runFrom u s2 t) = false := fun t ht =>
          halted_of_stage_ne_six (by rw [(h2_bnd_st t ht).1]; decide)
        by_cases hKlt : K < W
        · rw [ite_eq_left hKlt] at h2_end
          set s3 : CrrLogState := ((3, n, m, K), (0, 0, w, 0), (m, 0, false), crrBitZero)
          have hs3_reach : M.runFrom u crrLogInit (n + 1 + d1 + (m * w + kW)) = s3 := by
            rw [QueryMachine.runFrom_add, hs2_reach, h2_end]
          obtain ⟨hrank_lt, h3_bnd_st, h3_end⟩ := stage3_run true u hm1 hW_le hKlt.le hxlt hres
          set B0 := W + m + 2
          have h3_pre : ∀ t < B0 * (m * w), M.halted (M.runFrom u s3 t) = false := fun t ht =>
            halted_of_stage_ne_six (by rw [(h3_bnd_st t ht).1]; decide)
          have hs4_reach : M.runFrom u crrLogInit (n + 1 + d1 + (m * w + kW) + B0 * (m * w)) =
              ((4, n, m, K), (0, 0, w, 0),
                (crtRank (fun i : Fin m => oddPrime i)
                  (fun i => crrReadWord u (i.val * w) w) B0, 0, false), crrBitInit m W K) := by
            rw [QueryMachine.runFrom_add, hs3_reach, h3_end]
          obtain ⟨bstEnd, h4_bnd_st, h6_bnd, h4_end⟩ :=
            stage4_extract_bit true u hm1 hW_le hKlt hxlt hres rfl hrank_lt
          simp only [↓reduceIte] at h4_bnd_st h6_bnd h4_end
          set Tbit := crrBitSteps m W K * (m * w)
          have h4_pre : ∀ t < Tbit, M.halted (M.runFrom u _ t) = false := fun t ht =>
            halted_of_stage_ne_six (by rw [(h4_bnd_st t ht).1]; decide)
          set Ttot := n + 1 + d1 + (m * w + kW) + B0 * (m * w) + Tbit
          have hfin : M.run u Ttot =
              ((6, n, m, K), (0, 0, 0, 0),
                (crtRank (fun i : Fin m => oddPrime i) (fun i => crrReadWord u (i.val * w) w) B0,
                  0, x.testBit K), bstEnd) := by
            change M.runFrom u crrLogInit Ttot = _
            rw [QueryMachine.runFrom_add, hs4_reach, h4_end]
          refine ⟨Ttot, by rw [hfin]; rfl, fun t ht => ?_, fun t ht => ?_, ?_⟩
          · change M.halted (M.runFrom u crrLogInit t) = false
            rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
            · exact h01_pre t ht1
            · rcases lt_or_ge t (n + 1 + d1 + (m * w + kW)) with ht2 | ht2
              · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                  QueryMachine.runFrom_add, hs2_reach]; exact h2_pre _ (by omega)
              · rcases lt_or_ge t (n + 1 + d1 + (m * w + kW) + B0 * (m * w)) with ht3 | ht3
                · rw [show t = (n + 1 + d1 + (m * w + kW)) + (t - (n + 1 + d1 + (m * w + kW)))
                      by omega, QueryMachine.runFrom_add, hs3_reach]; exact h3_pre _ (by omega)
                · rw [show t = (n + 1 + d1 + (m * w + kW) + B0 * (m * w)) +
                      (t - (n + 1 + d1 + (m * w + kW) + B0 * (m * w))) by omega,
                    QueryMachine.runFrom_add, hs4_reach]; exact h4_pre _ (by omega)
          · rcases lt_or_eq_of_le ht with hlt | rfl
            · change CrrLogBounded (crrFieldCap n) (M.runFrom u crrLogInit t)
              rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
              · exact h01_bnd t ht1
              · rcases lt_or_ge t (n + 1 + d1 + (m * w + kW)) with ht2 | ht2
                · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                    QueryMachine.runFrom_add, hs2_reach]
                  exact (h2_bnd_st _ (show t - (n + 1 + d1) < m * w + kW by omega)).2
                · rcases lt_or_ge t (n + 1 + d1 + (m * w + kW) + B0 * (m * w)) with ht3 | ht3
                  · rw [show t = (n + 1 + d1 + (m * w + kW)) + (t - (n + 1 + d1 + (m * w + kW)))
                        by omega, QueryMachine.runFrom_add, hs3_reach]
                    exact (h3_bnd_st _
                      (show t - (n + 1 + d1 + (m * w + kW)) < B0 * (m * w) by omega)).2
                  · rw [show t = (n + 1 + d1 + (m * w + kW) + B0 * (m * w)) +
                        (t - (n + 1 + d1 + (m * w + kW) + B0 * (m * w))) by omega,
                      QueryMachine.runFrom_add, hs4_reach]
                    exact (h4_bnd_st _ (by omega)).2
            · rw [hfin]; exact h6_bnd
          · rw [M.output_eq_finish_of_emit_nil u
                (fun _ => by simp [M, crrLogSpaceQM_emit]), hfin]
            simp only [M, crrLogSpaceQM_finish, ↓reduceIte, encBool_apply, crrBitIndicator]
            congr 1
            classical
            rw [Bool.eq_iff_iff, decide_eq_true_eq, hmem_iff]
            exact ⟨fun h => ⟨hKlt, h⟩, fun h => h.2⟩
        · -- `K ≥ W`: rejected at end of Stage 2!
          rw [ite_eq_right hKlt] at h2_end
          set Ttot := n + 1 + d1 + (m * w + kW)
          have hfin : M.run u Ttot = ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
            change M.runFrom u crrLogInit Ttot = _; rw [QueryMachine.runFrom_add, hs2_reach, h2_end]
          refine ⟨Ttot, by rw [hfin]; rfl, fun t ht => ?_, fun t ht => ?_, ?_⟩
          · change M.halted (M.runFrom u crrLogInit t) = false
            rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
            · exact h01_pre t ht1
            · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                QueryMachine.runFrom_add, hs2_reach]; exact h2_pre _ (by omega)
          · rcases lt_or_eq_of_le ht with hlt | rfl
            · change CrrLogBounded (crrFieldCap n) (M.runFrom u crrLogInit t)
              rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
              · exact h01_bnd t ht1
              · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
                  QueryMachine.runFrom_add, hs2_reach]
                exact (h2_bnd_st _ (show t - (n + 1 + d1) < m * w + kW by omega)).2
            · rw [hfin]; rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega
          · rw [M.output_eq_finish_of_emit_nil u
                (fun _ => by simp [M, crrLogSpaceQM_emit]), hfin]
            simp only [M, crrLogSpaceQM_finish, ↓reduceIte, encBool_apply, crrBitIndicator]
            have hnotmem : u ∉ crrBitLanguage := fun h => hKlt (hmem_iff.mp h).1
            simp [hnotmem]
    · -- Invalid residue (`¬ ∀ i < m, r_i < oddPrime i`): rejected in Stage 2!
      rw [dite_eq_right hvalid] at h2_all
      obtain ⟨d2, h2_bnd_st, h2_end⟩ := h2_all
      have h2_pre : ∀ t < d2, M.halted (M.runFrom u s2 t) = false := fun t ht =>
        halted_of_stage_ne_six (by rw [(h2_bnd_st t ht).1]; decide)
      have h2_sil : ∀ t < d2, M.emit (M.runFrom u s2 t, M.read u (M.runFrom u s2 t)) = [] :=
        fun t ht => emit_of_stage_ne_five (by rw [(h2_bnd_st t ht).1]; decide)
      set Ttot := n + 1 + d1 + d2
      have hfin : M.run u Ttot = ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
        change M.runFrom u crrLogInit Ttot = _; rw [QueryMachine.runFrom_add, hs2_reach, h2_end]
      refine ⟨Ttot, by rw [hfin]; rfl, fun t ht => ?_, fun t ht => ?_, ?_⟩
      · change M.halted (M.runFrom u crrLogInit t) = false
        rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
        · exact h01_pre t ht1
        · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
            QueryMachine.runFrom_add, hs2_reach]; exact h2_pre _ (by omega)
      · rcases lt_or_eq_of_le ht with hlt | rfl
        · change CrrLogBounded (crrFieldCap n) (M.runFrom u crrLogInit t)
          rcases lt_or_ge t (n + 1 + d1) with ht1 | ht1
          · exact h01_bnd t ht1
          · rw [show t = (n + 1 + d1) + (t - (n + 1 + d1)) by omega,
              QueryMachine.runFrom_add, hs2_reach]; exact (h2_bnd_st _ (by omega)).2
        · rw [hfin]; rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega
      · change M.outputFrom u crrLogInit Ttot = _
        rw [show Ttot = (n + 1) + (d1 + (d2 + 0)) by omega,
          outputFrom_add_silent M u crrLogInit (n + 1) _ h0_pre h0_sil, hs0_end',
          outputFrom_add_silent M u s1 d1 _ h1_pre h1_sil, hs1_end,
          outputFrom_add_silent M u s2 d2 0 h2_pre h2_sil, h2_end]
        cases singleBit
        · have hnot : ¬ ∃ m', 0 < m' ∧ u.length = crrOutWidth m' ∧
              ∀ i < m', crrReadWord u (i * crrWordWidth m') (crrWordWidth m') < oddPrime i := by
            rintro ⟨m', hm', heq, hval'⟩
            have hmm : m' = m := crrOutWidth_strictMono.injective (heq.symm.trans hL.symm)
            subst m'; exact hvalid hval'
          simp [M, crrLogSpaceQM_finish, QueryMachine.outputFrom, QueryMachine.output,
            crrToBinary_eq_nil_of_not hnot]
        · have hnot : u ∉ crrBitLanguage := by
            rintro ⟨m', hm', heq, -, x', -, hres', -⟩
            have hL' : crrSliceLen m = n := by
              rw [← hL, crrTargetLen_true]
            have hmm : m' = m := crrSliceLen_strictMono'.injective (heq.symm.trans hL'.symm)
            subst m'; refine hvalid fun i hi => ?_
            have hle : i * w + w ≤ u.length := by
              have h1 : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right w hi
              rw [Nat.succ_mul] at h1; have hW_le' : m * w ≤ u.length := hW_le; omega
            have hreq : (BitString.equivFin w (fun b : Fin w =>
                BitString.fstBits (fun j : Fin (crrSliceLen m) => u[j.val]'(by omega))
                  (crrResWire m w ⟨i, hi⟩ b)) : ℕ) = crrReadWord u (i * w) w := by
              simpa [BitString.fstBits, crrResWire_val] using
                equivFin_eq_crrReadWord (u := u) (offset := i * w) (width := w) hle
            rw [← hreq, hres' ⟨i, hi⟩]; exact Nat.mod_lt x' (oddPrime_prime i).pos
          simp [M, crrLogSpaceQM_finish, QueryMachine.outputFrom, QueryMachine.output,
            encBool_apply, crrBitIndicator, hnot]
  · -- Length `n` matches no `m > 0`: rejected at end of Stage 1!
    rw [ite_eq_right hL] at hs1_end
    obtain ⟨hnoM, hs1_end⟩ := hs1_end
    set Ttot := n + 1 + d1
    have hfin : M.run u Ttot = ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
      change M.runFrom u crrLogInit Ttot = _; rw [QueryMachine.runFrom_add, hs0_end', hs1_end]
    refine ⟨Ttot, by rw [hfin]; rfl, fun t ht => h01_pre t ht, fun t ht => ?_, ?_⟩
    · rcases lt_or_eq_of_le ht with hlt | rfl
      · exact h01_bnd t hlt
      · rw [hfin]; rw [CrrLogBounded_iff, crrBitZero_eq]; dsimp only; omega
    · change M.outputFrom u crrLogInit Ttot = _
      rw [show Ttot = (n + 1) + (d1 + 0) by omega,
        outputFrom_add_silent M u crrLogInit (n + 1) _ h0_pre h0_sil, hs0_end',
        outputFrom_add_silent M u s1 d1 0 h1_pre h1_sil, hs1_end]
      cases singleBit
      · have hnot : ¬ ∃ m', 0 < m' ∧ u.length = crrOutWidth m' ∧
            ∀ i < m', crrReadWord u (i * crrWordWidth m') (crrWordWidth m') < oddPrime i := by
          rintro ⟨m', hm', heq, -⟩; exact hnoM m' hm' heq.symm
        simp [M, crrLogSpaceQM_finish, QueryMachine.outputFrom, QueryMachine.output,
          crrToBinary_eq_nil_of_not hnot]
      · have hnot : u ∉ crrBitLanguage := by
          rintro ⟨m', hm', heq, -⟩
          refine hnoM m' hm' ?_
          rw [crrTargetLen_true]; exact heq.symm
        simp [M, crrLogSpaceQM_finish, QueryMachine.outputFrom, QueryMachine.output,
          encBool_apply, crrBitIndicator, hnot]

/-! ### Part 5: CRR-to-Binary in Logarithmic Space (`ComputableInLogSpace` and `DSPACE`) -/

/-- **Full Multi-Bit CRR-to-Binary Conversion in `L`**: converting an odd-prime Chinese remainder
representation to binary is computable in deterministic logarithmic space. -/
theorem crrToBinary_computableInLogSpace :
    ComputableInLogSpace crrToBinary encBits encBits := by
  classical
  let h := fun u => crrLogSpaceQM_correct false u
  let time : List Bool → ℕ := fun u => Classical.choose (h u)
  have hspec : ∀ u,
      (crrLogSpaceQM false).halted ((crrLogSpaceQM false).run u (time u)) = true ∧
      (∀ t < time u, (crrLogSpaceQM false).halted ((crrLogSpaceQM false).run u t) = false) ∧
      (∀ t ≤ time u, CrrLogBounded (crrFieldCap u.length) ((crrLogSpaceQM false).run u t)) ∧
      (crrLogSpaceQM false).output u (time u) = crrToBinary u :=
    fun u => by simpa [time] using Classical.choose_spec (h u)
  exact (crrLogSpaceQM false).computableInLogSpace
    crrLogQuery_inSpace (crrLogNext_inSpace false) (crrLogEmit_inSpace false)
    crrLogHalted_inSpace (crrLogFinish_inSpace false) time
    (fun u => (hspec u).1) (fun u => (hspec u).2.1) (fun u => (hspec u).2.2.2.symm)
    ⟨100000, fun u t ht => length_encCrrLogState_of_bounded ((hspec u).2.2.1 t ht)⟩

/-- **Single-Bit CRR-to-Binary Decision in `ComputableInLogSpace`**: `crrBitLanguage` is
decidable in
deterministic logarithmic space. -/
theorem crrBitLanguage_decidableInLogSpace :
    ComputableInLogSpace crrBitIndicator encBits encBool := by
  classical
  let h := fun u => crrLogSpaceQM_correct true u
  let time : List Bool → ℕ := fun u => Classical.choose (h u)
  have hspec : ∀ u,
      (crrLogSpaceQM true).halted ((crrLogSpaceQM true).run u (time u)) = true ∧
      (∀ t < time u, (crrLogSpaceQM true).halted ((crrLogSpaceQM true).run u t) = false) ∧
      (∀ t ≤ time u, CrrLogBounded (crrFieldCap u.length) ((crrLogSpaceQM true).run u t)) ∧
      (crrLogSpaceQM true).output u (time u) = encBool (crrBitIndicator u) :=
    fun u => by simpa [time] using Classical.choose_spec (h u)
  exact (crrLogSpaceQM true).computableInLogSpace
    crrLogQuery_inSpace (crrLogNext_inSpace true) (crrLogEmit_inSpace true)
    crrLogHalted_inSpace (crrLogFinish_inSpace true) time
    (fun u => (hspec u).1) (fun u => (hspec u).2.1) (fun u => (hspec u).2.2.2.symm)
    ⟨100000, fun u t ht => length_encCrrLogState_of_bounded ((hspec u).2.2.1 t ht)⟩

/-- **CRR-to-Binary in `DSPACE(O(log n))`**:
`crrBitLanguage ∈ Cslib.Complexity.DSPACE encBits (fun n => Nat.log2 n + 1)`. -/
theorem crrBitLanguage_mem_DSPACE_log :
    (crrBitLanguage : Set (List Bool)) ∈
      Cslib.Complexity.DSPACE encBits (fun n => Nat.log2 n + 1) := by
  obtain ⟨t, c, hc⟩ := crrBitLanguage_decidableInLogSpace
  exact (Cslib.Complexity.mem_DSPACE_iff (A := (crrBitLanguage : Set (List Bool)))
    (enc := encBits) (s := fun n => Nat.log2 n + 1)).mpr
    ⟨c, 0, t, decidableInTimeAndSpace_iff.mpr ⟨crrBitIndicator, by simpa using hc, fun u => by
      simp only [crrBitIndicator, decide_eq_true_eq]; exact Iff.rfl⟩⟩

end CslibFrontier.CRR
