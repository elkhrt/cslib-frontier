module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CRRBitEngine
public import CslibFrontier.Computability.Circuit.Boolean.CRRToBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Machine and Linear-Space Transitions for Logarithmic-Space CRR-to-Binary

Defines the canonical full multi-bit odd-prime CRR-to-binary function `crrToBinary`, the unified
`Turing.QueryMachine` `crrLogSpaceQM (singleBit : Bool)` (handling both full multi-bit conversion
and single-bit language decision for `crrBitLanguage`), linear-in-state-length `ComputableInSpace`
bounds for all machine components, polynomial field bounds `CrrLogBounded`, and Stages 0–1 traces.

## Main definitions

* `CslibFrontier.CRR.crrReadWord`: `width`-bit LSB-first integer slice of a bitstring.
* `CslibFrontier.CRR.crrToBinary`: canonical full multi-bit odd-prime CRR-to-binary map.
* `CslibFrontier.CRR.crrLogSpaceQM`: unified logarithmic-space `Turing.QueryMachine`.

## Main results

* `CslibFrontier.CRR.crrToBinary_eq_of_valid`: exact specification of `crrToBinary` on
  valid CRR inputs.
* `CslibFrontier.CRR.crrLogQuery_inSpace`, `crrLogNext_inSpace`, `crrLogEmit_inSpace`,
  `crrLogHalted_inSpace`, `crrLogFinish_inSpace`: linear-space bounds for all query machine parts.
* `CslibFrontier.CRR.length_encCrrLogState_of_bounded`: logarithmic state encoding length
  for polynomially bounded `CrrLogState` values.
-/

public section

namespace CslibFrontier.CRR

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Part 1: Canonical Specification & Arithmetic Helpers -/

/-- `width`-bit LSB-first integer read from `u : List Bool` starting at index `offset`. -/
@[expose] def crrReadWord (u : List Bool) (offset width : ℕ) : ℕ :=
  ∑ b ∈ Finset.range width, (u.getD (offset + b) false).toNat * 2 ^ b

/-- Ceiling binary logarithm `⌈log₂ a⌉`, matching `Nat.clog 2 a` for all `a : ℕ`. -/
@[expose] def natClog2 (a : ℕ) : ℕ :=
  if a ≤ 1 then 0 else Nat.log2 (a - 1) + 1

theorem natClog2_eq (a : ℕ) : natClog2 a = Nat.clog 2 a := by
  unfold natClog2
  by_cases ha : a ≤ 1
  · rw [ite_eq_left ha]
    have h01 : a = 0 ∨ a = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  · rw [ite_eq_right ha, Nat.log2_eq_log_two]
    have h2 : 2 ≤ a := by omega
    have hle : a ≤ 2 ^ (Nat.log 2 (a - 1) + 1) := by
      have := Nat.lt_pow_succ_log_self one_lt_two (a - 1); omega
    have hlt : 2 ^ Nat.log 2 (a - 1) < a := by
      have := Nat.pow_log_le_self 2 (show a - 1 ≠ 0 by omega); omega
    exact le_antisymm
      ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt)
      (Nat.clog_le_of_le_pow hle)

theorem natClog2_inSpace :
    ComputableInSpace natClog2 encNat encNat fun n => (encNat n).length := by
  have hid := inSpace_id encNat
  refine (budget_ite (budget_natLt hid (bNatConst 2)) (bNatConst 0)
    (budget_natSucc (budget_natLog2 (budget_natSub hid (bNatConst 1))))).of_enc_eq fun a => ?_
  unfold natClog2
  by_cases ha : a ≤ 1
  · simp [ha, show a < 2 by omega]
  · simp [ha, show ¬ a < 2 by omega]

theorem budget_natClog2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ComputableInSpace (fun x => natClog2 (f x)) encIn encNat Bs :=
  (budget_comp_linear (g := natClog2) natClog2_inSpace hf).of_enc_eq fun _ => rfl

theorem crrWordWidth_inSpace :
    ComputableInSpace crrWordWidth encNat encNat fun n => (encNat n).length := by
  have hid := inSpace_id encNat
  refine (budget_natClog2 (budget_natSucc (budget_oddPrimeBound hid))).of_enc_eq fun m => ?_
  rw [natClog2_eq]; rfl

theorem budget_crrWordWidth {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ComputableInSpace (fun x => crrWordWidth (f x)) encIn encNat Bs :=
  (budget_comp_linear (g := crrWordWidth) crrWordWidth_inSpace hf).of_enc_eq fun _ => rfl

theorem crrWordWidth_pos' (m : ℕ) : 1 ≤ crrWordWidth m := by
  by_contra h
  have h0 : crrWordWidth m = 0 := by omega
  have hle := Nat.le_pow_clog one_lt_two (oddPrimeBound m + 1)
  rw [show Nat.clog 2 (oddPrimeBound m + 1) = crrWordWidth m from rfl, h0, pow_zero] at hle
  rw [oddPrimeBound_eq] at hle
  have : 12 ≤ (m + 3) * (2 * Nat.log 2 (m + 3) + 4) :=
    calc 12 ≤ (m + 3) * 4 := by omega
      _ ≤ (m + 3) * (2 * Nat.log 2 (m + 3) + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem crrWordWidth_mono' : Monotone crrWordWidth := by
  intro a b hab
  rw [crrWordWidth_eq, crrWordWidth_eq]
  exact Nat.clog_mono_right 2 (Nat.add_le_add_right (oddPrimeBound_mono hab) 1)

theorem crrOutWidth_strictMono : StrictMono crrOutWidth := by
  intro a b hab
  rw [crrOutWidth_eq, crrOutWidth_eq]
  calc a * crrWordWidth a ≤ a * crrWordWidth b := Nat.mul_le_mul_left a (crrWordWidth_mono' hab.le)
    _ < b * crrWordWidth b := Nat.mul_lt_mul_of_pos_right hab (crrWordWidth_pos' b)

theorem crrSliceLen_strictMono' : StrictMono crrSliceLen := by
  intro a b hab
  rw [crrSliceLen_eq, crrSliceLen_eq]
  have h1 := crrOutWidth_strictMono hab
  have h2 : Nat.clog 2 (crrOutWidth a + 1) ≤ Nat.clog 2 (crrOutWidth b + 1) :=
    Nat.clog_mono_right 2 (by omega)
  omega

theorem exists_crt_oddPrime {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, r i < oddPrime i) :
    ∃ x < ∏ i : Fin m, oddPrime i, ∀ i : Fin m, x % oddPrime i = r i := by
  have haux : ∀ k : ℕ, ∃ x < ∏ i ∈ Finset.range k, oddPrime i,
      ∀ (i : ℕ) (hi : i < k), x % oddPrime i = if h : i < m then r ⟨i, h⟩ else 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨x, hxlt, hxmod⟩ := ih
      set P := ∏ i ∈ Finset.range k, oddPrime i
      set p := oddPrime k
      have hcop : Nat.Coprime P p :=
        Nat.Coprime.prod_left fun j hj =>
          (Nat.coprime_primes (oddPrime_prime j) (oddPrime_prime k)).mpr
            (fun h => (Finset.mem_range.mp hj).ne (oddPrime_injective h))
      set rk := if h : k < m then r ⟨k, h⟩ else 0
      have hrk : rk < p := by
        dsimp only [rk]; split_ifs with h
        · exact hr ⟨k, h⟩
        · exact (oddPrime_prime k).pos
      let cr := Nat.chineseRemainder hcop x rk
      refine ⟨cr.val % (P * p), ?_, fun i hi => ?_⟩
      · rw [Finset.prod_range_succ]
        exact Nat.mod_lt _ (Nat.mul_pos (Finset.prod_pos fun _ _ => (oddPrime_prime _).pos)
          (oddPrime_prime k).pos)
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · have hdvd : oddPrime i ∣ P * p :=
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)) _
          rw [Nat.mod_mod_of_dvd _ hdvd]
          have h1 : cr.val ≡ x [MOD oddPrime i] :=
            cr.property.1.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt))
          rw [Nat.ModEq] at h1
          rw [h1, hxmod i hlt]
        · have hdvd : p ∣ P * p := dvd_mul_left p P
          rw [Nat.mod_mod_of_dvd _ hdvd]
          have h2 : cr.val ≡ rk [MOD p] := cr.property.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hrk] at h2
          exact h2
  obtain ⟨x, hxlt, hxmod⟩ := haux m
  refine ⟨x, ?_, fun i => by simpa [i.isLt] using hxmod i.val i.isLt⟩
  rwa [← Fin.prod_univ_eq_prod_range oddPrime m] at hxlt

theorem crt_unique_oddPrime {m x y : ℕ}
    (hx : x < ∏ i : Fin m, oddPrime i) (hy : y < ∏ i : Fin m, oddPrime i)
    (hmod : ∀ i : Fin m, x % oddPrime i = y % oddPrime i) : x = y := by
  have haux : ∀ k ≤ m, x ≡ y [MOD ∏ i ∈ Finset.range k, oddPrime i] := by
    intro k hk
    induction k with
    | zero => simp [Nat.ModEq, Nat.mod_one]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hcop : Nat.Coprime (∏ i ∈ Finset.range k, oddPrime i) (oddPrime k) :=
        Nat.Coprime.prod_left fun j hj =>
          (Nat.coprime_primes (oddPrime_prime j) (oddPrime_prime k)).mpr
            (fun h => (Finset.mem_range.mp hj).ne (oddPrime_injective h))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ih (by omega), hmod ⟨k, hk⟩⟩
  have hM := haux m le_rfl
  rw [← Fin.prod_univ_eq_prod_range oddPrime m, Nat.ModEq, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at hM
  exact hM

/-- Canonical full multi-bit CRR-to-binary conversion over the first `m` odd primes:
given a valid length-`crrOutWidth m` (`m ≥ 1`) bitstring encoding residues `r_i < oddPrime i`
(each in `crrWordWidth m` bits, LSB-first), returns the `crrOutWidth m`-bit LSB-first binary
representation of the unique `x < ∏_{i < m} oddPrime i` with `x % oddPrime i = r_i`;
returns `[]` on malformed inputs. -/
@[expose] noncomputable def crrToBinary (u : List Bool) : List Bool :=
  @dite _ (∃ m, 0 < m ∧ u.length = crrOutWidth m ∧
      ∀ i < m, crrReadWord u (i * crrWordWidth m) (crrWordWidth m) < oddPrime i)
    (Classical.propDecidable _)
    (fun h =>
      let m := Classical.choose h
      let hm := Classical.choose_spec h
      let x := Classical.choose (exists_crt_oddPrime
        (fun i : Fin m => crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m))
        (fun i => hm.2.2 i.val i.isLt))
      List.ofFn fun k : Fin (crrOutWidth m) => x.testBit k.val)
    (fun _ => [])

theorem crrToBinary_eq_nil_of_not {u : List Bool}
    (h : ¬ ∃ m, 0 < m ∧ u.length = crrOutWidth m ∧
      ∀ i < m, crrReadWord u (i * crrWordWidth m) (crrWordWidth m) < oddPrime i) :
    crrToBinary u = [] := by
  unfold crrToBinary
  exact dite_eq_right h

/-- Exact specification of `crrToBinary` on any valid `m`-prime CRR bitstring. -/
theorem crrToBinary_eq_of_valid {m x : ℕ} {u : List Bool} (hm : 0 < m)
    (hlen : u.length = crrOutWidth m) (hx : x < ∏ i : Fin m, oddPrime i)
    (hres : ∀ i : Fin m, crrReadWord u (i.val * crrWordWidth m) (crrWordWidth m) =
      x % oddPrime i) :
    crrToBinary u = List.ofFn fun k : Fin (crrOutWidth m) => x.testBit k.val := by
  have hex : ∃ m', 0 < m' ∧ u.length = crrOutWidth m' ∧
      ∀ i < m', crrReadWord u (i * crrWordWidth m') (crrWordWidth m') < oddPrime i :=
    ⟨m, hm, hlen, fun i hi => by
      rw [hres ⟨i, hi⟩]; exact Nat.mod_lt x (oddPrime_prime i).pos⟩
  unfold crrToBinary
  rw [dite_eq_left hex]
  dsimp only
  have heqm : Classical.choose hex = m :=
    crrOutWidth_strictMono.injective ((Classical.choose_spec hex).2.1.symm.trans hlen)
  have hres' : ∀ i : Fin (Classical.choose hex),
      crrReadWord u (i.val * crrWordWidth (Classical.choose hex))
        (crrWordWidth (Classical.choose hex)) = x % oddPrime i := fun i => by
    have hi' : i.val < m := heqm ▸ i.isLt
    simpa [heqm] using hres ⟨i.val, hi'⟩
  have hx' := Classical.choose_spec (exists_crt_oddPrime
    (fun i : Fin (Classical.choose hex) =>
      crrReadWord u (i.val * crrWordWidth (Classical.choose hex))
        (crrWordWidth (Classical.choose hex)))
    (fun i => (Classical.choose_spec hex).2.2 i.val i.isLt))
  have hxlt' : x < ∏ i : Fin (Classical.choose hex), oddPrime i := by
    rw [Fin.prod_univ_eq_prod_range, heqm, ← Fin.prod_univ_eq_prod_range]
    exact hx
  have heqx : Classical.choose (exists_crt_oddPrime
      (fun i : Fin (Classical.choose hex) =>
        crrReadWord u (i.val * crrWordWidth (Classical.choose hex))
          (crrWordWidth (Classical.choose hex)))
      (fun i => (Classical.choose_spec hex).2.2 i.val i.isLt)) = x :=
    crt_unique_oddPrime hx'.1 hxlt' fun i => (hx'.2 i).trans (hres' i)
  refine List.ext_getElem (by simp [heqm]) fun j hj1 hj2 => ?_
  simp [heqx]

theorem equivFin_eq_crrReadWord {u : List Bool} {offset width : ℕ}
    (hoff : offset + width ≤ u.length) :
    (BitString.equivFin width (fun b : Fin width => u[offset + b.val]'(by omega)) : ℕ) =
      crrReadWord u offset width := by
  induction width with
  | zero => simp [crrReadWord]
  | succ k ih =>
    rw [BitString.val_equivFin_succ, crrReadWord, Finset.sum_range_succ]
    have hinit : Fin.init (fun b : Fin (k + 1) => u[offset + b.val]'(by omega)) =
        fun b : Fin k => u[offset + b.val]'(by omega) := by
      funext b; rfl
    rw [hinit, ih (by omega), crrReadWord]
    congr 1
    rw [List.getD_eq_getElem _ _ (show offset + k < u.length by omega)]
    simp [Fin.val_last]

theorem prod_oddPrime_le_two_pow_outWidth (m : ℕ) :
    ∏ i : Fin m, oddPrime i ≤ 2 ^ crrOutWidth m := by
  calc ∏ i : Fin m, oddPrime i
      ≤ ∏ _i : Fin m, 2 ^ crrWordWidth m := by
        refine Finset.prod_le_prod fun i _ => ?_
        have h1 := oddPrime_le_bound i.val
        have h2 : oddPrimeBound i.val ≤ oddPrimeBound m := oddPrimeBound_mono i.isLt.le
        exact (h1.trans h2).trans ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _))
    _ = (2 ^ crrWordWidth m) ^ m := by simp
    _ = 2 ^ crrOutWidth m := by rw [← pow_mul, mul_comm]

theorem mul_prod_oddPrime_lt_two_pow (m : ℕ) :
    m * (∏ i : Fin m, oddPrime i) < 2 ^ (crrOutWidth m + m + 2) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 := prod_oddPrime_le_two_pow_outWidth m
  calc m * (∏ i : Fin m, oddPrime i)
      ≤ m * 2 ^ crrOutWidth m := Nat.mul_le_mul_left m h2
    _ < 2 ^ m * 2 ^ crrOutWidth m := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ (crrOutWidth m + m) := by rw [← pow_add, add_comm]
    _ < 2 ^ (crrOutWidth m + m + 2) := Nat.pow_lt_pow_right one_lt_two (by omega)

theorem prod_erase_eq_mul_range {m i : ℕ} (hi : i < m) :
    ∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), oddPrime j =
      (∏ j ∈ Finset.range i, oddPrime j) *
        (∏ j ∈ Finset.range (m - 1 - i), oddPrime (i + 1 + j)) := by
  have h1 : oddPrime i * ∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), oddPrime j =
      ∏ j : Fin m, oddPrime j :=
    Finset.mul_prod_erase Finset.univ (fun j : Fin m => oddPrime j) (Finset.mem_univ ⟨i, hi⟩)
  have h2 : ∏ j : Fin m, oddPrime j = ∏ j ∈ Finset.range m, oddPrime j :=
    Fin.prod_univ_eq_prod_range oddPrime m
  have h3 : ∏ j ∈ Finset.range m, oddPrime j =
      (∏ j ∈ Finset.range i, oddPrime j) * oddPrime i *
        (∏ j ∈ Finset.range (m - 1 - i), oddPrime (i + 1 + j)) := by
    have hm : m = (i + 1) + (m - 1 - i) := by omega
    conv_lhs => rw [hm, Finset.prod_range_add, Finset.prod_range_succ]
  have h4 : oddPrime i * ∏ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), oddPrime j =
      oddPrime i * ((∏ j ∈ Finset.range i, oddPrime j) *
        (∏ j ∈ Finset.range (m - 1 - i), oddPrime (i + 1 + j))) := by
    rw [h1, h2, h3]; ring
  exact Nat.eq_of_mul_eq_mul_left (oddPrime_prime i).pos h4

/-! ### Part 2: Unified Logarithmic-Space `Turing.QueryMachine` -/

/-- State of the unified logarithmic-space CRR-to-binary query machine:
`((stage, n, m, K), (b, i, rem, acc), (carryOrRank, colOrSum, outBit), bst)`. -/
abbrev CrrLogState : Type :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × Bool) × CRRBitState

/-- Encoding of the 3-tuple auxiliary register `(carryOrRank, colOrSum, outBit)`. -/
abbrev encCrrLogAux : (ℕ × ℕ × Bool) ↪ List Bool :=
  encPair encNat (encPair encNat encBool)

/-- Binary encoding of `CrrLogState`. -/
abbrev encCrrLogState : CrrLogState ↪ List Bool :=
  encPair encNat4 (encPair encNat4 (encPair encCrrLogAux encCRRBitState))

/-- Initial zero `CRRBitState` placeholder used before Stage 4 begins. -/
@[expose] def crrBitZero : CRRBitState :=
  ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, false))

theorem crrBitZero_eq : crrBitZero = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, false)) := rfl

/-- Initial state of `crrLogSpaceQM`: Stage 0 at position `0`. -/
@[expose] def crrLogInit : CrrLogState :=
  ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)

/-- Helper converting `Option Bool` read from the input tape into `0` or `1`. -/
@[expose] def optBitNat (o : Option Bool) : ℕ :=
  match o with | some true => 1 | _ => 0

/-- Target length for parameter `m` (`crrSliceLen m` in single-bit mode, `crrOutWidth m` in full
mode). -/
@[expose] def crrTargetLen (singleBit : Bool) (m : ℕ) : ℕ :=
  let W := m * crrWordWidth m
  if singleBit then W + natClog2 (W + 1) else W

theorem crrTargetLen_false (m : ℕ) : crrTargetLen false m = crrOutWidth m := rfl

theorem crrTargetLen_true (m : ℕ) : crrTargetLen true m = crrSliceLen m := by
  unfold crrTargetLen
  simp only [↓reduceIte, natClog2_eq, crrSliceLen_eq, crrOutWidth_eq]

theorem crrTargetLen_eq (singleBit : Bool) (m : ℕ) :
    crrTargetLen singleBit m =
      if singleBit then crrOutWidth m + natClog2 (crrOutWidth m + 1) else crrOutWidth m := rfl

/-- Input bit index queried by `crrLogSpaceQM` in state `st`. -/
@[expose] def crrLogQuery (st : CrrLogState) : ℕ :=
  let (stage, n, m, _) := st.1
  let (_, i, rem, _) := st.2.1
  let w := crrWordWidth m
  if stage = 0 then n
  else if stage = 2 then
    if i < m then i * w + (rem - 1) else m * w + (rem - 1)
  else if stage = 3 ∨ stage = 4 then
    i * w + (rem - 1)
  else 0

/-- Halting predicate of `crrLogSpaceQM`: halted iff `stage = 6`. -/
@[expose] def crrLogHalted (st : CrrLogState) : Bool :=
  decide (st.1.1 = 6)

/-- Per-step emission of `crrLogSpaceQM`: emits `[outBit]` on Stage 5 in full mode only. -/
@[expose] def crrLogEmit (singleBit : Bool) (p : CrrLogState × Option Bool) : List Bool :=
  if !singleBit && decide (p.1.1.1 = 5) then [p.1.2.2.1.2.2] else []

/-- Final emission of `crrLogSpaceQM`: emits `[outBit]` in single-bit mode, `[]` in full mode. -/
@[expose] def crrLogFinish (singleBit : Bool) (st : CrrLogState) : List Bool :=
  if singleBit then [st.2.2.1.2.2] else []

/-- Stage 0 transition: measure input length `n = u.length`. -/
@[expose] def crrLogStep0 (st : CrrLogState) (o : Option Bool) : CrrLogState :=
  let (_, n, _, _) := st.1
  if o.isNone then ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
  else ((0, n + 1, 0, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)

/-- Stage 1 transition: find unique `m ≥ 1` with `crrTargetLen singleBit m = n`. -/
@[expose] def crrLogStep1 (singleBit : Bool) (st : CrrLogState) : CrrLogState :=
  let (_, n, m, _) := st.1
  let L := crrTargetLen singleBit m
  if L = n then
    ((2, n, m, 0), (0, 0, crrWordWidth m, 0), (0, 0, false), crrBitZero)
  else if L < n then
    ((1, n, m + 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
  else
    ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)

/-- Stage 2 transition: validate residues `r_i < oddPrime i` and (in single-bit mode) read `K`. -/
@[expose] def crrLogStep2 (singleBit : Bool) (st : CrrLogState) (o : Option Bool) : CrrLogState :=
  let (_, n, m, _) := st.1
  let (_, i, rem, acc) := st.2.1
  let w := crrWordWidth m
  let W := m * w
  let acc' := 2 * acc + optBitNat o
  if i < m then
    if 1 < rem then
      ((2, n, m, 0), (0, i, rem - 1, acc'), (0, 0, false), crrBitZero)
    else if acc' < nthOddPrime i then
      if i + 1 < m then
        ((2, n, m, 0), (0, i + 1, w, 0), (0, 0, false), crrBitZero)
      else if singleBit then
        ((2, n, m, 0), (0, m, natClog2 (W + 1), 0), (0, 0, false), crrBitZero)
      else
        ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero)
    else
      ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
  else
    if 1 < rem then
      ((2, n, m, 0), (0, m, rem - 1, acc'), (0, 0, false), crrBitZero)
    else if acc' < W then
      ((3, n, m, acc'), (0, 0, w, 0), (m, 0, false), crrBitZero)
    else
      ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)

/-- Stage 3 transition: compute `rank = crtRank (oddPrime) r (W + m + 2)` by ripple-carry. -/
@[expose] def crrLogStep3 (st : CrrLogState) (o : Option Bool) : CrrLogState :=
  let (_, n, m, K) := st.1
  let (b, i, rem, acc) := st.2.1
  let (carry, colSum, _) := st.2.2.1
  let w := crrWordWidth m
  let W := m * w
  let B0 := W + m + 2
  let acc' := 2 * acc + optBitNat o
  if 1 < rem then
    ((3, n, m, K), (b, i, rem - 1, acc'), (carry, colSum, false), crrBitZero)
  else
    let colSum' := colSum + sliceDyadicBit 0 m i acc' B0 b
    if i + 1 < m then
      ((3, n, m, K), (b, i + 1, w, 0), (carry, colSum', false), crrBitZero)
    else
      let carry' := (carry + colSum') / 2
      if b + 1 < B0 then
        ((3, n, m, K), (b + 1, 0, w, 0), (carry', 0, false), crrBitZero)
      else
        ((4, n, m, K), (0, 0, w, 0), (carry', 0, false), crrBitInit m W K)

/-- Stage 4 transition: compute `x % oddPrime (m + idx)` via base extension and step
`CRRBitEngine`. -/
@[expose] def crrLogStep4 (singleBit : Bool) (st : CrrLogState) (o : Option Bool) : CrrLogState :=
  let (_, n, m, K) := st.1
  let (_, i, rem, acc) := st.2.1
  let (rank, beSum, _) := st.2.2.1
  let bst := st.2.2.2
  let w := crrWordWidth m
  let acc' := 2 * acc + optBitNat o
  if 1 < rem then
    ((4, n, m, K), (0, i, rem - 1, acc'), (rank, beSum, false), bst)
  else
    let q := nthOddPrime (m + bst.2.1.2.2.2)
    let pi := nthOddPrime i
    let ci := (acc' * sliceInv 0 m i) % pi
    let cofQ := (sliceProdMod 0 i q * sliceProdMod (i + 1) (m - 1 - i) q) % q
    let beSum' := (beSum + (ci * cofQ) % q) % q
    if i + 1 < m then
      ((4, n, m, K), (0, i + 1, w, 0), (rank, beSum', false), bst)
    else
      let pmodQ := sliceProdMod 0 m q
      let xModQ := (beSum' + (q - (rank * pmodQ) % q)) % q
      let bst' := crrBitStep bst xModQ
      if crrBitHalted bst' then
        if singleBit then
          ((6, n, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
        else
          ((5, n, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
      else
        ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), bst')

/-- Stage 5 transition (full mode): after emitting bit `K`, advance to `K + 1` or halt. -/
@[expose] def crrLogStep5 (st : CrrLogState) : CrrLogState :=
  let (_, n, m, K) := st.1
  let (rank, _, _) := st.2.2.1
  let bst := st.2.2.2
  let w := crrWordWidth m
  let W := m * w
  if K + 1 < W then
    ((4, n, m, K + 1), (0, 0, w, 0), (rank, 0, false), crrBitInit m W (K + 1))
  else
    ((6, n, m, K + 1), (0, 0, 0, 0), (rank, 0, false), bst)

/-- Full transition function of `crrLogSpaceQM`. -/
@[expose] def crrLogNext (singleBit : Bool) (p : CrrLogState × Option Bool) : CrrLogState :=
  let st := p.1
  let o := p.2
  let stage := st.1.1
  if stage = 0 then crrLogStep0 st o
  else if stage = 1 then crrLogStep1 singleBit st
  else if stage = 2 then crrLogStep2 singleBit st o
  else if stage = 3 then crrLogStep3 st o
  else if stage = 4 then crrLogStep4 singleBit st o
  else if stage = 5 then crrLogStep5 st
  else st

/-- Unified logarithmic-space `Turing.QueryMachine` for odd-prime CRR-to-binary conversion. -/
@[expose] def crrLogSpaceQM (singleBit : Bool) : QueryMachine CrrLogState where
  init := crrLogInit
  query := crrLogQuery
  next := crrLogNext singleBit
  emit := crrLogEmit singleBit
  halted := crrLogHalted
  finish := crrLogFinish singleBit

theorem crrLogSpaceQM_halted (singleBit : Bool) (st : CrrLogState) :
    (crrLogSpaceQM singleBit).halted st = decide (st.1.1 = 6) := rfl

theorem crrLogSpaceQM_emit (singleBit : Bool) (p : CrrLogState × Option Bool) :
    (crrLogSpaceQM singleBit).emit p =
      if !singleBit && decide (p.1.1.1 = 5) then [p.1.2.2.1.2.2] else [] := rfl

theorem crrLogSpaceQM_finish (singleBit : Bool) (st : CrrLogState) :
    (crrLogSpaceQM singleBit).finish st = if singleBit then [st.2.2.1.2.2] else [] := rfl

theorem crrLogStep2_eq (singleBit : Bool) (st : CrrLogState) (o : Option Bool) :
    crrLogStep2 singleBit st o =
      let (_, n, m, _) := st.1
      let (_, i, rem, acc) := st.2.1
      let w := crrWordWidth m
      let W := m * w
      let acc' := 2 * acc + optBitNat o
      if i < m then
        if 1 < rem then
          ((2, n, m, 0), (0, i, rem - 1, acc'), (0, 0, false), crrBitZero)
        else if acc' < nthOddPrime i then
          if i + 1 < m then
            ((2, n, m, 0), (0, i + 1, w, 0), (0, 0, false), crrBitZero)
          else if singleBit then
            ((2, n, m, 0), (0, m, natClog2 (W + 1), 0), (0, 0, false), crrBitZero)
          else
            ((3, n, m, 0), (0, 0, w, 0), (m, 0, false), crrBitZero)
        else
          ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
      else
        if 1 < rem then
          ((2, n, m, 0), (0, m, rem - 1, acc'), (0, 0, false), crrBitZero)
        else if acc' < W then
          ((3, n, m, acc'), (0, 0, w, 0), (m, 0, false), crrBitZero)
        else
          ((6, n, m, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := rfl

theorem crrLogStep3_eq (st : CrrLogState) (o : Option Bool) :
    crrLogStep3 st o =
      let (_, n, m, K) := st.1
      let (b, i, rem, acc) := st.2.1
      let (carry, colSum, _) := st.2.2.1
      let w := crrWordWidth m
      let W := m * w
      let B0 := W + m + 2
      let acc' := 2 * acc + optBitNat o
      if 1 < rem then
        ((3, n, m, K), (b, i, rem - 1, acc'), (carry, colSum, false), crrBitZero)
      else
        let colSum' := colSum + sliceDyadicBit 0 m i acc' B0 b
        if i + 1 < m then
          ((3, n, m, K), (b, i + 1, w, 0), (carry, colSum', false), crrBitZero)
        else
          let carry' := (carry + colSum') / 2
          if b + 1 < B0 then
            ((3, n, m, K), (b + 1, 0, w, 0), (carry', 0, false), crrBitZero)
          else
            ((4, n, m, K), (0, 0, w, 0), (carry', 0, false), crrBitInit m W K) := rfl

theorem crrLogStep4_eq (singleBit : Bool) (st : CrrLogState) (o : Option Bool) :
    crrLogStep4 singleBit st o =
      let (_, n, m, K) := st.1
      let (_, i, rem, acc) := st.2.1
      let (rank, beSum, _) := st.2.2.1
      let bst := st.2.2.2
      let w := crrWordWidth m
      let acc' := 2 * acc + optBitNat o
      if 1 < rem then
        ((4, n, m, K), (0, i, rem - 1, acc'), (rank, beSum, false), bst)
      else
        let q := nthOddPrime (m + bst.2.1.2.2.2)
        let pi := nthOddPrime i
        let ci := (acc' * sliceInv 0 m i) % pi
        let cofQ := (sliceProdMod 0 i q * sliceProdMod (i + 1) (m - 1 - i) q) % q
        let beSum' := (beSum + (ci * cofQ) % q) % q
        if i + 1 < m then
          ((4, n, m, K), (0, i + 1, w, 0), (rank, beSum', false), bst)
        else
          let pmodQ := sliceProdMod 0 m q
          let xModQ := (beSum' + (q - (rank * pmodQ) % q)) % q
          let bst' := crrBitStep bst xModQ
          if crrBitHalted bst' then
            if singleBit then
              ((6, n, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
            else
              ((5, n, m, K), (0, 0, 0, 0), (rank, 0, crrBitOut bst'), bst')
          else
            ((4, n, m, K), (0, 0, w, 0), (rank, 0, false), bst') := rfl

theorem crrLogStep5_eq (st : CrrLogState) :
    crrLogStep5 st =
      let (_, n, m, K) := st.1
      let (rank, _, _) := st.2.2.1
      let bst := st.2.2.2
      let w := crrWordWidth m
      let W := m * w
      if K + 1 < W then
        ((4, n, m, K + 1), (0, 0, w, 0), (rank, 0, false), crrBitInit m W (K + 1))
      else
        ((6, n, m, K + 1), (0, 0, 0, 0), (rank, 0, false), bst) := rfl

/-! ### Part 3: Linear-in-State-Length Space Proofs for `crrLogSpaceQM` -/

theorem crrLogQuery_inSpace :
    ComputableInSpace crrLogQuery encCrrLogState encNat fun s => (encCrrLogState s).length := by
  have hst := inSpace_id encCrrLogState
  have h1 := fst' hst
  have h2 := fst' (snd' hst)
  have hstage := fst' h1
  have hn := fst' (snd' h1)
  have hm := fst' (snd' (snd' h1))
  have hi := fst' (snd' h2)
  have hrem := fst' (snd' (snd' h2))
  have hw := budget_crrWordWidth hm
  have hrem1 := budget_natSub hrem (bNatConst 1)
  have hiw := budget_natAdd (budget_natMul hi hw) hrem1
  have hmw := budget_natAdd (budget_natMul hm hw) hrem1
  have h34 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
    (budget_prod (budget_natEq hstage (bNatConst 3)) (budget_natEq hstage (bNatConst 4)))
  refine (budget_ite (budget_natIsZero hstage) hn
    (budget_ite (budget_natEq hstage (bNatConst 2))
      (budget_ite (budget_natLt hi hm) hiw hmw)
      (budget_ite h34 hiw (bNatConst 0)))).of_enc_eq fun st => ?_
  rcases st with ⟨⟨stage, n, m, K⟩, ⟨b, i, rem, acc⟩, aux, bst⟩
  unfold crrLogQuery
  by_cases h0 : stage = 0
  · simp [h0]
  · by_cases h2' : stage = 2
    · by_cases him : i < m <;> simp [h2', him]
    · by_cases h3 : stage = 3
      · simp [h3]
      · by_cases h4 : stage = 4 <;> simp [h0, h2', h3, h4]

theorem crrLogHalted_inSpace :
    ComputableInSpace crrLogHalted encCrrLogState encBool fun s => (encCrrLogState s).length :=
  budget_natEq (fst' (fst' (inSpace_id encCrrLogState))) (bNatConst 6)

theorem crrLogEmit_inSpace (singleBit : Bool) :
    ComputableInSpace (crrLogEmit singleBit) (QueryMachine.encStateRead encCrrLogState) encBits
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have hstage := fst' (fst' hst)
  have hout := snd' (snd' (fst' (snd' (snd' hst))))
  have hcond := budget_natEq hstage (bNatConst 5)
  refine (budget_finite (encC := encBits)
    (fun q : Bool × Bool => if !singleBit && q.1 then [q.2] else [])
    (budget_prod hcond hout)).of_enc_eq fun p => rfl

theorem crrLogFinish_inSpace (singleBit : Bool) :
    ComputableInSpace (crrLogFinish singleBit) encCrrLogState encBits
      fun s => (encCrrLogState s).length := by
  have hout := snd' (snd' (fst' (snd' (snd' (inSpace_id encCrrLogState)))))
  exact (budget_finite (encC := encBits) (fun b : Bool => if singleBit then [b] else [])
    hout).of_enc_eq fun _ => rfl

private theorem bConstR {β : Type} (encB : β ↪ List Bool) (v : β) :
    ComputableInSpace (fun _ : CrrLogState × Option Bool => v)
      (QueryMachine.encStateRead encCrrLogState) encB
      fun p => (QueryMachine.encStateRead encCrrLogState p).length :=
  budget_const v

private theorem crrLogStep0_inSpace :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep0 p.1 p.2)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have ho := snd encCrrLogState (encOption encBool)
  have hn := fst' (snd' (fst' hst))
  have hnone := budget_finite (encC := encBool) Option.isNone ho
  have hzero4 := bConstR encNat4 (0, 0, 0, 0)
  have haux0 := bConstR encCrrLogAux (0, 0, false)
  have hbst0 := bConstR encCRRBitState crrBitZero
  have hT := budget_prod (budget_prod (bNatConst 1) (budget_prod hn
    (budget_prod (bNatConst 1) (bNatConst 0))))
    (budget_prod hzero4 (budget_prod haux0 hbst0))
  have hF := budget_prod (budget_prod (bNatConst 0) (budget_prod (budget_natSucc hn)
    (budget_prod (bNatConst 0) (bNatConst 0))))
    (budget_prod hzero4 (budget_prod haux0 hbst0))
  refine (budget_ite hnone hT hF).of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, l, aux, bst⟩, o⟩
  cases o <;> rfl

private theorem crrLogStep1_inSpace (singleBit : Bool) :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep1 singleBit p.1)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have hn := fst' (snd' (fst' hst))
  have hm := fst' (snd' (snd' (fst' hst)))
  have hw := budget_crrWordWidth hm
  have hW := budget_natMul hm hw
  have hL : ComputableInSpace (fun p : CrrLogState × Option Bool =>
      crrTargetLen singleBit p.1.1.2.2.1)
      (QueryMachine.encStateRead encCrrLogState) encNat
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
    cases singleBit
    · exact hW.of_enc_eq fun _ => rfl
    · exact (budget_natAdd hW (budget_natClog2 (budget_natSucc hW))).of_enc_eq fun _ => rfl
  have hzero4 := bConstR encNat4 (0, 0, 0, 0)
  have haux0 := bConstR encCrrLogAux (0, 0, false)
  have hbst0 := bConstR encCRRBitState crrBitZero
  have hEq := budget_prod
    (budget_prod (bNatConst 2) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0)))) (budget_prod haux0 hbst0))
  have hLt := budget_prod
    (budget_prod (bNatConst 1) (budget_prod hn (budget_prod (budget_natSucc hm) (bNatConst 0))))
    (budget_prod hzero4 (budget_prod haux0 hbst0))
  have hGt := budget_prod
    (budget_prod (bNatConst 6) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod hzero4 (budget_prod haux0 hbst0))
  refine (budget_ite (budget_natEq hL hn) hEq (budget_ite (budget_natLt hL hn) hLt hGt)).of_enc_eq
    fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, l, aux, bst⟩, o⟩
  unfold crrLogStep1; dsimp only
  by_cases h1 : crrTargetLen singleBit m = n
  · simp [h1]
  · by_cases h2 : crrTargetLen singleBit m < n <;> simp [h1, h2]

private theorem crrLogStep2_inSpace (singleBit : Bool) :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep2 singleBit p.1 p.2)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have ho := snd encCrrLogState (encOption encBool)
  have hn := fst' (snd' (fst' hst))
  have hm := fst' (snd' (snd' (fst' hst)))
  have h2 := fst' (snd' hst)
  have hi := fst' (snd' h2)
  have hrem := fst' (snd' (snd' h2))
  have hacc := snd' (snd' (snd' h2))
  have hw := budget_crrWordWidth hm
  have hW := budget_natMul hm hw
  have hbit := budget_finite (encC := encNat) optBitNat ho
  have hacc' := budget_natAdd (budget_natMul (bNatConst 2) hacc) hbit
  have hrem1 := budget_natSub hrem (bNatConst 1)
  have hgt1 := budget_natLt (bNatConst 1) hrem
  have hzero4 := bConstR encNat4 (0, 0, 0, 0)
  have haux0 := bConstR encCrrLogAux (0, 0, false)
  have hbst0 := bConstR encCRRBitState crrBitZero
  have hrej := budget_prod
    (budget_prod (bNatConst 6) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod hzero4 (budget_prod haux0 hbst0))
  have hb1_cont := budget_prod
    (budget_prod (bNatConst 2) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod hi (budget_prod hrem1 hacc')))
      (budget_prod haux0 hbst0))
  have hb1_nextI := budget_prod
    (budget_prod (bNatConst 2) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (budget_natSucc hi)
      (budget_prod hw (bNatConst 0)))) (budget_prod haux0 hbst0))
  have hb1_toK := budget_prod
    (budget_prod (bNatConst 2) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod hm
      (budget_prod (budget_natClog2 (budget_natSucc hW)) (bNatConst 0))))
      (budget_prod haux0 hbst0))
  have hb1_to3 := budget_prod
    (budget_prod (bNatConst 3) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hm (budget_prod (bNatConst 0) (bBoolConst false))) hbst0))
  have hb2_cont := budget_prod
    (budget_prod (bNatConst 2) (budget_prod hn (budget_prod hm (bNatConst 0))))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod hm (budget_prod hrem1 hacc')))
      (budget_prod haux0 hbst0))
  have hb2_to3 := budget_prod
    (budget_prod (bNatConst 3) (budget_prod hn (budget_prod hm hacc')))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hm (budget_prod (bNatConst 0) (bBoolConst false))) hbst0))
  have hb2 := budget_ite hgt1 hb2_cont (budget_ite (budget_natLt hacc' hW) hb2_to3 hrej)
  cases singleBit
  · have hb1 := budget_ite hgt1 hb1_cont
      (budget_ite (budget_natLt hacc' (budget_nthOddPrime hi))
        (budget_ite (budget_natLt (budget_natSucc hi) hm) hb1_nextI hb1_to3) hrej)
    refine (budget_ite (budget_natLt hi hm) hb1 hb2).of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨stage, n, m, K⟩, ⟨b, i, rem, acc⟩, aux, bst⟩, o⟩
    unfold crrLogStep2; dsimp only
    by_cases him : i < m
    · by_cases hr : 1 < rem
      · simp [him, hr]
      · by_cases ha : 2 * acc + optBitNat o < nthOddPrime i
        · by_cases hi1 : i + 1 < m <;> simp [him, hr, ha, hi1]
        · simp [him, hr, ha]
    · by_cases hr : 1 < rem
      · simp [him, hr]
      · by_cases ha : 2 * acc + optBitNat o < m * crrWordWidth m <;> simp [him, hr, ha]
  · have hb1 := budget_ite hgt1 hb1_cont
      (budget_ite (budget_natLt hacc' (budget_nthOddPrime hi))
        (budget_ite (budget_natLt (budget_natSucc hi) hm) hb1_nextI hb1_toK) hrej)
    refine (budget_ite (budget_natLt hi hm) hb1 hb2).of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨stage, n, m, K⟩, ⟨b, i, rem, acc⟩, aux, bst⟩, o⟩
    unfold crrLogStep2; dsimp only
    by_cases him : i < m
    · by_cases hr : 1 < rem
      · simp [him, hr]
      · by_cases ha : 2 * acc + optBitNat o < nthOddPrime i
        · by_cases hi1 : i + 1 < m <;> simp [him, hr, ha, hi1]
        · simp [him, hr, ha]
    · by_cases hr : 1 < rem
      · simp [him, hr]
      · by_cases ha : 2 * acc + optBitNat o < m * crrWordWidth m <;> simp [him, hr, ha]

private theorem crrLogStep3_inSpace :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep3 p.1 p.2)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have ho := snd encCrrLogState (encOption encBool)
  have h1 := fst' hst
  have h2 := fst' (snd' hst)
  have haux := fst' (snd' (snd' hst))
  have hn := fst' (snd' h1); have hm := fst' (snd' (snd' h1)); have hK := snd' (snd' (snd' h1))
  have hb := fst' h2; have hi := fst' (snd' h2)
  have hrem := fst' (snd' (snd' h2)); have hacc := snd' (snd' (snd' h2))
  have hcarry := fst' haux; have hcs := fst' (snd' haux)
  have hw := budget_crrWordWidth hm
  have hW := budget_natMul hm hw
  have hB0 := budget_natAdd (budget_natAdd hW hm) (bNatConst 2)
  have hbit := budget_finite (encC := encNat) optBitNat ho
  have hacc' := budget_natAdd (budget_natMul (bNatConst 2) hacc) hbit
  have hbst0 := bConstR encCRRBitState crrBitZero
  have hcont := budget_prod
    (budget_prod (bNatConst 3) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod hb (budget_prod hi
      (budget_prod (budget_natSub hrem (bNatConst 1)) hacc')))
      (budget_prod (budget_prod hcarry (budget_prod hcs (bBoolConst false))) hbst0))
  have hcs' := budget_natAdd hcs (budget_sliceDyadicBit (bNatConst 0) hm hi hacc' hB0 hb)
  have hnextI := budget_prod
    (budget_prod (bNatConst 3) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod hb (budget_prod (budget_natSucc hi)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hcarry (budget_prod hcs' (bBoolConst false))) hbst0))
  have hcarry' := budget_natDiv (budget_natAdd hcarry hcs') (bNatConst 2)
  have hnextB := budget_prod
    (budget_prod (bNatConst 3) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod (budget_natSucc hb) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hcarry' (budget_prod (bNatConst 0) (bBoolConst false))) hbst0))
  have hto4 := budget_prod
    (budget_prod (bNatConst 4) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hcarry' (budget_prod (bNatConst 0) (bBoolConst false)))
        (budget_crrBitInit hm hW hK)))
  refine (budget_ite (budget_natLt (bNatConst 1) hrem) hcont
    (budget_ite (budget_natLt (budget_natSucc hi) hm) hnextI
      (budget_ite (budget_natLt (budget_natSucc hb) hB0) hnextB hto4))).of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, ⟨b, i, rem, acc⟩, ⟨carry, cs, out⟩, bst⟩, o⟩
  unfold crrLogStep3; dsimp only
  by_cases hr : 1 < rem
  · simp [hr]
  · by_cases hi1 : i + 1 < m
    · simp [hr, hi1]
    · by_cases hb1 : b + 1 < m * crrWordWidth m + m + 2 <;> simp [hr, hi1, hb1]

private theorem crrLogStep4_inSpace (singleBit : Bool) :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep4 singleBit p.1 p.2)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have ho := snd encCrrLogState (encOption encBool)
  have h1 := fst' hst
  have h2 := fst' (snd' hst)
  have haux := fst' (snd' (snd' hst))
  have hbst := snd' (snd' (snd' hst))
  have hn := fst' (snd' h1); have hm := fst' (snd' (snd' h1)); have hK := snd' (snd' (snd' h1))
  have hi := fst' (snd' h2); have hrem := fst' (snd' (snd' h2)); have hacc := snd' (snd' (snd' h2))
  have hrank := fst' haux; have hsum := fst' (snd' haux)
  have hw := budget_crrWordWidth hm
  have hbit := budget_finite (encC := encNat) optBitNat ho
  have hacc' := budget_natAdd (budget_natMul (bNatConst 2) hacc) hbit
  have hcont := budget_prod
    (budget_prod (bNatConst 4) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod hi
      (budget_prod (budget_natSub hrem (bNatConst 1)) hacc')))
      (budget_prod (budget_prod hrank (budget_prod hsum (bBoolConst false))) hbst))
  have hidx := snd' (snd' (snd' (fst' (snd' hbst))))
  have hq := budget_nthOddPrime (budget_natAdd hm hidx)
  have hpi := budget_nthOddPrime hi
  have hci := budget_natMod (budget_natMul hacc' (budget_sliceInv (bNatConst 0) hm hi)) hpi
  have hcof := budget_natMod (budget_natMul
    (budget_sliceProdMod (bNatConst 0) hi hq)
    (budget_sliceProdMod (budget_natSucc hi) (budget_natSub (budget_natSub hm (bNatConst 1)) hi)
      hq)) hq
  have hsum' := budget_natMod (budget_natAdd hsum (budget_natMod (budget_natMul hci hcof) hq)) hq
  have hnextI := budget_prod
    (budget_prod (bNatConst 4) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (budget_natSucc hi)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hrank (budget_prod hsum' (bBoolConst false))) hbst))
  have hpmod := budget_sliceProdMod (bNatConst 0) hm hq
  have hxModQ := budget_natMod
    (budget_natAdd hsum' (budget_natSub hq (budget_natMod (budget_natMul hrank hpmod) hq))) hq
  have hbst' := budget_crrBitStep hbst hxModQ
  have hhalted' := budget_natLt (bNatConst 1) (fst' (fst' (snd' hbst')))
  have hout' := snd' (snd' (snd' (snd' hbst')))
  have hzero4 := bConstR encNat4 (0, 0, 0, 0)
  have hdone := budget_prod
    (budget_prod (bNatConst (if singleBit then 6 else 5)) (budget_prod hn (budget_prod hm hK)))
    (budget_prod hzero4 (budget_prod (budget_prod hrank (budget_prod (bNatConst 0) hout')) hbst'))
  have hstep := budget_prod
    (budget_prod (bNatConst 4) (budget_prod hn (budget_prod hm hK)))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod (budget_prod hrank (budget_prod (bNatConst 0) (bBoolConst false))) hbst'))
  refine (budget_ite (budget_natLt (bNatConst 1) hrem) hcont
    (budget_ite (budget_natLt (budget_natSucc hi) hm) hnextI
      (budget_ite hhalted' hdone hstep))).of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, ⟨b, i, rem, acc⟩, ⟨rank, beSum, out⟩, bst⟩, o⟩
  unfold crrLogStep4; dsimp only; rw [crrBitHalted_eq, crrBitOut_eq]
  by_cases hr : 1 < rem
  · simp [hr]
  · by_cases hi1 : i + 1 < m
    · simp [hr, hi1]
    · simp only [hr, hi1, ↓reduceIte]
      set bst' := crrBitStep bst
        (((beSum + (((2 * acc + optBitNat o) * sliceInv 0 m i % nthOddPrime i) *
          ((sliceProdMod 0 i (nthOddPrime (m + bst.2.1.2.2.2)) *
            sliceProdMod (i + 1) (m - 1 - i) (nthOddPrime (m + bst.2.1.2.2.2))) %
            nthOddPrime (m + bst.2.1.2.2.2))) % nthOddPrime (m + bst.2.1.2.2.2)) %
          nthOddPrime (m + bst.2.1.2.2.2) +
          (nthOddPrime (m + bst.2.1.2.2.2) -
            (rank * sliceProdMod 0 m (nthOddPrime (m + bst.2.1.2.2.2))) %
              nthOddPrime (m + bst.2.1.2.2.2))) % nthOddPrime (m + bst.2.1.2.2.2))
      have heq : (1 < bst'.2.1.1) ↔ (2 ≤ bst'.2.1.1) := by omega
      cases singleBit <;> by_cases hH : 2 ≤ bst'.2.1.1 <;> simp [hH, heq]

private theorem crrLogStep5_inSpace :
    ComputableInSpace (fun p : CrrLogState × Option Bool => crrLogStep5 p.1)
      (QueryMachine.encStateRead encCrrLogState) encCrrLogState
      fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have h1 := fst' hst
  have haux := fst' (snd' (snd' hst))
  have hbst := snd' (snd' (snd' hst))
  have hn := fst' (snd' h1); have hm := fst' (snd' (snd' h1)); have hK := snd' (snd' (snd' h1))
  have hrank := fst' haux
  have hw := budget_crrWordWidth hm
  have hW := budget_natMul hm hw
  have hK1 := budget_natSucc hK
  have hzero4 := bConstR encNat4 (0, 0, 0, 0)
  have hauxR := budget_prod hrank (budget_prod (bNatConst 0) (bBoolConst false))
  have hnextK := budget_prod
    (budget_prod (bNatConst 4) (budget_prod hn (budget_prod hm hK1)))
    (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
      (budget_prod hw (bNatConst 0))))
      (budget_prod hauxR (budget_crrBitInit hm hW hK1)))
  have hhalt := budget_prod
    (budget_prod (bNatConst 6) (budget_prod hn (budget_prod hm hK1)))
    (budget_prod hzero4 (budget_prod hauxR hbst))
  refine (budget_ite (budget_natLt hK1 hW) hnextK hhalt).of_enc_eq fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, l, ⟨rank, s, out⟩, bst⟩, o⟩
  unfold crrLogStep5; dsimp only
  by_cases hlt : K + 1 < m * crrWordWidth m <;> simp [hlt]

theorem crrLogNext_inSpace (singleBit : Bool) :
    ComputableInSpace (crrLogNext singleBit) (QueryMachine.encStateRead encCrrLogState)
      encCrrLogState fun p => (QueryMachine.encStateRead encCrrLogState p).length := by
  have hst := fst encCrrLogState (encOption encBool)
  have hstage := fst' (fst' hst)
  refine (budget_ite (budget_natIsZero hstage) crrLogStep0_inSpace
    (budget_ite (budget_natEq hstage (bNatConst 1)) (crrLogStep1_inSpace singleBit)
      (budget_ite (budget_natEq hstage (bNatConst 2)) (crrLogStep2_inSpace singleBit)
        (budget_ite (budget_natEq hstage (bNatConst 3)) crrLogStep3_inSpace
          (budget_ite (budget_natEq hstage (bNatConst 4)) (crrLogStep4_inSpace singleBit)
            (budget_ite (budget_natEq hstage (bNatConst 5)) crrLogStep5_inSpace hst)))))).of_enc_eq
    fun p => ?_
  rcases p with ⟨⟨⟨stage, n, m, K⟩, l, aux, bst⟩, o⟩
  unfold crrLogNext; dsimp only
  by_cases h0 : stage = 0
  · simp [h0]
  · by_cases h1 : stage = 1
    · simp [h1]
    · by_cases h2 : stage = 2
      · simp [h2]
      · by_cases h3 : stage = 3
        · simp [h3]
        · by_cases h4 : stage = 4
          · simp [h4]
          · by_cases h5 : stage = 5
            · simp [h5]
            · simp [h0, h1, h2, h3, h4, h5]

/-! ### Part 4: Polynomial Field Bounds, Word-Reading Helpers, and Stages 0–1 Traces -/

/-- Uniform polynomial cap `128 * (3 * n + 4) ^ 4` bounding every numeric field of `CrrLogState`
throughout any execution on an input of length `n`. -/
abbrev crrFieldCap (n : ℕ) : ℕ :=
  128 * (3 * n + 4) ^ 4

/-- All numeric fields of a `CrrLogState` are at most `cap`. -/
@[expose] def CrrLogBounded (cap : ℕ) (st : CrrLogState) : Prop :=
  st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2 ≤ cap ∧
  st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ st.2.1.2.2.1 ≤ cap ∧ st.2.1.2.2.2 ≤ cap ∧
  st.2.2.1.1 ≤ cap ∧ st.2.2.1.2.1 ≤ cap ∧
  st.2.2.2.1.1 ≤ cap ∧ st.2.2.2.1.2.1 ≤ cap ∧ st.2.2.2.1.2.2.1 ≤ cap ∧ st.2.2.2.1.2.2.2 ≤ cap ∧
  st.2.2.2.2.1.1 ≤ cap ∧ st.2.2.2.2.1.2.1 ≤ cap ∧ st.2.2.2.2.1.2.2.1 ≤ cap ∧
  st.2.2.2.2.1.2.2.2 ≤ cap ∧ st.2.2.2.2.2.1 ≤ cap ∧ st.2.2.2.2.2.2.1 ≤ cap

theorem CrrLogBounded_iff (cap : ℕ) (st : CrrLogState) :
    CrrLogBounded cap st ↔
      st.1.1 ≤ cap ∧ st.1.2.1 ≤ cap ∧ st.1.2.2.1 ≤ cap ∧ st.1.2.2.2 ≤ cap ∧
      st.2.1.1 ≤ cap ∧ st.2.1.2.1 ≤ cap ∧ st.2.1.2.2.1 ≤ cap ∧ st.2.1.2.2.2 ≤ cap ∧
      st.2.2.1.1 ≤ cap ∧ st.2.2.1.2.1 ≤ cap ∧
      st.2.2.2.1.1 ≤ cap ∧ st.2.2.2.1.2.1 ≤ cap ∧ st.2.2.2.1.2.2.1 ≤ cap ∧
      st.2.2.2.1.2.2.2 ≤ cap ∧
      st.2.2.2.2.1.1 ≤ cap ∧ st.2.2.2.2.1.2.1 ≤ cap ∧ st.2.2.2.2.1.2.2.1 ≤ cap ∧
      st.2.2.2.2.1.2.2.2 ≤ cap ∧ st.2.2.2.2.2.1 ≤ cap ∧ st.2.2.2.2.2.2.1 ≤ cap := Iff.rfl

theorem length_encNat_le_of_le_cap {n v : ℕ} (hv : v ≤ crrFieldCap n) :
    (encNat v).length ≤ 20 * (Nat.log2 n + 1) := by
  have hn1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h3n : 3 * n + 4 ≤ 2 ^ (Nat.log2 n + 3) := by
    calc 3 * n + 4 ≤ 4 * (n + 1) := by omega
      _ ≤ 4 * 2 ^ (Nat.log2 n + 1) := Nat.mul_le_mul_left 4 hn1
      _ = 2 ^ (Nat.log2 n + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have hpow : (3 * n + 4) ^ 4 ≤ 2 ^ (4 * Nat.log2 n + 12) := by
    calc (3 * n + 4) ^ 4 ≤ (2 ^ (Nat.log2 n + 3)) ^ 4 := Nat.pow_le_pow_left h3n 4
      _ = 2 ^ (4 * Nat.log2 n + 12) := by rw [← pow_mul]; congr 1; ring
  have hlt : v < 2 ^ (20 * (Nat.log2 n + 1)) := by
    calc v ≤ 128 * (3 * n + 4) ^ 4 := hv
      _ ≤ 128 * 2 ^ (4 * Nat.log2 n + 12) := Nat.mul_le_mul_left 128 hpow
      _ = 2 ^ (4 * Nat.log2 n + 19) := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]; congr 1; omega
      _ < 2 ^ (20 * (Nat.log2 n + 1)) := Nat.pow_lt_pow_right one_lt_two (by omega)
  exact length_encNat_le_of_lt_two_pow hlt

theorem length_encCrrLogState_of_bounded {n : ℕ} {st : CrrLogState}
    (hb : CrrLogBounded (crrFieldCap n) st) :
    (encCrrLogState st).length ≤ 100000 * (Nat.log2 n + 1) := by
  rcases st with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩,
    ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, ⟨f1, f2, f3⟩⟩⟩
  dsimp only [CrrLogBounded] at hb
  rcases hb with ⟨ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hc1, hc2,
    hd1, hd2, hd3, hd4, he1, he2, he3, he4, hf1, hf2⟩
  have la1 := length_encNat_le_of_le_cap ha1; have la2 := length_encNat_le_of_le_cap ha2
  have la3 := length_encNat_le_of_le_cap ha3; have la4 := length_encNat_le_of_le_cap ha4
  have lb1 := length_encNat_le_of_le_cap hb1; have lb2 := length_encNat_le_of_le_cap hb2
  have lb3 := length_encNat_le_of_le_cap hb3; have lb4 := length_encNat_le_of_le_cap hb4
  have lc1 := length_encNat_le_of_le_cap hc1; have lc2 := length_encNat_le_of_le_cap hc2
  have ld1 := length_encNat_le_of_le_cap hd1; have ld2 := length_encNat_le_of_le_cap hd2
  have ld3 := length_encNat_le_of_le_cap hd3; have ld4 := length_encNat_le_of_le_cap hd4
  have le1 := length_encNat_le_of_le_cap he1; have le2 := length_encNat_le_of_le_cap he2
  have le3 := length_encNat_le_of_le_cap he3; have le4 := length_encNat_le_of_le_cap he4
  have lf1 := length_encNat_le_of_le_cap hf1; have lf2 := length_encNat_le_of_le_cap hf2
  simp only [length_encPair, encBool_apply, List.length_singleton]
  omega

theorem crrLogCap_arith (n : ℕ) :
    6 ≤ crrFieldCap n ∧ n + 4 ≤ crrFieldCap n ∧ 2 * n + 4 ≤ crrFieldCap n ∧
    2 * (oddPrimeBound n + 1) ≤ crrFieldCap n ∧
    oddPrimeBound (n + (n + 4) * (n + 1)) ≤ crrFieldCap n ∧
    128 * (3 * n + 4) ^ 3 ≤ crrFieldCap n ∧
    (n + 4) ^ 2 * (n + 1) + 2 ≤ crrFieldCap n := by
  set S := 3 * n + 4
  have hS4 : 4 ≤ S := by omega
  have hS2 : 16 ≤ S ^ 2 := by nlinarith
  have hS3 : 64 ≤ S ^ 3 := by nlinarith
  have hS4p : 256 ≤ S ^ 4 := by nlinarith
  have hS_le : S ≤ S ^ 4 := Nat.le_self_pow (by decide) S
  have hS3_le : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hob_bound : ∀ A ≤ 2 * (n + 4) ^ 2, oddPrimeBound A ≤ 21 * (n + 4) ^ 4 := by
    intro A hA
    rw [oddPrimeBound_eq]
    have hn4 : 16 ≤ (n + 4) ^ 2 := by rw [sq]; nlinarith
    have hlog : Nat.log 2 (A + 3) ≤ A + 3 := Nat.log_le_self 2 _
    have h1 : A + 3 ≤ 3 * (n + 4) ^ 2 := by omega
    have h2 : 2 * Nat.log 2 (A + 3) + 4 ≤ 7 * (n + 4) ^ 2 := by omega
    calc (A + 3) * (2 * Nat.log 2 (A + 3) + 4)
        ≤ (3 * (n + 4) ^ 2) * (7 * (n + 4) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 21 * (n + 4) ^ 4 := by ring
  have hSge : (n + 4) ^ 4 ≤ S ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hA1 : n ≤ 2 * (n + 4) ^ 2 := by nlinarith
  have hA2 : n + (n + 4) * (n + 1) ≤ 2 * (n + 4) ^ 2 := by nlinarith
  have hob1 := (hob_bound _ hA1).trans (Nat.mul_le_mul_left 21 hSge)
  have hob2 := (hob_bound _ hA2).trans (Nat.mul_le_mul_left 21 hSge)
  have hcol : (n + 4) ^ 2 * (n + 1) + 2 ≤ 128 * S ^ 4 := by
    have h1 : (n + 4) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (n + 4) ^ 2 * (n + 1) ≤ S ^ 2 * S := Nat.mul_le_mul h1 (by omega)
    have h3 : S ^ 2 * S = S ^ 3 := by ring
    omega
  change 6 ≤ 128 * S ^ 4 ∧ n + 4 ≤ 128 * S ^ 4 ∧ 2 * n + 4 ≤ 128 * S ^ 4 ∧
    2 * (oddPrimeBound n + 1) ≤ 128 * S ^ 4 ∧
    oddPrimeBound (n + (n + 4) * (n + 1)) ≤ 128 * S ^ 4 ∧
    128 * S ^ 3 ≤ 128 * S ^ 4 ∧ (n + 4) ^ 2 * (n + 1) + 2 ≤ 128 * S ^ 4
  exact ⟨by omega, by omega, by omega, by omega, by omega,
    Nat.mul_le_mul_left 128 hS3_le, hcol⟩

theorem two_pow_wordWidth_le (m : ℕ) :
    2 ^ crrWordWidth m ≤ 2 * (oddPrimeBound m + 1) := by
  have h1 : crrWordWidth m ≤ Nat.log 2 (oddPrimeBound m + 1) + 1 := by
    rw [crrWordWidth_eq]
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two _).le
  calc 2 ^ crrWordWidth m
      ≤ 2 ^ (Nat.log 2 (oddPrimeBound m + 1) + 1) := Nat.pow_le_pow_right (by decide) h1
    _ = 2 * 2 ^ Nat.log 2 (oddPrimeBound m + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 * (oddPrimeBound m + 1) :=
      Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem two_pow_clog_le (a : ℕ) (ha : 1 ≤ a) :
    2 ^ Nat.clog 2 a ≤ 2 * a := by
  have h1 : Nat.clog 2 a ≤ Nat.log 2 a + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two a).le
  calc 2 ^ Nat.clog 2 a ≤ 2 ^ (Nat.log 2 a + 1) := Nat.pow_le_pow_right (by decide) h1
    _ = 2 * 2 ^ Nat.log 2 a := by rw [pow_succ, mul_comm]
    _ ≤ 2 * a := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- Partial MSB-to-LSB bit accumulation over `k ≤ width` bits starting at `offset`. -/
@[expose] def readWordPart (u : List Bool) (offset width k : ℕ) : ℕ :=
  ∑ b ∈ Finset.range k, (u.getD (offset + (width - k + b)) false).toNat * 2 ^ b

theorem readWordPart_zero (u : List Bool) (offset width : ℕ) :
    readWordPart u offset width 0 = 0 := by simp [readWordPart]

theorem readWordPart_succ (u : List Bool) (offset width k : ℕ) (hk : k < width) :
    2 * readWordPart u offset width k +
        optBitNat (u[offset + (width - k - 1)]?) =
      readWordPart u offset width (k + 1) := by
  have hopt : optBitNat (u[offset + (width - k - 1)]?) =
      (u.getD (offset + (width - (k + 1) + 0)) false).toNat := by
    have hidx : width - (k + 1) + 0 = width - k - 1 := by omega
    rw [hidx]
    by_cases hlt : offset + (width - k - 1) < u.length
    · rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
      cases u[offset + (width - k - 1)] <;> rfl
    · rw [List.getElem?_eq_none (by omega), List.getD_eq_default _ _ (by omega)]; rfl
  rw [hopt]
  unfold readWordPart
  conv_rhs => rw [Finset.sum_range_succ', pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hidx : width - (k + 1) + (b + 1) = width - k + b := by omega
  rw [hidx, pow_succ]; ring

theorem readWordPart_full (u : List Bool) (offset width : ℕ) :
    readWordPart u offset width width = crrReadWord u offset width := by
  unfold readWordPart crrReadWord
  refine Finset.sum_congr rfl fun b _ => by simp

theorem readWordPart_lt (u : List Bool) (offset width k : ℕ) :
    readWordPart u offset width k < 2 ^ k := by
  have hsum_le : ∀ m (f : ℕ → ℕ), (∀ b < m, f b ≤ 1) →
      ∑ b ∈ Finset.range m, f b * 2 ^ b < 2 ^ m := by
    intro m f hf; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (fun b hb => hf b (by omega))
      have h2 := hf m (by omega)
      have h3 : f m * 2 ^ m ≤ 2 ^ m := by simpa using Nat.mul_le_mul_right (2 ^ m) h2
      omega
  exact hsum_le k (fun b => (u.getD (offset + (width - k + b)) false).toNat)
    fun _ _ => by cases u.getD _ false <;> simp

/-- Trace Stage 0 (`u.length + 1` steps) to Stage 1 with `n = u.length, m = 1`. -/
theorem stage0_run (singleBit : Bool) (u : List Bool) :
    let M := crrLogSpaceQM singleBit
    (∀ k ≤ u.length, M.run u k = ((0, k, 0, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)) ∧
    M.run u (u.length + 1) = ((1, u.length, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  have hloop : ∀ k ≤ u.length,
      M.run u k = ((0, k, 0, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show M.run u (k + 1) = M.step u (M.run u k) from Function.iterate_succ_apply' ..,
        ih (by omega)]
      simp only [QueryMachine.step, QueryMachine.read, M, crrLogSpaceQM, crrLogHalted,
        crrLogNext, crrLogQuery, crrLogStep0, ↓reduceIte,
        List.getElem?_eq_getElem (show k < u.length by omega)]
      rfl
  refine ⟨hloop, ?_⟩
  rw [show M.run u (u.length + 1) = M.step u (M.run u u.length) from
    Function.iterate_succ_apply' .., hloop u.length le_rfl]
  simp only [QueryMachine.step, QueryMachine.read, M, crrLogSpaceQM, crrLogHalted,
    crrLogNext, crrLogQuery, crrLogStep0, ↓reduceIte, List.getElem?_eq_none le_rfl]
  rfl

theorem crrTargetLen_strictMono (singleBit : Bool) :
    StrictMono (crrTargetLen singleBit) := by
  intro a b hab
  cases singleBit <;> unfold crrTargetLen
  · simpa using crrOutWidth_strictMono hab
  · simp only [natClog2_eq, ↓reduceIte]
    exact crrSliceLen_strictMono' hab

theorem crrTargetLen_ge (singleBit : Bool) (m : ℕ) : m ≤ crrTargetLen singleBit m := by
  have hw := crrWordWidth_pos' m
  have h1 : m ≤ m * crrWordWidth m := Nat.le_mul_of_pos_right m hw
  cases singleBit <;> unfold crrTargetLen
  · simpa using h1
  · simp only [↓reduceIte]; omega

/-- Trace Stage 1 from `m = 1` until `crrTargetLen singleBit m ≥ n`. -/
theorem stage1_run (singleBit : Bool) (u : List Bool) :
    let M := crrLogSpaceQM singleBit
    let n := u.length
    ∃ d mEnd,
      1 ≤ mEnd ∧ mEnd ≤ n + 1 ∧
      (∀ t < d, M.runFrom u ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) t =
        ((1, n, 1 + t, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) ∧
        1 + t ≤ mEnd) ∧
      (if crrTargetLen singleBit mEnd = n then
        M.runFrom u ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) d =
          ((2, n, mEnd, 0), (0, 0, crrWordWidth mEnd, 0), (0, 0, false), crrBitZero)
      else
        (∀ m, 0 < m → crrTargetLen singleBit m ≠ n) ∧
        M.runFrom u ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) d =
          ((6, n, mEnd, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)) := by
  dsimp only
  set M := crrLogSpaceQM singleBit
  set n := u.length
  set s1 : CrrLogState := ((1, n, 1, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero)
  have hex : ∃ k, n ≤ crrTargetLen singleBit (1 + k) :=
    ⟨n, (show n ≤ 1 + n by omega).trans (crrTargetLen_ge singleBit (1 + n))⟩
  classical
  set k := Nat.find hex
  have hk_ge : n ≤ crrTargetLen singleBit (1 + k) := Nat.find_spec hex
  have hk_lt : ∀ t < k, crrTargetLen singleBit (1 + t) < n := fun t ht =>
    Nat.lt_of_not_ge (Nat.find_min hex ht)
  have hk_le : k ≤ n := by
    by_contra h
    have hlt := hk_lt n (by omega)
    have hge := crrTargetLen_ge singleBit (1 + n)
    omega
  have hloop : ∀ t ≤ k, M.runFrom u s1 t =
      ((1, n, 1 + t, 0), (0, 0, 0, 0), (0, 0, false), crrBitZero) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega)]
      have hlt := hk_lt t (by omega)
      simp only [QueryMachine.step, M, crrLogSpaceQM, crrLogHalted, crrLogNext, crrLogStep1,
        Nat.one_ne_zero, ↓reduceIte, hlt.ne, hlt, add_assoc]
      rfl
  refine ⟨k + 1, 1 + k, by omega, by omega,
    fun t ht => ⟨hloop t (Nat.lt_succ_iff.mp ht), by omega⟩, ?_⟩
  rw [QueryMachine.runFrom_succ, hloop k le_rfl]
  by_cases heq : crrTargetLen singleBit (1 + k) = n
  · rw [ite_eq_left heq]
    simp only [QueryMachine.step, M, crrLogSpaceQM, crrLogHalted, crrLogNext, crrLogStep1,
      Nat.one_ne_zero, ↓reduceIte, heq]
    rfl
  · rw [ite_eq_right heq]
    refine ⟨fun m hm hmn => ?_, ?_⟩
    · rcases lt_or_ge m (1 + k) with hlt | hge
      · have := hk_lt (m - 1) (by omega)
        rw [show 1 + (m - 1) = m by omega] at this
        omega
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · exact heq hmn
        · have := crrTargetLen_strictMono singleBit hgt; omega
    · have hnotlt : ¬ crrTargetLen singleBit (1 + k) < n := by omega
      simp only [QueryMachine.step, M, crrLogSpaceQM, crrLogHalted, crrLogNext, crrLogStep1,
        Nat.one_ne_zero, ↓reduceIte, heq, hnotlt]
      rfl

end CslibFrontier.CRR
