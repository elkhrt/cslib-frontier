module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CRRConversion
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Representation to Binary in `NC¹`

Constructs explicit logarithmic-depth polynomial-size Boolean circuits converting odd-prime
Chinese remainder representation to binary:
conversion from Chinese remainder representation (CRR) to binary lies in `NC¹`
(`Cslib.Circuits.Boolean.NC 1`), proved unconditionally under standard Lean axioms via explicit
De Morgan circuits combining balanced table lookups, `Cslib.Circuits.Boolean.reducePairs`, and
`Cslib.Circuits.Boolean.carryLookaheadAdd`.

## Main definitions

* `CslibFrontier.CRR.crrToBinaryCircuit`: explicit multi-output De Morgan circuit converting
  CRR residues modulo pairwise distinct primes `ps : Fin m → ℕ` to the `W`-bit binary value.
* `CslibFrontier.CRR.crrBitLanguage`: decision language for extracting an indexed binary bit
  from an odd-prime Chinese remainder representation.

## Main results

* `CslibFrontier.CRR.val_eval_crrToBinaryCircuit`: exactness of `crrToBinaryCircuit` on
  every integer `x < ∏ i, ps i ≤ 2 ^ W`.
* `CslibFrontier.CRR.depth_crrToBinaryCircuit_le`,
  `CslibFrontier.CRR.size_crrToBinaryCircuit_le`: explicit logarithmic depth and polynomial
  size bounds.
* `CslibFrontier.CRR.crrBitLanguage_mem_NC1`: membership `crrBitLanguage ∈ NC 1`.
-/

public section

namespace CslibFrontier.CRR

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Part 1: BitString Helpers and Balanced De Morgan Circuit Primitives -/

private theorem formula_depth_eq_depthWith {n : ℕ} (F : Formula signature n) :
    F.depth = F.depthWith (fun _ => 1) := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.depth, Formula.depthWith, ih]

private theorem testBit_equivFin_val {W : ℕ} (v : BitString W) (b : Fin W) :
    (BitString.equivFin W v : ℕ).testBit b.val = v b := by
  induction W with
  | zero => exact b.elim0
  | succ W ih =>
    rw [BitString.val_equivFin_succ]
    have hlt : (BitString.equivFin W (Fin.init v) : ℕ) < 2 ^ W := (BitString.equivFin W _).isLt
    refine Fin.lastCases (motive := fun b =>
        ((BitString.equivFin W (Fin.init v) : ℕ) + (v (Fin.last W)).toNat * 2 ^ W).testBit b.val =
          v b) ?_ (fun i => ?_) b
    · rw [Fin.val_last, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ W), Nat.div_eq_of_lt hlt, zero_add]
      cases v (Fin.last W) <;> rfl
    · rw [Fin.val_castSucc]
      have hdiv : ((BitString.equivFin W (Fin.init v) : ℕ) + (v (Fin.last W)).toNat * 2 ^ W) /
          2 ^ i.val = (BitString.equivFin W (Fin.init v) : ℕ) / 2 ^ i.val +
            (v (Fin.last W)).toNat * 2 ^ (W - i.val) := by
        set x0 := (BitString.equivFin W (Fin.init v) : ℕ)
        have hsplit : 2 ^ W = 2 ^ (W - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
        rw [hsplit, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ i.val)]
      have heven : 2 ∣ 2 ^ (W - i.val) := dvd_pow_self 2 (by omega)
      have hmod : ((BitString.equivFin W (Fin.init v) : ℕ) + (v (Fin.last W)).toNat * 2 ^ W) /
          2 ^ i.val % 2 = (BitString.equivFin W (Fin.init v) : ℕ) / 2 ^ i.val % 2 := by
        rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right heven _), add_zero,
          Nat.mod_mod]
      have htb (a b : ℕ) (h : a / 2 ^ i.val % 2 = b / 2 ^ i.val % 2) :
          a.testBit i.val = b.testBit i.val := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod, h]
      rw [htb _ _ hmod, ih (Fin.init v) i]
      rfl

private theorem val_equivFin_testBit (W v : ℕ) :
    (BitString.equivFin W (fun b : Fin W => v.testBit b.val) : ℕ) = v % 2 ^ W := by
  induction W with
  | zero => simp [Nat.mod_one]
  | succ W ih =>
    rw [BitString.val_equivFin_succ]
    have hinit : Fin.init (fun b : Fin (W + 1) => v.testBit b.val) =
        fun b : Fin W => v.testBit b.val := rfl
    rw [hinit, ih, Fin.val_last]
    have hbit : (v.testBit W).toNat = v / 2 ^ W % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hlt : v / 2 ^ W % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases (v / 2 ^ W % 2) <;> rfl
    rw [hbit, pow_succ, mul_comm (v / 2 ^ W % 2), ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_mod v (2 ^ W) 2]
    exact Nat.mod_add_div (v % (2 ^ W * 2)) (2 ^ W)

/-- Constant `W`-bit word circuit outputting `v % 2 ^ W` in `W` gates and depth `≤ 1`. -/
@[expose] def constWordCircuit (n W v : ℕ) : Circuit signature n W :=
  Circuit.pi fun b : Fin W => (Formula.const (v.testBit b.val)).toCircuit

private theorem val_eval_constWordCircuit (n W v : ℕ) (x : BitString n) :
    (BitString.equivFin W ((constWordCircuit n W v).eval interpretation x) : ℕ) = v % 2 ^ W := by
  have hev : (constWordCircuit n W v).eval interpretation x = fun b : Fin W => v.testBit b.val := by
    funext b; simp [constWordCircuit]
  rw [hev, val_equivFin_testBit]

private theorem size_constWordCircuit (n W v : ℕ) : (constWordCircuit n W v).size = W := by
  simp [constWordCircuit, Formula.const]

private theorem depth_constWordCircuit_le (n W v : ℕ) : (constWordCircuit n W v).depth ≤ 1 := by
  unfold constWordCircuit
  apply Circuit.depth_pi_le
  intro b
  exact (Formula.depth_toCircuit_le _).trans (by rw [Formula.depth_const])

/-- Lift a `W`-bit word circuit into a `(W + W)`-bit carry-save pair `(C, 0)`. -/
@[expose] def wordToPairCircuit {n W : ℕ} (C : Circuit signature n W) :
    Circuit signature n (W + W) :=
  C.append (constWordCircuit n W 0)

private theorem pairVal_eval_wordToPairCircuit {n W : ℕ} (C : Circuit signature n W)
    (x : BitString n) :
    pairVal ((wordToPairCircuit C).eval interpretation x) =
      (BitString.equivFin W (C.eval interpretation x) : ℕ) := by
  rw [wordToPairCircuit, Circuit.eval_append, pairVal_append, val_eval_constWordCircuit,
    Nat.zero_mod, add_zero]

private theorem size_wordToPairCircuit {n W : ℕ} (C : Circuit signature n W) :
    (wordToPairCircuit C).size = C.size + W := by
  simp [wordToPairCircuit, size_constWordCircuit]

private theorem depth_wordToPairCircuit_le {n W : ℕ} (C : Circuit signature n W) :
    (wordToPairCircuit C).depth ≤ max C.depth 1 := by
  rw [wordToPairCircuit]
  exact (Circuit.depth_append_le _ _).trans (max_le_max_left _ (depth_constWordCircuit_le n W 0))

/-- Balanced formula checking whether the `w` wires `wire 0, ..., wire (w - 1)` encode `v`. -/
@[expose] def eqWordFormula (n w : ℕ) (wire : Fin w → Fin n) (v : ℕ) : Formula signature n :=
  Formula.andList (List.ofFn fun b : Fin w =>
    if v.testBit b.val then Formula.input (wire b) else (Formula.input (wire b)).not)

private theorem eval_eqWordFormula {n w v : ℕ} (wire : Fin w → Fin n) (hv : v < 2 ^ w)
    (x : BitString n) :
    (eqWordFormula n w wire v).eval interpretation x =
      decide ((BitString.equivFin w (fun b => x (wire b)) : ℕ) = v) := by
  unfold eqWordFormula
  rw [Formula.eval_andList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    decide_eq_true_eq]
  constructor
  · intro hall
    have hbits : (fun b : Fin w => x (wire b)) = (fun b : Fin w => v.testBit b.val) := by
      funext b
      have hb := hall b
      cases hvb : v.testBit b.val
      · simp only [hvb, Bool.false_eq_true, ↓reduceIte, Formula.eval_not, Formula.eval_input,
          Bool.not_eq_true'] at hb
        exact hb
      · simp only [hvb, ↓reduceIte, Formula.eval_input] at hb
        exact hb
    rw [hbits, val_equivFin_testBit, Nat.mod_eq_of_lt hv]
  · intro heq b
    have htb : x (wire b) = v.testBit b.val := by
      rw [← testBit_equivFin_val (fun b => x (wire b)) b, heq]
    cases hvb : v.testBit b.val <;> simp [hvb, htb]

private theorem size_eqWordFormula_le (n w : ℕ) (wire : Fin w → Fin n) (v : ℕ) :
    (eqWordFormula n w wire v).size ≤ 2 * w + 1 := by
  unfold eqWordFormula
  set l := List.ofFn fun b : Fin w =>
    if v.testBit b.val then Formula.input (wire b) else (Formula.input (wire b)).not
  by_cases hl : l = []
  · rw [hl]; simp [Formula.const]
  · have hsz := Formula.size_andList_add_one hl
    have hsum : (l.map Formula.size).sum ≤ w := by
      calc (l.map Formula.size).sum
          ≤ (l.map fun _ => 1).sum := by
            refine List.sum_le_sum fun F hF => ?_
            obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hF
            split_ifs <;> simp [Formula.not]
        _ = l.length := by simp
        _ = w := by simp [l]
    have hlen : l.length = w := by simp [l]
    omega

private theorem depth_eqWordFormula_le (n w : ℕ) (wire : Fin w → Fin n) (v : ℕ) :
    (eqWordFormula n w wire v).depth ≤ 1 + Nat.clog 2 w := by
  unfold eqWordFormula
  rw [formula_depth_eq_depthWith]
  have h1 : ∀ F ∈ List.ofFn (fun b : Fin w =>
      if v.testBit b.val then Formula.input (wire b) else (Formula.input (wire b)).not),
      F.depthWith (fun _ => 1) ≤ 1 := by
    intro F hF
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hF
    split_ifs <;> simp [Formula.not]
  simpa using Formula.depthWith_andList_le (cost := fun _ => 1) h1 (fun _ => by simp)

/-- Table-lookup circuit: given `w`-bit index on `wire`, outputs the `W`-bit binary word `tbl r`
for `r : Fin R` (or `0` when the index is `≥ R`), in depth `O(log w + log R)` and size
`O(W * R * w)`. -/
@[expose] def tableLookupCircuit (n w W R : ℕ) (wire : Fin w → Fin n) (tbl : Fin R → ℕ) :
    Circuit signature n W :=
  Circuit.pi fun b : Fin W =>
    (Formula.orList ((List.finRange R).filterMap fun r =>
      if (tbl r).testBit b.val then some (eqWordFormula n w wire r.val) else none)).toCircuit

private theorem eval_tableLookupCircuit {n w W R : ℕ} (wire : Fin w → Fin n) (tbl : Fin R → ℕ)
    (hRw : R ≤ 2 ^ w) (x : BitString n) (r : Fin R)
    (hr : (BitString.equivFin w (fun j => x (wire j)) : ℕ) = r.val) :
    (tableLookupCircuit n w W R wire tbl).eval interpretation x =
      fun b : Fin W => (tbl r).testBit b.val := by
  funext b
  simp only [tableLookupCircuit, Circuit.eval_pi, Formula.eval_toCircuit, Formula.eval_orList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨F, ⟨r', hr'⟩, hev⟩
    split_ifs at hr' with hbit
    injection hr' with hF
    subst hF
    rw [eval_eqWordFormula wire (lt_of_lt_of_le r'.isLt hRw) x, hr] at hev
    have heq : r = r' := Fin.ext (by simpa using hev)
    rwa [heq]
  · intro hbit
    refine ⟨eqWordFormula n w wire r.val, ⟨r, by simp [hbit]⟩, ?_⟩
    rw [eval_eqWordFormula wire (lt_of_lt_of_le r.isLt hRw) x, hr]
    simp

private theorem val_eval_tableLookupCircuit {n w W R : ℕ} (wire : Fin w → Fin n) (tbl : Fin R → ℕ)
    (hRw : R ≤ 2 ^ w) (x : BitString n) (r : Fin R)
    (hr : (BitString.equivFin w (fun j => x (wire j)) : ℕ) = r.val) :
    (BitString.equivFin W ((tableLookupCircuit n w W R wire tbl).eval interpretation x) : ℕ) =
      tbl r % 2 ^ W := by
  rw [eval_tableLookupCircuit wire tbl hRw x r hr, val_equivFin_testBit]

private theorem size_tableLookupCircuit_le (n w W R : ℕ) (wire : Fin w → Fin n) (tbl : Fin R → ℕ) :
    (tableLookupCircuit n w W R wire tbl).size ≤ W * (R * (2 * w + 2) + 1) := by
  unfold tableLookupCircuit
  rw [Circuit.size_pi]
  let f : Fin W → Formula signature n := fun b =>
    Formula.orList ((List.finRange R).filterMap fun r =>
      if (tbl r).testBit b.val then some (eqWordFormula n w wire r.val) else none)
  change (∑ b : Fin W, (f b).toCircuit.size) ≤ W * (R * (2 * w + 2) + 1)
  calc ∑ b : Fin W, (f b).toCircuit.size
      ≤ ∑ _b : Fin W, (R * (2 * w + 2) + 1) := by
        refine Finset.sum_le_sum fun b _ => ?_
        dsimp only [f]
        rw [Formula.size_toCircuit]
        set l := (List.finRange R).filterMap fun r =>
          if (tbl r).testBit b.val then some (eqWordFormula n w wire r.val) else none
        have hlen : l.length ≤ R := (List.length_filterMap_le _ _).trans (by simp)
        by_cases hl : l = []
        · rw [hl]; simp [Formula.const]
        · have hsz := Formula.size_orList_add_one hl
          have hsum : (l.map Formula.size).sum ≤ l.length * (2 * w + 1) := by
            calc (l.map Formula.size).sum
                ≤ (l.map fun _ => 2 * w + 1).sum := by
                  refine List.sum_le_sum fun F hF => ?_
                  obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hF
                  split_ifs at hr with hbit
                  injection hr with hEq; subst hEq; exact size_eqWordFormula_le n w wire r.val
              _ = l.length * (2 * w + 1) := by simp
          have hmul : l.length * (2 * w + 2) ≤ R * (2 * w + 2) := Nat.mul_le_mul_right _ hlen
          have hlin : l.length * (2 * w + 1) + l.length = l.length * (2 * w + 2) := by ring
          omega
    _ = W * (R * (2 * w + 2) + 1) := by simp

private theorem depth_tableLookupCircuit_le (n w W R : ℕ) (wire : Fin w → Fin n) (tbl : Fin R → ℕ) :
    (tableLookupCircuit n w W R wire tbl).depth ≤ 1 + Nat.clog 2 w + Nat.clog 2 R := by
  unfold tableLookupCircuit
  apply Circuit.depth_pi_le
  intro b
  refine (Formula.depth_toCircuit_le _).trans ?_
  rw [formula_depth_eq_depthWith]
  set l := (List.finRange R).filterMap fun r =>
    if (tbl r).testBit b.val then some (eqWordFormula n w wire r.val) else none
  have hlen : l.length ≤ R := (List.length_filterMap_le _ _).trans (by simp)
  have hmem : ∀ F ∈ l, F.depthWith (fun _ => 1) ≤ 1 + Nat.clog 2 w := by
    intro F hF
    obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp hF
    split_ifs at hr with hbit
    injection hr with hEq; subst hEq
    rw [← formula_depth_eq_depthWith]
    exact depth_eqWordFormula_le n w wire r.val
  have hdw := Formula.depthWith_orList_le (cost := fun _ => 1) hmem (fun _ => by omega)
  have hcl : Nat.clog 2 l.length ≤ Nat.clog 2 R := Nat.clog_mono_right 2 hlen
  simpa using hdw.trans (by omega)

/-- Sum a list of `W`-bit word circuits modulo `2 ^ W` via `reducePairs` + `carryLookaheadAdd`. -/
@[expose] def sumWordsCircuit (n W : ℕ) (ws : List (Circuit signature n W)) :
    Circuit signature n W :=
  (carryLookaheadAdd W).comp (reducePairs n W (ws.map wordToPairCircuit))

private theorem val_eval_sumWordsCircuit (n W : ℕ) (ws : List (Circuit signature n W))
    (x : BitString n) :
    (BitString.equivFin W ((sumWordsCircuit n W ws).eval interpretation x) : ℕ) =
      (ws.map fun C => (BitString.equivFin W (C.eval interpretation x) : ℕ)).sum % 2 ^ W := by
  rw [sumWordsCircuit, Circuit.eval_comp]
  set p := (reducePairs n W (ws.map wordToPairCircuit)).eval interpretation x
  have hhp : Fin.append (BitString.fstBits p) (BitString.sndBits p) = p :=
    BitString.append_fstBits_sndBits p
  have hadd := val_eval_carryLookaheadAdd (BitString.fstBits p) (BitString.sndBits p)
  rw [hhp] at hadd
  rw [hadd]
  change pairVal p % 2 ^ W = _
  rw [pairVal_eval_reducePairs_mod, List.map_map]
  have hcongr : List.map ((fun C => pairVal (C.eval interpretation x) % 2 ^ W) ∘
      wordToPairCircuit) ws =
      List.map (fun C => (BitString.equivFin W (C.eval interpretation x) : ℕ)) ws := by
    refine List.map_congr_left fun C _ => ?_
    dsimp only [Function.comp_apply]
    rw [pairVal_eval_wordToPairCircuit, Nat.mod_eq_of_lt (BitString.equivFin W _).isLt]
  rw [hcongr]

private theorem depth_sumWordsCircuit_le (n W : ℕ) (ws : List (Circuit signature n W)) {D : ℕ}
    (hD : ∀ C ∈ ws, C.depth ≤ D) :
    (sumWordsCircuit n W ws).depth ≤
      8 + 2 * Nat.clog 2 (W + 1) + (max D 1 + 12 * Nat.clog 2 ws.length) := by
  rw [sumWordsCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 := depth_carryLookaheadAdd_le W
  have h2 := depth_reducePairs_le (ws.map wordToPairCircuit) (D := max D 1) (by
    intro C hC
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact (depth_wordToPairCircuit_le C₀).trans (max_le_max_right 1 (hD C₀ hC₀)))
  rw [List.length_map, max_eq_left (le_max_right D 1)] at h2
  omega

private theorem size_sumWordsCircuit_le (n W : ℕ) (ws : List (Circuit signature n W)) {S : ℕ}
    (hS : ∀ C ∈ ws, C.size ≤ S) :
    (sumWordsCircuit n W ws).size ≤
      21 * (W + 1) ^ 2 + 1 + ws.length * (S + 41 * W) := by
  rw [sumWordsCircuit, Circuit.size_comp]
  have h1 := size_carryLookaheadAdd_le W
  have h2 := size_reducePairs_le (ws.map wordToPairCircuit)
  rw [List.length_map, List.map_map] at h2
  have hsum : (ws.map (Circuit.size ∘ wordToPairCircuit)).sum ≤ ws.length * (S + W) := by
    calc (ws.map (Circuit.size ∘ wordToPairCircuit)).sum
        ≤ (ws.map fun _ => S + W).sum := by
          refine List.sum_le_sum fun C hC => ?_
          dsimp only [Function.comp_apply]
          rw [size_wordToPairCircuit]
          have := hS C hC; omega
      _ = ws.length * (S + W) := by simp
  have hlin : ws.length * (S + W) + ws.length * (40 * W) = ws.length * (S + 41 * W) := by ring
  omega

/-! ### Part 2: Explicit Multi-Output `NC¹` CRR-to-Binary Circuit -/

/-- Wire embedding for the `i`-th `w`-bit residue slot inside `Fin (m * w)`. -/
@[expose] def crrResWire (m w : ℕ) (i : Fin m) (b : Fin w) : Fin (m * w) :=
  ⟨i.val * w + b.val, by
    have h1 : i.val * w + w ≤ m * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w i.isLt
    omega⟩

theorem crrResWire_val (m w : ℕ) (i : Fin m) (b : Fin w) :
    (crrResWire m w i b).val = i.val * w + b.val := rfl

/-- Precision `B = Nat.clog 2 (m * (∏ ps) + 1)` guaranteeing `m * (∏ ps) < 2 ^ B`. -/
@[expose] def crrPrec {m : ℕ} (ps : Fin m → ℕ) : ℕ :=
  Nat.clog 2 (m * (∏ i : Fin m, ps i) + 1)

/-- Rank word width `rW = Nat.clog 2 (m + 1)`. -/
@[expose] def crrRankWidth (m : ℕ) : ℕ :=
  Nat.clog 2 (m + 1)

/-- Circuit computing the exact `rW`-bit binary CRT rank `crtRank ps r B < m`. -/
@[expose] def crrRankCircuit {m : ℕ} (ps : Fin m → ℕ) (w : ℕ) :
    Circuit signature (m * w) (crrRankWidth m) :=
  let B := crrPrec ps
  let rW := crrRankWidth m
  let Bsum := B + rW
  let dCircuits : List (Circuit signature (m * w) Bsum) :=
    constWordCircuit (m * w) Bsum m ::
      List.ofFn fun i : Fin m =>
        tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
          (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i
  (Circuit.wiring signature (fun j : Fin rW => ⟨B + j.val, by omega⟩)).comp
    (sumWordsCircuit (m * w) Bsum dCircuits)

/-- **Explicit Multi-Output `NC¹` CRR-to-Binary Circuit**: converts `m` residues (each in `w` bits)
modulo pairwise distinct primes `ps : Fin m → ℕ` to the `W`-bit binary representation of `x`. -/
@[expose] def crrToBinaryCircuit {m : ℕ} (ps : Fin m → ℕ) (w W : ℕ) :
    Circuit signature (m * w) W :=
  let M := ∏ i : Fin m, ps i
  let rW := crrRankWidth m
  let negMCircuit : Circuit signature (m * w) W :=
    (tableLookupCircuit rW rW W m id fun k : Fin m =>
      (2 ^ W - (k.val * M) % 2 ^ W) % 2 ^ W).comp (crrRankCircuit ps w)
  let tCircuits : List (Circuit signature (m * w) W) :=
    negMCircuit ::
      List.ofFn fun i : Fin m =>
        tableLookupCircuit (m * w) w W (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
          (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W
  sumWordsCircuit (m * w) W tCircuits

private theorem val_eval_crrRankCircuit {m w x : ℕ} {ps : Fin m → ℕ}
    (hm : 0 < m) (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps)
    (hpw : ∀ i, ps i ≤ 2 ^ w) (hx : x < ∏ i : Fin m, ps i)
    (inp : BitString (m * w))
    (hinp : ∀ i : Fin m,
      (BitString.equivFin w (fun b => inp (crrResWire m w i b)) : ℕ) = x % ps i) :
    (BitString.equivFin (crrRankWidth m)
      ((crrRankCircuit ps w).eval interpretation inp) : ℕ) =
      crtRank ps (fun i => x % ps i) (crrPrec ps) := by
  set B := crrPrec ps
  set rW := crrRankWidth m
  set Bsum := B + rW
  set r : Fin m → ℕ := fun i => x % ps i
  have hB : m * (∏ i : Fin m, ps i) < 2 ^ B :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog one_lt_two _)
  obtain ⟨-, hrank_lt, -, -, -⟩ := crt_exact_identity hm hp hinj hx (fun _ => rfl) hB
  have hrW_ge : m + 1 ≤ 2 ^ rW := Nat.le_pow_clog one_lt_two (m + 1)
  set dCircuits : List (Circuit signature (m * w) Bsum) :=
    constWordCircuit (m * w) Bsum m ::
      List.ofFn fun i : Fin m =>
        tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
          (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i
  set sWord := (sumWordsCircuit (m * w) Bsum dCircuits).eval interpretation inp
  have hsVal : (BitString.equivFin Bsum sWord : ℕ) = m + crtDyadicSum ps r B := by
    rw [val_eval_sumWordsCircuit]
    simp only [dCircuits, List.map_cons, List.sum_cons, val_eval_constWordCircuit,
      List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hterms : ∀ i : Fin m,
        (BitString.equivFin Bsum
          ((tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i).eval interpretation inp) : ℕ) =
          crtDyadicTerm ps r B i := by
      intro i
      have hri : r i < ps i := Nat.mod_lt x (hp i).pos
      rw [val_eval_tableLookupCircuit (crrResWire m w i) _ (hpw i) inp ⟨r i, hri⟩ (hinp i)]
      have hlt : crtDyadicTerm ps r B i < 2 ^ Bsum :=
        (crtDyadicTerm_lt (hp i).pos).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right B rW))
      exact Nat.mod_eq_of_lt hlt
    simp_rw [hterms]
    have hmlt : m < 2 ^ Bsum := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      rw [pow_add]
      nlinarith
    rw [Nat.mod_eq_of_lt hmlt]
    have htot_lt : m + crtDyadicSum ps r B < 2 ^ Bsum := by
      have hsum_le : crtDyadicSum ps r B < m * 2 ^ B := by
        calc crtDyadicSum ps r B
            < ∑ _i : Fin m, 2 ^ B :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i _ =>
                crtDyadicTerm_lt (hp i).pos
          _ = m * 2 ^ B := by simp
      have hm_le : m ≤ 2 ^ B := by
        have hP : 1 ≤ ∏ i : Fin m, ps i := Finset.prod_pos fun i _ => (hp i).pos
        have : m * 1 ≤ m * (∏ i : Fin m, ps i) := Nat.mul_le_mul_left m hP
        omega
      rw [pow_add]
      nlinarith
    exact Nat.mod_eq_of_lt htot_lt
  have hbits : (crrRankCircuit ps w).eval interpretation inp =
      fun j : Fin rW => (crtRank ps r B).testBit j.val := by
    funext j
    simp only [crrRankCircuit, Circuit.eval_comp, Circuit.eval_wiring]
    change sWord ⟨B + j.val, _⟩ = (crtRank ps r B).testBit j.val
    rw [← testBit_equivFin_val sWord ⟨B + j.val, _⟩, hsVal]
    simp only [crtRank_eq_div, Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add,
      ← Nat.div_div_eq_div_mul]
  rw [hbits, val_equivFin_testBit]
  exact Nat.mod_eq_of_lt (hrank_lt.trans_le (by rw [show crrRankWidth m = rW from rfl]; omega))

/-- **Exactness of `crrToBinaryCircuit`**: on the `w`-bit residues of any `x < ∏ ps ≤ 2 ^ W`,
the circuit outputs the exact `W`-bit binary representation of `x`. -/
theorem val_eval_crrToBinaryCircuit {m w W x : ℕ} {ps : Fin m → ℕ}
    (hm : 0 < m) (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps)
    (hpw : ∀ i, ps i ≤ 2 ^ w) (hMW : ∏ i : Fin m, ps i ≤ 2 ^ W)
    (hx : x < ∏ i : Fin m, ps i)
    (inp : BitString (m * w))
    (hinp : ∀ i : Fin m,
      (BitString.equivFin w (fun b => inp (crrResWire m w i b)) : ℕ) = x % ps i) :
    (BitString.equivFin W ((crrToBinaryCircuit ps w W).eval interpretation inp) : ℕ) = x := by
  set M := ∏ i : Fin m, ps i
  set B := crrPrec ps
  set rW := crrRankWidth m
  set r : Fin m → ℕ := fun i => x % ps i
  have hB : m * M < 2 ^ B := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog one_lt_two _)
  obtain ⟨hId, hrank_lt, -, -, -⟩ := crt_exact_identity hm hp hinj hx (fun _ => rfl) hB
  have hrankVal := val_eval_crrRankCircuit hm hp hinj hpw hx inp hinp
  have hrW_ge : m ≤ 2 ^ rW := (Nat.le_succ m).trans (Nat.le_pow_clog one_lt_two (m + 1))
  rw [crrToBinaryCircuit, val_eval_sumWordsCircuit]
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hneg : (BitString.equivFin W
      (((tableLookupCircuit rW rW W m id fun k : Fin m =>
        (2 ^ W - (k.val * M) % 2 ^ W) % 2 ^ W).comp (crrRankCircuit ps w)).eval interpretation
        inp) : ℕ) = (2 ^ W - (crtRank ps r B * M) % 2 ^ W) % 2 ^ W := by
    rw [Circuit.eval_comp,
      val_eval_tableLookupCircuit id _ hrW_ge _ ⟨crtRank ps r B, hrank_lt⟩
        (by simpa using hrankVal)]
    exact Nat.mod_mod _ _
  have hterms : ∀ i : Fin m,
      (BitString.equivFin W
        ((tableLookupCircuit (m * w) w W (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
          (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W).eval
          interpretation inp) : ℕ) =
        (crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j) % 2 ^ W := by
    intro i
    have hri : r i < ps i := Nat.mod_lt x (hp i).pos
    rw [val_eval_tableLookupCircuit (crrResWire m w i) _ (hpw i) inp ⟨r i, hri⟩ (hinp i),
      Nat.mod_mod]
    rfl
  rw [hneg]
  simp_rw [hterms]
  rw [Nat.add_mod, Nat.mod_mod, ← Finset.sum_nat_mod, ← Nat.add_mod, hId]
  set K := crtRank ps r B * M
  have hKlt : K % 2 ^ W < 2 ^ W := Nat.mod_lt K (by positivity)
  have hmod : (2 ^ W - K % 2 ^ W + (K + x)) % 2 ^ W =
      (2 ^ W - K % 2 ^ W + (K % 2 ^ W + x % 2 ^ W)) % 2 ^ W := by
    rw [Nat.add_mod, Nat.add_mod K x, ← Nat.add_mod]
  rw [hmod, show 2 ^ W - K % 2 ^ W + (K % 2 ^ W + x % 2 ^ W) = x % 2 ^ W + 2 ^ W by omega,
    Nat.add_mod_right, Nat.mod_mod, Nat.mod_eq_of_lt (hx.trans_le hMW)]

/-- Explicit logarithmic depth bound on `crrToBinaryCircuit`. -/
theorem depth_crrToBinaryCircuit_le {m w W Pmax : ℕ} {ps : Fin m → ℕ}
    (hPmax : ∀ i, ps i ≤ Pmax) :
    (crrToBinaryCircuit ps w W).depth ≤
      24 + 2 * Nat.clog 2 (W + 1) + 2 * Nat.clog 2 (crrPrec ps + crrRankWidth m + 1) +
        25 * Nat.clog 2 (m + 1) + Nat.clog 2 w + Nat.clog 2 (crrRankWidth m) +
        Nat.clog 2 Pmax := by
  set B := crrPrec ps
  set rW := crrRankWidth m
  set Bsum := B + rW
  -- Depth of `crrRankCircuit`.
  have hD_rank : (crrRankCircuit ps w).depth ≤
      10 + 2 * Nat.clog 2 (Bsum + 1) + Nat.clog 2 w +
        Nat.clog 2 Pmax + 12 * Nat.clog 2 (m + 1) := by
    dsimp only [crrRankCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    simp only [Circuit.depth_wiring, zero_add]
    set D_leaf := 1 + Nat.clog 2 w + Nat.clog 2 Pmax
    have hleaves : ∀ C ∈ (constWordCircuit (m * w) Bsum m ::
        List.ofFn fun i : Fin m =>
          tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i), C.depth ≤ D_leaf := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact (depth_constWordCircuit_le _ _ _).trans (by omega)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
        exact (depth_tableLookupCircuit_le _ _ _ _ _ _).trans
          (Nat.add_le_add_left (Nat.clog_mono_right 2 (hPmax i)) _)
    have hsum := depth_sumWordsCircuit_le (m * w) Bsum _ hleaves
    have hlen : (constWordCircuit (m * w) Bsum m ::
        List.ofFn fun i : Fin m =>
          tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i).length = m + 1 := by simp
    rw [hlen, max_eq_left (by omega : 1 ≤ D_leaf)] at hsum
    exact hsum.trans (by omega)
  -- Depth of `negMCircuit`.
  have hD_neg : ((tableLookupCircuit rW rW W m id fun k : Fin m =>
      (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W).comp
        (crrRankCircuit ps w)).depth ≤
      11 + 2 * Nat.clog 2 (Bsum + 1) + Nat.clog 2 w + Nat.clog 2 rW +
        Nat.clog 2 Pmax + 13 * Nat.clog 2 (m + 1) := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 := depth_tableLookupCircuit_le rW rW W m id
      (fun k : Fin m => (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W)
    have hm_cl : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
    omega
  -- Depth of `crrToBinaryCircuit`.
  dsimp only [crrToBinaryCircuit]
  set D_top := 11 + 2 * Nat.clog 2 (Bsum + 1) + Nat.clog 2 w + Nat.clog 2 rW +
    Nat.clog 2 Pmax + 13 * Nat.clog 2 (m + 1)
  have hleaves2 : ∀ C ∈
      (((tableLookupCircuit rW rW W m id fun k : Fin m =>
          (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W).comp
          (crrRankCircuit ps w)) ::
        List.ofFn fun i : Fin m =>
          tableLookupCircuit (m * w) w W (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W),
      C.depth ≤ D_top := by
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hD_neg
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      have h1 := depth_tableLookupCircuit_le (m * w) w W (ps i) (crrResWire m w i)
        (fun v : Fin (ps i) =>
          (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W)
      have h2 := Nat.clog_mono_right 2 (hPmax i)
      omega
  have hsum2 := depth_sumWordsCircuit_le (m * w) W _ hleaves2
  have hlen2 : (((tableLookupCircuit rW rW W m id fun k : Fin m =>
        (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W).comp
        (crrRankCircuit ps w)) ::
      List.ofFn fun i : Fin m =>
        tableLookupCircuit (m * w) w W (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
          (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W).length =
      m + 1 := by simp
  rw [hlen2, max_eq_left (by omega : 1 ≤ D_top)] at hsum2
  exact hsum2.trans (by omega)

/-- Explicit polynomial size bound on `crrToBinaryCircuit`. -/
theorem size_crrToBinaryCircuit_le {m w W Pmax : ℕ} {ps : Fin m → ℕ}
    (hPmax : ∀ i, ps i ≤ Pmax) :
    let Bsum := crrPrec ps + crrRankWidth m
    let S_rank := 21 * (Bsum + 1) ^ 2 + 1 +
      (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum)
    let S_leaf := W * (m * (2 * crrRankWidth m + 2) + 1) + S_rank +
      W * (Pmax * (2 * w + 2) + 1)
    (crrToBinaryCircuit ps w W).size ≤
      21 * (W + 1) ^ 2 + 1 + (m + 1) * (S_leaf + 41 * W) := by
  dsimp only
  set B := crrPrec ps
  set rW := crrRankWidth m
  set Bsum := B + rW
  set S_rank := 21 * (Bsum + 1) ^ 2 + 1 +
    (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum)
  set S_leaf := W * (m * (2 * rW + 2) + 1) + S_rank + W * (Pmax * (2 * w + 2) + 1)
  have hS_rank : (crrRankCircuit ps w).size ≤ S_rank := by
    dsimp only [crrRankCircuit]
    rw [Circuit.size_comp, Circuit.size_wiring, add_zero]
    have hleaves : ∀ C ∈ (constWordCircuit (m * w) Bsum m ::
        List.ofFn fun i : Fin m =>
          tableLookupCircuit (m * w) w Bsum (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (2 ^ B * ((v.val * crtInv ps i) % ps i)) / ps i),
        C.size ≤ Bsum * (Pmax * (2 * w + 2) + 1) := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · rw [size_constWordCircuit]
        exact Nat.le_mul_of_pos_right Bsum (by omega)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
        exact (size_tableLookupCircuit_le _ _ _ _ _ _).trans
          (Nat.mul_le_mul_left Bsum (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (hPmax i)) 1))
    have hsum := size_sumWordsCircuit_le (m * w) Bsum _ hleaves
    simpa [S_rank] using hsum
  dsimp only [crrToBinaryCircuit]
  have hleaves2 : ∀ C ∈
      (((tableLookupCircuit rW rW W m id fun k : Fin m =>
          (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W).comp
          (crrRankCircuit ps w)) ::
        List.ofFn fun i : Fin m =>
          tableLookupCircuit (m * w) w W (ps i) (crrResWire m w i) fun v : Fin (ps i) =>
            (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W),
      C.size ≤ S_leaf := by
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · rw [Circuit.size_comp]
      have h1 := size_tableLookupCircuit_le rW rW W m id
        (fun k : Fin m => (2 ^ W - (k.val * ∏ i : Fin m, ps i) % 2 ^ W) % 2 ^ W)
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
      have h1 := (size_tableLookupCircuit_le (m * w) w W (ps i) (crrResWire m w i)
        (fun v : Fin (ps i) =>
          (((v.val * crtInv ps i) % ps i) * (∏ j ∈ Finset.univ.erase i, ps j)) % 2 ^ W)).trans
        (Nat.mul_le_mul_left W (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hPmax i)) 1))
      omega
  simpa using size_sumWordsCircuit_le (m * w) W _ hleaves2

/-! ### Part 3: Odd-Prime CRR-to-Binary Membership in `Cslib.Circuits.Boolean.NC 1` -/

/-- Uniform bit width per odd-prime residue for `m` odd primes:
`crrWordWidth m = Nat.clog 2 (oddPrimeBound m + 1)`. -/
@[expose] def crrWordWidth (m : ℕ) : ℕ :=
  Nat.clog 2 (oddPrimeBound m + 1)

theorem crrWordWidth_eq (m : ℕ) : crrWordWidth m = Nat.clog 2 (oddPrimeBound m + 1) := rfl

/-- Output binary bit width for `m` odd primes: `m * crrWordWidth m`. -/
abbrev crrOutWidth (m : ℕ) : ℕ :=
  m * crrWordWidth m

theorem crrOutWidth_eq (m : ℕ) : crrOutWidth m = m * crrWordWidth m := rfl

/-- Input length of the `m`-prime CRR bit-extraction slice: `m * w + ⌈log₂ (m * w + 1)⌉`. -/
abbrev crrSliceLen (m : ℕ) : ℕ :=
  crrOutWidth m + Nat.clog 2 (crrOutWidth m + 1)

theorem crrSliceLen_eq (m : ℕ) :
    crrSliceLen m = crrOutWidth m + Nat.clog 2 (crrOutWidth m + 1) := rfl

private theorem oddPrime_le_oddPrimeBound_of_lt {m : ℕ} (i : Fin m) :
    oddPrime i ≤ oddPrimeBound m :=
  (oddPrime_le_bound i.val).trans (oddPrimeBound_mono i.isLt.le)

private theorem crrWordWidth_pos (m : ℕ) : 1 ≤ crrWordWidth m := by
  by_contra h
  have h0 : crrWordWidth m = 0 := by omega
  have hle := Nat.le_pow_clog one_lt_two (oddPrimeBound m + 1)
  rw [show Nat.clog 2 (oddPrimeBound m + 1) = crrWordWidth m from rfl, h0, pow_zero] at hle
  rw [oddPrimeBound_eq] at hle
  have : 12 ≤ (m + 3) * (2 * Nat.log 2 (m + 3) + 4) := by
    calc 12 ≤ (m + 3) * 4 := by omega
      _ ≤ (m + 3) * (2 * Nat.log 2 (m + 3) + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem crrWordWidth_mono : Monotone crrWordWidth := by
  intro a b hab
  unfold crrWordWidth
  exact Nat.clog_mono_right 2 (Nat.add_le_add_right (oddPrimeBound_mono hab) 1)

private theorem crrSliceLen_strictMono : StrictMono crrSliceLen := by
  intro a b hab
  unfold crrSliceLen crrOutWidth
  have hw_pos := crrWordWidth_pos b
  have hw_le := crrWordWidth_mono hab.le
  have h1 : a * crrWordWidth a < b * crrWordWidth b := by
    calc a * crrWordWidth a ≤ a * crrWordWidth b := Nat.mul_le_mul_left a hw_le
      _ < b * crrWordWidth b := Nat.mul_lt_mul_of_pos_right hab hw_pos
  have h2 : Nat.clog 2 (a * crrWordWidth a + 1) ≤ Nat.clog 2 (b * crrWordWidth b + 1) :=
    Nat.clog_mono_right 2 (by omega)
  omega

/-- Canonical `Language Bool` for CRR-to-binary bit extraction over odd primes:
a bitstring `u` of length `crrSliceLen m` (`m ≥ 1`) encodes `m` residue blocks of width
`crrWordWidth m` followed by a bit index `K`; `u ∈ crrBitLanguage` iff there is `x < ∏_{i < m}
oddPrime i` matching the `m` residue blocks whose `K`-th binary bit is `true` (and `K < m * w`). -/
@[expose] def crrBitLanguage : Language Bool :=
  {u : List Bool | ∃ (m : ℕ), 0 < m ∧ ∃ (heq : u.length = crrSliceLen m),
    let bs : BitString (crrSliceLen m) := fun j => u[j.val]'(by omega)
    let w := crrWordWidth m
    let W := crrOutWidth m
    let K := (BitString.equivFin (Nat.clog 2 (W + 1)) (BitString.sndBits bs) : ℕ)
    K < W ∧
    ∃ x < ∏ i : Fin m, oddPrime i,
      (∀ i : Fin m,
        (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) =
          x % oddPrime i) ∧
      x.testBit K = true}

theorem mem_crrBitLanguage_iff (u : List Bool) :
    u ∈ crrBitLanguage ↔
      ∃ (m : ℕ), 0 < m ∧ ∃ (heq : u.length = crrSliceLen m),
        let bs : BitString (crrSliceLen m) := fun j => u[j.val]'(by omega)
        let w := crrWordWidth m
        let W := crrOutWidth m
        let K := (BitString.equivFin (Nat.clog 2 (W + 1)) (BitString.sndBits bs) : ℕ)
        K < W ∧
        ∃ x < ∏ i : Fin m, oddPrime i,
          (∀ i : Fin m,
            (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) =
              x % oddPrime i) ∧
          x.testBit K = true := Iff.rfl

/-- Single-bit selector circuit: given a `W`-bit value followed by a `kW`-bit index `K`, outputs
bit `K` of the value (and `false` if `K ≥ W`), using a balanced OR-of-ANDs in depth `O(log W)`. -/
@[expose] def bitSelectCircuit (W kW : ℕ) : Circuit signature (W + kW) 1 :=
  (Formula.orList (List.ofFn fun j : Fin W =>
    (eqWordFormula (W + kW) kW (fun b => Fin.natAdd W b) j.val).and
      (Formula.input (Fin.castAdd kW j)))).toCircuit

private theorem eval_bitSelectCircuit {W kW : ℕ} (hWk : W ≤ 2 ^ kW)
    (valBits : BitString W) (idxBits : BitString kW) :
    (bitSelectCircuit W kW).eval interpretation (Fin.append valBits idxBits) 0 =
      if h : (BitString.equivFin kW idxBits : ℕ) < W then
        valBits ⟨(BitString.equivFin kW idxBits : ℕ), h⟩
      else false := by
  simp only [bitSelectCircuit, Formula.eval_toCircuit, Formula.eval_orList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, Formula.eval_and,
    Formula.eval_input, Fin.append_left, Bool.and_eq_true]
  have hwire : (fun b : Fin kW => (Fin.append valBits idxBits) (Fin.natAdd W b)) = idxBits := by
    funext b; exact Fin.append_right valBits idxBits b
  constructor
  · rintro ⟨j, heq, hv⟩
    rw [eval_eqWordFormula _ (lt_of_lt_of_le j.isLt hWk), hwire] at heq
    have hidx : (BitString.equivFin kW idxBits : ℕ) = j.val := by simpa using heq
    rw [dite_eq_left (hidx ▸ j.isLt)]
    simpa [hidx] using hv
  · intro h
    split_ifs at h with hlt
    refine ⟨⟨(BitString.equivFin kW idxBits : ℕ), hlt⟩, ?_, h⟩
    rw [eval_eqWordFormula _ (lt_of_lt_of_le hlt hWk), hwire]
    simp

private theorem size_bitSelectCircuit_le (W kW : ℕ) :
    (bitSelectCircuit W kW).size ≤ W * (2 * kW + 3) + 1 := by
  unfold bitSelectCircuit
  rw [Formula.size_toCircuit]
  set l := List.ofFn fun j : Fin W =>
    (eqWordFormula (W + kW) kW (fun b => Fin.natAdd W b) j.val).and
      (Formula.input (Fin.castAdd kW j))
  by_cases hl : l = []
  · rw [hl]; simp [Formula.const]
  · have hsz := Formula.size_orList_add_one hl
    have hlen : l.length = W := by simp [l]
    have hsum : (l.map Formula.size).sum ≤ W * (2 * kW + 2) := by
      calc (l.map Formula.size).sum
          ≤ (l.map fun _ => 2 * kW + 2).sum := by
            refine List.sum_le_sum fun F hF => ?_
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF
            have h1 := size_eqWordFormula_le (W + kW) kW (fun b => Fin.natAdd W b) j.val
            simp only [Formula.size_and, Formula.size_input, add_zero]
            omega
        _ = l.length * (2 * kW + 2) := by simp
        _ = W * (2 * kW + 2) := by rw [hlen]
    have hlin : W * (2 * kW + 2) + W = W * (2 * kW + 3) := by ring
    omega

private theorem depth_bitSelectCircuit_le (W kW : ℕ) :
    (bitSelectCircuit W kW).depth ≤ 2 + Nat.clog 2 kW + Nat.clog 2 W := by
  unfold bitSelectCircuit
  refine (Formula.depth_toCircuit_le _).trans ?_
  rw [formula_depth_eq_depthWith]
  set l := List.ofFn fun j : Fin W =>
    (eqWordFormula (W + kW) kW (fun b => Fin.natAdd W b) j.val).and
      (Formula.input (Fin.castAdd kW j))
  have hmem : ∀ F ∈ l, F.depthWith (fun _ => 1) ≤ 2 + Nat.clog 2 kW := by
    intro F hF
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF
    have h1 : (eqWordFormula (W + kW) kW (fun b => Fin.natAdd W b) j.val).depthWith (fun _ => 1) ≤
        1 + Nat.clog 2 kW := by
      rw [← formula_depth_eq_depthWith]
      exact depth_eqWordFormula_le (W + kW) kW (fun b => Fin.natAdd W b) j.val
    simp only [Formula.depthWith_and, Formula.depthWith_input]
    exact (Nat.add_le_add_right (max_le h1 (Nat.zero_le _)) 1).trans (by omega)
  have hdw := Formula.depthWith_orList_le (cost := fun _ => 1) hmem (fun _ => by omega)
  simpa [l] using hdw

/-- Validity-checking formula: verifies that every `w`-bit residue slot `i : Fin m` encodes an
integer strictly less than `oddPrime i`. -/
@[expose] noncomputable def crrValidCircuit (m : ℕ) : Circuit signature (crrSliceLen m) 1 :=
  let w := crrWordWidth m
  let W := crrOutWidth m
  let kW := Nat.clog 2 (W + 1)
  (Formula.andList (List.ofFn fun i : Fin m =>
    Formula.orList (List.ofFn fun v : Fin (oddPrime i) =>
      eqWordFormula (W + kW) w (fun b => Fin.castAdd kW (crrResWire m w i b)) v.val))).toCircuit

private theorem eval_crrValidCircuit {m : ℕ} (bs : BitString (crrSliceLen m)) :
    (crrValidCircuit m).eval interpretation bs 0 =
      decide (∀ i : Fin m,
        (BitString.equivFin (crrWordWidth m)
          (fun b => BitString.fstBits bs (crrResWire m (crrWordWidth m) i b)) : ℕ) <
          oddPrime i) := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  simp only [crrValidCircuit, Formula.eval_toCircuit, Formula.eval_andList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Formula.eval_orList, List.any_eq_true, exists_exists_eq_and, decide_eq_true_eq]
  refine forall_congr' fun i => ?_
  have hpi_le : oddPrime i ≤ 2 ^ w :=
    (oddPrime_le_oddPrimeBound_of_lt i).trans
      ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _))
  constructor
  · rintro ⟨v, hv⟩
    rw [eval_eqWordFormula _ (lt_of_lt_of_le v.isLt hpi_le)] at hv
    have heq : (BitString.equivFin w
        (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) = v.val := by
      simpa using hv
    exact heq ▸ v.isLt
  · intro hlt
    refine ⟨⟨_, hlt⟩, ?_⟩
    rw [eval_eqWordFormula _ (lt_of_lt_of_le hlt hpi_le)]
    simp [w]

private theorem size_crrValidCircuit_le (m : ℕ) :
    (crrValidCircuit m).size ≤ m * (oddPrimeBound m * (2 * crrWordWidth m + 2) + 2) + 1 := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  unfold crrValidCircuit
  rw [Formula.size_toCircuit]
  set l := List.ofFn fun i : Fin m =>
    Formula.orList (List.ofFn fun v : Fin (oddPrime i) =>
      eqWordFormula (W + kW) w (fun b => Fin.castAdd kW (crrResWire m w i b)) v.val)
  by_cases hl : l = []
  · rw [hl]; simp [Formula.const]
  · have hsz := Formula.size_andList_add_one hl
    have hlen : l.length = m := by simp [l]
    have hsum : (l.map Formula.size).sum ≤ m * (oddPrimeBound m * (2 * w + 2) + 1) := by
      calc (l.map Formula.size).sum
          ≤ (l.map fun _ => oddPrimeBound m * (2 * w + 2) + 1).sum := by
            refine List.sum_le_sum fun F hF => ?_
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
            have hpi_le : oddPrime i ≤ oddPrimeBound m := oddPrime_le_oddPrimeBound_of_lt i
            set li := List.ofFn fun v : Fin (oddPrime i) =>
              eqWordFormula (W + kW) w (fun b => Fin.castAdd kW (crrResWire m w i b)) v.val
            by_cases hli : li = []
            · rw [hli]; simp [Formula.const]
            · have hsi := Formula.size_orList_add_one hli
              have hleni : li.length = oddPrime i := by simp [li]
              have hsumi : (li.map Formula.size).sum ≤ oddPrime i * (2 * w + 1) := by
                calc (li.map Formula.size).sum
                    ≤ (li.map fun _ => 2 * w + 1).sum := by
                      refine List.sum_le_sum fun G hG => ?_
                      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hG
                      exact size_eqWordFormula_le _ _ _ _
                  _ = li.length * (2 * w + 1) := by simp
                  _ = oddPrime i * (2 * w + 1) := by rw [hleni]
              have hmul : oddPrime i * (2 * w + 2) ≤ oddPrimeBound m * (2 * w + 2) :=
                Nat.mul_le_mul_right _ hpi_le
              have hlin : oddPrime i * (2 * w + 1) + oddPrime i = oddPrime i * (2 * w + 2) := by
                ring
              omega
        _ = l.length * (oddPrimeBound m * (2 * w + 2) + 1) := by simp
        _ = m * (oddPrimeBound m * (2 * w + 2) + 1) := by rw [hlen]
    have hlin : m * (oddPrimeBound m * (2 * w + 2) + 1) + m =
        m * (oddPrimeBound m * (2 * w + 2) + 2) := by ring
    omega

private theorem depth_crrValidCircuit_le (m : ℕ) :
    (crrValidCircuit m).depth ≤
      1 + Nat.clog 2 (crrWordWidth m) + Nat.clog 2 (oddPrimeBound m) + Nat.clog 2 m := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  unfold crrValidCircuit
  refine (Formula.depth_toCircuit_le _).trans ?_
  rw [formula_depth_eq_depthWith]
  set l := List.ofFn fun i : Fin m =>
    Formula.orList (List.ofFn fun v : Fin (oddPrime i) =>
      eqWordFormula (W + kW) w (fun b => Fin.castAdd kW (crrResWire m w i b)) v.val)
  have hmem : ∀ F ∈ l,
      F.depthWith (fun _ => 1) ≤ 1 + Nat.clog 2 w + Nat.clog 2 (oddPrimeBound m) := by
    intro F hF
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    have hpi_le : oddPrime i ≤ oddPrimeBound m := oddPrime_le_oddPrimeBound_of_lt i
    have hsub : ∀ G ∈ List.ofFn (fun v : Fin (oddPrime i) =>
        eqWordFormula (W + kW) w (fun b => Fin.castAdd kW (crrResWire m w i b)) v.val),
        G.depthWith (fun _ => 1) ≤ 1 + Nat.clog 2 w := by
      intro G hG
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hG
      rw [← formula_depth_eq_depthWith]
      exact depth_eqWordFormula_le _ _ _ _
    have hdw := Formula.depthWith_orList_le (cost := fun _ => 1) hsub (fun _ => by omega)
    have hcl : Nat.clog 2 (oddPrime i) ≤ Nat.clog 2 (oddPrimeBound m) :=
      Nat.clog_mono_right 2 hpi_le
    simp only [List.length_ofFn, one_mul] at hdw
    exact hdw.trans (by omega)
  have hdw := Formula.depthWith_andList_le (cost := fun _ => 1) hmem (fun _ => by omega)
  simpa [l] using hdw

/-- Slice circuit for `crrBitLanguage` at valid slice length `crrSliceLen m` (`m ≥ 1`). -/
@[expose] noncomputable def crrBitSliceCircuit (m : ℕ) : Circuit signature (crrSliceLen m) 1 :=
  let w := crrWordWidth m
  let W := crrOutWidth m
  let kW := Nat.clog 2 (W + 1)
  let crrVal : Circuit signature (W + kW) W :=
    (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
      (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))
  let idxPass : Circuit signature (W + kW) kW :=
    Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j)
  let bitOut : Circuit signature (W + kW) 1 :=
    (bitSelectCircuit W kW).comp (crrVal.append idxPass)
  (Circuit.oneGate Op.and ![0, 1]).comp ((crrValidCircuit m).append bitOut)

private theorem exists_crt_unique {m : ℕ} (r : Fin m → ℕ)
    (hr : ∀ i, r i < oddPrime i) :
    ∃ x < ∏ i : Fin m, oddPrime i, ∀ i : Fin m, x % oddPrime i = r i := by
  -- Use `Fin.induction` / Mathlib CRT via `Nat.chineseRemainder` over `Fin m`.
  have haux : ∀ k : ℕ, ∃ x < ∏ i ∈ Finset.range k, oddPrime i,
      ∀ (i : ℕ) (hi : i < k), x % oddPrime i = if h : i < m then r ⟨i, h⟩ else 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨x, hxlt, hxmod⟩ := ih
      set P := ∏ i ∈ Finset.range k, oddPrime i
      set p := oddPrime k
      have hcop : Nat.Coprime P p := by
        refine Nat.Coprime.prod_left fun j hj => ?_
        have hlt : j < k := Finset.mem_range.mp hj
        exact (Nat.coprime_primes (oddPrime_prime j) (oddPrime_prime k)).mpr
          (fun h => hlt.ne (oddPrime_injective h))
      set rk := if h : k < m then r ⟨k, h⟩ else 0
      have hrk : rk < p := by
        dsimp only [rk]
        split_ifs with h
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

private theorem computes_crrBitSliceCircuit {m : ℕ} (hm : 0 < m) :
    (crrBitSliceCircuit m).Computes interpretation
      (single (crrBitLanguage.slice (crrSliceLen m))) := by
  intro bs
  funext o
  rw [Subsingleton.elim o 0]
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  have hpi_le : ∀ i : Fin m, oddPrime i ≤ 2 ^ w := fun i =>
    (oddPrime_le_oddPrimeBound_of_lt i).trans
      ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _))
  have hMW : ∏ i : Fin m, oddPrime i ≤ 2 ^ W := by
    calc ∏ i : Fin m, oddPrime i ≤ ∏ _i : Fin m, 2 ^ w := Finset.prod_le_prod fun i _ => hpi_le i
      _ = (2 ^ w) ^ m := by simp
      _ = 2 ^ W := by rw [← pow_mul, mul_comm]
  have hWk : W ≤ 2 ^ kW := (Nat.le_succ W).trans (Nat.le_pow_clog one_lt_two (W + 1))
  -- Evaluate LHS `crrBitSliceCircuit m`.
  have hLHS : (crrBitSliceCircuit m).eval interpretation bs 0 =
      ((crrValidCircuit m).eval interpretation bs 0 &&
        (bitSelectCircuit W kW).eval interpretation
          (Fin.append
            ((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).eval interpretation
              (BitString.fstBits bs))
            (BitString.sndBits bs)) 0) := by
    dsimp only [crrBitSliceCircuit]
    rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]
    simp only [interpretation, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : Fin.append ((crrValidCircuit m).eval interpretation bs)
        (((bitSelectCircuit W kW).comp
          (((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
            (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))).append
            (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j)))).eval
          interpretation bs) (0 : Fin (1 + 1)) =
        (crrValidCircuit m).eval interpretation bs 0 :=
      Fin.append_left _ _ (0 : Fin 1)
    have h1 : Fin.append ((crrValidCircuit m).eval interpretation bs)
        (((bitSelectCircuit W kW).comp
          (((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
            (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))).append
            (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j)))).eval
          interpretation bs) (1 : Fin (1 + 1)) =
        ((bitSelectCircuit W kW).comp
          (((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
            (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))).append
            (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j)))).eval
          interpretation bs 0 :=
      Fin.append_right _ _ (0 : Fin 1)
    rw [h0, h1, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_wiring]
    rfl
  rw [hLHS, eval_crrValidCircuit, eval_bitSelectCircuit hWk]
  simp only [single_apply, Language.slice]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change ((∀ i : Fin m,
        (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) <
          oddPrime i) ∧
      (if h : (BitString.equivFin kW (BitString.sndBits bs) : ℕ) < W then
        ((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).eval interpretation
          (BitString.fstBits bs)) ⟨(BitString.equivFin kW (BitString.sndBits bs) : ℕ), h⟩
      else false) = true) ↔
    List.ofFn bs ∈ crrBitLanguage
  have hmem_iff : List.ofFn bs ∈ crrBitLanguage ↔
      (BitString.equivFin kW (BitString.sndBits bs) : ℕ) < W ∧
      ∃ x < ∏ i : Fin m, oddPrime i,
        (∀ i : Fin m,
          (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) =
            x % oddPrime i) ∧
        x.testBit (BitString.equivFin kW (BitString.sndBits bs) : ℕ) = true := by
    unfold crrBitLanguage
    constructor
    · rintro ⟨m', hm', heq, hK, x, hx, hres, hbit⟩
      have hmm : m' = m := crrSliceLen_strictMono.injective (by simpa using heq.symm)
      subst m'
      have hbs : (fun j : Fin (crrSliceLen m) => (List.ofFn bs)[j.val]'(by omega)) = bs := by
        funext j; simp
      rw [hbs] at hK hres hbit
      exact ⟨hK, x, hx, hres, hbit⟩
    · intro h
      refine ⟨m, hm, List.length_ofFn, ?_⟩
      simpa [w, W, kW] using h
  rw [hmem_iff]
  constructor
  · rintro ⟨hvalid, hsel⟩
    split_ifs at hsel with hK
    obtain ⟨x, hx, hxmod⟩ := exists_crt_unique
      (fun i => (BitString.equivFin w
        (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ)) hvalid
    have hinp : ∀ i : Fin m,
        (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) =
          x % oddPrime i := fun i => (hxmod i).symm
    have hval := val_eval_crrToBinaryCircuit hm (fun i => oddPrime_prime i)
      (fun a b hab => Fin.ext (oddPrime_injective hab)) hpi_le hMW hx (BitString.fstBits bs) hinp
    have hbit : x.testBit (BitString.equivFin kW (BitString.sndBits bs) : ℕ) = true := by
      rw [← hval, testBit_equivFin_val _ ⟨_, hK⟩]
      exact hsel
    exact ⟨hK, x, hx, hinp, hbit⟩
  · rintro ⟨hK, x, hx, hinp, hbit⟩
    have hvalid : ∀ i : Fin m,
        (BitString.equivFin w (fun b => BitString.fstBits bs (crrResWire m w i b)) : ℕ) <
          oddPrime i := fun i => by rw [hinp i]; exact Nat.mod_lt x (oddPrime_prime i).pos
    have hval := val_eval_crrToBinaryCircuit hm (fun i => oddPrime_prime i)
      (fun a b hab => Fin.ext (oddPrime_injective hab)) hpi_le hMW hx (BitString.fstBits bs) hinp
    refine ⟨hvalid, ?_⟩
    rw [dite_eq_left hK,
      ← testBit_equivFin_val ((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).eval
        interpretation (BitString.fstBits bs)) ⟨_, hK⟩, hval]
    exact hbit

private theorem clog_le_log_add_one (a : ℕ) : Nat.clog 2 a ≤ Nat.log 2 a + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two a).le

private theorem clog_le_self (a : ℕ) : Nat.clog 2 a ≤ a :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem log_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos ha hb).ne' ?_)
      calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
            Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self one_lt_two a)
              (Nat.lt_pow_succ_log_self one_lt_two b)
        _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1 + 1) := by rw [← pow_add]; congr 1; omega

private theorem crrPrec_oddPrime_le (m : ℕ) :
    crrPrec (fun i : Fin m => oddPrime i) ≤ crrOutWidth m + m + 2 := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  have hM_le : ∏ i : Fin m, oddPrime i ≤ 2 ^ W := by
    calc ∏ i : Fin m, oddPrime i
        ≤ ∏ _i : Fin m, 2 ^ w := Finset.prod_le_prod fun i _ =>
          (oddPrime_le_oddPrimeBound_of_lt i).trans
            ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _))
      _ = (2 ^ w) ^ m := by simp
      _ = 2 ^ W := by rw [← pow_mul, mul_comm]
  unfold crrPrec
  refine Nat.clog_le_of_le_pow ?_
  have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
  have h1 : m * (∏ i : Fin m, oddPrime i) + 1 ≤ 2 ^ m * 2 ^ W + 1 := by
    have := Nat.mul_le_mul hm2.le hM_le; omega
  have h2 : 2 ^ m * 2 ^ W + 1 ≤ 2 ^ (W + m + 2) := by
    calc 2 ^ m * 2 ^ W + 1 = 2 ^ (W + m) + 1 := by rw [← pow_add, show m + W = W + m by omega]
      _ ≤ 2 ^ (W + m) * 4 := by
          have : 1 ≤ 2 ^ (W + m) := Nat.one_le_two_pow
          omega
      _ = 2 ^ (W + m + 2) := by rw [pow_add]; ring
  exact h1.trans h2

private theorem depth_crrBitSliceCircuit_le {m : ℕ} (hm : 0 < m) :
    (crrBitSliceCircuit m).depth ≤ 1000 * (Nat.log 2 (crrSliceLen m) + 1) := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  set N := crrSliceLen m
  have hN_eq : N = W + kW := rfl
  have hW_le_N : W ≤ N := Nat.le_add_right W kW
  have hm_le_N : m ≤ N := (Nat.le_mul_of_pos_right m (crrWordWidth_pos m)).trans hW_le_N
  have hw_le_N : w ≤ N := (Nat.le_mul_of_pos_left w hm).trans hW_le_N
  have hkW_le_N : kW ≤ N := Nat.le_add_left kW W
  have hprec_le : crrPrec (fun i : Fin m => oddPrime i) ≤ W + m + 2 := crrPrec_oddPrime_le m
  have hPbound_le : oddPrimeBound m ≤ 8 * (N + 3) ^ 2 := by
    rw [oddPrimeBound_eq]
    have hlog3 : Nat.log 2 (m + 3) ≤ m + 3 := Nat.log_le_self 2 (m + 3)
    have h1 : (m + 3) * (2 * Nat.log 2 (m + 3) + 4) ≤ (N + 3) * (2 * (N + 3) + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hclog_le : ∀ a, a ≤ 8 * (N + 3) ^ 2 → Nat.clog 2 a ≤ 3 * (Nat.log 2 N + 1) + 12 := by
    intro a ha
    have h1 : Nat.clog 2 a ≤ Nat.log 2 a + 1 := clog_le_log_add_one a
    have h2 : Nat.log 2 a ≤ Nat.log 2 (8 * (N + 3) ^ 2) := Nat.log_mono_right ha
    have h3 : Nat.log 2 (8 * (N + 3) ^ 2) ≤
        Nat.log 2 8 + Nat.log 2 ((N + 3) ^ 2) + 1 := log_mul_le 8 ((N + 3) ^ 2)
    have h4 : Nat.log 2 ((N + 3) ^ 2) ≤ Nat.log 2 (N + 3) + Nat.log 2 (N + 3) + 1 := by
      rw [sq]; exact log_mul_le (N + 3) (N + 3)
    have h5 : Nat.log 2 (N + 3) ≤ Nat.log 2 N + 3 := by
      have : N + 3 ≤ 4 * N := by omega
      have h5a := (Nat.log_mono_right this).trans (log_mul_le 4 N)
      have h4eq : Nat.log 2 4 = 2 := by decide
      rw [h4eq] at h5a
      omega
    have h8 : Nat.log 2 8 = 3 := by decide
    omega
  have hcW : Nat.clog 2 (W + 1) ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ (by nlinarith)
  have hcw : Nat.clog 2 w ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ (by nlinarith)
  have hckW : Nat.clog 2 kW ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ (by nlinarith)
  have hcm1 : Nat.clog 2 (m + 1) ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ (by nlinarith)
  have hcm : Nat.clog 2 m ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ (by nlinarith)
  have hcP : Nat.clog 2 (oddPrimeBound m) ≤ 3 * (Nat.log 2 N + 1) + 12 := hclog_le _ hPbound_le
  have hcrW : Nat.clog 2 (crrRankWidth m) ≤ 3 * (Nat.log 2 N + 1) + 12 :=
    hclog_le _ (by have := clog_le_self (m + 1); unfold crrRankWidth; nlinarith)
  have hcB : Nat.clog 2 (crrPrec (fun i : Fin m => oddPrime i) + crrRankWidth m + 1) ≤
      3 * (Nat.log 2 N + 1) + 12 :=
    hclog_le _ (by have := clog_le_self (m + 1); unfold crrRankWidth; nlinarith)
  have hDcrr := depth_crrToBinaryCircuit_le (ps := fun i : Fin m => oddPrime i) (w := w)
    (W := W) oddPrime_le_oddPrimeBound_of_lt
  have hDval : (crrValidCircuit m).depth ≤
      1 + Nat.clog 2 w + Nat.clog 2 (oddPrimeBound m) + Nat.clog 2 m :=
    depth_crrValidCircuit_le m
  have hDsel := depth_bitSelectCircuit_le W kW
  have hDall : (crrBitSliceCircuit m).depth ≤
      1 + max (crrValidCircuit m).depth
        ((bitSelectCircuit W kW).depth +
          (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).depth) := by
    dsimp only [crrBitSliceCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 : (Circuit.oneGate (σ := signature) Op.and (![0, 1] : Fin 2 → Fin 2)).depth ≤ 1 := by
      simp
    have h2 := Circuit.depth_append_le (crrValidCircuit m)
      ((bitSelectCircuit W kW).comp
        (((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
          (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))).append
          (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j))))
    have h3 := Circuit.depth_comp_le (bitSelectCircuit W kW)
      (((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
        (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))).append
        (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j)))
    have h4 := Circuit.depth_append_le
      ((crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).comp
        (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j)))
      (Circuit.wiring signature (fun j : Fin kW => Fin.natAdd W j))
    have h5 := Circuit.depth_comp_le (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W)
      (Circuit.wiring signature (fun j : Fin W => Fin.castAdd kW j))
    rw [Circuit.depth_wiring, add_zero] at h5
    rw [Circuit.depth_wiring, max_eq_left (Nat.zero_le _)] at h4
    exact Nat.add_le_add h1
      (h2.trans (max_le_max_left _ (h3.trans (Nat.add_le_add_left (h4.trans h5) _))))
  have hcW0 : Nat.clog 2 W ≤ Nat.clog 2 (W + 1) := Nat.clog_mono_right 2 (Nat.le_succ W)
  change (crrBitSliceCircuit m).depth ≤ 1000 * (Nat.log 2 N + 1)
  omega

private theorem size_crrBitSliceCircuit_le {m : ℕ} (hm : 0 < m) :
    (crrBitSliceCircuit m).size ≤ 10 ^ 6 * (crrSliceLen m + 2) ^ 6 := by
  set w := crrWordWidth m
  set W := crrOutWidth m
  set kW := Nat.clog 2 (W + 1)
  set N := crrSliceLen m
  set M2 := N + 2
  have hM2_pos : 2 ≤ M2 := by omega
  have hW_le_N : W ≤ N := Nat.le_add_right W kW
  have hm_le_N : m ≤ N := (Nat.le_mul_of_pos_right m (crrWordWidth_pos m)).trans hW_le_N
  have hw_le_N : w ≤ N := (Nat.le_mul_of_pos_left w hm).trans hW_le_N
  have hkW_le_N : kW ≤ N := Nat.le_add_left kW W
  have hprec_le : crrPrec (fun i : Fin m => oddPrime i) ≤ W + m + 2 := crrPrec_oddPrime_le m
  have hrW_le : crrRankWidth m ≤ N + 1 := (clog_le_self (m + 1)).trans (by omega)
  set Bsum := crrPrec (fun i : Fin m => oddPrime i) + crrRankWidth m
  have hBsum_le : Bsum ≤ 3 * M2 := by omega
  set Pmax := oddPrimeBound m
  have hPbound_le : Pmax ≤ 20 * M2 ^ 2 := by
    dsimp only [Pmax]
    rw [oddPrimeBound_eq]
    have hlog3 : Nat.log 2 (m + 3) ≤ m + 3 := Nat.log_le_self 2 (m + 3)
    have h1 : (m + 3) * (2 * Nat.log 2 (m + 3) + 4) ≤ (N + 3) * (2 * (N + 3) + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have : N + 3 ≤ 2 * M2 := by omega
    nlinarith
  have hScrr : (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).size ≤
      21 * (W + 1) ^ 2 + 1 + (m + 1) *
        (W * (m * (2 * crrRankWidth m + 2) + 1) +
          (21 * (Bsum + 1) ^ 2 + 1 +
            (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum)) +
          W * (Pmax * (2 * w + 2) + 1) + 41 * W) :=
    size_crrToBinaryCircuit_le (ps := fun i : Fin m => oddPrime i) (w := w)
      (W := W) oddPrime_le_oddPrimeBound_of_lt
  have hSval : (crrValidCircuit m).size ≤ m * (Pmax * (2 * w + 2) + 2) + 1 :=
    size_crrValidCircuit_le m
  have hSsel := size_bitSelectCircuit_le W kW
  have hSall : (crrBitSliceCircuit m).size =
      1 + (crrValidCircuit m).size + (bitSelectCircuit W kW).size +
        (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).size := by
    dsimp only [crrBitSliceCircuit]
    simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_append, Circuit.size_wiring,
      add_zero]
    ring
  have hpow16 : 1 ≤ M2 ^ 6 := Nat.one_le_pow 6 M2 (by omega)
  have hpow13 : 1 ≤ M2 ^ 3 := Nat.one_le_pow 3 M2 (by omega)
  have hpow14 : 1 ≤ M2 ^ 4 := Nat.one_le_pow 4 M2 (by omega)
  have hpow26 : M2 ^ 2 ≤ M2 ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow35 : M2 ^ 3 ≤ M2 ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow45 : M2 ^ 4 ≤ M2 ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow46 : M2 ^ 4 ≤ M2 ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow25 : M2 ^ 2 ≤ M2 ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow15 : M2 ≤ M2 ^ 5 := Nat.le_self_pow (by decide) M2
  have hpow14' : M2 ≤ M2 ^ 4 := Nat.le_self_pow (by decide) M2
  have hPw : Pmax * (2 * w + 2) + 2 ≤ 80 * M2 ^ 3 := by
    have h1 : Pmax * (2 * w + 2) ≤ (20 * M2 ^ 2) * (2 * M2) :=
      Nat.mul_le_mul hPbound_le (by omega)
    have h2 : (20 * M2 ^ 2) * (2 * M2) = 40 * M2 ^ 3 := by ring
    omega
  have hS1 : Bsum * (Pmax * (2 * w + 2) + 1) ≤ 300 * M2 ^ 4 := by
    have h1 := Nat.mul_le_mul hBsum_le (show Pmax * (2 * w + 2) + 1 ≤ 80 * M2 ^ 3 by omega)
    have h2 : (3 * M2) * (80 * M2 ^ 3) = 240 * M2 ^ 4 := by ring
    omega
  have hSrank_le : 21 * (Bsum + 1) ^ 2 + 1 +
      (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum) ≤ 1000 * M2 ^ 5 := by
    have h1 : (Bsum + 1) ^ 2 ≤ (4 * M2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1' : (4 * M2) ^ 2 = 16 * M2 ^ 2 := by ring
    have h2 : 21 * (Bsum + 1) ^ 2 + 1 ≤ 400 * M2 ^ 2 := by
      have : 21 * (Bsum + 1) ^ 2 ≤ 21 * (16 * M2 ^ 2) := Nat.mul_le_mul_left 21 (h1' ▸ h1)
      have : 1 ≤ M2 ^ 2 := Nat.one_le_pow 2 M2 (by omega)
      omega
    have h3 : (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum) ≤
        M2 * (500 * M2 ^ 4) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : M2 * (500 * M2 ^ 4) = 500 * M2 ^ 5 := by ring
    omega
  have hSleaf_le : W * (m * (2 * crrRankWidth m + 2) + 1) +
      (21 * (Bsum + 1) ^ 2 + 1 +
        (m + 1) * (Bsum * (Pmax * (2 * w + 2) + 1) + 41 * Bsum)) +
      W * (Pmax * (2 * w + 2) + 1) ≤ 2000 * M2 ^ 5 := by
    have ha : W * (m * (2 * crrRankWidth m + 2) + 1) ≤ 10 * M2 ^ 3 := by
      have hm1 : m * (2 * crrRankWidth m + 2) ≤ M2 * (4 * M2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hm2 : M2 * (4 * M2) = 4 * M2 ^ 2 := by ring
      have h12 : 1 ≤ M2 ^ 2 := Nat.one_le_pow 2 M2 (by omega)
      have h1 := Nat.mul_le_mul (show W ≤ M2 by omega)
        (show m * (2 * crrRankWidth m + 2) + 1 ≤ 5 * M2 ^ 2 by omega)
      have h2 : M2 * (5 * M2 ^ 2) = 5 * M2 ^ 3 := by ring
      omega
    have hb : W * (Pmax * (2 * w + 2) + 1) ≤ 100 * M2 ^ 4 := by
      have h1 := Nat.mul_le_mul (show W ≤ M2 by omega)
        (show Pmax * (2 * w + 2) + 1 ≤ 80 * M2 ^ 3 by omega)
      have h2 : M2 * (80 * M2 ^ 3) = 80 * M2 ^ 4 := by ring
      omega
    omega
  have hScrr_le : (crrToBinaryCircuit (fun i : Fin m => oddPrime i) w W).size ≤ 3000 * M2 ^ 6 := by
    have h1a : (W + 1) ^ 2 ≤ M2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1b : 1 ≤ M2 ^ 2 := Nat.one_le_pow 2 M2 (by omega)
    have h1 : 21 * (W + 1) ^ 2 + 1 ≤ 30 * M2 ^ 2 := by omega
    have h2 : (m + 1) * (2000 * M2 ^ 5 + 41 * W) ≤ M2 * (2100 * M2 ^ 5) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : M2 * (2100 * M2 ^ 5) = 2100 * M2 ^ 6 := by ring
    have h4 := Nat.mul_le_mul_left (m + 1) (Nat.add_le_add_right hSleaf_le (41 * W))
    omega
  have hSval_le : (crrValidCircuit m).size ≤ 100 * M2 ^ 4 := by
    have h1 := Nat.mul_le_mul (show m ≤ M2 by omega) hPw
    have h2 : M2 * (80 * M2 ^ 3) = 80 * M2 ^ 4 := by ring
    omega
  have hSsel_le : (bitSelectCircuit W kW).size ≤ 10 * M2 ^ 2 := by
    have h1 : W * (2 * kW + 3) ≤ M2 * (5 * M2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : M2 * (5 * M2) = 5 * M2 ^ 2 := by ring
    have h3 : 1 ≤ M2 ^ 2 := Nat.one_le_pow 2 M2 (by omega)
    omega
  change (crrBitSliceCircuit m).size ≤ 10 ^ 6 * M2 ^ 6
  omega

/-- **CRR-to-Binary in `NC¹`**:
Conversion from Chinese remainder representation to binary lies in `Cslib.Circuits.Boolean.NC 1`. -/
theorem crrBitLanguage_mem_NC1 : crrBitLanguage ∈ NC 1 := by
  refine ⟨1000, fun n => 10 ^ 6 * (n + 2) ^ 6, by fun_prop, fun n => ?_⟩
  by_cases hslice : ∃ m, 0 < m ∧ n = crrSliceLen m
  · obtain ⟨m, hm, rfl⟩ := hslice
    refine ⟨crrBitSliceCircuit m, computes_crrBitSliceCircuit hm, ?_,
      size_crrBitSliceCircuit_le hm⟩
    simpa only [pow_one] using depth_crrBitSliceCircuit_le hm
  · refine ⟨Circuit.oneGate (Op.const false) Fin.elim0, fun bs => ?_, ?_, ?_⟩
    · funext o
      rw [Subsingleton.elim o 0]
      simp only [Circuit.eval_oneGate, interpretation, single_apply, Language.slice]
      apply Eq.symm
      rw [decide_eq_false_iff_not]
      rintro ⟨m, hm, heq, -⟩
      exact hslice ⟨m, hm, by simpa using heq⟩
    · simp only [Circuit.depth_oneGate, pow_one]; omega
    · simp only [Circuit.size_oneGate]
      have : 0 < 10 ^ 6 * (n + 2) ^ 6 := by positivity
      omega

end CslibFrontier.CRR
