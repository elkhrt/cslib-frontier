module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.Reduction

import CslibFrontier.Computability.Circuit.Boolean.FirstOrder
import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.FirstOrder.Encoding.Layout
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Bit-Encoded First-Order Queries in Non-Uniform `AC⁰`

For any finite relational vocabulary `v : Cslib.Logic.Vocabulary L` and any first-order definable
class `K` of finite relational `L`-structures (`Cslib.Logic.FO.Definable K`), this module proves
that the binary encoded query language `Cslib.Logic.encStructure '' v.queryLanguage K` belongs to
non-uniform constant-depth polynomial-size Boolean circuits (`Cslib.Circuits.Boolean.AC0`).

For each input bit-length `N`:
- If `N` does not equal the exact framed encoding length of any cardinality `n`, the constant-false
  formula decides slice `N`.
- If `N` equals the unique framed encoding length of cardinality `n`, a depth-2 formula checks all
  fixed framing bits in parallel with the constant-depth unbounded fan-in model-checking formula
  from `Cslib.Circuits.Boolean.ModelChecking.toUnbounded` renamed onto the payload bit positions.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.FirstOrder.encodedBitLanguage`: the binary language
  of framed encodings of finite relational structures belonging to a class `K`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.FirstOrder.foDefinable_mem_AC0`: every first-order
  definable class of finite relational structures has binary encoded language in
  `Cslib.Circuits.Boolean.AC0`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language CategoryTheory

/-- The binary language of framed encodings of finite structures belonging to a class `K` under a
finite relational vocabulary `v`. -/
@[expose]
def encodedBitLanguage {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    (v : Cslib.Logic.Vocabulary L) (K : Set (Bundled.{0} L.Structure)) : _root_.Language Bool :=
  Cslib.Logic.encStructure '' v.queryLanguage K

section Proof

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic Cslib.Logic.FO
open Turing.MultiTapeTM

variable {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)

private def wellFormedLen (n : ℕ) : ℕ :=
  2 * n + 1 + ∑ i : Fin v.count, (2 * n ^ v.arity i + 1)

private def tblStart (n k : ℕ) : ℕ :=
  2 * n + 1 + ∑ i : Fin v.count, if i.val < k then 2 * n ^ v.arity i + 1 else 0

private theorem wellFormedLen_strictMono : StrictMono (wellFormedLen v) := by
  intro n₁ n₂ hlt
  have h2 : (∑ i : Fin v.count, (2 * n₁ ^ v.arity i + 1)) ≤
      ∑ i : Fin v.count, (2 * n₂ ^ v.arity i + 1) :=
    Finset.sum_le_sum fun i _ => by
      have hp := Nat.pow_le_pow_left hlt.le (v.arity i)
      omega
  dsimp only [wellFormedLen]
  omega

private theorem le_wellFormedLen (n : ℕ) : n ≤ wellFormedLen v n := by
  dsimp only [wellFormedLen]
  omega

private theorem tblStart_zero (n : ℕ) : tblStart v n 0 = 2 * n + 1 := by
  simp [tblStart]

private theorem tblStart_succ (n : ℕ) {k : ℕ} (hk : k < v.count) :
    tblStart v n (k + 1) = tblStart v n k + (2 * n ^ v.arity ⟨k, hk⟩ + 1) := by
  simp only [tblStart]
  let kFin : Fin v.count := ⟨k, hk⟩
  have hsum :
      (∑ i : Fin v.count, if i.val < k + 1 then 2 * n ^ v.arity i + 1 else 0) =
      (∑ i : Fin v.count, if i.val < k then 2 * n ^ v.arity i + 1 else 0) +
        (2 * n ^ v.arity kFin + 1) := by
    have hsplit : ∀ i : Fin v.count,
        (if i.val < k + 1 then 2 * n ^ v.arity i + 1 else 0) =
        (if i.val < k then 2 * n ^ v.arity i + 1 else 0) +
          (if kFin = i then 2 * n ^ v.arity i + 1 else 0) := by
      intro i
      by_cases hik : i.val < k
      · have hne : kFin ≠ i := fun h => by
          have : k = i.val := congrArg Fin.val h
          omega
        simp [hik, show i.val < k + 1 by omega, hne]
      · by_cases heq : kFin = i
        · subst heq
          simp [kFin]
        · have hneVal : k ≠ i.val := fun h => heq (Fin.ext h)
          have hnot : ¬ i.val < k + 1 := by omega
          simp [hik, heq, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  dsimp only [kFin] at hsum
  rw [hsum]
  omega

private theorem tblStart_count (n : ℕ) : tblStart v n v.count = wellFormedLen v n := by
  simp only [tblStart, wellFormedLen]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

private theorem tblStart_mono (n : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tblStart v n k₁ ≤ tblStart v n k₂ := by
  simp only [tblStart]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  split_ifs <;> omega

private theorem tableStart_eq_tblStart {a : EncodedStructure} (ha : v.WellFormed a)
    {k : ℕ} (hk : k ≤ v.count) : tableStart a k = tblStart v a.1 k := by
  induction k with
  | zero => simp [tableStart, tblStart_zero]
  | succ k ih =>
    have hk' : k < v.count := by omega
    have hka : k < a.2.length := by rw [ha.1]; exact hk'
    rw [tableStart_succ hka, ih (by omega), tblStart_succ v a.1 hk']
    have hlen : a.2[k].length = a.1 ^ v.arity ⟨k, hk'⟩ := by
      have h2 := ha.2 ⟨k, hk'⟩
      rwa [List.getD_eq_getElem _ _ hka] at h2
    rw [hlen]
    omega

private theorem length_encStructure_eq_wellFormedLen {a : EncodedStructure} (ha : v.WellFormed a) :
    (encStructure a).length = wellFormedLen v a.1 := by
  rw [length_encStructure, ha.1, tableStart_eq_tblStart v ha le_rfl, tblStart_count]

private theorem payloadPos_lt (n : ℕ) (i : Fin v.count) (j : ℕ) (hj : j < n ^ v.arity i) :
    tblStart v n i.1 + 2 * j + 1 < wellFormedLen v n := by
  have h1 : tblStart v n (i.1 + 1) ≤ tblStart v n v.count :=
    tblStart_mono v n (Nat.succ_le_of_lt i.isLt)
  rw [tblStart_succ v n i.isLt, tblStart_count] at h1
  simp only [Fin.eta] at h1
  omega

private def decodeBits {n N : ℕ} (hN : wellFormedLen v n = N) (x : Fin N → Bool) :
    EncodedStructure :=
  (n, List.ofFn fun i : Fin v.count =>
    List.ofFn fun j : Fin (n ^ v.arity i) =>
      x ⟨tblStart v n i.1 + 2 * j.1 + 1, hN ▸ payloadPos_lt v n i j.1 j.isLt⟩)

private theorem wellFormed_decodeBits {n N : ℕ} (hN : wellFormedLen v n = N) (x : Fin N → Bool) :
    v.WellFormed (decodeBits v hN x) := by
  refine ⟨by simp [decodeBits], fun i => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [decodeBits])]
  simp [decodeBits]

private theorem getElem_encStructure_decodeBits_payload {n N : ℕ} (hN : wellFormedLen v n = N)
    (x : Fin N → Bool) (i : Fin v.count) (j : Fin (n ^ v.arity i)) :
    (encStructure (decodeBits v hN x))[tblStart v n i.1 + 2 * j.1 + 1]? =
      some (x ⟨tblStart v n i.1 + 2 * j.1 + 1, hN ▸ payloadPos_lt v n i j.1 j.isLt⟩) := by
  have hwf := wellFormed_decodeBits v hN x
  have hi : i.1 < (decodeBits v hN x).2.length := by rw [hwf.1]; exact i.isLt
  have hj : j.1 < (decodeBits v hN x).2[i.1].length := by
    have h2 : ((decodeBits v hN x).2.getD i.1 []).length = n ^ v.arity i := hwf.2 i
    rw [List.getD_eq_getElem _ _ hi] at h2
    rw [h2]
    exact j.isLt
  have hts : tableStart (decodeBits v hN x) i.1 = tblStart v n i.1 :=
    tableStart_eq_tblStart v hwf i.isLt.le
  have h1 := getElem?_encStructure_tableStart_two_mul_add_one hi hj
  rw [hts] at h1
  rw [h1]
  simp [decodeBits]

private noncomputable def frameExpect (n p : ℕ) : Option Bool :=
  if p < 2 * n + 1 then
    some (decide (p < 2 * n))
  else if h : ∃ i : Fin v.count, tblStart v n i.1 ≤ p ∧ p < tblStart v n (i.1 + 1) then
    let i := h.choose
    let q := p - tblStart v n i.1
    if q = 2 * n ^ v.arity i then some false
    else if q % 2 = 0 then some true
    else none
  else none

private theorem exists_table_interval {n N : ℕ} (hN : wellFormedLen v n = N) {p : ℕ}
    (hlo : 2 * n + 1 ≤ p) (hhi : p < N) :
    ∃ i : Fin v.count, tblStart v n i.1 ≤ p ∧ p < tblStart v n (i.1 + 1) := by
  have htop : p < tblStart v n v.count := by rw [tblStart_count, hN]; exact hhi
  have haux : ∀ k ≤ v.count, tblStart v n 0 ≤ p → p < tblStart v n k →
      ∃ i : Fin v.count, tblStart v n i.1 ≤ p ∧ p < tblStart v n (i.1 + 1) := by
    intro k
    induction k with
    | zero => intro _ h1 h2; omega
    | succ k ih =>
      intro hk h1 h2
      by_cases hlt : p < tblStart v n k
      · exact ih (by omega) h1 hlt
      · exact ⟨⟨k, by omega⟩, not_lt.mp hlt, h2⟩
  exact haux v.count le_rfl (by rwa [tblStart_zero]) htop

private theorem encStructure_decodeBits_eq_iff {n N : ℕ} (hN : wellFormedLen v n = N)
    (x : Fin N → Bool) :
    encStructure (decodeBits v hN x) = List.ofFn x ↔
      ∀ p : Fin N, match frameExpect v n p.1 with | some b => x p = b | none => True := by
  have hwf := wellFormed_decodeBits v hN x
  have hlen : (encStructure (decodeBits v hN x)).length = N := by
    rw [length_encStructure_eq_wellFormedLen v hwf, decodeBits, hN]
  have hbit : ∀ p : Fin N,
      (encStructure (decodeBits v hN x))[p.1]? =
        some (match frameExpect v n p.1 with | some b => b | none => x p) := by
    intro p
    unfold frameExpect
    by_cases h1 : p.1 < 2 * n + 1
    · simp only [h1, ↓reduceIte]
      by_cases hlt : p.1 < 2 * n
      · simp only [hlt, decide_true]
        have heq := getElem_frame (List.replicate n true) p.1
          (by simp only [length_frame, List.length_replicate]; exact h1)
        have hpref : (encStructure (decodeBits v hN x))[p.1]? =
            (frame (List.replicate n true))[p.1]? := by
          rw [encStructure_eq, List.getElem?_append_left
            (by simp only [length_frame, List.length_replicate, decodeBits]; exact h1)]
          rfl
        rw [hpref, List.getElem?_eq_getElem
          (by simp only [length_frame, List.length_replicate]; exact h1), heq]
        simp only [List.length_replicate, hlt, dite_true, List.getElem_replicate, ite_self]
      · have hp : p.1 = 2 * n := by omega
        have hdec : decide (p.1 < 2 * n) = false := decide_eq_false hlt
        rw [hdec, hp]
        exact getElem?_encStructure_two_mul_card (decodeBits v hN x)
    · have h2 : ∃ i : Fin v.count, tblStart v n i.1 ≤ p.1 ∧ p.1 < tblStart v n (i.1 + 1) :=
        exists_table_interval v hN (by omega) p.isLt
      simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
      set i := h2.choose
      have hi_lo : tblStart v n i.1 ≤ p.1 := h2.choose_spec.1
      have hi_hi : p.1 < tblStart v n (i.1 + 1) := h2.choose_spec.2
      rw [tblStart_succ v n i.isLt] at hi_hi
      simp only [Fin.eta] at hi_hi
      have hi_len : i.1 < (decodeBits v hN x).2.length := by rw [hwf.1]; exact i.isLt
      have hts : tableStart (decodeBits v hN x) i.1 = tblStart v n i.1 :=
        tableStart_eq_tblStart v hwf i.isLt.le
      have htab : (decodeBits v hN x).2[i.1].length = n ^ v.arity i := by
        have h : ((decodeBits v hN x).2.getD i.1 []).length = n ^ v.arity i := hwf.2 i
        rwa [List.getD_eq_getElem _ _ hi_len] at h
      by_cases h3 : p.1 - tblStart v n i.1 = 2 * n ^ v.arity i
      · simp only [h3, ↓reduceIte]
        have hp : p.1 = tableStart (decodeBits v hN x) i.1 +
            2 * (decodeBits v hN x).2[i.1].length := by
          rw [hts, htab]; omega
        rw [hp]
        exact getElem?_encStructure_tableStart_two_mul_length hi_len
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (p.1 - tblStart v n i.1) % 2 = 0
        · simp only [h4, ↓reduceIte]
          let j := (p.1 - tblStart v n i.1) / 2
          have hj : j < (decodeBits v hN x).2[i.1].length := by rw [htab]; omega
          have hp : p.1 = tableStart (decodeBits v hN x) i.1 + 2 * j := by rw [hts]; omega
          rw [hp]
          exact getElem?_encStructure_tableStart_two_mul hi_len hj
        · simp only [h4, ↓reduceIte]
          let j := (p.1 - tblStart v n i.1) / 2
          have hj : j < n ^ v.arity i := by omega
          have hp : p.1 = tblStart v n i.1 + 2 * j + 1 := by omega
          have hpFin :
              (⟨tblStart v n i.1 + 2 * j + 1, hN ▸ payloadPos_lt v n i j hj⟩ : Fin N) = p :=
            Fin.ext hp.symm
          rw [hp, getElem_encStructure_decodeBits_payload v hN x i ⟨j, hj⟩, hpFin]
  constructor
  · intro heq p
    have h1 := congrArg (fun l => l[p.1]?) heq
    rw [hbit p, List.getElem?_ofFn] at h1
    simp only [p.isLt, dite_true, Option.some.injEq] at h1
    cases hf : frameExpect v n p.1 with
    | none => trivial
    | some b =>
      rw [hf] at h1
      exact h1.symm
  · intro hall
    refine List.ext_getElem? fun m => ?_
    by_cases hm : m < N
    · rw [hbit ⟨m, hm⟩, List.getElem?_ofFn]
      simp only [hm, dite_true, Option.some.injEq]
      have hp := hall ⟨m, hm⟩
      cases hf : frameExpect v n m with
      | none => rfl
      | some b =>
        rw [hf] at hp
        exact hp.symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem exists_wellFormed_encode_iff {n N : ℕ} (hN : wellFormedLen v n = N)
    (x : Fin N → Bool) :
    (∃ a : EncodedStructure, v.WellFormed a ∧ encStructure a = List.ofFn x) ↔
      encStructure (decodeBits v hN x) = List.ofFn x := by
  constructor
  · rintro ⟨a, hwf, ha⟩
    have hlen : wellFormedLen v a.1 = wellFormedLen v n := by
      rw [← length_encStructure_eq_wellFormedLen v hwf, ha, List.length_ofFn, hN]
    have ha1 : a.1 = n := (wellFormedLen_strictMono v).injective hlen
    have haEq : a = decodeBits v hN x := by
      refine Prod.ext ha1 (List.ext_getElem (by rw [hwf.1]; simp [decodeBits]) fun i hi₁ hi₂ => ?_)
      have hi : i < v.count := by rwa [hwf.1] at hi₁
      have htab : a.2[i].length = n ^ v.arity ⟨i, hi⟩ := by
        have h := hwf.2 ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ hi₁, ha1] at h
        exact h
      refine List.ext_getElem (by simp [decodeBits, htab]) fun j hj₁ hj₂ => ?_
      have hj : j < n ^ v.arity ⟨i, hi⟩ := by rwa [htab] at hj₁
      have hpos := getElem?_encStructure_tableStart_two_mul_add_one hi₁ hj₁
      rw [tableStart_eq_tblStart v hwf hi.le, ha1, ha, List.getElem?_ofFn] at hpos
      have hlt : tblStart v n i + 2 * j + 1 < N := hN ▸ payloadPos_lt v n ⟨i, hi⟩ j hj
      simp only [hlt, dite_true, Option.some.injEq] at hpos
      simp [decodeBits, hpos]
    rwa [← haEq]
  · intro heq
    exact ⟨decodeBits v hN x, wellFormed_decodeBits v hN x, heq⟩

/-- Every first-order definable class `K` of finite relational structures has binary encoded query
language `encStructure '' v.queryLanguage K` in non-uniform `AC⁰`. -/
theorem foDefinable_mem_AC0 [L.IsRelational] {K : Set (Bundled.{0} L.Structure)}
    (hK : Cslib.Logic.FO.Definable K) :
    encodedBitLanguage v K ∈ AC0 := by
  classical
  rcases hK with ⟨φ, hφ⟩
  have hFinRel : Finite (Σ r, L.Relations r) := Finite.of_equiv (Fin v.count) v.symbol
  have : Fintype (Σ r, L.Relations r) := Fintype.ofFinite _
  let d₀ : ℕ := max 2 (ModelChecking.foDepth φ) + 1
  let s₀ : ℕ → ℕ := fun N =>
    (N + 1) + ModelChecking.foSize φ * (N + 2) ^ ModelChecking.foSize φ + 1
  have hs₀ : Cslib.PolynomiallyBounded s₀ := by
    dsimp only [s₀]
    fun_prop
  rw [AC0, ConstDepth.mem_iff]
  refine ⟨d₀, s₀, hs₀, fun N => ?_⟩
  by_cases hEx : ∃ n : ℕ, wellFormedLen v n = N
  · rcases hEx with ⟨n, hN⟩
    have hnN : n ≤ N := hN ▸ le_wellFormedLen v n
    let frameLeaf (p : Fin N) : Formula Unbounded.signature N :=
      match frameExpect v n p.1 with
      | some true => .input p
      | some false => .gate .not ![.input p]
      | none => ModelChecking.constUnbounded true
    let frameF : Formula Unbounded.signature N := .gate (.and N) frameLeaf
    have hframe_eval : ∀ x : Fin N → Bool,
        frameF.eval Unbounded.interpretation x = true ↔
          encStructure (decodeBits v hN x) = List.ofFn x := by
      intro x
      rw [encStructure_decodeBits_eq_iff v hN x]
      simp only [frameF, Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff]
      refine forall_congr' fun p => ?_
      dsimp only [frameLeaf]
      cases frameExpect v n p.1 with
      | none => simp
      | some b => cases b <;> simp
    have hframe_depth : frameF.depth ≤ 2 := by
      refine Nat.succ_le_succ (Finset.sup_le fun p _ => ?_)
      dsimp only [frameLeaf]
      cases frameExpect v n p.1 with
      | none => simp
      | some b =>
        cases b
        · simp
        · simp
    have hframe_size : frameF.size ≤ N + 1 := by
      rw [Formula.size_gate]
      refine Nat.add_le_add_right ?_ 1
      calc ∑ p : Fin N, (frameLeaf p).size
          ≤ ∑ _p : Fin N, 1 := Finset.sum_le_sum fun p _ => by
            dsimp only [frameLeaf]
            cases frameExpect v n p.1 with
            | none => simp
            | some b =>
              cases b
              · simp [Formula.size_gate]
              · simp
        _ = N := by simp
    let eAtom : Atom L n ≃ Fin (Fintype.card (Atom L n)) := Fintype.equivFin (Atom L n)
    let atomPos (at₀ : Atom L n) : Fin N :=
      let i := v.symbol.symm at₀.1
      have htupl : tupleIndex at₀.2 < n ^ v.arity i := by
        simpa [Vocabulary.arity, i] using tupleIndex_lt at₀.2
      ⟨tblStart v n i.1 + 2 * tupleIndex at₀.2 + 1, hN ▸ payloadPos_lt v n i _ htupl⟩
    let foF : Formula Unbounded.signature N :=
      (ModelChecking.toUnbounded eAtom φ Fin.elim0).rename (fun j => atomPos (eAtom.symm j))
    have hfo_eval : ∀ x : Fin N → Bool,
        foF.eval Unbounded.interpretation x = true ↔ v.decoded (decodeBits v hN x) ⊨ φ := by
      intro x
      let _ : L.Structure (Fin n) := v.decode (decodeBits v hN x)
      dsimp only [foF]
      rw [Formula.eval_rename]
      have hEqAtoms : (x ∘ fun j => atomPos (eAtom.symm j)) =
          atomsOf (L := L) (M := Fin n) (Equiv.refl (Fin n)) ∘ eAtom.symm := by
        funext j
        let at₀ := eAtom.symm j
        simp only [Function.comp_apply, atomsOf, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
        rw [Bool.eq_iff_iff]
        refine Iff.trans ?_ (@decide_eq_true_iff _ _).symm
        change x (atomPos at₀) = true ↔
          (v.table (decodeBits v hN x) at₀.1).getD (tupleIndex at₀.2) false = true
        let i := v.symbol.symm at₀.1
        have htupl : tupleIndex at₀.2 < n ^ v.arity i := by
          simpa [Vocabulary.arity, i] using tupleIndex_lt at₀.2
        have htab : v.table (decodeBits v hN x) at₀.1 =
            List.ofFn (fun k : Fin (n ^ v.arity i) =>
              x ⟨tblStart v n i.1 + 2 * k.1 + 1, hN ▸ payloadPos_lt v n i k.1 k.isLt⟩) := by
          rw [Vocabulary.table, decodeBits]
          rw [List.getD_eq_getElem _ _ (by simp [Vocabulary.index])]
          simp only [List.getElem_ofFn, Vocabulary.index]
          rfl
        rw [htab, List.getD_eq_getElem _ _ (by simpa using htupl)]
        simp [atomPos, i]
      rw [hEqAtoms]
      exact ModelChecking.eval_toUnbounded_atomsOf eAtom (Equiv.refl (Fin n)) φ
    have hfo_depth : foF.depth ≤ ModelChecking.foDepth φ := by
      have h1 := Formula.depth_bind_le (c := 0)
        (s := fun j => Formula.input (atomPos (eAtom.symm j)))
        (fun _ => le_rfl) (ModelChecking.toUnbounded eAtom φ Fin.elim0)
      simpa only [foF, Formula.rename, Nat.add_zero] using
        h1.trans (ModelChecking.depth_toUnbounded_le eAtom φ Fin.elim0)
    have hfo_size : foF.size ≤ ModelChecking.foSize φ * (N + 2) ^ ModelChecking.foSize φ := by
      have h1 := Formula.size_bind_le (c := 0)
        (s := fun j => Formula.input (atomPos (eAtom.symm j)))
        (fun _ => le_rfl) (ModelChecking.toUnbounded eAtom φ Fin.elim0)
      have h2 : (ModelChecking.toUnbounded eAtom φ Fin.elim0).size ≤
          ModelChecking.foSize φ * (n + 2) ^ ModelChecking.foSize φ :=
        ModelChecking.size_toUnbounded_le eAtom φ Fin.elim0
      have h3 : (n + 2) ^ ModelChecking.foSize φ ≤ (N + 2) ^ ModelChecking.foSize φ :=
        Nat.pow_le_pow_left (by omega) _
      calc foF.size ≤ (ModelChecking.toUnbounded eAtom φ Fin.elim0).size := by
            simpa only [foF, Formula.rename, Nat.mul_zero, Nat.add_zero] using h1
        _ ≤ ModelChecking.foSize φ * (n + 2) ^ ModelChecking.foSize φ := h2
        _ ≤ ModelChecking.foSize φ * (N + 2) ^ ModelChecking.foSize φ :=
            Nat.mul_le_mul_left _ h3
    let totalF : Formula Unbounded.signature N := .gate (.and 2) ![frameF, foF]
    have hcomp : totalF.Computes Unbounded.interpretation ((encodedBitLanguage v K).slice N) := by
      intro x
      have : Finite (v.decoded (decodeBits v hN x)) := inferInstanceAs (Finite (Fin n))
      rw [Bool.eq_iff_iff, _root_.Language.slice_eq_true_iff]
      simp only [totalF, Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hframe_eval, hfo_eval]
      constructor
      · rintro ⟨hEnc, hSat⟩
        refine ⟨decodeBits v hN x, ⟨wellFormed_decodeBits v hN x, ?_⟩, hEnc⟩
        exact (hφ (v.decoded (decodeBits v hN x))).mpr hSat
      · rintro ⟨a, ⟨hwf, haK⟩, hEnc⟩
        have hdec : encStructure (decodeBits v hN x) = List.ofFn x :=
          (exists_wellFormed_encode_iff v hN x).mp ⟨a, hwf, hEnc⟩
        have haEq : a = decodeBits v hN x := encStructure.injective (hEnc.trans hdec.symm)
        refine ⟨hdec, (hφ (v.decoded (decodeBits v hN x))).mp ?_⟩
        rwa [← haEq]
    refine ⟨totalF.toCircuit, hcomp.toCircuit, ?_, ?_⟩
    · refine (Formula.depth_toCircuit_le totalF).trans ?_
      rw [Formula.depth_gate]
      have hsup : (Finset.univ.sup fun j : Fin 2 => (![frameF, foF] j).depth) ≤
          max 2 (ModelChecking.foDepth φ) := by
        refine Finset.sup_le fun j _ => ?_
        fin_cases j
        · exact hframe_depth.trans (le_max_left _ _)
        · exact hfo_depth.trans (le_max_right _ _)
      exact Nat.add_le_add_right hsup 1
    · rw [Formula.size_toCircuit, Formula.size_gate, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, s₀]
      omega
  · let cF : Formula Unbounded.signature N := ModelChecking.constUnbounded false
    have hcF : cF.Computes Unbounded.interpretation ((encodedBitLanguage v K).slice N) := by
      intro x
      change false = (encodedBitLanguage v K).slice N x
      symm
      rw [Bool.eq_false_iff]
      intro hmem
      rw [_root_.Language.slice_eq_true_iff] at hmem
      rcases hmem with ⟨a, ⟨hwf, _⟩, ha⟩
      refine hEx ⟨a.1, ?_⟩
      rw [← length_encStructure_eq_wellFormedLen v hwf, ha, List.length_ofFn]
    refine ⟨cF.toCircuit, hcF.toCircuit,
      (Formula.depth_toCircuit_le cF).trans (by simp [cF, d₀]), ?_⟩
    rw [Formula.size_toCircuit]
    simp only [cF, ModelChecking.size_constUnbounded, s₀]
    omega

end Proof

end CslibFrontier.Computability.Circuit.Boolean.FirstOrder
