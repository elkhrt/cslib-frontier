module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Boolean.ModMajority
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Output Function Circuit Complexity Classes (`FACⁱ`, `FACC[2]`, `FTCⁱ`, `FNCⁱ`)

This module develops multi-output function circuit complexity classes on natural-number tuples
directly over `Cslib.Circuits.Circuit` and `Cslib.Circuits.Boolean`.

A `p`-ary function `f : (Fin p → ℕ) → ℕ` belongs to `FuncDepthClass I D p` if its output
bit-length grows polynomially in the input bit-length `n` and, for every `n`, a multi-output
circuit over basis `I` of polynomially bounded size, polynomially bounded fan-in, and depth
`O(D n)` computes the binary encoding of `f x` on all `p`-tuples of `n`-bit inputs. Specializing
to polylogarithmic depth envelopes `D n = (⌊log₂ n⌋ + 1) ^ i` yields the nonuniform function
hierarchies `FAC i`, `FACC2`, `FTC i`, and `FNC i`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.encodeNat`, `decodeNat`, `encodeTuple`:
  least-significant-bit-first binary encodings for natural numbers and tuples.
* `CslibFrontier.Computability.Circuit.Boolean.FuncDepthClass`, `FuncPolylogClass`:
  multi-output circuit function classes parameterized by gate basis and depth envelope.
* `CslibFrontier.Computability.Circuit.Boolean.FAC`, `FACC2`, `FTC`, `FNC`:
  the unbounded fan-in, parity-gate, majority-gate, and De Morgan function circuit classes.

## Main results

* `FAC0_subset_FACC2`, `FACC2_subset_FTC0`, `FTC_subset_FNC_succ`, `FNC_subset_FAC`:
  the complete inclusion chain `FAC⁰ ⊆ FACC[2] ⊆ FTC⁰ ⊆ FNC¹ ⊆ FAC¹`.
* `FAC0_ssubset_FACC2`, `FACC2_ssubset_FTC0`:
  strict separations `FAC⁰ ⊊ FACC[2] ⊊ FTC⁰` lifted from the Håstad parity lower bound and
  the Razborov–Smolensky majority lower bound.
* `FuncPolylogClass.comp`, `FAC.comp`, `FACC2.comp`, `FTC.comp`, `FNC.comp`:
  uniform closure under multivariate function composition for every basis containing a
  constant-`false` circuit.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Binary Encodings for Natural Numbers and Tuples -/

/-- Least-significant-bit-first `w`-bit encoding of a natural number `x`. -/
@[expose] def encodeNat (w x : ℕ) : BitString w :=
  fun i => x.testBit i.val

/-- Unsigned natural number decoded from a `w`-bit string via `BitString.equivFin`. -/
@[expose] def decodeNat {w : ℕ} (v : BitString w) : ℕ :=
  (BitString.equivFin w v : ℕ)

/-- Wire index for bit `b` of argument `j` in a `p`-tuple of `n`-bit numbers. -/
@[expose] def tupleIdx {p n : ℕ} (j : Fin p) (b : Fin n) : Fin (p * n) :=
  finProdFinEquiv (j, b)

/-- Bitstring encoding of a `p`-tuple `x : Fin p → ℕ` at width `n`. -/
@[expose] def encodeTuple (p n : ℕ) (x : Fin p → ℕ) : BitString (p * n) :=
  fun k => (x (finProdFinEquiv.symm k).1).testBit (finProdFinEquiv.symm k).2.val

@[simp] theorem encodeTuple_tupleIdx {p n : ℕ} (x : Fin p → ℕ) (j : Fin p) (b : Fin n) :
    encodeTuple p n x (tupleIdx j b) = (x j).testBit b.val := by
  simp [encodeTuple, tupleIdx]

theorem testBit_decodeNat {w : ℕ} (v : BitString w) (i : ℕ) :
    (decodeNat v).testBit i = if h : i < w then v ⟨i, h⟩ else false := by
  induction w generalizing i with
  | zero =>
    have h0 : decodeNat v = 0 := by
      have := (BitString.equivFin 0 v).isLt
      simp only [decodeNat]; omega
    simp [h0]
  | succ w ih =>
    have hval : decodeNat v =
        decodeNat (Fin.init v) + (v (Fin.last w)).toNat * 2 ^ w :=
      BitString.val_equivFin_succ v
    have hlt : decodeNat (Fin.init v) < 2 ^ w := (BitString.equivFin w (Fin.init v)).isLt
    rw [hval]
    by_cases hi : i < w
    · have hi1 : i < w + 1 := by omega
      simp only [hi1, ↓reduceDIte]
      have hdiv : (decodeNat (Fin.init v) + (v (Fin.last w)).toNat * 2 ^ w) / 2 ^ i =
          decodeNat (Fin.init v) / 2 ^ i + (v (Fin.last w)).toNat * 2 ^ (w - i) := by
        have hpow : 2 ^ w = 2 ^ (w - i) * 2 ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi.le]
        rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ (v (Fin.last w)).toNat * 2 ^ (w - i) := by
        have hpos : w - i = (w - i - 1) + 1 := by omega
        rw [hpos, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, ih (Fin.init v) i]
      simp [hi, Fin.init]
    · by_cases heq : i = w
      · subst heq
        simp only [Nat.lt_succ_self, ↓reduceDIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
          Nat.div_eq_of_lt hlt, zero_add]
        have hfin : (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) = Fin.last i := rfl
        rw [hfin]
        cases v (Fin.last i) <;> decide
      · have hgt : ¬ i < w + 1 := by omega
        simp only [hgt, ↓reduceDIte]
        have htot : decodeNat (Fin.init v) + (v (Fin.last w)).toNat * 2 ^ w < 2 ^ i := by
          have hb : (v (Fin.last w)).toNat * 2 ^ w ≤ 2 ^ w := by
            cases v (Fin.last w) <;> simp
          have h1 : decodeNat (Fin.init v) + (v (Fin.last w)).toNat * 2 ^ w < 2 ^ (w + 1) := by
            rw [pow_succ]; omega
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_lt_two_pow htot

theorem encodeNat_decodeNat {w : ℕ} (v : BitString w) : encodeNat w (decodeNat v) = v := by
  funext i
  simp [encodeNat, testBit_decodeNat, i.isLt]

theorem decodeNat_encodeNat {w x : ℕ} (hx : x < 2 ^ w) : decodeNat (encodeNat w x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_decodeNat]
  by_cases hi : i < w
  · simp [hi, encodeNat]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow
      (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem decodeNat_lt {w : ℕ} (v : BitString w) : decodeNat v < 2 ^ w :=
  (BitString.equivFin w v).isLt

/-! ### Function Circuit Complexity Classes -/

/-- The class `FuncDepthClass I D p` of `p`-ary natural-number functions of polynomial bit-length
growth computed on all inputs `< 2 ^ n` by multi-output circuits over basis `I` of polynomially
bounded size, polynomially bounded fan-in, and depth `O(D n)`. -/
@[expose] def FuncDepthClass {σ : Signature} (I : Interpretation σ Bool) (D : ℕ → ℕ) (p : ℕ) :
    Set ((Fin p → ℕ) → ℕ) :=
  {f | ∃ (c : ℕ) (outLen s F : ℕ → ℕ),
    PolynomiallyBounded outLen ∧ PolynomiallyBounded s ∧ PolynomiallyBounded F ∧
    (∀ n (x : Fin p → ℕ), (∀ j, x j < 2 ^ n) → f x < 2 ^ outLen n) ∧
    ∀ n, ∃ C : Circuit σ (p * n) (outLen n),
      (∀ (x : Fin p → ℕ), (∀ j, x j < 2 ^ n) →
        C.eval I (encodeTuple p n x) = encodeNat (outLen n) (f x)) ∧
      C.depth ≤ c * D n ∧ C.size ≤ s n ∧ C.FanInAtMost (F n)}

/-- Polylogarithmic-depth function class `FuncPolylogClass I i p` (`depth ≤ c (⌊log₂ n⌋ + 1) ^ i`).
-/
@[expose] def FuncPolylogClass {σ : Signature} (I : Interpretation σ Bool) (i p : ℕ) :
    Set ((Fin p → ℕ) → ℕ) :=
  FuncDepthClass I (fun n => (Nat.log 2 n + 1) ^ i) p

/-- **FACⁱ**: unbounded fan-in Boolean circuits of polynomial size, polynomial fan-in, and depth
`O((log n) ^ i)`. -/
@[expose] def FAC (i p : ℕ) : Set ((Fin p → ℕ) → ℕ) :=
  FuncPolylogClass Unbounded.interpretation i p

/-- **FACC[2]**: constant-depth circuits with unbounded `AND`/`OR`/`NOT` and `MOD₂` gates of
polynomial size and fan-in. -/
@[expose] def FACC2 (p : ℕ) : Set ((Fin p → ℕ) → ℕ) :=
  FuncPolylogClass (Unbounded.extInterpretation (modGate 2)) 0 p

/-- **FTCⁱ**: circuits with unbounded `AND`/`OR`/`NOT` and majority gates of polynomial size,
polynomial fan-in, and depth `O((log n) ^ i)`. -/
@[expose] def FTC (i p : ℕ) : Set ((Fin p → ℕ) → ℕ) :=
  FuncPolylogClass (Unbounded.extInterpretation majority) i p

/-- **FNCⁱ**: fan-in-two De Morgan circuits of polynomial size and depth `O((log n) ^ i)`. -/
@[expose] def FNC (i p : ℕ) : Set ((Fin p → ℕ) → ℕ) :=
  FuncPolylogClass Boolean.interpretation i p

/-! ### Hierarchy Inclusions and Basis Embeddings -/

/-- A meaning-preserving map of bases embeds function classes. -/
theorem FuncDepthClass.mono {σ τ : Signature} {I : Interpretation σ Bool}
    {J : Interpretation τ Bool} (φ : σ.Hom τ) [φ.Preserves I J] {D : ℕ → ℕ} {p : ℕ} :
    FuncDepthClass I D p ⊆ FuncDepthClass J D p := by
  rintro f ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  refine ⟨c, outLen, s, F, hout, hs, hF, hbd, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, hCf⟩ := hC n
  refine ⟨C.mapOp φ, fun x hx => (Circuit.eval_mapOp C _).trans (hCe x hx),
    by simpa using hCd, by simpa using hCs, by simpa using hCf⟩

/-- A larger depth envelope yields a larger function class. -/
theorem FuncDepthClass.mono_depth {σ : Signature} {I : Interpretation σ Bool} {D D' : ℕ → ℕ}
    {p : ℕ} (h : ∀ n, D n ≤ D' n) : FuncDepthClass I D p ⊆ FuncDepthClass I D' p := by
  rintro f ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  refine ⟨c, outLen, s, F, hout, hs, hF, hbd, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, hCf⟩ := hC n
  exact ⟨C, hCe, hCd.trans (Nat.mul_le_mul_left c (h n)), hCs, hCf⟩

/-- `FuncPolylogClass` is monotone in the depth exponent. -/
theorem FuncPolylogClass.mono_exponent {σ : Signature} {I : Interpretation σ Bool} {i j p : ℕ}
    (hij : i ≤ j) : FuncPolylogClass I i p ⊆ FuncPolylogClass I j p :=
  FuncDepthClass.mono_depth fun _ => Nat.pow_le_pow_right (by omega) hij

theorem FNC_subset_FAC (i p : ℕ) : FNC i p ⊆ FAC i p :=
  FuncDepthClass.mono Unbounded.deMorganToUnbounded

theorem FAC0_subset_FACC2 (p : ℕ) : FAC 0 p ⊆ FACC2 p :=
  FuncDepthClass.mono Unbounded.toExt

theorem FAC_subset_FTC (i p : ℕ) : FAC i p ⊆ FTC i p :=
  FuncDepthClass.mono Unbounded.toExt

theorem FAC_mono {i j p : ℕ} (hij : i ≤ j) : FAC i p ⊆ FAC j p :=
  FuncPolylogClass.mono_exponent hij

theorem FTC_mono {i j p : ℕ} (hij : i ≤ j) : FTC i p ⊆ FTC j p :=
  FuncPolylogClass.mono_exponent hij

theorem FNC_mono {i j p : ℕ} (hij : i ≤ j) : FNC i p ⊆ FNC j p :=
  FuncPolylogClass.mono_exponent hij

private theorem Program.fanInAtMost_simulateProgram {σ τ : Signature} {n g r : ℕ}
    (p : Program σ n g) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ k : Fin g, (impl (p.lines k).op).FanInAtMost r) :
    (p.simulateProgram impl).FanInAtMost r := by
  induction p with
  | empty => trivial
  | gate q line ih =>
    have hq : ∀ k : Fin _, (impl (q.lines k).op).FanInAtMost r := fun k => by
      have hk := h k.castSucc
      rw [Program.lines_gate_castSucc] at hk
      exact hk
    have hl : (impl line.op).FanInAtMost r := by
      have hk := h (Fin.last _)
      rw [Program.lines_gate_last] at hk
      exact hk
    exact (ih hq).append hl

private theorem Circuit.fanInAtMost_simulate {σ τ : Signature} {n m r : ℕ}
    (c : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ k : Fin c.size, (impl (c.program.lines k).op).FanInAtMost r) :
    (c.simulate impl).FanInAtMost r :=
  Program.fanInAtMost_simulateProgram c.program impl h

private theorem fanInAtMost_constCircuit {σ : Signature} {n r : ℕ}
    (φ : Unbounded.signature.Hom σ) (b : Bool) :
    (Unbounded.constCircuit (n := n) φ b).FanInAtMost r := by
  cases b <;> simp [Unbounded.constCircuit]

private theorem fanInAtMost_notCircuit {σ : Signature} {n r : ℕ}
    (φ : Unbounded.signature.Hom σ) {C : Circuit σ n 1} (hC : C.FanInAtMost r) (hr : 1 ≤ r) :
    (Unbounded.notCircuit φ C).FanInAtMost r := by
  refine Circuit.FanInAtMost.comp ?_ hC
  simp [Unbounded.Op.arity, hr]

private theorem fanInAtMost_binCircuit {σ : Signature} {n r : ℕ}
    (φ : Unbounded.signature.Hom σ) (op : Unbounded.Op) (hop : op.arity = 2)
    {C D : Circuit σ n 1} (hC : C.FanInAtMost r) (hD : D.FanInAtMost r) (hr : 2 ≤ r) :
    (Unbounded.binCircuit φ op hop C D).FanInAtMost r := by
  refine Circuit.FanInAtMost.comp ?_ (hC.append hD)
  simp [hop, hr]

private theorem fanInAtMost_modMultCircuit (q : ℕ) (op : Unbounded.MultOp) :
    (Unbounded.modMultCircuit q op).FanInAtMost
      (2 * max q 1 * Unbounded.multSignature.Arity op + 2) := by
  cases op with
  | ac op =>
    simp only [Unbounded.modMultCircuit, Circuit.fanInAtMost_oneGate, Unbounded.ExtOp.arity,
      Unbounded.multSignature, Unbounded.MultOp.arity]
    have hq : 1 ≤ max q 1 := le_max_right q 1
    nlinarith
  | gate N mult =>
    let K := ∑ i : Fin N, Unbounded.modMult q (mult i)
    have hK : K ≤ max q 1 * N := by
      simpa [K, mul_comm] using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
        (fun i => Unbounded.modMult q (mult i)) (max q 1) fun i _ => Unbounded.modMult_le q _
    set R := 2 * max q 1 * N + 2
    have hR2 : 2 ≤ R := by omega
    have hR_eq : R = 2 * (max q 1 * N) + 2 := by dsimp only [R]; ring
    have hKR : K + (K + 2) ≤ R := by omega
    have hK1R : K + 1 ≤ R := by omega
    dsimp only [Unbounded.modMultCircuit]
    refine Circuit.FanInAtMost.comp ?_ (Circuit.fanInAtMost_wiring _ _)
    unfold modCircuitOfMajority
    refine Circuit.FanInAtMost.comp ?_ (Circuit.fanInAtMost_pi fun k => ?_)
    · simp only [Circuit.fanInAtMost_mapOp, Circuit.fanInAtMost_oneGate, Unbounded.Op.arity]
      exact hK1R
    · split_ifs
      · unfold exactlyCircuitOfMajority thresholdCircuitOfMajority padCircuit
        have hM : (Circuit.oneGate (σ := Unbounded.extSignature)
            (.gate (K + (K + 2))) id).FanInAtMost R := by
          simp [hKR]
        have hpad : ∀ a, (padCircuit Unbounded.toExt K a).FanInAtMost R := fun a =>
          (Circuit.fanInAtMost_wiring _ _).append
            ((Circuit.fanInAtMost_wiring _ _).comp
              ((fanInAtMost_constCircuit _ true).append (fanInAtMost_constCircuit _ false)))
        exact fanInAtMost_binCircuit _ _ rfl (hM.comp (hpad _))
          (fanInAtMost_notCircuit _ (hM.comp (hpad _)) (by omega)) hR2
      · exact fanInAtMost_constCircuit _ false

/-- **FACC[2] ⊆ FTC⁰**: `MOD₂` gates are simulated by majority gates in constant depth with
polynomial size and polynomial fan-in. -/
theorem FACC2_subset_FTC0 (p : ℕ) : FACC2 p ⊆ FTC 0 p := by
  rintro f ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  refine ⟨5 * c, outLen, fun n => s n * (9 + 16 * (p * n + s n)),
    fun n => 4 * (p * n + s n) + 2, hout, by fun_prop, by fun_prop, hbd, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, _⟩ := hC n
  let D := (Unbounded.multCircuit C).simulate (Unbounded.modMultCircuit 2)
  have hDe : D.eval (Unbounded.extInterpretation majority) =
      C.eval (Unbounded.extInterpretation (modGate 2)) := by
    rw [Circuit.eval_simulate _ _ (Unbounded.computes_modMultCircuit 2),
      Unbounded.eval_multCircuit (G := Unbounded.modCount 2) (Unbounded.modGate_eq_modCount 2)]
  have hDs : D.size ≤ C.size * (9 + 16 * (p * n + C.size)) := by
    rw [Circuit.size_simulate, Program.cost_eq_sum]
    refine (Finset.sum_le_sum (g := fun _ => 9 + 16 * (p * n + C.size)) fun k _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Unbounded.size_multCircuit])
    have h1 := Unbounded.size_modMultCircuit_le 2 ((Unbounded.multCircuit C).program.lines k).op
    have h2 := Unbounded.arity_lines_multCircuit_le C k
    have hmax : max 2 1 = 2 := by decide
    rw [hmax] at h1
    nlinarith
  have hDd : D.depth ≤ 5 * C.depth :=
    (Circuit.depth_simulate_le _ _).trans
      (((Unbounded.multCircuit C).depthWith_le_mul_depth fun k =>
        Unbounded.depth_modMultCircuit_le 2 _).trans
        (Nat.mul_le_mul_left 5 (Unbounded.depth_multCircuit_le C)))
  have hDf : D.FanInAtMost (4 * (p * n + s n) + 2) := by
    refine Circuit.fanInAtMost_simulate _ _ fun k => ?_
    refine (fanInAtMost_modMultCircuit 2 _).mono ?_
    have h2 := Unbounded.arity_lines_multCircuit_le C k
    have hmax : max 2 1 = 2 := by decide
    rw [hmax]
    omega
  refine ⟨D, fun x hx => (congrFun hDe _).trans (hCe x hx), ?_, ?_, hDf⟩
  · simp only [pow_zero, mul_one] at hCd ⊢; omega
  · exact hDs.trans (Nat.mul_le_mul hCs (by omega))

/-- **FTCⁱ ⊆ FNCⁱ⁺¹**: every fan-in-bounded majority circuit of depth `O((log n) ^ i)` is
simulated by a De Morgan circuit of depth `O((log n) ^ (i + 1))`. -/
theorem FTC_subset_FNC_succ (i p : ℕ) : FTC i p ⊆ FNC (i + 1) p := by
  rintro f ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => F n + 1) (by fun_prop)
  refine ⟨c * (23 * e + 2), outLen,
    fun n => s n * (4 + F n + 40 * F n * Nat.clog 2 (F n + 1) +
      Nat.clog 2 (F n + 1) * (20 * Nat.clog 2 (F n + 1) + 6)),
    fun _ => 2, hout, by fun_prop, by fun_prop, hbd, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, hCf⟩ := hC n
  obtain ⟨D, hDe, hDs, hDd⟩ := Unbounded.exists_deMorgan_simulation_majority_of_fanInAtMost C hCf
  have hDf : D.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le (fun op => by
    cases op with
    | const b => cases b <;> decide
    | not => decide
    | and => decide
    | or => decide) D
  refine ⟨D, fun x hx => (congrFun hDe _).trans (hCe x hx), ?_, ?_, hDf⟩
  · have hlog : 2 + 23 * Nat.clog 2 (F n + 1) ≤ (23 * e + 2) * (Nat.log 2 n + 1) := by
      linarith [he n]
    calc D.depth ≤ (2 + 23 * Nat.clog 2 (F n + 1)) * C.depth := hDd
      _ ≤ ((23 * e + 2) * (Nat.log 2 n + 1)) * (c * (Nat.log 2 n + 1) ^ i) :=
          Nat.mul_le_mul hlog hCd
      _ = c * (23 * e + 2) * (Nat.log 2 n + 1) ^ (i + 1) := by rw [pow_succ]; ring
  · exact hDs.trans (Nat.mul_le_mul_right _ hCs)

theorem FAC0_subset_FTC0 (p : ℕ) : FAC 0 p ⊆ FTC 0 p :=
  (FAC0_subset_FACC2 p).trans (FACC2_subset_FTC0 p)

theorem FTC0_subset_FNC1 (p : ℕ) : FTC 0 p ⊆ FNC 1 p :=
  FTC_subset_FNC_succ 0 p

theorem FNC1_subset_FAC1 (p : ℕ) : FNC 1 p ⊆ FAC 1 p :=
  FNC_subset_FAC 1 p

/-! ### Uniform Composition Closure for `FuncPolylogClass` -/

private theorem log_le_of_polynomiallyBounded {W : ℕ → ℕ} (hW : PolynomiallyBounded W) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n, Nat.log 2 (W n) + 1 ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => W n + 1) (by fun_prop)
  refine ⟨e + 1, by omega, fun n => ?_⟩
  have h1 : Nat.log 2 (W n) ≤ Nat.clog 2 (W n + 1) := by
    by_cases h0 : W n = 0
    · simp [h0]
    · exact Nat.log_le_clog 2 (W n) |>.trans (Nat.clog_mono_right 2 (Nat.le_succ _))
  have h2 := he n
  have hpos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  nlinarith

private def padCircuitWidth {σ : Signature} (cfalse : Circuit σ 0 1) {n m : ℕ} (W : ℕ)
    (C : Circuit σ n m) : Circuit σ n W :=
  (Circuit.wiring σ (fun i : Fin W =>
    if h : i.val < m then Fin.castAdd 1 ⟨i.val, h⟩ else Fin.natAdd m 0)).comp
    (C.append (cfalse.comp (Circuit.wiring σ Fin.elim0)))

private theorem eval_padCircuitWidth {σ : Signature} {I : Interpretation σ Bool}
    {cfalse : Circuit σ 0 1} (hfalse : cfalse.eval I Fin.elim0 0 = false)
    {n m : ℕ} (W : ℕ) (C : Circuit σ n m) (x : BitString n) (i : Fin W) :
    (padCircuitWidth cfalse W C).eval I x i =
      if h : i.val < m then C.eval I x ⟨i.val, h⟩ else false := by
  simp only [padCircuitWidth, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply]
  split_ifs with h
  · rw [Circuit.eval_append, Fin.append_left]
  · simp only [Circuit.eval_append, Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring]
    have heq : x ∘ Fin.elim0 = (Fin.elim0 : BitString 0) := funext fun j => j.elim0
    rw [heq, hfalse]

private theorem size_padCircuitWidth {σ : Signature} (cfalse : Circuit σ 0 1) {n m : ℕ} (W : ℕ)
    (C : Circuit σ n m) : (padCircuitWidth cfalse W C).size = C.size + cfalse.size := by
  simp [padCircuitWidth]

private theorem depth_padCircuitWidth_le {σ : Signature} (cfalse : Circuit σ 0 1) {n m : ℕ} (W : ℕ)
    (C : Circuit σ n m) : (padCircuitWidth cfalse W C).depth ≤ max C.depth cfalse.depth := by
  unfold padCircuitWidth
  have h1 := Circuit.depth_comp_le
    (Circuit.wiring σ (fun i : Fin W =>
      if h : i.val < m then Fin.castAdd 1 ⟨i.val, h⟩ else Fin.natAdd m 0))
    (C.append (cfalse.comp (Circuit.wiring σ Fin.elim0)))
  have h2 := Circuit.depth_append_le C (cfalse.comp (Circuit.wiring σ Fin.elim0))
  have h3 := Circuit.depth_comp_le cfalse (Circuit.wiring (inputCount := n) σ Fin.elim0)
  simp only [Circuit.depth_wiring] at h1 h3
  omega

private theorem fanInAtMost_padCircuitWidth {σ : Signature} {cfalse : Circuit σ 0 1} {n m r : ℕ}
    (W : ℕ) {C : Circuit σ n m} (hC : C.FanInAtMost r) (hf : cfalse.FanInAtMost r) :
    (padCircuitWidth cfalse W C).FanInAtMost r :=
  (Circuit.fanInAtMost_wiring _ _).comp (hC.append (hf.comp (Circuit.fanInAtMost_wiring _ _)))

private def tupleCircuit {σ : Signature} {n W : ℕ} :
    {q : ℕ} → (Fin q → Circuit σ n W) → Circuit σ n (q * W)
  | 0, _ => Circuit.wiring σ (fun k => absurd k.isLt (by simp))
  | q + 1, cs =>
      (Circuit.wiring σ (fun k : Fin ((q + 1) * W) =>
        let jb := finProdFinEquiv.symm k
        Fin.cases (Fin.castAdd (q * W) jb.2)
          (fun j' => Fin.natAdd W (tupleIdx j' jb.2)) jb.1)).comp
      ((cs 0).append (tupleCircuit (fun j' => cs j'.succ)))

private theorem eval_tupleCircuit {σ : Signature} {I : Interpretation σ Bool} {n W : ℕ}
    {q : ℕ} (cs : Fin q → Circuit σ n W) (x : BitString n) (j : Fin q) (b : Fin W) :
    (tupleCircuit cs).eval I x (tupleIdx j b) = (cs j).eval I x b := by
  induction q with
  | zero => exact j.elim0
  | succ q ih =>
    simp only [tupleCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      tupleIdx, Equiv.symm_apply_apply]
    refine Fin.cases ?_ ?_ j
    · rw [Fin.cases_zero, Circuit.eval_append, Fin.append_left]
    · intro j'
      simp only [Fin.cases_succ, Circuit.eval_append, Fin.append_right]
      exact ih (fun i => cs i.succ) j'

private theorem size_tupleCircuit {σ : Signature} {n W : ℕ} {q : ℕ} (cs : Fin q → Circuit σ n W) :
    (tupleCircuit cs).size = ∑ j : Fin q, (cs j).size := by
  induction q with
  | zero => simp [tupleCircuit]
  | succ q ih =>
    simp only [tupleCircuit, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      Fin.sum_univ_succ]
    rw [add_zero, ih]

private theorem depth_tupleCircuit_le {σ : Signature} {n W D : ℕ} {q : ℕ}
    (cs : Fin q → Circuit σ n W) (h : ∀ j, (cs j).depth ≤ D) :
    (tupleCircuit cs).depth ≤ D := by
  induction q with
  | zero => simp [tupleCircuit]
  | succ q ih =>
    dsimp only [tupleCircuit]
    have h1 := Circuit.depth_comp_le
      (Circuit.wiring σ (fun k : Fin ((q + 1) * W) =>
        let jb := finProdFinEquiv.symm k
        Fin.cases (Fin.castAdd (q * W) jb.2)
          (fun j' => Fin.natAdd W (tupleIdx j' jb.2)) jb.1))
      ((cs 0).append (tupleCircuit (fun j' => cs j'.succ)))
    have h2 := Circuit.depth_append_le (cs 0) (tupleCircuit (fun j' => cs j'.succ))
    have h3 := ih (fun j => cs j.succ) (fun j => h j.succ)
    have h0 := h 0
    simp only [Circuit.depth_wiring] at h1
    omega

private theorem fanInAtMost_tupleCircuit {σ : Signature} {n W r : ℕ} {q : ℕ}
    (cs : Fin q → Circuit σ n W) (h : ∀ j, (cs j).FanInAtMost r) :
    (tupleCircuit cs).FanInAtMost r := by
  induction q with
  | zero => exact Circuit.fanInAtMost_wiring _ _
  | succ q ih =>
    exact (Circuit.fanInAtMost_wiring _ _).comp
      ((h 0).append (ih (fun j => cs j.succ) (fun j => h j.succ)))

/-- Uniform composition closure for `FuncPolylogClass`: if `I` has a constant-`false` circuit,
`FuncPolylogClass I i` is closed under multivariate function composition. -/
theorem FuncPolylogClass.comp {σ : Signature} {I : Interpretation σ Bool} {i p q : ℕ}
    (cfalse : Circuit σ 0 1) (hfalse : cfalse.eval I Fin.elim0 0 = false)
    {r₀ : ℕ} (hfr : cfalse.FanInAtMost r₀)
    {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ FuncPolylogClass I i q) (hgs : ∀ j, gs j ∈ FuncPolylogClass I i p) :
    (fun x => f (fun j => gs j x)) ∈ FuncPolylogClass I i p := by
  classical
  rcases hf with ⟨cf, outF, sF, FF, houtF, hsF, hFF, hbdF, hCF⟩
  choose cg outG sG FG houtG hsG hFG hbdG hCG using hgs
  let W : ℕ → ℕ := fun n => ∑ j : Fin q, outG j n
  have hW_poly : PolynomiallyBounded W := by
    have : ∀ s : Finset (Fin q), PolynomiallyBounded (fun n => ∑ j ∈ s, outG j n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; fun_prop
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha' := houtG a
        fun_prop
    exact this Finset.univ
  have hW_ge : ∀ j n, outG j n ≤ W n := fun j n =>
    Finset.single_le_sum (f := fun j => outG j n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨KW, hKW, hlogW⟩ := log_le_of_polynomiallyBounded hW_poly
  let cgMax : ℕ := (Finset.univ : Finset (Fin q)).sup cg
  let sSum : ℕ → ℕ := fun n => ∑ j : Fin q, (sG j n + cfalse.size)
  let FSum : ℕ → ℕ := fun n => r₀ + ∑ j : Fin q, FG j n
  have hsSum_poly : PolynomiallyBounded sSum := by
    have : ∀ s : Finset (Fin q),
        PolynomiallyBounded (fun n => ∑ j ∈ s, (sG j n + cfalse.size)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; fun_prop
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha' := hsG a
        fun_prop
    exact this Finset.univ
  have hFSum_poly : PolynomiallyBounded FSum := by
    have : ∀ s : Finset (Fin q), PolynomiallyBounded (fun n => ∑ j ∈ s, FG j n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; fun_prop
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha' := hFG a
        fun_prop
    have h0 := this Finset.univ
    dsimp only [FSum]
    fun_prop
  refine ⟨cf * KW ^ i + cgMax + cfalse.depth, fun n => outF (W n),
    fun n => sF (W n) + sSum n, fun n => FF (W n) + FSum n,
    houtF.comp hW_poly, by fun_prop, by fun_prop, ?_, fun n => ?_⟩
  · intro n x hx
    exact hbdF (W n) (fun j => gs j x) fun j =>
      (hbdG j n x hx).trans_le (Nat.pow_le_pow_right (by decide) (hW_ge j n))
  · obtain ⟨CF, hCFe, hCFd, hCFs, hCFf⟩ := hCF (W n)
    choose CG hCGe hCGd hCGs hCGf using fun j => hCG j n
    let padded : Fin q → Circuit σ (p * n) (W n) := fun j => padCircuitWidth cfalse (W n) (CG j)
    let Gtup : Circuit σ (p * n) (q * W n) := tupleCircuit padded
    let Ccomp : Circuit σ (p * n) (outF (W n)) := CF.comp Gtup
    refine ⟨Ccomp, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hGtup : Gtup.eval I (encodeTuple p n x) =
          encodeTuple q (W n) (fun j => gs j x) := by
        funext k
        obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective k
        change (tupleCircuit padded).eval I (encodeTuple p n x) (tupleIdx j b) =
          encodeTuple q (W n) (fun j => gs j x) (tupleIdx j b)
        rw [eval_tupleCircuit, eval_padCircuitWidth hfalse (W n), encodeTuple_tupleIdx]
        by_cases hb : b.val < outG j n
        · simp only [hb, ↓reduceDIte]
          rw [hCGe j x hx]; rfl
        · simp only [hb, ↓reduceDIte]
          exact (Nat.testBit_lt_two_pow ((hbdG j n x hx).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      rw [Circuit.eval_comp, hGtup]
      exact hCFe (fun j => gs j x) fun j =>
        (hbdG j n x hx).trans_le (Nat.pow_le_pow_right (by decide) (hW_ge j n))
    · have hGtup_d : Gtup.depth ≤ (cgMax + cfalse.depth) * (Nat.log 2 n + 1) ^ i := by
        refine depth_tupleCircuit_le padded fun j => ?_
        have hj : cg j ≤ cgMax := Finset.le_sup (Finset.mem_univ j)
        have hpos : 1 ≤ (Nat.log 2 n + 1) ^ i := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc (padded j).depth ≤ max (CG j).depth cfalse.depth :=
              depth_padCircuitWidth_le cfalse (W n) (CG j)
          _ ≤ max (cgMax * (Nat.log 2 n + 1) ^ i) cfalse.depth :=
              max_le_max ((hCGd j).trans (Nat.mul_le_mul_right _ hj)) le_rfl
          _ ≤ (cgMax + cfalse.depth) * (Nat.log 2 n + 1) ^ i := by
              apply max_le <;> nlinarith
      have hCF_d : CF.depth ≤ cf * KW ^ i * (Nat.log 2 n + 1) ^ i := by
        calc CF.depth ≤ cf * (Nat.log 2 (W n) + 1) ^ i := hCFd
          _ ≤ cf * (KW * (Nat.log 2 n + 1)) ^ i :=
              Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (hlogW n) i)
          _ = cf * KW ^ i * (Nat.log 2 n + 1) ^ i := by rw [mul_pow]; ring
      calc Ccomp.depth ≤ CF.depth + Gtup.depth := Circuit.depth_comp_le CF Gtup
        _ ≤ (cf * KW ^ i + cgMax + cfalse.depth) * (Nat.log 2 n + 1) ^ i := by nlinarith
    · simp only [Ccomp, Gtup, Circuit.size_comp, size_tupleCircuit]
      have hGsum : ∑ j : Fin q, (padded j).size ≤ sSum n := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [size_padCircuitWidth]
        exact Nat.add_le_add_right (hCGs j) _
      omega
    · refine (hCFf.mono (Nat.le_add_right _ _)).comp ?_
      refine fanInAtMost_tupleCircuit padded fun j => ?_
      refine fanInAtMost_padCircuitWidth (W n) ?_ (hfr.mono (by dsimp only [FSum]; omega))
      refine (hCGf j).mono ?_
      have hle : FG j n ≤ ∑ j' : Fin q, FG j' n :=
        Finset.single_le_sum (f := fun j' => FG j' n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp only [FSum]; omega

theorem FAC.comp {i p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ FAC i q) (hgs : ∀ j, gs j ∈ FAC i p) :
    (fun x => f (fun j => gs j x)) ∈ FAC i p :=
  FuncPolylogClass.comp (r₀ := 0) (Unbounded.constCircuit (Signature.Hom.id _) false) (by simp)
    (fanInAtMost_constCircuit _ false) hf hgs

theorem FACC2.comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ FACC2 q) (hgs : ∀ j, gs j ∈ FACC2 p) :
    (fun x => f (fun j => gs j x)) ∈ FACC2 p :=
  FuncPolylogClass.comp (r₀ := 0) (Unbounded.constCircuit Unbounded.toExt false) (by simp)
    (fanInAtMost_constCircuit _ false) hf hgs

theorem FTC.comp {i p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ FTC i q) (hgs : ∀ j, gs j ∈ FTC i p) :
    (fun x => f (fun j => gs j x)) ∈ FTC i p :=
  FuncPolylogClass.comp (r₀ := 0) (Unbounded.constCircuit Unbounded.toExt false) (by simp)
    (fanInAtMost_constCircuit _ false) hf hgs

theorem FNC.comp {i p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : f ∈ FNC i q) (hgs : ∀ j, gs j ∈ FNC i p) :
    (fun x => f (fun j => gs j x)) ∈ FNC i p :=
  FuncPolylogClass.comp (r₀ := 0) (Circuit.oneGate (Boolean.Op.const false) Fin.elim0) rfl
    (by simp [Circuit.fanInAtMost_oneGate]) hf hgs

/-! ### Strict Separations `FAC⁰ ⊊ FACC[2] ⊊ FTC⁰` -/

/-- Natural-number parity of the binary digits of `x` (valued in `{0, 1}`). -/
@[expose] def parityFunc (x : Fin 1 → ℕ) : ℕ :=
  (parity (Nat.size (x 0)) (encodeNat (Nat.size (x 0)) (x 0))).toNat

private theorem parity_encodeNat_eq {n x : ℕ} (hx : x < 2 ^ n) :
    parity n (encodeNat n x) =
      parity (Nat.size x) (encodeNat (Nat.size x) x) := by
  have hle : Nat.size x ≤ n := Nat.size_le.mpr hx
  have hwt : BitString.weight (encodeNat n x) = BitString.weight (encodeNat (Nat.size x) x) := by
    rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat]
    have hsum1 : ∑ i : Fin n, (encodeNat n x i).toNat =
        ∑ k ∈ range n, (x.testBit k).toNat := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    have hsum2 : ∑ i : Fin (Nat.size x), (encodeNat (Nat.size x) x i).toNat =
        ∑ k ∈ range (Nat.size x), (x.testBit k).toNat := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hsum1, hsum2]
    symm
    refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => ?_
    have hkge : Nat.size x ≤ k := by simp only [mem_range] at hk hnot; omega
    have hlt : x < 2 ^ k :=
      (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by decide) hkge)
    simp [Nat.testBit_lt_two_pow hlt]
  rw [← modGate_two_eq_parity, ← modGate_two_eq_parity,
    Unbounded.modGate_eq_modCount, Unbounded.modGate_eq_modCount, hwt]
  rfl

/-- `parityFunc` belongs to `FACC2 1` (a single `MOD₂` gate of depth `1`). -/
theorem parityFunc_mem_FACC2 : parityFunc ∈ FACC2 1 := by
  refine ⟨1, fun _ => 1, fun _ => 1, fun n => n,
    by fun_prop, by fun_prop, by fun_prop, ?_, fun n => ?_⟩
  · intro n x _; simp only [parityFunc, pow_one]; cases parity _ _ <;> decide
  · let C : Circuit Unbounded.extSignature (1 * n) 1 :=
      Circuit.oneGate (.gate n) (fun b => tupleIdx 0 b)
    refine ⟨C, ?_, by simp [C], by simp [C], by simp [C]⟩
    intro x hx
    funext o
    rw [Subsingleton.elim o 0]
    simp only [C, Circuit.eval_oneGate, Unbounded.extInterpretation_gate, encodeTuple_tupleIdx,
      modGate_two_eq_parity, encodeNat, Fin.val_zero]
    have hpar : parity n (fun b : Fin n => (x 0).testBit b.val) =
        parity (Nat.size (x 0)) (encodeNat (Nat.size (x 0)) (x 0)) :=
      parity_encodeNat_eq (hx 0)
    rw [hpar, parityFunc]
    cases parity (Nat.size (x 0)) (encodeNat (Nat.size (x 0)) (x 0)) <;> decide

/-- `parityFunc` does not belong to `FAC 0 1` (by Håstad's parity lower bound). -/
theorem parityFunc_notMem_FAC0 : parityFunc ∉ FAC 0 1 := by
  intro hmem
  rcases hmem with ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  apply parity_notMem_AC0
  refine ConstDepth.mem_iff.mpr ⟨c + 1, fun n => s n + 1, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, _⟩ := hC n
  let wireIn : Circuit Unbounded.signature n (1 * n) :=
    Circuit.wiring Unbounded.signature (fun k => (finProdFinEquiv.symm k).2)
  let pickOut : Circuit Unbounded.signature (outLen n) 1 :=
    if h0 : 0 < outLen n then Circuit.wiring Unbounded.signature (fun _ => ⟨0, h0⟩)
    else Unbounded.constCircuit (Signature.Hom.id _) false
  let C' : Circuit Unbounded.signature n 1 := pickOut.comp (C.comp wireIn)
  refine ⟨C', ?_, ?_, ?_⟩
  · intro v
    funext o
    rw [Subsingleton.elim o 0]
    let x : Fin 1 → ℕ := fun _ => decodeNat v
    have hx : ∀ j : Fin 1, x j < 2 ^ n := fun _ => decodeNat_lt v
    have hin : wireIn.eval Unbounded.interpretation v = encodeTuple 1 n x := by
      funext k
      simp only [wireIn, Circuit.eval_wiring, Function.comp_apply, encodeTuple, x,
        testBit_decodeNat, (finProdFinEquiv.symm k).2.isLt, ↓reduceDIte]
    rw [Circuit.eval_comp, Circuit.eval_comp, hin, hCe x hx]
    simp only [Language.slice_ofSlices, single_apply]
    have hpar_eq : parityFunc x = (parity n v).toNat := by
      simp only [parityFunc, x]
      have := parity_encodeNat_eq (decodeNat_lt v)
      rw [encodeNat_decodeNat] at this
      rw [← this]
    dsimp only [pickOut]
    split_ifs with h0
    · simp only [Circuit.eval_wiring, Function.comp_apply, encodeNat, hpar_eq]
      cases parity n v <;> decide
    · have hout0 : outLen n = 0 := by omega
      have hlt1 := hbd n x hx
      rw [hout0, pow_zero] at hlt1
      have h0eq : parityFunc x = 0 := by omega
      rw [hpar_eq] at h0eq
      have hfalse : parity n v = false := by
        cases h : parity n v
        · rfl
        · rw [h] at h0eq; simp at h0eq
      simp only [Unbounded.eval_constCircuit, hfalse]
  · have hp : pickOut.depth ≤ 1 := by
      dsimp only [pickOut]; split_ifs
      · simp [Circuit.depth_wiring]
      · exact Unbounded.depth_constCircuit_le _
    calc C'.depth ≤ pickOut.depth + (C.comp wireIn).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + (C.depth + wireIn.depth) := Nat.add_le_add hp (Circuit.depth_comp_le _ _)
      _ ≤ c + 1 := by simp only [wireIn, Circuit.depth_wiring, pow_zero, mul_one] at hCd ⊢; omega
  · have hp : pickOut.size ≤ 1 := by
      dsimp only [pickOut]; split_ifs
      · simp [Circuit.size_wiring]
      · simp [Unbounded.size_constCircuit]
    simp only [C', Circuit.size_comp, wireIn, Circuit.size_wiring]
    omega

/-- **FAC⁰ ⊊ FACC[2]** (strict separation via Håstad's parity lower bound). -/
theorem FAC0_ssubset_FACC2 : FAC 0 1 ⊂ FACC2 1 :=
  Set.ssubset_iff_of_subset (FAC0_subset_FACC2 1) |>.mpr
    ⟨parityFunc, parityFunc_mem_FACC2, parityFunc_notMem_FAC0⟩

/-- Majority function on the `Nat.size x - 1` low bits of `x` (returning `0` at `x = 0`), encoding
`Language.ofSlices majority` via sentinel-bit inputs `2^n + decodeNat v`. -/
@[expose] def majFunc (x : Fin 1 → ℕ) : ℕ :=
  if x 0 = 0 then 0
  else (majority (Nat.size (x 0) - 1) (encodeNat (Nat.size (x 0) - 1) (x 0))).toNat

private def acConst (N : ℕ) (b : Bool) : Circuit Unbounded.signature N 1 :=
  Unbounded.constCircuit (Signature.Hom.id _) b

private def acWire (N : ℕ) (i : Fin N) : Circuit Unbounded.signature N 1 :=
  Circuit.wiring Unbounded.signature (fun _ => i)

private def acNot {N : ℕ} (C : Circuit Unbounded.signature N 1) :
    Circuit Unbounded.signature N 1 :=
  Unbounded.notCircuit (Signature.Hom.id _) C

private def acAnd {N k : ℕ} (cs : Fin k → Circuit Unbounded.signature N 1) :
    Circuit Unbounded.signature N 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and k) id).comp (Circuit.pi cs)

private def isLenCircuit {p : ℕ} (n : ℕ) (j : Fin p) (k : ℕ) :
    Circuit Unbounded.signature (p * n) 1 :=
  if hk0 : k = 0 then
    acAnd (fun b : Fin n => acNot (acWire (p * n) (tupleIdx j b)))
  else if hkn : k ≤ n then
    acAnd (fun b : Fin (n - k + 1) =>
      if b.val = 0 then acWire (p * n) (tupleIdx j ⟨k - 1, by omega⟩)
      else acNot (acWire (p * n) (tupleIdx j ⟨k - 1 + b.val, by omega⟩)))
  else
    acConst (p * n) false

private theorem eval_isLenCircuit {p n : ℕ} (j : Fin p) (k : ℕ) (x : Fin p → ℕ)
    (hx : ∀ i, x i < 2 ^ n) :
    (isLenCircuit n j k).eval Unbounded.interpretation (encodeTuple p n x) 0 =
      decide (Nat.size (x j) = k) := by
  unfold isLenCircuit
  split_ifs with hk0 hkn
  · subst hk0
    simp only [acAnd, acNot, acWire, Circuit.eval_comp, Circuit.eval_oneGate,
      Unbounded.interpretation_and, Circuit.eval_pi, id, Unbounded.eval_notCircuit,
      Circuit.eval_wiring, Function.comp_apply, encodeTuple_tupleIdx, Bool.not_eq_true']
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro hall
      have hx0 : x j = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.zero_testBit]
        by_cases hb : b < n
        · exact hall ⟨b, hb⟩
        · exact Nat.testBit_lt_two_pow ((hx j).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hx0]
    · intro hlen b
      have hx0 : x j = 0 := by have := Nat.size_le.mp hlen.le; omega
      simp [hx0]
  · simp only [acAnd, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_and,
      Circuit.eval_pi, id]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro hall
      have htop : (x j).testBit (k - 1) = true := by
        have h0 := hall ⟨0, by omega⟩
        simpa [acWire, encodeTuple_tupleIdx] using h0
      have hge : 2 ^ (k - 1) ≤ x j := by
        by_contra hlt; push Not at hlt
        rw [Nat.testBit_lt_two_pow hlt] at htop; cases htop
      have hupper : x j < 2 ^ k := by
        by_contra hge'; push Not at hge'
        have hbl_gt : k < Nat.size (x j) := Nat.lt_size.mpr hge'
        have hbl_le : Nat.size (x j) ≤ n := Nat.size_le.mpr (hx j)
        let m := Nat.size (x j) - 1
        have hm_pos : (x j).testBit m = true := by
          have h1 : 2 ^ m ≤ x j := Nat.lt_size.mp (by omega)
          have h2 : x j < 2 ^ (m + 1) := Nat.size_le.mp (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : x j / 2 ^ m = 1 := by
            apply Nat.div_eq_of_lt_le
            · simpa using h1
            · rw [pow_succ] at h2; omega
          simp [hdiv]
        have hidx : m - (k - 1) < n - k + 1 := by omega
        have hne : m - (k - 1) ≠ 0 := by omega
        have hbad := hall ⟨m - (k - 1), hidx⟩
        simp only [hne, ↓reduceIte, acNot, acWire, Unbounded.eval_notCircuit, Circuit.eval_wiring,
          Function.comp_apply, encodeTuple_tupleIdx, Bool.not_eq_true'] at hbad
        have hmeq : k - 1 + (m - (k - 1)) = m := by omega
        rw [hmeq] at hbad
        rw [hm_pos] at hbad; cases hbad
      apply le_antisymm (Nat.size_le.mpr hupper)
      have : k - 1 < Nat.size (x j) := Nat.lt_size.mpr hge
      omega
    · intro hlen b
      split_ifs with hb0
      · simp only [acWire, Circuit.eval_wiring, Function.comp_apply, encodeTuple_tupleIdx]
        have h1 : 2 ^ (k - 1) ≤ x j := Nat.lt_size.mp (by omega)
        have h2 : x j < 2 ^ k := Nat.size_le.mp hlen.le
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : x j / 2 ^ (k - 1) = 1 := by
          apply Nat.div_eq_of_lt_le
          · simpa using h1
          · have : 2 ^ k = 2 ^ (k - 1) * 2 := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            omega
        simp [hdiv]
      · simp only [acNot, acWire, Unbounded.eval_notCircuit, Circuit.eval_wiring,
          Function.comp_apply, encodeTuple_tupleIdx, Bool.not_eq_true']
        have hlt : x j < 2 ^ (k - 1 + b.val) :=
          (Nat.size_le.mp hlen.le).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.testBit_lt_two_pow hlt
  · simp only [acConst, Unbounded.eval_constCircuit]
    symm; rw [decide_eq_false_iff_not]
    have := Nat.size_le.mpr (hx j)
    omega

private theorem size_isLenCircuit_le {p n : ℕ} (j : Fin p) (k : ℕ) :
    (isLenCircuit n j k).size ≤ n + 1 := by
  unfold isLenCircuit
  split_ifs with hk0 hkn
  · simp only [acAnd, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, acNot,
      Unbounded.size_notCircuit, acWire, Circuit.size_wiring, zero_add, Unbounded.Op.arity,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · simp only [acAnd, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, Unbounded.Op.arity]
    have hsum : ∑ b : Fin (n - k + 1),
        (if b.val = 0 then acWire (p * n) (tupleIdx j ⟨k - 1, by omega⟩)
         else acNot (acWire (p * n) (tupleIdx j ⟨k - 1 + b.val, by omega⟩))).size ≤ n - k + 1 := by
      refine (Finset.sum_le_sum (g := fun _ => 1) fun b _ => ?_).trans_eq (by simp)
      split_ifs <;> simp [acWire, acNot]
    omega
  · simp [acConst]

private theorem depth_isLenCircuit_le {p n : ℕ} (j : Fin p) (k : ℕ) :
    (isLenCircuit n j k).depth ≤ 2 := by
  unfold isLenCircuit
  split_ifs
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have hpi : (Circuit.pi fun b : Fin n => acNot (acWire (p * n) (tupleIdx j b))).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ =>
        (Unbounded.depth_notCircuit_le _).trans (by simp [acWire])
    simp only [Circuit.depth_oneGate]
    omega
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have hpi : (Circuit.pi fun b : Fin (n - k + 1) =>
        if b.val = 0 then acWire (p * n) (tupleIdx j ⟨k - 1, by omega⟩)
        else acNot (acWire (p * n) (tupleIdx j ⟨k - 1 + b.val, by omega⟩))).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => by
        split_ifs
        · simp [acWire]
        · exact (Unbounded.depth_notCircuit_le _).trans (by simp [acWire])
    simp only [Circuit.depth_oneGate]
    omega
  · exact (Unbounded.depth_constCircuit_le _).trans (by omega)

private theorem fanInAtMost_isLenCircuit {p n : ℕ} (j : Fin p) (k : ℕ) :
    (isLenCircuit n j k).FanInAtMost (n + 1) := by
  unfold isLenCircuit
  split_ifs with hk0 hkn
  · refine Circuit.FanInAtMost.comp (by simp [Unbounded.Op.arity]) (Circuit.fanInAtMost_pi fun _ =>
      fanInAtMost_notCircuit _ (Circuit.fanInAtMost_wiring _ _) (by omega))
  · refine Circuit.FanInAtMost.comp (by simp [Unbounded.Op.arity])
      (Circuit.fanInAtMost_pi fun _ => by
        split_ifs
        · exact Circuit.fanInAtMost_wiring _ _
        · exact fanInAtMost_notCircuit _ (Circuit.fanInAtMost_wiring _ _) (by omega))
  · exact fanInAtMost_constCircuit _ _

/-- `majFunc` belongs to `FTC 0 1`. -/
theorem majFunc_mem_FTC0 : majFunc ∈ FTC 0 1 := by
  refine ⟨5, fun _ => 1, fun n => n * (n + 3) + 1, fun n => n + 2,
    by fun_prop, by fun_prop, by fun_prop, ?_, fun n => ?_⟩
  · intro n x _
    simp only [majFunc, pow_one]
    split_ifs
    · decide
    · cases majority _ _ <;> decide
  · let term : Fin n → Circuit Unbounded.extSignature (1 * n) 1 := fun k =>
      Unbounded.binCircuit Unbounded.toExt (.and 2) rfl
        ((isLenCircuit n (0 : Fin 1) (k.val + 1)).mapOp Unbounded.toExt)
        (Circuit.oneGate (σ := Unbounded.extSignature) (.gate k.val)
          (fun b => tupleIdx 0 ⟨b.val, b.isLt.trans k.isLt⟩))
    let C : Circuit Unbounded.extSignature (1 * n) 1 :=
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or n)) id).comp (Circuit.pi term)
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro x hx
      funext o
      rw [Subsingleton.elim o 0]
      simp only [C, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or, Circuit.eval_pi, id, term, Unbounded.eval_binCircuit_and,
        Circuit.eval_mapOp (I := Unbounded.interpretation), eval_isLenCircuit 0 _ x hx,
        Unbounded.extInterpretation_gate, encodeTuple_tupleIdx, encodeNat, Fin.val_zero]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases hx0 : x 0 = 0
      · simp only [majFunc, hx0, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, iff_false]
        rintro ⟨k, hlen, _⟩
        rw [Nat.size_zero] at hlen; omega
      · have hpos : 0 < Nat.size (x 0) := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx0)
        have hle : Nat.size (x 0) ≤ n := Nat.size_le.mpr (hx 0)
        simp only [majFunc, hx0, ↓reduceIte]
        constructor
        · rintro ⟨k, hlen, hmaj⟩
          have hk : Nat.size (x 0) - 1 = k.val := by omega
          have hmaj' : majority (Nat.size (x 0) - 1)
              (encodeNat (Nat.size (x 0) - 1) (x 0)) = true := by
            rw [hk]; exact hmaj
          rw [hmaj']; decide
        · intro htrue
          have hmaj' : majority (Nat.size (x 0) - 1)
              (encodeNat (Nat.size (x 0) - 1) (x 0)) = true := by
            cases h : majority (Nat.size (x 0) - 1) (encodeNat (Nat.size (x 0) - 1) (x 0))
            · rw [h] at htrue; simp at htrue
            · rfl
          refine ⟨⟨Nat.size (x 0) - 1, by omega⟩, by dsimp only; omega, ?_⟩
          exact hmaj'
    · have h1 := Circuit.depth_comp_le
        (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or n)) id) (Circuit.pi term)
      have h2 : (Circuit.pi term).depth ≤ 3 := Circuit.depth_pi_le term fun k => by
        have hb := Unbounded.depth_binCircuit_le (φ := Unbounded.toExt) (.and 2) rfl
          ((isLenCircuit n (0 : Fin 1) (k.val + 1)).mapOp Unbounded.toExt)
          (Circuit.oneGate (σ := Unbounded.extSignature) (.gate k.val)
            (fun b => tupleIdx 0 ⟨b.val, b.isLt.trans k.isLt⟩))
        have hl := depth_isLenCircuit_le (p := 1) (n := n) 0 (k.val + 1)
        simp only [Circuit.depth_mapOp, Circuit.depth_oneGate] at hb
        dsimp only [term]
        omega
      simp only [Circuit.depth_oneGate, pow_zero, mul_one] at h1 ⊢
      change ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or n)) id).comp
        (Circuit.pi term)).depth ≤ 5
      omega
    · have hsum : ∑ k : Fin n, (term k).size ≤ n * (n + 3) := by
        refine (Finset.sum_le_sum (g := fun _ => n + 3) fun k _ => ?_).trans_eq (by simp)
        simp only [term, Unbounded.size_binCircuit, Circuit.size_mapOp, Circuit.size_oneGate]
        have := size_isLenCircuit_le (p := 1) (n := n) 0 (k.val + 1)
        omega
      have hCs : C.size = (∑ k : Fin n, (term k).size) + 1 := by
        simp [C]
      dsimp only; omega
    · refine Circuit.FanInAtMost.comp (by
        rw [Circuit.fanInAtMost_oneGate]; change n ≤ n + 2; omega) ?_
      refine Circuit.fanInAtMost_pi fun k => ?_
      refine fanInAtMost_binCircuit Unbounded.toExt (.and 2) rfl ?_ ?_ (by dsimp only; omega)
      · rw [Circuit.fanInAtMost_mapOp]
        exact (fanInAtMost_isLenCircuit (p := 1) (n := n) 0 _).mono (by dsimp only; omega)
      · rw [Circuit.fanInAtMost_oneGate]
        have hk : k.val < n := k.isLt
        change k.val ≤ n + 2; omega

/-- `majFunc` does not belong to `FACC2 1` (by Razborov–Smolensky's majority lower bound). -/
theorem majFunc_notMem_FACC2 : majFunc ∉ FACC2 1 := by
  intro hmem
  rcases hmem with ⟨c, outLen, s, F, hout, hs, hF, hbd, hC⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Smolensky.majority_notMem_AC0Mod (p := 2)
  refine ConstDepth.mem_iff.mpr ⟨c + 2, fun n => s (n + 1) + 2, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCe, hCd, hCs, _⟩ := hC (n + 1)
  let wireSent : Circuit Unbounded.extSignature n (1 * (n + 1)) :=
    (Circuit.wiring Unbounded.extSignature (fun k : Fin (1 * (n + 1)) =>
      let b := (finProdFinEquiv.symm k).2
      if hb : b.val < n then Fin.castAdd 1 ⟨b.val, hb⟩ else Fin.natAdd n 0)).comp
      ((Circuit.id _ n).append (Unbounded.constCircuit Unbounded.toExt true))
  let pickOut : Circuit Unbounded.extSignature (outLen (n + 1)) 1 :=
    if h0 : 0 < outLen (n + 1) then Circuit.wiring _ (fun _ => ⟨0, h0⟩)
    else Unbounded.constCircuit Unbounded.toExt false
  let C' : Circuit Unbounded.extSignature n 1 := pickOut.comp (C.comp wireSent)
  refine ⟨C', ?_, ?_, ?_⟩
  · intro v
    funext o
    rw [Subsingleton.elim o 0]
    let x : Fin 1 → ℕ := fun _ => 2 ^ n + decodeNat v
    have hxlt : ∀ j : Fin 1, x j < 2 ^ (n + 1) := fun _ => by
      have := decodeNat_lt v; rw [pow_succ]; dsimp only [x]; omega
    have hbl : Nat.size (x 0) = n + 1 := by
      apply le_antisymm (Nat.size_le.mpr (hxlt 0))
      rw [Nat.succ_le_iff, Nat.lt_size]; dsimp only [x]; omega
    have hne0 : x 0 ≠ 0 := by have := Nat.two_pow_pos n; dsimp only [x]; omega
    have hbit_lt : ∀ b (hb : b < n), (x 0).testBit b = v ⟨b, hb⟩ := by
      intro b hb
      dsimp only [x]
      have hdiv : (2 ^ n + decodeNat v) / 2 ^ b = 2 ^ (n - b) + decodeNat v / 2 ^ b := by
        have hpow : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by
          rw [← pow_add, Nat.add_sub_of_le hb.le]
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos b)]
      have heven : 2 ∣ 2 ^ (n - b) := by
        have hpos : n - b = (n - b - 1) + 1 := by omega
        rw [hpos, pow_succ]; exact dvd_mul_left 2 _
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod, ← Nat.testBit_eq_decide_div_mod_eq, testBit_decodeNat]
      simp [hb]
    have hbit_top : (x 0).testBit n = true := by
      dsimp only [x]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_left _ (Nat.two_pow_pos n),
        Nat.div_eq_of_lt (decodeNat_lt v)]
      decide
    have hin : wireSent.eval (Unbounded.extInterpretation (modGate 2)) v =
        encodeTuple 1 (n + 1) x := by
      funext k
      simp only [wireSent, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
        encodeTuple]
      have hj0 : (finProdFinEquiv.symm k).1 = 0 := Subsingleton.elim _ 0
      rw [hj0]
      split_ifs with hb
      · simp only [Circuit.eval_append, Fin.append_left, Circuit.id, Circuit.eval_wiring,
          Function.comp_apply, id]
        exact (hbit_lt _ hb).symm
      · simp only [Circuit.eval_append, Fin.append_right, Unbounded.eval_constCircuit]
        have heq : (finProdFinEquiv.symm k).2.val = n := by
          have := (finProdFinEquiv.symm k).2.isLt; omega
        rw [heq, hbit_top]
    have hmaj_eq : majFunc x = (majority n v).toNat := by
      have hbl1 : Nat.size (x 0) - 1 = n := by omega
      have henc : ∀ m, m = n → majority m (encodeNat m (x 0)) = majority n v := by
        rintro _ rfl
        congr 1
        funext i
        exact hbit_lt i.val i.isLt
      simp only [majFunc, hne0, ↓reduceIte, henc _ hbl1]
    rw [Circuit.eval_comp, Circuit.eval_comp, hin, hCe x hxlt]
    simp only [Language.slice_ofSlices, single_apply]
    dsimp only [pickOut]
    split_ifs with h0
    · simp only [Circuit.eval_wiring, Function.comp_apply, encodeNat, hmaj_eq]
      cases majority n v <;> decide
    · have hout0 : outLen (n + 1) = 0 := by omega
      have hlt1 := hbd (n + 1) x hxlt
      rw [hout0, pow_zero] at hlt1
      have h0eq : majFunc x = 0 := by omega
      rw [hmaj_eq] at h0eq
      cases h : majority n v
      · simp
      · rw [h] at h0eq; simp at h0eq
  · have hp : pickOut.depth ≤ 1 := by
      dsimp only [pickOut]; split_ifs
      · simp [Circuit.depth_wiring]
      · exact Unbounded.depth_constCircuit_le _
    have hs' : wireSent.depth ≤ 1 := by
      have h1 := Circuit.depth_comp_le
        (Circuit.wiring Unbounded.extSignature (fun k : Fin (1 * (n + 1)) =>
          let b := (finProdFinEquiv.symm k).2
          if hb : b.val < n then Fin.castAdd 1 ⟨b.val, hb⟩ else Fin.natAdd n 0))
        ((Circuit.id _ n).append (Unbounded.constCircuit Unbounded.toExt true))
      have h2 := Circuit.depth_append_le (Circuit.id Unbounded.extSignature n)
        (Unbounded.constCircuit Unbounded.toExt true)
      have h3 := Unbounded.depth_constCircuit_le (n := n) (φ := Unbounded.toExt) true
      simp only [Circuit.id, Circuit.depth_wiring] at h1 h2
      dsimp only [wireSent, Circuit.id]
      omega
    calc C'.depth ≤ pickOut.depth + (C.comp wireSent).depth := Circuit.depth_comp_le _ _
      _ ≤ 1 + (C.depth + wireSent.depth) := Nat.add_le_add hp (Circuit.depth_comp_le _ _)
      _ ≤ c + 2 := by simp only [pow_zero, mul_one] at hCd; omega
  · have hp : pickOut.size ≤ 1 := by
      dsimp only [pickOut]; split_ifs
      · simp [Circuit.size_wiring]
      · simp [Unbounded.size_constCircuit]
    have hs' : wireSent.size = 1 := by simp [wireSent]
    simp only [C', Circuit.size_comp, hs']
    omega

/-- **FACC[2] ⊊ FTC⁰** (strict separation via Razborov–Smolensky's majority lower bound). -/
theorem FACC2_ssubset_FTC0 : FACC2 1 ⊂ FTC 0 1 :=
  Set.ssubset_iff_of_subset (FACC2_subset_FTC0 1) |>.mpr
    ⟨majFunc, majFunc_mem_FTC0, majFunc_notMem_FACC2⟩

end CslibFrontier.Computability.Circuit.Boolean

end
