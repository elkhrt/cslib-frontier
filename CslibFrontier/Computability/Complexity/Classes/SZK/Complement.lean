module

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.SZK
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.SZK.ComplementInfo
import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Boolean.Polarization
import CslibFrontier.Computability.Circuit.Boolean.Polarization.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.OutputDistribution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure of Statistical Zero Knowledge under Complementation

This module proves that uniform statistical zero knowledge (`PromiseSZK` and `SZK`) is closed
under complementation by constructing an explicit uniform polynomial-time many-one reduction
from the complement of Statistical Difference to Statistical Difference.

## Main definitions

* `decSDCode`: Total polynomial-time decoder for `encSDInstance`-encoded circuit pairs.

## Main results

* `exists_polarizeRaw`: Raw-word polynomial-time Statistical Difference polarization.
* `exists_sdComplementReduction`: Uniform polynomial-time many-one reduction from `SDᶜ` to `SD`.
* `promiseSZK_compl`: Closure of `Cslib.Complexity.PromiseSZK` under complementation.
* `szk_compl`: Closure of `Cslib.Complexity.SZK` under complementation.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.BitString Turing.MultiTapeTM

public section

namespace CslibFrontier.Computability.Complexity.SZK

/-! ### Total raw decoder for `SDInstance` encodings -/

private def decodeOpNat : ℕ → Op
  | 0 => .const false
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | _ => .or

/-- Total polynomial-time decoder for De Morgan gate operations (`Boolean.encOp`). -/
def decOp : Decoder Boolean.encOp where
  decode w := decodeOpNat w.length
  decode_enc op := by cases op with | const b => cases b <;> rfl | _ => rfl
  computable := by
    let toFin : ℕ → Fin 5 := fun k => ⟨min 4 k, by omega⟩
    let ofFin : Fin 5 → Op := fun i => decodeOpNat i.val
    have htoFin : ComputableInPolyTime (fun w : List Bool => min 4 w.length) encBits encUnary :=
      ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.const 4).prod ComputableInPolyTime.length_bits)
    let hfinEnc : Fin 5 ↪ List Bool :=
      ⟨fun i => encUnary i.val, fun a b h => Fin.ext (encUnary.injective h)⟩
    have h1 : ComputableInPolyTime (fun w : List Bool => toFin w.length) encBits hfinEnc :=
      ComputableInPolyTime.of_enc_eq htoFin fun _ => rfl
    have h2 : ComputableInPolyTime ofFin hfinEnc Boolean.encOp :=
      ComputableInPolyTime.of_finite ofFin
    have hcomp : ComputableInPolyTime (fun w : List Bool => decodeOpNat w.length)
        encBits Boolean.encOp := by
      have h := h2.comp h1
      refine h.of_enc_eq fun w => ?_
      dsimp only [Function.comp_def, ofFin, toFin]
      have hval : decodeOpNat (min 4 w.length) = decodeOpNat w.length := by
        rcases w.length with _ | _ | _ | _ | k <;> rfl
      rw [hval]
    exact hcomp.exists_degree

/-- Total polynomial-time decoder for raw De Morgan gate entries (`Boolean.encGate`). -/
def decGate : Decoder Boolean.encGate :=
  Decoder.pair decOp (Decoder.list Decoder.nat)

/-- Total polynomial-time decoder for raw De Morgan circuit codes (`Boolean.encCode`). -/
def decCode : Decoder Boolean.encCode :=
  Decoder.pair (Decoder.list decGate) (Decoder.list Decoder.nat)

/-- Total polynomial-time decoder for raw encoded `SDInstance` words (`encSDInstance`). -/
def decSDCode :
    Decoder (encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)) :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) (Decoder.pair decCode decCode)

/-- Decoding `encSDInstance x` recovers `((x.inputs, x.outputs), (x.left.code, x.right.code))`. -/
theorem decSDCode_encSDInstance (x : SDInstance) :
    decSDCode.decode (encSDInstance x) = ((x.inputs, x.outputs), (x.left.code, x.right.code)) := by
  rw [encSDInstance_apply, decSDCode.decode_enc]

/-! ### : Polarization -/

/-- Polynomial-time polarization of Statistical Difference instances. -/
theorem sd_polarization :
    ∃ Polarize : SDInstance × ℕ → SDInstance,
      ComputableInPolyTime Polarize (encPair encSDInstance encUnary) encSDInstance ∧
      ∀ (x : SDInstance) (lam : ℕ),
        (2 / 3 < x.distance → 1 - (2 : ℝ) ^ (-(lam : ℤ)) < (Polarize (x, lam)).distance) ∧
        (x.distance < 1 / 3 → (Polarize (x, lam)).distance < (2 : ℝ) ^ (-(lam : ℤ))) := by
  obtain ⟨f, hf, hdist⟩ := SDInstance.exists_computableInPolyTime_polarize_unary
    (α := 2 / 3) (β := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, hf, fun x lam => ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (lam + 1) < (2 : ℝ) ^ (-(lam : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
    have hlt : (2 : ℝ) ^ lam < (2 : ℝ) ^ lam * 2 := by linarith
    exact inv_strictAnti₀ hpos hlt
  exact ⟨fun h => by linarith [(hdist x lam).1 h.le],
    fun h => lt_of_le_of_lt ((hdist x lam).2 h.le) hpow⟩

/-- Raw-word polarization matching `SDInstance.exists_polarize` on `encSDInstance` words, used
when composing polarization with non-uniform PPT `SZK` reductions.
-/
theorem exists_polarizeRaw :
    ∃ (mPol bPol : ℕ) (polarizeRaw : List Bool × ℕ → List Bool),
      mPol ≠ 0 ∧
      ComputableInPolyTime polarizeRaw (encPair encBits encUnary) encBits ∧
      ∀ (x : SDInstance) (k : ℕ),
        let x' := x.polarize (mPol * (Nat.log 2 (k + 1) + 1) - 1)
          (2 ^ (bPol * (Nat.log 2 (k + 1) + 1))) k
        polarizeRaw (encSDInstance x, k) = encSDInstance x' ∧
        (2 / 3 ≤ x.distance → 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ x'.distance) ∧
        (x.distance ≤ 1 / 3 → x'.distance ≤ (1 / 2 : ℝ) ^ (k + 1)) := by
  obtain ⟨mPol, bPol, hm, -, -, hpol⟩ := SDInstance.exists_polarize
    (α := 2 / 3) (β := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let logK (k : ℕ) : ℕ := Nat.clog 2 (k + 2)
  have hlog_eq : ∀ k : ℕ, logK k = Nat.log 2 (k + 1) + 1 := fun k => by
    dsimp only [logK]
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (k + 1))
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt one_lt_two]
      exact (Nat.pow_log_le_self 2 k.succ_ne_zero).trans_lt (Nat.lt_succ_self _)
  let polarizeRaw (p : List Bool × ℕ) : List Bool :=
    let dec := decSDCode.decode p.1
    let n := dec.1.1
    let m := dec.1.2
    let c₀ := dec.2.1
    let c₁ := dec.2.2
    let lam := mPol * logK p.2 - 1
    let ell := 2 ^ (bPol * logK p.2)
    let N' := p.2 + (p.2 + 1) * (ell * (lam + (lam + 1) * n))
    let M' := (p.2 + 1) * (ell * ((lam + 1) * m))
    encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
      ((N', M'), (polarizeCode n m lam ell p.2 false c₀ c₁,
        polarizeCode n m lam ell p.2 true c₀ c₁))
  have hpRaw : ComputableInPolyTime polarizeRaw (encPair encBits encUnary) encBits := by
    let e0 := encPair encBits encUnary
    have hw : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) e0 encBits :=
      ComputableInPolyTime.fst encBits encUnary
    have hk : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) e0 encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    have hdec : ComputableInPolyTime (fun p : List Bool × ℕ => decSDCode.decode p.1) e0
        (encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)) :=
      decSDCode.computableInPolyTime.comp hw
    have hn : ComputableInPolyTime (fun p : List Bool × ℕ => (decSDCode.decode p.1).1.1)
        e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hm' : ComputableInPolyTime (fun p : List Bool × ℕ => (decSDCode.decode p.1).1.2)
        e0 encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec)
    have hc₀ : ComputableInPolyTime (fun p : List Bool × ℕ => (decSDCode.decode p.1).2.1)
        e0 Boolean.encCode :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hc₁ : ComputableInPolyTime (fun p : List Bool × ℕ => (decSDCode.decode p.1).2.2)
        e0 Boolean.encCode :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hk2 : ComputableInPolyTime (fun p : List Bool × ℕ => p.2 + 2) e0 encUnary :=
      hk.unary_add' (.const 2)
    have hlogK : ComputableInPolyTime (fun p : List Bool × ℕ => logK p.2) e0 encUnary :=
      (ComputableInPolyTime.unary_clog_const 2).comp hk2
    have hlam : ComputableInPolyTime (fun p : List Bool × ℕ => mPol * logK p.2 - 1) e0 encUnary :=
      ((ComputableInPolyTime.const mPol).unary_mul' hlogK).unary_sub' (.const 1)
    have hell : ComputableInPolyTime (fun p : List Bool × ℕ => 2 ^ (bPol * logK p.2))
        e0 encUnary := by
      have hpow := ComputableInPolyTime.unary_pow_clog_const hk2 (2 ^ bPol) 2
      simpa only [← pow_mul, logK] using hpow
    have hN' : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          p.2 + (p.2 + 1) * (2 ^ (bPol * logK p.2) *
            ((mPol * logK p.2 - 1) + ((mPol * logK p.2 - 1) + 1) * (decSDCode.decode p.1).1.1)))
        e0 encUnary :=
      hk.unary_add' ((hk.unary_add' (.const 1)).unary_mul'
        (hell.unary_mul' (hlam.unary_add' ((hlam.unary_add' (.const 1)).unary_mul' hn))))
    have hM' : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          (p.2 + 1) * (2 ^ (bPol * logK p.2) *
            (((mPol * logK p.2 - 1) + 1) * (decSDCode.decode p.1).1.2)))
        e0 encUnary :=
      (hk.unary_add' (.const 1)).unary_mul'
        (hell.unary_mul' ((hlam.unary_add' (.const 1)).unary_mul' hm'))
    have hpol0 := computableInPolyTime_polarizeCode false hn hm' hlam hell hk hc₀ hc₁
    have hpol1 := computableInPolyTime_polarizeCode true hn hm' hlam hell hk hc₀ hc₁
    exact ComputableInPolyTime.of_enc_eq ((hN'.prod hM').prod (hpol0.prod hpol1)) fun _ => rfl
  refine ⟨mPol, bPol, polarizeRaw, hm, hpRaw, fun x k => ?_⟩
  refine ⟨?_, (hpol x k).1, (hpol x k).2⟩
  dsimp only [polarizeRaw]
  rw [decSDCode_encSDInstance, hlog_eq k, encSDInstance_apply, polarizeCode_code, polarizeCode_code]
  rfl

/-! ### Typed De Morgan linear-hash & complement circuits + polynomial-time code generation -/

/-- A fixed 4-gate De Morgan circuit computing `x 0 ⊕ x 1`. -/
private def xorTwoCircuit : Circuit signature 2 1 :=
  ⟨Program.empty.appendXor (.input 0) (.input 1), fun _ => .gate (Fin.last 3)⟩

private theorem eval_xorTwoCircuit (x : BitString 2) :
    xorTwoCircuit.eval interpretation x = fun _ => x 0 ^^ x 1 := by
  funext i
  exact Program.trace_appendXor Program.empty (.input 0) (.input 1) x

/-- A constant-`false` 1-output De Morgan circuit with `n` inputs. -/
private def constFalseCircuit (n : ℕ) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.const false) Fin.elim0).comp
    (Circuit.wiring signature Fin.elim0)

private theorem eval_constFalseCircuit (n : ℕ) (x : BitString n) :
    (constFalseCircuit n).eval interpretation x = fun _ => false := by
  funext i
  simp [constFalseCircuit, Circuit.eval_comp, Circuit.eval_oneGate, interpretation]

/-- Contiguous slice wiring `Fin len → Fin N` starting at offset `off`. -/
private def finSlice (off len N : ℕ) (h : off + len ≤ N) : Fin len → Fin N :=
  fun j => ⟨off + j.val, by omega⟩

/-- One AND gate reading input `j` and input `w + j` from a `(w + w)`-bit input. -/
private def dotLeafCircuit (w : ℕ) (j : Fin w) : Circuit signature (w + w) 1 :=
  (Circuit.oneGate (σ := signature) .and id).comp
    (Circuit.wiring signature fun b : Fin 2 =>
      if b.val = 0 then Fin.castAdd w j else Fin.natAdd w j)

private theorem eval_dotLeafCircuit (w : ℕ) (j : Fin w) (x : BitString (w + w)) :
    (dotLeafCircuit w j).eval interpretation x =
      fun _ => x (Fin.castAdd w j) && x (Fin.natAdd w j) := by
  funext _
  simp [dotLeafCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
    interpretation]

/-- De Morgan circuit computing the `𝔽₂` inner product of two `w`-bit halves. -/
private def dotProductCircuit (w : ℕ) : Circuit signature (w + w) 1 :=
  Circuit.balanced xorTwoCircuit (constFalseCircuit (w + w))
    (List.ofFn (dotLeafCircuit w))

private theorem eval_dotProductCircuit (w : ℕ) (u v : BitString w) :
    (dotProductCircuit w).eval interpretation (Fin.append u v) = fun _ => u ⬝ᵥ v := by
  unfold dotProductCircuit
  rw [Circuit.eval_balanced]
  let op : BitString 1 → BitString 1 → BitString 1 := fun a b _ => a 0 ^^ b 0
  have hop : (fun a b : BitString 1 => xorTwoCircuit.eval interpretation (Fin.append a b)) =
      op := by
    funext a b _
    rw [eval_xorTwoCircuit]
    have h0 : Fin.append a b 0 = a 0 := Fin.append_left a b 0
    have h1 : Fin.append a b 1 = b 0 := Fin.append_right a b 0
    simp [op, h0, h1]
  have hleaf : ∀ j : Fin w, (dotLeafCircuit w j).eval interpretation (Fin.append u v) =
      fun _ => u j && v j := fun j => by
    rw [eval_dotLeafCircuit]
    funext _
    rw [Fin.append_left, Fin.append_right]
  rw [hop, eval_constFalseCircuit]
  funext i
  fin_cases i
  change ((List.ofFn (dotLeafCircuit w)).balancedFold op (fun _ => false)
    (fun c => c.eval interpretation (Fin.append u v))) 0 = u ⬝ᵥ v
  rw [List.balancedFold_hom (fun a : BitString 1 => a 0) (op' := Bool.xor) (fun _ _ => rfl),
    List.balancedFold_eq_foldr, List.map_ofFn]
  simp only [Function.comp_def, hleaf]
  have hfold_comm : ∀ (l : List Bool) (a : Bool),
      (a ^^ l.foldr Bool.xor false) = l.foldl Bool.xor a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b bs ih => intro a; simp only [List.foldr_cons, List.foldl_cons, ← ih, Bool.xor_assoc]
  have hfold_eq : (List.ofFn fun x : Fin w => u x && v x).foldr Bool.xor false =
      (List.ofFn fun x : Fin w => u x && v x).foldl Bool.xor false := by
    simpa using hfold_comm (List.ofFn fun x : Fin w => u x && v x) false
  rw [hfold_eq]
  have hzip : (List.ofFn fun j : Fin w => u j && v j) =
      (List.ofFn u).zipWith Bool.and (List.ofFn v) := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
    simp [List.getElem_zipWith]
  rw [hzip]
  exact (BitString.dotProduct_eq_foldl u v).symm

/-- De Morgan circuit evaluating `LinearHash.hash (blocksEquiv H) x` on `Fin.append H x`. -/
private def linearHashCircuit (L w : ℕ) : Circuit signature (L * w + w) L :=
  Circuit.pi fun i : Fin L =>
    (dotProductCircuit w).comp
      (Circuit.wiring signature fun j : Fin (w + w) =>
        if hj : j.val < w then
          ⟨i.val * w + j.val, by
            have : (i.val + 1) * w ≤ L * w := Nat.mul_le_mul_right w i.isLt
            nlinarith⟩
        else ⟨L * w + (j.val - w), by omega⟩)

private theorem eval_linearHashCircuit (L w : ℕ) (H : BitString (L * w)) (x : BitString w) :
    (linearHashCircuit L w).eval interpretation (Fin.append H x) =
      LinearHash.hash (blocksEquiv H) x := by
  funext i
  simp only [linearHashCircuit, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring]
  have harg : (fun j : Fin (w + w) => Fin.append H x
      (if hj : j.val < w then
        ⟨i.val * w + j.val, by
          have : (i.val + 1) * w ≤ L * w := Nat.mul_le_mul_right w i.isLt
          nlinarith⟩
      else ⟨L * w + (j.val - w), by omega⟩)) = Fin.append (blocksEquiv H i) x := by
    funext j
    by_cases hj : j.val < w
    · simp only [hj, ↓reduceDIte]
      have hcast : j = Fin.castAdd w ⟨j.val, hj⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
      have hleft : (⟨i.val * w + j.val, by
            have : (i.val + 1) * w ≤ L * w := Nat.mul_le_mul_right w i.isLt
            nlinarith⟩ : Fin (L * w + w)) =
          Fin.castAdd w ⟨i.val * w + j.val, by
            have : (i.val + 1) * w ≤ L * w := Nat.mul_le_mul_right w i.isLt
            nlinarith⟩ := Fin.ext rfl
      rw [hleft, Fin.append_left]
      simp only [blocksEquiv, BitString.block, finProdFinEquiv, Equiv.coe_fn_mk]
      congr 1; exact Fin.ext (by dsimp; ring)
    · simp only [hj, ↓reduceDIte]
      have hnat : j = Fin.natAdd w ⟨j.val - w, by omega⟩ := Fin.ext (by dsimp; omega)
      conv_rhs => rw [hnat, Fin.append_right]
      have hright : (⟨L * w + (j.val - w), by omega⟩ : Fin (L * w + w)) =
          Fin.natAdd (L * w) ⟨j.val - w, by omega⟩ := Fin.ext rfl
      rw [hright, Fin.append_right]
  dsimp only [Function.comp_def]
  rw [harg, eval_dotProductCircuit]
  rfl

/-- Polynomial-time code generation for `dotProductCircuit w` (with `w` in unary). -/
private theorem computable_dotProductCircuit_code {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => dotProductCircuit (w a)) enc Boolean.encOp := by
  unfold dotProductCircuit
  have hwb : ComputableInPolyTime w enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hw
  have hww : ComputableInPolyTime (fun a => w a + w a) enc encNat :=
    ComputableInPolyTime.binary_add.comp (hwb.prod hwb)
  have hunit : Circuit.ComputableCircuitCode (fun a => constFalseCircuit (w a + w a))
      enc Boolean.encOp := by
    unfold constFalseCircuit
    refine Circuit.computableCircuitCode_comp hww (Circuit.computableCircuitCode_const _) ?_
    refine Circuit.computableCircuitCode_wiring (ComputableInPolyTime.const 0) ?_
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.const (encOut := encNat) (0 : ℕ)) fun q => Fin.elim0 q.2
  have hleaf : Circuit.ComputableCircuitCode (fun q : Σ a, Fin (w a) => dotLeafCircuit (w q.1) q.2)
      (Circuit.encWithFinUnary enc w) Boolean.encOp := by
    let eQ := Circuit.encWithFinUnary enc w
    have hq1 : ComputableInPolyTime (fun q : Σ a, Fin (w a) => q.1) eQ enc :=
      Circuit.computableInPolyTime_withFinUnary_fst .id'
    have hq2b : ComputableInPolyTime (fun q : Σ a, Fin (w a) => q.2.val) eQ encNat :=
      Circuit.computableInPolyTime_withFinUnary_val_binary .id'
    have hwbQ : ComputableInPolyTime (fun q : Σ a, Fin (w a) => w q.1) eQ encNat := hwb.comp hq1
    have hwwQ : ComputableInPolyTime (fun q : Σ a, Fin (w a) => w q.1 + w q.1) eQ encNat :=
      ComputableInPolyTime.binary_add.comp (hwbQ.prod hwbQ)
    unfold dotLeafCircuit
    refine Circuit.computableCircuitCode_comp hwwQ (Circuit.computableCircuitCode_const _) ?_
    refine Circuit.computableCircuitCode_wiring (ComputableInPolyTime.const 2) ?_
    let eR := Circuit.encWithFinUnary eQ (fun _ => 2)
    have hr1 : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (w a), Fin 2 => r.1) eR eQ :=
      Circuit.computableInPolyTime_withFinUnary_fst .id'
    have hr2u : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (w a), Fin 2 => r.2.val)
        eR encUnary := Circuit.computableInPolyTime_withFinUnary_val .id'
    have hcond : ComputableInPolyTime
        (fun r : Σ q : Σ a, Fin (w a), Fin 2 => decide (r.2.val = 0)) eR encBool :=
      ComputableInPolyTime.decide_eq' hr2u (.const 0)
    have ht : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (w a), Fin 2 => r.1.2.val) eR encNat :=
      hq2b.comp hr1
    have he : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (w a), Fin 2 => w r.1.1 + r.1.2.val)
        eR encNat := ComputableInPolyTime.binary_add.comp ((hwbQ.comp hr1).prod ht)
    have hite := hcond.ite ht he
    refine hite.of_enc_eq fun r => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl
  have hleaves : ComputableInPolyTime
      (fun a => (List.ofFn (dotLeafCircuit (w a))).map Circuit.code) enc
      (encList Boolean.encCode) := by
    have h1 := Circuit.computableInPolyTime_ofFn_unary
      (f := fun a (j : Fin (w a)) => (dotLeafCircuit (w a) j).code) hw hleaf.computableInPolyTime
    simpa only [List.map_ofFn, Function.comp_def] using h1
  exact Circuit.computableCircuitCode_balanced hww (Circuit.computableCircuitCode_const _)
    hunit hleaves

/-- Polynomial-time code generation for `linearHashCircuit L w` (with `L, w` in unary). -/
private theorem computable_linearHashCircuit_code {α : Type} {enc : α ↪ List Bool} {L w : α → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => (linearHashCircuit (L a) (w a)).code) enc Boolean.encCode := by
  have hLb : ComputableInPolyTime L enc encNat := ComputableInPolyTime.unary_to_binary.comp hL
  have hwb : ComputableInPolyTime w enc encNat := ComputableInPolyTime.unary_to_binary.comp hw
  have hN : ComputableInPolyTime (fun a => L a * w a + w a) enc encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp (hLb.prod hwb)).prod hwb)
  unfold linearHashCircuit
  refine (Circuit.computableCircuitCode_pi hN hL ?_).computableInPolyTime
  let eQ := Circuit.encWithFinUnary enc L
  have hq1 : ComputableInPolyTime (fun q : Σ a, Fin (L a) => q.1) eQ enc :=
    Circuit.computableInPolyTime_withFinUnary_fst .id'
  have hq2b : ComputableInPolyTime (fun q : Σ a, Fin (L a) => q.2.val) eQ encNat :=
    Circuit.computableInPolyTime_withFinUnary_val_binary .id'
  have hwuQ : ComputableInPolyTime (fun q : Σ a, Fin (L a) => w q.1) eQ encUnary := hw.comp hq1
  have hNQ : ComputableInPolyTime (fun q : Σ a, Fin (L a) => L q.1 * w q.1 + w q.1) eQ encNat :=
    hN.comp hq1
  refine Circuit.computableCircuitCode_comp hNQ (computable_dotProductCircuit_code hwuQ) ?_
  have h2w : ComputableInPolyTime (fun q : Σ a, Fin (L a) => w q.1 + w q.1) eQ encUnary :=
    hwuQ.unary_add' hwuQ
  refine Circuit.computableCircuitCode_wiring h2w ?_
  let eR := Circuit.encWithFinUnary eQ (fun q => w q.1 + w q.1)
  have hr1 : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.1)
      eR eQ := Circuit.computableInPolyTime_withFinUnary_fst .id'
  have hr2u : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.2.val)
      eR encUnary := Circuit.computableInPolyTime_withFinUnary_val .id'
  have hr2b : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.2.val)
      eR encNat := Circuit.computableInPolyTime_withFinUnary_val_binary .id'
  have hwuR : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => w r.1.1)
      eR encUnary := hwuQ.comp hr1
  have hwbR : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => w r.1.1)
      eR encNat := (hwb.comp hq1).comp hr1
  have hLbR : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => L r.1.1)
      eR encNat := (hLb.comp hq1).comp hr1
  have hibR : ComputableInPolyTime (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.1.2.val)
      eR encNat := hq2b.comp hr1
  have hcond : ComputableInPolyTime
      (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => decide (r.2.val < w r.1.1))
      eR encBool := ComputableInPolyTime.unary_lt.comp (hr2u.prod hwuR)
  have ht : ComputableInPolyTime
      (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.1.2.val * w r.1.1 + r.2.val)
      eR encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp (hibR.prod hwbR)).prod hr2b)
  have hsubU : ComputableInPolyTime
      (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) => r.2.val - w r.1.1) eR encUnary :=
    hr2u.unary_sub' hwuR
  have he : ComputableInPolyTime
      (fun r : Σ q : Σ a, Fin (L a), Fin (w q.1 + w q.1) =>
        L r.1.1 * w r.1.1 + (r.2.val - w r.1.1)) eR encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul.comp (hLbR.prod hwbR)).prod
        (ComputableInPolyTime.unary_to_binary.comp hsubU))
  have hite := hcond.ite ht he
  refine hite.of_enc_eq fun r => ?_
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

/-- Circuit `Z₀(b, r) = (false, mux(b, X₁(r), X₀(r)))`. -/
private def mixCircuitZero (x : SDInstance) :
    Circuit signature (x.inputs + 1) (1 + x.outputs) :=
  (constFalseCircuit (x.inputs + 1)).append (xorMixBlock x.left x.right)

/-- Circuit `Z₁(b, r) = (b, mux(b, X₁(r), X₀(r)))`. -/
private def mixCircuitOne (x : SDInstance) :
    Circuit signature (x.inputs + 1) (1 + x.outputs) :=
  (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin (x.inputs + 1)))).append
    (xorMixBlock x.left x.right)

private theorem entropy_mixCircuit_sub (x : SDInstance) :
    PMF.entropy ((mixCircuitOne x).outputDist interpretation) -
      PMF.entropy ((mixCircuitZero x).outputDist interpretation) =
      PMF.conditionalEntropy
        (mixObs (x.left.outputDist interpretation) (x.right.outputDist interpretation)) := by
  let split1 : BitString (x.inputs + 1) ≃ Bool × BitString x.inputs :=
    { toFun := fun v => (v 0, fun j => v j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => by funext i; cases i using Fin.cases <;> rfl
      right_inv := fun ⟨b, y⟩ => by ext <;> rfl }
  let splitOut : Bool × BitString x.outputs ≃ BitString (1 + x.outputs) :=
    { toFun := fun p => Fin.append (fun _ => p.1) p.2
      invFun := fun v => (v ⟨0, by omega⟩, fun j => v (Fin.natAdd 1 j))
      left_inv := fun ⟨b, y⟩ => by
        refine Prod.ext ?_ (funext fun j => ?_)
        · change Fin.append (fun _ : Fin 1 => b) y (Fin.castAdd x.outputs 0) = b
          rw [Fin.append_left]
        · dsimp only; rw [Fin.append_right]
      right_inv := fun v => by
        funext i
        dsimp only
        by_cases h : i.val < 1
        · have hi0 : i = Fin.castAdd x.outputs 0 := Fin.ext (by dsimp; omega)
          rw [hi0, Fin.append_left]; rfl
        · have hi : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi, Fin.append_right] }
  have hev0 : ∀ (b : Bool) (y : BitString x.inputs),
      (mixCircuitZero x).eval interpretation (Fin.cons b y) =
        splitOut (false, bif b then x.right.eval interpretation y
          else x.left.eval interpretation y) := fun b y => by
    simp only [mixCircuitZero, Circuit.eval_append, eval_constFalseCircuit, eval_xorMixBlock]
    rfl
  have hev1 : ∀ (b : Bool) (y : BitString x.inputs),
      (mixCircuitOne x).eval interpretation (Fin.cons b y) =
        splitOut (b, bif b then x.right.eval interpretation y
          else x.left.eval interpretation y) := fun b y => by
    simp only [mixCircuitOne, Circuit.eval_append, Circuit.eval_wiring, eval_xorMixBlock]
    rfl
  have hdist0 : (mixCircuitZero x).outputDist interpretation =
      ((mixObs (x.left.outputDist interpretation) (x.right.outputDist interpretation)).map
        Prod.fst).map (fun z => splitOut (false, z)) := by
    rw [Circuit.outputDist, ← PMF.uniformOfFintype_map_equiv split1.symm, PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [mixObs, mixJoint, Circuit.outputDist, PMF.map_bind, PMF.map_comp,
      Function.comp_def, split1, Equiv.coe_fn_symm_mk]
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
    cases b <;> simp [hev0, PMF.map_comp, Function.comp_def]
  have hdist1 : (mixCircuitOne x).outputDist interpretation =
      (mixObs (x.left.outputDist interpretation) (x.right.outputDist interpretation)).map
        (fun p => splitOut (p.2, p.1)) := by
    rw [Circuit.outputDist, ← PMF.uniformOfFintype_map_equiv split1.symm, PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [mixObs, mixJoint, Circuit.outputDist, PMF.map_bind, PMF.map_comp,
      Function.comp_def, split1, Equiv.coe_fn_symm_mk]
    refine congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext fun b => ?_)
    cases b <;> simp [hev1, PMF.map_comp, Function.comp_def]
  have hf1 : (fun p : BitString x.outputs × Bool => splitOut (p.2, p.1)) =
      splitOut ∘ Prod.swap := rfl
  have hf0 : (fun z : BitString x.outputs => splitOut (false, z)) =
      splitOut ∘ Prod.mk false := rfl
  rw [hdist1, hdist0, hf1, hf0,
    PMF.entropy_map_of_injective _ (splitOut.injective.comp Prod.swap_injective),
    PMF.entropy_map_of_injective _ (splitOut.injective.comp (Prod.mk_right_injective false))]
  rfl

/-- Single-shot core circuit pair `(F₀, F₁)` built from an already-polarized `SDInstance`. -/
private def sdComplCore (x : SDInstance) : SDInstance :=
  let r := x.inputs + 1
  let m' := 1 + x.outputs
  let t := edCopyCount r
  let L := edHashLen r
  let W := t * m' + t * r
  let N := t * r + t * r + L * W + L
  let Z₀ := (mixCircuitZero x).replicate t
  let Z₁ := (mixCircuitOne x).replicate t
  let wR₀ : Circuit signature N (t * r) :=
    Circuit.wiring signature (finSlice 0 (t * r) N (by omega))
  let wR₁ : Circuit signature N (t * r) :=
    Circuit.wiring signature (finSlice (t * r) (t * r) N (by omega))
  let wH : Circuit signature N (L * W) :=
    Circuit.wiring signature (finSlice (t * r + t * r) (L * W) N (by omega))
  let wU : Circuit signature N L :=
    Circuit.wiring signature (finSlice (t * r + t * r + L * W) L N (by omega))
  let Y₁ : Circuit signature N (t * m') := Z₁.comp wR₁
  let Y₀ : Circuit signature N (t * m') := Z₀.comp wR₀
  let hashOut : Circuit signature N L :=
    (linearHashCircuit L W).comp (wH.append (Y₀.append wR₁))
  ⟨N, t * m' + (L * W + L), Y₁.append (wH.append hashOut), Y₁.append (wH.append wU)⟩

/-- Four-block splitting equivalence matching `finSlice` offsets in `sdComplCore`. -/
private def splitFour (a b c d : ℕ) :
    BitString (a + b + c + d) ≃ BitString a × BitString b × BitString c × BitString d where
  toFun v :=
    (v ∘ finSlice 0 a (a + b + c + d) (by omega),
     v ∘ finSlice a b (a + b + c + d) (by omega),
     v ∘ finSlice (a + b) c (a + b + c + d) (by omega),
     v ∘ finSlice (a + b + c) d (a + b + c + d) (by omega))
  invFun q i :=
    if h1 : i.val < a then q.1 ⟨i.val, h1⟩
    else if h2 : i.val < a + b then q.2.1 ⟨i.val - a, by omega⟩
    else if h3 : i.val < a + b + c then q.2.2.1 ⟨i.val - (a + b), by omega⟩
    else q.2.2.2 ⟨i.val - (a + b + c), by omega⟩
  left_inv v := by
    funext i
    by_cases h1 : i.val < a
    · simp [h1, finSlice]
    · by_cases h2 : i.val < a + b
      · simp only [h1, h2, ↓reduceDIte, Function.comp_apply, finSlice]
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases h3 : i.val < a + b + c
        · simp only [h1, h2, h3, ↓reduceDIte, Function.comp_apply, finSlice]
          congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [h1, h2, h3, ↓reduceDIte, Function.comp_apply, finSlice]
          congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨v1, v2, v3, v4⟩ => by
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun j => ?_) (funext fun j => ?_)))
    · simp [finSlice, j.isLt]
    · dsimp only [Function.comp_apply, finSlice]
      simp only [show ¬ a + j.val < a by omega, show a + j.val < a + b by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [Function.comp_apply, finSlice]
      simp only [show ¬ a + b + j.val < a by omega, show ¬ a + b + j.val < a + b by omega,
        show a + b + j.val < a + b + c by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [Function.comp_apply, finSlice]
      simp only [show ¬ a + b + c + j.val < a by omega,
        show ¬ a + b + c + j.val < a + b by omega,
        show ¬ a + b + c + j.val < a + b + c by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Exact distance identity equating `(sdComplCore x).distance` to the finite hash-extraction
distributions of `dist_edHash_far` / `dist_edHash_close`. -/
private theorem distance_sdComplCore (x : SDInstance) :
    let r := x.inputs + 1
    let m' := 1 + x.outputs
    let t := edCopyCount r
    let L := edHashLen r
    let W := t * m' + t * r
    let f₀ : BitString r → BitString m' := (mixCircuitZero x).eval interpretation
    let f₁ : BitString r → BitString m' := (mixCircuitOne x).eval interpretation
    let μReal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
        (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
    let μIdeal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
        (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
    (sdComplCore x).distance = dist μReal μIdeal := by
  dsimp only
  set r := x.inputs + 1
  set m' := 1 + x.outputs
  set t := edCopyCount r
  set L := edHashLen r
  set W := t * m' + t * r
  set f₀ : BitString r → BitString m' := (mixCircuitZero x).eval interpretation
  set f₁ : BitString r → BitString m' := (mixCircuitOne x).eval interpretation
  let packOut : (Fin t → BitString m') × BitString (L * W) × BitString L →
      BitString (t * m' + (L * W + L)) :=
    fun q => Fin.append (BitString.blocksEquiv.symm q.1) (Fin.append q.2.1 q.2.2)
  have hpack_inj : Function.Injective packOut := by
    intro a b hab
    have h1 : BitString.blocksEquiv.symm a.1 = BitString.blocksEquiv.symm b.1 := by
      funext k; have := congrFun hab (Fin.castAdd (L * W + L) k); simpa [packOut] using this
    have h2 : a.2.1 = b.2.1 := by
      funext k
      have := congrFun hab (Fin.natAdd (t * m') (Fin.castAdd L k))
      simpa [packOut] using this
    have h3 : a.2.2 = b.2.2 := by
      funext k
      have := congrFun hab (Fin.natAdd (t * m') (Fin.natAdd (L * W) k))
      simpa [packOut] using this
    exact Prod.ext (BitString.blocksEquiv.symm.injective h1) (Prod.ext h2 h3)
  let eqPair : (BitString (t * r) × BitString (t * r)) ≃
      (Fin t → BitString r × BitString r) :=
    (Equiv.prodCongr (BitString.blocksEquiv (m := t) (k := r))
      (BitString.blocksEquiv (m := t) (k := r))).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have hpi_eq : (PMF.pi fun _ : Fin t => edJoint f₀ f₁) =
      (PMF.uniformOfFintype (BitString (t * r) × BitString (t * r))).map
        fun q j => (f₁ (blocksEquiv q.2 j), (f₀ (blocksEquiv q.1 j), blocksEquiv q.2 j)) := by
    rw [← PMF.iid_eq_pi, edJoint, PMF.iid_map, PMF.iid_uniformOfFintype]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv eqPair, PMF.map_comp]
    rfl
  have hL_dist : (sdComplCore x).left.outputDist interpretation =
      (((PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
          (fun j => (ps j).1, H,
            LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2)))).map packOut := by
    rw [hpi_eq]
    let evalL : BitString (t * r + t * r + L * W + L) → BitString (t * m' + (L * W + L)) :=
      (sdComplCore x).left.eval interpretation
    change (PMF.uniformOfFintype (BitString (t * r + t * r + L * W + L))).map evalL = _
    rw [← PMF.uniformOfFintype_map_equiv (splitFour (t * r) (t * r) (L * W) L).symm, PMF.map_comp]
    simp only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (t * r)))) (funext fun R₀ => ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (t * r)))) (funext fun R₁ => ?_)
    conv_rhs => rw [PMF.map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (L * W)))) (funext fun H => ?_)
    have hev : ∀ u : BitString L,
        evalL ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) =
        packOut (fun j => f₁ (blocksEquiv R₁ j), H,
          LinearHash.hash (blocksEquiv H)
            (packSecret fun j => (f₀ (blocksEquiv R₀ j), blocksEquiv R₁ j))) := fun u => by
      have hs := (splitFour (t * r) (t * r) (L * W) L).apply_symm_apply (R₀, R₁, H, u)
      have hR₀ : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
          finSlice 0 (t * r) (t * r + t * r + L * W + L) (by omega) = R₀ :=
        congrArg Prod.fst hs
      have hR₁ : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
          finSlice (t * r) (t * r) (t * r + t * r + L * W + L) (by omega) = R₁ :=
        congrArg (fun p => p.2.1) hs
      have hH : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
          finSlice (t * r + t * r) (L * W) (t * r + t * r + L * W + L) (by omega) = H :=
        congrArg (fun p => p.2.2.1) hs
      dsimp only [evalL]
      simp only [sdComplCore, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
        Circuit.eval_replicate, eval_linearHashCircuit]
      rw [hR₀, hR₁, hH]
      have hrep0 : blockMap f₀ t R₀ =
          BitString.blocksEquiv.symm (fun j => f₀ (blocksEquiv R₀ j)) := by
        apply BitString.blocksEquiv.injective
        simp [BitString.blocksEquiv_apply, block_blockMap]
      have hrep1 : blockMap f₁ t R₁ =
          BitString.blocksEquiv.symm (fun j => f₁ (blocksEquiv R₁ j)) := by
        apply BitString.blocksEquiv.injective
        simp [BitString.blocksEquiv_apply, block_blockMap]
      have hR1_eq : R₁ = BitString.blocksEquiv.symm (fun j => blocksEquiv R₁ j) :=
        (BitString.blocksEquiv.symm_apply_apply R₁).symm
      change Fin.append (blockMap f₁ t R₁)
        (Fin.append H (LinearHash.hash (blocksEquiv H) (Fin.append (blockMap f₀ t R₀) R₁))) = _
      rw [hrep0, hrep1]
      dsimp only [packOut, packSecret]
      rw [← hR1_eq]
    exact (congrArg (fun g => PMF.map g _) (funext hev)).trans (PMF.map_const _ _)
  have hR_dist : (sdComplCore x).right.outputDist interpretation =
      (((PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
          (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u))).map
        packOut := by
    rw [hpi_eq]
    let evalR : BitString (t * r + t * r + L * W + L) → BitString (t * m' + (L * W + L)) :=
      (sdComplCore x).right.eval interpretation
    change (PMF.uniformOfFintype (BitString (t * r + t * r + L * W + L))).map evalR = _
    rw [← PMF.uniformOfFintype_map_equiv (splitFour (t * r) (t * r) (L * W) L).symm, PMF.map_comp]
    simp only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (t * r)))) (funext fun R₀ => ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (t * r)))) (funext fun R₁ => ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString (L * W)))) (funext fun H => ?_)
    refine congrArg (fun g => PMF.map g _) (funext fun u => ?_)
    have hs := (splitFour (t * r) (t * r) (L * W) L).apply_symm_apply (R₀, R₁, H, u)
    have hR₁ : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
        finSlice (t * r) (t * r) (t * r + t * r + L * W + L) (by omega) = R₁ :=
      congrArg (fun p => p.2.1) hs
    have hH : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
        finSlice (t * r + t * r) (L * W) (t * r + t * r + L * W + L) (by omega) = H :=
      congrArg (fun p => p.2.2.1) hs
    have hu : ((splitFour (t * r) (t * r) (L * W) L).symm (R₀, R₁, H, u)) ∘
        finSlice (t * r + t * r + L * W) L (t * r + t * r + L * W + L) (by omega) = u :=
      congrArg (fun p => p.2.2.2) hs
    dsimp only [evalR, sdComplCore]
    simp only [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
      Circuit.eval_replicate]
    rw [hR₁, hH, hu]
    have hrep1 : blockMap f₁ t R₁ =
        BitString.blocksEquiv.symm (fun j => f₁ (blocksEquiv R₁ j)) := by
      apply BitString.blocksEquiv.injective
      simp [BitString.blocksEquiv_apply, block_blockMap]
    change Fin.append (blockMap f₁ t R₁) (Fin.append H u) = _
    rw [hrep1]
  rw [SDInstance.distance]
  have hdist_eq : dist ((sdComplCore x).left.outputDist interpretation)
      ((sdComplCore x).right.outputDist interpretation) =
      dist (((PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
          (fun j => (ps j).1, H,
            LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))).map packOut)
      (((PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
          (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)).map
        packOut) := congrArg₂ dist hL_dist hR_dist
  exact hdist_eq.trans (PMF.dist_map_of_injective _ _ hpack_inj)

/-- Raw code transformation matching `sdComplCore` on `((x.inputs, x.outputs), (x.left.code,
x.right.code))`. -/
private def sdComplCoreRaw
    (d : (ℕ × ℕ) × (CircuitCode × CircuitCode)) :
    (ℕ × ℕ) × (CircuitCode × CircuitCode) :=
  let n := d.1.1
  let m := d.1.2
  let c₀ := d.2.1
  let c₁ := d.2.2
  let r := n + 1
  let m' := 1 + m
  let t := edCopyCount r
  let L := edHashLen r
  let W := t * m' + t * r
  let N := t * r + t * r + L * W + L
  let cFalse : CircuitCode := (constFalseCircuit r).code
  let cBit0 : CircuitCode := ([], [0])
  let cMix := xorMixBlockCode n m c₀ c₁
  let cZ₀ := Circuit.replicateCode r t (Circuit.appendCode r cFalse cMix)
  let cZ₁ := Circuit.replicateCode r t (Circuit.appendCode r cBit0 cMix)
  let cR₀ : CircuitCode := ([], (List.range (t * r)).map fun j => 0 + j)
  let cR₁ : CircuitCode := ([], (List.range (t * r)).map fun j => t * r + j)
  let cH : CircuitCode := ([], (List.range (L * W)).map fun j => (t * r + t * r) + j)
  let cU : CircuitCode := ([], (List.range L).map fun j => (t * r + t * r + L * W) + j)
  let cY₁ := Circuit.compCode N cZ₁ cR₁
  let cY₀ := Circuit.compCode N cZ₀ cR₀
  let cHash := Circuit.compCode N (linearHashCircuit L W).code
    (Circuit.appendCode N cH (Circuit.appendCode N cY₀ cR₁))
  ((N, t * m' + (L * W + L)),
    (Circuit.appendCode N cY₁ (Circuit.appendCode N cH cHash),
     Circuit.appendCode N cY₁ (Circuit.appendCode N cH cU)))

private theorem sdComplCoreRaw_eq (x : SDInstance) :
    sdComplCoreRaw ((x.inputs, x.outputs), (x.left.code, x.right.code)) =
      (((sdComplCore x).inputs, (sdComplCore x).outputs),
        ((sdComplCore x).left.code, (sdComplCore x).right.code)) := by
  have hwiring : ∀ (off len N : ℕ) (h : off + len ≤ N),
      (Circuit.wiring signature (finSlice off len N h)).code =
        (([] : List (Op × List ℕ)), (List.range len).map fun j => off + j) := fun off len N h =>
    Circuit.code_wiring_eq_map (σ := signature) (f := finSlice off len N h)
      (g := fun j => off + j) fun _ => rfl
  have hbit0 : (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin (x.inputs + 1)))).code =
      (([], [0]) : CircuitCode) := rfl
  dsimp only [sdComplCoreRaw, sdComplCore, mixCircuitZero, mixCircuitOne]
  simp only [Circuit.code_append, Circuit.code_replicate, Circuit.code_comp, xorMixBlockCode_code,
    hbit0, hwiring]

private theorem computable_sdComplCoreRaw :
    ComputableInPolyTime sdComplCoreRaw
      (encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode))
      (encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)) := by
  let eIn := encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
  have hn : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.1.1)
      eIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.1.2)
      eIn encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hc₀ : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.2.1)
      eIn Boolean.encCode := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc₁ : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.2.2)
      eIn Boolean.encCode := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.1.1 + 1)
      eIn encUnary := hn.unary_add' (.const 1)
  have hrb : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => d.1.1 + 1)
      eIn encNat := ComputableInPolyTime.unary_to_binary.comp hr
  have hm' : ComputableInPolyTime (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => 1 + d.1.2)
      eIn encUnary := (ComputableInPolyTime.const 1).unary_add' hm
  have ht : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => edCopyCount (d.1.1 + 1)) eIn encUnary := by
    have hr1 : ComputableInPolyTime
        (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => (d.1.1 + 1) + 1) eIn encUnary :=
      hr.unary_add' (.const 1)
    have hsq : ComputableInPolyTime
        (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => ((d.1.1 + 1) + 1) * ((d.1.1 + 1) + 1))
        eIn encUnary := hr1.unary_mul' hr1
    simpa only [edCopyCount, sq] using (ComputableInPolyTime.const 1024).unary_mul' hsq
  have htr : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => edCopyCount (d.1.1 + 1) * (d.1.1 + 1))
      eIn encUnary := ht.unary_mul' hr
  have htm' : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => edCopyCount (d.1.1 + 1) * (1 + d.1.2))
      eIn encUnary := ht.unary_mul' hm'
  have hL : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => edHashLen (d.1.1 + 1)) eIn encUnary :=
    htr.unary_sub' (ht.unary_div' (.const 2))
  have hW : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edCopyCount (d.1.1 + 1) * (1 + d.1.2) + edCopyCount (d.1.1 + 1) * (d.1.1 + 1))
      eIn encUnary := htm'.unary_add' htr
  have hLW : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edHashLen (d.1.1 + 1) * (edCopyCount (d.1.1 + 1) * (1 + d.1.2) +
          edCopyCount (d.1.1 + 1) * (d.1.1 + 1))) eIn encUnary := hL.unary_mul' hW
  have h2tr : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edCopyCount (d.1.1 + 1) * (d.1.1 + 1) + edCopyCount (d.1.1 + 1) * (d.1.1 + 1))
      eIn encUnary := htr.unary_add' htr
  have h2trLW : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edCopyCount (d.1.1 + 1) * (d.1.1 + 1) + edCopyCount (d.1.1 + 1) * (d.1.1 + 1) +
        edHashLen (d.1.1 + 1) * (edCopyCount (d.1.1 + 1) * (1 + d.1.2) +
          edCopyCount (d.1.1 + 1) * (d.1.1 + 1))) eIn encUnary := h2tr.unary_add' hLW
  have hN : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edCopyCount (d.1.1 + 1) * (d.1.1 + 1) + edCopyCount (d.1.1 + 1) * (d.1.1 + 1) +
        edHashLen (d.1.1 + 1) * (edCopyCount (d.1.1 + 1) * (1 + d.1.2) +
          edCopyCount (d.1.1 + 1) * (d.1.1 + 1)) + edHashLen (d.1.1 + 1))
      eIn encUnary := h2trLW.unary_add' hL
  have hNb : ComputableInPolyTime _ eIn encNat := ComputableInPolyTime.unary_to_binary.comp hN
  have hM : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        edCopyCount (d.1.1 + 1) * (1 + d.1.2) +
          (edHashLen (d.1.1 + 1) * (edCopyCount (d.1.1 + 1) * (1 + d.1.2) +
            edCopyCount (d.1.1 + 1) * (d.1.1 + 1)) + edHashLen (d.1.1 + 1)))
      eIn encUnary := htm'.unary_add' (hLW.unary_add' hL)
  have hslice : ∀ {off len : (ℕ × ℕ) × (CircuitCode × CircuitCode) → ℕ},
      ComputableInPolyTime off eIn encUnary → ComputableInPolyTime len eIn encUnary →
      ComputableInPolyTime
        (fun d => (([] : List (Op × List ℕ)), (List.range (len d)).map fun j => off d + j))
        eIn Boolean.encCode := by
    intro off len hoff hlen
    have hoffb := ComputableInPolyTime.unary_to_binary.comp hoff
    have hadd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (CircuitCode × CircuitCode)) × ℕ => off p.1 + p.2)
        (encPair eIn encUnary) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((hoffb.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
    exact (ComputableInPolyTime.const []).prod
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) hadd)
  have hcFalse : ComputableInPolyTime
      (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) => (constFalseCircuit (d.1.1 + 1)).code)
      eIn Boolean.encCode := by
    have h1 : Circuit.ComputableCircuitCode (fun d : (ℕ × ℕ) × (CircuitCode × CircuitCode) =>
        constFalseCircuit (d.1.1 + 1)) eIn Boolean.encOp := by
      unfold constFalseCircuit
      refine Circuit.computableCircuitCode_comp hrb (Circuit.computableCircuitCode_const _) ?_
      refine Circuit.computableCircuitCode_wiring (ComputableInPolyTime.const 0) ?_
      exact ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.const (encOut := encNat) (0 : ℕ)) fun q => Fin.elim0 q.2
    exact h1.computableInPolyTime
  have hcMix := computableInPolyTime_xorMixBlockCode hn hm hc₀ hc₁
  have hcZ₀ := Circuit.computableInPolyTime_replicateCode hrb ht
    (Circuit.computableInPolyTime_appendCode hrb hcFalse hcMix)
  have hcZ₁ := Circuit.computableInPolyTime_replicateCode hrb ht
    (Circuit.computableInPolyTime_appendCode hrb (ComputableInPolyTime.const ([], [0])) hcMix)
  have hcR₀ := hslice (ComputableInPolyTime.const 0) htr
  have hcR₁ := hslice htr htr
  have hcH := hslice h2tr hLW
  have hcU := hslice h2trLW hL
  have hcY₁ := Circuit.computableInPolyTime_compCode hNb hcZ₁ hcR₁
  have hcY₀ := Circuit.computableInPolyTime_compCode hNb hcZ₀ hcR₀
  have hcHash := Circuit.computableInPolyTime_compCode hNb
    (computable_linearHashCircuit_code hL hW)
    (Circuit.computableInPolyTime_appendCode hNb hcH
      (Circuit.computableInPolyTime_appendCode hNb hcY₀ hcR₁))
  have hcL := Circuit.computableInPolyTime_appendCode hNb hcY₁
    (Circuit.computableInPolyTime_appendCode hNb hcH hcHash)
  have hcR := Circuit.computableInPolyTime_appendCode hNb hcY₁
    (Circuit.computableInPolyTime_appendCode hNb hcH hcU)
  exact (hN.prod hM).prod (hcL.prod hcR)

/-! ### : Closure of `PromiseSZK` and `InSZK` under complement -/

/-- **Uniform polynomial-time reduction from `SDᶜ` to `SD`**, simultaneously yielding a raw-word
implementation `fRaw` and a typed `SDInstance` implementation `fInst`. -/
theorem exists_sdComplementReduction :
    ∃ (fInst : SDInstance → SDInstance) (fRaw : List Bool → List Bool),
      ComputableInPolyTime fInst encSDInstance encSDInstance ∧
      ComputableInPolyTime fRaw encBits encBits ∧
      (∀ x : SDInstance, fRaw (encSDInstance x) = encSDInstance (fInst x)) ∧
      (∀ x : SDInstance, x.distance ≤ 1 / 3 → 2 / 3 < (fInst x).distance) ∧
      (∀ x : SDInstance, 2 / 3 ≤ x.distance → (fInst x).distance < 1 / 3) := by
  obtain ⟨mPol, bPol, polRaw, _, hpolRaw_pt, hpolRaw_spec⟩ := exists_polarizeRaw
  let pol10 (x : SDInstance) : SDInstance :=
    x.polarize (mPol * (Nat.log 2 (10 + 1) + 1) - 1) (2 ^ (bPol * (Nat.log 2 (10 + 1) + 1))) 10
  let fInst (x : SDInstance) : SDInstance := sdComplCore (pol10 x)
  let fRaw (w : List Bool) : List Bool :=
    encPair (encPair encUnary encUnary) (encPair Boolean.encCode Boolean.encCode)
      (sdComplCoreRaw (decSDCode.decode (polRaw (w, 10))))
  have hfRaw_pt : ComputableInPolyTime fRaw encBits encBits := by
    have h1 : ComputableInPolyTime (fun w : List Bool => polRaw (w, 10)) encBits encBits :=
      hpolRaw_pt.comp (ComputableInPolyTime.id'.prod (.const 10))
    have h2 := computable_sdComplCoreRaw.comp (decSDCode.computableInPolyTime.comp h1)
    exact ComputableInPolyTime.of_enc_eq h2 fun _ => rfl
  have hagree : ∀ x : SDInstance, fRaw (encSDInstance x) = encSDInstance (fInst x) := fun x => by
    dsimp only [fRaw, fInst, pol10]
    rw [(hpolRaw_spec x 10).1, decSDCode_encSDInstance, sdComplCoreRaw_eq, encSDInstance_apply]
  have hfInst_pt : ComputableInPolyTime fInst encSDInstance encSDInstance :=
    ComputableInPolyTime.of_enc_eq (hfRaw_pt.comp (ComputableInPolyTime.of_eq fun _ => rfl))
      fun x => (hagree x).symm
  refine ⟨fInst, fRaw, hfInst_pt, hfRaw_pt, hagree, ?_, ?_⟩
  · intro x hle
    have hpol_le : (pol10 x).distance ≤ (1 / 2 : ℝ) ^ (10 + 1) := (hpolRaw_spec x 10).2.2 hle
    have hent : 9 / 10 ≤ PMF.entropy ((mixCircuitOne (pol10 x)).outputDist interpretation) -
        PMF.entropy ((mixCircuitZero (pol10 x)).outputDist interpretation) := by
      rw [entropy_mixCircuit_sub]
      have h1 := one_sub_dist_le_conditionalEntropy_mixObs
        ((pol10 x).left.outputDist interpretation) ((pol10 x).right.outputDist interpretation)
      have h2 : (1 / 2 : ℝ) ^ (10 + 1) ≤ 1 / 10 := by norm_num
      change 1 - (pol10 x).distance ≤ _ at h1
      linarith
    have hdist := distance_sdComplCore (pol10 x)
    rw [hdist]
    exact dist_edHash_far (by omega) _ _ hent
  · intro x hge
    have hpol_ge : 1 - (1 / 2 : ℝ) ^ (10 + 1) ≤ (pol10 x).distance := (hpolRaw_spec x 10).2.1 hge
    have hent : PMF.entropy ((mixCircuitOne (pol10 x)).outputDist interpretation) -
        PMF.entropy ((mixCircuitZero (pol10 x)).outputDist interpretation) ≤ 1 / 10 := by
      rw [entropy_mixCircuit_sub]
      have h1 := conditionalEntropy_mixObs_le
        ((pol10 x).left.outputDist interpretation) ((pol10 x).right.outputDist interpretation)
      change _ ≤ (2 * Real.sqrt ((1 - (pol10 x).distance) / 2) +
        (1 - (pol10 x).distance) / 2) / Real.log 2 at h1
      have hsmall : (1 - (pol10 x).distance) / 2 ≤ 1 / 4096 := by
        have : (1 / 2 : ℝ) ^ (10 + 1) = 1 / 2048 := by norm_num
        linarith
      have hsqrt : Real.sqrt ((1 - (pol10 x).distance) / 2) ≤ 1 / 64 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 64)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnum : 2 * Real.sqrt ((1 - (pol10 x).distance) / 2) +
          (1 - (pol10 x).distance) / 2 ≤ 1 / 20 := by linarith
      have hdiv : (2 * Real.sqrt ((1 - (pol10 x).distance) / 2) +
          (1 - (pol10 x).distance) / 2) / Real.log 2 ≤ (1 / 20) / (1 / 2) := by
        have hnn : 0 ≤ 2 * Real.sqrt ((1 - (pol10 x).distance) / 2) +
            (1 - (pol10 x).distance) / 2 := by
          have : 0 ≤ (1 - (pol10 x).distance) / 2 := by linarith [(pol10 x).distance_le_one]
          positivity
        calc (2 * Real.sqrt ((1 - (pol10 x).distance) / 2) +
                (1 - (pol10 x).distance) / 2) / Real.log 2
            ≤ (1 / 20) / Real.log 2 := div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ (1 / 20) / (1 / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog2.le
      linarith
    have hdist := distance_sdComplCore (pol10 x)
    rw [hdist]
    exact dist_edHash_close (by omega) _ _ hent

/-- Uniform `PromiseSZK` is closed under complement:
if a promise problem `X` lies in `Cslib.Complexity.PromiseSZK enc`, then so does `Xᶜ`. -/
theorem promiseSZK_compl {α : Type} {enc : α ↪ List Bool} {X : PromiseProblem α}
    (hX : X ∈ PromiseSZK enc) : Xᶜ ∈ PromiseSZK enc := by
  obtain ⟨fInst, _, hfInst_pt, _, _, hyes, hno⟩ := exists_sdComplementReduction
  rcases hX with ⟨g, hg_pt, hg_yes, hg_no⟩
  have hcompl : PromiseProblem.PolyTimeReducible enc encSDInstance Xᶜ
      (StatisticalDifference (2 / 3) (1 / 3))ᶜ := ⟨g, hg_pt, hg_no, hg_yes⟩
  have hsd_compl : PromiseProblem.PolyTimeReducible encSDInstance encSDInstance
      (StatisticalDifference (2 / 3) (1 / 3))ᶜ (StatisticalDifference (2 / 3) (1 / 3)) := by
    refine ⟨fInst, hfInst_pt, fun x hx => ?_, fun x hx => ?_⟩
    · change x ∈ (StatisticalDifference (2 / 3) (1 / 3)).no at hx
      rw [mem_no_statisticalDifference (by norm_num)] at hx
      exact (hyes x hx).le
    · change x ∈ (StatisticalDifference (2 / 3) (1 / 3)).yes at hx
      rw [mem_yes_statisticalDifference] at hx
      rw [mem_no_statisticalDifference (by norm_num)]
      exact (hno x hx).le
  exact hcompl.trans hsd_compl

/-- Uniform `SZK` is closed under complementation: if `A ∈ SZK enc`, then `Aᶜ ∈ SZK enc`. -/
theorem szk_compl {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ SZK enc) : Aᶜ ∈ SZK enc := by
  have hc := promiseSZK_compl hA
  change (PromiseProblem.ofSet A)ᶜ ∈ PromiseSZK enc at hc
  have heq : (PromiseProblem.ofSet A)ᶜ = PromiseProblem.ofSet Aᶜ := by
    ext x <;> simp [PromiseProblem.ofSet]
  rwa [heq] at hc

end CslibFrontier.Computability.Complexity.SZK
