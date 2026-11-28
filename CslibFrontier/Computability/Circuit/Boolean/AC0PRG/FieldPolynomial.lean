module

public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.Restriction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Binary-Field Polynomial Evaluation and Bounded-Independence Generators

This module formalizes constant-depth unbounded-fan-in (`AC⁰`) circuits for radix-`B` parity,
constant-depth evaluation of degree-`< k` polynomials over the binary finite field
`BinaryField n ≅ 𝔽_{2^n}` with top-level `AND` gates, and the `k`-wise independent Boolean-function
and truth-table distributions induced by the least significant bit of a random degree-`< k`
polynomial over `BinaryField n`.

## Main definitions

* `CslibFrontier.Circuit.parityBit`: parity (`𝔽₂`-sum) of `m` Boolean values together with a boolean
  offset.
* `CslibFrontier.Circuit.evalPolyExp`, `CslibFrontier.Circuit.evalPolyBitSize`,
  `CslibFrontier.Circuit.evalPolySize`: explicit gate-count bounds for constant-depth binary-field
  polynomial evaluation in depth `c₁ + c₂ + 2`.
* `CslibFrontier.Circuit.evalPolyBits`: bit-level evaluation map sending `k` field-coefficient bit
  strings and an evaluation point `y : BitString n` to the `n`-bit representation of
  `∑ i : Fin k, a_i * y^i` in `BinaryField n`.
* `CslibFrontier.Circuit.lsbField`, `CslibFrontier.Circuit.polyEvalBitString`,
  `CslibFrontier.Circuit.lsbPolyDist`, `CslibFrontier.Circuit.lsbPolyTruthTableDist`:
  least-significant-bit
  polynomial evaluation and the resulting uniform-seed distributions on `BooleanFunction n` and
  `BitString (2 ^ n)`.

## Main results

* `CslibFrontier.Circuit.hasTopAnd_comp_junta`: composing any `B`-variable Boolean function with `B`
  bidirectional `HasTopAnd N d₀ S₀` inputs yields `HasTopAnd N (d₀ + 1) (2 ^ (2 * B + 1) * S₀)`.
* `CslibFrontier.Circuit.exists_parity_hasTopAnd`: radix-`B` `c`-round parity circuits with
`HasTopAnd`
  in depth `c + 1` and size `2 ^ (c * (2 * B + 1) + 1)`.
* `CslibFrontier.Circuit.exists_evalPoly_hasTopAnd`,
`CslibFrontier.Circuit.exists_evalPoly_circuit`:
  constant-depth (`c₁ + c₂ + 2`) evaluation of degree-`< k` polynomials over `BinaryField n` via
  Frobenius linearity and Lagrange interpolation over an extension field `BinaryField m`, with all
  output gates being `AND` gates.
* `CslibFrontier.Circuit.polyEvalBitString_mem_ac0SizeFunctions`: every function in the support of
  `lsbPolyDist` is computed in depth `c₁ + c₂ + 2` and size `evalPolyBitSize n k c₁ c₂`.
* `CslibFrontier.Circuit.isKWiseIndependent_lsbPolyDist`,
  `CslibFrontier.Circuit.isKWiseIndependent_lsbPolyTruthTableDist`: `k`-wise independence of
  `lsbPolyDist` and `lsbPolyTruthTableDist`.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset Polynomial
open scoped BigOperators

/-! ### Top-`AND` composition with arbitrary `B`-juntas and radix-`B` parity circuits -/

/-- Monotonicity of `HasTopAnd` in both target depth (for `1 ≤ d`) and size. -/
theorem HasTopAnd.mono {N d d' S S' : ℕ} (hd : d ≤ d') (hS : S ≤ S') {f : BooleanFunction N}
    (hf : HasTopAnd N d S f) : HasTopAnd N d' S' f := by
  obtain ⟨m, sub, hev, hsubd, hsubs⟩ := hasTopAnd_iff.1 hf
  exact hasTopAnd_iff.2 ⟨m, sub, hev, hsubd.trans (Nat.sub_le_sub_right hd 1), hsubs.trans hS⟩

/-- Every constant Boolean function on `N ≥ 1` variables satisfies `HasTopAnd N d S` whenever
`1 ≤ d` and `2 ≤ S`. -/
theorem hasTopAnd_const {N d S : ℕ} (hN : 1 ≤ N) (_hd : 1 ≤ d) (hS : 2 ≤ S) (b : Bool) :
    HasTopAnd N d S (fun _ => b) := by
  rw [hasTopAnd_iff]
  cases b with
  | true =>
    refine ⟨0, Circuit.wiring Unbounded.signature Fin.elim0, fun _ => by simp, ?_, ?_⟩
    · rw [Circuit.depthWith_wiring]; exact Nat.zero_le _
    · simp only [Circuit.size_wiring]; omega
  | false =>
    let i₀ : Fin N := ⟨0, hN⟩
    let c₀ : Circuit Unbounded.signature N 1 := Circuit.wiring Unbounded.signature fun _ => i₀
    let c₁ : Circuit Unbounded.signature N 1 :=
      Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i₀
    refine ⟨1 + 1, c₀.append c₁, fun x => ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, iff_false]
      intro hall
      have h0 := hall (Fin.castAdd 1 (0 : Fin 1))
      rw [Circuit.eval_append, Fin.append_left] at h0
      have h0' : x i₀ = true := by simpa [c₀] using h0
      have h1 := hall (Fin.natAdd 1 (0 : Fin 1))
      rw [Circuit.eval_append, Fin.append_right] at h1
      have h1' : (!x i₀) = true := by simpa [c₁, Circuit.eval_oneGate] using h1
      rw [h0'] at h1'
      exact Bool.false_ne_true h1'
    · refine (Circuit.depthWith_append_le _ _ _).trans (max_le ?_ ?_)
      · rw [Circuit.depthWith_wiring]; exact Nat.zero_le _
      · simp [c₁, Circuit.depthWith_oneGate]
    · simp only [c₀, c₁, Circuit.size_append, Circuit.size_wiring, Circuit.size_oneGate]
      omega

/-- Every literal `(fun x => x i == pol)` satisfies `HasTopAnd N d S` whenever `1 ≤ d` and
`2 ≤ S`. -/
theorem hasTopAnd_proj_beq {N d S : ℕ} (_hd : 1 ≤ d) (hS : 2 ≤ S) (i : Fin N) (pol : Bool) :
    HasTopAnd N d S (fun x => x i == pol) := by
  rw [hasTopAnd_iff]
  cases pol with
  | true =>
    refine ⟨1, Circuit.wiring Unbounded.signature fun _ => i, fun x => ?_, ?_, ?_⟩
    · simp
    · rw [Circuit.depthWith_wiring]; exact Nat.zero_le _
    · simp only [Circuit.size_wiring]; omega
  | false =>
    let sub : Circuit Unbounded.signature N 1 :=
      Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i
    refine ⟨1, sub, fun x => ?_, ?_, ?_⟩
    · simp [sub, Circuit.eval_oneGate]
    · simp [sub, Circuit.depthWith_oneGate]
    · simp only [sub, Circuit.size_oneGate]; omega

private theorem step_size_bound (B S₀ : ℕ) (hS₀ : 2 ≤ S₀) :
    2 ^ B * (B * S₀ + 2) + 1 ≤ 2 ^ (2 * B + 1) * S₀ := by
  cases B with
  | zero => simp; omega
  | succ b =>
    have hb_pow : b + 3 ≤ 2 ^ (b + 2) := by
      induction b with
      | zero => decide
      | succ k ih =>
        have hk : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by decide)
        calc k + 1 + 3 = (k + 3) + 1 := by omega
          _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := Nat.add_le_add ih hk
          _ = 2 ^ (k + 1 + 2) := by rw [Nat.pow_succ]; ring
    have hpow_pos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ 2 (by decide)
    calc 2 ^ (b + 1) * ((b + 1) * S₀ + 2) + 1
        ≤ 2 ^ (b + 1) * ((b + 1) * S₀ + S₀) + 2 ^ (b + 1) * S₀ := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS₀ _)) ?_
          calc 1 ≤ 1 * 2 := by omega
            _ ≤ 2 ^ (b + 1) * S₀ := Nat.mul_le_mul hpow_pos hS₀
      _ = (b + 3) * 2 ^ (b + 1) * S₀ := by ring
      _ ≤ 2 ^ (b + 2) * 2 ^ (b + 1) * S₀ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb_pow)
      _ = 2 ^ (2 * (b + 1) + 1) * S₀ := by
          rw [← Nat.pow_add]
          have hexp : b + 2 + (b + 1) = 2 * (b + 1) + 1 := by omega
          rw [hexp]

/-- **Top-`AND` Composition with an Arbitrary `B`-Junta**:
If `1 ≤ d₀`, `2 ≤ S₀`, and `gs : Fin B → BooleanFunction N` is a tuple of `B` functions such that
both polarities `x ↦ gs j x == true` and `x ↦ gs j x == false` satisfy `HasTopAnd N d₀ S₀`, then
for every `h : BitString B → Bool`, the composite `x ↦ h (fun j => gs j x)` satisfies
`HasTopAnd N (d₀ + 1) (2 ^ (2 * B + 1) * S₀)` via its canonical `B`-literal CNF expansion. -/
theorem hasTopAnd_comp_junta {N B d₀ S₀ : ℕ} (hd₀ : 1 ≤ d₀) (hS₀ : 2 ≤ S₀)
    (gs : Fin B → BooleanFunction N)
    (hgs : ∀ (j : Fin B) (b : Bool), HasTopAnd N d₀ S₀ (fun x => gs j x == b))
    (h : BitString B → Bool) :
    HasTopAnd N (d₀ + 1) (2 ^ (2 * B + 1) * S₀) (fun x => h (fun j => gs j x)) := by
  classical
  let falses : List (BitString B) := (Finset.univ.filter fun α : BitString B => h α = false).toList
  have hfalses_len : falses.length ≤ 2 ^ B := by
    rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hclause (α : BitString B) :
      ∃ N_α : Circuit Unbounded.signature N 1,
        (∀ x, N_α.eval Unbounded.interpretation x 0 = !(decide (∀ j : Fin B, gs j x = α j))) ∧
        N_α.depthWith Unbounded.andOrCost ≤ d₀ ∧
        N_α.size ≤ B * S₀ + 2 := by
    have hm := exists_and_merge_circuit hd₀ (fun j x => gs j x == α j) (fun j => hgs j (α j))
    obtain ⟨C_α, hC_comp, hC_d, hC_s⟩ := mem_ac0SizeFunctions_iff.1 (hm.mem_ac0SizeFunctions hd₀)
    let notC : Circuit Unbounded.signature 1 1 :=
      Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0
    refine ⟨notC.comp C_α, fun x => ?_, ?_, ?_⟩
    · have hCx : C_α.eval Unbounded.interpretation x 0 =
          decide (∀ j : Fin B, (gs j x == α j) = true) :=
        congrFun (hC_comp x) 0
      simp [notC, Circuit.eval_comp, Circuit.eval_oneGate, hCx, beq_iff_eq]
    · calc (notC.comp C_α).depthWith Unbounded.andOrCost
          ≤ notC.depthWith Unbounded.andOrCost + C_α.depthWith Unbounded.andOrCost :=
            Circuit.depthWith_comp_le _ _ _
        _ ≤ 0 + d₀ := Nat.add_le_add (by simp [notC, Circuit.depthWith_oneGate]) hC_d
        _ = d₀ := Nat.zero_add d₀
    · rw [Circuit.size_comp]
      simp only [notC, Circuit.size_oneGate]
      omega
  choose N_cl hN_ev hN_d hN_s using hclause
  have hstack : ∀ L : List (BitString B),
      ∃ sub : Circuit Unbounded.signature N L.length,
        (∀ x, (∀ o : Fin L.length, sub.eval Unbounded.interpretation x o = true) ↔
          ∀ α ∈ L, ¬ ∀ j : Fin B, gs j x = α j) ∧
        sub.depthWith Unbounded.andOrCost ≤ d₀ ∧
        sub.size ≤ L.length * (B * S₀ + 2) := by
    intro L
    induction L with
    | nil =>
      refine ⟨Circuit.wiring Unbounded.signature Fin.elim0, fun _ => by simp, ?_, by simp⟩
      exact (Circuit.depthWith_wiring _ _).trans_le (Nat.zero_le _)
    | cons α tl ih =>
      obtain ⟨sub_tl, htl_ev, htl_d, htl_s⟩ := ih
      let sub' : Circuit Unbounded.signature N (1 + tl.length) := (N_cl α).append sub_tl
      have hlen_o (o : Fin (α :: tl).length) : o.val < 1 + tl.length := by
        have ho := o.isLt; simp at ho; omega
      have hlen_j (j : Fin (1 + tl.length)) : j.val < (α :: tl).length := by
        have hj := j.isLt; simp; omega
      let castLen : Circuit Unbounded.signature N (α :: tl).length :=
        { program := sub'.program
          outputs := fun o => sub'.outputs ⟨o.val, hlen_o o⟩ }
      have hcast_ev (x : BitString N) (o : Fin (α :: tl).length) :
          castLen.eval Unbounded.interpretation x o =
            sub'.eval Unbounded.interpretation x ⟨o.val, hlen_o o⟩ := rfl
      refine ⟨castLen, fun x => ?_, ?_, ?_⟩
      · have heq : (∀ o : Fin (α :: tl).length, castLen.eval Unbounded.interpretation x o = true) ↔
            (N_cl α).eval Unbounded.interpretation x 0 = true ∧
              ∀ o : Fin tl.length, sub_tl.eval Unbounded.interpretation x o = true := by
          simp_rw [hcast_ev]
          constructor
          · intro hall
            refine ⟨?_, fun o => ?_⟩
            · have h0 := hall ⟨0, by simp⟩
              have hidx : (⟨0, hlen_o ⟨0, by simp⟩⟩ : Fin (1 + tl.length)) =
                  Fin.castAdd tl.length 0 := Fin.ext rfl
              simpa [sub', hidx, Circuit.eval_append, Fin.append_left] using h0
            · have ho := hall ⟨1 + o.val, by simp; omega⟩
              have hidx : (⟨1 + o.val, hlen_o ⟨1 + o.val, by simp; omega⟩⟩ : Fin (1 + tl.length)) =
                  Fin.natAdd 1 o := Fin.ext rfl
              simpa [sub', hidx, Circuit.eval_append, Fin.append_right] using ho
          · rintro ⟨h0, hrest⟩ o
            by_cases ho0 : o.val = 0
            · have hidx : (⟨o.val, hlen_o o⟩ : Fin (1 + tl.length)) =
                  Fin.castAdd tl.length 0 := Fin.ext ho0
              simpa [sub', hidx, Circuit.eval_append, Fin.append_left] using h0
            · let o' : Fin tl.length := ⟨o.val - 1, by have := hlen_o o; omega⟩
              have hidx : (⟨o.val, hlen_o o⟩ : Fin (1 + tl.length)) =
                  Fin.natAdd 1 o' := Fin.ext (by simp [o']; omega)
              simpa [sub', hidx, Circuit.eval_append, Fin.append_right] using hrest o'
        rw [heq, hN_ev α x, htl_ev x, List.forall_mem_cons]
        simp
      · have hd' : castLen.depthWith Unbounded.andOrCost = sub'.depthWith Unbounded.andOrCost := by
          simp only [Circuit.depthWith_eq_sup, castLen]
          apply le_antisymm
          · exact Finset.sup_le fun o _ => Finset.le_sup (f := fun j : Fin (1 + tl.length) =>
              sub'.program.wireDepthsWith Unbounded.andOrCost (sub'.outputs j))
              (mem_univ ⟨o.val, hlen_o o⟩)
          · exact Finset.sup_le fun j _ => Finset.le_sup (f := fun o : Fin (α :: tl).length =>
              sub'.program.wireDepthsWith Unbounded.andOrCost (castLen.outputs o))
              (mem_univ ⟨j.val, hlen_j j⟩)
        rw [hd']
        exact (Circuit.depthWith_append_le _ _ _).trans (max_le (hN_d α) htl_d)
      · change ((N_cl α).append sub_tl).size ≤ (tl.length + 1) * (B * S₀ + 2)
        rw [Circuit.size_append]
        calc (N_cl α).size + sub_tl.size
            ≤ (B * S₀ + 2) + tl.length * (B * S₀ + 2) := Nat.add_le_add (hN_s α) htl_s
          _ = (tl.length + 1) * (B * S₀ + 2) := by ring
  obtain ⟨sub, hsub_ev, hsub_d, hsub_s⟩ := hstack falses
  rw [hasTopAnd_iff]
  refine ⟨falses.length, sub, fun x => ?_, by simpa using hsub_d, ?_⟩
  · rw [hsub_ev x]
    simp only [falses, Finset.mem_toList, mem_filter, mem_univ, true_and]
    constructor
    · intro hall
      by_contra hfalse
      rw [Bool.not_eq_true] at hfalse
      exact hall (fun j => gs j x) hfalse fun _ => rfl
    · intro htrue α hα heq
      have hgx : (fun j => gs j x) = α := funext heq
      rw [hgx, hα] at htrue
      exact Bool.false_ne_true htrue
  · calc sub.size + 1 ≤ falses.length * (B * S₀ + 2) + 1 := Nat.add_le_add_right hsub_s 1
      _ ≤ 2 ^ B * (B * S₀ + 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hfalses_len) 1
      _ ≤ 2 ^ (2 * B + 1) * S₀ := step_size_bound B S₀ hS₀

/-- Parity (`𝔽₂`-sum) of `m` Boolean values XORed with a boolean offset `offset`. -/
def parityBit {m : ℕ} (z : Fin m → Bool) (offset : Bool) : Bool :=
  bitEquiv ((∑ i : Fin m, bitEquiv.symm (z i)) + bitEquiv.symm offset)

private theorem parityBit_block_split {B q m : ℕ} (hm : m ≤ B * q) (z : Fin m → Bool)
    (offset : Bool) :
    parityBit z offset =
      parityBit (fun a : Fin B =>
        parityBit (fun b : Fin q =>
          if h : (finProdFinEquiv (a, b)).val < m then z ⟨(finProdFinEquiv (a, b)).val, h⟩
          else false) false) offset := by
  simp only [parityBit, bitEquiv.symm_apply_apply, bitEquiv_symm_false, add_zero]
  congr 1
  congr 1
  let e := finProdFinEquiv (m := B) (n := q)
  have hsum : (∑ a : Fin B, ∑ b : Fin q,
      bitEquiv.symm (if h : (e (a, b)).val < m then z ⟨(e (a, b)).val, h⟩ else false)) =
      ∑ k : Fin (B * q),
        bitEquiv.symm (if h : k.val < m then z ⟨k.val, h⟩ else false) := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin B × Fin q =>
      bitEquiv.symm (if h : (e p).val < m then z ⟨(e p).val, h⟩ else false))]
    exact e.sum_comp (fun k : Fin (B * q) =>
      bitEquiv.symm (if h : k.val < m then z ⟨k.val, h⟩ else false))
  rw [hsum]
  let emb : Fin m ↪ Fin (B * q) := ⟨fun i => ⟨i.val, i.isLt.trans_le hm⟩,
    fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hmap : (∑ i : Fin m, bitEquiv.symm (z i)) =
      ∑ k ∈ univ.map emb,
        bitEquiv.symm (if h : k.val < m then z ⟨k.val, h⟩ else false) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    change bitEquiv.symm (z i) =
      bitEquiv.symm (if h : i.val < m then z ⟨i.val, h⟩ else false)
    simp [i.isLt]
  rw [hmap]
  refine Finset.sum_subset (subset_univ _) fun k _ hk => ?_
  have hnot : ¬ k.val < m := fun hlt => hk (mem_map.2 ⟨⟨k.val, hlt⟩, mem_univ _, rfl⟩)
  simp [hnot]

/-- **Radix-`B` Constant-Depth Parity Circuits with Top `AND` Gates**:
Given `1 ≤ d₀`, `2 ≤ S₀`, radix `B`, round count `c`, and `m ≤ B ^ c` functions
`fs : Fin m → BooleanFunction N` whose positive and negative polarities satisfy
`HasTopAnd N d₀ S₀` (with `1 ≤ N`), both polarities of `x ↦ parityBit (fun i => fs i x) offset`
satisfy `HasTopAnd N (d₀ + c) (2 ^ (c * (2 * B + 1)) * S₀)`. -/
theorem exists_parity_hasTopAnd_of_atoms {N B c d₀ S₀ m : ℕ} (hN : 1 ≤ N)
    (hd₀ : 1 ≤ d₀) (hS₀ : 2 ≤ S₀) (hm : m ≤ B ^ c)
    (fs : Fin m → BooleanFunction N)
    (hfs : ∀ (i : Fin m) (b : Bool), HasTopAnd N d₀ S₀ (fun x => fs i x == b))
    (offset pol : Bool) :
    HasTopAnd N (d₀ + c) (2 ^ (c * (2 * B + 1)) * S₀)
      (fun x => parityBit (fun i => fs i x) offset == pol) := by
  induction c generalizing m offset pol with
  | zero =>
    simp only [Nat.pow_zero] at hm
    interval_cases m
    · simp only [Nat.add_zero, Nat.zero_mul, Nat.pow_zero, one_mul]
      exact hasTopAnd_const hN hd₀ hS₀ (parityBit Fin.elim0 offset == pol)
    · simp only [Nat.add_zero, Nat.zero_mul, Nat.pow_zero, one_mul]
      have h1 : ∀ x, (parityBit (fun i : Fin 1 => fs i x) offset == pol) =
          (fs 0 x == (offset != pol)) := by
        intro x
        simp only [parityBit, Fin.sum_univ_one]
        cases fs 0 x <;> cases offset <;> cases pol <;> decide
      simp_rw [h1]
      exact hfs 0 (offset != pol)
  | succ c ih =>
    have hm' : m ≤ B * B ^ c := by simpa [Nat.pow_succ'] using hm
    let blockFn (a : Fin B) : BooleanFunction N := fun x =>
      parityBit (fun b : Fin (B ^ c) =>
        if h : (finProdFinEquiv (a, b)).val < m then
          fs ⟨(finProdFinEquiv (a, b)).val, h⟩ x
        else false) false
    have hblock (a : Fin B) (b : Bool) :
        HasTopAnd N (d₀ + c) (2 ^ (c * (2 * B + 1)) * S₀) (fun x => blockFn a x == b) := by
      have hih := ih le_rfl (fun u => if h : (finProdFinEquiv (a, u)).val < m then
          fs ⟨(finProdFinEquiv (a, u)).val, h⟩ else fun _ => false) (fun u bu => by
        by_cases hlt : (finProdFinEquiv (a, u)).val < m
        · have heq : (fun x => (if h : (finProdFinEquiv (a, u)).val < m then
              fs ⟨(finProdFinEquiv (a, u)).val, h⟩ else fun _ => false) x == bu) =
              fun x => fs ⟨(finProdFinEquiv (a, u)).val, hlt⟩ x == bu := by
            funext x; rw [dite_eq_left hlt]
          rw [heq]; exact hfs ⟨(finProdFinEquiv (a, u)).val, hlt⟩ bu
        · have heq : (fun x => (if h : (finProdFinEquiv (a, u)).val < m then
              fs ⟨(finProdFinEquiv (a, u)).val, h⟩ else fun _ => false) x == bu) =
              fun _ => (false == bu) := by
            funext x; rw [dite_eq_right hlt]
          rw [heq]; exact hasTopAnd_const hN hd₀ hS₀ (false == bu)) false b
      have hfn_eq : (fun x => parityBit (fun u : Fin (B ^ c) =>
          (if h : (finProdFinEquiv (a, u)).val < m then
            fs ⟨(finProdFinEquiv (a, u)).val, h⟩
          else fun _ => false) x) false == b) = fun x => blockFn a x == b := by
        funext x; congr 2; funext u; split_ifs <;> rfl
      rwa [hfn_eq] at hih
    have hS_step : 2 ≤ 2 ^ (c * (2 * B + 1)) * S₀ := by
      have hp : 1 ≤ 2 ^ (c * (2 * B + 1)) := Nat.one_le_pow _ 2 (by decide)
      calc 2 = 1 * 2 := by omega
        _ ≤ 2 ^ (c * (2 * B + 1)) * S₀ := Nat.mul_le_mul hp hS₀
    have htop := hasTopAnd_comp_junta (by omega : 1 ≤ d₀ + c) hS_step blockFn hblock
      (fun α => parityBit α offset == pol)
    have heq_fn : (fun x => parityBit (fun a => blockFn a x) offset == pol) =
        fun x => parityBit (fun i => fs i x) offset == pol := by
      funext x
      rw [← parityBit_block_split hm' (fun i => fs i x) offset]
    rw [heq_fn] at htop
    have hd_eq : d₀ + c + 1 = d₀ + (c + 1) := by omega
    have hS_eq : 2 ^ (2 * B + 1) * (2 ^ (c * (2 * B + 1)) * S₀) =
        2 ^ ((c + 1) * (2 * B + 1)) * S₀ := by
      rw [← mul_assoc, ← Nat.pow_add]
      have hexp : 2 * B + 1 + c * (2 * B + 1) = (c + 1) * (2 * B + 1) := by ring
      rw [hexp]
    rw [hd_eq, hS_eq] at htop
    exact htop

/-- Radix-`B` `c`-round parity of `m ≤ B ^ c` input-literal/constant atoms on `BitString N`
(`1 ≤ N`) satisfies `HasTopAnd N (c + 1) (2 ^ (c * (2 * B + 1) + 1))`. -/
theorem exists_parity_hasTopAnd {N B c m : ℕ} (hN : 1 ≤ N) (hm : m ≤ B ^ c)
    (atoms : Fin m → Fin N ⊕ Bool) (offset pol : Bool) :
    HasTopAnd N (c + 1) (2 ^ (c * (2 * B + 1) + 1))
      (fun x => parityBit (fun i => match atoms i with
        | .inl idx => x idx
        | .inr b => b) offset == pol) := by
  have h := exists_parity_hasTopAnd_of_atoms hN (le_refl 1) (le_refl 2) hm
    (fun i x => match atoms i with | .inl idx => x idx | .inr b => b)
    (fun i b => by
      cases atoms i with
      | inl idx => exact hasTopAnd_proj_beq (le_refl 1) (le_refl 2) idx b
      | inr c => exact hasTopAnd_const hN (le_refl 1) (le_refl 2) (c == b))
    offset pol
  have hd_eq : 1 + c = c + 1 := Nat.add_comm 1 c
  have hS_eq : 2 ^ (c * (2 * B + 1)) * 2 = 2 ^ (c * (2 * B + 1) + 1) := (Nat.pow_succ _ _).symm
  rwa [hd_eq, hS_eq] at h

/-! ### Multi-output circuit assembly with top-level `AND` gates -/

/-- Assembling `M` functions each satisfying `HasTopAnd N d S` (`1 ≤ d`) into a single `M`-output
circuit of AND/OR depth at most `d`, size at most `M * S`, and with every output wire driven by an
`AND` gate. -/
theorem exists_multiOutput_of_hasTopAnd {N M d S : ℕ} (hd : 1 ≤ d)
    (fs : Fin M → BooleanFunction N)
    (hfs : ∀ j : Fin M, HasTopAnd N d S (fs j)) :
    ∃ C : Circuit Unbounded.signature N M,
      C.Computes Unbounded.interpretation (fun x j => fs j x) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      C.size ≤ M * S ∧
      ∀ j : Fin M, ∃ (g : Fin C.size) (a : ℕ),
        C.outputs j = .gate g ∧ (C.program.lines g).op = .and a := by
  choose ms subs hev hsubd hsubs using fun j => hasTopAnd_iff.1 (hfs j)
  have hcomb : ∀ r : ℕ, (hr : r ≤ M) →
      ∃ (tot : ℕ) (comb : Circuit Unbounded.signature N tot)
        (off : (i : Fin r) → Fin (ms ⟨i.val, i.isLt.trans_le hr⟩) → Fin tot),
        (∀ (x : BitString N) (i : Fin r) (u : Fin (ms ⟨i.val, i.isLt.trans_le hr⟩)),
          comb.eval Unbounded.interpretation x (off i u) =
            (subs ⟨i.val, i.isLt.trans_le hr⟩).eval Unbounded.interpretation x u) ∧
        comb.depthWith Unbounded.andOrCost ≤ d - 1 ∧
        comb.size + r ≤ r * S := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, Circuit.wiring Unbounded.signature Fin.elim0, fun i => i.elim0,
        fun _ i => i.elim0, ?_, by simp⟩
      exact (Circuit.depthWith_wiring _ _).trans_le (Nat.zero_le _)
    | succ r ih =>
      intro hr
      obtain ⟨tot, comb, off, hoff_ev, hcomb_d, hcomb_s⟩ := ih (by omega)
      let il : Fin M := ⟨r, hr⟩
      let comb' := comb.append (subs il)
      refine ⟨tot + ms il, comb',
        Fin.lastCases (fun u => Fin.natAdd tot u)
          (fun i' u => Fin.castAdd (ms il) (off i' u)),
        fun x i u => ?_, ?_, ?_⟩
      · refine Fin.lastCases (fun u => ?_) (fun i' u => ?_) i u
        · simp [comb', il, Fin.lastCases_last, Circuit.eval_append]
        · simp [comb', Fin.lastCases_castSucc, Circuit.eval_append, hoff_ev x i' u]
      · exact (Circuit.depthWith_append_le _ _ _).trans (max_le hcomb_d (hsubd il))
      · rw [Circuit.size_append]
        have hsl := hsubs il
        calc comb.size + (subs il).size + (r + 1)
            = (comb.size + r) + ((subs il).size + 1) := by omega
          _ ≤ r * S + S := Nat.add_le_add hcomb_s hsl
          _ = (r + 1) * S := by ring
  obtain ⟨tot, comb, off, hoff_ev, hcomb_d, hcomb_s⟩ := hcomb M le_rfl
  have hadd_ands : ∀ r : ℕ, (hr : r ≤ M) →
      ∃ (P : Program Unbounded.signature N (comb.size + r))
        (outG : Fin r → Fin (comb.size + r)),
        (∀ w : Wire N comb.size,
          P.wireDepthsWith Unbounded.andOrCost (Wire.castAdd r w) =
            comb.program.wireDepthsWith Unbounded.andOrCost w) ∧
        (∀ (x : BitString N) (w : Wire N comb.size),
          P.trace Unbounded.interpretation x (Wire.castAdd r w) =
            comb.program.trace Unbounded.interpretation x w) ∧
        (∀ i : Fin r,
          P.wireDepthsWith Unbounded.andOrCost (.gate (outG i)) ≤ d ∧
          (∀ x : BitString N,
            P.trace Unbounded.interpretation x (.gate (outG i)) =
              fs ⟨i.val, i.isLt.trans_le hr⟩ x) ∧
          (P.lines (outG i)).op = .and (ms ⟨i.val, i.isLt.trans_le hr⟩)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hcast0 : ∀ w : Wire N comb.size, Wire.castAdd 0 w = w := fun
        | .input _ => rfl
        | .gate _ => rfl
      refine ⟨comb.program, Fin.elim0, fun w => by rw [hcast0], fun x w => by rw [hcast0],
        fun i => i.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨P, outG, hP_d, hP_tr, hP_out⟩ := ih (by omega)
      let il : Fin M := ⟨r, hr⟩
      let line : Line Unbounded.signature N (comb.size + r) :=
        ⟨.and (ms il), fun u => Wire.castAdd r (comb.outputs (off il u))⟩
      let P' : Program Unbounded.signature N (comb.size + (r + 1)) := P.gate line
      have hcast_step (w : Wire N comb.size) :
          Wire.castAdd (r + 1) w = (Wire.castAdd r w).castSucc := by
        cases w <;> rfl
      refine ⟨P', Fin.lastCases (Fin.last (comb.size + r)) (fun i' => (outG i').castSucc),
        fun w => ?_, fun x w => ?_, fun i => ?_⟩
      · rw [hcast_step w, Program.wireDepthsWith_gate_castSucc, hP_d w]
      · rw [hcast_step w]
        simpa [P'] using hP_tr x w
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [Fin.lastCases_last]
          refine ⟨?_, ?_, ?_⟩
          · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
              Line.depthWith_eq_sup]
            have hsup : (Finset.univ.sup fun u =>
                P.wireDepthsWith Unbounded.andOrCost (line.wires u)) ≤ d - 1 := by
              refine Finset.sup_le fun u _ => ?_
              simp only [line, hP_d]
              exact (Circuit.wireDepthsWith_outputs_le_depthWith _ comb _).trans hcomb_d
            have hcost : Unbounded.andOrCost line.op = 1 := rfl
            omega
          · intro x
            rw [P.trace_gate_last line Unbounded.interpretation x, Bool.eq_iff_iff]
            simp only [line, Unbounded.interpretation_and, decide_eq_true_iff, hP_tr]
            have heq_u (u : Fin (ms il)) :
                comb.program.trace Unbounded.interpretation x (comb.outputs (off il u)) =
                  (subs il).eval Unbounded.interpretation x u := hoff_ev x il u
            simp_rw [heq_u]
            exact hev il x
          · rw [Program.lines_gate_last]; rfl
        · simp only [Fin.lastCases_castSucc]
          obtain ⟨hi_d, hi_tr, hi_op⟩ := hP_out i'
          refine ⟨?_, fun x => ?_, ?_⟩
          · simpa [P', Wire.Renaming.castSucc_apply, Program.wireDepthsWith_gate_castSucc]
              using hi_d
          · simpa [P', Wire.Renaming.castSucc_apply] using hi_tr x
          · simp [P', Program.lines_gate_castSucc, Line.mapWires, hi_op]
  obtain ⟨P, outG, _, _, hP_out⟩ := hadd_ands M le_rfl
  refine ⟨⟨P, fun j => .gate (outG j)⟩, fun x => funext fun j => (hP_out j).2.1 x,
    (Circuit.depthWith_le_iff _ _).2 fun j => (hP_out j).1, hcomb_s,
    fun j => ⟨outG j, ms j, rfl, (hP_out j).2.2⟩⟩

/-! ### Constant-depth `BinaryField n` polynomial evaluation via Frobenius and Lagrange -/

/-- Exponent budget for single-output-bit constant-depth degree-`< k` polynomial evaluation over
`BinaryField n` with radix parameters `c₁, c₂`. -/
def evalPolyExp (n k c₁ c₂ : ℕ) : ℕ :=
  let t := Nat.log 2 k + 2
  let D := (n - 1) * t
  let m := Nat.log 2 (D + 1) + 1
  let B₁ := Nat.nthRoot c₁ (k * (D + 1)) + 1
  let B₂ := Nat.nthRoot c₂ n + 1
  c₁ * (2 * B₁ + 1) + 2 * m * t + c₂ * (2 * B₂ + 1) + 2

/-- Gate-count bound per output bit for constant-depth polynomial evaluation over
`BinaryField n`. -/
def evalPolyBitSize (n k c₁ c₂ : ℕ) : ℕ :=
  2 ^ evalPolyExp n k c₁ c₂

/-- Total gate-count bound for `n`-bit constant-depth polynomial evaluation over `BinaryField n`. -/
def evalPolySize (n k c₁ c₂ : ℕ) : ℕ :=
  n * evalPolyBitSize n k c₁ c₂

/-- Unfolding identity for `evalPolyBitSize`. -/
theorem evalPolyBitSize_eq (n k c₁ c₂ : ℕ) :
    evalPolyBitSize n k c₁ c₂ = 2 ^ evalPolyExp n k c₁ c₂ := by rfl

/-- Positivity of `evalPolyBitSize`. -/
@[simp]
theorem evalPolyBitSize_pos (n k c₁ c₂ : ℕ) : 0 < evalPolyBitSize n k c₁ c₂ := by
  rw [evalPolyBitSize_eq]
  exact Nat.two_pow_pos _

/-- Monotonicity of `evalPolyExp` in `n` and `k` (for `1 ≤ c₁`, `1 ≤ c₂`). -/
@[gcongr]
theorem evalPolyExp_mono {n₁ n₂ k₁ k₂ c₁ c₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    evalPolyExp n₁ k₁ c₁ c₂ ≤ evalPolyExp n₂ k₂ c₁ c₂ := by
  have hroot_mono : ∀ (c a b : ℕ), 1 ≤ c → a ≤ b → Nat.nthRoot c a ≤ Nat.nthRoot c b :=
    fun c a b hc hab ↦ (Nat.le_nthRoot_iff (by omega)).mpr
      (le_trans (Nat.pow_nthRoot_le (Or.inl (by omega))) hab)
  dsimp only [evalPolyExp]
  have ht : Nat.log 2 k₁ + 2 ≤ Nat.log 2 k₂ + 2 := Nat.add_le_add_right (Nat.log_mono_right hk) 2
  have hD : (n₁ - 1) * (Nat.log 2 k₁ + 2) ≤ (n₂ - 1) * (Nat.log 2 k₂ + 2) :=
    Nat.mul_le_mul (Nat.sub_le_sub_right hn 1) ht
  have hm : Nat.log 2 ((n₁ - 1) * (Nat.log 2 k₁ + 2) + 1) + 1 ≤
      Nat.log 2 ((n₂ - 1) * (Nat.log 2 k₂ + 2) + 1) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hD 1)) 1
  have hB₁ : Nat.nthRoot c₁ (k₁ * ((n₁ - 1) * (Nat.log 2 k₁ + 2) + 1)) + 1 ≤
      Nat.nthRoot c₁ (k₂ * ((n₂ - 1) * (Nat.log 2 k₂ + 2) + 1)) + 1 :=
    Nat.add_le_add_right
      (hroot_mono c₁ _ _ hc₁ (Nat.mul_le_mul hk (Nat.add_le_add_right hD 1))) 1
  have hB₂ : Nat.nthRoot c₂ n₁ + 1 ≤ Nat.nthRoot c₂ n₂ + 1 :=
    Nat.add_le_add_right (hroot_mono c₂ _ _ hc₂ hn) 1
  have h1 : c₁ * (2 * (Nat.nthRoot c₁ (k₁ * ((n₁ - 1) * (Nat.log 2 k₁ + 2) + 1)) + 1) + 1) ≤
      c₁ * (2 * (Nat.nthRoot c₁ (k₂ * ((n₂ - 1) * (Nat.log 2 k₂ + 2) + 1)) + 1) + 1) :=
    Nat.mul_le_mul_left c₁ (by omega)
  have h2 : 2 * (Nat.log 2 ((n₁ - 1) * (Nat.log 2 k₁ + 2) + 1) + 1) * (Nat.log 2 k₁ + 2) ≤
      2 * (Nat.log 2 ((n₂ - 1) * (Nat.log 2 k₂ + 2) + 1) + 1) * (Nat.log 2 k₂ + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) ht
  have h3 : c₂ * (2 * (Nat.nthRoot c₂ n₁ + 1) + 1) ≤ c₂ * (2 * (Nat.nthRoot c₂ n₂ + 1) + 1) :=
    Nat.mul_le_mul_left c₂ (by omega)
  omega

/-- Monotonicity of `evalPolyBitSize` in `n` and `k` (for `1 ≤ c₁`, `1 ≤ c₂`). -/
theorem evalPolyBitSize_mono {n₁ n₂ k₁ k₂ c₁ c₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    evalPolyBitSize n₁ k₁ c₁ c₂ ≤ evalPolyBitSize n₂ k₂ c₁ c₂ :=
  Nat.pow_le_pow_right (by omega) (evalPolyExp_mono hn hk hc₁ hc₂)

/-- Explicit real upper bound on `evalPolyExp n k c₁ c₂` in terms of `k^{1/c₁}` and `n^{1/c₂}`. -/
theorem evalPolyExp_le_real {n k c₁ c₂ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) :
    (evalPolyExp n k c₁ c₂ : ℝ) ≤
      2 * (c₁ : ℝ) * (((k : ℝ) * ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1)) ^ ((c₁ : ℝ)⁻¹)) +
        2 * (Real.logb 2 ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1) + 1) *
          (Real.logb 2 (k : ℝ) + 2) +
        2 * (c₂ : ℝ) * ((n : ℝ) ^ ((c₂ : ℝ)⁻¹)) +
        3 * (c₁ : ℝ) + 3 * (c₂ : ℝ) + 2 := by
  have hlog_le : ∀ M : ℕ, 1 ≤ M → (Nat.log 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) := by
    intro M hM
    have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    calc
      (Nat.log 2 M : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 M)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (M : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have hroot_le : ∀ (c M : ℕ), 1 ≤ c → (Nat.nthRoot c M : ℝ) ≤ (M : ℝ) ^ ((c : ℝ)⁻¹) := by
    intro c M hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hpow : ((Nat.nthRoot c M : ℝ)) ^ c ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_nthRoot_le (Or.inl (by omega))
    calc
      (Nat.nthRoot c M : ℝ) = ((Nat.nthRoot c M : ℝ) ^ (c : ℝ)) ^ ((c : ℝ)⁻¹) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ (ne_of_gt hc_pos), Real.rpow_one]
      _ ≤ (M : ℝ) ^ ((c : ℝ)⁻¹) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rwa [Real.rpow_natCast]
  dsimp only [evalPolyExp]
  set t := Nat.log 2 k + 2
  set D := (n - 1) * t
  set m := Nat.log 2 (D + 1) + 1
  set B₁ := Nat.nthRoot c₁ (k * (D + 1)) + 1
  set B₂ := Nat.nthRoot c₂ n + 1
  have ht_le : (t : ℝ) ≤ Real.logb 2 (k : ℝ) + 2 := by
    have := hlog_le k hk; push_cast [t]; linarith
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hD_le : (D + 1 : ℝ) ≤ (n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hDR : (D : ℝ) = ((n - 1 : ℕ) : ℝ) * (t : ℝ) := by simp [D]
    rw [hDR]
    have h1 : ((n - 1 : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) * (Real.logb 2 (k : ℝ) + 2) :=
      mul_le_mul hn1 ht_le ht_nn (Nat.cast_nonneg n)
    linarith
  have hD1_pos : (0 : ℝ) < (D + 1 : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ Real.logb 2 ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1) + 1 := by
    have h1 := hlog_le (D + 1) (by omega)
    have h2 : Real.logb 2 ((D + 1 : ℕ) : ℝ) ≤
        Real.logb 2 ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      push_cast; exact hD_le
    push_cast [m]; linarith
  have hB₁_le : (B₁ : ℝ) ≤
      ((k : ℝ) * ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1)) ^ ((c₁ : ℝ)⁻¹) + 1 := by
    have h1 := hroot_le c₁ (k * (D + 1)) hc₁
    have h2 : ((k * (D + 1) : ℕ) : ℝ) ^ ((c₁ : ℝ)⁻¹) ≤
        ((k : ℝ) * ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1)) ^ ((c₁ : ℝ)⁻¹) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg k)
    push_cast [B₁]; linarith
  have hB₂_le : (B₂ : ℝ) ≤ (n : ℝ) ^ ((c₂ : ℝ)⁻¹) + 1 := by
    have h1 := hroot_le c₂ n hc₂
    push_cast [B₂]; linarith
  have hmt_le : (m : ℝ) * (t : ℝ) ≤
      (Real.logb 2 ((n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1) + 1) * (Real.logb 2 (k : ℝ) + 2) := by
    refine mul_le_mul hm_le ht_le ht_nn ?_
    have hge1 : (1 : ℝ) ≤ (n : ℝ) * (Real.logb 2 (k : ℝ) + 2) + 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlk : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg (by norm_num) hk1
      have : 0 ≤ (n : ℝ) * (Real.logb 2 (k : ℝ) + 2) := by positivity
      linarith
    have := Real.logb_nonneg (b := 2) (by norm_num) hge1
    linarith
  have hc₁_nn : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
  have hc₂_nn : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
  push_cast
  nlinarith

private noncomputable def repPoly {n : ℕ} (hn : n ≠ 0) (x : BinaryField n) : (ZMod 2)[X] :=
  ∑ b : Fin n, C ((BinaryField.basis hn).repr x b) * X ^ (b : ℕ)

private theorem mk_repPoly {n : ℕ} (hn : n ≠ 0) (x : BinaryField n) :
    AdjoinRoot.mk (leastIrreducible n) (repPoly hn x) = x := by
  simp only [repPoly, map_sum, map_mul, map_pow, AdjoinRoot.mk_X]
  have hterm (b : Fin n) :
      AdjoinRoot.mk (leastIrreducible n) (C ((BinaryField.basis hn).repr x b)) *
        AdjoinRoot.root (leastIrreducible n) ^ (b : ℕ) =
        ((BinaryField.basis hn).repr x b) • BinaryField.basis hn b := by
    rw [BinaryField.basis_apply hn b, Algebra.smul_def]
    rfl
  simp_rw [hterm]
  exact (BinaryField.basis hn).sum_repr x

private theorem natDegree_repPoly_le {n : ℕ} (hn : n ≠ 0) (x : BinaryField n) :
    (repPoly hn x).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem binaryPowProd {M : Type*} [CommMonoid M] (y : M) :
    ∀ (L m : ℕ), m < 2 ^ L →
      (∏ r : Fin L, if m.testBit r.val then y ^ (2 ^ r.val) else 1) = y ^ m
  | 0, m, hm => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hm
    subst hm
    simp
  | L + 1, m, hm => by
    rw [Fin.prod_univ_succ]
    have hm_div : m / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using hm)
    have htl : (∏ r : Fin L, if m.testBit r.succ.val then y ^ (2 ^ r.succ.val) else 1) =
        (y ^ 2) ^ (m / 2) := by
      have hcongr : ∀ r : Fin L,
          (if m.testBit r.succ.val then y ^ (2 ^ r.succ.val) else 1) =
            if (m / 2).testBit r.val then (y ^ 2) ^ (2 ^ r.val) else 1 := by
        intro r
        have htb : m.testBit (r.val + 1) = (m / 2).testBit r.val := by
          rw [Nat.testBit_succ]
        have hpw : y ^ (2 ^ (r.val + 1)) = (y ^ 2) ^ (2 ^ r.val) := by
          rw [← pow_mul, ← Nat.pow_succ']
        simp only [Fin.val_succ, htb, hpw]
      simp_rw [hcongr]
      exact binaryPowProd (y ^ 2) L (m / 2) hm_div
    rw [htl, ← pow_mul]
    have h0 : (if m.testBit (0 : Fin (L + 1)).val then y ^ (2 ^ (0 : Fin (L + 1)).val) else 1) =
        y ^ (m % 2) := by
      change (if m.testBit 0 then y ^ (2 ^ 0) else 1) = y ^ (m % 2)
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
    rw [h0, ← pow_add, Nat.mod_add_div m 2]

private theorem coeff_finsetSum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem zmod2_linear_parity {n N : ℕ} (f : (Fin n → ZMod 2) →+ ZMod 2)
    (v : Fin n → BooleanFunction N) (x : BitString N) :
    bitEquiv (f (fun b => bitEquiv.symm (v b x))) =
      parityBit (fun b : Fin n => if f (Pi.single b 1) = 1 then v b x else false) false := by
  have hexp (w : Fin n → ZMod 2) : w = ∑ b : Fin n, Pi.single b (w b) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  have hz2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsingle (b : Fin n) (c : ZMod 2) : f (Pi.single b c) = c * f (Pi.single b 1) := by
    rcases hz2 c with rfl | rfl
    · simp
    · simp
  conv_lhs => rw [hexp (fun b => bitEquiv.symm (v b x)), map_sum]
  simp only [parityBit, bitEquiv_symm_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsingle]
  rcases hz2 (f (Pi.single b 1)) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem basis_repr_one_zero {m : ℕ} (hm : m ≠ 0) :
    (BinaryField.basis hm).repr 1 ⟨0, Nat.pos_of_ne_zero hm⟩ = 1 := by
  have h1 : (1 : BinaryField m) = BinaryField.basis hm ⟨0, Nat.pos_of_ne_zero hm⟩ := by
    rw [BinaryField.basis_apply hm ⟨0, Nat.pos_of_ne_zero hm⟩, pow_zero]
  rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- **Unified Constant-Depth Binary-Field Polynomial Evaluation (`HasTopAnd` per Output Bit)**:
Let `n ≥ 1`, `k`, `c₁ ≥ 1`, `c₂ ≥ 1`, `N ≥ 1`, and suppose `aAtoms : Fin k → Fin n → Fin N ⊕ Bool`
and `yAtoms : Fin n → Fin N ⊕ Bool` specify the `k` coefficients and evaluation point either as
input wires or fixed constants. Then every output bit `j : Fin n` of
`∑ i : Fin k, a_i * y ^ (i : ℕ)` in `BinaryField n` satisfies
`HasTopAnd N (c₁ + c₂ + 2) (evalPolyBitSize n k c₁ c₂)`. -/
theorem exists_evalPoly_hasTopAnd {n k c₁ c₂ N : ℕ} (hn : n ≠ 0) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hN : 1 ≤ N)
    (aAtoms : Fin k → Fin n → Fin N ⊕ Bool)
    (yAtoms : Fin n → Fin N ⊕ Bool) (j : Fin n) :
    let evalAtom : Fin N ⊕ Bool → BitString N → Bool
      | .inl idx, x => x idx
      | .inr b, _ => b
    HasTopAnd N (c₁ + c₂ + 2) (evalPolyBitSize n k c₁ c₂)
      (fun x => BinaryField.equivBits hn
        (Cslib.Probability.polynomialHash
          (fun i => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x)
          ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)) j) := by
  classical
  intro evalAtom
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
  by_cases hk0 : k = 0
  · subst hk0
    have hzero (x : BitString N) :
        Cslib.Probability.polynomialHash
          (fun i : Fin 0 => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x)
          ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x) = 0 := by
      have hadd := Cslib.Probability.polynomialHash_add
        (Fin.elim0 : Fin 0 → BinaryField n) Fin.elim0
      have hsub : (fun i : Fin 0 =>
          (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x) = Fin.elim0 :=
        Subsingleton.elim _ _
      rw [hsub]
      have h0eq : Fin.elim0 + Fin.elim0 = (Fin.elim0 : Fin 0 → BinaryField n) :=
        Subsingleton.elim _ _
      let z := Cslib.Probability.polynomialHash (Fin.elim0 : Fin 0 → BinaryField n)
        ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)
      have hz : z = z + z := by
        simpa [z, h0eq] using congrFun hadd
          ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)
      calc z = (z + z) - z := (add_sub_cancel_right z z).symm
        _ = z - z := by rw [← hz]
        _ = 0 := sub_self z
    have hconst (x : BitString N) :
        BinaryField.equivBits hn
          (Cslib.Probability.polynomialHash
            (fun i : Fin 0 => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x)
            ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)) j = false := by
      rw [hzero x, map_zero]; rfl
    simp_rw [hconst]
    refine hasTopAnd_const hN (by omega) ?_ false
    change 2 ^ 1 ≤ 2 ^ evalPolyExp n 0 c₁ c₂
    exact Nat.pow_le_pow_right (by decide) (by unfold evalPolyExp; dsimp only; omega)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let L := Nat.log 2 k + 1
  let t := L + 1
  let D := (n - 1) * t
  let m := Nat.log 2 (D + 1) + 1
  have hm : m ≠ 0 := by omega
  have hDm : D + 1 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D + 1)
  let pts : Fin (D + 1) → BinaryField m :=
    fun u => (BinaryField.equivFin hm).symm ⟨u.val, u.isLt.trans hDm⟩
  have hpts_inj : Set.InjOn pts (univ : Finset (Fin (D + 1))) := by
    intro u₁ _ u₂ _ heq
    have hinj := (BinaryField.equivFin hm).symm.injective heq
    exact Fin.ext (Fin.mk.inj hinj)
  let B₁ := Nat.nthRoot c₁ (k * (D + 1)) + 1
  let B₂ := Nat.nthRoot c₂ n + 1
  have hn_B₂ : n ≤ B₂ ^ c₂ :=
    le_of_lt ((Nat.nthRoot_lt_iff (by omega : c₂ ≠ 0)).1 (Nat.lt_succ_self _))
  have htop_B₁ : k * (D + 1) ≤ B₁ ^ c₁ :=
    le_of_lt ((Nat.nthRoot_lt_iff (by omega : c₁ ≠ 0)).1 (Nat.lt_succ_self _))
  -- Linear map sending z ∈ BinaryField n to eval (pts u) ((repPoly hn z).map algebraMap)
  let evalMap (u : Fin (D + 1)) : BinaryField n →+ BinaryField m :=
    { toFun := fun z =>
        ((repPoly hn z).map (algebraMap (ZMod 2) (BinaryField m))).eval (pts u)
      map_zero' := by simp [repPoly]
      map_add' := fun z₁ z₂ => by
        have hrep : repPoly hn (z₁ + z₂) = repPoly hn z₁ + repPoly hn z₂ := by
          simp [repPoly, Finset.sum_add_distrib, add_mul]
        rw [hrep, Polynomial.map_add, Polynomial.eval_add] }
  let frobPow (r : ℕ) : BinaryField n →+ BinaryField n :=
    { toFun := fun z => z ^ (2 ^ r)
      map_zero' := zero_pow (Nat.pos_iff_ne_zero.1 (Nat.one_le_pow r 2 (by decide)))
      map_add' := fun z₁ z₂ => add_pow_char_pow z₁ z₂ 2 r }
  let bitsToField : (Fin n → ZMod 2) →+ BinaryField n :=
    { toFun := fun w => ∑ b : Fin n, w b • BinaryField.basis hn b
      map_zero' := by simp
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib] }
  have hbitsToField (v : BitString n) :
      (BinaryField.equivBits hn).symm v = bitsToField (fun b => bitEquiv.symm (v b)) :=
    BinaryField.equivBits_symm_apply hn v
  -- Bottom parity functions indexed by (i : Fin k, u : Fin (D + 1), p : Fin t × Fin m)
  let botFn (i : Fin k) (u : Fin (D + 1)) (p : Fin t × Fin m) : BooleanFunction N :=
    fun x =>
      let a_i := (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x
      let y_val := (BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x
      let fac : BinaryField n :=
        Fin.cases a_i (fun r : Fin L => if i.val.testBit r.val then y_val ^ (2 ^ r.val) else 1) p.1
      BinaryField.equivBits hm (evalMap u fac) p.2
  have hbot_ckt (i : Fin k) (u : Fin (D + 1)) (p : Fin t × Fin m) (pol : Bool) :
      HasTopAnd N (c₂ + 1) (2 ^ (c₂ * (2 * B₂ + 1) + 1)) (fun x => botFn i u p x == pol) := by
    rcases p with ⟨p1, p2⟩
    refine Fin.cases ?_ (fun r : Fin L => ?_) p1
    · -- r = 0: linear functional of aAtoms i
      let φ : (Fin n → ZMod 2) →+ ZMod 2 :=
        { toFun := fun w => (BinaryField.basis hm).repr (evalMap u (bitsToField w)) p2
          map_zero' := by simp
          map_add' := fun _ _ => by simp }
      have heq (x : BitString N) :
          (botFn i u (0, p2) x == pol) =
            (parityBit (fun b : Fin n =>
              match (if φ (Pi.single b 1) = 1 then aAtoms i b else .inr false) with
              | .inl idx => x idx
              | .inr c => c) false == pol) := by
        have h1 : botFn i u (0, p2) x =
            bitEquiv (φ (fun b => bitEquiv.symm (evalAtom (aAtoms i b) x))) := by
          simp only [botFn, Fin.cases_zero, BinaryField.equivBits_apply, hbitsToField]
          rfl
        rw [h1, zmod2_linear_parity φ (fun b y => evalAtom (aAtoms i b) y) x]
        congr 2
        funext b
        by_cases hφ : φ (Pi.single b 1) = 1
        · rw [ite_eq_left hφ, ite_eq_left hφ]
          cases aAtoms i b <;> rfl
        · rw [ite_eq_right hφ, ite_eq_right hφ]
      simp_rw [heq]
      exact exists_parity_hasTopAnd hN hn_B₂
        (fun b => if φ (Pi.single b 1) = 1 then aAtoms i b else .inr false) false pol
    · by_cases htb : i.val.testBit r.val = true
      · -- Active binary-power factor y ^ (2 ^ r)
        let ψ : (Fin n → ZMod 2) →+ ZMod 2 :=
          { toFun := fun w =>
              (BinaryField.basis hm).repr (evalMap u (frobPow r.val (bitsToField w))) p2
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have heq (x : BitString N) :
            (botFn i u (r.succ, p2) x == pol) =
              (parityBit (fun b : Fin n =>
                match (if ψ (Pi.single b 1) = 1 then yAtoms b else .inr false) with
                | .inl idx => x idx
                | .inr c => c) false == pol) := by
          have h1 : botFn i u (r.succ, p2) x =
              bitEquiv (ψ (fun b => bitEquiv.symm (evalAtom (yAtoms b) x))) := by
            simp only [botFn, Fin.cases_succ, htb, ↓reduceIte, BinaryField.equivBits_apply,
              hbitsToField]
            rfl
          rw [h1, zmod2_linear_parity ψ (fun b y => evalAtom (yAtoms b) y) x]
          congr 2
          funext b
          by_cases hψ : ψ (Pi.single b 1) = 1
          · rw [ite_eq_left hψ, ite_eq_left hψ]
            cases yAtoms b <;> rfl
          · rw [ite_eq_right hψ, ite_eq_right hψ]
        simp_rw [heq]
        exact exists_parity_hasTopAnd hN hn_B₂
          (fun b => if ψ (Pi.single b 1) = 1 then yAtoms b else .inr false) false pol
      · -- Inactive factor = 1 (constant)
        rw [Bool.not_eq_true] at htb
        have heq (x : BitString N) :
            botFn i u (r.succ, p2) x = BinaryField.equivBits hm (evalMap u 1) p2 := by
          simp only [botFn, Fin.cases_succ, htb, Bool.false_eq_true, ↓reduceIte]
        simp_rw [heq]
        exact hasTopAnd_const hN (by omega)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ c₂ * (2 * B₂ + 1) + 1))
          (BinaryField.equivBits hm (evalMap u 1) p2 == pol)
  -- Precomputed Lagrange + reduction weights Λ_{j, u} ∈ BinaryField m
  let wCoeff (h : Fin (D + 1)) : ZMod 2 :=
    (BinaryField.basis hn).repr (AdjoinRoot.root (leastIrreducible n) ^ (h : ℕ)) j
  let Λ (u : Fin (D + 1)) : BinaryField m :=
    ∑ h : Fin (D + 1), wCoeff h • (Lagrange.basis univ pts u).coeff (h : ℕ)
  let π₀ : BinaryField m →+ ZMod 2 :=
    { toFun := fun z => (BinaryField.basis hm).repr z ⟨0, Nat.pos_of_ne_zero hm⟩
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  -- Middle (t * m)-junta combining the t factors in BinaryField m and multiplying by Λ u
  let eqvTM : Fin (t * m) ≃ Fin t × Fin m := finProdFinEquiv.symm
  let midJunta (u : Fin (D + 1)) (α : BitString (t * m)) : Bool :=
    bitEquiv (π₀ (Λ u * ∏ r : Fin t,
      (BinaryField.equivBits hm).symm fun s => α (eqvTM.symm (r, s))))
  let midFn (iu : Fin (k * (D + 1))) : BooleanFunction N :=
    let p := finProdFinEquiv.symm iu
    fun x => midJunta p.2 (fun idx => botFn p.1 p.2 (eqvTM idx) x)
  have hS_bot_ge : 2 ≤ 2 ^ (c₂ * (2 * B₂ + 1) + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ c₂ * (2 * B₂ + 1) + 1)
  have hmid_ckt (iu : Fin (k * (D + 1))) (pol : Bool) :
      HasTopAnd N (c₂ + 2) (2 ^ (2 * (t * m) + 1) * 2 ^ (c₂ * (2 * B₂ + 1) + 1))
        (fun x => midFn iu x == pol) := by
    let p := finProdFinEquiv.symm iu
    exact hasTopAnd_comp_junta (by omega : 1 ≤ c₂ + 1) hS_bot_ge
      (fun idx => botFn p.1 p.2 (eqvTM idx))
      (fun idx b => hbot_ckt p.1 p.2 (eqvTM idx) b)
      (fun α => midJunta p.2 α == pol)
  -- Top c₁-round radix-B₁ parity over k * (D + 1) middle bits
  have hS_mid_ge : 2 ≤ 2 ^ (2 * (t * m) + 1) * 2 ^ (c₂ * (2 * B₂ + 1) + 1) := by
    have h1 : 1 ≤ 2 ^ (2 * (t * m) + 1) := Nat.one_le_pow _ 2 (by decide)
    calc 2 = 1 * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul h1 hS_bot_ge
  have htop_ckt := exists_parity_hasTopAnd_of_atoms hN (by omega : 1 ≤ c₂ + 2) hS_mid_ge
    htop_B₁ midFn hmid_ckt false true
  -- Algebraic identity: parity of midFn equals j-th bit of polynomialHash
  have halg (x : BitString N) :
      (parityBit (fun iu => midFn iu x) false == true) =
        BinaryField.equivBits hn
          (Cslib.Probability.polynomialHash
            (fun i => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x)
            ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)) j := by
    rw [beq_true]
    let a_fn : Fin k → BinaryField n :=
      fun i => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x
    let y_val : BinaryField n :=
      (BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x
    -- First show polynomialHash a_fn y_val = ∑ i : Fin k, a_fn i * y_val ^ (i : ℕ)
    have hhash_eq : Cslib.Probability.polynomialHash a_fn y_val =
        ∑ i : Fin k, a_fn i * y_val ^ (i : ℕ) := by
      let P_hash : (BinaryField n)[X] := ∑ i : Fin k, C (a_fn i) * X ^ (i : ℕ)
      have hdeg_hash : P_hash.natDegree < k := by
        refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)).trans_lt
          (by omega)
      have hcoeff (i : Fin k) : P_hash.coeff (i : ℕ) = a_fn i := by
        dsimp only [P_hash]
        rw [coeff_finsetSum, Finset.sum_eq_single i]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i' _ hne
          have hval : (i : ℕ) ≠ (i' : ℕ) := fun h => hne (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
        · intro h; exact absurd (mem_univ i) h
      have hfun : a_fn = fun i : Fin k => P_hash.coeff (i : ℕ) := funext fun i => (hcoeff i).symm
      conv_lhs => rw [hfun, Cslib.Probability.polynomialHash_eq_eval P_hash hdeg_hash y_val]
      dsimp only [P_hash]
      rw [Polynomial.eval_finsetSum]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    -- Next show for each i : Fin k, the sum over u : Fin (D + 1) recovers the j-th coordinate
    have hterm_eq (i : Fin k) :
        (∑ u : Fin (D + 1), bitEquiv.symm (midJunta u
          (fun idx => botFn i u (eqvTM idx) x))) =
          (BinaryField.basis hn).repr (a_fn i * y_val ^ (i : ℕ)) j := by
      let facPoly : Fin t → (ZMod 2)[X] :=
        Fin.cases (repPoly hn (a_fn i)) fun r : Fin L =>
          if i.val.testBit r.val then repPoly hn (y_val ^ (2 ^ r.val)) else 1
      let P_i : (ZMod 2)[X] := ∏ r : Fin t, facPoly r
      have hP_deg : P_i.natDegree ≤ D := by
        calc P_i.natDegree ≤ ∑ r : Fin t, (facPoly r).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _r : Fin t, (n - 1) := by
              refine Finset.sum_le_sum fun r _ => ?_
              refine Fin.cases (natDegree_repPoly_le hn _) (fun r' => ?_) r
              by_cases htb : i.val.testBit r'.val
              · simp only [facPoly, Fin.cases_succ, htb, ↓reduceIte]
                exact natDegree_repPoly_le hn _
              · simp [facPoly, htb]
          _ = D := by simp [D, Nat.mul_comm]
      have hP_mk : AdjoinRoot.mk (leastIrreducible n) P_i = a_fn i * y_val ^ (i : ℕ) := by
        dsimp only [P_i, t]
        rw [map_prod, Fin.prod_univ_succ]
        simp only [facPoly, Fin.cases_zero, Fin.cases_succ, mk_repPoly]
        congr 1
        have hcongr : ∀ r : Fin L,
            AdjoinRoot.mk (leastIrreducible n)
              (if i.val.testBit r.val then repPoly hn (y_val ^ (2 ^ r.val)) else 1) =
              if i.val.testBit r.val then y_val ^ (2 ^ r.val) else 1 := by
          intro r; by_cases htb : i.val.testBit r.val <;> simp [htb, mk_repPoly]
        simp_rw [hcongr]
        have hi_lt : i.val < 2 ^ L :=
          i.isLt.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
        exact binaryPowProd y_val L i.val hi_lt
      let Q_i : (BinaryField m)[X] := P_i.map (algebraMap (ZMod 2) (BinaryField m))
      have hQ_deg : Q_i.degree < (univ : Finset (Fin (D + 1))).card := by
        rw [card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero]
        intro idx hidx
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt Polynomial.natDegree_map_le (lt_of_le_of_lt hP_deg hidx))
      have hinterp := Lagrange.eq_interpolate hpts_inj hQ_deg
      have hrep1 : repPoly hn 1 = 1 := by
        have h1 : (1 : BinaryField n) = BinaryField.basis hn ⟨0, Nat.pos_of_ne_zero hn⟩ := by
          rw [BinaryField.basis_apply hn, pow_zero]
        dsimp only [repPoly]
        rw [h1, Module.Basis.repr_self, Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hn⟩]
        · simp
        · intro b _ hne
          simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      have hmid_val (u : Fin (D + 1)) :
          bitEquiv.symm (midJunta u (fun idx => botFn i u (eqvTM idx) x)) =
            π₀ (Λ u * Q_i.eval (pts u)) := by
        simp only [midJunta, bitEquiv.symm_apply_apply]
        congr 2
        have hprod : (∏ r : Fin t, (BinaryField.equivBits hm).symm
            (fun s => botFn i u (eqvTM (eqvTM.symm (r, s))) x)) = Q_i.eval (pts u) := by
          simp only [Equiv.apply_symm_apply, Q_i, P_i, Polynomial.map_prod, Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hbot_r : (fun s => botFn i u (r, s) x) =
              BinaryField.equivBits hm (((facPoly r).map
                (algebraMap (ZMod 2) (BinaryField m))).eval (pts u)) := by
            funext s
            refine Fin.cases ?_ (fun r' => ?_) r
            · rfl
            · by_cases htb : i.val.testBit r'.val
              · simp only [botFn, facPoly, Fin.cases_succ, htb, ↓reduceIte, evalMap,
                  AddMonoidHom.coe_mk, ZeroHom.coe_mk]
                rfl
              · rw [Bool.not_eq_true] at htb
                simp only [botFn, facPoly, Fin.cases_succ, htb, Bool.false_eq_true, ↓reduceIte,
                  evalMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hrep1]
          rw [hbot_r, AddEquiv.symm_apply_apply]
        rw [hprod]
      simp_rw [hmid_val]
      -- Use Lagrange coefficient expansion
      have hz2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hsmul (c : ZMod 2) (z : BinaryField m) : π₀ (c • z) = c * π₀ z := by
        rcases hz2 c with rfl | rfl
        · simp
        · simp
      have hcoeff_Q (h : Fin (D + 1)) :
          π₀ (Q_i.coeff (h : ℕ)) = P_i.coeff (h : ℕ) := by
        change π₀ ((P_i.map (algebraMap (ZMod 2) (BinaryField m))).coeff (h : ℕ)) = _
        rw [Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one, hsmul]
        change P_i.coeff (h : ℕ) * (BinaryField.basis hm).repr 1 ⟨0, Nat.pos_of_ne_zero hm⟩ = _
        rw [basis_repr_one_zero hm, mul_one]
      have hsum_u : (∑ u : Fin (D + 1), π₀ (Λ u * Q_i.eval (pts u))) =
          ∑ h : Fin (D + 1), wCoeff h * P_i.coeff (h : ℕ) := by
        have hexpand_Λ (u : Fin (D + 1)) :
            π₀ (Λ u * Q_i.eval (pts u)) =
              ∑ h : Fin (D + 1), wCoeff h *
                π₀ (Q_i.eval (pts u) * (Lagrange.basis univ pts u).coeff (h : ℕ)) := by
          simp only [Λ, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Algebra.smul_mul_assoc, hsmul, mul_comm (Q_i.eval (pts u))]
        simp_rw [hexpand_Λ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum, ← map_sum, ← hcoeff_Q h]
        congr 2
        conv_rhs => rw [hinterp]
        rw [Lagrange.interpolate_apply, coeff_finsetSum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Polynomial.coeff_C_mul]
      rw [hsum_u]
      -- Connect ∑ h, wCoeff h * P_i.coeff h to (basis hn).repr (AdjoinRoot.mk _ P_i) j
      have hP_sum : P_i = ∑ h : Fin (D + 1), C (P_i.coeff (h : ℕ)) * X ^ (h : ℕ) := by
        ext r
        rw [coeff_finsetSum]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hr : r < D + 1
        · rw [Finset.sum_eq_single ⟨r, hr⟩]
          · simp
          · intro h' _ hne; have hv : r ≠ (h' : ℕ) := fun e => hne (Fin.ext e.symm); simp [hv]
          · intro hmem; exact absurd (mem_univ _) hmem
        · rw [Finset.sum_eq_zero fun h' _ => by
              have hv : r ≠ (h' : ℕ) := by omega
              simp [hv]]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      conv_rhs => rw [← hP_mk, hP_sum]
      simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_X]
      have hmk_C (c : ZMod 2) (z : BinaryField n) :
          AdjoinRoot.mk (leastIrreducible n) (C c) * z = c • z := by
        rw [Algebra.smul_def]; rfl
      simp_rw [hmk_C]
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    -- Sum over i : Fin k
    simp only [parityBit, bitEquiv_symm_false, add_zero, BinaryField.equivBits_apply]
    congr 1
    rw [hhash_eq, map_sum, Finsupp.finsetSum_apply]
    have hprod_sum : (∑ iu : Fin (k * (D + 1)), bitEquiv.symm (midFn iu x)) =
        ∑ i : Fin k, ∑ u : Fin (D + 1),
          bitEquiv.symm (midJunta u (fun idx => botFn i u (eqvTM idx) x)) := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin k × Fin (D + 1) =>
        bitEquiv.symm (midJunta p.2 (fun idx => botFn p.1 p.2 (eqvTM idx) x)))]
      exact (finProdFinEquiv.sum_comp (fun iu : Fin (k * (D + 1)) =>
        bitEquiv.symm (midFn iu x))).symm.trans (Finset.sum_congr rfl fun p _ => by
          simp only [midFn, Equiv.symm_apply_apply])
    rw [hprod_sum]
    exact Finset.sum_congr rfl fun i _ => hterm_eq i
  have halg_fun : (fun x => parityBit (fun iu => midFn iu x) false == true) =
      fun x => BinaryField.equivBits hn
        (Cslib.Probability.polynomialHash
          (fun i => (BinaryField.equivBits hn).symm fun b => evalAtom (aAtoms i b) x)
          ((BinaryField.equivBits hn).symm fun b => evalAtom (yAtoms b) x)) j :=
    funext halg
  rw [halg_fun] at htop_ckt
  refine htop_ckt.mono (by omega) ?_
  unfold evalPolyBitSize evalPolyExp
  have ht_eq : t = Nat.log 2 k + 2 := rfl
  have hm_eq : m = Nat.log 2 ((n - 1) * (Nat.log 2 k + 2) + 1) + 1 := rfl
  have hB₁_eq : B₁ = Nat.nthRoot c₁ (k * ((n - 1) * (Nat.log 2 k + 2) + 1)) + 1 := rfl
  have hB₂_eq : B₂ = Nat.nthRoot c₂ n + 1 := rfl
  rw [← Nat.pow_add, ← Nat.pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  dsimp only
  rw [ht_eq, hm_eq, hB₁_eq, hB₂_eq]
  have hmul : 2 * ((Nat.log 2 k + 2) * (Nat.log 2 ((n - 1) * (Nat.log 2 k + 2) + 1) + 1)) =
      2 * (Nat.log 2 ((n - 1) * (Nat.log 2 k + 2) + 1) + 1) * (Nat.log 2 k + 2) := by ring
  omega

/-- Bit-level input encoding `(Fin k → BitString n) × BitString n ≃ BitString ((k + 1) * n)`. -/
def evalPolyInputEquiv (n k : ℕ) :
    ((Fin k → BitString n) × BitString n) ≃ BitString ((k + 1) * n) :=
  { toFun := fun ⟨a, y⟩ idx =>
      let p := finProdFinEquiv.symm idx
      Fin.lastCases y a p.1 p.2
    invFun := fun x =>
      (fun i b => x (finProdFinEquiv (i.castSucc, b)),
       fun b => x (finProdFinEquiv (Fin.last k, b)))
    left_inv := fun ⟨a, y⟩ => by
      ext i b
      · simp [Fin.lastCases_castSucc]
      · simp [Fin.lastCases_last]
    right_inv := fun x => by
      funext idx
      rcases hsymm : finProdFinEquiv.symm idx with ⟨r, b⟩
      have hidx : finProdFinEquiv (r, b) = idx := by
        rw [← hsymm, finProdFinEquiv.apply_symm_apply]
      revert hidx
      refine Fin.lastCases ?_ (fun i => ?_) r <;>
        (rintro rfl; simp) }

/-- Bit-level polynomial evaluation map `BitString ((k + 1) * n) → BitString n` over
`BinaryField n`. -/
noncomputable def evalPolyBits {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    BitString ((k + 1) * n) → BitString n :=
  fun x =>
    let ⟨a, y⟩ := (evalPolyInputEquiv n k).symm x
    BinaryField.equivBits hn
      (Cslib.Probability.polynomialHash
        (fun i => (BinaryField.equivBits hn).symm (a i))
        ((BinaryField.equivBits hn).symm y))

/-- **Constant-Depth `BinaryField n` Polynomial Evaluation Circuit**:
For every `n ≥ 1`, `k`, `c₁ ≥ 1`, `c₂ ≥ 1`, there exists an unbounded-fan-in Boolean circuit on
`(k + 1) * n` inputs with `n` outputs computing `evalPolyBits hn k` in AND/OR depth at most
`c₁ + c₂ + 2` and size at most `evalPolySize n k c₁ c₂`, such that every output wire is driven by
an `AND` gate. -/
theorem exists_evalPoly_circuit {n : ℕ} (hn : n ≠ 0) (k : ℕ) {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    ∃ C : Circuit Unbounded.signature ((k + 1) * n) n,
      C.Computes Unbounded.interpretation (evalPolyBits hn k) ∧
      C.depthWith Unbounded.andOrCost ≤ c₁ + c₂ + 2 ∧
      C.size ≤ evalPolySize n k c₁ c₂ ∧
      ∀ j : Fin n, ∃ (g : Fin C.size) (a : ℕ),
        C.outputs j = .gate g ∧ (C.program.lines g).op = .and a := by
  have hN : 1 ≤ (k + 1) * n := Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero hn)
  exact exists_multiOutput_of_hasTopAnd (by omega : 1 ≤ c₁ + c₂ + 2)
    (fun j x => evalPolyBits hn k x j)
    (fun j => exists_evalPoly_hasTopAnd hn hc₁ hc₂ hN
      (fun i b => .inl (finProdFinEquiv (i.castSucc, b)))
      (fun b => .inl (finProdFinEquiv (Fin.last k, b))) j)

/-! ### Least-significant-bit polynomial family and `k`-wise independence -/

/-- Least significant bit (`0`-th coordinate in `BinaryField.basis`) of an element of
`BinaryField n`. -/
noncomputable def lsbField {n : ℕ} (hn : n ≠ 0) (z : BinaryField n) : Bool :=
  BinaryField.equivBits hn z ⟨0, Nat.pos_of_ne_zero hn⟩

/-- Evaluation formula for `lsbField`. -/
theorem lsbField_apply {n : ℕ} (hn : n ≠ 0) (z : BinaryField n) :
    lsbField hn z = BinaryField.equivBits hn z ⟨0, Nat.pos_of_ne_zero hn⟩ := by
  rfl

/-- Boolean function on `n` bits evaluating `y ↦ lsbField hn (∑ i < k, a_i * y^i)` over
`BinaryField n`. -/
noncomputable def polyEvalBitString {n : ℕ} (hn : n ≠ 0) {k : ℕ}
    (a : Fin k → BinaryField n) : BooleanFunction n :=
  fun y => lsbField hn (Cslib.Probability.polynomialHash a ((BinaryField.equivBits hn).symm y))

/-- Evaluation formula for `polyEvalBitString`. -/
theorem polyEvalBitString_apply {n : ℕ} (hn : n ≠ 0) {k : ℕ}
    (a : Fin k → BinaryField n) (y : BitString n) :
    polyEvalBitString hn a y =
      lsbField hn (Cslib.Probability.polynomialHash a ((BinaryField.equivBits hn).symm y)) := by
  rfl

/-- Every function `polyEvalBitString hn a` satisfies `HasTopAnd n (c₁ + c₂ + 2)` with size at
most `evalPolyBitSize n k c₁ c₂`, and hence belongs to
`ac0SizeFunctions n (c₁ + c₂ + 2) (evalPolyBitSize n k c₁ c₂)`. -/
theorem polyEvalBitString_hasTopAnd {n : ℕ} (hn : n ≠ 0) {k c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (a : Fin k → BinaryField n) :
    HasTopAnd n (c₁ + c₂ + 2) (evalPolyBitSize n k c₁ c₂) (polyEvalBitString hn a) := by
  have h := exists_evalPoly_hasTopAnd hn hc₁ hc₂ (Nat.pos_of_ne_zero hn)
    (fun i b => .inr (BinaryField.equivBits hn (a i) b))
    (fun b => .inl b) ⟨0, Nat.pos_of_ne_zero hn⟩
  dsimp only at h
  have heq : (fun x : BitString n => BinaryField.equivBits hn
      (Cslib.Probability.polynomialHash
        (fun i => (BinaryField.equivBits hn).symm fun b => BinaryField.equivBits hn (a i) b)
        ((BinaryField.equivBits hn).symm fun b => x b)) ⟨0, Nat.pos_of_ne_zero hn⟩) =
      polyEvalBitString hn a := by
    funext x
    simp [polyEvalBitString, lsbField]
  rwa [heq] at h

/-- Membership of `polyEvalBitString hn a` in `ac0SizeFunctions` (and hence `ac0Functions`). -/
theorem polyEvalBitString_mem_ac0SizeFunctions {n : ℕ} (hn : n ≠ 0) {k c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (a : Fin k → BinaryField n) :
    polyEvalBitString hn a ∈ ac0SizeFunctions n (c₁ + c₂ + 2) (evalPolyBitSize n k c₁ c₂) :=
  (polyEvalBitString_hasTopAnd hn hc₁ hc₂ a).mem_ac0SizeFunctions (by omega)

/-- Distribution on `BooleanFunction n` obtained by sampling `a ∈ (BinaryField n)^k` uniformly and
outputting `polyEvalBitString hn a`. -/
noncomputable def lsbPolyDist {n : ℕ} (hn : n ≠ 0) (k : ℕ) : PMF (BooleanFunction n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField n)).map (polyEvalBitString hn)

/-- Pushforward presentation of `lsbPolyDist`. -/
theorem lsbPolyDist_eq_map {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    lsbPolyDist hn k =
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField n)).map
        (polyEvalBitString hn) := by
  rfl

/-- Distribution on `2 ^ n`-bit truth tables `BitString (2 ^ n)` obtained by pushing `lsbPolyDist`
forward along `MCSP.truthTable n`. -/
noncomputable def lsbPolyTruthTableDist {n : ℕ} (hn : n ≠ 0) (k : ℕ) : PMF (BitString (2 ^ n)) :=
  (lsbPolyDist hn k).map (MCSP.truthTable n)

/-- The hash family `polyEvalBitString hn : (Fin k → BinaryField n) → BitString n → Bool` is
`k`-wise independent. -/
theorem isKWiseIndependentHash_polyEvalBitString {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash k
      (polyEvalBitString hn : (Fin k → BinaryField n) → BitString n → Bool) := by
  have h1 := Cslib.Probability.isKWiseIndependentHash_polynomialHash (F := BinaryField n) k
  have h2 := h1.comp (BinaryField.equivBits hn).symm.injective
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let π₀ : BinaryField n →+ ZMod 2 :=
    { toFun := fun z => (BinaryField.basis hn).repr z j₀
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have hπ₀_surj : Function.Surjective π₀ := fun c =>
    ⟨c • BinaryField.basis hn j₀, by
      simp [π₀, Module.Basis.repr_self, Finsupp.single_eq_same]⟩
  have h3 := h2.comp_surjective_addMonoidHom π₀ hπ₀_surj
  have h4 := h3.map_equiv bitEquiv.toEquiv
  have heq : (fun (a : Fin k → BinaryField n) (y : BitString n) =>
      bitEquiv.toEquiv (π₀
        (Cslib.Probability.polynomialHash a ((BinaryField.equivBits hn).symm y))))
      = polyEvalBitString hn := by
    funext a y
    simp [polyEvalBitString, lsbField, BinaryField.equivBits_apply, π₀, j₀]
  rwa [heq] at h4

/-- Every function in the support of `lsbPolyDist hn k` is `polyEvalBitString hn a` for some
coefficient vector `a : Fin k → BinaryField n`. -/
theorem mem_support_lsbPolyDist {n : ℕ} (hn : n ≠ 0) {k : ℕ} {f : BooleanFunction n}
    (hf : f ∈ (lsbPolyDist hn k).support) :
    ∃ a : Fin k → BinaryField n, polyEvalBitString hn a = f := by
  rw [lsbPolyDist, PMF.mem_support_map_iff] at hf
  rcases hf with ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

/-- Every truth table in the support of `lsbPolyTruthTableDist hn k` is the truth table of
`polyEvalBitString hn a` for some `a : Fin k → BinaryField n`. -/
theorem mem_support_lsbPolyTruthTableDist {n : ℕ} (hn : n ≠ 0) {k : ℕ}
    {T : BitString (2 ^ n)} (hT : T ∈ (lsbPolyTruthTableDist hn k).support) :
    ∃ a : Fin k → BinaryField n, MCSP.truthTable n (polyEvalBitString hn a) = T := by
  rw [lsbPolyTruthTableDist, PMF.mem_support_map_iff] at hT
  rcases hT with ⟨f, hf, rfl⟩
  rcases mem_support_lsbPolyDist hn hf with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- `lsbPolyDist hn k` is a `k`-wise independent distribution on `BitString n → Bool`. -/
theorem isKWiseIndependent_lsbPolyDist {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    IsKWiseIndependent k (lsbPolyDist hn k) :=
  (isKWiseIndependentHash_polyEvalBitString hn k).isKWiseIndependent_map

/-- `lsbPolyTruthTableDist hn k` is a `k`-wise independent distribution on `BitString (2 ^ n)`. -/
theorem isKWiseIndependent_lsbPolyTruthTableDist {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    IsKWiseIndependent k (lsbPolyTruthTableDist hn k) := by
  have hhash := (isKWiseIndependentHash_polyEvalBitString hn k).comp
    (BitString.equivFin n).symm.injective
  have heq : lsbPolyTruthTableDist hn k =
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField n)).map
        (fun a i => polyEvalBitString hn a ((BitString.equivFin n).symm i)) := by
    unfold lsbPolyTruthTableDist lsbPolyDist
    rw [PMF.map_comp]
    rfl
  rw [heq]
  exact hhash.isKWiseIndependent_map

-- Private non-vacuity check on non-degenerate binary field F_{2^2}
example : IsKWiseIndependent 2 (lsbPolyTruthTableDist (by decide : 2 ≠ 0) 2) :=
  isKWiseIndependent_lsbPolyTruthTableDist (by decide) 2

end CslibFrontier.Circuit
