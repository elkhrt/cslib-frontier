module
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Depth De Morgan Circuits for `BinaryField d` Arithmetic and Matrix Products

Constructs explicit bounded fan-in De Morgan Boolean circuits
(`Cslib.Circuits.Circuit Boolean.signature`) with explicit depth and size bounds for:

* Balanced binary-tree list folds (`foldListCircuit`), multi-input `XOR` (`xorListCircuit`), and
  multi-input `OR` (`orListCircuit`).
* `BinaryField d` addition (`bfAddCircuit`), `L`-ary summation (`bfSumCircuit`), and
  multiplication (`bfMulCircuit`).
* `N × N` matrix multiplication (`matMulCircuit`) and balanced `L`-fold matrix products
  (`matProdListCircuit`) over `BinaryField d`.
-/

public section

namespace CslibFrontier.BinaryFieldCircuits

open Finset Matrix Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Depth helpers for `mapInputs`, `comapOutputs`, `parallel`, and `piBlock` -/

/-- Remapping circuit inputs preserves gate count. -/
private theorem size_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).size = c.size := by
  rfl

/-- Remapping circuit outputs preserves gate count. -/
private theorem size_comapOutputs {σ : Signature} {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : Circuit σ n m) : (c.comapOutputs f).size = c.size := by
  rfl

private theorem wireDepths_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w using Wire.lastCases with
    | last =>
      simp only [Program.mapInputs, Wire.mapInputs_gate, Program.wireDepths_gateWire,
        Program.depths_gate_last, Line.depth]
      congr 1
      change Fin.foldl (σ.Arity line.op)
        (fun depth k => max depth ((q.mapInputs f).wireDepths ((line.wires k).mapInputs f))) 0 = _
      congr 1
      funext depth k
      rw [ih (line.wires k)]
    | castSucc w =>
      have hw : w.castSucc.mapInputs f = (w.mapInputs f).castSucc := by cases w <;> rfl
      rw [Program.mapInputs, hw, Program.wireDepths_gate_castSucc,
        Program.wireDepths_gate_castSucc]
      exact ih w

/-- Remapping circuit inputs does not increase depth. -/
theorem depth_mapInputs_le {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).depth ≤ c.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  change (c.program.mapInputs f).wireDepths ((c.outputs j).mapInputs f) ≤ c.depth
  rw [wireDepths_mapInputs]
  exact c.outputDepths_le_depth j

/-- Remapping circuit outputs does not increase depth. -/
theorem depth_comapOutputs_le {σ : Signature} {n m m' : ℕ} (f : Fin m' → Fin m)
    (c : Circuit σ n m) : (c.comapOutputs f).depth ≤ c.depth := by
  rw [Circuit.depth_le_iff]
  intro j
  exact c.outputDepths_le_depth (f j)

private theorem depth_parallel_le {σ : Signature} {n m p q : ℕ}
    (c : Circuit σ n m) (d : Circuit σ p q) :
    (c.parallel d).depth ≤ max c.depth d.depth := by
  unfold Circuit.parallel
  exact (Circuit.depth_append_le _ _).trans
    (max_le_max ((Circuit.depth_comp_le _ _).trans (by simp))
      ((Circuit.depth_comp_le _ _).trans (by simp)))

/-- Run an indexed family of `w`-output circuits on shared inputs and concatenate their outputs. -/
def piBlock {σ : Signature} {n w : ℕ} :
    {L : ℕ} → (Fin L → Circuit σ n w) → Circuit σ n (L * w)
  | 0, _ => Circuit.wiring σ fun i => (finCongr (Nat.zero_mul w) i).elim0
  | L + 1, cs =>
    ((piBlock fun i : Fin L => cs i.castSucc).append (cs (Fin.last L))).comapOutputs
      (finCongr (by ring))

/-- Evaluation of `piBlock` on block index `k` and offset `r`. -/
theorem eval_piBlock {σ : Signature} {U : Type*} {I : Interpretation σ U} {n w : ℕ} :
    ∀ {L : ℕ} (cs : Fin L → Circuit σ n w) (x : Fin n → U) (k : Fin L) (r : Fin w),
      (piBlock cs).eval I x (finProdFinEquiv (k, r)) = (cs k).eval I x r
  | 0, _, _, k, _ => k.elim0
  | L + 1, cs, x, k, r => by
    rw [piBlock, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_append]
    induction k using Fin.lastCases with
    | last =>
      have hidx : finCongr (by ring : (L + 1) * w = L * w + w)
          (finProdFinEquiv (Fin.last L, r)) = Fin.natAdd (L * w) r := by
        ext; simp [finProdFinEquiv]; ring
      rw [hidx, Fin.append_right]
    | cast k =>
      have hidx : finCongr (by ring : (L + 1) * w = L * w + w)
          (finProdFinEquiv (k.castSucc, r)) = Fin.castAdd w (finProdFinEquiv (k, r)) := by
        ext; simp [finProdFinEquiv]
      rw [hidx, Fin.append_left]
      exact eval_piBlock (fun i => cs i.castSucc) x k r

/-- Size of `piBlock` is the sum of component sizes. -/
theorem size_piBlock {σ : Signature} {n w : ℕ} :
    ∀ {L : ℕ} (cs : Fin L → Circuit σ n w), (piBlock cs).size = ∑ k : Fin L, (cs k).size
  | 0, _ => by simp [piBlock]
  | L + 1, cs => by
    rw [piBlock, size_comapOutputs, Circuit.size_append, size_piBlock,
      Fin.sum_univ_castSucc]

/-- Depth of `piBlock` is bounded by any common depth bound on its components. -/
theorem depth_piBlock_le {σ : Signature} {n w : ℕ} :
    ∀ {L : ℕ} (cs : Fin L → Circuit σ n w) {D : ℕ},
      (∀ k, (cs k).depth ≤ D) → (piBlock cs).depth ≤ D
  | 0, _, _, _ => by simp [piBlock]
  | L + 1, cs, D, hD => by
    rw [piBlock]
    exact (depth_comapOutputs_le _ _).trans
      ((Circuit.depth_append_le _ _).trans
        (max_le (depth_piBlock_le _ fun k => hD k.castSucc) (hD (Fin.last L))))

/-! ### Elementary De Morgan circuits -/

/-- Constant 1-output De Morgan circuit. -/
def constBitCircuit (n : ℕ) (b : Bool) : Circuit signature n 1 :=
  Circuit.oneGate (.const b) Fin.elim0

/-- Evaluation of `constBitCircuit`. -/
@[simp]
theorem eval_constBitCircuit (n : ℕ) (b : Bool) (x : BitString n) (j : Fin 1) :
    (constBitCircuit n b).eval interpretation x j = b := by
  rfl

/-- Size of `constBitCircuit`. -/
theorem size_constBitCircuit (n : ℕ) (b : Bool) : (constBitCircuit n b).size = 1 := by
  rfl

/-- Depth of `constBitCircuit`. -/
theorem depth_constBitCircuit (n : ℕ) (b : Bool) : (constBitCircuit n b).depth = 1 :=
  Circuit.depth_oneGate _ _

/-- Binary `AND` De Morgan circuit. -/
def and2Circuit : Circuit signature 2 1 :=
  Circuit.oneGate .and ![0, 1]

/-- Evaluation of `and2Circuit`. -/
@[simp]
theorem eval_and2Circuit (x : BitString 2) (j : Fin 1) :
    and2Circuit.eval interpretation x j = (x 0 && x 1) := by
  rfl

/-- Size of `and2Circuit`. -/
theorem size_and2Circuit : and2Circuit.size = 1 := by
  rfl

/-- Depth of `and2Circuit`. -/
theorem depth_and2Circuit : and2Circuit.depth = 1 := Circuit.depth_oneGate _ _

/-- Binary `OR` De Morgan circuit. -/
private def or2Circuit : Circuit signature 2 1 :=
  Circuit.oneGate .or ![0, 1]

@[simp]
private theorem eval_or2Circuit (x : BitString 2) (j : Fin 1) :
    or2Circuit.eval interpretation x j = (x 0 || x 1) :=
  rfl

private theorem size_or2Circuit : or2Circuit.size = 1 := rfl

private theorem depth_or2Circuit : or2Circuit.depth = 1 := Circuit.depth_oneGate _ _

/-- Binary `XOR` De Morgan circuit (`(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`): 5 gates, depth at most 3. -/
private def xor2Circuit : Circuit signature 2 1 :=
  ((Formula.input (σ := signature) (n := 2) 0).xor (Formula.input 1)).toCircuit

@[simp]
private theorem eval_xor2Circuit (x : BitString 2) (j : Fin 1) :
    xor2Circuit.eval interpretation x j = (x 0 ^^ x 1) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  change ((Formula.input 0).xor (Formula.input 1)).toCircuit.eval interpretation x 0 = _
  rw [Formula.eval_toCircuit, Formula.eval_xor, Formula.eval_input, Formula.eval_input]

private theorem size_xor2Circuit : xor2Circuit.size = 5 := by
  rw [xor2Circuit, Formula.size_toCircuit, Formula.size_xor, Formula.size_input,
    Formula.size_input]

private theorem depth_xor2Circuit_le : xor2Circuit.depth ≤ 3 := by
  rw [xor2Circuit]
  refine (Formula.depth_toCircuit_le _).trans ?_
  have h := Formula.depth_xor_le (Formula.input (σ := signature) (n := 2) 0) (Formula.input 1)
  simpa only [Formula.depth_input, max_self, zero_add] using h

/-! ### Generic balanced binary-tree fold combinator -/

/-- Balanced binary tree applying `opC : Circuit signature (2 * w) w` across `2 ^ h` blocks of
width `w`. -/
private def foldTreePow2Circuit (w : ℕ) (opC : Circuit signature (2 * w) w) :
    (h : ℕ) → Circuit signature (2 ^ h * w) w
  | 0 => Circuit.wiring signature (fun j => ⟨j.val, by simp⟩)
  | h + 1 =>
    let half := foldTreePow2Circuit w opC h
    let par := half.parallel half
    (opC.mapInputs (finCongr (two_mul w))).comp
      (par.mapInputs (finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w)))

private theorem size_foldTreePow2Circuit (w : ℕ) (opC : Circuit signature (2 * w) w) :
    ∀ h : ℕ, (foldTreePow2Circuit w opC h).size = (2 ^ h - 1) * opC.size
  | 0 => by simp [foldTreePow2Circuit]
  | h + 1 => by
    rw [foldTreePow2Circuit, Circuit.size_comp, size_mapInputs, size_mapInputs,
      Circuit.size_parallel, size_foldTreePow2Circuit w opC h]
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have heq : 2 ^ (h + 1) - 1 = (2 ^ h - 1) + (2 ^ h - 1) + 1 := by
      rw [pow_succ]; omega
    rw [heq]
    ring

private theorem depth_foldTreePow2Circuit_le (w : ℕ) (opC : Circuit signature (2 * w) w) :
    ∀ h : ℕ, (foldTreePow2Circuit w opC h).depth ≤ h * opC.depth
  | 0 => by simp [foldTreePow2Circuit]
  | h + 1 => by
    rw [foldTreePow2Circuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 := depth_mapInputs_le (finCongr (two_mul w)) opC
    have h2 :=
      (depth_mapInputs_le
        (finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w))
        ((foldTreePow2Circuit w opC h).parallel (foldTreePow2Circuit w opC h))).trans
      (depth_parallel_le (foldTreePow2Circuit w opC h) (foldTreePow2Circuit w opC h))
    have ih := depth_foldTreePow2Circuit_le w opC h
    rw [max_self] at h2
    calc (opC.mapInputs _).depth + ((foldTreePow2Circuit w opC h).parallel _ |>.mapInputs _).depth
        ≤ opC.depth + h * opC.depth := Nat.add_le_add h1 (h2.trans ih)
      _ = (h + 1) * opC.depth := by ring

/-- Encode a vector of `L` elements of `α` via `enc : α → BitString w` into `BitString (L * w)`. -/
def encodeVec {α : Type*} {L w : ℕ} (enc : α → BitString w) (v : Fin L → α) :
    BitString (L * w) :=
  fun idx => let p := finProdFinEquiv.symm idx; enc (v p.1) p.2

/-- Coordinate formula for `encodeVec`. -/
theorem encodeVec_finProd {α : Type*} {L w : ℕ} (enc : α → BitString w)
    (v : Fin L → α) (k : Fin L) (r : Fin w) :
    encodeVec enc v (finProdFinEquiv (k, r)) = enc (v k) r := by
  simp [encodeVec]

private theorem eval_foldTreePow2Circuit {α : Type*} {w : ℕ} (enc : α → BitString w)
    (mul : α → α → α) (one : α) (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_one : ∀ a, mul a one = a) (hone_mul : ∀ a, mul one a = a)
    (opC : Circuit signature (2 * w) w)
    (hop : ∀ a b : α,
      opC.eval interpretation (encodeVec enc ![a, b]) = enc (mul a b)) :
    ∀ (h : ℕ) (v : Fin (2 ^ h) → α),
      (foldTreePow2Circuit w opC h).eval interpretation (encodeVec enc v) =
        enc ((List.ofFn v).foldr mul one)
  | 0, v => by
    funext r
    have hidx : (⟨r.val, by simp⟩ : Fin (2 ^ 0 * w)) = finProdFinEquiv (0, r) := by
      ext; simp [finProdFinEquiv]
    simp only [foldTreePow2Circuit, Circuit.eval_wiring, Function.comp_apply, hidx,
      encodeVec_finProd, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
      hmul_one]
  | h + 1, v => by
    let vL : Fin (2 ^ h) → α := fun k => v ⟨k.val, by rw [pow_succ']; omega⟩
    let vR : Fin (2 ^ h) → α := fun k => v ⟨2 ^ h + k.val, by rw [pow_succ']; omega⟩
    have hL : (encodeVec enc v ∘ finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w)) ∘
        Fin.castAdd (2 ^ h * w) = encodeVec enc vL := by
      funext idx
      obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hpt :
          finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w)
              (Fin.castAdd (2 ^ h * w) (finProdFinEquiv (k, r))) =
            finProdFinEquiv (⟨k.val, by rw [pow_succ']; omega⟩, r) := by
        ext; simp [finProdFinEquiv]
      simp only [Function.comp_apply, hpt, encodeVec_finProd, vL]
    have hR : (encodeVec enc v ∘ finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w)) ∘
        Fin.natAdd (2 ^ h * w) = encodeVec enc vR := by
      funext idx
      obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
      have hpt :
          finCongr (by ring : 2 ^ h * w + 2 ^ h * w = 2 ^ (h + 1) * w)
              (Fin.natAdd (2 ^ h * w) (finProdFinEquiv (k, r))) =
            finProdFinEquiv (⟨2 ^ h + k.val, by rw [pow_succ']; omega⟩, r) := by
        ext; simp [finProdFinEquiv]; ring
      simp only [Function.comp_apply, hpt, encodeVec_finProd, vR]
    have hcomb :
        Fin.append (enc ((List.ofFn vL).foldr mul one))
            (enc ((List.ofFn vR).foldr mul one)) ∘ finCongr (two_mul w) =
          encodeVec enc ![(List.ofFn vL).foldr mul one, (List.ofFn vR).foldr mul one] := by
      funext idx
      obtain ⟨⟨b, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
      fin_cases b
      · change Fin.append _ _ ((finCongr (two_mul w)) (finProdFinEquiv (0, r))) =
          encodeVec enc _ (finProdFinEquiv (0, r))
        have hpt : finCongr (two_mul w) (finProdFinEquiv (0, r)) = Fin.castAdd w r := by
          ext; simp [finProdFinEquiv]
        rw [hpt, Fin.append_left, encodeVec_finProd]; rfl
      · change Fin.append _ _ ((finCongr (two_mul w)) (finProdFinEquiv (1, r))) =
          encodeVec enc _ (finProdFinEquiv (1, r))
        have hpt : finCongr (two_mul w) (finProdFinEquiv (1, r)) = Fin.natAdd w r := by
          ext; simp [finProdFinEquiv]
        rw [hpt, Fin.append_right, encodeVec_finProd]; rfl
    have hsplit : List.ofFn v = List.ofFn vL ++ List.ofFn vR := by
      apply List.ext_getElem
      · simp [pow_succ']; ring
      · intro i hi1 hi2
        by_cases hlt : i < 2 ^ h
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
          simp only [List.length_ofFn, vR]
          congr 1; ext; simp; omega
    have hfold_append : ∀ l₁ l₂ : List α,
        (l₁ ++ l₂).foldr mul one = mul (l₁.foldr mul one) (l₂.foldr mul one) := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [hone_mul]
      | cons a as ih => simp [ih, hmul_assoc]
    rw [foldTreePow2Circuit, Circuit.eval_comp, Circuit.eval_mapInputs, Circuit.eval_mapInputs,
      Circuit.eval_parallel, hL, hR,
      eval_foldTreePow2Circuit enc mul one hmul_assoc hmul_one hone_mul opC hop h vL,
      eval_foldTreePow2Circuit enc mul one hmul_assoc hmul_one hone_mul opC hop h vR,
      hcomb, hop, hsplit, hfold_append]

/-- Pad `L` blocks of width `w` to `2 ^ h` blocks (for `L ≤ 2 ^ h`) by appending `unitBits`. -/
private def padBlocksCircuit (L w h : ℕ) (unitBits : BitString w) :
    Circuit signature (L * w) (2 ^ h * w) :=
  Circuit.pi fun idx =>
    let p := finProdFinEquiv.symm idx
    if hp : p.1.val < L then
      Circuit.wiring signature fun _ => finProdFinEquiv (⟨p.1.val, hp⟩, p.2)
    else
      constBitCircuit (L * w) (unitBits p.2)

private theorem eval_padBlocksCircuit {α : Type*} {L w h : ℕ} (enc : α → BitString w) (one : α)
    (v : Fin L → α) :
    (padBlocksCircuit L w h (enc one)).eval interpretation (encodeVec enc v) =
      encodeVec enc (fun k : Fin (2 ^ h) => if hk : k.val < L then v ⟨k.val, hk⟩ else one) := by
  funext idx
  obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [padBlocksCircuit, Circuit.eval_pi]
  simp only [Equiv.symm_apply_apply, encodeVec_finProd]
  by_cases hk : k.val < L
  · rw [dite_eq_left hk, dite_eq_left hk, Circuit.eval_wiring]
    exact encodeVec_finProd enc v ⟨k.val, hk⟩ r
  · rw [dite_eq_right hk, dite_eq_right hk, eval_constBitCircuit]

private theorem size_padBlocksCircuit_le (L w h : ℕ) (unitBits : BitString w) :
    (padBlocksCircuit L w h unitBits).size ≤ 2 ^ h * w := by
  rw [padBlocksCircuit, Circuit.size_pi]
  calc ∑ idx : Fin (2 ^ h * w), _
      ≤ ∑ _idx : Fin (2 ^ h * w), 1 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        dsimp only
        split_ifs <;> simp [size_constBitCircuit]
    _ = 2 ^ h * w := by simp

private theorem depth_padBlocksCircuit_le (L w h : ℕ) (unitBits : BitString w) :
    (padBlocksCircuit L w h unitBits).depth ≤ 1 := by
  rw [padBlocksCircuit]
  refine Circuit.depth_pi_le _ fun idx => ?_
  dsimp only
  split_ifs <;> simp [depth_constBitCircuit]

/-- Balanced fold of `L` width-`w` inputs via `opC` with identity `unitBits`. -/
private def foldListCircuit (w : ℕ) (opC : Circuit signature (2 * w) w)
    (unitBits : BitString w) (L : ℕ) : Circuit signature (L * w) w :=
  (foldTreePow2Circuit w opC (Nat.clog 2 (max 1 L))).comp
    (padBlocksCircuit L w (Nat.clog 2 (max 1 L)) unitBits)

private theorem eval_foldListCircuit {α : Type*} {w : ℕ} (enc : α → BitString w)
    (mul : α → α → α) (one : α) (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hmul_one : ∀ a, mul a one = a) (hone_mul : ∀ a, mul one a = a)
    (opC : Circuit signature (2 * w) w)
    (hop : ∀ a b : α, opC.eval interpretation (encodeVec enc ![a, b]) = enc (mul a b))
    (L : ℕ) (v : Fin L → α) :
    (foldListCircuit w opC (enc one) L).eval interpretation (encodeVec enc v) =
      enc ((List.ofFn v).foldr mul one) := by
  set h := Nat.clog 2 (max 1 L)
  have hL : L ≤ 2 ^ h := (le_max_right 1 L).trans (Nat.le_pow_clog (by decide) _)
  rw [foldListCircuit, Circuit.eval_comp, eval_padBlocksCircuit,
    eval_foldTreePow2Circuit enc mul one hmul_assoc hmul_one hone_mul opC hop h]
  congr 1
  have hlist :
      List.ofFn (fun k : Fin (2 ^ h) => if hk : k.val < L then v ⟨k.val, hk⟩ else one) =
        List.ofFn v ++ List.replicate (2 ^ h - L) one := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hlt : i < L
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn,
          dite_eq_left hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_replicate,
          dite_eq_right hlt]
  rw [hlist]
  have hfold_rep : ∀ l : List α, ∀ k : ℕ,
      (l ++ List.replicate k one).foldr mul one = l.foldr mul one := by
    intro l k
    have hrep : (List.replicate k one).foldr mul one = one := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih, hone_mul]
    rw [List.foldr_append, hrep]
  exact hfold_rep (List.ofFn v) (2 ^ h - L)

private theorem size_foldListCircuit_le (w : ℕ) (opC : Circuit signature (2 * w) w)
    (unitBits : BitString w) (L : ℕ) :
    (foldListCircuit w opC unitBits L).size ≤ 2 * max 1 L * (w + opC.size) := by
  set h := Nat.clog 2 (max 1 L)
  have hpow_le : 2 ^ h ≤ 2 * max 1 L := by
    by_cases h1 : max 1 L ≤ 1
    · have : max 1 L = 1 := le_antisymm h1 (le_max_left 1 L)
      simp [h, this]
    · have hgt : 1 < max 1 L := by omega
      have hpos : 0 < h := Nat.clog_pos (by decide) hgt
      have hlt : 2 ^ (h - 1) < max 1 L :=
        Nat.pow_pred_clog_lt_self 2 hgt
      have hEq : 2 ^ h = 2 * 2 ^ (h - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
  rw [foldListCircuit, Circuit.size_comp, size_foldTreePow2Circuit]
  have hp := size_padBlocksCircuit_le L w h unitBits
  have h1 : (2 ^ h - 1) * opC.size ≤ 2 ^ h * opC.size := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  calc (padBlocksCircuit L w h unitBits).size + (2 ^ h - 1) * opC.size
      ≤ 2 ^ h * w + 2 ^ h * opC.size := Nat.add_le_add hp h1
    _ = 2 ^ h * (w + opC.size) := by ring
    _ ≤ 2 * max 1 L * (w + opC.size) := Nat.mul_le_mul_right _ hpow_le

private theorem depth_foldListCircuit_le (w : ℕ) (opC : Circuit signature (2 * w) w)
    (unitBits : BitString w) (L : ℕ) :
    (foldListCircuit w opC unitBits L).depth ≤ Nat.clog 2 (max 1 L) * opC.depth + 1 := by
  rw [foldListCircuit]
  exact (Circuit.depth_comp_le _ _).trans
    (Nat.add_le_add (depth_foldTreePow2Circuit_le _ _ _) (depth_padBlocksCircuit_le _ _ _ _))

/-! ### Balanced `XOR` and `OR` list circuits -/

/-- Balanced `L`-input XOR De Morgan circuit. -/
def xorListCircuit (L : ℕ) : Circuit signature L 1 :=
  (foldListCircuit 1 xor2Circuit (fun _ => false) L).mapInputs (finCongr (mul_one L))

/-- Correctness of `xorListCircuit`. -/
theorem eval_xorListCircuit (L : ℕ) (x : BitString L) :
    (xorListCircuit L).eval interpretation x 0 = ∑ i : Fin L, x i := by
  have henc : x ∘ finCongr (mul_one L) = encodeVec (fun b _ => b) x := by
    funext idx
    obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hpt : finCongr (mul_one L) (finProdFinEquiv (k, 0)) = k := by
      ext; simp [finProdFinEquiv]
    simp [hpt, encodeVec_finProd]
  rw [xorListCircuit, Circuit.eval_mapInputs, henc]
  have h := congrFun (eval_foldListCircuit (enc := fun (b : Bool) (_ : Fin 1) => b)
    (mul := (· ^^ ·)) (one := false)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a => by cases a <;> rfl) (fun a => by cases a <;> rfl)
    xor2Circuit (fun a b => by
      funext r
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      rw [eval_xor2Circuit]
      rfl) L x) 0
  rw [h]
  change (List.ofFn x).foldr (· ^^ ·) false = ∑ i : Fin L, x i
  have hfold : ∀ {k : ℕ} (y : Fin k → Bool),
      (List.ofFn y).foldr (· ^^ ·) false = ∑ i : Fin k, y i := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ]
      rfl
  exact hfold x

/-- Size bound for `xorListCircuit`. -/
theorem size_xorListCircuit_le (L : ℕ) :
    (xorListCircuit L).size ≤ 12 * max 1 L := by
  rw [xorListCircuit, size_mapInputs]
  have h := size_foldListCircuit_le 1 xor2Circuit (fun _ => false) L
  rw [size_xor2Circuit] at h
  omega

/-- Depth bound for `xorListCircuit`. -/
theorem depth_xorListCircuit_le (L : ℕ) :
    (xorListCircuit L).depth ≤ 3 * Nat.clog 2 (max 1 L) + 1 := by
  rw [xorListCircuit]
  refine (depth_mapInputs_le _ _).trans ?_
  have h := depth_foldListCircuit_le 1 xor2Circuit (fun _ => false) L
  have h2 := depth_xor2Circuit_le
  nlinarith

/-- Balanced `L`-input OR De Morgan circuit. -/
def orListCircuit (L : ℕ) : Circuit signature L 1 :=
  (foldListCircuit 1 or2Circuit (fun _ => false) L).mapInputs (finCongr (mul_one L))

/-- Correctness of `orListCircuit`. -/
theorem eval_orListCircuit (L : ℕ) (x : BitString L) :
    (orListCircuit L).eval interpretation x 0 = decide (∃ i : Fin L, x i = true) := by
  have henc : x ∘ finCongr (mul_one L) = encodeVec (fun b _ => b) x := by
    funext idx
    obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hpt : finCongr (mul_one L) (finProdFinEquiv (k, 0)) = k := by
      ext; simp [finProdFinEquiv]
    simp [hpt, encodeVec_finProd]
  rw [orListCircuit, Circuit.eval_mapInputs, henc]
  have h := congrFun (eval_foldListCircuit (enc := fun (b : Bool) (_ : Fin 1) => b)
    (mul := (· || ·)) (one := false)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a => by cases a <;> rfl) (fun a => by cases a <;> rfl)
    or2Circuit (fun a b => by
      funext r
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      rw [eval_or2Circuit]
      rfl) L x) 0
  rw [h]
  change (List.ofFn x).foldr (· || ·) false = decide (∃ i : Fin L, x i = true)
  have hfold : ∀ {k : ℕ} (y : Fin k → Bool),
      (List.ofFn y).foldr (· || ·) false = decide (∃ i : Fin k, y i = true) := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Bool.eq_iff_iff, Bool.or_eq_true,
        decide_eq_true_iff, decide_eq_true_iff, Fin.exists_fin_succ]
  exact hfold x

/-- Size bound for `orListCircuit`. -/
theorem size_orListCircuit_le (L : ℕ) :
    (orListCircuit L).size ≤ 4 * max 1 L := by
  rw [orListCircuit, size_mapInputs]
  have h := size_foldListCircuit_le 1 or2Circuit (fun _ => false) L
  rw [size_or2Circuit] at h
  omega

/-- Depth bound for `orListCircuit`. -/
theorem depth_orListCircuit_le (L : ℕ) :
    (orListCircuit L).depth ≤ Nat.clog 2 (max 1 L) + 1 := by
  rw [orListCircuit]
  refine (depth_mapInputs_le _ _).trans ?_
  have h := depth_foldListCircuit_le 1 or2Circuit (fun _ => false) L
  rw [depth_or2Circuit] at h
  omega

/-! ### Binary field (`BinaryField d`) addition, summation, and multiplication circuits -/

section BinaryFieldCircuits

variable {d : ℕ} (hd : d ≠ 0)

/-- Bitwise XOR circuit adding two `BinaryField d` elements (size `5 d`, depth `≤ 3`). -/
def bfAddCircuit (d : ℕ) : Circuit signature (2 * d) d :=
  Circuit.pi fun j : Fin d =>
    xor2Circuit.mapInputs ![finProdFinEquiv (0, j), finProdFinEquiv (1, j)]

/-- Correctness of `bfAddCircuit`. -/
theorem eval_bfAddCircuit (a b : BinaryField d) :
    (bfAddCircuit d).eval interpretation (encodeVec (BinaryField.equivBits hd) ![a, b]) =
      BinaryField.equivBits hd (a + b) := by
  funext j
  rw [bfAddCircuit, Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_mapInputs, eval_xor2Circuit]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, encodeVec_finProd,
    map_add, Pi.add_apply]
  rfl

/-- Size of `bfAddCircuit`. -/
theorem size_bfAddCircuit (d : ℕ) : (bfAddCircuit d).size = 5 * d := by
  rw [bfAddCircuit, Circuit.size_pi]
  simp [size_xor2Circuit, mul_comm]

/-- Depth bound for `bfAddCircuit`. -/
theorem depth_bfAddCircuit_le (d : ℕ) : (bfAddCircuit d).depth ≤ 3 := by
  rw [bfAddCircuit]
  refine Circuit.depth_pi_le _ fun j => (depth_mapInputs_le _ _).trans depth_xor2Circuit_le

/-- Balanced sum of `L` elements of `BinaryField d`. -/
def bfSumCircuit (L d : ℕ) : Circuit signature (L * d) d :=
  foldListCircuit d (bfAddCircuit d) (fun _ => false) L

/-- Correctness of `bfSumCircuit`. -/
theorem eval_bfSumCircuit (L : ℕ) (v : Fin L → BinaryField d) :
    (bfSumCircuit L d).eval interpretation (encodeVec (BinaryField.equivBits hd) v) =
      BinaryField.equivBits hd (∑ i : Fin L, v i) := by
  have h0 : BinaryField.equivBits hd (0 : BinaryField d) = fun _ => false := by
    rw [map_zero]; rfl
  rw [bfSumCircuit, ← h0,
    eval_foldListCircuit (BinaryField.equivBits hd) (· + ·) 0 add_assoc add_zero zero_add
      (bfAddCircuit d) (eval_bfAddCircuit hd) L v]
  congr 1
  have hfold : ∀ {k : ℕ} (y : Fin k → BinaryField d),
      (List.ofFn y).foldr (· + ·) 0 = ∑ i : Fin k, y i := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih => rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ]
  exact hfold v

/-- Size bound for `bfSumCircuit`. -/
theorem size_bfSumCircuit_le (L d : ℕ) :
    (bfSumCircuit L d).size ≤ 12 * max 1 L * d := by
  have h := size_foldListCircuit_le d (bfAddCircuit d) (fun _ => false) L
  rw [size_bfAddCircuit] at h
  calc (bfSumCircuit L d).size ≤ 2 * max 1 L * (d + 5 * d) := h
    _ = 12 * max 1 L * d := by ring

/-- Depth bound for `bfSumCircuit`. -/
theorem depth_bfSumCircuit_le (L d : ℕ) :
    (bfSumCircuit L d).depth ≤ 3 * Nat.clog 2 (max 1 L) + 1 := by
  rw [bfSumCircuit]
  have h := depth_foldListCircuit_le d (bfAddCircuit d) (fun _ => false) L
  have hadd := depth_bfAddCircuit_le d
  nlinarith

/-- Explicit bit formula for multiplication in `BinaryField d`. -/
private theorem bfMul_bit (a b : BinaryField d) (j : Fin d) :
    BinaryField.equivBits hd (a * b) j =
      ∑ p : Fin d × Fin d,
        if BinaryField.equivBits hd (AdjoinRoot.root (leastIrreducible d) ^ (p.1.val + p.2.val)) j
        then (BinaryField.equivBits hd a p.1 && BinaryField.equivBits hd b p.2)
        else false := by
  let B := BinaryField.equivBits hd
  let r := AdjoinRoot.root (leastIrreducible d)
  have expand (z : BinaryField d) : z = ∑ i : Fin d, bitEquiv.symm (B z i) • r ^ i.val := by
    simpa only [BinaryField.basis_apply hd, B, r, AddEquiv.symm_apply_apply] using
      BinaryField.equivBits_symm_apply hd (B z)
  have hab : a * b = ∑ p : Fin d × Fin d,
      bitEquiv.symm (B a p.1 * B b p.2) • r ^ (p.1.val + p.2.val) := by
    conv_lhs => rw [expand a, expand b, Finset.sum_mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, map_mul, ← pow_add]
  change B (a * b) j = _
  rw [hab, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases h1 : B a p.1 <;> cases h2 : B b p.2 <;>
    simp [B, r, bitEquiv_symm_false, bitEquiv_symm_true, Bool.mul_eq_and] <;> rfl

/-- Multiplication circuit for `BinaryField d`: depth `O(log d)`, size `O(d³)`. -/
noncomputable def bfMulCircuit (d : ℕ) (hd : d ≠ 0) : Circuit signature (2 * d) d :=
  let andLayer : Circuit signature (2 * d) (d * d) :=
    Circuit.pi fun idx : Fin (d * d) =>
      let p := finProdFinEquiv.symm idx
      and2Circuit.mapInputs
        ![finProdFinEquiv ((0 : Fin 2), p.1), finProdFinEquiv ((1 : Fin 2), p.2)]
  let r := AdjoinRoot.root (leastIrreducible d)
  let reduceLayer : Circuit signature (d * d) d :=
    Circuit.pi fun j : Fin d =>
      (xorListCircuit (d * d)).comp (Circuit.pi fun idx : Fin (d * d) =>
        let p := finProdFinEquiv.symm idx
        if BinaryField.equivBits hd (r ^ (p.1.val + p.2.val)) j then
          Circuit.wiring signature fun _ => idx
        else
          constBitCircuit (d * d) false)
  reduceLayer.comp andLayer

/-- Correctness of `bfMulCircuit`. -/
theorem eval_bfMulCircuit (a b : BinaryField d) :
    (bfMulCircuit d hd).eval interpretation (encodeVec (BinaryField.equivBits hd) ![a, b]) =
      BinaryField.equivBits hd (a * b) := by
  funext j
  rw [bfMulCircuit, Circuit.eval_comp, Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, eval_xorListCircuit, bfMul_bit hd a b j]
  rw [← Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin d × Fin d =>
      if BinaryField.equivBits hd (AdjoinRoot.root (leastIrreducible d) ^ (p.1.val + p.2.val)) j
      then (BinaryField.equivBits hd a p.1 && BinaryField.equivBits hd b p.2) else false)
    (fun idx => rfl)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Circuit.eval_pi]
  dsimp only
  split_ifs
  · rw [Circuit.eval_wiring, Function.comp_apply, Circuit.eval_pi]
    dsimp only
    rw [Circuit.eval_mapInputs, eval_and2Circuit]
    simp [encodeVec_finProd]
  · rw [eval_constBitCircuit]

/-- Size bound for `bfMulCircuit`. -/
theorem size_bfMulCircuit_le (d : ℕ) (hd : d ≠ 0) :
    (bfMulCircuit d hd).size ≤ 14 * d ^ 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
  rw [bfMulCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_pi]
  simp only [size_mapInputs, size_and2Circuit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  have hred : ∀ j : Fin d,
      ((xorListCircuit (d * d)).comp (Circuit.pi fun idx : Fin (d * d) =>
        if BinaryField.equivBits hd
            (AdjoinRoot.root (leastIrreducible d) ^
              ((finProdFinEquiv.symm idx).1.val + (finProdFinEquiv.symm idx).2.val)) j
        then Circuit.wiring signature fun _ => idx
        else constBitCircuit (d * d) false)).size ≤ 13 * (d * d) := by
    intro j
    rw [Circuit.size_comp, Circuit.size_pi]
    have h1 : (∑ idx : Fin (d * d),
        (if BinaryField.equivBits hd
            (AdjoinRoot.root (leastIrreducible d) ^
              ((finProdFinEquiv.symm idx).1.val + (finProdFinEquiv.symm idx).2.val)) j
          then Circuit.wiring signature fun _ => idx
          else constBitCircuit (d * d) false).size) ≤ d * d := by
      calc ∑ idx : Fin (d * d), _ ≤ ∑ _idx : Fin (d * d), 1 :=
            Finset.sum_le_sum fun idx _ => by split_ifs <;> simp [size_constBitCircuit]
        _ = d * d := by simp
    have h2 := size_xorListCircuit_le (d * d)
    rw [max_eq_right hdd1] at h2
    omega
  have hsum : (∑ j : Fin d,
      ((xorListCircuit (d * d)).comp (Circuit.pi fun idx : Fin (d * d) =>
        if BinaryField.equivBits hd
            (AdjoinRoot.root (leastIrreducible d) ^
              ((finProdFinEquiv.symm idx).1.val + (finProdFinEquiv.symm idx).2.val)) j
        then Circuit.wiring signature fun _ => idx
        else constBitCircuit (d * d) false)).size) ≤ d * (13 * (d * d)) :=
    (Finset.sum_le_sum fun j _ => hred j).trans (by simp)
  nlinarith

/-- Depth bound for `bfMulCircuit`. -/
theorem depth_bfMulCircuit_le (d : ℕ) (hd : d ≠ 0) :
    (bfMulCircuit d hd).depth ≤ 6 * Nat.clog 2 d + 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
  rw [bfMulCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hand : (Circuit.pi fun idx : Fin (d * d) =>
      and2Circuit.mapInputs ![finProdFinEquiv ((0 : Fin 2), (finProdFinEquiv.symm idx).1),
        finProdFinEquiv ((1 : Fin 2), (finProdFinEquiv.symm idx).2)]).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => (depth_mapInputs_le _ _).trans (by rw [depth_and2Circuit])
  have hred : ∀ j : Fin d,
      ((xorListCircuit (d * d)).comp (Circuit.pi fun idx : Fin (d * d) =>
        if BinaryField.equivBits hd
            (AdjoinRoot.root (leastIrreducible d) ^
              ((finProdFinEquiv.symm idx).1.val + (finProdFinEquiv.symm idx).2.val)) j
        then Circuit.wiring signature fun _ => idx
        else constBitCircuit (d * d) false)).depth ≤ 6 * Nat.clog 2 d + 2 := by
    intro j
    refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 := depth_xorListCircuit_le (d * d)
    rw [max_eq_right hdd1] at h1
    have hclog : Nat.clog 2 (d * d) ≤ 2 * Nat.clog 2 d := by
      refine Nat.clog_le_of_le_pow ?_
      calc d * d ≤ 2 ^ Nat.clog 2 d * 2 ^ Nat.clog 2 d :=
            Nat.mul_le_mul (Nat.le_pow_clog (by decide) d) (Nat.le_pow_clog (by decide) d)
        _ = 2 ^ (2 * Nat.clog 2 d) := by rw [← pow_add, two_mul]
    have h2 : (Circuit.pi fun idx : Fin (d * d) =>
        if BinaryField.equivBits hd
            (AdjoinRoot.root (leastIrreducible d) ^
              ((finProdFinEquiv.symm idx).1.val + (finProdFinEquiv.symm idx).2.val)) j
        then Circuit.wiring signature fun _ => idx
        else constBitCircuit (d * d) false).depth ≤ 1 :=
      Circuit.depth_pi_le _ fun _ => by split_ifs <;> simp [depth_constBitCircuit]
    omega
  have hred_all := Circuit.depth_pi_le _ hred
  dsimp only
  omega

/-! ### Matrix multiplication and balanced matrix product over `BinaryField d` -/

/-- Bitstring encoding of an `N × N` matrix over `BinaryField d` into `N * N * d` bits. -/
noncomputable def matEncode (N : ℕ) (hd : d ≠ 0)
    (A : Matrix (Fin N) (Fin N) (BinaryField d)) : BitString (N * N * d) :=
  encodeVec (BinaryField.equivBits hd) fun ij : Fin (N * N) =>
    let p := finProdFinEquiv.symm ij; A p.1 p.2

/-- Coordinate formula for `matEncode`. -/
theorem matEncode_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) (BinaryField d))
    (i j : Fin N) (b : Fin d) :
    matEncode N hd A (finProdFinEquiv (finProdFinEquiv (i, j), b)) =
      BinaryField.equivBits hd (A i j) b := by
  simp only [matEncode, encodeVec_finProd, Equiv.symm_apply_apply]

/-- Matrix multiplication circuit for `N × N` matrices over `BinaryField d`. -/
noncomputable def matMulCircuit (N d : ℕ) (hd : d ≠ 0) :
    Circuit signature (2 * (N * N * d)) (N * N * d) :=
  let prodCircuit (ijk : Fin (N * N * N)) : Circuit signature (2 * (N * N * d)) d :=
    let p := finProdFinEquiv.symm ijk
    let ij := finProdFinEquiv.symm p.1
    let i := ij.1
    let j := ij.2
    let k := p.2
    (bfMulCircuit d hd).mapInputs fun idx : Fin (2 * d) =>
      let q := finProdFinEquiv.symm idx
      if q.1 = 0 then
        finProdFinEquiv (0, finProdFinEquiv (finProdFinEquiv (i, k), q.2))
      else
        finProdFinEquiv (1, finProdFinEquiv (finProdFinEquiv (k, j), q.2))
  let allProds : Circuit signature (2 * (N * N * d)) (N * N * N * d) :=
    piBlock prodCircuit
  let sumCircuit (ij : Fin (N * N)) : Circuit signature (N * N * N * d) d :=
    (bfSumCircuit N d).mapInputs fun idx : Fin (N * d) =>
      let q := finProdFinEquiv.symm idx
      finProdFinEquiv (finProdFinEquiv (ij, q.1), q.2)
  (piBlock sumCircuit).comp allProds

/-- Correctness of `matMulCircuit`. -/
theorem eval_matMulCircuit (N : ℕ) (A B : Matrix (Fin N) (Fin N) (BinaryField d)) :
    (matMulCircuit N d hd).eval interpretation (encodeVec (matEncode N hd) ![A, B]) =
      matEncode N hd (A * B) := by
  funext idx
  obtain ⟨⟨ij, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  rw [matMulCircuit, Circuit.eval_comp, eval_piBlock, Circuit.eval_mapInputs]
  trans (bfSumCircuit N d).eval interpretation
      (encodeVec (BinaryField.equivBits hd) fun k : Fin N => A i k * B k j) b
  · congr 1
    funext idx2
    obtain ⟨⟨k, b2⟩, rfl⟩ := finProdFinEquiv.surjective idx2
    simp only [Function.comp_apply, Equiv.symm_apply_apply, encodeVec_finProd]
    rw [eval_piBlock, Circuit.eval_mapInputs]
    trans (bfMulCircuit d hd).eval interpretation
        (encodeVec (BinaryField.equivBits hd) ![A i k, B k j]) b2
    · congr 1
      funext idx3
      obtain ⟨⟨c, b3⟩, rfl⟩ := finProdFinEquiv.surjective idx3
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases c <;> simp [encodeVec_finProd, matEncode_apply]
    · rw [eval_bfMulCircuit hd]
  · rw [eval_bfSumCircuit hd, matEncode_apply]
    rfl

/-- Size bound for `matMulCircuit`. -/
theorem size_matMulCircuit_le (N d : ℕ) (hd : d ≠ 0) :
    (matMulCircuit N d hd).size ≤ 26 * max 1 N ^ 3 * d ^ 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hNle : N ≤ max 1 N := le_max_right 1 N
  rw [matMulCircuit, Circuit.size_comp, size_piBlock, size_piBlock]
  simp only [size_mapInputs]
  have h1 : (∑ _ijk : Fin (N * N * N), (bfMulCircuit d hd).size) ≤
      max 1 N ^ 3 * (14 * d ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hN3 : N * N * N ≤ max 1 N ^ 3 := by
      rw [pow_succ, pow_succ, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul hNle hNle) hNle
    exact Nat.mul_le_mul hN3 (size_bfMulCircuit_le d hd)
  have h2 : (∑ _ij : Fin (N * N), (bfSumCircuit N d).size) ≤
      max 1 N ^ 3 * (12 * d ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hN2 : N * N ≤ max 1 N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hNle hNle
    have hdle : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
    calc N * N * (bfSumCircuit N d).size
        ≤ max 1 N ^ 2 * (12 * max 1 N * d) :=
          Nat.mul_le_mul hN2 (size_bfSumCircuit_le N d)
      _ = max 1 N ^ 3 * (12 * d) := by ring
      _ ≤ max 1 N ^ 3 * (12 * d ^ 3) := by gcongr
  calc (∑ _k : Fin (N * N * N), (bfMulCircuit d hd).size) +
          (∑ _k : Fin (N * N), (bfSumCircuit N d).size)
      ≤ max 1 N ^ 3 * (14 * d ^ 3) + max 1 N ^ 3 * (12 * d ^ 3) := Nat.add_le_add h1 h2
    _ = 26 * max 1 N ^ 3 * d ^ 3 := by ring

/-- Depth bound for `matMulCircuit`. -/
theorem depth_matMulCircuit_le (N d : ℕ) (hd : d ≠ 0) :
    (matMulCircuit N d hd).depth ≤ 6 * Nat.clog 2 d + 3 * Nat.clog 2 (max 1 N) + 4 := by
  rw [matMulCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  refine (Nat.add_le_add
    (depth_piBlock_le _ fun _ => (depth_mapInputs_le _ _).trans (depth_bfSumCircuit_le N d))
    (depth_piBlock_le _ fun _ => (depth_mapInputs_le _ _).trans (depth_bfMulCircuit_le d hd))).trans
    ?_
  omega

/-- Balanced product of `L` matrices of size `N × N` over `BinaryField d`. -/
noncomputable def matProdListCircuit (L N d : ℕ) (hd : d ≠ 0) :
    Circuit signature (L * (N * N * d)) (N * N * d) :=
  foldListCircuit (N * N * d) (matMulCircuit N d hd) (matEncode N hd 1) L

/-- Correctness of `matProdListCircuit`. -/
theorem eval_matProdListCircuit (L N : ℕ)
    (As : Fin L → Matrix (Fin N) (Fin N) (BinaryField d)) :
    (matProdListCircuit L N d hd).eval interpretation (encodeVec (matEncode N hd) As) =
      matEncode N hd (List.ofFn As).prod := by
  rw [matProdListCircuit,
    eval_foldListCircuit (matEncode N hd) (· * ·) 1 mul_assoc mul_one one_mul
      (matMulCircuit N d hd) (eval_matMulCircuit hd N) L As]
  congr 1

/-- Size bound for `matProdListCircuit`. -/
theorem size_matProdListCircuit_le (L N d : ℕ) (hd : d ≠ 0) :
    (matProdListCircuit L N d hd).size ≤ 54 * max 1 L * max 1 N ^ 3 * d ^ 3 := by
  have hN1 : 1 ≤ max 1 N := le_max_left 1 N
  have hNle : N ≤ max 1 N := le_max_right 1 N
  have h := size_foldListCircuit_le (N * N * d) (matMulCircuit N d hd) (matEncode N hd 1) L
  have hm := size_matMulCircuit_le N d hd
  have h1 : N * N * d ≤ max 1 N ^ 3 * d ^ 3 := by
    have hN3 : N * N ≤ max 1 N ^ 3 := by
      have : N * N ≤ max 1 N * max 1 N := Nat.mul_le_mul hNle hNle
      have : max 1 N * max 1 N ≤ max 1 N ^ 3 := by
        rw [pow_succ, pow_succ, pow_one]; nlinarith
      omega
    have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
    exact Nat.mul_le_mul hN3 hd3
  calc (matProdListCircuit L N d hd).size
      ≤ 2 * max 1 L * (N * N * d + (matMulCircuit N d hd).size) := h
    _ ≤ 2 * max 1 L * (max 1 N ^ 3 * d ^ 3 + 26 * max 1 N ^ 3 * d ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add h1 hm)
    _ = 54 * max 1 L * max 1 N ^ 3 * d ^ 3 := by ring

/-- Depth bound for `matProdListCircuit`. -/
theorem depth_matProdListCircuit_le (L N d : ℕ) (hd : d ≠ 0) :
    (matProdListCircuit L N d hd).depth ≤
      Nat.clog 2 (max 1 L) * (6 * Nat.clog 2 d + 3 * Nat.clog 2 (max 1 N) + 4) + 1 := by
  rw [matProdListCircuit]
  have h := depth_foldListCircuit_le (N * N * d) (matMulCircuit N d hd) (matEncode N hd 1) L
  have hm := depth_matMulCircuit_le N d hd
  nlinarith

end BinaryFieldCircuits

end CslibFrontier.BinaryFieldCircuits
