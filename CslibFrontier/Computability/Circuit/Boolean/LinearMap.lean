module

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Bounded-Fan-In De Morgan Boolean Circuits for `𝔽₂`-Linear Maps

This module constructs bounded-fan-in (`≤ 2`) Boolean circuits over the De Morgan signature
`Cslib.Circuits.Boolean.signature` computing arbitrary `𝔽₂`-linear maps `x ↦ A x`
(`A : Matrix (Fin ℓ) (Fin n) (ZMod 2)`). Each output coordinate is synthesized as a balanced
binary XOR tree of depth `≤ 3 * ⌈log₂ n⌉ + 1` and size `≤ 5 * n + 1`, yielding a multi-output
circuit of depth `O(log n)` and size `O(n ℓ)` without gate duplication.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.evalLinearMap`: bitstring evaluation of an
  `𝔽₂`-linear matrix `A : Matrix (Fin ℓ) (Fin n) (ZMod 2)`.
* `CslibFrontier.Computability.Circuit.Boolean.xor2Circuit`: 2-input De Morgan XOR circuit.
* `CslibFrontier.Computability.Circuit.Boolean.combineXor`: binary XOR gate composition of two
  1-output Boolean circuits.
* `CslibFrontier.Computability.Circuit.Boolean.rowLinearCircuit`: balanced XOR-tree circuit
  computing a single `𝔽₂`-linear functional.
* `CslibFrontier.Computability.Circuit.Boolean.linearMatrixCircuit`: multi-output fan-in-2 circuit
  computing `evalLinearMap A`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.eval_rowLinearCircuit`: semantic correctness of
  `rowLinearCircuit`.
* `CslibFrontier.Computability.Circuit.Boolean.size_rowLinearCircuit_le` and
  `CslibFrontier.Computability.Circuit.Boolean.depth_rowLinearCircuit_le`: `≤ 5 * n + 1` size and
  `≤ 3 * ⌈log₂ n⌉ + 1` depth bounds for a single `𝔽₂`-linear functional.
* `CslibFrontier.Computability.Circuit.Boolean.linearMatrixCircuit_spec`: fan-in `≤ 2`, semantic
  correctness, `≤ 3 * ⌈log₂ n⌉ + 1` depth, and `≤ (5 * n + 1) * ℓ` size bounds for
  `linearMatrixCircuit A`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Matrix Finset

/-- Convert a Boolean bit to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Convert an element of `ZMod 2` to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
@[expose] def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Evaluate an `𝔽₂`-linear map `A : Matrix (Fin ℓ) (Fin n) (ZMod 2)` on a Boolean vector. -/
@[expose] def evalLinearMap {n ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin n) (ZMod 2))
    (x : Fin n → Bool) : Fin ℓ → Bool :=
  fun j ↦ zmod2ToBool (dotProduct (A j) (fun i ↦ boolToZMod2 (x i)))

/-- Two-input De Morgan Boolean circuit computing `a ^^ b` (`size = 5`, `depth ≤ 3`). -/
def xor2Circuit : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature 2 1 :=
  ((Cslib.Circuits.Formula.input 0).xor (Cslib.Circuits.Formula.input 1)).toCircuit

theorem eval_xor2Circuit (y : Fin 2 → Bool) :
    xor2Circuit.eval Cslib.Circuits.Boolean.interpretation y 0 = (y 0 ^^ y 1) := by
  simp [xor2Circuit]

theorem size_xor2Circuit : xor2Circuit.size = 5 := by
  simp [xor2Circuit]

theorem depth_xor2Circuit_le : xor2Circuit.depth ≤ 3 := by
  refine (Cslib.Circuits.Formula.depth_toCircuit_le _).trans ?_
  exact (Cslib.Circuits.Formula.depth_xor_le _ _).trans (by simp)

/-- Constant-`false` 1-output De Morgan Boolean circuit (`size = 1`, `depth ≤ 1`). -/
def constFalseCircuit (n : ℕ) : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 :=
  (Cslib.Circuits.Formula.const false).toCircuit

/-- Single-wire input Boolean circuit (`size = 0`, `depth = 0`). -/
def inputBitCircuit (n : ℕ) (i : Fin n) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 :=
  Cslib.Circuits.Circuit.wiring Cslib.Circuits.Boolean.signature fun _ ↦ i

/-- Combine two 1-output circuits over `Boolean.signature` by a shared XOR gadget without
duplicating subcircuits (`size = c₁.size + c₂.size + 5`, `depth ≤ max c₁.depth c₂.depth + 3`). -/
def combineXor {n : ℕ} (c₁ c₂ : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 :=
  xor2Circuit.comp (c₁.append c₂)

theorem eval_combineXor {n : ℕ}
    (c₁ c₂ : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) (x : Fin n → Bool) :
    (combineXor c₁ c₂).eval Cslib.Circuits.Boolean.interpretation x 0 =
      (c₁.eval Cslib.Circuits.Boolean.interpretation x 0 ^^
        c₂.eval Cslib.Circuits.Boolean.interpretation x 0) := by
  rw [combineXor, Cslib.Circuits.Circuit.eval_comp, eval_xor2Circuit,
    Cslib.Circuits.Circuit.eval_append]
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [h0, h1, Fin.append_left, Fin.append_right]

theorem size_combineXor {n : ℕ}
    (c₁ c₂ : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    (combineXor c₁ c₂).size = c₁.size + c₂.size + 5 := by
  rw [combineXor, Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_append,
    size_xor2Circuit]

theorem depth_combineXor_le {n : ℕ}
    (c₁ c₂ : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    (combineXor c₁ c₂).depth ≤ max c₁.depth c₂.depth + 3 := by
  refine (Cslib.Circuits.Circuit.depth_comp_le _ _).trans ?_
  have hd := depth_xor2Circuit_le
  have ha := Cslib.Circuits.Circuit.depth_append_le c₁ c₂
  omega

/-- Balanced binary XOR-tree Boolean circuit computing
`zmod2ToBool (dotProduct r (fun i ↦ boolToZMod2 (x i)))` in depth `≤ 3 * ⌈log₂ n⌉ + 1` and size
`≤ 5 * n + 1`. -/
def rowLinearCircuit {n : ℕ} (r : Fin n → ZMod 2) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 :=
  ((List.finRange n).filter fun i ↦ decide (r i = 1)).balancedFold
    combineXor (constFalseCircuit n) (inputBitCircuit n)

private instance instAssocBxor : Std.Associative (· ^^ · : Bool → Bool → Bool) where
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private instance instLawfulIdBxor : Std.LawfulIdentity (· ^^ · : Bool → Bool → Bool) false where
  left_id a := by cases a <;> rfl
  right_id a := by cases a <;> rfl

private lemma foldr_bxor_eq_zmod2ToBool_sum {α : Type*} (l : List α) (g : α → Bool) :
    (l.map g).foldr (· ^^ ·) false = zmod2ToBool ((l.map fun a ↦ boolToZMod2 (g a)).sum) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih]
      generalize (List.map (fun x ↦ boolToZMod2 (g x)) rest).sum = s
      cases g a <;> revert s <;> decide

theorem eval_rowLinearCircuit {n : ℕ} (r : Fin n → ZMod 2) (x : Fin n → Bool) :
    (rowLinearCircuit r).eval Cslib.Circuits.Boolean.interpretation x 0 =
      zmod2ToBool (dotProduct r (fun i ↦ boolToZMod2 (x i))) := by
  let supp := (List.finRange n).filter fun i : Fin n ↦ decide (r i = 1)
  have hhom := List.balancedFold_hom
    (f := inputBitCircuit n) (e := constFalseCircuit n)
    (fun c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 ↦
      c.eval Cslib.Circuits.Boolean.interpretation x 0)
    (fun c₁ c₂ ↦ eval_combineXor c₁ c₂ x) supp
  dsimp only [rowLinearCircuit]
  rw [hhom, List.balancedFold_eq_foldr]
  have hconst : (constFalseCircuit n).eval Cslib.Circuits.Boolean.interpretation x 0 = false := by
    simp [constFalseCircuit]
  have hinp : ((fun c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 ↦
      c.eval Cslib.Circuits.Boolean.interpretation x 0) ∘ inputBitCircuit n) = x := by
    ext i; simp [inputBitCircuit]
  rw [hconst, hinp, foldr_bxor_eq_zmod2ToBool_sum]
  congr 1
  have hlist_sum : (supp.map fun a ↦ boolToZMod2 (x a)).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i ↦ r i = 1), boolToZMod2 (x i) := by
    have htoFinset : supp.toFinset = (Finset.univ : Finset (Fin n)).filter (fun i ↦ r i = 1) := by
      ext i
      simp [supp]
    have hnd : supp.Nodup := (List.nodup_finRange n).filter _
    rw [← htoFinset, List.sum_toFinset _ hnd]
  rw [hlist_sum, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ r i = 1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬r i = 1),
      r i * boolToZMod2 (x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne1 : r i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hr0 : r i = 0 := by
      have : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
      exact this (r i) hne1
    simp [hr0]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hr1 : r i = 1 := (Finset.mem_filter.mp hi).2
  simp [hr1]

theorem size_rowLinearCircuit_le {n : ℕ} (r : Fin n → ZMod 2) :
    (rowLinearCircuit r).size ≤ 5 * n + 1 := by
  let supp := (List.finRange n).filter fun i : Fin n ↦ decide (r i = 1)
  have hlen : supp.length ≤ n :=
    (List.length_filter_le _ _).trans_eq (List.length_finRange)
  by_cases hemp : supp = []
  · dsimp only [rowLinearCircuit]
    change (supp.balancedFold combineXor (constFalseCircuit n) (inputBitCircuit n)).size ≤ _
    rw [hemp, List.balancedFold_nil]
    simp [constFalseCircuit]
  · have hind : (supp.balancedFold combineXor (constFalseCircuit n) (inputBitCircuit n)).size + 5 ≤
        5 * supp.length := by
      refine List.balancedFold_induction
        (p := fun (l : List (Fin n))
            (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) ↦
          l ≠ [] → c.size + 5 ≤ 5 * l.length)
        (fun h ↦ absurd rfl h)
        (fun i _ ↦ by simp [inputBitCircuit])
        (fun l₁ l₂ c₁ c₂ h₁ h₂ ih₁ ih₂ _ ↦ ?_) supp hemp
      have := ih₁ h₁
      have := ih₂ h₂
      rw [size_combineXor, List.length_append]
      omega
    dsimp only [rowLinearCircuit]
    change (supp.balancedFold combineXor (constFalseCircuit n) (inputBitCircuit n)).size ≤ _
    omega

theorem depth_rowLinearCircuit_le {n : ℕ} (r : Fin n → ZMod 2) :
    (rowLinearCircuit r).depth ≤ 3 * Nat.clog 2 n + 1 := by
  let supp := (List.finRange n).filter fun i : Fin n ↦ decide (r i = 1)
  have hlen : supp.length ≤ n :=
    (List.length_filter_le _ _).trans_eq (List.length_finRange)
  have hfold := List.apply_balancedFold_le
    (fun c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1 ↦ c.depth)
    (c := 3) (D := 1) (fun c₁ c₂ ↦ depth_combineXor_le c₁ c₂)
    (l := supp) (f := inputBitCircuit n) (e := constFalseCircuit n)
    (fun i _ ↦ by simp [inputBitCircuit])
    (fun _ ↦ (Cslib.Circuits.Formula.depth_toCircuit_le _).trans (by simp))
  have hclog : Nat.clog 2 supp.length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hlen
  dsimp only [rowLinearCircuit]
  change (supp.balancedFold combineXor (constFalseCircuit n) (inputBitCircuit n)).depth ≤ _
  omega

/-- Multi-output bounded-fan-in (`≤ 2`) De Morgan Boolean circuit computing `evalLinearMap A`
with depth `≤ 3 * ⌈log₂ n⌉ + 1` and size `≤ (5 * n + 1) * ℓ`. -/
def linearMatrixCircuit {n ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin n) (ZMod 2)) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n ℓ :=
  Cslib.Circuits.Circuit.pi fun j ↦ rowLinearCircuit (A j)

theorem linearMatrixCircuit_spec {n ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin n) (ZMod 2)) :
    (linearMatrixCircuit A).FanInAtMost 2 ∧
    (linearMatrixCircuit A).Computes Cslib.Circuits.Boolean.interpretation (evalLinearMap A) ∧
    (linearMatrixCircuit A).depth ≤ 3 * Nat.clog 2 n + 1 ∧
    (linearMatrixCircuit A).size ≤ (5 * n + 1) * ℓ := by
  refine ⟨Cslib.Circuits.Circuit.fanInAtMost_two _, ?_, ?_, ?_⟩
  · intro x
    ext j
    rw [linearMatrixCircuit, Cslib.Circuits.Circuit.eval_pi]
    dsimp only
    rw [eval_rowLinearCircuit]
    rfl
  · exact Cslib.Circuits.Circuit.depth_pi_le _ fun j ↦ depth_rowLinearCircuit_le (A j)
  · rw [linearMatrixCircuit, Cslib.Circuits.Circuit.size_pi]
    calc
      ∑ j : Fin ℓ, (rowLinearCircuit (A j)).size ≤ ∑ _j : Fin ℓ, (5 * n + 1) :=
        Finset.sum_le_sum fun j _ ↦ size_rowLinearCircuit_le (A j)
      _ = (5 * n + 1) * ℓ := by simp [Nat.mul_comm]

end CslibFrontier.Computability.Circuit.Boolean
