module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Formula

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Simulating Boolean Formulas by Deterministic Branching Programs

This module formalizes exact linear-size compilation from Boolean formulas to deterministic
branching programs:

* `deMorganToBranchingProgram`: compiles any De Morgan formula `F` over `m` Boolean variables into
  a deterministic branching program of size `F.leafSize + 2` computing the same Boolean function
  (`eval_deMorganToBranchingProgram`, `size_deMorganToBranchingProgram`).
* `unboundedToDeMorgan`: converts any unbounded fan-in Boolean formula (`AND`/`OR`/`NOT`) into an
  equivalent De Morgan formula with the exact same leaf size (`eval_unboundedToDeMorgan`,
  `leafSize_unboundedToDeMorgan`).
* `unboundedToBranchingProgram`: composes the two translations to simulate any unbounded fan-in
  Boolean formula `F` by a branching program of size `F.leafSize + 2`.
-/

public section

namespace CslibFrontier.Computability.BranchingProgram

open Cslib Cslib.Circuits Cslib.BranchingPrograms

/-- Intermediate state of compiling a De Morgan formula onto a topologically ordered `k`-node
branching-program prefix. -/
private structure CompiledBP (m k : ℕ) where
  size : ℕ
  hsize : k ≤ size
  nodes : BranchingProgram.Nodes (Fin m) Bool size
  entry : Fin size

/-- Compile a De Morgan formula `F` onto an existing sequence of `k` nodes with exit targets `t`
(for `true`) and `f` (for `false`), adding exactly `F.leafSize` query nodes. -/
private def compileDeMorgan {m : ℕ} :
    Formula Boolean.signature m →
    {k : ℕ} → BranchingProgram.Nodes (Fin m) Bool k → Fin k → Fin k → CompiledBP m k
  | .input i, k, nodes, t, f =>
    ⟨k + 1, Nat.le_succ k, nodes.node (.branch i (fun b => if b then t else f)), Fin.last k⟩
  | .gate (.const b) _, k, nodes, t, f =>
    ⟨k, le_rfl, nodes, if b then t else f⟩
  | .gate .not args, _, nodes, t, f =>
    compileDeMorgan (args 0) nodes f t
  | .gate .and args, _, nodes, t, f =>
    let cB := compileDeMorgan (args 1) nodes t f
    let cA := compileDeMorgan (args 0) cB.nodes cB.entry (f.castLE cB.hsize)
    ⟨cA.size, le_trans cB.hsize cA.hsize, cA.nodes, cA.entry⟩
  | .gate .or args, _, nodes, t, f =>
    let cB := compileDeMorgan (args 1) nodes t f
    let cA := compileDeMorgan (args 0) cB.nodes (t.castLE cB.hsize) cB.entry
    ⟨cA.size, le_trans cB.hsize cA.hsize, cA.nodes, cA.entry⟩

private theorem compileDeMorgan_size {m : ℕ} (F : Formula Boolean.signature m) :
    ∀ {k : ℕ} (nodes : BranchingProgram.Nodes (Fin m) Bool k) (t f : Fin k),
      (compileDeMorgan F nodes t f).size = k + F.leafSize := by
  induction F with
  | input _ =>
    intro k nodes t f
    rfl
  | gate op args ih =>
    cases op with
    | const b =>
      intro k nodes t f
      simp [compileDeMorgan, Formula.leafSize]
    | not =>
      intro k nodes t f
      simpa [compileDeMorgan, Formula.leafSize, Fin.sum_univ_one] using ih 0 nodes f t
    | and =>
      intro k nodes t f
      simp only [compileDeMorgan, Formula.leafSize, Fin.sum_univ_two]
      rw [ih 0, ih 1]
      omega
    | or =>
      intro k nodes t f
      simp only [compileDeMorgan, Formula.leafSize, Fin.sum_univ_two]
      rw [ih 0, ih 1]
      omega

private theorem compileDeMorgan_spec {m : ℕ} (F : Formula Boolean.signature m) :
    ∀ {k : ℕ} (nodes : BranchingProgram.Nodes (Fin m) Bool k) (t f : Fin k) (x : BitString m),
      (∀ v : Fin k,
        (compileDeMorgan F nodes t f).nodes.eval x (v.castLE (compileDeMorgan F nodes t f).hsize) =
          nodes.eval x v) ∧
      (compileDeMorgan F nodes t f).nodes.eval x (compileDeMorgan F nodes t f).entry =
        if F.eval Boolean.interpretation x then nodes.eval x t else nodes.eval x f := by
  induction F with
  | input i =>
    intro k nodes t f x
    refine ⟨fun v => ?_, ?_⟩
    · change (nodes.node (.branch i (fun b => if b then t else f))).eval x v.castSucc =
        nodes.eval x v
      exact BranchingProgram.Nodes.eval_node_castSucc nodes
        (.branch i (fun b => if b then t else f)) x v
    · simp only [compileDeMorgan, BranchingProgram.Nodes.eval_node_last_branch, Formula.eval_input]
      by_cases hx : x i = true <;> simp [hx]
  | gate op args ih =>
    cases op with
    | const b =>
      intro k nodes t f x
      cases b <;> simp [compileDeMorgan, Boolean.interpretation]
    | not =>
      intro k nodes t f x
      obtain ⟨hpres, heval⟩ := ih 0 nodes f t x
      refine ⟨hpres, ?_⟩
      simp only [compileDeMorgan, Formula.eval_gate, Boolean.interpretation]
      rw [heval]
      by_cases hb : (args 0).eval Boolean.interpretation x = true <;> simp [hb]
    | and =>
      intro k nodes t f x
      set cB := compileDeMorgan (args 1) nodes t f
      set cA := compileDeMorgan (args 0) cB.nodes cB.entry (f.castLE cB.hsize)
      obtain ⟨hpresB, hevalB⟩ := ih 1 nodes t f x
      obtain ⟨hpresA, hevalA⟩ := ih 0 cB.nodes cB.entry (f.castLE cB.hsize) x
      refine ⟨fun v => ?_, ?_⟩
      · change cA.nodes.eval x ((v.castLE cB.hsize).castLE cA.hsize) = nodes.eval x v
        rw [hpresA (v.castLE cB.hsize), hpresB v]
      · simp only [compileDeMorgan, Formula.eval_gate, Boolean.interpretation]
        change cA.nodes.eval x cA.entry = _
        rw [hevalA, hevalB, hpresB f]
        by_cases h0 : (args 0).eval Boolean.interpretation x = true <;>
          by_cases h1 : (args 1).eval Boolean.interpretation x = true <;> simp [h0, h1]
    | or =>
      intro k nodes t f x
      set cB := compileDeMorgan (args 1) nodes t f
      set cA := compileDeMorgan (args 0) cB.nodes (t.castLE cB.hsize) cB.entry
      obtain ⟨hpresB, hevalB⟩ := ih 1 nodes t f x
      obtain ⟨hpresA, hevalA⟩ := ih 0 cB.nodes (t.castLE cB.hsize) cB.entry x
      refine ⟨fun v => ?_, ?_⟩
      · change cA.nodes.eval x ((v.castLE cB.hsize).castLE cA.hsize) = nodes.eval x v
        rw [hpresA (v.castLE cB.hsize), hpresB v]
      · simp only [compileDeMorgan, Formula.eval_gate, Boolean.interpretation]
        change cA.nodes.eval x cA.entry = _
        rw [hevalA, hevalB, hpresB t]
        by_cases h0 : (args 0).eval Boolean.interpretation x = true <;>
          by_cases h1 : (args 1).eval Boolean.interpretation x = true <;> simp [h0, h1]

/-- Compile any De Morgan formula `F` into a deterministic branching program of size
`F.leafSize + 2` computing the same Boolean function. -/
def deMorganToBranchingProgram {m : ℕ} (F : Formula Boolean.signature m) :
    BranchingProgram (Fin m) Bool :=
  let base : BranchingProgram.Nodes (Fin m) Bool 2 :=
    (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)
  let c := compileDeMorgan F base ⟨1, by omega⟩ ⟨0, by omega⟩
  { size := c.size, nodes := c.nodes, start := c.entry }

/-- Semantic preservation for `deMorganToBranchingProgram`. -/
theorem eval_deMorganToBranchingProgram {m : ℕ} (F : Formula Boolean.signature m)
    (x : BitString m) :
    (deMorganToBranchingProgram F).eval x = F.eval Boolean.interpretation x := by
  let base : BranchingProgram.Nodes (Fin m) Bool 2 :=
    (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)
  have hspec := (compileDeMorgan_spec F base ⟨1, by omega⟩ ⟨0, by omega⟩ x).2
  have ht : base.eval x ⟨1, by omega⟩ = true :=
    BranchingProgram.Nodes.eval_node_last_sink _ true x
  have hf : base.eval x ⟨0, by omega⟩ = false := by
    change ((BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)).eval x
      (Fin.castSucc ⟨0, by omega⟩) = false
    rw [BranchingProgram.Nodes.eval_node_castSucc]
    exact BranchingProgram.Nodes.eval_node_last_sink _ false x
  change (compileDeMorgan F base ⟨1, by omega⟩ ⟨0, by omega⟩).nodes.eval x
    (compileDeMorgan F base ⟨1, by omega⟩ ⟨0, by omega⟩).entry = _
  rw [hspec, ht, hf]
  cases F.eval Boolean.interpretation x <;> rfl

/-- Exact size bound for `deMorganToBranchingProgram`: `size = F.leafSize + 2`. -/
theorem size_deMorganToBranchingProgram {m : ℕ} (F : Formula Boolean.signature m) :
    (deMorganToBranchingProgram F).size = F.leafSize + 2 := by
  change (compileDeMorgan F _ _ _).size = F.leafSize + 2
  rw [compileDeMorgan_size]
  omega

/-- Fold a list of De Morgan formulas by conjunction without increasing leaf size. -/
private def foldAnd {m : ℕ} : List (Formula Boolean.signature m) → Formula Boolean.signature m
  | [] => Formula.const true
  | f :: fs => f.and (foldAnd fs)

private theorem eval_foldAnd {m : ℕ} (fs : List (Formula Boolean.signature m)) (x : BitString m) :
    (foldAnd fs).eval Boolean.interpretation x =
      fs.all fun f => f.eval Boolean.interpretation x := by
  induction fs with
  | nil => simp [foldAnd]
  | cons f fs ih => simp [foldAnd, ih]

private theorem leafSize_foldAnd {m : ℕ} (fs : List (Formula Boolean.signature m)) :
    (foldAnd fs).leafSize = (fs.map Formula.leafSize).sum := by
  induction fs with
  | nil => simp [foldAnd]
  | cons f fs ih => simp [foldAnd, ih]

/-- Fold a list of De Morgan formulas by disjunction without increasing leaf size. -/
private def foldOr {m : ℕ} : List (Formula Boolean.signature m) → Formula Boolean.signature m
  | [] => Formula.const false
  | f :: fs => f.or (foldOr fs)

private theorem eval_foldOr {m : ℕ} (fs : List (Formula Boolean.signature m)) (x : BitString m) :
    (foldOr fs).eval Boolean.interpretation x =
      fs.any fun f => f.eval Boolean.interpretation x := by
  induction fs with
  | nil => simp [foldOr]
  | cons f fs ih => simp [foldOr, ih]

private theorem leafSize_foldOr {m : ℕ} (fs : List (Formula Boolean.signature m)) :
    (foldOr fs).leafSize = (fs.map Formula.leafSize).sum := by
  induction fs with
  | nil => simp [foldOr]
  | cons f fs ih => simp [foldOr, ih]

/-- Convert any unbounded fan-in Boolean formula (`AND`/`OR`/`NOT`) into an equivalent De Morgan
formula with the exact same leaf size. -/
def unboundedToDeMorgan {m : ℕ} :
    Formula Boolean.Unbounded.signature m → Formula Boolean.signature m
  | .input i => .input i
  | .gate .not args => (unboundedToDeMorgan (args 0)).not
  | .gate (.and _) args => foldAnd (List.ofFn fun j => unboundedToDeMorgan (args j))
  | .gate (.or _) args => foldOr (List.ofFn fun j => unboundedToDeMorgan (args j))

/-- Semantic preservation for `unboundedToDeMorgan`. -/
theorem eval_unboundedToDeMorgan {m : ℕ} (F : Formula Boolean.Unbounded.signature m)
    (x : BitString m) :
    (unboundedToDeMorgan F).eval Boolean.interpretation x =
      F.eval Boolean.Unbounded.interpretation x := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | not =>
      simp only [unboundedToDeMorgan, Formula.eval_not, Formula.eval_gate,
        Boolean.Unbounded.interpretation_not]
      exact congrArg (!·) (ih 0)
    | and _ =>
      simp only [unboundedToDeMorgan, Formula.eval_gate, Boolean.Unbounded.interpretation_and]
      rw [eval_foldAnd, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      simp [List.mem_ofFn, ih]
    | or _ =>
      simp only [unboundedToDeMorgan, Formula.eval_gate, Boolean.Unbounded.interpretation_or]
      rw [eval_foldOr, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp [List.mem_ofFn, ih]

/-- Leaf-size preservation for `unboundedToDeMorgan`. -/
theorem leafSize_unboundedToDeMorgan {m : ℕ} (F : Formula Boolean.Unbounded.signature m) :
    (unboundedToDeMorgan F).leafSize = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op with
    | not =>
      simpa [unboundedToDeMorgan, Formula.leafSize, Fin.sum_univ_one] using ih 0
    | and _ =>
      simp only [unboundedToDeMorgan, Formula.leafSize_gate]
      rw [leafSize_foldAnd, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun j _ => ih j
    | or _ =>
      simp only [unboundedToDeMorgan, Formula.leafSize_gate]
      rw [leafSize_foldOr, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun j _ => ih j

/-- Compile any unbounded fan-in Boolean formula `F` into an equivalent deterministic branching
program of size `F.leafSize + 2`. -/
def unboundedToBranchingProgram {m : ℕ} (F : Formula Boolean.Unbounded.signature m) :
    BranchingProgram (Fin m) Bool :=
  deMorganToBranchingProgram (unboundedToDeMorgan F)

/-- Semantic preservation for `unboundedToBranchingProgram`. -/
theorem eval_unboundedToBranchingProgram {m : ℕ} (F : Formula Boolean.Unbounded.signature m)
    (x : BitString m) :
    (unboundedToBranchingProgram F).eval x = F.eval Boolean.Unbounded.interpretation x := by
  rw [unboundedToBranchingProgram, eval_deMorganToBranchingProgram, eval_unboundedToDeMorgan]

/-- Exact size bound for `unboundedToBranchingProgram`: `size = F.leafSize + 2`. -/
theorem size_unboundedToBranchingProgram {m : ℕ} (F : Formula Boolean.Unbounded.signature m) :
    (unboundedToBranchingProgram F).size = F.leafSize + 2 := by
  rw [unboundedToBranchingProgram, size_deMorganToBranchingProgram, leafSize_unboundedToDeMorgan]

end CslibFrontier.Computability.BranchingProgram
