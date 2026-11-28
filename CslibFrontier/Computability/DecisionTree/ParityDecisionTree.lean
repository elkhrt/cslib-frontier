module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.ZMod.Basic

/-!
# Parity decision trees

A parity decision tree (PDT) over Boolean inputs in `ι → ZMod 2` queries the linear parity
`x ⬝ᵥ q` of an arbitrary query vector `q : ι → ZMod 2` at each internal node and branches on
whether the parity is `0` or `1`. Every ordinary `Cslib.DecisionTree` embeds into a parity
decision tree of the same depth via standard basis queries `Pi.single i 1`, so the parity
decision tree complexity `complexity f` is finite and bounded above by the number of variables.

## Main definitions

* `CslibFrontier.Computability.ParityDecisionTree`: parity decision trees on `ι → ZMod 2`.
* `CslibFrontier.Computability.ParityDecisionTree.eval`,
  `CslibFrontier.Computability.ParityDecisionTree.depth`,
  `CslibFrontier.Computability.ParityDecisionTree.Computes`.
* `CslibFrontier.Computability.ParityDecisionTree.ofDecisionTree`: depth-preserving embedding of
  `Cslib.DecisionTree` into `ParityDecisionTree`.
* `CslibFrontier.Computability.ParityDecisionTree.complexity`: minimum depth of a parity decision
  tree computing a function on `ι → ZMod 2`.

## Main results

* `CslibFrontier.Computability.ParityDecisionTree.eval_ofDecisionTree`: semantic agreement of
  `ofDecisionTree` with `Cslib.DecisionTree.eval` under `Cslib.BitString.toZModSpace`.
* `CslibFrontier.Computability.ParityDecisionTree.exists_computes`: every function on a finite
  vector space `ι → ZMod 2` is computed by a parity decision tree of depth at most `|ι|`.
* `CslibFrontier.Computability.ParityDecisionTree.complexity_le_card`:
  `complexity f ≤ Fintype.card ι`.
-/

public section

namespace CslibFrontier.Computability

open Cslib.BitString

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A parity decision tree (PDT) on `ι → ZMod 2` with outputs in `β`: each internal node queries
the parity `x ⬝ᵥ q` of a vector `q : ι → ZMod 2` and branches on `0` vs `1`. -/
inductive ParityDecisionTree (ι : Type*) (β : Type*) where
  /-- Output `b`. -/
  | leaf (b : β)
  /-- Query parity `x ⬝ᵥ q`, continuing with `ifZero` when `0` and `ifOne` when `1`. -/
  | node (q : ι → ZMod 2) (ifZero ifOne : ParityDecisionTree ι β)

namespace ParityDecisionTree

variable {ι β : Type*}

/-- Evaluate a parity decision tree on `x : ι → ZMod 2`. -/
def eval [Fintype ι] : ParityDecisionTree ι β → (ι → ZMod 2) → β
  | leaf b, _ => b
  | node q t₀ t₁, x => if x ⬝ᵥ q = 0 then t₀.eval x else t₁.eval x

/-- The structural depth of a parity decision tree. -/
def depth : ParityDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- A parity decision tree computes `f` if it evaluates to `f x` on every input `x`. -/
def Computes [Fintype ι] (t : ParityDecisionTree ι β) (f : (ι → ZMod 2) → β) : Prop :=
  ∀ x, t.eval x = f x

/-- Characterization of `t.Computes f`. -/
theorem computes_iff [Fintype ι] {t : ParityDecisionTree ι β} {f : (ι → ZMod 2) → β} :
    t.Computes f ↔ ∀ x, t.eval x = f x := by
  rfl

@[simp]
theorem eval_leaf [Fintype ι] (b : β) (x : ι → ZMod 2) : (leaf b).eval x = b := by
  rfl

@[simp]
theorem eval_node [Fintype ι] (q : ι → ZMod 2) (t₀ t₁ : ParityDecisionTree ι β)
    (x : ι → ZMod 2) :
    (node q t₀ t₁).eval x = if x ⬝ᵥ q = 0 then t₀.eval x else t₁.eval x := by
  rfl

@[simp]
theorem depth_leaf (b : β) : (leaf b : ParityDecisionTree ι β).depth = 0 := by
  rfl

@[simp]
theorem depth_node (q : ι → ZMod 2) (t₀ t₁ : ParityDecisionTree ι β) :
    (node q t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rfl

/-- Every ordinary `Cslib.DecisionTree` embeds into a `ParityDecisionTree` of the same depth by
querying unit vectors `Pi.single i 1`. -/
def ofDecisionTree [DecidableEq ι] : Cslib.DecisionTree ι β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node (Pi.single i 1) (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem depth_ofDecisionTree [DecidableEq ι] (t : Cslib.DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, ih₀, ih₁]

/-- `ofDecisionTree t` agrees with `t` under `Cslib.BitString.toZModSpace`. -/
theorem eval_ofDecisionTree [Fintype ι] [DecidableEq ι] (t : Cslib.DecisionTree ι β)
    (x : ι → ZMod 2) :
    (ofDecisionTree t).eval x = t.eval ((toZModSpace ι).symm x) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [ofDecisionTree, eval_node, dotProduct_single, mul_one,
      Cslib.DecisionTree.eval_node, toZModSpace_symm_apply, ih₀, ih₁]
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;> simp [hx, bitEquiv]

/-- Every function on `ι → ZMod 2` is computed by a parity decision tree of depth at most `|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → ZMod 2) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hdepth⟩ :=
    Cslib.DecisionTree.exists_computes (fun b : ι → Bool => f (toZModSpace ι b))
  refine ⟨ofDecisionTree t, fun x => ?_, by simpa using hdepth⟩
  rw [eval_ofDecisionTree, ht]
  exact congrArg f ((toZModSpace ι).apply_symm_apply x)

/-- Parity decision tree complexity: minimum depth of a parity decision tree computing `f`. -/
noncomputable def complexity [Fintype ι] (f : (ι → ZMod 2) → β) : ℕ :=
  sInf {d | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Any parity decision tree computing `f` upper-bounds `complexity f`. -/
theorem complexity_le_depth [Fintype ι] {f : (ι → ZMod 2) → β} {t : ParityDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Parity decision tree complexity is at most the number of variables. -/
theorem complexity_le_card [Fintype ι] (f : (ι → ZMod 2) → β) :
    complexity f ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := exists_computes f
  exact (complexity_le_depth ht).trans hd

end ParityDecisionTree

end CslibFrontier.Computability
