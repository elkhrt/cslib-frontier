module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noncommutative Polynomial Formula Depth Reduction

Division-free noncommutative arithmetic formulas (`PolyFormula`) over a commutative ring and a
free noncommutative algebra, affine linear forms and linear matrices (`AffineLinearForm`,
`LinearMatrix`), and constructive logarithmic depth reduction (`PolyFormula.depthReduce`) achieving
`O(log s)` depth (`depth_depthReduce_le`) and polynomial leaf count `s ^ 7`
(`leafCount_depthReduce_le`) while preserving polynomial evaluation (`eval_depthReduce`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Matrix FreeAlgebra
open scoped BigOperators

/-! ### Noncommutative polynomial formulas and affine linear matrices -/

section PolyFormula

variable {F : Type*} {X : Type*}

/-- A division-free noncommutative arithmetic formula over scalars `F` and variables `X`. -/
inductive PolyFormula (F : Type*) (X : Type*) where
  /-- A scalar constant leaf. -/
  | const (c : F)
  | var (x : X)
  | add (f g : PolyFormula F X)
  | mul (f g : PolyFormula F X)
  deriving DecidableEq

namespace PolyFormula

/-- Number of leaves of a polynomial formula (`≥ 1`). -/
def leafCount : PolyFormula F X → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add f g => f.leafCount + g.leafCount
  | .mul f g => f.leafCount + g.leafCount

/-- Number of internal binary (`+`, `×`) gates of a polynomial formula (`0` at leaves). -/
@[expose] def gateSize : PolyFormula F X → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add f g => 1 + f.gateSize + g.gateSize
  | .mul f g => 1 + f.gateSize + g.gateSize

/-- Total number of nodes (leaves + internal gates) of a polynomial formula. -/
def nodeCount : PolyFormula F X → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add f g => 1 + f.nodeCount + g.nodeCount
  | .mul f g => 1 + f.nodeCount + g.nodeCount

/-- Depth of a polynomial formula (`0` at leaves). -/
def depth : PolyFormula F X → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add f g => 1 + max f.depth g.depth
  | .mul f g => 1 + max f.depth g.depth

/-- Every polynomial formula has at least one leaf. -/
theorem leafCount_pos (Φ : PolyFormula F X) : 0 < Φ.leafCount := by
  induction Φ <;> simp [leafCount] <;> omega

/-- `leafCount` equals `gateSize + 1`. -/
theorem leafCount_eq_gateSize_add_one (Φ : PolyFormula F X) :
    Φ.leafCount = Φ.gateSize + 1 := by
  induction Φ <;> simp [leafCount, gateSize] <;> omega

/-- `nodeCount` equals `2 * gateSize + 1`. -/
theorem nodeCount_eq_two_mul_gateSize_add_one (Φ : PolyFormula F X) :
    Φ.nodeCount = 2 * Φ.gateSize + 1 := by
  induction Φ <;> simp [nodeCount, gateSize] <;> omega

/-- Evaluate a polynomial formula in `FreeAlgebra F X`. -/
noncomputable def eval [CommSemiring F] : PolyFormula F X → FreeAlgebra F X
  | .const c => algebraMap F (FreeAlgebra F X) c
  | .var x => FreeAlgebra.ι F x
  | .add f g => f.eval + g.eval
  | .mul f g => f.eval * g.eval

@[simp] theorem leafCount_const (c : F) :
    (PolyFormula.const c : PolyFormula F X).leafCount = 1 := by
  simp [leafCount]

@[simp] theorem leafCount_var (x : X) :
    (PolyFormula.var x : PolyFormula F X).leafCount = 1 := by
  simp [leafCount]

@[simp] theorem leafCount_add (f g : PolyFormula F X) :
    (f.add g).leafCount = f.leafCount + g.leafCount := by
  simp [leafCount]

@[simp] theorem leafCount_mul (f g : PolyFormula F X) :
    (f.mul g).leafCount = f.leafCount + g.leafCount := by
  simp [leafCount]

@[simp] theorem gateSize_const (c : F) : (PolyFormula.const c : PolyFormula F X).gateSize = 0 := by
  simp [gateSize]

@[simp] theorem gateSize_var (x : X) : (PolyFormula.var x : PolyFormula F X).gateSize = 0 := by
  simp [gateSize]

@[simp] theorem gateSize_add (f g : PolyFormula F X) :
    (f.add g).gateSize = 1 + f.gateSize + g.gateSize := by
  simp [gateSize]

@[simp] theorem gateSize_mul (f g : PolyFormula F X) :
    (f.mul g).gateSize = 1 + f.gateSize + g.gateSize := by
  simp [gateSize]

@[simp] theorem depth_const (c : F) : (PolyFormula.const c : PolyFormula F X).depth = 0 := by
  simp [depth]

@[simp] theorem depth_var (x : X) : (PolyFormula.var x : PolyFormula F X).depth = 0 := by
  simp [depth]

@[simp] theorem depth_add (f g : PolyFormula F X) :
    (f.add g).depth = 1 + max f.depth g.depth := by
  simp [depth]

@[simp] theorem depth_mul (f g : PolyFormula F X) :
    (f.mul g).depth = 1 + max f.depth g.depth := by
  simp [depth]

@[simp] theorem eval_const [CommSemiring F] (c : F) :
    (PolyFormula.const c : PolyFormula F X).eval = algebraMap F (FreeAlgebra F X) c := by
  simp [eval]

@[simp] theorem eval_var [CommSemiring F] (x : X) :
    (PolyFormula.var x : PolyFormula F X).eval = FreeAlgebra.ι F x := by
  simp [eval]

@[simp] theorem eval_add [CommSemiring F] (f g : PolyFormula F X) :
    (f.add g).eval = f.eval + g.eval := by
  simp [eval]

@[simp] theorem eval_mul [CommSemiring F] (f g : PolyFormula F X) :
    (f.mul g).eval = f.eval * g.eval := by
  simp [eval]

/-- Scale a polynomial formula on the left by a scalar (negation uses `c = -1`). -/
def scale [Mul F] (c : F) (Φ : PolyFormula F X) : PolyFormula F X :=
  match Φ with
  | .const a => .const (c * a)
  | _ => .mul (.const c) Φ

/-- Negate a polynomial formula without increasing `gateSize` on leaves or by negating at leaves. -/
def neg [Neg F] : PolyFormula F X → PolyFormula F X
  | .const c => .const (-c)
  | .var x => .var x
  | .add f g => .add f.neg g.neg
  | .mul f g => .mul f.neg g

/-- Signed negation of a polynomial formula: multiplies the value by `-1` while keeping exact
`gateSize` when combined with `LinearMatrix` negation, or using a single scalar multiplication. -/
def negFormula [Ring F] (Φ : PolyFormula F X) : PolyFormula F X :=
  .mul (.const (-1)) Φ

/-- `negFormula` evaluates to `-Φ.eval`. -/
@[simp] theorem eval_negFormula [CommRing F] (Φ : PolyFormula F X) :
    Φ.negFormula.eval = -Φ.eval := by
  simp [negFormula, eval]

/-- Every element of `FreeAlgebra F X` is computed by some `PolyFormula F X`. -/
theorem exists_eval_eq [CommRing F] (p : FreeAlgebra F X) :
    ∃ Φ : PolyFormula F X, Φ.eval = p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => exact ⟨.const r, rfl⟩
  | grade1 x => exact ⟨.var x, rfl⟩
  | add a b iha ihb =>
    obtain ⟨Φa, rfl⟩ := iha
    obtain ⟨Φb, rfl⟩ := ihb
    exact ⟨.add Φa Φb, rfl⟩
  | mul a b iha ihb =>
    obtain ⟨Φa, rfl⟩ := iha
    obtain ⟨Φb, rfl⟩ := ihb
    exact ⟨.mul Φa Φb, rfl⟩

end PolyFormula

/-- An affine linear form `c₀ + ∑ x, c x • x` in `FreeAlgebra F X`, with finite support on `X`. -/
@[ext] structure AffineLinearForm (F : Type*) [Zero F] (X : Type*) where
  /-- The constant term. -/
  const : F
  /-- The finitely supported variable coefficients. -/
  linear : X →₀ F

namespace AffineLinearForm

/-- Zero affine linear form. -/
def zero [Zero F] : AffineLinearForm F X := ⟨0, 0⟩

/-- Constant affine linear form. -/
def ofConst [Zero F] (c : F) : AffineLinearForm F X := ⟨c, 0⟩

variable [CommRing F]

/-- Single-variable affine linear form. -/
noncomputable def ofVar (x : X) : AffineLinearForm F X := ⟨0, Finsupp.single x 1⟩

/-- Negation of an affine linear form. -/
noncomputable def neg (a : AffineLinearForm F X) : AffineLinearForm F X := ⟨-a.const, -a.linear⟩

/-- Addition of affine linear forms. -/
noncomputable def add (a b : AffineLinearForm F X) : AffineLinearForm F X :=
  ⟨a.const + b.const, a.linear + b.linear⟩

/-- Evaluate an affine linear form in `FreeAlgebra F X`. -/
noncomputable def eval (a : AffineLinearForm F X) : FreeAlgebra F X :=
  algebraMap F (FreeAlgebra F X) a.const +
    a.linear.sum fun x c => algebraMap F (FreeAlgebra F X) c * FreeAlgebra.ι F x

/-- Expansion of `AffineLinearForm.eval` as constant plus finite linear sum. -/
theorem eval_eq_sum (a : AffineLinearForm F X) :
    a.eval = algebraMap F (FreeAlgebra F X) a.const +
      a.linear.sum (fun x c => algebraMap F (FreeAlgebra F X) c * FreeAlgebra.ι F x) := by rfl

@[simp] theorem neg_zero : (zero : AffineLinearForm F X).neg = zero := by
  ext <;> simp [neg, zero]

@[simp] theorem eval_zero : (zero : AffineLinearForm F X).eval = 0 := by
  simp [zero, eval]

@[simp] theorem eval_ofConst (c : F) :
    (ofConst (X := X) c).eval = algebraMap F (FreeAlgebra F X) c := by
  simp [ofConst, eval]

@[simp] theorem eval_ofVar (x : X) :
    (ofVar (F := F) x).eval = FreeAlgebra.ι F x := by
  simp [ofVar, eval]

@[simp] theorem eval_neg (a : AffineLinearForm F X) : a.neg.eval = -a.eval := by
  classical
  simp only [neg, eval, map_neg, Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply]
  simp only [neg_mul, Finset.sum_neg_distrib]
  abel

@[simp] theorem eval_add (a b : AffineLinearForm F X) :
    (a.add b).eval = a.eval + b.eval := by
  classical
  simp only [add, eval, map_add]
  have hsum : (a.linear + b.linear).sum
      (fun x c => algebraMap F (FreeAlgebra F X) c * FreeAlgebra.ι F x) =
      a.linear.sum (fun x c => algebraMap F (FreeAlgebra F X) c * FreeAlgebra.ι F x) +
      b.linear.sum (fun x c => algebraMap F (FreeAlgebra F X) c * FreeAlgebra.ι F x) :=
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])
  rw [hsum]
  abel

end AffineLinearForm

/-- A linear matrix over `FreeAlgebra F X` is a matrix whose entries are affine linear forms. -/
abbrev LinearMatrix (F : Type*) [Zero F] (X : Type*) (m n : ℕ) :=
  Matrix (Fin m) (Fin n) (AffineLinearForm F X)

/-- Evaluate a linear matrix entrywise in `FreeAlgebra F X`. -/
noncomputable def LinearMatrix.eval [CommRing F] {m n : ℕ} (L : LinearMatrix F X m n) :
    Matrix (Fin m) (Fin n) (FreeAlgebra F X) :=
  L.map AffineLinearForm.eval

@[simp] theorem LinearMatrix.eval_apply [CommRing F] {m n : ℕ} (L : LinearMatrix F X m n)
    (i : Fin m) (j : Fin n) : L.eval i j = (L i j).eval := by
  simp [LinearMatrix.eval]

/-- Predicate asserting that a matrix over `FreeAlgebra F X` is a linear matrix (each entry has
degree at most `1`, i.e., is the evaluation of an `AffineLinearForm`). -/
def IsLinearMatrix [CommRing F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) (FreeAlgebra F X)) : Prop :=
  ∃ L : LinearMatrix F X m n, L.eval = M

end PolyFormula

/-! ### logarithmic depth reduction: Depth reduction for division-free noncommutative formulas -/

section PolyDepthReduction

variable {F : Type*} {X : Type*}

namespace PolyFormula

/-- A path from the root to a node (`false` = left child, `true` = right child). -/
abbrev TreePath := List Bool

/-- Check whether a path is valid in `Φ`. -/
def validPath : PolyFormula F X → TreePath → Prop
  | _, [] => True
  | .const _, _ :: _ => False
  | .var _, _ :: _ => False
  | .add f _, false :: p => f.validPath p
  | .add _ g, true :: p => g.validPath p
  | .mul f _, false :: p => f.validPath p
  | .mul _ g, true :: p => g.validPath p

/-- Extract the subformula at a path `p` (defaults to `Φ` if invalid). -/
def subformula : PolyFormula F X → TreePath → PolyFormula F X
  | Φ, [] => Φ
  | .add f _, false :: p => f.subformula p
  | .add _ g, true :: p => g.subformula p
  | .mul f _, false :: p => f.subformula p
  | .mul _ g, true :: p => g.subformula p
  | Φ, _ :: _ => Φ

/-- Helper: multiply two optional formulas (`none` denotes the empty product `1`). -/
def mulOpt : Option (PolyFormula F X) → Option (PolyFormula F X) → Option (PolyFormula F X)
  | none, y => y
  | x, none => x
  | some a, some b => some (.mul a b)

/-- Evaluate an optional formula (`none` evaluates to `1`). -/
noncomputable def evalOpt [CommSemiring F] : Option (PolyFormula F X) → FreeAlgebra F X
  | none => 1
  | some Φ => Φ.eval

theorem evalOpt_mulOpt [CommSemiring F] (a b : Option (PolyFormula F X)) :
    evalOpt (mulOpt a b) = evalOpt a * evalOpt b := by
  cases a <;> cases b <;> simp [mulOpt, evalOpt, eval]

/-- Leaf count of an optional formula (`0` for `none`). -/
def leafCountOpt : Option (PolyFormula F X) → ℕ
  | none => 0
  | some Φ => Φ.leafCount

theorem leafCountOpt_mulOpt (a b : Option (PolyFormula F X)) :
    leafCountOpt (mulOpt a b) = leafCountOpt a + leafCountOpt b := by
  cases a <;> cases b <;> simp [mulOpt, leafCountOpt, leafCount]

/-- Split `Φ` along a path `p` into `(Ψ₁, Ψ₂, Ψ₃)` such that
`Φ.eval = evalOpt Ψ₁ * (Φ.subformula p).eval * evalOpt Ψ₂ + Ψ₃.eval`. -/
def splitAlongPath [Zero F] :
    PolyFormula F X → TreePath →
      Option (PolyFormula F X) × Option (PolyFormula F X) × PolyFormula F X
  | _, [] => (none, none, .const 0)
  | .add f g, false :: p =>
    let (l, r, z) := f.splitAlongPath p
    (l, r, .add z g)
  | .add f g, true :: p =>
    let (l, r, z) := g.splitAlongPath p
    (l, r, .add f z)
  | .mul f g, false :: p =>
    let (l, r, z) := f.splitAlongPath p
    (l, mulOpt r (some g), .mul z g)
  | .mul f g, true :: p =>
    let (l, r, z) := g.splitAlongPath p
    (mulOpt (some f) l, r, .mul f z)
  | Φ, _ :: _ => (none, none, Φ)

/-- Algebraic decomposition along a valid path:
`Φ.eval = evalOpt Ψ₁ * (Φ.subformula p).eval * evalOpt Ψ₂ + Ψ₃.eval`. -/
theorem eval_splitAlongPath [CommRing F] (Φ : PolyFormula F X) (p : TreePath)
    (hp : Φ.validPath p) :
    let res := Φ.splitAlongPath p
    Φ.eval = evalOpt res.1 * (Φ.subformula p).eval * evalOpt res.2.1 + res.2.2.eval := by
  induction p generalizing Φ with
  | nil =>
    simp [splitAlongPath, evalOpt, subformula]
  | cons b p ih =>
    cases Φ with
    | const _ | var _ => exact False.elim hp
    | add f g =>
      cases b
      · simp only [validPath] at hp
        have h := ih f hp
        simp only [splitAlongPath, subformula, eval] at h ⊢
        rw [h, add_assoc]
      · simp only [validPath] at hp
        have h := ih g hp
        simp only [splitAlongPath, subformula, eval] at h ⊢
        rw [h]
        abel
    | mul f g =>
      cases b
      · simp only [validPath] at hp
        have h := ih f hp
        simp only [splitAlongPath, subformula, eval, evalOpt_mulOpt] at h ⊢
        rw [h, add_mul]
        simp [evalOpt, mul_assoc]
      · simp only [validPath] at hp
        have h := ih g hp
        simp only [splitAlongPath, subformula, eval, evalOpt_mulOpt] at h ⊢
        rw [h, mul_add]
        simp [evalOpt, mul_assoc]

/-- Leaf-count bounds for the three pieces produced by `splitAlongPath`. -/
theorem leafCount_splitAlongPath [Zero F] (Φ : PolyFormula F X) (p : TreePath)
    (hp : Φ.validPath p) :
    let res := Φ.splitAlongPath p
    leafCountOpt res.1 + leafCountOpt res.2.1 ≤ Φ.leafCount - (Φ.subformula p).leafCount ∧
    res.2.2.leafCount = Φ.leafCount - (Φ.subformula p).leafCount + 1 ∧
    (Φ.subformula p).leafCount ≤ Φ.leafCount := by
  induction p generalizing Φ with
  | nil =>
    simp [splitAlongPath, leafCountOpt, subformula]
  | cons b p ih =>
    cases Φ with
    | const _ | var _ => exact False.elim hp
    | add f g =>
      cases b
      · simp only [validPath] at hp
        obtain ⟨h1, h2, h3⟩ := ih f hp
        rcases hsp : f.splitAlongPath p with ⟨l, r, z⟩
        simp only [splitAlongPath, hsp, subformula, leafCount] at h1 h2 h3 ⊢
        omega
      · simp only [validPath] at hp
        obtain ⟨h1, h2, h3⟩ := ih g hp
        rcases hsp : g.splitAlongPath p with ⟨l, r, z⟩
        simp only [splitAlongPath, hsp, subformula, leafCount] at h1 h2 h3 ⊢
        omega
    | mul f g =>
      cases b
      · simp only [validPath] at hp
        obtain ⟨h1, h2, h3⟩ := ih f hp
        rcases hsp : f.splitAlongPath p with ⟨l, r, z⟩
        simp only [splitAlongPath, hsp, subformula, leafCount, leafCountOpt_mulOpt] at h1 h2 h3 ⊢
        simp only [leafCountOpt] at h1 h2 h3 ⊢
        omega
      · simp only [validPath] at hp
        obtain ⟨h1, h2, h3⟩ := ih g hp
        rcases hsp : g.splitAlongPath p with ⟨l, r, z⟩
        simp only [splitAlongPath, hsp, subformula, leafCount, leafCountOpt_mulOpt] at h1 h2 h3 ⊢
        simp only [leafCountOpt] at h1 h2 h3 ⊢
        omega

/-- Walk down from the root always choosing the heavier child until `leafCount ≤ bound`. -/
def findHeavyBelow (bound : ℕ) : PolyFormula F X → TreePath
  | .const _ => []
  | .var _ => []
  | .add f g =>
    if f.leafCount + g.leafCount ≤ bound then []
    else if g.leafCount ≤ f.leafCount then false :: findHeavyBelow bound f
    else true :: findHeavyBelow bound g
  | .mul f g =>
    if f.leafCount + g.leafCount ≤ bound then []
    else if g.leafCount ≤ f.leafCount then false :: findHeavyBelow bound f
    else true :: findHeavyBelow bound g

/-- Properties of `findHeavyBelow`: when `bound ≥ 1` and `Φ.leafCount > bound`, the selected node
satisfies `bound < 2 * leafCount` and `leafCount ≤ bound`. -/
theorem findHeavyBelow_spec (bound : ℕ) (hb : 1 ≤ bound) (Φ : PolyFormula F X)
    (hgt : bound < Φ.leafCount) :
    let p := Φ.findHeavyBelow bound
    Φ.validPath p ∧
    (Φ.subformula p).leafCount ≤ bound ∧
    bound < 2 * (Φ.subformula p).leafCount := by
  induction Φ with
  | const _ | var _ =>
    simp [leafCount] at hgt
    omega
  | add f g ihf ihg =>
    have hnot : ¬(f.leafCount + g.leafCount ≤ bound) := by
      simpa [leafCount] using not_le_of_gt hgt
    by_cases hfg : g.leafCount ≤ f.leafCount
    · simp only [findHeavyBelow, hnot, ↓reduceIte, hfg, validPath, subformula]
      by_cases hf : bound < f.leafCount
      · exact ihf hf
      · have hbase : f.findHeavyBelow bound = [] := by
          cases f <;> simp [findHeavyBelow, leafCount] at hf ⊢ <;> omega
        rw [hbase]
        simp only [validPath, subformula, true_and]
        simp only [leafCount] at hgt
        omega
    · simp only [findHeavyBelow, hnot, ↓reduceIte, hfg, validPath, subformula]
      by_cases hg : bound < g.leafCount
      · exact ihg hg
      · have hbase : g.findHeavyBelow bound = [] := by
          cases g <;> simp [findHeavyBelow, leafCount] at hg ⊢ <;> omega
        rw [hbase]
        simp only [validPath, subformula, true_and]
        simp only [leafCount] at hgt
        omega
  | mul f g ihf ihg =>
    have hnot : ¬(f.leafCount + g.leafCount ≤ bound) := by
      simpa [leafCount] using not_le_of_gt hgt
    by_cases hfg : g.leafCount ≤ f.leafCount
    · simp only [findHeavyBelow, hnot, ↓reduceIte, hfg, validPath, subformula]
      by_cases hf : bound < f.leafCount
      · exact ihf hf
      · have hbase : f.findHeavyBelow bound = [] := by
          cases f <;> simp [findHeavyBelow, leafCount] at hf ⊢ <;> omega
        rw [hbase]
        simp only [validPath, subformula, true_and]
        simp only [leafCount] at hgt
        omega
    · simp only [findHeavyBelow, hnot, ↓reduceIte, hfg, validPath, subformula]
      by_cases hg : bound < g.leafCount
      · exact ihg hg
      · have hbase : g.findHeavyBelow bound = [] := by
          cases g <;> simp [findHeavyBelow, leafCount] at hg ⊢ <;> omega
        rw [hbase]
        simp only [validPath, subformula, true_and]
        simp only [leafCount] at hgt
        omega

/-- Combine optional left/right reduced multipliers with the reduced subformula and remainder. -/
def combineReduced (l r : Option (PolyFormula F X)) (v z : PolyFormula F X) : PolyFormula F X :=
  let lv := match l with | none => v | some l' => .mul l' v
  let lvr := match r with | none => lv | some r' => .mul lv r'
  .add lvr z

theorem eval_combineReduced [CommRing F] (l r : Option (PolyFormula F X)) (v z : PolyFormula F X) :
    (combineReduced l r v z).eval = evalOpt l * v.eval * evalOpt r + z.eval := by
  cases l <;> cases r <;> simp [combineReduced, evalOpt, eval]

theorem depth_combineReduced_le (l r : Option (PolyFormula F X)) (v z : PolyFormula F X) (d : ℕ)
    (hl : ∀ f, l = some f → f.depth ≤ d) (hr : ∀ f, r = some f → f.depth ≤ d)
    (hv : v.depth ≤ d) (hz : z.depth ≤ d) :
    (combineReduced l r v z).depth ≤ d + 3 := by
  cases l with
  | none =>
    cases r with
    | none => simp only [combineReduced, depth]; omega
    | some r' =>
      have := hr r' rfl
      simp only [combineReduced, depth]
      omega
  | some l' =>
    have := hl l' rfl
    cases r with
    | none => simp only [combineReduced, depth]; omega
    | some r' =>
      have := hr r' rfl
      simp only [combineReduced, depth]
      omega

theorem leafCount_combineReduced (l r : Option (PolyFormula F X)) (v z : PolyFormula F X) :
    (combineReduced l r v z).leafCount =
      leafCountOpt l + v.leafCount + leafCountOpt r + z.leafCount := by
  cases l <;> cases r <;> simp [combineReduced, leafCountOpt, leafCount]

/-- Recursive depth reduction for division-free noncommutative polynomial formulas
(logarithmic depth reduction, `lem-simple-formula-depth-reduction`, ``). -/
def depthReduce [Zero F] (Φ : PolyFormula F X) : PolyFormula F X :=
  if h : Φ.leafCount ≤ 2 then Φ
  else
    let p := Φ.findHeavyBelow (2 * Φ.leafCount / 3)
    let v := Φ.subformula p
    let res := Φ.splitAlongPath p
    let l' := res.1.map fun f =>
      if _hf : f.leafCount < Φ.leafCount then depthReduce f else f
    let r' := res.2.1.map fun f =>
      if _hf : f.leafCount < Φ.leafCount then depthReduce f else f
    let v' := if _hv : v.leafCount < Φ.leafCount then depthReduce v else v
    let z' := if _hz : res.2.2.leafCount < Φ.leafCount then depthReduce res.2.2 else res.2.2
    combineReduced l' r' v' z'
termination_by Φ.leafCount

private theorem depthReduce_split_bounds [Zero F] (Φ : PolyFormula F X) (hgt : ¬Φ.leafCount ≤ 2) :
    let p := Φ.findHeavyBelow (2 * Φ.leafCount / 3)
    let v := Φ.subformula p
    let res := Φ.splitAlongPath p
    Φ.validPath p ∧
    5 * v.leafCount ≤ 4 * Φ.leafCount ∧
    5 * leafCountOpt res.1 ≤ 4 * Φ.leafCount ∧
    5 * leafCountOpt res.2.1 ≤ 4 * Φ.leafCount ∧
    5 * res.2.2.leafCount ≤ 4 * Φ.leafCount ∧
    v.leafCount < Φ.leafCount ∧
    leafCountOpt res.1 < Φ.leafCount ∧
    leafCountOpt res.2.1 < Φ.leafCount ∧
    res.2.2.leafCount < Φ.leafCount := by
  have h3 : 3 ≤ Φ.leafCount := by omega
  have hb1 : 1 ≤ 2 * Φ.leafCount / 3 := by omega
  have hltb : 2 * Φ.leafCount / 3 < Φ.leafCount := by omega
  obtain ⟨hvp, hvle, hvgt⟩ := findHeavyBelow_spec (2 * Φ.leafCount / 3) hb1 Φ hltb
  obtain ⟨hlr, hz, hvleΦ⟩ := leafCount_splitAlongPath Φ _ hvp
  refine ⟨hvp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Noncommutative formula depth reduction: `depthReduce Φ` computes the exact same polynomial as
`Φ`. -/
theorem eval_depthReduce [CommRing F] (Φ : PolyFormula F X) :
    (depthReduce Φ).eval = Φ.eval := by
  induction hn : Φ.leafCount using Nat.strong_induction_on generalizing Φ with
  | ind n ih =>
    subst hn
    unfold depthReduce
    split_ifs with h2
    · rfl
    · obtain ⟨hvp, -, -, -, -, hvlt, hllt, hrlt, hzlt⟩ := depthReduce_split_bounds Φ h2
      rw [eval_combineReduced]
      have hl_eq : evalOpt ((Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).1.map
          fun f => if hf : f.leafCount < Φ.leafCount then depthReduce f else f) =
          evalOpt (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).1 := by
        cases hopt : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).1 with
        | none => rfl
        | some f =>
          simp only [hopt, leafCountOpt] at hllt
          simp only [Option.map_some, evalOpt, hllt]
          exact ih f.leafCount hllt f rfl
      have hr_eq : evalOpt ((Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.1.map
          fun f => if _hf : f.leafCount < Φ.leafCount then depthReduce f else f) =
          evalOpt (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.1 := by
        cases hopt : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.1 with
        | none => rfl
        | some f =>
          simp only [hopt, leafCountOpt] at hrlt
          simp only [Option.map_some, evalOpt, hrlt]
          exact ih f.leafCount hrlt f rfl
      have hv_eq : (if _hv : (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).leafCount <
          Φ.leafCount then depthReduce (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3)))
          else Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).eval =
          (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).eval := by
        simp only [hvlt]
        exact ih _ hvlt _ rfl
      have hz_eq :
          (if _hz : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2.leafCount <
            Φ.leafCount then
              depthReduce (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2
            else (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2).eval =
          (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2.eval := by
        simp only [hzlt]
        exact ih _ hzlt _ rfl
      rw [hl_eq, hr_eq, hv_eq, hz_eq]
      exact (eval_splitAlongPath Φ _ hvp).symm

private theorem depth_eq_zero_of_leafCount_eq_one (Φ : PolyFormula F X) (h : Φ.leafCount = 1) :
    Φ.depth = 0 := by
  cases Φ with
  | const _ | var _ => rfl
  | add f g | mul f g =>
    have := f.leafCount_pos
    have := g.leafCount_pos
    simp only [leafCount] at h
    omega

private theorem pow_five_depth_depthReduce_le [Zero F] (Φ : PolyFormula F X) :
    5 ^ (depthReduce Φ).depth ≤ 4 ^ (depthReduce Φ).depth * Φ.leafCount ^ 3 := by
  induction hn : Φ.leafCount using Nat.strong_induction_on generalizing Φ with
  | ind n ih =>
    subst hn
    unfold depthReduce
    split_ifs with h2
    · have hd : Φ.depth ≤ 1 := by
        cases Φ with
        | const _ | var _ => simp [depth]
        | add f g | mul f g =>
          have hf := f.leafCount_pos
          have hg := g.leafCount_pos
          simp only [leafCount] at h2
          have hfl : f.leafCount = 1 := by omega
          have hgl : g.leafCount = 1 := by omega
          have hfd := depth_eq_zero_of_leafCount_eq_one f hfl
          have hgd := depth_eq_zero_of_leafCount_eq_one g hgl
          simp [depth, hfd, hgd]
      have hpos := Φ.leafCount_pos
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
      · rw [h0]; simp only [pow_zero, one_mul]; exact Nat.one_le_pow 3 _ hpos
      · rw [h1]
        have hge2 : 2 ≤ Φ.leafCount := by
          cases Φ with
          | const _ | var _ => simp [depth] at h1
          | add f g | mul f g =>
            have := f.leafCount_pos
            have := g.leafCount_pos
            simp only [leafCount]
            omega
        nlinarith [pow_le_pow_left' hge2 3]
    · obtain ⟨_, hv5, hl5, hr5, hz5, hvlt, hllt, hrlt, hzlt⟩ := depthReduce_split_bounds Φ h2
      set p := Φ.findHeavyBelow (2 * Φ.leafCount / 3)
      set v := Φ.subformula p
      set res := Φ.splitAlongPath p
      set l' := res.1.map fun f => if _hf : f.leafCount < Φ.leafCount then depthReduce f else f
      set r' := res.2.1.map fun f => if _hf : f.leafCount < Φ.leafCount then depthReduce f else f
      set v' := if _hv : v.leafCount < Φ.leafCount then depthReduce v else v
      set z' := if _hz : res.2.2.leafCount < Φ.leafCount then depthReduce res.2.2 else res.2.2
      have hstep : ∀ (Ψ : PolyFormula F X), Ψ.leafCount < Φ.leafCount →
          5 * Ψ.leafCount ≤ 4 * Φ.leafCount →
          5 ^ ((depthReduce Ψ).depth + 3) ≤
            4 ^ ((depthReduce Ψ).depth + 3) * Φ.leafCount ^ 3 := fun Ψ hlt h5 => by
        have hih := ih Ψ.leafCount hlt Ψ rfl
        have hcub : (5 * Ψ.leafCount) ^ 3 ≤ (4 * Φ.leafCount) ^ 3 := Nat.pow_le_pow_left h5 3
        calc
          5 ^ ((depthReduce Ψ).depth + 3) = 5 ^ (depthReduce Ψ).depth * 5 ^ 3 := pow_add _ _ _
          _ ≤ (4 ^ (depthReduce Ψ).depth * Ψ.leafCount ^ 3) * 5 ^ 3 := Nat.mul_le_mul_right _ hih
          _ = 4 ^ (depthReduce Ψ).depth * (5 * Ψ.leafCount) ^ 3 := by ring
          _ ≤ 4 ^ (depthReduce Ψ).depth * (4 * Φ.leafCount) ^ 3 := Nat.mul_le_mul_left _ hcub
          _ = 4 ^ ((depthReduce Ψ).depth + 3) * Φ.leafCount ^ 3 := by ring
      have hmono : ∀ a b, a ≤ b → 5 ^ b ≤ 4 ^ b * Φ.leafCount ^ 3 →
          5 ^ a ≤ 4 ^ a * Φ.leafCount ^ 3 := fun a b hab hb => by
        have hba : a + (b - a) = b := Nat.add_sub_cancel' hab
        have h1 : 5 ^ a * 4 ^ (b - a) ≤ 5 ^ b := by
          calc
            5 ^ a * 4 ^ (b - a) ≤ 5 ^ a * 5 ^ (b - a) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4 ≤ 5) (b - a))
            _ = 5 ^ (a + (b - a)) := (pow_add 5 a (b - a)).symm
            _ = 5 ^ b := by rw [hba]
        have h2 : 4 ^ b * Φ.leafCount ^ 3 = (4 ^ a * Φ.leafCount ^ 3) * 4 ^ (b - a) := by
          calc
            4 ^ b * Φ.leafCount ^ 3 = 4 ^ (a + (b - a)) * Φ.leafCount ^ 3 := by rw [hba]
            _ = (4 ^ a * Φ.leafCount ^ 3) * 4 ^ (b - a) := by rw [pow_add]; ring
        exact Nat.le_of_mul_le_mul_right (h1.trans (hb.trans_eq h2)) (by positivity)
      let d := max (max (l'.map depth |>.getD 0) (r'.map depth |>.getD 0)) (max v'.depth z'.depth)
      have hd_comb : (combineReduced l' r' v' z').depth ≤ d + 3 :=
        depth_combineReduced_le l' r' v' z' d
          (fun f hf => by simp [d, hf]) (fun f hf => by simp [d, hf])
          (by simp [d]) (by simp [d])
      refine hmono _ (d + 3) hd_comb ?_
      have hd_cases : d = (l'.map depth |>.getD 0) ∨ d = (r'.map depth |>.getD 0) ∨
          d = v'.depth ∨ d = z'.depth := by
        simp only [d, max_def]
        split_ifs <;> simp
      rcases hd_cases with hd' | hd' | hd' | hd'
      · rw [hd']
        cases hopt : res.1 with
        | none =>
          simp only [l', hopt, Option.map_none, Option.getD_none, zero_add]
          have : 3 ≤ Φ.leafCount := by omega
          nlinarith [pow_le_pow_left' this 3]
        | some f =>
          simp only [hopt, leafCountOpt] at hllt hl5
          have hlf : (l'.map depth).getD 0 = (depthReduce f).depth := by
            simp [l', hopt, hllt]
          rw [hlf]
          exact hstep f hllt hl5
      · rw [hd']
        cases hopt : res.2.1 with
        | none =>
          simp only [r', hopt, Option.map_none, Option.getD_none, zero_add]
          have : 3 ≤ Φ.leafCount := by omega
          nlinarith [pow_le_pow_left' this 3]
        | some f =>
          simp only [hopt, leafCountOpt] at hrlt hr5
          have hrf : (r'.map depth).getD 0 = (depthReduce f).depth := by
            simp [r', hopt, hrlt]
          rw [hrf]
          exact hstep f hrlt hr5
      · rw [hd']
        have hvf : v'.depth = (depthReduce v).depth := by simp [v', hvlt]
        rw [hvf]
        exact hstep v hvlt hv5
      · rw [hd']
        have hzf : z'.depth = (depthReduce res.2.2).depth := by simp [z', hzlt]
        rw [hzf]
        exact hstep res.2.2 hzlt hz5

/-- Noncommutative formula depth reduction:
`(depthReduce Φ).depth ≤ 12 * (Nat.log 2 Φ.leafCount + 1)`. -/
theorem depth_depthReduce_le [Zero F] (Φ : PolyFormula F X) :
    (depthReduce Φ).depth ≤ 12 * (Nat.log 2 Φ.leafCount + 1) := by
  set d := (depthReduce Φ).depth
  set L := Φ.leafCount
  have h5 : 5 ^ d ≤ 4 ^ d * L ^ 3 := pow_five_depth_depthReduce_le Φ
  have hpow : (2 : ℕ) ^ d * 4 ^ (4 * d) ≤ 4 ^ (4 * d) * L ^ 12 := by
    calc
      2 ^ d * 4 ^ (4 * d) = (2 * 4 ^ 4) ^ d := by rw [mul_pow, ← pow_mul]
      _ ≤ (5 ^ 4) ^ d := Nat.pow_le_pow_left (by decide) d
      _ = (5 ^ d) ^ 4 := by rw [← pow_mul, mul_comm 4 d, pow_mul]
      _ ≤ (4 ^ d * L ^ 3) ^ 4 := Nat.pow_le_pow_left h5 4
      _ = 4 ^ (4 * d) * L ^ 12 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 4]
  have h2d : 2 ^ d ≤ L ^ 12 :=
    Nat.le_of_mul_le_mul_left (by rwa [mul_comm (2 ^ d)] at hpow) (by positivity)
  have hLlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hL12 : L ^ 12 < 2 ^ (12 * (Nat.log 2 L + 1)) := by
    calc
      L ^ 12 < (2 ^ (Nat.log 2 L + 1)) ^ 12 := Nat.pow_lt_pow_left hLlt (by decide)
      _ = 2 ^ (12 * (Nat.log 2 L + 1)) := by rw [← pow_mul, mul_comm]
  have hlt : 2 ^ d < 2 ^ (12 * (Nat.log 2 L + 1)) := lt_of_le_of_lt h2d hL12
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

/-- Noncommutative formula depth reduction: `(depthReduce Φ).leafCount ≤ Φ.leafCount ^ 7`. -/
theorem leafCount_depthReduce_le [Zero F] (Φ : PolyFormula F X) :
    (depthReduce Φ).leafCount ≤ Φ.leafCount ^ 7 := by
  induction hn : Φ.leafCount using Nat.strong_induction_on generalizing Φ with
  | ind n ih =>
    subst hn
    unfold depthReduce
    split_ifs with h2
    · exact Nat.le_self_pow (by decide) _
    · obtain ⟨_, hv5, hl5, hr5, hz5, hvlt, hllt, hrlt, hzlt⟩ := depthReduce_split_bounds Φ h2
      rw [leafCount_combineReduced]
      have h7 : ∀ (Ψ : PolyFormula F X), Ψ.leafCount < Φ.leafCount →
          5 * Ψ.leafCount ≤ 4 * Φ.leafCount →
          5 ^ 7 * (depthReduce Ψ).leafCount ≤ 4 ^ 7 * Φ.leafCount ^ 7 := fun Ψ hlt h5 => by
        have hih := ih Ψ.leafCount hlt Ψ rfl
        have hp7 := Nat.pow_le_pow_left h5 7
        calc
          5 ^ 7 * (depthReduce Ψ).leafCount ≤ 5 ^ 7 * Ψ.leafCount ^ 7 :=
            Nat.mul_le_mul_left _ hih
          _ = (5 * Ψ.leafCount) ^ 7 := (mul_pow _ _ _).symm
          _ ≤ (4 * Φ.leafCount) ^ 7 := hp7
          _ = 4 ^ 7 * Φ.leafCount ^ 7 := mul_pow _ _ _
      have hl_bd : 5 ^ 7 * leafCountOpt ((Φ.splitAlongPath (Φ.findHeavyBelow
          (2 * Φ.leafCount / 3))).1.map fun f =>
            if _hf : f.leafCount < Φ.leafCount then depthReduce f else f) ≤
          4 ^ 7 * Φ.leafCount ^ 7 := by
        cases hopt : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).1 with
        | none => simp [leafCountOpt]
        | some f =>
          simp only [hopt, leafCountOpt] at hllt hl5
          simpa [Option.map_some, leafCountOpt, hllt] using h7 f hllt hl5
      have hr_bd : 5 ^ 7 * leafCountOpt ((Φ.splitAlongPath (Φ.findHeavyBelow
          (2 * Φ.leafCount / 3))).2.1.map fun f =>
            if _hf : f.leafCount < Φ.leafCount then depthReduce f else f) ≤
          4 ^ 7 * Φ.leafCount ^ 7 := by
        cases hopt : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.1 with
        | none => simp [leafCountOpt]
        | some f =>
          simp only [hopt, leafCountOpt] at hrlt hr5
          simpa [Option.map_some, leafCountOpt, hrlt] using h7 f hrlt hr5
      have hv_bd : 5 ^ 7 * (if _hv : (Φ.subformula (Φ.findHeavyBelow
          (2 * Φ.leafCount / 3))).leafCount < Φ.leafCount then
            depthReduce (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3)))
          else Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).leafCount ≤
          4 ^ 7 * Φ.leafCount ^ 7 := by
        simp only [hvlt]
        exact h7 _ hvlt hv5
      have hz_bd : 5 ^ 7 * (if _hz : (Φ.splitAlongPath (Φ.findHeavyBelow
          (2 * Φ.leafCount / 3))).2.2.leafCount < Φ.leafCount then
            depthReduce (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2
          else (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2).leafCount ≤
          4 ^ 7 * Φ.leafCount ^ 7 := by
        simp only [hzlt]
        exact h7 _ hzlt hz5
      have htot : 5 ^ 7 * (leafCountOpt ((Φ.splitAlongPath (Φ.findHeavyBelow
          (2 * Φ.leafCount / 3))).1.map fun f =>
            if _hf : f.leafCount < Φ.leafCount then depthReduce f else f) +
          (if _hv : (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).leafCount <
            Φ.leafCount then depthReduce (Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3)))
          else Φ.subformula (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).leafCount +
          leafCountOpt ((Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.1.map
            fun f => if _hf : f.leafCount < Φ.leafCount then depthReduce f else f) +
          (if _hz : (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2.leafCount <
            Φ.leafCount then
            depthReduce (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2
          else (Φ.splitAlongPath (Φ.findHeavyBelow (2 * Φ.leafCount / 3))).2.2).leafCount) ≤
          5 ^ 7 * Φ.leafCount ^ 7 := by
        have h48 : 4 * 4 ^ 7 ≤ 5 ^ 7 := by decide
        have hsum : 4 * (4 ^ 7 * Φ.leafCount ^ 7) ≤ 5 ^ 7 * Φ.leafCount ^ 7 := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ h48
        linarith
      exact Nat.le_of_mul_le_mul_left htot (by decide)

end PolyFormula

end PolyDepthReduction

end CslibFrontier.Computability.Circuit.Arithmetic
