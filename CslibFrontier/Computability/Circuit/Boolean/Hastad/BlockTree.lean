module

public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Projection Switching Lemma and Sipser Survival Bounds

This module defines block-projection DNF formulas, canonical decision-tree trace encoding, and
product restriction weights for asymmetric block-projection switching arguments.

Given `m` blocks of `b` Boolean variables (`Fin m × Fin b`), a block restriction `(s, v)` with
`s : Fin m → Bool` and `v : Fin m → Fin b → Bool` induces the positive block projection
`blockProj s v : (Fin m → Bool) → (Fin m × Fin b → Bool)` given by
`blockProj s v y (i, j) = v i j || (s i && y i)`, and its dual `blockProjNeg`.

Under the product weight `blockWeight Q P s v` (where `s i = true` has probability `1 / Q` and
`v i j = false` has probability `1 / P`), we prove:
* `blockSwitching_bound`: for every clean `t`-DNF `F` (`t ≥ 1`), with `P = t + 1` and
  `Q = 24 * t + 1`, the weight of `(s, v)` for which `F ∘ blockProj s v` has decision tree
  complexity `≥ r` (`r ≥ 1`) is at most `(Q ^ m * P ^ (m * b)) / 2 ^ r`.
* `blockSwitching_bound_dual`: the negated / dual (`blockProjNeg`) version for CNFs and bottom-OR
  Sipser levels.
* `allTrueBlock_weight_bound`: the weight of `(s, v)` having some block with `∀ j, v i j = true`
  is at most `m * Real.exp (-(b : ℝ) / P) * total`.
* `fewAliveBlocks_weight_bound`: for `m = p * W`, the weight of `(s, v)` having some parent
  `g : Fin p` with fewer than `W / (2 * Q)` alive children (`s (g, c) = true`) is at most
  `p * Real.exp (-(W : ℝ) / (8 * Q)) * total`.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Hastad

open Cslib Finset

/-! ### Block Literals, Clean `t`-DNFs, and Decision Tree Conversion -/

/-- A literal on block-indexed Boolean variables `Fin m × Fin b`. -/
structure BlockLit (m b : ℕ) where
  /-- Index of the block containing the variable. -/
  block : Fin m
  /-- Slot index within the block. -/
  slot : Fin b
  /-- Polarity of the literal (`true` = positive, `false` = negated). -/
  pol : Bool
  deriving DecidableEq

/-- A conjunction of block literals. -/
abbrev BlockTerm (m b : ℕ) := List (BlockLit m b)

/-- A disjunction of conjunctions (DNF) over `Fin m × Fin b`. -/
abbrev BlockDNF (m b : ℕ) := List (BlockTerm m b)

/-- Evaluate a literal on an assignment `x : Fin m × Fin b → Bool`. -/
@[expose] def BlockLit.eval {m b : ℕ} (l : BlockLit m b) (x : Fin m × Fin b → Bool) : Bool :=
  x (l.block, l.slot) == l.pol

/-- Evaluate a term (conjunction of literals). -/
@[expose] def BlockTerm.eval {m b : ℕ} (C : BlockTerm m b) (x : Fin m × Fin b → Bool) : Bool :=
  C.all fun l => l.eval x

/-- Evaluate a DNF (disjunction of terms). -/
@[expose] def BlockDNF.eval {m b : ℕ} (F : BlockDNF m b) (x : Fin m × Fin b → Bool) : Bool :=
  F.any fun C => C.eval x

theorem BlockDNF.eval_def {m b : ℕ} (F : BlockDNF m b) (x : Fin m × Fin b → Bool) :
    F.eval x = F.any (fun C => C.eval x) := rfl

/-- A term is clean of width `≤ t` if it has at most `t` literals on pairwise distinct variables. -/
@[expose] def BlockTerm.IsClean {m b : ℕ} (t : ℕ) (C : BlockTerm m b) : Prop :=
  C.length ≤ t ∧ (C.map fun l => (l.block, l.slot)).Nodup

/-- A DNF is clean of width `≤ t` if every term is clean of width `≤ t`. -/
@[expose] def BlockDNF.IsClean {m b : ℕ} (t : ℕ) (F : BlockDNF m b) : Prop :=
  ∀ C ∈ F, C.IsClean t

/-- Flip the polarity of every literal in a term. -/
@[expose] def BlockTerm.flipPol {m b : ℕ} (C : BlockTerm m b) : BlockTerm m b :=
  C.map fun l => ⟨l.block, l.slot, !l.pol⟩

/-- Flip the polarity of every literal in a DNF. -/
@[expose] def BlockDNF.flipPol {m b : ℕ} (F : BlockDNF m b) : BlockDNF m b :=
  F.map BlockTerm.flipPol

theorem BlockDNF.eval_flipPol {m b : ℕ} (F : BlockDNF m b) (x : Fin m × Fin b → Bool) :
    F.flipPol.eval (fun p => !x p) = F.eval x := by
  simp only [BlockDNF.eval, BlockDNF.flipPol, List.any_map]
  congr 1; funext C
  simp only [Function.comp_apply, BlockTerm.eval, BlockTerm.flipPol, List.all_map]
  congr 1; funext l
  simp only [Function.comp_apply, BlockLit.eval]
  cases x (l.block, l.slot) <;> cases l.pol <;> rfl

theorem BlockDNF.isClean_flipPol {m b t : ℕ} {F : BlockDNF m b} (hF : F.IsClean t) :
    F.flipPol.IsClean t := by
  intro C hC
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
  obtain ⟨hlen, hnd⟩ := hF C₀ hC₀
  refine ⟨by simpa [BlockTerm.flipPol] using hlen, ?_⟩
  have hcomp : ((fun l : BlockLit m b => (l.block, l.slot)) ∘
      fun l : BlockLit m b => { block := l.block, slot := l.slot, pol := !l.pol }) =
      fun l => (l.block, l.slot) := rfl
  simpa [BlockTerm.flipPol, List.map_map, hcomp] using hnd

/-- Add a literal `(var, pol)` to a clean term, returning `none` if the opposite literal is
already present and omitting duplicates if the same literal is already present. -/
def insertCleanLit {m b : ℕ} (l : BlockLit m b) (C : BlockTerm m b) : Option (BlockTerm m b) :=
  match C.find? (fun l' => l'.block == l.block && l'.slot == l.slot) with
  | none => some (l :: C)
  | some l' => if l'.pol == l.pol then some C else none

theorem insertCleanLit_spec {m b t : ℕ} {l : BlockLit m b} {C : BlockTerm m b}
    (hC : C.IsClean t) :
    match insertCleanLit l C with
    | none => ∀ x, (l.eval x && C.eval x) = false
    | some C' => C'.IsClean (t + 1) ∧ ∀ x, C'.eval x = (l.eval x && C.eval x) := by
  unfold insertCleanLit
  cases hfind : C.find? (fun l' => l'.block == l.block && l'.slot == l.slot) with
  | none =>
    refine ⟨⟨by have := hC.1; simp; omega, ?_⟩, fun x => by simp [BlockTerm.eval]⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hC.2⟩
    intro hmem
    obtain ⟨l', hl'C, hl'eq⟩ := List.mem_map.mp hmem
    have hfalse := List.find?_eq_none.mp hfind l' hl'C
    simp [Prod.ext_iff] at hl'eq
    simp [hl'eq.1, hl'eq.2] at hfalse
  | some l' =>
    have hl'C : l' ∈ C := List.mem_of_find?_eq_some hfind
    have hl'pred : (l'.block == l.block && l'.slot == l.slot) = true :=
      List.find?_some (p := fun l' : BlockLit m b => l'.block == l.block && l'.slot == l.slot) hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hl'pred
    by_cases hpol : l'.pol = l.pol
    · simp only [hpol, beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨by have := hC.1; omega, hC.2⟩, fun x => ?_⟩
      by_cases hev : C.eval x = true
      · have hl'ev : l'.eval x = true := by
          simpa [BlockTerm.eval] using List.all_eq_true.mp hev l' hl'C
        have hlev : l.eval x = true := by
          simpa [BlockLit.eval, hl'pred.1, hl'pred.2, hpol] using hl'ev
        simp [hev, hlev]
      · simp [hev]
    · simp only [beq_eq_false_iff_ne.mpr hpol, Bool.false_eq_true, ↓reduceIte]
      intro x
      by_cases hev : C.eval x = true
      · have hl'ev : l'.eval x = true := by
          simpa [BlockTerm.eval] using List.all_eq_true.mp hev l' hl'C
        simp only [BlockLit.eval, hl'pred.1, hl'pred.2, beq_iff_eq] at hl'ev
        have hlev : l.eval x = false := by
          simp only [BlockLit.eval, beq_eq_false_iff_ne]
          rw [hl'ev]; exact hpol
        simp [hlev]
      · simp [hev]

/-- Convert a decision tree on `Fin m × Fin b` into a clean DNF computing the same function. -/
def dtToDNF {m b : ℕ} : DecisionTree (Fin m × Fin b) Bool → BlockDNF m b
  | .leaf false => []
  | .leaf true => [[]]
  | .node p t₀ t₁ =>
    (dtToDNF t₀).filterMap (insertCleanLit ⟨p.1, p.2, false⟩) ++
    (dtToDNF t₁).filterMap (insertCleanLit ⟨p.1, p.2, true⟩)

theorem dtToDNF_isClean {m b : ℕ} (T : DecisionTree (Fin m × Fin b) Bool) :
    (dtToDNF T).IsClean T.depth := by
  induction T with
  | leaf val =>
    cases val
    · intro C hC; simp [dtToDNF] at hC
    · intro C hC
      simp only [dtToDNF, List.mem_singleton] at hC
      subst hC
      exact ⟨Nat.zero_le _, List.nodup_nil⟩
  | node p t₀ t₁ ih₀ ih₁ =>
    intro C hC
    simp only [dtToDNF, List.mem_append, List.mem_filterMap] at hC
    rcases hC with ⟨C₀, hC₀, hIns⟩ | ⟨C₁, hC₁, hIns⟩
    · have hspec := insertCleanLit_spec (l := ⟨p.1, p.2, false⟩) (ih₀ C₀ hC₀)
      rw [hIns] at hspec
      exact ⟨hspec.1.1.trans (by simp [DecisionTree.depth]), hspec.1.2⟩
    · have hspec := insertCleanLit_spec (l := ⟨p.1, p.2, true⟩) (ih₁ C₁ hC₁)
      rw [hIns] at hspec
      exact ⟨hspec.1.1.trans (by simp [DecisionTree.depth]), hspec.1.2⟩

theorem dtToDNF_eval {m b : ℕ} (T : DecisionTree (Fin m × Fin b) Bool)
    (x : Fin m × Fin b → Bool) :
    (dtToDNF T).eval x = T.eval x := by
  induction T with
  | leaf val => cases val <;> simp [dtToDNF, BlockDNF.eval, BlockTerm.eval]
  | node p t₀ t₁ ih₀ ih₁ =>
    have hfm : ∀ (l : BlockLit m b) (F : BlockDNF m b) (t : ℕ), F.IsClean t →
        BlockDNF.eval (F.filterMap (insertCleanLit l)) x = (l.eval x && F.eval x) := by
      intro l F t hF
      rw [Bool.eq_iff_iff]
      simp only [BlockDNF.eval, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨C', hC'm, hC'ev⟩
        obtain ⟨C, hC, hIns⟩ := List.mem_filterMap.mp hC'm
        have hspec := insertCleanLit_spec (l := l) (hF C hC)
        rw [hIns] at hspec
        have hboth := hspec.2 x ▸ hC'ev
        simp only [Bool.and_eq_true] at hboth
        exact ⟨hboth.1, C, hC, hboth.2⟩
      · rintro ⟨hlev, C, hC, hCev⟩
        have hspec := insertCleanLit_spec (l := l) (hF C hC)
        cases hIns : insertCleanLit l C with
        | none =>
          rw [hIns] at hspec
          have := hspec x
          simp [hlev, hCev] at this
        | some C' =>
          rw [hIns] at hspec
          refine ⟨C', List.mem_filterMap.mpr ⟨C, hC, hIns⟩, ?_⟩
          rw [hspec.2 x, hlev, hCev]; rfl
    simp only [dtToDNF, BlockDNF.eval, List.any_append]
    change (BlockDNF.eval ((dtToDNF t₀).filterMap (insertCleanLit ⟨p.1, p.2, false⟩)) x ||
        BlockDNF.eval ((dtToDNF t₁).filterMap (insertCleanLit ⟨p.1, p.2, true⟩)) x) =
      cond (x p) (t₁.eval x) (t₀.eval x)
    rw [hfm _ _ _ (dtToDNF_isClean t₀), hfm _ _ _ (dtToDNF_isClean t₁), ih₀, ih₁]
    simp only [BlockLit.eval]
    cases x p <;> simp

/-- Negate the leaves of a decision tree. -/
def dtNeg {ι : Type*} (T : DecisionTree ι Bool) : DecisionTree ι Bool :=
  T.map Bool.not

theorem dtNeg_eval {ι : Type*} (T : DecisionTree ι Bool) (x : ι → Bool) :
    (dtNeg T).eval x = !(T.eval x) := by
  induction T with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtNeg, DecisionTree.map, DecisionTree.eval] at ih₀ ih₁ ⊢
    cases x i <;> simp [ih₀, ih₁]

theorem dtNeg_depth {ι : Type*} (T : DecisionTree ι Bool) :
    (dtNeg T).depth = T.depth := by
  induction T with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtNeg, DecisionTree.map, DecisionTree.depth] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]

theorem dt_complexity_not_eq {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    DecisionTree.complexity (fun x => !f x) = DecisionTree.complexity f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    exact hd ▸ DecisionTree.complexity_le_iff.mpr
      ⟨dtNeg T, fun x => by rw [dtNeg_eval, hT x], (dtNeg_depth T).le⟩
  · obtain ⟨T, hT, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity (fun x => !f x)
    exact hd ▸ DecisionTree.complexity_le_iff.mpr
      ⟨dtNeg T, fun x => by rw [dtNeg_eval, hT x, Bool.not_not], (dtNeg_depth T).le⟩

/-- Flip the polarity of every query branch in a decision tree. -/
def dtFlipInputs {ι : Type*} : DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node i (dtFlipInputs t₁) (dtFlipInputs t₀)

theorem dtFlipInputs_eval {ι : Type*} (T : DecisionTree ι Bool) (x : ι → Bool) :
    (dtFlipInputs T).eval x = T.eval (fun i => !x i) := by
  induction T with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtFlipInputs, DecisionTree.eval]
    cases x i <;> simp [ih₀, ih₁]

theorem dtFlipInputs_depth {ι : Type*} (T : DecisionTree ι Bool) :
    (dtFlipInputs T).depth = T.depth := by
  induction T with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtFlipInputs, DecisionTree.depth, ih₀, ih₁, max_comm]

theorem dt_complexity_comp_not_eq {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    DecisionTree.complexity (fun x => f (fun i => !x i)) = DecisionTree.complexity f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    exact hd ▸ DecisionTree.complexity_le_iff.mpr
      ⟨dtFlipInputs T, fun x => by rw [dtFlipInputs_eval, hT], (dtFlipInputs_depth T).le⟩
  · obtain ⟨T, hT, hd⟩ :=
      DecisionTree.exists_computes_depth_eq_complexity (fun x => f (fun i => !x i))
    exact hd ▸ DecisionTree.complexity_le_iff.mpr
      ⟨dtFlipInputs T, fun x => by
        rw [dtFlipInputs_eval, hT]
        simp,
        (dtFlipInputs_depth T).le⟩

/-! ### Block Projection and Product Weights -/

/-- The positive block projection `π^+(s, v)`: block `i` is alive when `s i = true`, in which case
every slot `j` with `v i j = false` becomes `y i` and every slot with `v i j = true` stays `true`.
When `s i = false`, block `i` is fixed to `v i`. -/
@[expose] def blockProj {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (y : Fin m → Bool) : Fin m × Fin b → Bool :=
  fun p => v p.1 p.2 || (s p.1 && y p.1)

theorem blockProj_def {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (y : Fin m → Bool) (p : Fin m × Fin b) :
    blockProj s v y p = (v p.1 p.2 || (s p.1 && y p.1)) := rfl

/-- The dual (negative) block projection `π^-(s, v)` for bottom-OR Sipser levels. -/
@[expose] def blockProjNeg {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (y : Fin m → Bool) : Fin m × Fin b → Bool :=
  fun p => !(blockProj s v (fun i => !y i) p)

theorem blockProjNeg_def {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (y : Fin m → Bool) (p : Fin m × Fin b) :
    blockProjNeg s v y p = !(blockProj s v (fun i => !y i) p) := rfl

/-- Product weight on `s : Fin m → Bool`: `s i = true` gets weight `1`, `false` gets `Q - 1`. -/
@[expose] def sWeight (Q : ℕ) {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∏ i : Fin m, if s i then 1 else Q - 1

theorem sWeight_def (Q : ℕ) {m : ℕ} (s : Fin m → Bool) :
    sWeight Q s = ∏ i : Fin m, if s i then 1 else Q - 1 := rfl

/-- Product weight on `v : Fin m → Fin b → Bool`: `v i j = false` gets `1`, `true` gets `P - 1`. -/
@[expose] def vWeight (P : ℕ) {m b : ℕ} (v : Fin m → Fin b → Bool) : ℕ :=
  ∏ i : Fin m, ∏ j : Fin b, if v i j then P - 1 else 1

theorem vWeight_def (P : ℕ) {m b : ℕ} (v : Fin m → Fin b → Bool) :
    vWeight P v = ∏ i : Fin m, ∏ j : Fin b, if v i j then P - 1 else 1 := rfl

/-- Joint product weight on `(s, v)`. -/
@[expose] def blockWeight (Q P : ℕ) {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool) : ℕ :=
  sWeight Q s * vWeight P v

theorem blockWeight_def (Q P : ℕ) {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool) :
    blockWeight Q P s v = sWeight Q s * vWeight P v := rfl

theorem sum_sWeight {Q m : ℕ} (hQ : 1 ≤ Q) :
    ∑ s : Fin m → Bool, sWeight Q s = Q ^ m := by
  unfold sWeight
  have h := Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then 1 else Q - 1)
  rw [← h]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, prod_const, card_univ,
    Fintype.card_fin]
  congr 1; omega

theorem sum_vWeight {P m b : ℕ} (hP : 1 ≤ P) :
    ∑ v : Fin m → Fin b → Bool, vWeight P v = P ^ (m * b) := by
  unfold vWeight
  have h := Fintype.prod_sum
    (fun (_ : Fin m) (w : Fin b → Bool) => ∏ j : Fin b, if w j then P - 1 else 1)
  rw [← h]
  have hinner : ∑ w : Fin b → Bool, (∏ j : Fin b, if w j then P - 1 else 1) = P ^ b := by
    have h2 := Fintype.prod_sum (fun (_ : Fin b) (x : Bool) => if x then P - 1 else 1)
    rw [← h2]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, prod_const, card_univ,
      Fintype.card_fin]
    congr 1; omega
  rw [Finset.prod_const, card_univ, Fintype.card_fin, hinner, ← pow_mul, Nat.mul_comm]

theorem sum_blockWeight {Q P m b : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    ∑ sv : (Fin m → Bool) × (Fin m → Fin b → Bool), blockWeight Q P sv.1 sv.2 =
      Q ^ m * P ^ (m * b) := by
  rw [Fintype.sum_prod_type]
  simp only [blockWeight, ← Finset.mul_sum, ← Finset.sum_mul, sum_sWeight hQ, sum_vWeight hP]

/-! ### Partial Block Assignments and the Canonical Block-Decision Tree -/

/-- Combined partial assignment `ρ_σ(s, v, σ)` on `Fin m × Fin b`. -/
@[expose] def combinedAssign {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (σ : Fin m → Option Bool) (p : Fin m × Fin b) : Option Bool :=
  if s p.1 && !v p.1 p.2 then σ p.1 else some (v p.1 p.2)

/-- Agreement of `y : Fin m → Bool` with partial block assignment `σ`. -/
@[expose] def ExtendsPartial {m : ℕ} (σ : Fin m → Option Bool) (y : Fin m → Bool) : Prop :=
  ∀ i val, σ i = some val → y i = val

theorem blockProj_of_combinedAssign_eq_some {m b : ℕ} {s : Fin m → Bool}
    {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {y : Fin m → Bool}
    (hy : ExtendsPartial σ y) {p : Fin m × Fin b} {val : Bool}
    (h : combinedAssign s v σ p = some val) :
    blockProj s v y p = val := by
  unfold combinedAssign at h
  unfold blockProj
  split_ifs at h with hsv
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsv
    rw [hsv.1, hsv.2, hy p.1 val h]; rfl
  · cases h
    cases hv : v p.1 p.2
    · simp only [hv, Bool.not_false, Bool.and_true] at hsv
      simp [hsv]
    · simp

/-- A literal is falsified by `ρ_σ(s, v, σ)`. -/
@[expose] def litFalsified {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (σ : Fin m → Option Bool) (l : BlockLit m b) : Bool :=
  combinedAssign s v σ (l.block, l.slot) == some (!l.pol)

/-- A literal is free under `ρ_σ(s, v, σ)`. -/
@[expose] def litFree {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (σ : Fin m → Option Bool) (l : BlockLit m b) : Bool :=
  (combinedAssign s v σ (l.block, l.slot)).isNone

theorem litFree_iff {m b : ℕ} {s : Fin m → Bool} {v : Fin m → Fin b → Bool}
    {σ : Fin m → Option Bool} {l : BlockLit m b} :
    litFree s v σ l = true ↔ s l.block = true ∧ v l.block l.slot = false ∧ σ l.block = none := by
  unfold litFree combinedAssign
  cases hs : s l.block <;> cases hv : v l.block l.slot <;> cases hσ : σ l.block <;> simp

/-- A term is falsified by `ρ_σ(s, v, σ)` if at least one of its literals is falsified. -/
@[expose] def termFalsified {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (σ : Fin m → Option Bool) (C : BlockTerm m b) : Bool :=
  C.any (litFalsified s v σ)

/-- The deduplicated list of free blocks appearing in term `C` under `ρ_σ(s, v, σ)`. -/
@[expose] def freeBlocks {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (σ : Fin m → Option Bool) (C : BlockTerm m b) : List (Fin m) :=
  ((C.filter (litFree s v σ)).map BlockLit.block).dedup

theorem mem_freeBlocks_iff {m b : ℕ} {s : Fin m → Bool} {v : Fin m → Fin b → Bool}
    {σ : Fin m → Option Bool} {C : BlockTerm m b} {i : Fin m} :
    i ∈ freeBlocks s v σ C ↔ ∃ l ∈ C, l.block = i ∧ litFree s v σ l = true := by
  simp only [freeBlocks, List.mem_dedup, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨l, ⟨hlC, hlF⟩, rfl⟩; exact ⟨l, hlC, rfl, hlF⟩
  · rintro ⟨l, hlC, rfl, hlF⟩; exact ⟨l, ⟨hlC, hlF⟩, rfl⟩

/-- Update a partial block assignment at a single block. -/
@[expose] def updatePartial {m : ℕ} (σ : Fin m → Option Bool) (i : Fin m) (val : Bool) :
    Fin m → Option Bool :=
  fun k => if k = i then some val else σ k

/-- Update a partial block assignment along a list of `(block, val)` pairs. -/
@[expose] def updateMany {m : ℕ} (σ : Fin m → Option Bool) :
    List (Fin m × Bool) → Fin m → Option Bool
  | [] => σ
  | (i, val) :: rest => updateMany (updatePartial σ i val) rest

theorem updateMany_of_not_mem {m : ℕ} (σ : Fin m → Option Bool)
    (pairs : List (Fin m × Bool)) {k : Fin m} (hk : k ∉ pairs.map Prod.fst) :
    updateMany σ pairs k = σ k := by
  induction pairs generalizing σ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [updateMany, ih _ hk.2]
    simp [updatePartial, hk.1]

theorem updateMany_isSome_of_mem {m : ℕ} (σ : Fin m → Option Bool)
    (pairs : List (Fin m × Bool)) {k : Fin m} (hk : k ∈ pairs.map Prod.fst) :
    (updateMany σ pairs k).isSome = true := by
  induction pairs generalizing σ with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hrest
    · by_cases hmem : p.1 ∈ ps.map Prod.fst
      · exact ih _ hmem
      · rw [updateMany, updateMany_of_not_mem _ ps hmem]
        simp [updatePartial]
    · exact ih _ hrest

theorem updateMany_isSome_of_isSome {m : ℕ} (σ : Fin m → Option Bool)
    (pairs : List (Fin m × Bool)) {k : Fin m} (hk : (σ k).isSome = true) :
    (updateMany σ pairs k).isSome = true := by
  induction pairs generalizing σ with
  | nil => exact hk
  | cons p ps ih =>
    apply ih
    unfold updatePartial
    split_ifs <;> simp [hk]

/-- Build a complete binary decision tree querying each block in `I` and feeding the resulting
list of `(block, val)` pairs to `cont`. -/
def branchList {m : ℕ} :
    List (Fin m) → (List (Fin m × Bool) → DecisionTree (Fin m) Bool) → DecisionTree (Fin m) Bool
  | [], cont => cont []
  | i :: is, cont =>
    DecisionTree.node i
      (branchList is fun rest => cont ((i, false) :: rest))
      (branchList is fun rest => cont ((i, true) :: rest))

theorem branchList_eval {m : ℕ} (I : List (Fin m))
    (cont : List (Fin m × Bool) → DecisionTree (Fin m) Bool) (y : Fin m → Bool) :
    (branchList I cont).eval y = (cont (I.map fun i => (i, y i))).eval y := by
  induction I generalizing cont with
  | nil => rfl
  | cons i is ih =>
    simp only [branchList, DecisionTree.eval, List.map_cons]
    cases hy : y i <;> simp [ih]

theorem exists_branch_le_depth {m : ℕ} (I : List (Fin m))
    (cont : List (Fin m × Bool) → DecisionTree (Fin m) Bool) :
    ∃ pairs : List (Fin m × Bool),
      pairs.map Prod.fst = I ∧
      (branchList I cont).depth = I.length + (cont pairs).depth := by
  induction I generalizing cont with
  | nil => exact ⟨[], rfl, by simp [branchList]⟩
  | cons i is ih =>
    obtain ⟨p₀, hp₀, hd₀⟩ := ih (fun rest => cont ((i, false) :: rest))
    obtain ⟨p₁, hp₁, hd₁⟩ := ih (fun rest => cont ((i, true) :: rest))
    simp only [branchList, DecisionTree.depth, List.length_cons]
    by_cases hle : (branchList is fun rest => cont ((i, false) :: rest)).depth ≤
        (branchList is fun rest => cont ((i, true) :: rest)).depth
    · refine ⟨(i, true) :: p₁, by simp [hp₁], ?_⟩
      rw [Nat.max_eq_right hle, hd₁]; omega
    · refine ⟨(i, false) :: p₀, by simp [hp₀], ?_⟩
      rw [Nat.max_eq_left (Nat.le_of_not_ge hle), hd₀]; omega

/-- The canonical block-decision tree for `F ∘ blockProj s v` starting from partial assignment `σ`,
bounded by `fuel`. -/
def canonTreeAux {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool) (v : Fin m → Fin b → Bool) :
    ℕ → (Fin m → Option Bool) → DecisionTree (Fin m) Bool
  | 0, _ => DecisionTree.leaf false
  | fuel + 1, σ =>
    match F.find? (fun C => !termFalsified s v σ C) with
    | none => DecisionTree.leaf false
    | some C =>
      let I := freeBlocks s v σ C
      if I.isEmpty then DecisionTree.leaf true
      else branchList I (fun pairs => canonTreeAux F s v fuel (updateMany σ pairs))

/-- Count of unassigned blocks in `σ`. -/
def freeCount {m : ℕ} (σ : Fin m → Option Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (σ i).isNone).card

theorem freeCount_updatePartial_lt {m : ℕ} {σ : Fin m → Option Bool} {i : Fin m} {val : Bool}
    (hnone : σ i = none) :
    freeCount (updatePartial σ i val) < freeCount σ := by
  unfold freeCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, updatePartial] at hk ⊢
    by_cases hki : k = i
    · subst hki; simp at hk
    · simpa [hki] using hk
  · have hi : i ∈ Finset.univ.filter (fun k : Fin m => (σ k).isNone) := by simp [hnone]
    rw [← heq] at hi
    simp [updatePartial] at hi

theorem freeCount_updatePartial_le {m : ℕ} (σ : Fin m → Option Bool) (i : Fin m) (val : Bool) :
    freeCount (updatePartial σ i val) ≤ freeCount σ := by
  unfold freeCount
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, updatePartial] at hk ⊢
  by_cases hki : k = i
  · subst hki; simp at hk
  · simpa [hki] using hk

theorem freeCount_updateMany_le {m : ℕ} (σ : Fin m → Option Bool) (pairs : List (Fin m × Bool)) :
    freeCount (updateMany σ pairs) ≤ freeCount σ := by
  induction pairs generalizing σ with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih _).trans (freeCount_updatePartial_le σ p.1 p.2)

theorem freeCount_updateMany_lt {m : ℕ} {σ : Fin m → Option Bool} {pairs : List (Fin m × Bool)}
    {i : Fin m} {val : Bool} (hmem : (i, val) ∈ pairs) (hnone : σ i = none) :
    freeCount (updateMany σ pairs) < freeCount σ := by
  induction pairs generalizing σ with
  | nil => simp at hmem
  | cons p ps ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact (freeCount_updateMany_le (updatePartial σ i val) ps).trans_lt
        (freeCount_updatePartial_lt hnone)
    · by_cases hpi : p.1 = i
      · subst hpi
        exact (freeCount_updateMany_le (updatePartial σ p.1 p.2) ps).trans_lt
          (freeCount_updatePartial_lt hnone)
      · have hnone' : updatePartial σ p.1 p.2 i = none := by
          simp [updatePartial, Ne.symm hpi, hnone]
        exact (ih hrest hnone').trans_le (freeCount_updatePartial_le σ p.1 p.2)

theorem extendsPartial_updateMany_map {m : ℕ} {σ : Fin m → Option Bool} {y : Fin m → Bool}
    (hy : ExtendsPartial σ y) (I : List (Fin m)) :
    ExtendsPartial (updateMany σ (I.map fun i => (i, y i))) y := by
  induction I generalizing σ with
  | nil => exact hy
  | cons i is ih =>
    apply ih
    intro k val hk
    unfold updatePartial at hk
    split_ifs at hk with hki
    · cases hk; subst hki; rfl
    · exact hy k val hk

/-- Soundness of `canonTreeAux`: whenever `freeCount σ < fuel`, it evaluates `F ∘ blockProj s v`
on every `y` extending `σ`. -/
theorem canonTreeAux_eval {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool)
    (v : Fin m → Fin b → Bool) :
    ∀ (fuel : ℕ) (σ : Fin m → Option Bool), freeCount σ < fuel →
      ∀ y : Fin m → Bool, ExtendsPartial σ y →
        (canonTreeAux F s v fuel σ).eval y = F.eval (blockProj s v y) := by
  intro fuel
  induction fuel with
  | zero => intro σ hfc; omega
  | succ fuel ih =>
    intro σ hfc y hy
    unfold canonTreeAux
    cases hfind : F.find? (fun C => !termFalsified s v σ C) with
    | none =>
      simp only [DecisionTree.eval_leaf]
      symm
      rw [BlockDNF.eval, List.any_eq_false]
      intro C hC
      have hfals0 := List.find?_eq_none.mp hfind C hC
      have hfals : termFalsified s v σ C = true := by
        cases h : termFalsified s v σ C <;> simp_all
      obtain ⟨l, hlC, hlf⟩ := List.any_eq_true.mp hfals
      simp only [litFalsified, beq_iff_eq] at hlf
      have hval := blockProj_of_combinedAssign_eq_some hy hlf
      have hEvalFalse : C.eval (blockProj s v y) = false := by
        rw [BlockTerm.eval, List.all_eq_false]
        refine ⟨l, hlC, ?_⟩
        simp [BlockLit.eval, hval]
      simp [hEvalFalse]
    | some C =>
      have hCF : C ∈ F := List.mem_of_find?_eq_some hfind
      have hCnotF : termFalsified s v σ C = false := by
        simpa using List.find?_some hfind
      by_cases hemp : (freeBlocks s v σ C).isEmpty
      · simp only [hemp, ↓reduceIte, DecisionTree.eval_leaf]
        symm
        rw [BlockDNF.eval, List.any_eq_true]
        refine ⟨C, hCF, ?_⟩
        rw [BlockTerm.eval, List.all_eq_true]
        intro l hlC
        have hnotF : litFalsified s v σ l = false :=
          Bool.eq_false_iff.mpr (List.any_eq_false.mp hCnotF l hlC)
        have hnotFree : litFree s v σ l = false := by
          by_contra hfr
          have hfr' : litFree s v σ l = true := by cases h : litFree s v σ l <;> simp_all
          have hmem : l.block ∈ freeBlocks s v σ C :=
            mem_freeBlocks_iff.mpr ⟨l, hlC, rfl, hfr'⟩
          rw [List.isEmpty_iff] at hemp
          rw [hemp] at hmem
          simp at hmem
        cases hca : combinedAssign s v σ (l.block, l.slot) with
        | none => simp [litFree, hca] at hnotFree
        | some val =>
          have hne : val ≠ !l.pol := by
            intro heq; subst heq; simp [litFalsified, hca] at hnotF
          have hveq : val = l.pol := by cases val <;> cases h : l.pol <;> simp_all
          have hbp := blockProj_of_combinedAssign_eq_some hy hca
          simp [BlockLit.eval, hbp, hveq]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, branchList_eval]
        have hne : freeBlocks s v σ C ≠ [] := by
          intro hnil; rw [hnil] at hemp; simp at hemp
        obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨l₀, -, rfl, hl₀⟩ := mem_freeBlocks_iff.mp hi₀
        have hnone₀ : σ l₀.block = none := (litFree_iff.mp hl₀).2.2
        have hfc' :
            freeCount (updateMany σ ((freeBlocks s v σ C).map fun i => (i, y i))) < fuel := by
          have hlt := freeCount_updateMany_lt
            (List.mem_map_of_mem (f := fun i => (i, y i)) hi₀) hnone₀
          omega
        exact ih _ hfc' y (extendsPartial_updateMany_map hy _)

/-- The canonical decision tree of `F ∘ blockProj s v` computes `F ∘ blockProj s v`, hence its
depth upper-bounds `DecisionTree.complexity (F ∘ blockProj s v)`. -/
theorem complexity_le_canonTreeAux_depth {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool)
    (v : Fin m → Fin b → Bool) :
    DecisionTree.complexity (fun y => F.eval (blockProj s v y)) ≤
      (canonTreeAux F s v (m + 1) (fun _ => none)).depth := by
  refine DecisionTree.complexity_le_depth fun y => ?_
  refine canonTreeAux_eval F s v (m + 1) (fun _ => none) ?_ y (fun _ _ h => by simp at h)
  have hfc : freeCount (m := m) (fun _ => none) ≤ m := by
    unfold freeCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

/-! ### Canonical Traces, Encoding, Decoding, and Exact Weight Accounting -/

/-- One step of a truncated canonical trace: the first non-falsified term `C` and the list of
`(block, branchVal)` pairs processed at that step. -/
abbrev TraceStep (m b : ℕ) := BlockTerm m b × List (Fin m × Bool)

/-- Predicate stating that `trace` is a valid truncated canonical trace of total block count `r`
for `(F, s, v, σ)`. -/
@[expose] def ValidTrace {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool)
    (v : Fin m → Fin b → Bool) :
    (Fin m → Option Bool) → ℕ → List (TraceStep m b) → Prop
  | _, r, [] => r = 0
  | σ, r, (C, pairs) :: rest =>
    F.find? (fun C' => !termFalsified s v σ C') = some C ∧
    pairs ≠ [] ∧
    (pairs.map Prod.fst).Nodup ∧
    (∀ i ∈ pairs.map Prod.fst, i ∈ freeBlocks s v σ C) ∧
    match rest with
    | [] => pairs.length = r
    | _ :: _ =>
      pairs.map Prod.fst = freeBlocks s v σ C ∧
      pairs.length < r ∧
      ValidTrace F s v (updateMany σ pairs) (r - pairs.length) rest

/-- Extract a valid trace of total block count `r ≥ 1` whenever `(canonTreeAux ...).depth ≥ r`. -/
theorem exists_validTrace_of_le_depth {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool)
    (v : Fin m → Fin b → Bool) :
    ∀ (fuel : ℕ) (σ : Fin m → Option Bool) (r : ℕ), 1 ≤ r →
      r ≤ (canonTreeAux F s v fuel σ).depth →
      ∃ trace : List (TraceStep m b), ValidTrace F s v σ r trace := by
  intro fuel
  induction fuel with
  | zero => intro σ r hr hd; simp [canonTreeAux] at hd; omega
  | succ fuel ih =>
    intro σ r hr hd
    unfold canonTreeAux at hd
    cases hfind : F.find? (fun C => !termFalsified s v σ C) with
    | none => rw [hfind] at hd; simp at hd; omega
    | some C =>
      rw [hfind] at hd
      dsimp only at hd
      by_cases hemp : (freeBlocks s v σ C).isEmpty
      · simp [hemp] at hd; omega
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hd
        set I := freeBlocks s v σ C
        have hInd : I.Nodup := List.nodup_dedup _
        obtain ⟨pairs, hpFst, hpDepth⟩ :=
          exists_branch_le_depth I (fun p => canonTreeAux F s v fuel (updateMany σ p))
        rw [hpDepth] at hd
        by_cases hle : r ≤ I.length
        · refine ⟨[(C, pairs.take r)], hfind, ?_, ?_, ?_, ?_⟩
          · intro hnil
            have := congrArg List.length hnil
            have hplen : pairs.length = I.length := by
              rw [← List.length_map (f := Prod.fst), hpFst]
            simp only [List.length_take, List.length_nil, hplen, Nat.min_eq_left hle] at this
            omega
          · rw [List.map_take, hpFst]
            exact hInd.sublist (List.take_sublist r I)
          · intro i hi
            rw [List.map_take, hpFst] at hi
            exact List.mem_of_mem_take hi
          · have hplen : pairs.length = I.length := by
              rw [← List.length_map (f := Prod.fst), hpFst]
            simp [hplen, hle]
        · have hgt : I.length < r := Nat.lt_of_not_ge hle
          have hplen : pairs.length = I.length := by
            rw [← List.length_map (f := Prod.fst), hpFst]
          have hrem : 1 ≤ r - pairs.length := by omega
          have hd' : r - pairs.length ≤ (canonTreeAux F s v fuel (updateMany σ pairs)).depth := by
            omega
          obtain ⟨rest, hrest⟩ := ih (updateMany σ pairs) (r - pairs.length) hrem hd'
          cases rest with
          | nil =>
            simp only [ValidTrace] at hrest
            omega
          | cons step tail =>
            refine ⟨(C, pairs) :: step :: tail, hfind, ?_, hpFst ▸ hInd,
              fun i hi => by rwa [hpFst] at hi, hpFst, by omega, hrest⟩
            intro hnil
            rw [hnil] at hpFst
            rw [List.isEmpty_iff] at hemp
            exact hemp hpFst.symm

/-- All blocks touched by a trace. -/
@[expose] def traceBlocks {m b : ℕ} (trace : List (TraceStep m b)) : List (Fin m) :=
  trace.flatMap fun step => step.2.map Prod.fst

theorem traceBlocks_def {m b : ℕ} (trace : List (TraceStep m b)) :
    traceBlocks trace = trace.flatMap (fun step => step.2.map Prod.fst) := rfl

/-- Sum of block counts in a trace. -/
@[expose] def traceLen {m b : ℕ} (trace : List (TraceStep m b)) : ℕ :=
  (trace.map fun step => step.2.length).sum

theorem traceLen_def {m b : ℕ} (trace : List (TraceStep m b)) :
    traceLen trace = (trace.map fun step => step.2.length).sum := rfl

theorem validTrace_nil_iff {m b : ℕ} (F : BlockDNF m b) (s : Fin m → Bool)
    (v : Fin m → Fin b → Bool) (σ : Fin m → Option Bool) (r : ℕ) :
    ValidTrace F s v σ r [] ↔ r = 0 := Iff.rfl

theorem validTrace_blocks_spec {m b : ℕ} {F : BlockDNF m b} {s : Fin m → Bool}
    {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ} {trace : List (TraceStep m b)}
    (ht : ValidTrace F s v σ r trace) :
    traceLen trace = r ∧
    (traceBlocks trace).Nodup ∧
    ∀ i ∈ traceBlocks trace, s i = true ∧ σ i = none := by
  induction trace generalizing σ r with
  | nil =>
    simp only [ValidTrace] at ht
    subst ht
    exact ⟨rfl, List.nodup_nil, fun _ h => by simp [traceBlocks] at h⟩
  | cons step rest ih =>
    rcases step with ⟨C, pairs⟩
    rcases ht with ⟨hfind, hne, hnd, hsub, htail⟩
    cases rest with
    | nil =>
      simp only [traceLen, traceBlocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨htail, hnd, fun i hi => ?_⟩
      obtain ⟨l, -, rfl, hlF⟩ := mem_freeBlocks_iff.mp (hsub i hi)
      exact ⟨(litFree_iff.mp hlF).1, (litFree_iff.mp hlF).2.2⟩
    | cons step2 tail =>
      rcases htail with ⟨hfull, hlt, hvt⟩
      obtain ⟨hlenR, hndR, hspecR⟩ := ih hvt
      refine ⟨?_, ?_, ?_⟩
      · simp only [traceLen, List.map_cons, List.sum_cons] at hlenR ⊢
        omega
      · simp only [traceBlocks, List.flatMap_cons] at hndR ⊢
        rw [List.nodup_append]
        refine ⟨hnd, hndR, fun i hi₁ j hj₂ heq => ?_⟩
        subst heq
        have hnone := (hspecR i hj₂).2
        have hsome := updateMany_isSome_of_mem σ pairs hi₁
        simp [hnone] at hsome
      · intro i hi
        have hi' : i ∈ pairs.map Prod.fst ∨ i ∈ traceBlocks (step2 :: tail) := by
          simpa only [traceBlocks, List.flatMap_cons, List.mem_append] using hi
        rcases hi' with hi₁ | hi₂
        · obtain ⟨l, -, rfl, hlF⟩ := mem_freeBlocks_iff.mp (hsub i hi₁)
          exact ⟨(litFree_iff.mp hlF).1, (litFree_iff.mp hlF).2.2⟩
        · obtain ⟨hsi, hσi⟩ := hspecR i hi₂
          refine ⟨hsi, ?_⟩
          by_contra hneσ
          have hsome : (σ i).isSome = true := by cases h : σ i <;> simp_all
          have hsome' := updateMany_isSome_of_isSome σ pairs hsome
          simp [hσi] at hsome'

/-- Apply one trace step to `(s, v)`: set `s i := false` for `i ∈ pairs.map Prod.fst`, and set
`v i j := true` for every positive literal `(i, j, true) ∈ C` with `i ∈ pairs.map Prod.fst`. -/
@[expose] def applyStep {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (step : TraceStep m b) : (Fin m → Bool) × (Fin m → Fin b → Bool) :=
  let J := step.2.map Prod.fst
  (fun i => if i ∈ J then false else s i,
   fun i j => if i ∈ J && step.1.any (fun l => l.block == i && l.slot == j && l.pol) then
     true else v i j)

theorem applyStep_def {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (step : TraceStep m b) :
    applyStep s v step =
      (fun i => if i ∈ step.2.map Prod.fst then false else s i,
       fun i j => if i ∈ step.2.map Prod.fst &&
           step.1.any (fun l => l.block == i && l.slot == j && l.pol) then
         true else v i j) := rfl

/-- Apply all steps of a trace to `(s, v)`. -/
@[expose] def applyTrace {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool) :
    List (TraceStep m b) → (Fin m → Bool) × (Fin m → Fin b → Bool)
  | [] => (s, v)
  | step :: rest =>
    let sv := applyTrace s v rest
    applyStep sv.1 sv.2 step

theorem applyTrace_nil {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool) :
    applyTrace s v [] = (s, v) := rfl

theorem applyTrace_cons {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (step : TraceStep m b) (rest : List (TraceStep m b)) :
    applyTrace s v (step :: rest) =
      applyStep (applyTrace s v rest).1 (applyTrace s v rest).2 step := rfl

theorem applyTrace_s_eq {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (trace : List (TraceStep m b)) (i : Fin m) :
    (applyTrace s v trace).1 i = if i ∈ traceBlocks trace then false else s i := by
  induction trace with
  | nil => simp [applyTrace, traceBlocks]
  | cons step rest ih =>
    have hmem : (i ∈ traceBlocks (step :: rest)) ↔
        (i ∈ step.2.map Prod.fst ∨ i ∈ traceBlocks rest) := by
      simp [traceBlocks]
    simp only [applyTrace, applyStep, ih, hmem]
    by_cases h1 : i ∈ step.2.map Prod.fst <;> by_cases h2 : i ∈ traceBlocks rest <;> simp [h1, h2]

theorem applyTrace_v_of_not_mem {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (trace : List (TraceStep m b)) {i : Fin m} (hi : i ∉ traceBlocks trace) (j : Fin b) :
    (applyTrace s v trace).2 i j = v i j := by
  induction trace with
  | nil => rfl
  | cons step rest ih =>
    have hi' : i ∉ step.2.map Prod.fst ∧ i ∉ traceBlocks rest := by
      simpa only [traceBlocks, List.flatMap_cons, List.mem_append, not_or] using hi
    simp only [applyTrace, applyStep, decide_eq_false hi'.1, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact ih hi'.2

theorem applyTrace_v_mono {m b : ℕ} (s : Fin m → Bool) (v : Fin m → Fin b → Bool)
    (trace : List (TraceStep m b)) {i : Fin m} {j : Fin b} (hv : v i j = true) :
    (applyTrace s v trace).2 i j = true := by
  induction trace with
  | nil => exact hv
  | cons step rest ih =>
    simp only [applyTrace, applyStep]
    split_ifs
    · rfl
    · exact ih

/-- Key decoder invariant (1): the first term `C` of a valid trace is NOT falsified after applying
the entire trace `(C, pairs) :: rest`. -/
theorem not_termFalsified_applyTrace {m b t : ℕ} {F : BlockDNF m b} (hF : F.IsClean t)
    {s : Fin m → Bool} {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ}
    {C : BlockTerm m b} {pairs : List (Fin m × Bool)} {rest : List (TraceStep m b)}
    (ht : ValidTrace F s v σ r ((C, pairs) :: rest)) :
    termFalsified (applyTrace s v ((C, pairs) :: rest)).1
      (applyTrace s v ((C, pairs) :: rest)).2 σ C = false := by
  have hspec := validTrace_blocks_spec ht
  rcases ht with ⟨hfind, -, hnd, hsub, htail⟩
  have hCF : C ∈ F := List.mem_of_find?_eq_some hfind
  have hCclean : C.IsClean t := hF C hCF
  have hCnotF : termFalsified s v σ C = false := by simpa using List.find?_some hfind
  rw [termFalsified, List.any_eq_false]
  intro l hlC
  have hlnotF : litFalsified s v σ l = false :=
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hCnotF l hlC)
  set s' := (applyTrace s v ((C, pairs) :: rest)).1
  set v' := (applyTrace s v ((C, pairs) :: rest)).2
  by_cases hJ : l.block ∈ pairs.map Prod.fst
  · have hs' : s' l.block = false := by
      simp [s', applyTrace_s_eq, traceBlocks, hJ]
    have hndAll : (traceBlocks ((C, pairs) :: rest)).Nodup := hspec.2.1
    simp only [traceBlocks, List.flatMap_cons, List.nodup_append] at hndAll
    have hnotR : l.block ∉ traceBlocks rest := fun h => hndAll.2.2 l.block hJ l.block h rfl
    have hvR : (applyTrace s v rest).2 l.block l.slot = v l.block l.slot :=
      applyTrace_v_of_not_mem s v rest hnotR l.slot
    cases hpol : l.pol
    · -- `l.pol = false`: `v l.block l.slot` must be `false`
      have hv0 : v l.block l.slot = false := by
        by_contra h1
        have hv1 : v l.block l.slot = true := by cases h : v l.block l.slot <;> simp_all
        simp [litFalsified, combinedAssign, hv1, hpol] at hlnotF
      have hnoPos :
          C.any (fun l' => l'.block == l.block && l'.slot == l.slot && l'.pol) = false := by
        rw [List.any_eq_false]
        intro l' hl'C
        by_cases hvar : l'.block = l.block ∧ l'.slot = l.slot
        · have heq : l' = l := by
            have hnodup := hCclean.2
            obtain ⟨idx₁, h₁, rfl⟩ := List.getElem_of_mem hlC
            obtain ⟨idx₂, h₂, rfl⟩ := List.getElem_of_mem hl'C
            have hidx : idx₂ = idx₁ := by
              have hmap := List.nodup_iff_injective_getElem.mp hnodup
              have hlen1 : idx₁ < (C.map fun l => (l.block, l.slot)).length := by simpa using h₁
              have hlen2 : idx₂ < (C.map fun l => (l.block, l.slot)).length := by simpa using h₂
              have hfeq : (⟨idx₂, hlen2⟩ : Fin _) = ⟨idx₁, hlen1⟩ := hmap (by
                simp [hvar.1, hvar.2])
              exact congrArg Fin.val hfeq
            subst hidx; rfl
          subst heq; simp [hpol]
        · intro ht'
          simp only [Bool.and_eq_true, beq_iff_eq] at ht'
          exact hvar ⟨ht'.1.1, ht'.1.2⟩
      have hv' : v' l.block l.slot = false := by
        simp only [v', applyTrace, applyStep, decide_eq_true hJ, hnoPos, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, hvR, hv0]
      simp [litFalsified, combinedAssign, hs', hv', hpol]
    · -- `l.pol = true`: `applyStep` sets `v' l.block l.slot = true`
      have hhasPos : C.any (fun l' => l'.block == l.block && l'.slot == l.slot && l'.pol) = true :=
        List.any_eq_true.mpr ⟨l, hlC, by simp [hpol]⟩
      have hv' : v' l.block l.slot = true := by
        simp only [v', applyTrace, applyStep, decide_eq_true hJ, hhasPos, Bool.and_true, ↓reduceIte]
      simp [litFalsified, combinedAssign, hs', hv', hpol]
  · by_cases hR : l.block ∈ traceBlocks rest
    · -- `l.block ∈ traceBlocks rest`, so `rest` is non-empty
      cases rest with
      | nil => simp [traceBlocks] at hR
      | cons step2 tail =>
        rcases htail with ⟨hfull, -, -⟩
        have hmemAll : l.block ∈ traceBlocks ((C, pairs) :: step2 :: tail) := by
          unfold traceBlocks at hR ⊢
          rw [List.flatMap_cons, List.mem_append]
          exact Or.inr hR
        have hblockSpec := hspec.2.2 l.block hmemAll
        have hnotFree : litFree s v σ l = false := by
          by_contra hfr
          have hfr' : litFree s v σ l = true := by cases h : litFree s v σ l <;> simp_all
          have hmem : l.block ∈ freeBlocks s v σ C :=
            mem_freeBlocks_iff.mpr ⟨l, hlC, rfl, hfr'⟩
          rw [← hfull] at hmem
          exact hJ hmem
        have hv1 : v l.block l.slot = true := by
          cases hv : v l.block l.slot
          · exfalso
            have hfr : litFree s v σ l = true :=
              litFree_iff.mpr ⟨hblockSpec.1, hv, hblockSpec.2⟩
            simp [hfr] at hnotFree
          · rfl
        have hpol1 : l.pol = true := by
          cases hp : l.pol
          · simp [litFalsified, combinedAssign, hv1, hp] at hlnotF
          · rfl
        have hv' : v' l.block l.slot = true := applyTrace_v_mono s v _ hv1
        simp [litFalsified, combinedAssign, hv', hpol1]
    · -- `l.block ∉ traceBlocks ((C, pairs) :: rest)`: `(s', v')` agrees with `(s, v)` on `l.block`
      have hnotAll : l.block ∉ traceBlocks ((C, pairs) :: rest) := by
        simp only [traceBlocks, List.flatMap_cons, List.mem_append, not_or]
        exact ⟨hJ, hR⟩
      have hs' : s' l.block = s l.block := by simp [s', applyTrace_s_eq, hnotAll]
      have hv' : v' l.block l.slot = v l.block l.slot :=
        applyTrace_v_of_not_mem s v _ hnotAll l.slot
      simpa [litFalsified, combinedAssign, hs', hv'] using hlnotF

/-- Key decoder invariant (2): every term `C'` falsified under `(s, v, σ)` remains falsified after
applying a valid trace. -/
theorem termFalsified_applyTrace {m b : ℕ} {F : BlockDNF m b}
    {s : Fin m → Bool} {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ}
    {trace : List (TraceStep m b)} (ht : ValidTrace F s v σ r trace)
    {C' : BlockTerm m b} (hfals : termFalsified s v σ C' = true) :
    termFalsified (applyTrace s v trace).1 (applyTrace s v trace).2 σ C' = true := by
  have hspec := validTrace_blocks_spec ht
  obtain ⟨l, hlC', hlf⟩ := List.any_eq_true.mp hfals
  rw [termFalsified, List.any_eq_true]
  refine ⟨l, hlC', ?_⟩
  by_cases hmem : l.block ∈ traceBlocks trace
  · obtain ⟨hsi, hσi⟩ := hspec.2.2 l.block hmem
    simp only [litFalsified, combinedAssign, hsi, Bool.true_and, beq_iff_eq] at hlf
    have hv1 : v l.block l.slot = true := by
      cases hv : v l.block l.slot
      · simp [hv, hσi] at hlf
      · rfl
    have hpol0 : l.pol = false := by
      simpa [hv1] using hlf
    have hv' : (applyTrace s v trace).2 l.block l.slot = true := applyTrace_v_mono s v trace hv1
    simp [litFalsified, combinedAssign, hv', hpol0]
  · have hs' : (applyTrace s v trace).1 l.block = s l.block := by
      simp [applyTrace_s_eq, hmem]
    have hv' : (applyTrace s v trace).2 l.block l.slot = v l.block l.slot :=
      applyTrace_v_of_not_mem s v trace hmem l.slot
    simpa [litFalsified, combinedAssign, hs', hv'] using hlf

/-- Therefore `F.find?` on `(applyTrace s v ((C, pairs) :: rest), σ)` returns `some C`! -/
theorem find?_applyTrace_eq_some {m b t : ℕ} {F : BlockDNF m b} (hF : F.IsClean t)
    {s : Fin m → Bool} {v : Fin m → Fin b → Bool} {σ : Fin m → Option Bool} {r : ℕ}
    {C : BlockTerm m b} {pairs : List (Fin m × Bool)} {rest : List (TraceStep m b)}
    (ht : ValidTrace F s v σ r ((C, pairs) :: rest)) :
    F.find? (fun C' => !termFalsified (applyTrace s v ((C, pairs) :: rest)).1
      (applyTrace s v ((C, pairs) :: rest)).2 σ C') = some C := by
  have hnotF := not_termFalsified_applyTrace hF ht
  have hfind0 := ht.1
  have hgo : ∀ (L : BlockDNF m b),
      L.find? (fun C' => !termFalsified s v σ C') = some C →
      (∀ C' ∈ L, termFalsified s v σ C' = true →
        termFalsified (applyTrace s v ((C, pairs) :: rest)).1
          (applyTrace s v ((C, pairs) :: rest)).2 σ C' = true) →
      L.find? (fun C' => !termFalsified (applyTrace s v ((C, pairs) :: rest)).1
        (applyTrace s v ((C, pairs) :: rest)).2 σ C') = some C := by
    intro L hL hpres
    induction L with
    | nil => simp at hL
    | cons C₀ Ls ih =>
      simp only [List.find?_cons] at hL ⊢
      cases hf₀ : termFalsified s v σ C₀
      · rw [hf₀] at hL
        simp only [Bool.not_false] at hL
        cases hL
        simp [hnotF]
      · rw [hf₀] at hL
        simp only [Bool.not_true] at hL
        have hf₀' := hpres C₀ List.mem_cons_self hf₀
        simp only [hf₀', Bool.not_true]
        exact ih hL (fun C' hC' => hpres C' (List.mem_cons_of_mem _ hC'))
  exact hgo F hfind0 (fun C' _ => termFalsified_applyTrace ht)

end CslibFrontier.Circuits.Boolean.Hastad
