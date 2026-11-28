module

public import CslibFrontier.Probability.Minimax
public import CslibFrontier.Probability.Product
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Decision Trees and Core Complexity Measures

Core definitions and foundational properties for deterministic and randomized parity decision trees
over `ι → ZMod 2`, distributional and average-case parity query complexity, product distributions,
direct-sum and XOR-composed functions, Yao's minimax principle, Markov tree pruning, and the
pure-constraint rank sum bound for linear subspaces over product coordinate spaces.

## Main definitions

* `ParityTree`: deterministic parity decision tree querying inner products `a ⬝ᵥ x` over `ZMod 2`.
* `RandParityTree`: finitely supported probability distribution over `ParityTree`.
* `detComplexity`, `distComplexity`, `avgDistComplexity`, `randComplexity`, `prodDistComplexity`:
  deterministic, distributional, average-case distributional, randomized, and product-distribution
  parity decision tree complexities.
* `IsProductDist`, `IsZeroBiased`, `IsLambdaBounded`: product, zero-biased, and `λ`-bounded input
  distributions over `ι → ZMod 2`.
* `directSumFun`, `xorFun`: the `k`-fold direct sum and `k`-fold XOR of a function.
* `pureCoordSubspace`, `pureRank`: pure coordinate constraints and pure rank on `k` copies.

## Main results

* `yao_minimax`: distributional parity decision tree complexity is bounded above by randomized
  complexity.
* `pruning_parity_trees`: worst-case distributional complexity at error `ε + δ` is bounded by
  `1 / δ` times average-case distributional complexity at error `ε`.
* `sum_pureRank_le_finrank`: the sum of pure ranks across `k` copies is at most the total rank.
-/

public section

namespace CslibFrontier.Computability.ParityDecisionTree

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-- Helper: every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Deterministic Parity Decision Trees -/

/-- A deterministic parity decision tree on inputs `x : ι → ZMod 2` with outputs in `β`.
Each internal node queries the inner product `a ⬝ᵥ x ∈ ZMod 2` and branches to `zero` if `0`
and to `one` if `1`. -/
inductive ParityTree (ι : Type*) (β : Type*) : Type _
  | leaf (val : β)
  | node (query : ι → ZMod 2) (zero one : ParityTree ι β)

namespace ParityTree

variable {ι κ β γ : Type*}

/-- Evaluate a deterministic parity decision tree on input `x : ι → ZMod 2`. -/
@[expose] def eval [Fintype ι] : ParityTree ι β → (ι → ZMod 2) → β
  | leaf b, _ => b
  | node a t₀ t₁, x => if dotProduct a x = 0 then t₀.eval x else t₁.eval x

/-- Worst-case depth of a parity decision tree. -/
@[expose] def depth : ParityTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Number of parity queries `q(T, x)` made by `T` on input `x`. -/
@[expose] def queriesMade [Fintype ι] : ParityTree ι β → (ι → ZMod 2) → ℕ
  | leaf _, _ => 0
  | node a t₀ t₁, x => (if dotProduct a x = 0 then t₀.queriesMade x else t₁.queriesMade x) + 1

/-- Number of leaves of a parity decision tree. -/
@[expose] def leafCount : ParityTree ι β → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Post-process the leaf labels of a parity decision tree. -/
@[expose] def map (g : β → γ) : ParityTree ι β → ParityTree ι γ
  | leaf b => leaf (g b)
  | node a t₀ t₁ => node a (t₀.map g) (t₁.map g)

/-- Reindex the input coordinates of a parity decision tree along a bijection. -/
@[expose] def mapQueries (e : ι ≃ κ) : ParityTree ι β → ParityTree κ β
  | leaf b => leaf b
  | node a t₀ t₁ => node (a ∘ e.symm) (t₀.mapQueries e) (t₁.mapQueries e)

/-- Prune a parity decision tree to depth at most `d`, replacing deeper subtrees by `leaf b₀`. -/
@[expose] def pruneToDepth (b₀ : β) : ℕ → ParityTree ι β → ParityTree ι β
  | _, leaf b => leaf b
  | 0, node _ _ _ => leaf b₀
  | d + 1, node a t₀ t₁ => node a (t₀.pruneToDepth b₀ d) (t₁.pruneToDepth b₀ d)

/-- The list of all leaf labels appearing in `T`. -/
@[expose] def leafLabels : ParityTree ι β → List β
  | leaf b => [b]
  | node _ t₀ t₁ => t₀.leafLabels ++ t₁.leafLabels

/-- A deterministic parity decision tree computes `f` if it agrees with `f` on all inputs. -/
@[expose] def Computes [Fintype ι] (T : ParityTree ι β) (f : (ι → ZMod 2) → β) : Prop :=
  ∀ x, T.eval x = f x

@[simp] theorem eval_leaf [Fintype ι] (b : β) (x : ι → ZMod 2) :
    (leaf b : ParityTree ι β).eval x = b := rfl

@[simp] theorem eval_node [Fintype ι] (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (x : ι → ZMod 2) :
    (node a t₀ t₁).eval x = if dotProduct a x = 0 then t₀.eval x else t₁.eval x := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : ParityTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β) :
    (node a t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl

@[simp] theorem queriesMade_leaf [Fintype ι] (b : β) (x : ι → ZMod 2) :
    (leaf b : ParityTree ι β).queriesMade x = 0 := rfl

@[simp] theorem queriesMade_node [Fintype ι] (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (x : ι → ZMod 2) :
    (node a t₀ t₁).queriesMade x =
      (if dotProduct a x = 0 then t₀.queriesMade x else t₁.queriesMade x) + 1 := rfl

@[simp] theorem leafCount_leaf (b : β) : (leaf b : ParityTree ι β).leafCount = 1 := rfl

@[simp] theorem leafCount_node (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β) :
    (node a t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl

/-- The number of queries made on any input is at most the tree depth. -/
theorem queriesMade_le_depth [Fintype ι] (T : ParityTree ι β) (x : ι → ZMod 2) :
    T.queriesMade x ≤ T.depth := by
  induction T with
  | leaf _ => simp
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [queriesMade_node, depth_node]
    split_ifs
    · exact Nat.add_le_add_right (ih₀.trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_right (ih₁.trans (le_max_right _ _)) 1

/-- Every parity decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (T : ParityTree ι β) : T.leafCount ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [leafCount_node, depth_node, pow_succ]
    have h₀ : t₀.leafCount ≤ 2 ^ max t₀.depth t₁.depth :=
      ih₀.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have h₁ : t₁.leafCount ≤ 2 ^ max t₀.depth t₁.depth :=
      ih₁.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    omega

/-- The length of `leafLabels` equals `leafCount`. -/
theorem length_leafLabels (T : ParityTree ι β) : T.leafLabels.length = T.leafCount := by
  induction T with
  | leaf _ => simp [leafLabels]
  | node a t₀ t₁ ih₀ ih₁ => simp [leafLabels, ih₀, ih₁]

/-- The output `T.eval x` always appears in `T.leafLabels`. -/
theorem eval_mem_leafLabels [Fintype ι] (T : ParityTree ι β) (x : ι → ZMod 2) :
    T.eval x ∈ T.leafLabels := by
  induction T with
  | leaf _ => simp [leafLabels]
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [eval_node, leafLabels, List.mem_append]
    split_ifs
    · exact Or.inl ih₀
    · exact Or.inr ih₁

/-- Post-processing preserves tree evaluation via composition. -/
@[simp] theorem eval_map [Fintype ι] (g : β → γ) (T : ParityTree ι β) (x : ι → ZMod 2) :
    (T.map g).eval x = g (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [map, eval_node]
    split_ifs <;> assumption

/-- Post-processing preserves depth. -/
@[simp] theorem depth_map (g : β → γ) (T : ParityTree ι β) : (T.map g).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ => simp [map, ih₀, ih₁]

/-- Post-processing preserves the number of queries made on every input. -/
@[simp] theorem queriesMade_map [Fintype ι] (g : β → γ) (T : ParityTree ι β) (x : ι → ZMod 2) :
    (T.map g).queriesMade x = T.queriesMade x := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [map, queriesMade_node]
    split_ifs <;> simp [ih₀, ih₁]

/-- Reindexing queries preserves depth. -/
@[simp] theorem depth_mapQueries (e : ι ≃ κ) (T : ParityTree ι β) :
    (T.mapQueries e).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ => simp [mapQueries, ih₀, ih₁]

/-- Reindexing queries corresponds to precomposing the input with `e`. -/
theorem eval_mapQueries [Fintype ι] [Fintype κ] (e : ι ≃ κ) (T : ParityTree ι β)
    (x : κ → ZMod 2) : (T.mapQueries e).eval x = T.eval (x ∘ e) := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    have hdot : dotProduct (a ∘ e.symm) x = dotProduct a (x ∘ e) := by
      simp only [dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun j => by simp)
    simp only [mapQueries, eval_node, hdot]
    split_ifs <;> assumption

/-- Reindexing queries preserves `queriesMade`. -/
theorem queriesMade_mapQueries [Fintype ι] [Fintype κ] (e : ι ≃ κ) (T : ParityTree ι β)
    (x : κ → ZMod 2) : (T.mapQueries e).queriesMade x = T.queriesMade (x ∘ e) := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    have hdot : dotProduct (a ∘ e.symm) x = dotProduct a (x ∘ e) := by
      simp only [dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun j => by simp)
    simp only [mapQueries, queriesMade_node, hdot]
    split_ifs <;> simp [ih₀, ih₁]

/-- Pruning a tree to depth `d` yields a tree of depth at most `d`. -/
theorem depth_pruneToDepth_le (b₀ : β) (d : ℕ) (T : ParityTree ι β) :
    (T.pruneToDepth b₀ d).depth ≤ d := by
  induction d generalizing T with
  | zero => cases T <;> simp [pruneToDepth]
  | succ d ih =>
    cases T with
    | leaf _ => simp [pruneToDepth]
    | node a t₀ t₁ =>
      simp only [pruneToDepth, depth_node]
      exact Nat.add_le_add_right (max_le (ih t₀) (ih t₁)) 1

/-- Pruning at depth `d` agrees with `T` on every input where `T` makes at most `d` queries. -/
theorem eval_pruneToDepth_of_le [Fintype ι] (b₀ : β) (d : ℕ) (T : ParityTree ι β)
    (x : ι → ZMod 2) (h : T.queriesMade x ≤ d) :
    (T.pruneToDepth b₀ d).eval x = T.eval x := by
  induction d generalizing T with
  | zero =>
    cases T with
    | leaf _ => rfl
    | node _ _ _ => simp at h
  | succ d ih =>
    cases T with
    | leaf _ => rfl
    | node a t₀ t₁ =>
      simp only [pruneToDepth, eval_node]
      simp only [queriesMade_node] at h
      split_ifs at h ⊢
      · exact ih t₀ (Nat.le_of_succ_le_succ h)
      · exact ih t₁ (Nat.le_of_succ_le_succ h)

/-- Build a complete coordinate-query parity decision tree computing `f` along a list of coordinates
`l`, evaluating `f` on the assignment that agrees with `x` on `l` and with `a` elsewhere. -/
@[expose] def queryCoords [DecidableEq ι] (f : (ι → ZMod 2) → β) :
    List ι → (ι → ZMod 2) → ParityTree ι β
  | [], a => leaf (f a)
  | i :: l, a =>
    node (Pi.single i 1)
      (queryCoords f l (Function.update a i 0))
      (queryCoords f l (Function.update a i 1))

/-- Depth of `queryCoords f l a` equals `l.length`. -/
theorem depth_queryCoords [DecidableEq ι] (f : (ι → ZMod 2) → β) (l : List ι) (a : ι → ZMod 2) :
    (queryCoords f l a).depth = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [queryCoords, ih]

/-- Evaluating `queryCoords f l a` on `x` evaluates `f` on the input equal to `x` on `l` and to `a`
off `l`. -/
theorem eval_queryCoords [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → β)
    (l : List ι) (a x : ι → ZMod 2) :
    (queryCoords f l a).eval x = f (fun j => if j ∈ l then x j else a j) := by
  induction l generalizing a with
  | nil => simp [queryCoords]
  | cons i l ih =>
    have hdot : dotProduct (Pi.single i (1 : ZMod 2)) x = x i := by
      simp [dotProduct, Pi.single_apply]
    simp only [queryCoords, eval_node, hdot]
    split_ifs with hx
    · rw [ih]
      congr 1; ext j
      by_cases hjl : j ∈ l
      · simp [hjl]
      · by_cases hji : j = i
        · subst hji; simp [hx]
        · simp [hjl, hji]
    · have hx1 : x i = 1 := (zmod2_eq_zero_or_one (x i)).resolve_left hx
      rw [ih]
      congr 1; ext j
      by_cases hjl : j ∈ l
      · simp [hjl]
      · by_cases hji : j = i
        · subst hji; simp [hx1]
        · simp [hjl, hji]

/-- Every function on `ι → ZMod 2` (`Fintype ι`) is computed by a parity tree of depth
`Fintype.card ι`. -/
theorem exists_computes_depth_le_card [Fintype ι] (f : (ι → ZMod 2) → β) :
    ∃ T : ParityTree ι β, T.Computes f ∧ T.depth ≤ Fintype.card ι := by
  classical
  refine ⟨queryCoords f (Finset.univ.toList) 0, fun x => ?_, ?_⟩
  · rw [eval_queryCoords]
    congr 1; ext j
    simp
  · rw [depth_queryCoords, Finset.length_toList, Finset.card_univ]

/-! ### Distributional Error and Average Query Cost of Deterministic Trees -/

/-- Distributional error `err_f(T, μ) = Pr_{x ~ μ}[T(x) ≠ f(x)]`. -/
noncomputable def errProb [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : ℝ :=
  (μ.toOuterMeasure {x | T.eval x ≠ f x}).toReal

/-- Average number of queries `q̄(T, μ) = E_{x ~ μ}[q(T, x)]`. -/
noncomputable def avgQueries [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) : ℝ :=
  letI : DecidableEq ι := Classical.decEq ι
  ∑ x : ι → ZMod 2, (μ x).toReal * (T.queriesMade x : ℝ)

theorem errProb_eq_sum [Fintype ι] [DecidableEq ι] [DecidableEq β] (T : ParityTree ι β)
    (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    T.errProb μ f = ∑ x : ι → ZMod 2, (μ x).toReal * if T.eval x = f x then 0 else 1 := by
  rw [errProb, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : T.eval x = f x <;> simp [h]

theorem avgQueries_eq_sum [Fintype ι] [DecidableEq ι] (T : ParityTree ι β)
    (μ : PMF (ι → ZMod 2)) :
    T.avgQueries μ = ∑ x : ι → ZMod 2, (μ x).toReal * (T.queriesMade x : ℝ) := by
  unfold avgQueries
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

theorem errProb_nonneg [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : 0 ≤ T.errProb μ f :=
  ENNReal.toReal_nonneg

theorem errProb_le_one [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : T.errProb μ f ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one μ _

theorem errProb_eq_zero_of_computes [Fintype ι] {T : ParityTree ι β} {f : (ι → ZMod 2) → β}
    (hT : T.Computes f) (μ : PMF (ι → ZMod 2)) : T.errProb μ f = 0 := by
  classical
  rw [errProb_eq_sum]
  exact Finset.sum_eq_zero fun x _ => by simp [hT x]

theorem avgQueries_nonneg [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ T.avgQueries μ := by
  classical
  rw [avgQueries_eq_sum]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

theorem avgQueries_le_depth [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    T.avgQueries μ ≤ (T.depth : ℝ) := by
  classical
  rw [avgQueries_eq_sum]
  calc
    ∑ x : ι → ZMod 2, (μ x).toReal * (T.queriesMade x : ℝ)
      ≤ ∑ x : ι → ZMod 2, (μ x).toReal * (T.depth : ℝ) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (T.queriesMade_le_depth x))
            ENNReal.toReal_nonneg
    _ = (∑ x : ι → ZMod 2, (μ x).toReal) * (T.depth : ℝ) := by rw [Finset.sum_mul]
    _ = (T.depth : ℝ) := by rw [PMF.sum_toReal, one_mul]

/-- Post-processing does not increase distributional error against the composed function. -/
theorem errProb_map_le [Fintype ι] (g : β → γ) (T : ParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : (T.map g).errProb μ (g ∘ f) ≤ T.errProb μ f := by
  classical
  rw [errProb_eq_sum, errProb_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [eval_map, Function.comp_apply]
  by_cases h : T.eval x = f x
  · simp [h]
  · split_ifs <;> linarith

/-- The affine hyperplane `{x | dotProduct a x = b}` in `ι → ZMod 2`. -/
def parityHyperplane [Fintype ι] (a : ι → ZMod 2) (b : ZMod 2) :
    AffineSubspace (ZMod 2) (ι → ZMod 2) where
  carrier := {x | dotProduct a x = b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    change dotProduct a (c • (p₁ - p₂) + p₃) = b
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [show dotProduct a p₁ = b from h₁, show dotProduct a p₂ = b from h₂,
        show dotProduct a p₃ = b from h₃]
    ring

@[simp] theorem mem_parityHyperplane [Fintype ι] (a : ι → ZMod 2) (b : ZMod 2)
    (x : ι → ZMod 2) : x ∈ parityHyperplane a b ↔ dotProduct a x = b := Iff.rfl

/-- Leaf-partition of `ι → ZMod 2` induced by a parity tree: the list of `(S, label)` pairs where
`S` is the affine subspace of inputs reaching the leaf. -/
@[expose] def leafSubspaces [Fintype ι] :
    ParityTree ι β → List (AffineSubspace (ZMod 2) (ι → ZMod 2) × β)
  | leaf b => [(⊤, b)]
  | node a t₀ t₁ =>
    (t₀.leafSubspaces.map fun (S, b) => (parityHyperplane a 0 ⊓ S, b)) ++
      (t₁.leafSubspaces.map fun (S, b) => (parityHyperplane a 1 ⊓ S, b))

theorem length_leafSubspaces [Fintype ι] (T : ParityTree ι β) :
    T.leafSubspaces.length = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ => simp [leafSubspaces, ih₀, ih₁]

/-- For every input `x`, the indicator sum over `leafSubspaces` picks out the unique leaf
reached by `x` and its label `T.eval x`. -/
theorem sum_leafSubspaces_indicator [Fintype ι] {M : Type*} [AddCommMonoid M]
    (T : ParityTree ι β) (x : ι → ZMod 2) (g : β → M) :
    (T.leafSubspaces.map fun (S, b) => by
      classical exact if x ∈ S then g b else 0).sum = g (T.eval x) := by
  classical
  induction T with
  | leaf b => simp [leafSubspaces]
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [leafSubspaces, List.map_append, List.sum_append, List.map_map, eval_node]
    rcases zmod2_eq_zero_or_one (dotProduct a x) with hx0 | hx1
    · have hne1 : ¬(dotProduct a x = 1) := by rw [hx0]; decide
      have h1 : (List.map ((fun p : AffineSubspace (ZMod 2) (ι → ZMod 2) × β =>
          if x ∈ p.1 then g p.2 else 0) ∘
          fun p => (parityHyperplane a 1 ⊓ p.1, p.2)) t₁.leafSubspaces).sum = 0 := by
        apply List.sum_eq_zero
        intro m hm
        obtain ⟨⟨S, b⟩, _, rfl⟩ := List.mem_map.mp hm
        simp [AffineSubspace.mem_inf_iff, hne1]
      rw [h1, add_zero, show (if dotProduct a x = 0 then t₀.eval x else t₁.eval x) = t₀.eval x
        by simp [hx0], ← ih₀]
      congr 1
      apply List.map_congr_left
      rintro ⟨S, b⟩ _
      simp [AffineSubspace.mem_inf_iff, hx0]
    · have hne0 : ¬(dotProduct a x = 0) := by rw [hx1]; decide
      have h0 : (List.map ((fun p : AffineSubspace (ZMod 2) (ι → ZMod 2) × β =>
          if x ∈ p.1 then g p.2 else 0) ∘
          fun p => (parityHyperplane a 0 ⊓ p.1, p.2)) t₀.leafSubspaces).sum = 0 := by
        apply List.sum_eq_zero
        intro m hm
        obtain ⟨⟨S, b⟩, _, rfl⟩ := List.mem_map.mp hm
        simp [AffineSubspace.mem_inf_iff, hne0]
      rw [h0, zero_add, show (if dotProduct a x = 0 then t₀.eval x else t₁.eval x) = t₁.eval x
        by simp [hne0], ← ih₁]
      congr 1
      apply List.map_congr_left
      rintro ⟨S, b⟩ _
      simp [AffineSubspace.mem_inf_iff, hx1]

end ParityTree

/-! ### Randomized Parity Decision Trees -/

/-- A randomized parity decision tree on `ι → ZMod 2` with outputs in `β`: a finitely supported
probability distribution over deterministic parity decision trees. -/
@[ext] structure RandParityTree (ι : Type*) (β : Type*) : Type _ where
  /-- Underlying probability distribution over deterministic parity trees. -/
  toPMF : PMF (ParityTree ι β)
  /-- Finiteness of the support, guaranteeing well-defined worst-case depth and expectations. -/
  finite_support : toPMF.support.Finite

namespace RandParityTree

variable {ι κ β γ : Type*}

/-- Deterministic parity tree viewed as a point-mass randomized parity tree. -/
noncomputable def pure (T : ParityTree ι β) : RandParityTree ι β where
  toPMF := PMF.pure T
  finite_support := by
    rw [PMF.support_pure]
    exact Set.finite_singleton T

/-- Finite-support pushforward of a `PMF` on a finite type into a randomized parity tree. -/
noncomputable def ofPMF {α : Type*} [Finite α] (p : PMF α) (g : α → ParityTree ι β) :
    RandParityTree ι β where
  toPMF := p.map g
  finite_support := by
    rw [PMF.support_map]
    exact (Set.toFinite _).image g

/-- Map a transformation over the sampled deterministic parity tree. -/
noncomputable def mapTree (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β) :
    RandParityTree κ γ where
  toPMF := cT.toPMF.map φ
  finite_support := by
    rw [PMF.support_map]
    exact cT.finite_support.image φ

/-- Post-process the outputs of a randomized parity tree. -/
noncomputable def mapOutput (g : β → γ) (cT : RandParityTree ι β) : RandParityTree ι γ :=
  cT.mapTree (ParityTree.map g)

/-- Monadic composition of randomized parity decision trees. -/
noncomputable def bind (cT : RandParityTree ι β)
    (g : ParityTree ι β → RandParityTree κ γ) : RandParityTree κ γ where
  toPMF := cT.toPMF.bind (fun T => (g T).toPMF)
  finite_support := by
    rw [PMF.support_bind]
    exact cT.finite_support.biUnion fun T _ => (g T).finite_support

@[simp] theorem toPMF_pure (T : ParityTree ι β) : (pure T).toPMF = PMF.pure T := by rfl

@[simp] theorem toPMF_ofPMF {α : Type*} [Finite α] (p : PMF α) (g : α → ParityTree ι β) :
    (ofPMF p g).toPMF = p.map g := by rfl

@[simp] theorem toPMF_mapTree (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β) :
    (cT.mapTree φ).toPMF = cT.toPMF.map φ := by rfl

@[simp] theorem toPMF_bind (cT : RandParityTree ι β) (g : ParityTree ι β → RandParityTree κ γ) :
    (cT.bind g).toPMF = cT.toPMF.bind (fun T => (g T).toPMF) := by rfl

/-- Support finset of a randomized parity decision tree. -/
noncomputable def supportFinset (cT : RandParityTree ι β) : Finset (ParityTree ι β) :=
  cT.finite_support.toFinset

@[simp] theorem mem_supportFinset (cT : RandParityTree ι β) (T : ParityTree ι β) :
    T ∈ cT.supportFinset ↔ T ∈ cT.toPMF.support :=
  Set.Finite.mem_toFinset cT.finite_support

theorem sum_supportFinset_toReal (cT : RandParityTree ι β) :
    ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal = 1 := by
  have hsum : ∑ T ∈ cT.supportFinset, cT.toPMF T = 1 := by
    refine (tsum_eq_sum (s := cT.supportFinset) (f := fun T => cT.toPMF T)
      fun T hT => ?_).symm.trans cT.toPMF.tsum_coe
    rw [mem_supportFinset, PMF.mem_support_iff, not_not] at hT
    exact hT
  have hne : ∀ T ∈ cT.supportFinset, cT.toPMF T ≠ ⊤ := fun T _ => PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Worst-case depth of a randomized parity decision tree over its support. -/
noncomputable def depth (cT : RandParityTree ι β) : ℕ :=
  cT.supportFinset.sup ParityTree.depth

theorem depth_le_iff {cT : RandParityTree ι β} {d : ℕ} :
    cT.depth ≤ d ↔ ∀ T ∈ cT.toPMF.support, T.depth ≤ d := by
  simp [depth, Finset.sup_le_iff]

theorem le_depth {cT : RandParityTree ι β} {T : ParityTree ι β} (hT : T ∈ cT.toPMF.support) :
    T.depth ≤ cT.depth :=
  Finset.le_sup (f := ParityTree.depth) ((mem_supportFinset cT T).mpr hT)

@[simp] theorem depth_pure (T : ParityTree ι β) : (pure T).depth = T.depth := by
  apply le_antisymm
  · rw [depth_le_iff]
    intro T' hT'
    rw [pure, PMF.mem_support_pure_iff] at hT'
    rw [hT']
  · exact le_depth (by simp [pure])

theorem depth_mapTree_le (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β)
    {d : ℕ} (hφ : ∀ T ∈ cT.toPMF.support, (φ T).depth ≤ d) :
    (cT.mapTree φ).depth ≤ d := by
  rw [depth_le_iff]
  intro T' hT'
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hT'
  exact hφ T hT

theorem depth_mapOutput_le (g : β → γ) (cT : RandParityTree ι β) :
    (cT.mapOutput g).depth ≤ cT.depth :=
  depth_mapTree_le _ _ fun T hT => by rw [ParityTree.depth_map]; exact le_depth hT

/-- Pointwise error probability `Pr_{T ~ cT}[T(x) ≠ f(x)]`. -/
noncomputable def pointwiseErr [Fintype ι] (cT : RandParityTree ι β)
    (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) : ℝ :=
  (cT.toPMF.toOuterMeasure {T | T.eval x ≠ f x}).toReal

theorem pointwiseErr_eq_sum [Fintype ι] [DecidableEq β] (cT : RandParityTree ι β)
    (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    cT.pointwiseErr f x =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * if T.eval x = f x then 0 else 1 := by
  rw [pointwiseErr, PMF.toOuterMeasure_eq_tsum_mul_indicator]
  have htsum :
      (∑' T, cT.toPMF T * Set.indicator {T | T.eval x ≠ f x} 1 T) =
        ∑ T ∈ cT.supportFinset, cT.toPMF T * Set.indicator {T | T.eval x ≠ f x} 1 T := by
    apply tsum_eq_sum
    intro T hT
    rw [mem_supportFinset, PMF.mem_support_iff, not_not] at hT
    simp [hT]
  rw [htsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.eval x = f x <;> simp [Set.indicator, h]
  · intro T _
    by_cases h : T.eval x ≠ f x <;> simp [Set.indicator, h, PMF.apply_ne_top]

theorem pointwiseErr_nonneg [Fintype ι] (cT : RandParityTree ι β)
    (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) : 0 ≤ cT.pointwiseErr f x :=
  ENNReal.toReal_nonneg

theorem pointwiseErr_le_one [Fintype ι] (cT : RandParityTree ι β)
    (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) : cT.pointwiseErr f x ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one _ _

/-- A randomized parity decision tree computes `f` with worst-case error at most `ε`. -/
def Computes [Fintype ι] (cT : RandParityTree ι β) (ε : ℝ) (f : (ι → ZMod 2) → β) : Prop :=
  ∀ x, cT.pointwiseErr f x ≤ ε

theorem computes_iff [Fintype ι] (cT : RandParityTree ι β) (ε : ℝ) (f : (ι → ZMod 2) → β) :
    cT.Computes ε f ↔ ∀ x, cT.pointwiseErr f x ≤ ε := by rfl

/-- Distributional error `err_f(cT, μ) = E_{T ~ cT}[err_f(T, μ)]`. -/
noncomputable def errProb [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : ℝ :=
  ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.errProb μ f

/-- Average query complexity `q̄(cT, μ) = E_{T ~ cT, x ~ μ}[q(T, x)]`. -/
noncomputable def avgQueries [Fintype ι] (cT : RandParityTree ι β)
    (μ : PMF (ι → ZMod 2)) : ℝ :=
  ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.avgQueries μ

theorem errProb_eq [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) :
    cT.errProb μ f = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.errProb μ f := by rfl

theorem avgQueries_eq [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    cT.avgQueries μ = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.avgQueries μ := by rfl

theorem errProb_pure [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : (pure T).errProb μ f = T.errProb μ f := by
  have hs : (pure T).supportFinset = {T} := by
    ext T'
    simp [pure]
  rw [errProb, hs]
  simp [pure]

theorem avgQueries_pure [Fintype ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    (pure T).avgQueries μ = T.avgQueries μ := by
  have hs : (pure T).supportFinset = {T} := by
    ext T'
    simp [pure]
  rw [avgQueries, hs]
  simp [pure]

theorem errProb_nonneg [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2))
    (f : (ι → ZMod 2) → β) : 0 ≤ cT.errProb μ f :=
  Finset.sum_nonneg fun T _ => mul_nonneg ENNReal.toReal_nonneg (T.errProb_nonneg μ f)

theorem avgQueries_nonneg [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ cT.avgQueries μ :=
  Finset.sum_nonneg fun T _ => mul_nonneg ENNReal.toReal_nonneg (T.avgQueries_nonneg μ)

theorem avgQueries_le_depth [Fintype ι] (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    cT.avgQueries μ ≤ (cT.depth : ℝ) := by
  calc
    cT.avgQueries μ
      ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (cT.depth : ℝ) := by
        refine Finset.sum_le_sum fun T hT => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (T.avgQueries_le_depth μ).trans
          (Nat.cast_le.mpr (le_depth ((mem_supportFinset cT T).mp hT)))
    _ = (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal) * (cT.depth : ℝ) := by rw [Finset.sum_mul]
    _ = (cT.depth : ℝ) := by rw [cT.sum_supportFinset_toReal, one_mul]

/-- Fubini's theorem for `errProb`: averaging `T.errProb μ f` over `T ~ cT` equals averaging
`cT.pointwiseErr f x` over `x ~ μ`. -/
theorem errProb_eq_expect_pointwiseErr [Fintype ι] [DecidableEq ι] (cT : RandParityTree ι β)
    (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    cT.errProb μ f = ∑ x : ι → ZMod 2, (μ x).toReal * cT.pointwiseErr f x := by
  classical
  simp only [errProb, ParityTree.errProb_eq_sum, pointwiseErr_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => ?_
  ring

/-- Linearity of `errProb` over `ofPMF`. -/
theorem errProb_ofPMF [Fintype ι] {α : Type*} [Fintype α] (p : PMF α)
    (g : α → ParityTree ι β) (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    (ofPMF p g).errProb μ f = ∑ a : α, (p a).toReal * (g a).errProb μ f := by
  classical
  rw [errProb_eq_expect_pointwiseErr]
  simp_rw [ParityTree.errProb_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm (p _).toReal, ← Finset.mul_sum]
  congr 1
  rw [pointwiseErr, ofPMF, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (g a).eval x = f x <;> simp [h]

private theorem sum_ofPMF_eq {α : Type*} [Fintype α] (p : PMF α) (g : α → ParityTree ι β)
    (F : ParityTree ι β → ℝ) :
    ∑ T ∈ (ofPMF p g).supportFinset, ((ofPMF p g).toPMF T).toReal * F T =
      ∑ a : α, (p a).toReal * F (g a) := by
  classical
  have hmap : ∀ T, ((ofPMF p g).toPMF T).toReal =
      ∑ a ∈ Finset.univ.filter (fun a => g a = T), (p a).toReal := by
    intro T
    rw [ofPMF, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : g a = T
    · subst h; simp
    · simp [h, Ne.symm h]
  have hstep :
      ∑ T ∈ (ofPMF p g).supportFinset, ((ofPMF p g).toPMF T).toReal * F T =
        ∑ T ∈ (ofPMF p g).supportFinset,
          ∑ a ∈ Finset.univ.filter (fun a => g a = T), (p a).toReal * F (g a) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hmap T, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hstep, ← Finset.sum_biUnion]
  · have hsub :
        (ofPMF p g).supportFinset.biUnion (fun T => Finset.univ.filter (fun a => g a = T)) ⊆
          Finset.univ := Finset.subset_univ _
    refine Finset.sum_subset hsub (f := fun a => (p a).toReal * F (g a)) fun a _ ha => ?_
    by_cases hp : p a = 0
    · simp [hp]
    · exfalso
      apply ha
      rw [Finset.mem_biUnion]
      refine ⟨g a, ?_, by simp⟩
      rw [mem_supportFinset, ofPMF, PMF.mem_support_map_iff]
      exact ⟨a, (PMF.mem_support_iff _ _).mpr hp, rfl⟩
  · intro T₁ _ T₂ _ hne
    exact Finset.disjoint_left.mpr fun a h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Linearity of `avgQueries` over `ofPMF`. -/
theorem avgQueries_ofPMF [Fintype ι] {α : Type*} [Fintype α] (p : PMF α)
    (g : α → ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    (ofPMF p g).avgQueries μ = ∑ a : α, (p a).toReal * (g a).avgQueries μ :=
  sum_ofPMF_eq p g (fun T => T.avgQueries μ)

private theorem sum_mapTree_eq (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β)
    (F : ParityTree κ γ → ℝ) :
    ∑ T' ∈ (cT.mapTree φ).supportFinset, ((cT.mapTree φ).toPMF T').toReal * F T' =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * F (φ T) := by
  classical
  have hmap : ∀ T', ((cT.mapTree φ).toPMF T').toReal =
      ∑ T ∈ cT.supportFinset.filter (fun T => φ T = T'), (cT.toPMF T).toReal := by
    intro T'
    rw [mapTree, PMF.map_apply, tsum_eq_sum (s := cT.supportFinset)]
    · rw [ENNReal.toReal_sum (fun T _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : φ T = T'
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro T hT
      rw [mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      split_ifs <;> simp [hT]
  have hstep :
      ∑ T' ∈ (cT.mapTree φ).supportFinset, ((cT.mapTree φ).toPMF T').toReal * F T' =
        ∑ T' ∈ (cT.mapTree φ).supportFinset,
          ∑ T ∈ cT.supportFinset.filter (fun T => φ T = T'), (cT.toPMF T).toReal * F (φ T) := by
    refine Finset.sum_congr rfl fun T' _ => ?_
    rw [hmap T', Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  rw [hstep, ← Finset.sum_biUnion]
  · congr 1
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hT, _⟩; exact hT
    · intro hT
      refine ⟨φ T, ?_, hT, rfl⟩
      rw [mem_supportFinset, mapTree, PMF.mem_support_map_iff]
      exact ⟨T, (mem_supportFinset cT T).mp hT, rfl⟩
  · intro T₁ _ T₂ _ hne
    exact Finset.disjoint_left.mpr fun T h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Linearity of `errProb` over `mapTree`. -/
theorem errProb_mapTree [Fintype κ]
    (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β)
    (μ : PMF (κ → ZMod 2)) (f : (κ → ZMod 2) → γ) :
    (cT.mapTree φ).errProb μ f =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (φ T).errProb μ f :=
  sum_mapTree_eq φ cT (fun T => T.errProb μ f)

/-- Linearity of `avgQueries` over `mapTree`. -/
theorem avgQueries_mapTree [Fintype κ]
    (φ : ParityTree ι β → ParityTree κ γ) (cT : RandParityTree ι β)
    (μ : PMF (κ → ZMod 2)) :
    (cT.mapTree φ).avgQueries μ =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (φ T).avgQueries μ :=
  sum_mapTree_eq φ cT (fun T => T.avgQueries μ)

private theorem sum_bind_eq (cT : RandParityTree ι β)
    (g : ParityTree ι β → RandParityTree κ γ) (F : ParityTree κ γ → ℝ) :
    ∑ T' ∈ (cT.bind g).supportFinset, ((cT.bind g).toPMF T').toReal * F T' =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
        ∑ T' ∈ (g T).supportFinset, ((g T).toPMF T').toReal * F T' := by
  classical
  have hbind : ∀ T', ((cT.bind g).toPMF T').toReal =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * ((g T).toPMF T').toReal := by
    intro T'
    rw [bind, PMF.bind_apply, tsum_eq_sum (s := cT.supportFinset)]
    · rw [ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun T _ => ENNReal.toReal_mul
    · intro T hT
      rw [mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      simp [hT]
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mul_sum]
  have hsub : (g T).supportFinset ⊆ (cT.bind g).supportFinset := by
    intro T' hT'
    rw [mem_supportFinset, bind, PMF.mem_support_bind_iff]
    exact ⟨T, (mem_supportFinset cT T).mp hT, (mem_supportFinset (g T) T').mp hT'⟩
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun T' _ => by ring
  · intro T' _ hnot
    rw [mem_supportFinset, PMF.mem_support_iff, not_not] at hnot
    simp [hnot]

/-- Linearity of `errProb` over `bind`. -/
theorem errProb_bind [Fintype κ] (cT : RandParityTree ι β)
    (g : ParityTree ι β → RandParityTree κ γ) (μ : PMF (κ → ZMod 2))
    (f : (κ → ZMod 2) → γ) :
    (cT.bind g).errProb μ f =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (g T).errProb μ f :=
  sum_bind_eq cT g (fun T => T.errProb μ f)

/-- Linearity of `avgQueries` over `bind`. -/
theorem avgQueries_bind [Fintype κ] (cT : RandParityTree ι β)
    (g : ParityTree ι β → RandParityTree κ γ) (μ : PMF (κ → ZMod 2)) :
    (cT.bind g).avgQueries μ =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (g T).avgQueries μ :=
  sum_bind_eq cT g (fun T => T.avgQueries μ)

/-- Post-processing preserves error bounds against the composed function. -/
theorem pointwiseErr_mapOutput_le [Fintype ι] (g : β → γ) (cT : RandParityTree ι β)
    (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    (cT.mapOutput g).pointwiseErr (g ∘ f) x ≤ cT.pointwiseErr f x := by
  rw [pointwiseErr, pointwiseErr, mapOutput, mapTree, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (cT.toPMF.toOuterMeasure.mono ?_)
  intro T hT hEq
  exact hT (by simp [ParityTree.eval_map, hEq])

/-- Averaging argument: if `cT` has distributional error at most `ε`, some deterministic tree in
its support has distributional error at most `ε`. -/
theorem exists_mem_support_errProb_le [Fintype ι] (cT : RandParityTree ι β)
    (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    ∃ T ∈ cT.toPMF.support, T.errProb μ f ≤ cT.errProb μ f := by
  by_contra h
  push Not at h
  have hne : cT.supportFinset.Nonempty := by
    obtain ⟨T, hT⟩ := cT.toPMF.support_nonempty
    exact ⟨T, (mem_supportFinset cT T).mpr hT⟩
  have hlt : ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * cT.errProb μ f <
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.errProb μ f := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro T hT
    have hmem := (mem_supportFinset cT T).mp hT
    have hpos : 0 < (cT.toPMF T).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)
    exact mul_lt_mul_of_pos_left (h T hmem) hpos
  rw [← Finset.sum_mul, cT.sum_supportFinset_toReal, one_mul] at hlt
  exact lt_irrefl _ hlt

end RandParityTree

/-! ### Complexity Measures, Product Distributions, Direct Sums, and Core Lemmas -/

section Complexity

variable {ι β : Type*} [Fintype ι]

/-- Deterministic parity decision tree complexity `D(f)`: minimum depth of a deterministic parity
decision tree computing `f`. -/
noncomputable def detComplexity (f : (ι → ZMod 2) → β) : ℕ :=
  sInf {d : ℕ | ∃ T : ParityTree ι β, T.Computes f ∧ T.depth ≤ d}

/-- Distributional `ε`-error parity decision tree complexity `D_ε(f, μ)`: minimum depth of a
deterministic parity decision tree with distributional error at most `ε` under `μ`. -/
noncomputable def distComplexity (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ T : ParityTree ι β, T.errProb μ f ≤ ε ∧ T.depth ≤ d}

/-- Average-case distributional parity decision tree complexity `D̄_ε(f, μ)`: infimum of average
query cost `q̄(cT, μ)` over randomized parity decision trees with `err_f(cT, μ) ≤ ε`. -/
noncomputable def avgDistComplexity (ε : ℝ) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) : ℝ :=
  sInf {c : ℝ | ∃ cT : RandParityTree ι β, cT.errProb μ f ≤ ε ∧ cT.avgQueries μ = c}

theorem distComplexity_eq (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    distComplexity ε f μ =
      sInf {d : ℕ | ∃ T : ParityTree ι β, T.errProb μ f ≤ ε ∧ T.depth ≤ d} := by rfl

theorem avgDistComplexity_eq (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    avgDistComplexity ε f μ =
      sInf {c : ℝ | ∃ cT : RandParityTree ι β, cT.errProb μ f ≤ ε ∧ cT.avgQueries μ = c} := by rfl

/-- Randomized `ε`-error parity decision tree complexity `R_ε(f)`: minimum worst-case depth of a
randomized parity decision tree computing `f` with pointwise error at most `ε`. -/
noncomputable def randComplexity (ε : ℝ) (f : (ι → ZMod 2) → β) : ℕ :=
  sInf {d : ℕ | ∃ cT : RandParityTree ι β, cT.Computes ε f ∧ cT.depth ≤ d}

/-- A probability distribution over `ι → ZMod 2` is a product distribution if its coordinates are
mutually independent. -/
@[expose] def IsProductDist (μ : PMF (ι → ZMod 2)) : Prop :=
  ∃ p : ι → PMF (ZMod 2), μ = PMF.pi p

/-- A distribution over `ι → ZMod 2` is `0`-biased if every coordinate equals `0` with probability
at least `1/2`. -/
@[expose] def IsZeroBiased (μ : PMF (ι → ZMod 2)) : Prop :=
  ∀ i : ι, (1 / 2 : ℝ) ≤ (μ.map (fun x => x i) 0).toReal

/-- A product distribution `μ` over `ι → ZMod 2` is
`λ`-bounded (`λ ∈ (0, 1]`) if `Pr_{x ~ μ}[x_i = 1] ∈ [λ/2, 1 - λ/2]` for every coordinate `i`. -/
@[expose] def IsLambdaBounded (lam : ℝ) (μ : PMF (ι → ZMod 2)) : Prop :=
  IsProductDist μ ∧ 0 < lam ∧ lam ≤ 1 ∧
    ∀ i : ι, lam / 2 ≤ (μ.map (fun x => x i) 1).toReal ∧
      (μ.map (fun x => x i) 1).toReal ≤ 1 - lam / 2

/-- Maximum `ε`-error distributional complexity over all product distributions, `D^×_ε(f)`. -/
noncomputable def prodDistComplexity (ε : ℝ) (f : (ι → ZMod 2) → β) : ℕ :=
  sSup {d : ℕ | ∃ μ : PMF (ι → ZMod 2), IsProductDist μ ∧ distComplexity ε f μ = d}

/-- The uniform distribution `U` over `ι → ZMod 2`. -/
noncomputable def uniformDist (ι : Type*) [Fintype ι] : PMF (ι → ZMod 2) :=
  letI : DecidableEq ι := Classical.decEq ι
  PMF.uniformOfFintype (ι → ZMod 2)

/-- Pointwise mass of the uniform distribution `uniformDist ι`. -/
theorem uniformDist_apply (ι : Type*) [Fintype ι] (x : ι → ZMod 2) :
    uniformDist ι x = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  classical
  rw [uniformDist, PMF.uniformOfFintype_apply]
  have hcard : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by simp [ZMod.card]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Real-valued pointwise mass of the uniform distribution `uniformDist ι`. -/
theorem uniformDist_apply_toReal (ι : Type*) [Fintype ι] (x : ι → ZMod 2) :
    (uniformDist ι x).toReal = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  rw [uniformDist_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]

/-- The uniform distribution over `ι → ZMod 2` is a product of uniform `ZMod 2` marginals. -/
theorem isProductDist_uniformDist (ι : Type*) [Fintype ι] :
    IsProductDist (uniformDist ι) := by
  classical
  refine ⟨fun _ => PMF.uniformOfFintype (ZMod 2), ?_⟩
  ext x
  rw [uniformDist, PMF.pi_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ZMod.card]
  have hcard : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
    simp [ZMod.card]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]

/-- The `k`-fold product distribution `μ^k` over `Fin k × ι → ZMod 2`. -/
noncomputable def prodPowDist (k : ℕ) (μ : PMF (ι → ZMod 2)) : PMF (Fin k × ι → ZMod 2) :=
  (PMF.pi (fun _ : Fin k => μ)).map (fun xs p => xs p.1 p.2)

/-- Pointwise mass of `prodPowDist k μ`. -/
theorem prodPowDist_apply (k : ℕ) (μ : PMF (ι → ZMod 2)) (x : Fin k × ι → ZMod 2) :
    prodPowDist k μ x = ∏ i : Fin k, μ (fun j => x (i, j)) := by
  classical
  rw [prodPowDist, PMF.map_apply, tsum_eq_single (fun i j => x (i, j))]
  · simp [PMF.pi_apply]
  · intro xs hxs
    have hne : x ≠ fun p : Fin k × ι => xs p.1 p.2 := by
      intro h
      apply hxs
      ext i j
      exact (congr_fun h (i, j)).symm
    simp [hne]

/-- Real-valued pointwise mass of `prodPowDist k μ`. -/
theorem prodPowDist_apply_toReal (k : ℕ) (μ : PMF (ι → ZMod 2)) (x : Fin k × ι → ZMod 2) :
    (prodPowDist k μ x).toReal = ∏ i : Fin k, (μ (fun j => x (i, j))).toReal := by
  rw [prodPowDist_apply, ENNReal.toReal_prod]

/-- If `μ` is a product distribution, then so is `prodPowDist k μ`. -/
theorem isProductDist_prodPowDist {k : ℕ} {μ : PMF (ι → ZMod 2)} (hμ : IsProductDist μ) :
    IsProductDist (prodPowDist k μ) := by
  classical
  obtain ⟨p, rfl⟩ := hμ
  refine ⟨fun q : Fin k × ι => p q.2, ?_⟩
  ext x
  rw [prodPowDist_apply, PMF.pi_apply, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.pi_apply]

/-- The `k`-fold direct sum function `f^k(x^1, …, x^k) = (f(x^1), …, f(x^k))`. -/
@[expose] def directSumFun (k : ℕ) (f : (ι → ZMod 2) → β) :
    (Fin k × ι → ZMod 2) → (Fin k → β) :=
  fun x i => f (fun j => x (i, j))

/-- The `k`-fold XOR function `f^{⊕ k}(x^1, …, x^k) = ⊕_{i ∈ Fin k} f(x^i)`. -/
@[expose] def xorFun (k : ℕ) (f : (ι → ZMod 2) → Bool) : (Fin k × ι → ZMod 2) → Bool :=
  fun x => (Finset.univ.filter fun i : Fin k => f (fun j => x (i, j)) = true).card % 2 = 1

/-- Bernoulli distribution on `ZMod 2` taking value `1` with probability `p` (`p ∈ [0, 1]`). -/
noncomputable def bernoulliZMod2 (p : ℝ≥0) (hp : p ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun b : ZMod 2 => if b = 1 then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
    exact_mod_cast tsub_add_cancel_of_le hp)

@[simp] theorem bernoulliZMod2_one (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliZMod2 p hp 1 = (p : ℝ≥0∞) := by
  simp [bernoulliZMod2]

@[simp] theorem bernoulliZMod2_zero (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliZMod2 p hp 0 = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  simp [bernoulliZMod2]

theorem bernoulliZMod2_one_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2 p hp 1).toReal = (p : ℝ) := by
  simp

theorem bernoulliZMod2_zero_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliZMod2 p hp 0).toReal = 1 - (p : ℝ) := by
  rw [bernoulliZMod2_zero, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

/-- Basic properties of `detComplexity`, `distComplexity`, `avgDistComplexity`, `randComplexity`. -/
theorem detComplexity_le_card (f : (ι → ZMod 2) → β) :
    detComplexity f ≤ Fintype.card ι := by
  obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
  exact Nat.sInf_le ⟨T, hT, hd⟩

theorem detComplexity_le_depth {f : (ι → ZMod 2) → β} {T : ParityTree ι β} (hT : T.Computes f) :
    detComplexity f ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

theorem exists_computes_depth_eq_detComplexity (f : (ι → ZMod 2) → β) :
    ∃ T : ParityTree ι β, T.Computes f ∧ T.depth = detComplexity f := by
  have hne : {d : ℕ | ∃ T : ParityTree ι β, T.Computes f ∧ T.depth ≤ d}.Nonempty := by
    obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
    exact ⟨Fintype.card ι, T, hT, hd⟩
  obtain ⟨T, hT, hd⟩ := Nat.sInf_mem hne
  exact ⟨T, hT, le_antisymm hd (detComplexity_le_depth hT)⟩

theorem distComplexity_le_depth {ε : ℝ} {f : (ι → ZMod 2) → β} {μ : PMF (ι → ZMod 2)}
    {T : ParityTree ι β} (hT : T.errProb μ f ≤ ε) :
    distComplexity ε f μ ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

theorem distComplexity_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) : distComplexity ε f μ ≤ Fintype.card ι := by
  obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
  exact (distComplexity_le_depth (by rw [T.errProb_eq_zero_of_computes hT μ]; exact hε)).trans hd

theorem exists_errProb_le_depth_eq_distComplexity {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    ∃ T : ParityTree ι β, T.errProb μ f ≤ ε ∧ T.depth = distComplexity ε f μ := by
  have hne : {d : ℕ | ∃ T : ParityTree ι β, T.errProb μ f ≤ ε ∧ T.depth ≤ d}.Nonempty := by
    obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
    exact ⟨Fintype.card ι, T, by rw [T.errProb_eq_zero_of_computes hT μ]; exact hε, hd⟩
  obtain ⟨T, hT, hd⟩ := Nat.sInf_mem hne
  exact ⟨T, hT, le_antisymm hd (distComplexity_le_depth hT)⟩

theorem distComplexity_antitone {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) (hε₁ : 0 ≤ ε₁) :
    distComplexity ε₂ f μ ≤ distComplexity ε₁ f μ := by
  obtain ⟨T, hT, hd⟩ := exists_errProb_le_depth_eq_distComplexity hε₁ f μ
  exact (distComplexity_le_depth (hT.trans hε)).trans hd.le

theorem randComplexity_le_depth {ε : ℝ} {f : (ι → ZMod 2) → β} {cT : RandParityTree ι β}
    (hcT : cT.Computes ε f) : randComplexity ε f ≤ cT.depth :=
  Nat.sInf_le ⟨cT, hcT, le_rfl⟩

theorem randComplexity_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) :
    randComplexity ε f ≤ Fintype.card ι := by
  obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
  refine (randComplexity_le_depth (cT := RandParityTree.pure T) fun x => ?_).trans
    (by simp [hd])
  classical
  rw [RandParityTree.pointwiseErr_eq_sum]
  have hs : (RandParityTree.pure T).supportFinset = {T} := by
    ext T'; simp [RandParityTree.pure]
  rw [hs]
  simp [RandParityTree.pure, hT x, hε]

theorem exists_computes_depth_eq_randComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) :
    ∃ cT : RandParityTree ι β, cT.Computes ε f ∧ cT.depth = randComplexity ε f := by
  have hne : {d : ℕ | ∃ cT : RandParityTree ι β, cT.Computes ε f ∧ cT.depth ≤ d}.Nonempty := by
    obtain ⟨T, hT, hd⟩ := ParityTree.exists_computes_depth_le_card f
    refine ⟨Fintype.card ι, RandParityTree.pure T, fun x => ?_, by simp [hd]⟩
    classical
    rw [RandParityTree.pointwiseErr_eq_sum]
    have hs : (RandParityTree.pure T).supportFinset = {T} := by
      ext T'; simp [RandParityTree.pure]
    rw [hs]
    simp [RandParityTree.pure, hT x, hε]
  obtain ⟨cT, hcT, hd⟩ := Nat.sInf_mem hne
  exact ⟨cT, hcT, le_antisymm hd (randComplexity_le_depth hcT)⟩

theorem avgDistComplexity_nonneg (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ avgDistComplexity ε f μ := by
  apply Real.sInf_nonneg
  rintro c ⟨cT, _, rfl⟩
  exact cT.avgQueries_nonneg μ

theorem avgDistComplexity_le_avgQueries {ε : ℝ} {f : (ι → ZMod 2) → β}
    {μ : PMF (ι → ZMod 2)} {cT : RandParityTree ι β} (hcT : cT.errProb μ f ≤ ε) :
    avgDistComplexity ε f μ ≤ cT.avgQueries μ := by
  apply csInf_le
  · exact ⟨0, by rintro c ⟨T', _, rfl⟩; exact T'.avgQueries_nonneg μ⟩
  · exact ⟨cT, hcT, rfl⟩

theorem avgDistComplexity_le_distComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) : avgDistComplexity ε f μ ≤ (distComplexity ε f μ : ℝ) := by
  obtain ⟨T, hT, hd⟩ := exists_errProb_le_depth_eq_distComplexity hε f μ
  calc
    avgDistComplexity ε f μ
      ≤ (RandParityTree.pure T).avgQueries μ :=
        avgDistComplexity_le_avgQueries (by rw [RandParityTree.errProb_pure]; exact hT)
    _ = T.avgQueries μ := RandParityTree.avgQueries_pure T μ
    _ ≤ (T.depth : ℝ) := T.avgQueries_le_depth μ
    _ = (distComplexity ε f μ : ℝ) := by rw [hd]

theorem le_avgDistComplexity_iff {ε : ℝ} (hε : 0 ≤ ε) {f : (ι → ZMod 2) → β}
    {μ : PMF (ι → ZMod 2)} {b : ℝ} :
    b ≤ avgDistComplexity ε f μ ↔
      ∀ cT : RandParityTree ι β, cT.errProb μ f ≤ ε → b ≤ cT.avgQueries μ := by
  have hne : {c : ℝ | ∃ cT : RandParityTree ι β,
      cT.errProb μ f ≤ ε ∧ cT.avgQueries μ = c}.Nonempty := by
    obtain ⟨T, hT, _⟩ := ParityTree.exists_computes_depth_le_card f
    exact ⟨T.avgQueries μ, RandParityTree.pure T,
      by rw [RandParityTree.errProb_pure, T.errProb_eq_zero_of_computes hT μ]; exact hε,
      RandParityTree.avgQueries_pure T μ⟩
  constructor
  · intro hb cT hcT
    exact hb.trans (avgDistComplexity_le_avgQueries hcT)
  · intro h
    exact le_csInf hne (by rintro c ⟨cT, hcT, rfl⟩; exact h cT hcT)

theorem distComplexity_le_prodDistComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hμ : IsProductDist μ) :
    distComplexity ε f μ ≤ prodDistComplexity ε f := by
  apply le_csSup
  · refine ⟨Fintype.card ι, ?_⟩
    rintro d ⟨ν, _, rfl⟩
    exact distComplexity_le_card hε f ν
  · exact ⟨μ, hμ, rfl⟩

theorem prodDistComplexity_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) :
    prodDistComplexity ε f ≤ Fintype.card ι := by
  apply csSup_le
  · exact ⟨distComplexity ε f (uniformDist ι), uniformDist ι, isProductDist_uniformDist ι, rfl⟩
  · rintro d ⟨ν, _, rfl⟩
    exact distComplexity_le_card hε f ν

theorem exists_prodDist_eq_prodDistComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) :
    ∃ μ : PMF (ι → ZMod 2), IsProductDist μ ∧ distComplexity ε f μ = prodDistComplexity ε f := by
  have hne : {d : ℕ | ∃ μ : PMF (ι → ZMod 2), IsProductDist μ ∧
      distComplexity ε f μ = d}.Nonempty :=
    ⟨distComplexity ε f (uniformDist ι), uniformDist ι, isProductDist_uniformDist ι, rfl⟩
  have hbdd : BddAbove {d : ℕ | ∃ μ : PMF (ι → ZMod 2), IsProductDist μ ∧
      distComplexity ε f μ = d} := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro d ⟨ν, _, rfl⟩
    exact distComplexity_le_card hε f ν
  exact Nat.sSup_mem hne hbdd

/-- **Yao's minimax lower bound**: For any function `f` and input distribution `μ`,
`D_ε(f, μ) ≤ R_ε(f)`. -/
theorem yao_minimax {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    distComplexity ε f μ ≤ randComplexity ε f := by
  classical
  obtain ⟨cT, hcT, hd⟩ := exists_computes_depth_eq_randComplexity hε f
  have herr : cT.errProb μ f ≤ ε := by
    rw [cT.errProb_eq_expect_pointwiseErr]
    calc
      ∑ x : ι → ZMod 2, (μ x).toReal * cT.pointwiseErr f x
        ≤ ∑ x : ι → ZMod 2, (μ x).toReal * ε :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcT x) ENNReal.toReal_nonneg
      _ = (∑ x : ι → ZMod 2, (μ x).toReal) * ε := by rw [Finset.sum_mul]
      _ = ε := by rw [PMF.sum_toReal, one_mul]
  obtain ⟨T, hT, hTerr⟩ := cT.exists_mem_support_errProb_le μ f
  calc
    distComplexity ε f μ ≤ T.depth := distComplexity_le_depth (hTerr.trans herr)
    _ ≤ cT.depth := RandParityTree.le_depth hT
    _ = randComplexity ε f := hd

/-- **Markov tree pruning**: For any `f`, input distribution `μ`, `ε ≥ 0`, and `δ > 0`,
`D_{ε + δ}(f, μ) ≤ D̄_ε(f, μ) / δ`. -/
theorem pruning_parity_trees [Nonempty β] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    (distComplexity (ε + δ) f μ : ℝ) ≤ avgDistComplexity ε f μ / δ := by
  classical
  have b₀ : β := Classical.arbitrary β
  rw [le_div_iff₀ hδ, mul_comm, le_avgDistComplexity_iff hε]
  intro cT hcT
  by_cases hq0 : cT.avgQueries μ = 0
  · have hall : ∀ T ∈ cT.supportFinset, ∀ x, (μ x).toReal * (T.queriesMade x : ℝ) = 0 := by
      have hT0 : ∀ T ∈ cT.supportFinset, (cT.toPMF T).toReal * T.avgQueries μ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
          mul_nonneg ENNReal.toReal_nonneg (T.avgQueries_nonneg μ)).mp hq0
      intro T hT
      have hpos : 0 < (cT.toPMF T).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((cT.mem_supportFinset T).mp hT))
          (PMF.apply_ne_top _ _)
      have havg0 : T.avgQueries μ = 0 := (mul_eq_zero.mp (hT0 T hT)).resolve_left hpos.ne'
      rw [ParityTree.avgQueries_eq_sum] at havg0
      exact fun x => (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)).mp havg0 x (Finset.mem_univ x)
    set cT' := cT.mapTree (ParityTree.pruneToDepth b₀ 0)
    have herr' : cT'.errProb μ f ≤ ε := by
      rw [RandParityTree.errProb_mapTree]
      refine le_trans (Finset.sum_le_sum fun T hT => ?_) hcT
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hμx : (μ x).toReal = 0
      · simp [hμx]
      · have hqx : T.queriesMade x = 0 := by
          have := (mul_eq_zero.mp (hall T hT x)).resolve_left hμx
          exact Nat.cast_eq_zero.mp this
        rw [T.eval_pruneToDepth_of_le b₀ 0 x (by omega)]
    obtain ⟨T', hT', hT'err⟩ := cT'.exists_mem_support_errProb_le μ f
    have hd0 : distComplexity (ε + δ) f μ = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        distComplexity (ε + δ) f μ ≤ T'.depth :=
          distComplexity_le_depth (hT'err.trans (herr'.trans (le_add_of_nonneg_right hδ.le)))
        _ ≤ cT'.depth := RandParityTree.le_depth hT'
        _ ≤ 0 := RandParityTree.depth_mapTree_le _ _ fun T _ => T.depth_pruneToDepth_le b₀ 0
    rw [hd0, hq0]; simp
  · set d : ℕ := ⌊cT.avgQueries μ / δ⌋₊
    set cT' := cT.mapTree (ParityTree.pruneToDepth b₀ d)
    have hmarkov :
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ x : ι → ZMod 2, (μ x).toReal * (if d < T.queriesMade x then (1 : ℝ) else 0) ≤ δ := by
      have hdlt : cT.avgQueries μ / δ < (d + 1 : ℝ) := Nat.lt_floor_add_one _
      have hstep :
          (d + 1 : ℝ) * ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            ∑ x : ι → ZMod 2, (μ x).toReal * (if d < T.queriesMade x then (1 : ℝ) else 0) ≤
            cT.avgQueries μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun T _ => ?_
        rw [← mul_assoc, mul_comm (d + 1 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc, mul_comm (d + 1 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hgt
        · rw [mul_one]
          exact_mod_cast hgt
        · rw [mul_zero]
          exact Nat.cast_nonneg _
      have hd1pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have hmul : cT.avgQueries μ < (d + 1 : ℝ) * δ := (div_lt_iff₀ hδ).mp hdlt
      nlinarith
    have herr' : cT'.errProb μ f ≤ ε + δ := by
      rw [RandParityTree.errProb_mapTree]
      have hle :
          ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * (T.pruneToDepth b₀ d).errProb μ f ≤
            cT.errProb μ f +
              ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
                ∑ x : ι → ZMod 2, (μ x).toReal * (if d < T.queriesMade x then (1 : ℝ) else 0) := by
        rw [RandParityTree.errProb, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun T _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hle' : T.queriesMade x ≤ d
        · rw [T.eval_pruneToDepth_of_le b₀ d x hle']
          simp [not_lt.mpr hle']
        · have hlt' : d < T.queriesMade x := lt_of_not_ge hle'
          simp only [hlt', ↓reduceIte]
          split_ifs <;> linarith
      linarith
    obtain ⟨T', hT', hT'err⟩ := cT'.exists_mem_support_errProb_le μ f
    have hdist : distComplexity (ε + δ) f μ ≤ d := by
      calc
        distComplexity (ε + δ) f μ ≤ T'.depth := distComplexity_le_depth (hT'err.trans herr')
        _ ≤ cT'.depth := RandParityTree.le_depth hT'
        _ ≤ d := RandParityTree.depth_mapTree_le _ _ fun T _ => T.depth_pruneToDepth_le b₀ d
    have hdle : (d : ℝ) ≤ cT.avgQueries μ / δ :=
      Nat.floor_le (div_nonneg (cT.avgQueries_nonneg μ) hδ.le)
    have hcast : (distComplexity (ε + δ) f μ : ℝ) ≤ cT.avgQueries μ / δ :=
      (Nat.cast_le.mpr hdist).trans hdle
    have hmul' := (le_div_iff₀ hδ).mp hcast
    linarith

end Complexity

/-! ### Pure Constraints and Pure-Rank Sum Bound -/

section PureConstraints

variable {ι : Type*}

/-- The subspace `W_i` of parity vectors in `(Fin k × ι) → ZMod 2` supported only on copy `i`. -/
@[expose] def pureCoordSubspace (k : ℕ) (ι : Type*) (i : Fin k) :
    Submodule (ZMod 2) (Fin k × ι → ZMod 2) where
  carrier := {w | ∀ p : Fin k × ι, p.1 ≠ i → w p = 0}
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha p hp := by simp [ha p hp]

/-- Number of pure parity constraints `pure_i(C) = dim(C ∩ W_i)` for copy `i`. -/
@[expose] noncomputable def pureRank {k : ℕ} (C : Submodule (ZMod 2) (Fin k × ι → ZMod 2))
    (i : Fin k) : ℕ :=
  Module.finrank (ZMod 2) ↥(C ⊓ pureCoordSubspace k ι i)

/-- The family of pure subspaces `W_i` is independent (`iSupIndep`). -/
theorem iSupIndep_pureCoordSubspace (k : ℕ) (ι : Type*) :
    iSupIndep (pureCoordSubspace k ι) := by
  intro i
  rw [Submodule.disjoint_def]
  intro w hwi hwne
  ext ⟨j, a⟩
  by_cases hji : j = i
  · subst hji
    have hle : (⨆ m ≠ j, pureCoordSubspace k ι m) ≤
        { carrier := {v | ∀ a, v (j, a) = 0}
          add_mem' := fun ha hb a => by simp [ha a, hb a]
          zero_mem' := fun _ => rfl
          smul_mem' := fun c _ ha a => by simp [ha a] } := by
      refine iSup₂_le fun m hm v hv a => hv (j, a) (Ne.symm hm)
    exact hle hwne a
  · exact hwi (j, a) hji

private theorem finrank_biSup_eq_sum_of_iSupIndep {α : Type*}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {p : α → Submodule (ZMod 2) V} (hp : iSupIndep p) (s : Finset α) :
    Module.finrank (ZMod 2) ↥(⨆ i ∈ s, p i) = ∑ i ∈ s, Module.finrank (ZMod 2) ↥(p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (p a) (⨆ i ∈ s, p i) := by
      have hle : (⨆ i ∈ s, p i) ≤ ⨆ i ≠ a, p i :=
        iSup₂_le fun i hi => le_iSup₂_of_le i (fun h => ha (h ▸ hi)) le_rfl
      exact (hp a).mono_right hle
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    omega

/-- **Pure-rank sum bound**: For any constraint subspace `C` over `k` copies,
`∑ i, pure_i(C) ≤ dim(C)`. -/
theorem sum_pureRank_le_finrank [Finite ι] {k : ℕ}
    (C : Submodule (ZMod 2) (Fin k × ι → ZMod 2)) :
    ∑ i : Fin k, pureRank C i ≤ Module.finrank (ZMod 2) C := by
  have hind : iSupIndep (fun i : Fin k => C ⊓ pureCoordSubspace k ι i) :=
    (iSupIndep_pureCoordSubspace k ι).mono (fun _ => inf_le_right)
  have hsum : Module.finrank (ZMod 2) ↥(⨆ i ∈ (Finset.univ : Finset (Fin k)),
      C ⊓ pureCoordSubspace k ι i) = ∑ i : Fin k, pureRank C i :=
    finrank_biSup_eq_sum_of_iSupIndep hind Finset.univ
  have hle : (⨆ i ∈ (Finset.univ : Finset (Fin k)), C ⊓ pureCoordSubspace k ι i) ≤ C :=
    iSup₂_le fun _ _ => inf_le_left
  calc
    ∑ i : Fin k, pureRank C i
      = Module.finrank (ZMod 2) ↥(⨆ i ∈ (Finset.univ : Finset (Fin k)),
          C ⊓ pureCoordSubspace k ι i) := hsum.symm
    _ ≤ Module.finrank (ZMod 2) C := Submodule.finrank_mono hle

/-- Corollary: for any finset of `d` constraints spanning `C`, `∑ i, pure_i(C) ≤ d`. -/
theorem sum_pureRank_span_le_card [Finite ι] {k : ℕ} (S : Finset (Fin k × ι → ZMod 2)) :
    ∑ i : Fin k, pureRank (Submodule.span (ZMod 2) (S : Set (Fin k × ι → ZMod 2))) i ≤ S.card := by
  calc
    ∑ i : Fin k, pureRank (Submodule.span (ZMod 2) (S : Set (Fin k × ι → ZMod 2))) i
      ≤ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (S : Set (Fin k × ι → ZMod 2))) :=
        sum_pureRank_le_finrank _
    _ ≤ S.card := by
        simpa using finrank_span_le_card (R := ZMod 2) (S : Set (Fin k × ι → ZMod 2))

end PureConstraints

end CslibFrontier.Computability.ParityDecisionTree
