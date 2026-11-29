module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partial Boolean Functions, Relation-Function Composition, and Product Distributions

Foundational definitions for randomized and distributional query complexity of relations and
partial Boolean functions: deterministic, randomized, and distributional query complexity,
Yao minimax for relations, subcubes and codimension, relation-function composition `f ∘ g^n`,
distribution pairs and families consistent with a partial Boolean function, and product input
distributions.
-/

public section

open scoped NNReal ENNReal BigOperators
open Cslib Convexity Probability

namespace CslibFrontier.Computability.QueryComplexity.MaxConflict

/-! ### Partial Boolean functions and relations -/

/-- A partial Boolean function `g : {0,1}^m → {0,1,*}`, encoded as `(Fin m → Bool) → Option Bool`
where `some false` is `0`, `some true` is `1`, and `none` is `*` (outside the promise). -/
abbrev PartialBoolFun (m : ℕ) : Type :=
  (Fin m → Bool) → Option Bool

/-- The preimage `g⁻¹(b)` of `b ∈ {false, true}` under a partial Boolean function `g`. -/
@[expose] def preimage {m : ℕ} (g : PartialBoolFun m) (b : Bool) : Set (Fin m → Bool) :=
  {x | g x = some b}

/-- The set of valid inputs `g⁻¹(0) ∪ g⁻¹(1)` of a partial Boolean function `g`. -/
@[expose] def validInputs {m : ℕ} (g : PartialBoolFun m) : Set (Fin m → Bool) :=
  {x | (g x).isSome}

/-- The relation `g ⊆ {0,1}^m × {0,1}` associated with a partial Boolean function `g`:
valid inputs accept only their unique value `g(x)`, while invalid (`none`) inputs accept both
`false` and `true`. -/
@[expose] def PartialBoolFun.toRel {m : ℕ} (g : PartialBoolFun m) (x : Fin m → Bool)
    (b : Bool) : Prop :=
  match g x with
  | some b₀ => b = b₀
  | none => True

theorem PartialBoolFun.toRel_total {m : ℕ} (g : PartialBoolFun m) :
    ∀ x, ∃ b, g.toRel x b := by
  intro x
  cases h : g x with
  | none => exact ⟨false, by simp [PartialBoolFun.toRel, h]⟩
  | some b₀ => exact ⟨b₀, by simp [PartialBoolFun.toRel, h]⟩

/-- A deterministic decision tree `T` computes a relation `h ⊆ {0,1}^k × S` when
`(x, T.eval x) ∈ h` for all `x`. -/
@[expose] def TreeComputesRel {ι S : Type*} (T : DecisionTree ι S)
    (h : (ι → Bool) → S → Prop) : Prop :=
  ∀ x, h x (T.eval x)

/-- A deterministic decision tree `T` computes a partial Boolean function `g` when it computes
its relation `g.toRel`. -/
@[expose] def TreeComputesPartial {m : ℕ} (T : DecisionTree (Fin m) Bool)
    (g : PartialBoolFun m) : Prop :=
  TreeComputesRel T g.toRel

theorem treeComputesPartial_iff {m : ℕ} {T : DecisionTree (Fin m) Bool}
    {g : PartialBoolFun m} :
    TreeComputesPartial T g ↔ ∀ x b, g x = some b → T.eval x = b := by
  constructor
  · intro h x b hgx
    have hx := h x
    simpa [PartialBoolFun.toRel, hgx] using hx
  · intro h x
    cases hgx : g x with
    | none => simp [PartialBoolFun.toRel, hgx]
    | some b => simpa [PartialBoolFun.toRel, hgx] using h x b hgx

theorem exists_treeComputesRel {ι S : Type*} [Fintype ι]
    {h : (ι → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    ∃ T : DecisionTree ι S, TreeComputesRel T h ∧ T.depth ≤ Fintype.card ι := by
  classical
  choose f hf using htot
  obtain ⟨T, hT, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact ⟨T, fun x => hT x ▸ hf x, hd.le.trans (DecisionTree.complexity_le_card f)⟩

/-! ### Query complexity of relations and Yao's minimax principle -/

/-- Definition: the minimum depth over all deterministic
decision trees computing a relation `h ⊆ {0,1}^k × S`. -/
@[expose] noncomputable def detQueryComplexity {k : ℕ} {S : Type*}
    (h : (Fin k → Bool) → S → Prop) : ℕ :=
  sInf {d | ∃ T : DecisionTree (Fin k) S, TreeComputesRel T h ∧ T.depth ≤ d}

/-- Definition: the minimum worst-case depth of
a randomized decision tree (finitely supported distribution over deterministic trees) that errs
with probability at most `ε` on every input `x ∈ {0,1}^k`. -/
@[expose] noncomputable def randQueryComplexity {k : ℕ} {S : Type*} (ε : ℝ≥0)
    (h : (Fin k → Bool) → S → Prop) : ℕ :=
  (DecisionTree.randomizedCost (Fin k) S).simplexComplexity ε h

/-- Definition: the minimum depth of a deterministic
decision tree whose error probability under `μ` is at most `ε`. -/
@[expose] noncomputable def distQueryComplexity {k : ℕ} {S : Type*} (ε : ℝ≥0)
    (μ : StdSimplex ℝ (Fin k → Bool)) (h : (Fin k → Bool) → S → Prop) : ℕ :=
  (DecisionTree.randomizedCost (Fin k) S).simplexDistributionalComplexity ε μ h

/-- The distributional error of a deterministic decision tree `T` for relation `h` under `μ`. -/
@[expose] noncomputable def relDistError {ι S : Type*} (T : DecisionTree ι S)
    (μ : StdSimplex ℝ (ι → Bool)) (h : (ι → Bool) → S → Prop) : ℝ :=
  μ.errorProb fun x => h x (T.eval x)

/-- The worst-case error probability of a randomized decision tree `R` for relation `h` at `x`. -/
@[expose] noncomputable def relRandError {ι S : Type*} (R : RandomizedDecisionTree ι S)
    (h : (ι → Bool) → S → Prop) (x : ι → Bool) : ℝ :=
  StdSimplex.errorProb (fun T : DecisionTree ι S => h x (T.eval x)) R

theorem randQueryComplexity_le_depth {k : ℕ} {S : Type*} {ε : ℝ≥0}
    {h : (Fin k → Bool) → S → Prop} {R : RandomizedDecisionTree (Fin k) S}
    (hR : ∀ x, relRandError R h x ≤ ε) :
    randQueryComplexity ε h ≤ R.depth :=
  RandomizedCost.simplexComplexity_le_maxCost hR

theorem distQueryComplexity_le_depth {k : ℕ} {S : Type*} {ε : ℝ≥0}
    {μ : StdSimplex ℝ (Fin k → Bool)} {h : (Fin k → Bool) → S → Prop}
    {T : DecisionTree (Fin k) S} (hT : relDistError T μ h ≤ ε) :
    distQueryComplexity ε μ h ≤ T.depth :=
  RandomizedCost.simplexDistributionalComplexity_le_cost hT

theorem exists_distTree_eq_distQueryComplexity {k : ℕ} {S : Type*} {ε : ℝ≥0}
    (μ : StdSimplex ℝ (Fin k → Bool)) {h : (Fin k → Bool) → S → Prop}
    (htot : ∀ x, ∃ s, h x s) :
    ∃ T : DecisionTree (Fin k) S,
      relDistError T μ h ≤ ε ∧ T.depth = distQueryComplexity ε μ h := by
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.exists_simplexDistributionalComplexity_eq
    (C := DecisionTree.randomizedCost (Fin k) S) (ε := ε) μ ⟨T₀, hT₀⟩

theorem distQueryComplexity_le_randQueryComplexity {k : ℕ} {S : Type*} (ε : ℝ≥0)
    (μ : StdSimplex ℝ (Fin k → Bool)) {h : (Fin k → Bool) → S → Prop}
    (htot : ∀ x, ∃ s, h x s) :
    distQueryComplexity ε μ h ≤ randQueryComplexity ε h := by
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity
    (C := DecisionTree.randomizedCost (Fin k) S) (ε := ε) μ ⟨T₀, hT₀⟩

/-- Minimax principle: for every total relation `h ⊆ {0,1}^k × S`,
`R_ε(h) = ⨆ μ, D_ε^μ(h)`. -/
theorem minimax_principle_iSup {k : ℕ} {S : Type*} (ε : ℝ≥0)
    {h : (Fin k → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    randQueryComplexity ε h =
      ⨆ μ : StdSimplex ℝ (Fin k → Bool), distQueryComplexity ε μ h := by
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.simplexComplexity_eq_iSup_simplexDistributionalComplexity
    (C := DecisionTree.randomizedCost (Fin k) S) (ε := ε) ⟨T₀, hT₀⟩

/-- Minimax principle: there exists a hardest input distribution `μ`
with `D_ε^μ(h) = R_ε(h)`. -/
theorem minimax_principle {k : ℕ} {S : Type*} (ε : ℝ≥0)
    {h : (Fin k → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    ∃ μ : StdSimplex ℝ (Fin k → Bool),
      distQueryComplexity ε μ h = randQueryComplexity ε h := by
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.exists_simplexDistributionalComplexity_eq_simplexComplexity
    (C := DecisionTree.randomizedCost (Fin k) S) (ε := ε) ⟨T₀, hT₀⟩

theorem randQueryComplexity_le_iff_forall_dist {k : ℕ} {S : Type*} {ε : ℝ≥0} {d : ℕ}
    {h : (Fin k → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    randQueryComplexity ε h ≤ d ↔
      ∀ μ : StdSimplex ℝ (Fin k → Bool), distQueryComplexity ε μ h ≤ d := by
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le
    (C := DecisionTree.randomizedCost (Fin k) S) (ε := ε) ⟨T₀, hT₀⟩

theorem randQueryComplexity_le_card {k : ℕ} {S : Type*} (ε : ℝ≥0)
    {h : (Fin k → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    randQueryComplexity ε h ≤ k := by
  obtain ⟨T, hT, hd⟩ := exists_treeComputesRel htot
  have hle : randQueryComplexity ε h ≤
      RandomizedDecisionTree.depth (StdSimplex.single T : RandomizedDecisionTree _ _) :=
    randQueryComplexity_le_depth fun x => by
      simp [relRandError, hT x]
  simpa using hle.trans (by simpa using hd)

/-- Generalized relational query complexity on an arbitrary finite coordinate index type `ι`. -/
@[expose] noncomputable def randQueryComplexityOn {ι S : Type*} (ε : ℝ≥0)
    (h : (ι → Bool) → S → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι S).simplexComplexity ε h

/-- Generalized distributional query complexity on an arbitrary finite coordinate index type `ι`. -/
@[expose] noncomputable def distQueryComplexityOn {ι S : Type*} (ε : ℝ≥0)
    (μ : StdSimplex ℝ (ι → Bool)) (h : (ι → Bool) → S → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι S).simplexDistributionalComplexity ε μ h

theorem distQueryComplexityOn_le_randQueryComplexityOn {ι S : Type*} [Finite ι]
    (ε : ℝ≥0) (μ : StdSimplex ℝ (ι → Bool)) {h : (ι → Bool) → S → Prop}
    (htot : ∀ x, ∃ s, h x s) :
    distQueryComplexityOn ε μ h ≤ randQueryComplexityOn ε h := by
  have := Fintype.ofFinite ι
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity
    (C := DecisionTree.randomizedCost ι S) (ε := ε) μ ⟨T₀, hT₀⟩

theorem exists_distTreeOn_eq {ι S : Type*} [Finite ι] (ε : ℝ≥0)
    (μ : StdSimplex ℝ (ι → Bool)) {h : (ι → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    ∃ T : DecisionTree ι S,
      relDistError T μ h ≤ ε ∧ T.depth = distQueryComplexityOn ε μ h := by
  have := Fintype.ofFinite ι
  obtain ⟨T₀, hT₀, -⟩ := exists_treeComputesRel htot
  exact RandomizedCost.exists_simplexDistributionalComplexity_eq
    (C := DecisionTree.randomizedCost ι S) (ε := ε) μ ⟨T₀, hT₀⟩

theorem randQueryComplexityOn_le_depth {ι S : Type*} {ε : ℝ≥0}
    {h : (ι → Bool) → S → Prop} {R : RandomizedDecisionTree ι S}
    (hR : ∀ x, relRandError R h x ≤ ε) :
    randQueryComplexityOn ε h ≤ R.depth :=
  RandomizedCost.simplexComplexity_le_maxCost hR

theorem randQueryComplexityOn_le_card {ι S : Type*} [Fintype ι] (ε : ℝ≥0)
    {h : (ι → Bool) → S → Prop} (htot : ∀ x, ∃ s, h x s) :
    randQueryComplexityOn ε h ≤ Fintype.card ι := by
  obtain ⟨T, hT, hd⟩ := exists_treeComputesRel htot
  have hle : randQueryComplexityOn ε h ≤
      RandomizedDecisionTree.depth (StdSimplex.single T : RandomizedDecisionTree _ _) :=
    randQueryComplexityOn_le_depth fun x => by
      simp [relRandError, hT x]
  simpa using hle.trans (by simpa using hd)

/-- Equivalence invariance: reindexing coordinates along `e : ι ≃ κ` preserves randomized query
complexity. -/
theorem randQueryComplexityOn_equiv {ι κ S : Type*} (e : ι ≃ κ) (ε : ℝ≥0)
    (h : (κ → Bool) → S → Prop) :
    randQueryComplexityOn ε (fun x s => h (x ∘ e.symm) s) = randQueryComplexityOn ε h := by
  unfold randQueryComplexityOn RandomizedCost.simplexComplexity
  congr 1
  ext d
  constructor
  · rintro ⟨μ, hμ, hd⟩
    refine ⟨μ.map (DecisionTree.mapQueries e), fun y => ?_, ?_⟩
    · have hle := StdSimplex.errorProb_map_le
        (fun T : DecisionTree ι S => h ((y ∘ e) ∘ e.symm) (T.eval (y ∘ e)))
        (fun T : DecisionTree κ S => h y (T.eval y))
        (DecisionTree.mapQueries e) μ fun T hT => by
          simpa [DecisionTree.eval_mapQueries, Function.comp_assoc] using hT
      exact hle.trans (hμ (y ∘ e))
    · refine StdSimplex.maxCost_le_iff.mpr fun T hT => ?_
      obtain ⟨U, hU, rfl⟩ := StdSimplex.exists_of_mem_support_map hT
      simpa [DecisionTree.randomizedCost, DecisionTree.depth_mapQueries] using
        (StdSimplex.le_maxCost hU).trans hd
  · rintro ⟨μ, hμ, hd⟩
    refine ⟨μ.map (DecisionTree.mapQueries e.symm), fun x => ?_, ?_⟩
    · have hle := StdSimplex.errorProb_map_le
        (fun T : DecisionTree κ S => h (x ∘ e.symm) (T.eval (x ∘ e.symm)))
        (fun T : DecisionTree ι S => h (x ∘ e.symm) (T.eval x))
        (DecisionTree.mapQueries e.symm) μ fun T hT => by
          simpa [DecisionTree.eval_mapQueries] using hT
      exact hle.trans (hμ (x ∘ e.symm))
    · refine StdSimplex.maxCost_le_iff.mpr fun T hT => ?_
      obtain ⟨U, hU, rfl⟩ := StdSimplex.exists_of_mem_support_map hT
      simpa [DecisionTree.randomizedCost, DecisionTree.depth_mapQueries] using
        (StdSimplex.le_maxCost hU).trans hd

/-! ### the query complexity definitions: Subcubes and co-dimension -/

/-- The subcube of `{0,1}^m` determined by a partial assignment `ρ : PartialAssignment (Fin m)`. -/
@[expose] def subcubeOf {m : ℕ} (ρ : BitString.PartialAssignment (Fin m)) : Set (Fin m → Bool) :=
  {x | ρ.Agrees x}

/-- Definition: a subset `C ⊆ {0,1}^m` is a subcube if it is the set of strings
agreeing with some partial assignment `ρ`. -/
@[expose] def IsSubcube {m : ℕ} (C : Set (Fin m → Bool)) : Prop :=
  ∃ ρ : BitString.PartialAssignment (Fin m), C = subcubeOf ρ

/-- The co-dimension of a partial assignment `ρ`: the number of fixed coordinates. -/
@[expose] def codim {m : ℕ} (ρ : BitString.PartialAssignment (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (ρ i).isSome).card

/-! ### the query complexity definitions: Composition `f ∘ g^n` -/

/-- Definition:
for `f ⊆ {0,1}^n × S` and `g : {0,1}^m → {0,1,*}`, the composed relation `f ∘ g^n` on inputs
`x : Fin n × Fin m → Bool` accepts `(x, s)` iff either some block `x_i` is invalid (`g x_i = none`),
or every block `x_i` has `g x_i = some (z i)` and `f z s`. -/
@[expose] def composeRel {n m : ℕ} {S : Type*} (f : (Fin n → Bool) → S → Prop)
    (g : PartialBoolFun m) (x : Fin n × Fin m → Bool) (s : S) : Prop :=
  ∀ z : Fin n → Bool, (∀ i, g (fun j => x (i, j)) = some (z i)) → f z s

theorem composeRel_iff {n m : ℕ} {S : Type*} {f : (Fin n → Bool) → S → Prop}
    {g : PartialBoolFun m} {x : Fin n × Fin m → Bool} {s : S} :
    composeRel f g x s ↔
      (∃ i, g (fun j => x (i, j)) = none) ∨
        ∃ z : Fin n → Bool, (∀ i, g (fun j => x (i, j)) = some (z i)) ∧ f z s := by
  constructor
  · intro h
    by_cases hall : ∀ i, (g (fun j => x (i, j))).isSome
    · right
      refine ⟨fun i => (g (fun j => x (i, j))).get (hall i), fun i => by simp, ?_⟩
      exact h _ fun i => by simp
    · left
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Option.not_isSome_iff_eq_none.mp hi⟩
  · rintro (⟨i, hi⟩ | ⟨z, hz, hfz⟩) z' hz'
    · have := hz' i
      rw [hi] at this
      cases this
    · have heq : z' = z := funext fun i => Option.some.inj ((hz' i).symm.trans (hz i))
      exact heq ▸ hfz

theorem composeRel_total {n m : ℕ} {S : Type*} {f : (Fin n → Bool) → S → Prop}
    (hf : ∀ z, ∃ s, f z s) (g : PartialBoolFun m) :
    ∀ x, ∃ s, composeRel f g x s := by
  intro x
  by_cases hall : ∀ i, (g (fun j => x (i, j))).isSome
  · obtain ⟨s, hs⟩ := hf (fun i => (g (fun j => x (i, j))).get (hall i))
    exact ⟨s, composeRel_iff.mpr (Or.inr ⟨_, fun i => by simp, hs⟩)⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨s, -⟩ := hf (fun _ => false)
    exact ⟨s, composeRel_iff.mpr (Or.inl ⟨i, Option.not_isSome_iff_eq_none.mp hi⟩)⟩

/-! ### Conditional distributions and consistent families `Q` -/

/-- The probability mass of a predicate `P` under a finite `PMF μ`. -/
@[expose] noncomputable def pmfMass {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] : ℝ :=
  ∑ x : α, if P x then (μ x).toReal else 0

theorem pmfMass_nonneg {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    0 ≤ pmfMass μ P :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

theorem pmfMass_le_one {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfMass μ P ≤ 1 := by
  calc pmfMass μ P ≤ ∑ x : α, (μ x).toReal :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal μ

/-- Conditioning a finite `PMF μ` on a predicate `P` with positive mass `hpos : 0 < pmfMass μ P`. -/
@[expose] noncomputable def condPMF {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (hpos : 0 < pmfMass μ P) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal ((if P x then (μ x).toReal else 0) / pmfMass μ P)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      div_nonneg (by split_ifs <;> positivity) hpos.le,
      ← Finset.sum_div]
    change ENNReal.ofReal (pmfMass μ P / pmfMass μ P) = 1
    rw [div_self hpos.ne', ENNReal.ofReal_one]

theorem condPMF_apply_toReal {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (hpos : 0 < pmfMass μ P) (x : α) :
    (condPMF μ P hpos x).toReal = (if P x then (μ x).toReal else 0) / pmfMass μ P := by
  simp only [condPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (by split_ifs <;> positivity) hpos.le)

theorem condPMF_support_subset {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (hpos : 0 < pmfMass μ P) {x : α} (hx : x ∈ (condPMF μ P hpos).support) :
    x ∈ μ.support ∧ P x := by
  have hne : (condPMF μ P hpos x).toReal ≠ 0 := by
    intro h0
    have := (ENNReal.toReal_eq_zero_iff _).mp h0
    rcases this with h | h
    · exact (PMF.mem_support_iff _ _).mp hx h
    · exact (condPMF μ P hpos).apply_ne_top x h
  rw [condPMF_apply_toReal] at hne
  by_cases hP : P x
  · refine ⟨(PMF.mem_support_iff _ _).mpr fun hμ => ?_, hP⟩
    simp [hP, hμ] at hne
  · simp [hP] at hne

/-- A pair of distributions `(μ₀, μ₁)` over `{0,1}^m`. -/
abbrev DistPair (m : ℕ) : Type :=
  PMF (Fin m → Bool) × PMF (Fin m → Bool)

/-- A finitely supported distribution `Q` over pairs of distributions `(μ₀, μ₁)`. -/
abbrev DistPairFamily (m : ℕ) : Type :=
  StdSimplex ℝ (DistPair m)

/-- A pair `(μ₀, μ₁)` is consistent with a partial Boolean function `g` if `supp(μ_b) ⊆ g⁻¹(b)`. -/
@[expose] def PairConsistentWith {m : ℕ} (p : DistPair m) (g : PartialBoolFun m) : Prop :=
  (∀ x ∈ p.1.support, g x = some false) ∧ (∀ x ∈ p.2.support, g x = some true)

/-- A pair `(μ₀, μ₁)` has disjoint supports. -/
@[expose] def PairDisjoint {m : ℕ} (p : DistPair m) : Prop :=
  Disjoint p.1.support p.2.support

theorem PairConsistentWith.disjoint {m : ℕ} {p : DistPair m} {g : PartialBoolFun m}
    (hp : PairConsistentWith p g) : PairDisjoint p := by
  rw [PairDisjoint, Set.disjoint_left]
  intro x h0 h1
  have hfalse := hp.1 x h0
  have htrue := hp.2 x h1
  rw [hfalse] at htrue
  cases htrue

/-- A distribution `Q` over pairs of distributions is consistent with `g` if every pair in its
support is consistent with `g`. -/
@[expose] def FamilyConsistentWith {m : ℕ} (Q : DistPairFamily m) (g : PartialBoolFun m) : Prop :=
  ∀ p ∈ Q.weights.support, PairConsistentWith p g

/-- A distribution `Q` over pairs of distributions is consistent if `supp₀(Q)` and `supp₁(Q)` are
disjoint. -/
@[expose] def FamilyConsistent {m : ℕ} (Q : DistPairFamily m) : Prop :=
  ∀ p₁ ∈ Q.weights.support, ∀ p₂ ∈ Q.weights.support, Disjoint p₁.1.support p₂.2.support

theorem FamilyConsistentWith.consistent {m : ℕ} {Q : DistPairFamily m} {g : PartialBoolFun m}
    (hQ : FamilyConsistentWith Q g) : FamilyConsistent Q := by
  intro p₁ hp₁ p₂ hp₂
  rw [Set.disjoint_left]
  intro x h0 h1
  have hfalse := (hQ p₁ hp₁).1 x h0
  have htrue := (hQ p₂ hp₂).2 x h1
  rw [hfalse] at htrue
  cases htrue

/-- For a fixed tuple of pairs `μs : Fin t → DistPair m` and outer bitstring `z : Fin t → Bool`,
the product distribution on `Fin t × Fin m → Bool` whose `i`-th block is drawn from
`(μs i)_{z i}`. -/
@[expose] noncomputable def gammaFixed {t m : ℕ} (μs : Fin t → DistPair m)
    (z : Fin t → Bool) : PMF (Fin t × Fin m → Bool) :=
  (PMF.pi fun i : Fin t => if z i then (μs i).2 else (μs i).1).map Function.uncurry

/-- For a fixed `z : Fin t → Bool`, the distribution `γ_z(Q)` on `Fin t × Fin m → Bool`:
independently sample `μs i ~ Q` for each `i`, then sample `x_i ~ (μs i)_{z i}`. -/
@[expose] noncomputable def gammaOfZ {t m : ℕ} (Q : DistPairFamily m)
    (z : Fin t → Bool) : PMF (Fin t × Fin m → Bool) :=
  let singleDist (b : Bool) : PMF (Fin m → Bool) :=
    (PMF.ofFintype (fun p : Q.weights.support => ENNReal.ofReal (Q.weights p.1)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => Q.weights_nonneg p.1]
      have hsum : (∑ p : Q.weights.support, Q.weights p.1) = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x => Q.weights x)]
        exact Q.total
      rw [hsum, ENNReal.ofReal_one]).bind fun p => if b then p.1.2 else p.1.1
  (PMF.pi fun i : Fin t => singleDist (z i)).map Function.uncurry

/-- The distribution `γ_η(Q)` over `Fin t × Fin m → Bool` obtained by sampling `z ~ η` and then
`x ~ γ_z(Q)`. -/
@[expose] noncomputable def gammaOfDist {t m : ℕ} (η : PMF (Fin t → Bool))
    (Q : DistPairFamily m) : PMF (Fin t × Fin m → Bool) :=
  η.bind fun z => gammaOfZ Q z

end CslibFrontier.Computability.QueryComplexity.MaxConflict
