module

public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PCP.LocalTest.DecisionTree
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Linear-Invariant Pattern-Freeness Properties and Canonical Local Tests

Definitions and foundational properties for linear-invariant Boolean function properties on
$\mathbb{F}_2^n$ defined by forbidding finite linear patterns, together with their canonical
$k$-query non-adaptive local tests and Green–Tao complexity.

## Main definitions

* `CslibFrontier.Computability.PCP.ContainsLinearPattern`,
  `CslibFrontier.Computability.PCP.IsLinearPatternFree`: linear-pattern freeness for Boolean
  functions on $\mathbb{F}_2^n$.
* `CslibFrontier.Computability.PCP.IsLinearInvariant`: invariance of a Boolean function property
  under linear endomorphisms of $\mathbb{F}_2^n$.
* `CslibFrontier.Computability.PCP.relHammingDist`,
  `CslibFrontier.Computability.PCP.IsFarFromProp`: relative Hamming distance and distance to a
  property.
* `CslibFrontier.Computability.PCP.linearPatternLocalTest`: canonical $k$-query non-adaptive
  local test for linear-pattern freeness, instantiating `Cslib.PCP.LocalTest`.
* `CslibFrontier.Computability.PCP.LinearSystemComplexityAt`,
  `CslibFrontier.Computability.PCP.LinearSystemComplexityLe`,
  `CslibFrontier.Computability.PCP.LinearSystemComplexity`: complexity of a finite family of
  vectors over $\mathbb{F}_2$.

## Main results

* `CslibFrontier.Computability.PCP.isLinearInvariant_isLinearPatternFree`: every linear-pattern
  freeness property is linear-invariant.
* `CslibFrontier.Computability.PCP.depth_decisionTree_linearPatternLocalTest_le`,
  `CslibFrontier.Computability.PCP.acceptProb_linearPatternLocalTest_eq_one_iff`: query bound
  and exact one-sided completeness of the canonical local test.
* `CslibFrontier.Computability.PCP.isMonotone_isLinearPatternFree_iff`: for injective vector
  families, linear-pattern freeness is monotone across all positive dimensions if and only if
  the forbidden pattern is all-true.
* `CslibFrontier.Computability.PCP.linearSystemComplexityLe_zero_iff`: complexity zero is
  equivalent to $\mathbb{F}_2$-linear independence.
-/

public section

namespace CslibFrontier.Computability.PCP

open Finset Function
open scoped BigOperators

/-! ### 1. Linear Patterns and Linear-Invariant Properties -/

/-- A function `f : (Fin n → ZMod 2) → Bool` contains the linear pattern `(v, pat)` at a linear
map `L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` if `f (L (v i)) = pat i` for all `i`. -/
def ContainsLinearPattern {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2)) (pat : Fin k → Bool)
    (f : (Fin n → ZMod 2) → Bool) (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) : Prop :=
  ∀ i : Fin k, f (L (v i)) = pat i

/-- `f` is `(v, pat)`-free if no linear map realizes `pat` on `v`. -/
def IsLinearPatternFree {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2)) (pat : Fin k → Bool)
    (f : (Fin n → ZMod 2) → Bool) : Prop :=
  ∀ L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), ¬ ContainsLinearPattern v pat f L

/-- A Boolean function property on $\mathbb{F}_2^n$ is linear-invariant if it is closed under
precomposition with every linear endomorphism of $\mathbb{F}_2^n$. -/
def IsLinearInvariant {n : ℕ} (P : ((Fin n → ZMod 2) → Bool) → Prop) : Prop :=
  ∀ f, P f → ∀ T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2), P (f ∘ T)

/-- Every linear-pattern freeness property is linear-invariant. -/
theorem isLinearInvariant_isLinearPatternFree {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (pat : Fin k → Bool) :
    IsLinearInvariant (IsLinearPatternFree (n := n) v pat) :=
  fun _ hf T L hL ↦ hf (T.comp L) fun i ↦ hL i

/-- Complementing both `f` and `pat` preserves linear-pattern freeness. -/
theorem isLinearPatternFree_not_iff {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (pat : Fin k → Bool) (f : (Fin n → ZMod 2) → Bool) :
    IsLinearPatternFree v (fun i ↦ !pat i) (fun x ↦ !f x) ↔ IsLinearPatternFree v pat f := by
  constructor <;> intro h L hL
  · exact h L fun i ↦ by simp [hL i]
  · exact h L fun i ↦ by simpa [Bool.not_inj_iff] using hL i

/-! ### 2. Relative Hamming Distance and Canonical Local Test -/

/-- Relative Hamming distance $\delta(f, g) = \Pr_{x \in \mathbb{F}_2^n}[f(x) \ne g(x)]$. -/
noncomputable def relHammingDist {n : ℕ} (f g : (Fin n → ZMod 2) → Bool) : ℝ :=
  (hammingDist f g : ℝ) / (2 : ℝ) ^ n

/-- `f` is `ε`-far from a property `P` if every `g` satisfying `P` has `relHammingDist f g ≥ ε`. -/
def IsFarFromProp {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (P : ((Fin n → ZMod 2) → Bool) → Prop) (ε : ℝ) : Prop :=
  ∀ g, P g → ε ≤ relHammingDist f g

/-- Canonical $k$-query non-adaptive local test for `(v, pat)`-freeness on $\mathbb{F}_2^n$:
sample a uniform matrix $M \in \mathbb{F}_2^{n \times d}$, query $f(M v_1), \dots, f(M v_k)$,
and accept if and only if the answers do not equal `pat`. -/
def linearPatternLocalTest {k d : ℕ} (v : Fin k → (Fin d → ZMod 2)) (pat : Fin k → Bool)
    (n : ℕ) : Cslib.PCP.LocalTest (Fin n → ZMod 2) (Matrix (Fin n) (Fin d) (ZMod 2)) (Fin k) Bool
    where
  query M i := M.mulVec (v i)
  Accepts _ a := a ≠ pat

/-- Decidability of acceptance for `linearPatternLocalTest`. -/
instance instDecidableLinearPatternLocalTestAccepts {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (pat : Fin k → Bool) (M : Matrix (Fin n) (Fin d) (ZMod 2)) (a : Fin k → Bool) :
    Decidable ((linearPatternLocalTest v pat n).Accepts M a) :=
  inferInstanceAs (Decidable (a ≠ pat))

/-- Every execution of `linearPatternLocalTest` makes at most `k` queries. -/
theorem depth_decisionTree_linearPatternLocalTest_le {k d n : ℕ}
    (v : Fin k → (Fin d → ZMod 2)) (pat : Fin k → Bool) (M : Matrix (Fin n) (Fin d) (ZMod 2)) :
    ((linearPatternLocalTest v pat n).decisionTree M).depth ≤ k := by
  simpa only [FinEnum.card_fin] using (linearPatternLocalTest v pat n).depth_decisionTree_le M

/-- `linearPatternLocalTest` passes on `M` iff `f` does not contain `(v, pat)` at
`Matrix.toLin' M`. -/
theorem passes_linearPatternLocalTest_iff {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (pat : Fin k → Bool) (f : (Fin n → ZMod 2) → Bool) (M : Matrix (Fin n) (Fin d) (ZMod 2)) :
    (linearPatternLocalTest v pat n).Passes f M ↔
      ¬ ContainsLinearPattern v pat f (Matrix.toLin' M) := by
  simp only [Cslib.PCP.LocalTest.Passes, linearPatternLocalTest, ContainsLinearPattern,
    Matrix.toLin'_apply, ne_eq, funext_iff]

/-- Exact one-sided completeness: `linearPatternLocalTest` accepts `f` with probability `1`
if and only if `f` is `(v, pat)`-free. -/
theorem acceptProb_linearPatternLocalTest_eq_one_iff {k d n : ℕ}
    (v : Fin k → (Fin d → ZMod 2)) (pat : Fin k → Bool) (f : (Fin n → ZMod 2) → Bool) :
    (linearPatternLocalTest v pat n).acceptProb f = 1 ↔ IsLinearPatternFree v pat f := by
  rw [Cslib.PCP.LocalTest.acceptProb_eq_one_iff]
  constructor
  · intro h L hL
    have hM := (passes_linearPatternLocalTest_iff v pat f (LinearMap.toMatrix' L)).mp (h _)
    rw [Matrix.toLin'_toMatrix'] at hM
    exact hM hL
  · intro h M
    exact (passes_linearPatternLocalTest_iff v pat f M).mpr (h (Matrix.toLin' M))

/-- Rejection probability of `linearPatternLocalTest` as an expectation over uniform matrices. -/
theorem one_sub_acceptProb_linearPatternLocalTest {k d n : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (pat : Fin k → Bool) (f : (Fin n → ZMod 2) → Bool) :
    1 - (linearPatternLocalTest v pat n).acceptProb f =
      𝔼 M : Matrix (Fin n) (Fin d) (ZMod 2),
        if ∀ i, f (M.mulVec (v i)) = pat i then (1 : ℝ) else 0 := by
  classical
  rw [Cslib.PCP.LocalTest.one_sub_acceptProb, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  congr 3
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, passes_linearPatternLocalTest_iff,
    ContainsLinearPattern, Matrix.toLin'_apply, not_not]

/-! ### 3. Monotonicity Characterization -/

/-- A Boolean function property is monotone if `P f` and `g ≤ f` pointwise implies `P g`. -/
def IsMonotoneProp {n : ℕ} (P : ((Fin n → ZMod 2) → Bool) → Prop) : Prop :=
  ∀ f g, P f → g ≤ f → P g

/-- For an injective family of vectors over $\mathbb{F}_2$, `(v, pat)`-freeness is monotone
across all positive dimensions if and only if `pat` is identically `true`. -/
theorem isMonotone_isLinearPatternFree_iff {k d : ℕ} (v : Fin k → (Fin d → ZMod 2))
    (hv : Function.Injective v) (pat : Fin k → Bool) :
    (∀ n : ℕ, 0 < n → IsMonotoneProp (IsLinearPatternFree (n := n) v pat)) ↔
      pat = fun _ ↦ true := by
  classical
  constructor
  · intro hmon
    by_contra hne
    have hex : ∃ i, pat i = false := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    let n := max d 1
    have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
    have hdn : d ≤ n := le_max_left d 1
    let emb : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun x j ↦ if hj : j.1 < d then x ⟨j.1, hj⟩ else 0
        map_add' := fun x y ↦ funext fun j ↦ by by_cases hj : j.1 < d <;> simp [hj]
        map_smul' := fun r x ↦ funext fun j ↦ by by_cases hj : j.1 < d <;> simp [hj] }
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      funext j
      have hj := congrFun hxy ⟨j.1, lt_of_lt_of_le j.2 hdn⟩
      simpa [emb, j.2] using hj
    have htop_free : IsLinearPatternFree (n := n) v pat (fun _ ↦ true) := by
      intro L hL
      have h0 := hL i₀
      rw [hi₀] at h0
      exact Bool.noConfusion h0
    let g : (Fin n → ZMod 2) → Bool :=
      fun x ↦ if h : ∃ i : Fin k, emb (v i) = x then pat h.choose else false
    have hg_le : g ≤ fun _ ↦ true := fun _ ↦ Bool.le_true _
    have hg_free : IsLinearPatternFree v pat g := hmon n hn (fun _ ↦ true) g htop_free hg_le
    refine hg_free emb fun i ↦ ?_
    have hex_i : ∃ j : Fin k, emb (v j) = emb (v i) := ⟨i, rfl⟩
    simp only [g, hex_i, ↓reduceDIte]
    have hch : hex_i.choose = i := hv (hemb_inj hex_i.choose_spec)
    rw [hch]
  · rintro rfl n _ f g hf hgf L hL
    refine hf L fun i ↦ ?_
    have hi := hgf (L (v i))
    rw [hL i] at hi
    exact Bool.eq_true_of_true_le hi

/-! ### 4. Cauchy–Schwarz Complexity of Binary Linear Systems -/

/-- A binary vector family `v` has complexity at most `c` at coordinate `i` if the remaining
vectors can be partitioned into `c + 1` classes none of whose $\mathbb{F}_2$-spans contains
`v i`. -/
def LinearSystemComplexityAt {k d : ℕ} (v : Fin k → (Fin d → ZMod 2)) (c : ℕ) (i : Fin k) :
    Prop :=
  ∃ col : {j : Fin k // j ≠ i} → Fin (c + 1),
    ∀ r : Fin (c + 1),
      v i ∉ Submodule.span (ZMod 2) (v '' {j : Fin k | ∃ h : j ≠ i, col ⟨j, h⟩ = r})

/-- `v` has complexity at most `c` if it has complexity at most `c` at every coordinate. -/
def LinearSystemComplexityLe {k d : ℕ} (v : Fin k → (Fin d → ZMod 2)) (c : ℕ) : Prop :=
  ∀ i : Fin k, LinearSystemComplexityAt v c i

/-- Exact Cauchy–Schwarz complexity of a binary linear system. -/
def LinearSystemComplexity {k d : ℕ} (v : Fin k → (Fin d → ZMod 2)) (c : ℕ) : Prop :=
  LinearSystemComplexityLe v c ∧ ∀ c' < c, ¬ LinearSystemComplexityLe v c'

/-- Complexity at most `0` holds if and only if the vectors are linearly independent over
$\mathbb{F}_2$. -/
theorem linearSystemComplexityLe_zero_iff {k d : ℕ} (v : Fin k → (Fin d → ZMod 2)) :
    LinearSystemComplexityLe v 0 ↔ LinearIndependent (ZMod 2) v := by
  constructor
  · intro h
    rw [linearIndependent_iff_notMem_span]
    intro i hi
    obtain ⟨col, hcol⟩ := h i
    apply hcol 0
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_) hi
    exact ⟨hj.2, Fin.eq_zero _⟩
  · intro hli i
    refine ⟨fun _ ↦ 0, fun r hr ↦ ?_⟩
    have hnot := (linearIndependent_iff_notMem_span.mp hli) i
    apply hnot
    refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_) hr
    exact ⟨Set.mem_univ j, hj.1⟩

end CslibFrontier.Computability.PCP
