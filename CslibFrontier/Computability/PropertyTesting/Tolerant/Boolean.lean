module

public import CslibFrontier.Computability.PCP.LocalTest.DecisionTree
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boolean Property Testing and Tolerant Property Testing

Defines standard (intolerant), one-sided, and tolerant property testers for Boolean properties on
finite domains `ι → Bool` via randomized adaptive decision trees (`Cslib.RandomizedDecisionTree`)
and normalized Hamming distance (`hammingDist`), along with general conversion and reduction tools:

* Embedding non-adaptive `Cslib.PCP.LocalTest` verifiers into `Cslib.RandomizedDecisionTree`.
* Query-preserving pullbacks of adaptive decision trees along 1-local Boolean reductions.
* Exact deterministic testing on finite domains by querying all coordinates.
* Transfer of property testers across finite domain equivalences `ι₁ ≃ ι₂`.

## Main definitions

* `CslibFrontier.PropertyTesting.Tolerant.relHammingDist`: normalized Hamming distance.
* `CslibFrontier.PropertyTesting.Tolerant.IsFar`, `CslibFrontier.PropertyTesting.Tolerant.IsClose`:
  `ε`-farness and `δ`-closeness to a Boolean property.
* `CslibFrontier.PropertyTesting.Tolerant.acceptProb`: acceptance probability of a randomized
  decision tree.
* `CslibFrontier.PropertyTesting.Tolerant.IsTester`,
  `CslibFrontier.PropertyTesting.Tolerant.IsOneSidedTester`,
  `CslibFrontier.PropertyTesting.Tolerant.IsTolerantTester`: two-sided, one-sided, and tolerant
  property testers.
* `CslibFrontier.PropertyTesting.Tolerant.IsTestable`,
  `CslibFrontier.PropertyTesting.Tolerant.IsOneSidedTestable`,
  `CslibFrontier.PropertyTesting.Tolerant.IsTolerantlyTestable`: constant-query testability of
  Boolean property families.
* `CslibFrontier.PropertyTesting.Tolerant.localTestToRandomizedDecisionTree`: embedding a
  `LocalTest` as a randomized decision tree.
* `CslibFrontier.PropertyTesting.Tolerant.pullbackLocalTree`,
  `CslibFrontier.PropertyTesting.Tolerant.pullbackLocal`: query-preserving pullback of adaptive
  decision trees under 1-local reductions.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.acceptProb_localTestToRandomizedDecisionTree` and
  `CslibFrontier.PropertyTesting.Tolerant.depth_localTestToRandomizedDecisionTree_le`.
* `CslibFrontier.PropertyTesting.Tolerant.acceptProb_pullbackLocal` and
  `CslibFrontier.PropertyTesting.Tolerant.depth_pullbackLocal_le`.
* `CslibFrontier.PropertyTesting.Tolerant.exists_oneSidedTester_of_fintype`.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Convexity Finset
open scoped BigOperators

section Distance

variable {ι : Type*} [Fintype ι]

/-- Normalized Hamming distance between two Boolean functions on a finite domain `ι`. -/
noncomputable def relHammingDist (x y : ι → Bool) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

theorem relHammingDist_eq_div (x y : ι → Bool) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) := by
  unfold relHammingDist
  rfl

@[simp]
theorem relHammingDist_self (x : ι → Bool) : relHammingDist x x = 0 := by
  simp [relHammingDist]

theorem relHammingDist_comm (x y : ι → Bool) : relHammingDist x y = relHammingDist y x := by
  simp [relHammingDist, hammingDist_comm]

theorem relHammingDist_nonneg (x y : ι → Bool) : 0 ≤ relHammingDist x y := by
  unfold relHammingDist
  positivity

theorem relHammingDist_le_one (x y : ι → Bool) : relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hammingDist_le_card_fintype (x := x) (y := y)

theorem relHammingDist_triangle (x y z : ι → Bool) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  unfold relHammingDist
  rw [← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle x y z

theorem relHammingDist_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (x y : ι' → Bool) :
    relHammingDist (x ∘ e) (y ∘ e) = relHammingDist x y := by
  unfold relHammingDist
  rw [Fintype.card_congr e]
  congr 1
  norm_cast
  have h : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
    classical
    unfold hammingDist
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h12
      exact e.injective h12
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩
  exact h

/-- A Boolean string `x` is `ε`-far from a property `P` if every `y` satisfying `P` differs from
`x` on at least an `ε`-fraction of the coordinates. -/
@[expose] def IsFar (P : (ι → Bool) → Prop) (ε : ℝ) (x : ι → Bool) : Prop :=
  ∀ y : ι → Bool, P y → ε ≤ relHammingDist x y

theorem isFar_iff {P : (ι → Bool) → Prop} {ε : ℝ} {x : ι → Bool} :
    IsFar P ε x ↔ ∀ y : ι → Bool, P y → ε ≤ relHammingDist x y :=
  Iff.rfl

/-- A Boolean string `x` is `δ`-close to a property `P` if it is not `δ`-far from `P`. -/
@[expose] def IsClose (P : (ι → Bool) → Prop) (δ : ℝ) (x : ι → Bool) : Prop :=
  ¬ IsFar P δ x

theorem isClose_iff_exists_lt {P : (ι → Bool) → Prop} {δ : ℝ} {x : ι → Bool} :
    IsClose P δ x ↔ ∃ y : ι → Bool, P y ∧ relHammingDist x y < δ := by
  simp [IsClose, IsFar]

theorem isClose_of_mem {P : (ι → Bool) → Prop} {δ : ℝ} {x : ι → Bool}
    (hx : P x) (hδ : 0 < δ) : IsClose P δ x :=
  isClose_iff_exists_lt.mpr ⟨x, hx, by simpa using hδ⟩

theorem isFar_mono_prop {P Q : (ι → Bool) → Prop} {ε : ℝ} {x : ι → Bool}
    (hPQ : ∀ y, P y → Q y) (hQ : IsFar Q ε x) : IsFar P ε x :=
  fun y hy ↦ hQ y (hPQ y hy)

theorem isFar_antitone_eps {P : (ι → Bool) → Prop} {ε₁ ε₂ : ℝ} {x : ι → Bool}
    (hε : ε₁ ≤ ε₂) (h : IsFar P ε₂ x) : IsFar P ε₁ x :=
  fun y hy ↦ hε.trans (h y hy)

theorem isClose_mono_eps {P : (ι → Bool) → Prop} {δ₁ δ₂ : ℝ} {x : ι → Bool}
    (hδ : δ₁ ≤ δ₂) (h : IsClose P δ₁ x) : IsClose P δ₂ x :=
  fun hfar ↦ h (isFar_antitone_eps hδ hfar)

theorem isFar_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (P : (ι' → Bool) → Prop) (ε : ℝ) (x : ι' → Bool) :
    IsFar (fun z ↦ P (z ∘ e.symm)) ε (x ∘ e) ↔ IsFar P ε x := by
  constructor
  · intro h y hy
    have hy' := h (y ∘ e) (by
      have heq : (y ∘ e) ∘ e.symm = y := by funext j; simp
      simpa [heq] using hy)
    rwa [relHammingDist_comp_equiv] at hy'
  · intro h z hz
    have hx' := h (z ∘ e.symm) hz
    rw [← relHammingDist_comp_equiv e] at hx'
    have heq : (z ∘ e.symm) ∘ e = z := by funext i; simp
    simpa [heq] using hx'

theorem isClose_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (P : (ι' → Bool) → Prop) (δ : ℝ) (x : ι' → Bool) :
    IsClose (fun z ↦ P (z ∘ e.symm)) δ (x ∘ e) ↔ IsClose P δ x := by
  simp [IsClose, isFar_comp_equiv]

end Distance

section Testers

variable {ι : Type*}

/-- Acceptance probability of a randomized decision tree `μ` on input `x`: the probability that
the drawn decision tree outputs `true`. -/
noncomputable def acceptProb (μ : RandomizedDecisionTree ι Bool) (x : ι → Bool) : ℝ :=
  1 - μ.errorProb (fun _ ↦ true) x

theorem acceptProb_eq_sum (μ : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    acceptProb μ x = μ.weights.sum fun t w ↦ w * if t.eval x = true then 1 else 0 := by
  unfold acceptProb
  rw [RandomizedDecisionTree.errorProb_eq_sum]
  have htotal : μ.weights.sum (fun _ w ↦ w) = 1 := μ.total
  have hsplit : (μ.weights.sum fun t w ↦ w * if t.eval x = true then (1 : ℝ) else 0) +
      (μ.weights.sum fun t w ↦ w * if t.eval x = true then (0 : ℝ) else 1) =
      μ.weights.sum fun _ w ↦ w := by
    rw [← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only
    split_ifs <;> ring
  linarith

theorem acceptProb_nonneg (μ : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    0 ≤ acceptProb μ x := by
  unfold acceptProb
  linarith [RandomizedDecisionTree.errorProb_le_one (μ := μ) (f := fun _ ↦ true) (x := x)]

theorem acceptProb_le_one (μ : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    acceptProb μ x ≤ 1 := by
  unfold acceptProb
  linarith [RandomizedDecisionTree.errorProb_nonneg (μ := μ) (f := fun _ ↦ true) (x := x)]

theorem acceptProb_eq_one_iff (μ : RandomizedDecisionTree ι Bool) (x : ι → Bool) :
    acceptProb μ x = 1 ↔ ∀ t ∈ μ.weights.support, t.eval x = true := by
  unfold acceptProb
  rw [sub_eq_self, RandomizedDecisionTree.errorProb_eq_zero_iff]

@[simp]
theorem acceptProb_single (t : DecisionTree ι Bool) (x : ι → Bool) :
    acceptProb (StdSimplex.single t : RandomizedDecisionTree ι Bool) x =
      if t.eval x = true then 1 else 0 := by
  rw [acceptProb_eq_sum]
  simp

/-- The uniform probability distribution on a nonempty finite type `R` as a `StdSimplex ℝ R`. -/
noncomputable def uniformStdSimplex (R : Type*) [Fintype R] [Nonempty R] : StdSimplex ℝ R where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card R : ℝ)⁻¹
  nonneg _ := by
    change 0 ≤ (Fintype.card R : ℝ)⁻¹
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hne : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hne]

theorem acceptProb_eq_expect_of_uniform {R : Type*} [Fintype R] [Nonempty R]
    (f : R → DecisionTree ι Bool) (x : ι → Bool) :
    acceptProb (StdSimplex.map f (uniformStdSimplex R)) x =
      𝔼 r : R, if (f r).eval x = true then (1 : ℝ) else 0 := by
  rw [acceptProb_eq_sum]
  dsimp only [StdSimplex.map]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (Fintype.card R : ℝ)⁻¹ * (if (f r).eval x = true then (1 : ℝ) else 0) = _
  rw [div_eq_inv_mul]

variable [Fintype ι]

/-- An `ε`-tester for a Boolean property `P`: accepts every `x` satisfying `P` with probability
at least `2/3` and rejects every `ε`-far input with probability at least `2/3` (accepts with
probability at most `1/3`). -/
structure IsTester (P : (ι → Bool) → Prop) (ε : ℝ)
    (μ : RandomizedDecisionTree ι Bool) : Prop where
  /-- Completeness: every string satisfying `P` is accepted with probability at least `2/3`. -/
  complete : ∀ x, P x → (2 : ℝ) / 3 ≤ acceptProb μ x
  /-- Soundness: every `ε`-far string is accepted with probability at most `1/3`. -/
  sound : ∀ x, IsFar P ε x → acceptProb μ x ≤ 1 / 3

/-- A 1-sided `ε`-tester for `P`: accepts every `x` satisfying `P` with probability `1` and
rejects every `ε`-far input with probability at least `2/3`. -/
structure IsOneSidedTester (P : (ι → Bool) → Prop) (ε : ℝ)
    (μ : RandomizedDecisionTree ι Bool) : Prop where
  /-- Perfect completeness: every string satisfying `P` is accepted with probability `1`. -/
  complete : ∀ x, P x → acceptProb μ x = 1
  /-- Soundness: every `ε`-far string is accepted with probability at most `1/3`. -/
  sound : ∀ x, IsFar P ε x → acceptProb μ x ≤ 1 / 3

theorem IsOneSidedTester.toIsTester {P : (ι → Bool) → Prop} {ε : ℝ}
    {μ : RandomizedDecisionTree ι Bool} (h : IsOneSidedTester P ε μ) : IsTester P ε μ where
  complete x hx := by rw [h.complete x hx]; norm_num
  sound := h.sound

/-- A tolerant `(ε, δ)`-tester for `P`: an `ε`-tester that additionally accepts every input
`δ`-close to `P` with probability at least `2/3`. -/
structure IsTolerantTester (P : (ι → Bool) → Prop) (ε δ : ℝ)
    (μ : RandomizedDecisionTree ι Bool) : Prop extends IsTester P ε μ where
  /-- Tolerance: every `δ`-close string is accepted with probability at least `2/3`. -/
  tolerant : ∀ x, IsClose P δ x → (2 : ℝ) / 3 ≤ acceptProb μ x

theorem IsTester.mono_eps {P : (ι → Bool) → Prop} {ε₁ ε₂ : ℝ}
    {μ : RandomizedDecisionTree ι Bool} (h : IsTester P ε₁ μ) (hε : ε₁ ≤ ε₂) :
    IsTester P ε₂ μ where
  complete := h.complete
  sound x hx := h.sound x (isFar_antitone_eps hε hx)

theorem IsOneSidedTester.mono_eps {P : (ι → Bool) → Prop} {ε₁ ε₂ : ℝ}
    {μ : RandomizedDecisionTree ι Bool} (h : IsOneSidedTester P ε₁ μ) (hε : ε₁ ≤ ε₂) :
    IsOneSidedTester P ε₂ μ where
  complete := h.complete
  sound x hx := h.sound x (isFar_antitone_eps hε hx)

theorem IsTolerantTester.mono {P : (ι → Bool) → Prop} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    {μ : RandomizedDecisionTree ι Bool} (h : IsTolerantTester P ε₁ δ₁ μ)
    (hε : ε₁ ≤ ε₂) (hδ : δ₂ ≤ δ₁) : IsTolerantTester P ε₂ δ₂ μ where
  complete := h.complete
  sound x hx := h.sound x (isFar_antitone_eps hε hx)
  tolerant x hx := h.tolerant x (isClose_mono_eps hδ hx)

/-- A Boolean property family `R` (indexed by input length `m`) is **testable** if for every
`ε > 0` there is a constant query bound `q` such that every slice `R m` admits an `ε`-tester
making at most `q` queries. -/
@[expose] def IsTestable (R : ∀ m : ℕ, (Fin m → Bool) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ m : ℕ,
    ∃ μ : RandomizedDecisionTree (Fin m) Bool, μ.depth ≤ q ∧ IsTester (R m) ε μ

/-- A Boolean property family `R` is **1-sided testable** if for every `ε > 0` there is a constant
query bound `q` such that every slice `R m` admits a 1-sided `ε`-tester making at most `q`
queries. -/
@[expose] def IsOneSidedTestable (R : ∀ m : ℕ, (Fin m → Bool) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, ∀ m : ℕ,
    ∃ μ : RandomizedDecisionTree (Fin m) Bool, μ.depth ≤ q ∧ IsOneSidedTester (R m) ε μ

theorem IsOneSidedTestable.isTestable {R : ∀ m : ℕ, (Fin m → Bool) → Prop}
    (h : IsOneSidedTestable R) : IsTestable R := by
  intro ε hε
  obtain ⟨q, hq⟩ := h ε hε
  refine ⟨q, fun m ↦ ?_⟩
  obtain ⟨μ, hd, ht⟩ := hq m
  exact ⟨μ, hd, ht.toIsTester⟩

/-- A Boolean property family `R` is **tolerantly testable** if for every `ε > 0` there exist
constants `δ > 0` and `q` such that every slice `R m` admits a tolerant `(ε, δ)`-tester making
at most `q` queries. -/
@[expose] def IsTolerantlyTestable (R : ∀ m : ℕ, (Fin m → Bool) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ q : ℕ, ∀ m : ℕ,
    ∃ μ : RandomizedDecisionTree (Fin m) Bool, μ.depth ≤ q ∧ IsTolerantTester (R m) ε δ μ

end Testers

section LocalTestBridge

/-- Convert a non-adaptive Boolean `Cslib.PCP.LocalTest` into a `Cslib.RandomizedDecisionTree`
by uniformly sampling a random seed `r : R` and running `T.decisionTree r`. -/
noncomputable def localTestToRandomizedDecisionTree {P R Q : Type*}
    [Fintype R] [Nonempty R] [FinEnum Q] [DecidableEq P]
    (T : PCP.LocalTest P R Q Bool) [∀ r a, Decidable (T.Accepts r a)] :
    RandomizedDecisionTree P Bool :=
  StdSimplex.map T.decisionTree (uniformStdSimplex R)

theorem depth_localTestToRandomizedDecisionTree_le {P R Q : Type*}
    [Fintype R] [Nonempty R] [FinEnum Q] [DecidableEq P]
    (T : PCP.LocalTest P R Q Bool) [∀ r a, Decidable (T.Accepts r a)] :
    (localTestToRandomizedDecisionTree T).depth ≤ FinEnum.card Q := by
  rw [RandomizedDecisionTree.depth_le_iff]
  intro t ht
  obtain ⟨r, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  exact T.depth_decisionTree_le r

theorem acceptProb_localTestToRandomizedDecisionTree {P R Q : Type*}
    [Fintype R] [Nonempty R] [FinEnum Q] [DecidableEq P]
    (T : PCP.LocalTest P R Q Bool) [∀ r a, Decidable (T.Accepts r a)] (π : P → Bool) :
    acceptProb (localTestToRandomizedDecisionTree T) π = T.acceptProb π := by
  rw [localTestToRandomizedDecisionTree, acceptProb_eq_expect_of_uniform,
    T.acceptProb_eq_expect_decisionTree]

end LocalTestBridge

section Pullback

variable {ι₁ ι₂ β : Type*}

/-- Evaluate a 1-local Boolean map specified by `spec : ι₂ → Bool ⊕ (ι₁ × Bool)`:
`inl b` produces the constant bit `b`, while `inr (i, flip)` produces `x i ^^ flip`. -/
def evalLocalMap (spec : ι₂ → Bool ⊕ (ι₁ × Bool)) (x : ι₁ → Bool) (j : ι₂) : Bool :=
  match spec j with
  | .inl b => b
  | .inr (i, flip) => x i ^^ flip

theorem evalLocalMap_eq_of_inl {spec : ι₂ → Bool ⊕ (ι₁ × Bool)} {x : ι₁ → Bool} {j : ι₂} {b : Bool}
    (h : spec j = .inl b) : evalLocalMap spec x j = b := by
  simp [evalLocalMap, h]

theorem evalLocalMap_eq_of_inr {spec : ι₂ → Bool ⊕ (ι₁ × Bool)} {x : ι₁ → Bool} {j : ι₂}
    {i : ι₁} {flip : Bool} (h : spec j = .inr (i, flip)) :
    evalLocalMap spec x j = (x i ^^ flip) := by
  simp [evalLocalMap, h]

/-- Pull a deterministic decision tree on `ι₂` back along a 1-local Boolean map `spec`:
constant coordinates are resolved without querying, and copied/negated coordinates perform a
single query on `ι₁`. -/
def pullbackLocalTree (spec : ι₂ → Bool ⊕ (ι₁ × Bool)) :
    DecisionTree ι₂ β → DecisionTree ι₁ β
  | .leaf b => .leaf b
  | .node j t₀ t₁ =>
    match spec j with
    | .inl false => pullbackLocalTree spec t₀
    | .inl true => pullbackLocalTree spec t₁
    | .inr (i, false) => .node i (pullbackLocalTree spec t₀) (pullbackLocalTree spec t₁)
    | .inr (i, true) => .node i (pullbackLocalTree spec t₁) (pullbackLocalTree spec t₀)

theorem eval_pullbackLocalTree (spec : ι₂ → Bool ⊕ (ι₁ × Bool))
    (t : DecisionTree ι₂ β) (x : ι₁ → Bool) :
    (pullbackLocalTree spec t).eval x = t.eval (evalLocalMap spec x) := by
  induction t with
  | leaf b => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [pullbackLocalTree, DecisionTree.eval_node, evalLocalMap]
    rcases h : spec j with b | ⟨i, flip⟩
    · cases b <;> simp [ih₀, ih₁]
    · cases flip <;> cases hxi : x i <;> simp [hxi, ih₀, ih₁]

theorem depth_pullbackLocalTree_le (spec : ι₂ → Bool ⊕ (ι₁ × Bool))
    (t : DecisionTree ι₂ β) :
    (pullbackLocalTree spec t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [pullbackLocalTree]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [pullbackLocalTree, DecisionTree.depth_node]
    rcases spec j with b | ⟨i, flip⟩
    · cases b
      · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · cases flip
      · exact Nat.add_le_add_right (max_le_max ih₀ ih₁) 1
      · rw [DecisionTree.depth_node, max_comm]
        exact Nat.add_le_add_right (max_le_max ih₀ ih₁) 1

/-- Pull a randomized decision tree on `ι₂` back along a 1-local Boolean map `spec`. -/
noncomputable def pullbackLocal (spec : ι₂ → Bool ⊕ (ι₁ × Bool))
    (μ : RandomizedDecisionTree ι₂ Bool) : RandomizedDecisionTree ι₁ Bool :=
  StdSimplex.map (pullbackLocalTree spec) μ

theorem depth_pullbackLocal_le (spec : ι₂ → Bool ⊕ (ι₁ × Bool))
    (μ : RandomizedDecisionTree ι₂ Bool) :
    (pullbackLocal spec μ).depth ≤ μ.depth := by
  rw [RandomizedDecisionTree.depth_le_iff]
  intro t ht
  obtain ⟨u, hu, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  exact (depth_pullbackLocalTree_le spec u).trans (RandomizedDecisionTree.depth_le_depth hu)

theorem acceptProb_pullbackLocal (spec : ι₂ → Bool ⊕ (ι₁ × Bool))
    (μ : RandomizedDecisionTree ι₂ Bool) (x : ι₁ → Bool) :
    acceptProb (pullbackLocal spec μ) x = acceptProb μ (evalLocalMap spec x) := by
  rw [acceptProb_eq_sum, acceptProb_eq_sum, pullbackLocal]
  dsimp only [StdSimplex.map]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [eval_pullbackLocalTree]

/-- Transport a randomized decision tree along an equivalence `e : ι₁ ≃ ι₂`. -/
noncomputable def equivRandomizedDecisionTree (e : ι₁ ≃ ι₂)
    (μ : RandomizedDecisionTree ι₂ Bool) : RandomizedDecisionTree ι₁ Bool :=
  pullbackLocal (fun j ↦ .inr (e.symm j, false)) μ

theorem depth_equivRandomizedDecisionTree_le (e : ι₁ ≃ ι₂)
    (μ : RandomizedDecisionTree ι₂ Bool) :
    (equivRandomizedDecisionTree e μ).depth ≤ μ.depth :=
  depth_pullbackLocal_le _ μ

theorem acceptProb_equivRandomizedDecisionTree (e : ι₁ ≃ ι₂)
    (μ : RandomizedDecisionTree ι₂ Bool) (x : ι₁ → Bool) :
    acceptProb (equivRandomizedDecisionTree e μ) x = acceptProb μ (x ∘ e.symm) := by
  rw [equivRandomizedDecisionTree, acceptProb_pullbackLocal]
  congr 1
  funext j
  simp [evalLocalMap]

theorem isOneSidedTester_equiv [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    {P : (ι₂ → Bool) → Prop} {ε : ℝ} {μ : RandomizedDecisionTree ι₂ Bool}
    (h : IsOneSidedTester P ε μ) :
    IsOneSidedTester (fun x ↦ P (x ∘ e.symm)) ε (equivRandomizedDecisionTree e μ) where
  complete x hx := by
    rw [acceptProb_equivRandomizedDecisionTree]
    exact h.complete _ hx
  sound x hx := by
    rw [acceptProb_equivRandomizedDecisionTree]
    refine h.sound _ ?_
    have hx' : IsFar (fun z ↦ P (z ∘ e.symm)) ε ((x ∘ e.symm) ∘ e) := by
      have heq : (x ∘ e.symm) ∘ e = x := by funext i; simp
      simpa [heq] using hx
    exact (isFar_comp_equiv e P ε (x ∘ e.symm)).mp hx'

theorem isTester_equiv [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    {P : (ι₂ → Bool) → Prop} {ε : ℝ} {μ : RandomizedDecisionTree ι₂ Bool}
    (h : IsTester P ε μ) :
    IsTester (fun x ↦ P (x ∘ e.symm)) ε (equivRandomizedDecisionTree e μ) where
  complete x hx := by
    rw [acceptProb_equivRandomizedDecisionTree]
    exact h.complete _ hx
  sound x hx := by
    rw [acceptProb_equivRandomizedDecisionTree]
    refine h.sound _ ?_
    have hx' : IsFar (fun z ↦ P (z ∘ e.symm)) ε ((x ∘ e.symm) ∘ e) := by
      have heq : (x ∘ e.symm) ∘ e = x := by funext i; simp
      simpa [heq] using hx
    exact (isFar_comp_equiv e P ε (x ∘ e.symm)).mp hx'

theorem isTolerantTester_equiv [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    {P : (ι₂ → Bool) → Prop} {ε δ : ℝ} {μ : RandomizedDecisionTree ι₂ Bool}
    (h : IsTolerantTester P ε δ μ) :
    IsTolerantTester (fun x ↦ P (x ∘ e.symm)) ε δ (equivRandomizedDecisionTree e μ) where
  complete := (isTester_equiv e h.toIsTester).complete
  sound := (isTester_equiv e h.toIsTester).sound
  tolerant x hx := by
    rw [acceptProb_equivRandomizedDecisionTree]
    refine h.tolerant _ ?_
    have hx' : IsClose (fun z ↦ P (z ∘ e.symm)) δ ((x ∘ e.symm) ∘ e) := by
      have heq : (x ∘ e.symm) ∘ e = x := by funext i; simp
      simpa [heq] using hx
    exact (isClose_comp_equiv e P δ (x ∘ e.symm)).mp hx'

end Pullback

section ExactTesting

/-- Any Boolean property on a finite domain `ι` has a 1-sided deterministic tester for every
`ε > 0`, making at most `Fintype.card ι` queries (by querying every coordinate). -/
theorem exists_oneSidedTester_of_fintype {ι : Type*} [Fintype ι]
    (P : (ι → Bool) → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RandomizedDecisionTree ι Bool, μ.depth ≤ Fintype.card ι ∧ IsOneSidedTester P ε μ := by
  classical
  obtain ⟨t, ht_comp, ht_depth⟩ :=
    DecisionTree.exists_computes (fun x : ι → Bool ↦ decide (P x))
  refine ⟨StdSimplex.single t, ?_, ?_⟩
  · simpa using ht_depth
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp [ht_comp x, hx]
    · have hnot : ¬ P x := by
        intro hPx
        have hle := hx x hPx
        rw [relHammingDist_self] at hle
        linarith
      simp [ht_comp x, hnot]

/-- An empty property on any finite domain admits a 0-query 1-sided tester for every `ε`. -/
theorem exists_oneSidedTester_empty {ι : Type*} [Fintype ι] (ε : ℝ) :
    ∃ μ : RandomizedDecisionTree ι Bool,
      μ.depth ≤ 0 ∧ IsOneSidedTester (fun _ : ι → Bool ↦ False) ε μ := by
  refine ⟨StdSimplex.single (.leaf false), by simp, ?_⟩
  exact ⟨fun _ h ↦ False.elim h, fun _ _ ↦ by simp⟩

end ExactTesting

section Averaging

/-- Easy direction of Yao's principle for `acceptProb`: the average acceptance probability of `μ`
over a finite set `S` is achieved (up to direction) by some tree in the support of `μ`. -/
theorem exists_tree_expect_error_le {ι α : Type*} [Fintype α] [Nonempty α]
    (μ : RandomizedDecisionTree ι Bool) (embed : α → ι → Bool) (target : α → Bool)
    {p : ℝ} (h : ∀ a : α, (if target a = true then 1 - acceptProb μ (embed a)
      else acceptProb μ (embed a)) ≤ p) :
    ∃ t ∈ μ.weights.support,
      (𝔼 a : α, if t.eval (embed a) = target a then (0 : ℝ) else 1) ≤ p := by
  classical
  have havg : (μ.weights.sum fun t w ↦
      w * (𝔼 a : α, if t.eval (embed a) = target a then (0 : ℝ) else 1)) ≤ p := by
    have hswap : (μ.weights.sum fun t w ↦
        w * (𝔼 a : α, if t.eval (embed a) = target a then (0 : ℝ) else 1)) =
        𝔼 a : α, (μ.weights.sum fun t w ↦
          w * if t.eval (embed a) = target a then (0 : ℝ) else 1) := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [Finsupp.sum]
      rw [Finset.sum_div]
      trans ∑ t ∈ μ.weights.support,
          ∑ a : α, μ.weights t * (if t.eval (embed a) = target a then (0 : ℝ) else 1) /
            (Fintype.card α : ℝ)
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_div]
    rw [hswap]
    have hle : ∀ a : α, (μ.weights.sum fun t w ↦
        w * if t.eval (embed a) = target a then (0 : ℝ) else 1) ≤ p := by
      intro a
      have ha := h a
      cases hta : target a with
      | true =>
        simp only [hta, ↓reduceIte] at ha ⊢
        have heq : 1 - acceptProb μ (embed a) =
            μ.weights.sum fun t w ↦ w * if t.eval (embed a) = true then 0 else 1 := by
          unfold acceptProb
          rw [sub_sub_cancel, RandomizedDecisionTree.errorProb_eq_sum]
        linarith
      | false =>
        simp only [hta, Bool.false_eq_true, ↓reduceIte] at ha ⊢
        have heq : acceptProb μ (embed a) =
            μ.weights.sum fun t w ↦ w * if t.eval (embed a) = false then 0 else 1 := by
          rw [acceptProb_eq_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          cases ht : t.eval (embed a) <;> simp [ht]
        linarith
    calc 𝔼 a : α, (μ.weights.sum fun t w ↦
            w * if t.eval (embed a) = target a then (0 : ℝ) else 1)
        ≤ 𝔼 _a : α, p := Finset.expect_le_expect fun a _ ↦ hle a
      _ = p := Fintype.expect_const p
  obtain ⟨t, ht, htle⟩ := StdSimplex.exists_mem_support_le_sum_mul μ
    (fun t ↦ 𝔼 a : α, if t.eval (embed a) = target a then (0 : ℝ) else 1)
  exact ⟨t, ht, htle.trans havg⟩

end Averaging

end CslibFrontier.PropertyTesting.Tolerant
