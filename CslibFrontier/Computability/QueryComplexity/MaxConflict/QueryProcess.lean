module

public import CslibFrontier.Computability.QueryComplexity.MaxConflict.ConflictComplexity
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Query-Tree Simulation Process

Defines simplex mixing and i.i.d. product combinators (`simplexExpect`, `simplexMix2`,
`simplexMix3`, `simplexBind`, `simplexIID`) together with a randomized simulation process on a
decision tree for `f ∘ g^n` against a family of consistent distribution pairs. Establishes the
exact leaf-reach probability identity and full-tree characterizations.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace CslibFrontier.Computability.QueryComplexity.MaxConflict

/-! ### Convex combinations, monadic bind, and product distributions on `StdSimplex ℝ` -/

/-- Expectation of `g : α → ℝ` under a finitely supported distribution `μ : StdSimplex ℝ α`. -/
@[expose] noncomputable def simplexExpect {α : Type*} (μ : StdSimplex ℝ α) (g : α → ℝ) : ℝ :=
  μ.weights.sum fun a w => w * g a

theorem simplexExpect_single {α : Type*} (a : α) (g : α → ℝ) :
    simplexExpect (StdSimplex.single a) g = g a := by
  simp [simplexExpect]

theorem simplexExpect_congr {α : Type*} (μ : StdSimplex ℝ α) {g₁ g₂ : α → ℝ}
    (h : ∀ a ∈ μ.weights.support, g₁ a = g₂ a) :
    simplexExpect μ g₁ = simplexExpect μ g₂ := by
  unfold simplexExpect Finsupp.sum
  exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [h a ha]

theorem simplexExpect_mono {α : Type*} (μ : StdSimplex ℝ α) {g₁ g₂ : α → ℝ}
    (h : ∀ a ∈ μ.weights.support, g₁ a ≤ g₂ a) :
    simplexExpect μ g₁ ≤ simplexExpect μ g₂ := by
  unfold simplexExpect Finsupp.sum
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.weights_nonneg a)

theorem simplexExpect_const {α : Type*} (μ : StdSimplex ℝ α) (c : ℝ) :
    simplexExpect μ (fun _ => c) = c := by
  unfold simplexExpect
  rw [← Finsupp.sum_mul, μ.total, one_mul]

theorem simplexExpect_add {α : Type*} (μ : StdSimplex ℝ α) (g₁ g₂ : α → ℝ) :
    simplexExpect μ (fun a => g₁ a + g₂ a) = simplexExpect μ g₁ + simplexExpect μ g₂ := by
  unfold simplexExpect Finsupp.sum
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem simplexExpect_mul_const {α : Type*} (μ : StdSimplex ℝ α) (c : ℝ) (g : α → ℝ) :
    simplexExpect μ (fun a => c * g a) = c * simplexExpect μ g := by
  unfold simplexExpect Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem simplexExpect_nonneg {α : Type*} (μ : StdSimplex ℝ α) {g : α → ℝ}
    (hg : ∀ a ∈ μ.weights.support, 0 ≤ g a) : 0 ≤ simplexExpect μ g := by
  unfold simplexExpect Finsupp.sum
  exact Finset.sum_nonneg fun a ha => mul_nonneg (μ.weights_nonneg a) (hg a ha)

theorem simplexExpect_map {α β : Type*} (μ : StdSimplex ℝ α) (f : α → β) (g : β → ℝ) :
    simplexExpect (μ.map f) g = simplexExpect μ (g ∘ f) := by
  unfold simplexExpect
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  rfl

/-- Two-way convex mixture of finitely supported distributions. -/
@[expose] noncomputable def simplexMix2 {α : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₀ μ₁ : StdSimplex ℝ α) : StdSimplex ℝ α where
  weights := p • μ₀.weights + (1 - p) • μ₁.weights
  nonneg a := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have := μ₀.weights_nonneg a
    have := μ₁.weights_nonneg a
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  total := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, μ₀.total, μ₁.total]
    ring

theorem simplexExpect_mix2 {α : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₀ μ₁ : StdSimplex ℝ α) (g : α → ℝ) :
    simplexExpect (simplexMix2 p hp0 hp1 μ₀ μ₁) g =
      p * simplexExpect μ₀ g + (1 - p) * simplexExpect μ₁ g := by
  unfold simplexExpect simplexMix2
  dsimp only
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]

theorem mem_support_mix2 {α : Type*} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    {μ₀ μ₁ : StdSimplex ℝ α} {a : α}
    (ha : a ∈ (simplexMix2 p hp0 hp1 μ₀ μ₁).weights.support) :
    a ∈ μ₀.weights.support ∨ a ∈ μ₁.weights.support := by
  classical
  have hmem := Finsupp.support_add ha
  rcases Finset.mem_union.mp hmem with h0 | h1
  · exact Or.inl (Finsupp.support_smul h0)
  · exact Or.inr (Finsupp.support_smul h1)

/-- Three-way convex mixture of finitely supported distributions. -/
@[expose] noncomputable def simplexMix3 {α : Type*} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hsum : a + b + c = 1) (μ₀ μ₁ μ₂ : StdSimplex ℝ α) : StdSimplex ℝ α where
  weights := a • μ₀.weights + b • μ₁.weights + c • μ₂.weights
  nonneg x := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have := μ₀.weights_nonneg x
    have := μ₁.weights_nonneg x
    have := μ₂.weights_nonneg x
    positivity
  total := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl),
      Finsupp.sum_smul_index' (fun _ => rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, μ₀.total, μ₁.total, μ₂.total]
    linarith

theorem simplexExpect_mix3 {α : Type*} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (μ₀ μ₁ μ₂ : StdSimplex ℝ α) (g : α → ℝ) :
    simplexExpect (simplexMix3 a b c ha hb hc hsum μ₀ μ₁ μ₂) g =
      a * simplexExpect μ₀ g + b * simplexExpect μ₁ g + c * simplexExpect μ₂ g := by
  unfold simplexExpect simplexMix3
  dsimp only
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _),
    Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]

theorem mem_support_mix3 {α : Type*} {a b c : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} {hc : 0 ≤ c}
    {hsum : a + b + c = 1} {μ₀ μ₁ μ₂ : StdSimplex ℝ α} {x : α}
    (hx : x ∈ (simplexMix3 a b c ha hb hc hsum μ₀ μ₁ μ₂).weights.support) :
    x ∈ μ₀.weights.support ∨ x ∈ μ₁.weights.support ∨ x ∈ μ₂.weights.support := by
  classical
  have h1 := Finsupp.support_add hx
  rcases Finset.mem_union.mp h1 with h01 | h2
  · rcases Finset.mem_union.mp (Finsupp.support_add h01) with h0 | h1
    · exact Or.inl (Finsupp.support_smul h0)
    · exact Or.inr (Or.inl (Finsupp.support_smul h1))
  · exact Or.inr (Or.inr (Finsupp.support_smul h2))

/-- Monadic bind on `StdSimplex ℝ`. -/
@[expose] noncomputable def simplexBind {α β : Type*} (μ : StdSimplex ℝ α)
    (f : α → StdSimplex ℝ β) : StdSimplex ℝ β where
  weights := μ.weights.sum fun a w => w • (f a).weights
  nonneg b := by
    change (0 : ℝ) ≤ (μ.weights.sum fun a w => w • (f a).weights) b
    rw [Finsupp.sum_apply]
    exact Finset.sum_nonneg fun a _ => by
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (μ.weights_nonneg a) ((f a).weights_nonneg b)
  total := by
    rw [Finsupp.sum_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    calc μ.weights.sum (fun a w => (w • (f a).weights).sum fun _ r => r)
        = μ.weights.sum (fun a w => w * (f a).weights.sum fun _ r => r) := by
          refine Finsupp.sum_congr fun a _ => ?_
          rw [Finsupp.sum_smul_index' (fun _ => rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum]
      _ = μ.weights.sum (fun _ w => w) := by
          refine Finsupp.sum_congr fun a _ => by rw [(f a).total, mul_one]
      _ = 1 := μ.total

theorem simplexExpect_bind {α β : Type*} (μ : StdSimplex ℝ α) (f : α → StdSimplex ℝ β)
    (g : β → ℝ) :
    simplexExpect (simplexBind μ f) g = simplexExpect μ fun a => simplexExpect (f a) g := by
  unfold simplexExpect simplexBind
  dsimp only
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]

theorem mem_support_bind {α β : Type*} {μ : StdSimplex ℝ α} {f : α → StdSimplex ℝ β} {b : β}
    (hb : b ∈ (simplexBind μ f).weights.support) :
    ∃ a ∈ μ.weights.support, b ∈ (f a).weights.support := by
  have hne : (simplexBind μ f).weights b ≠ 0 := Finsupp.mem_support_iff.mp hb
  dsimp only [simplexBind] at hne
  rw [Finsupp.sum_apply] at hne
  obtain ⟨a, ha, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hterm
  exact ⟨a, ha, Finsupp.mem_support_iff.mpr hterm.2⟩

/-- Product of `t` independent copies of `μ : StdSimplex ℝ α`, defined recursively on `t`. -/
@[expose] noncomputable def simplexIID {α : Type*} (μ : StdSimplex ℝ α) :
    ∀ t : ℕ, StdSimplex ℝ (Fin t → α)
  | 0 => StdSimplex.single Fin.elim0
  | t + 1 =>
    simplexBind μ fun a => (simplexIID μ t).map fun rest => Fin.cons a rest

theorem mem_support_simplexIID {α : Type*} {μ : StdSimplex ℝ α} :
    ∀ {t : ℕ} {v : Fin t → α}, v ∈ (simplexIID μ t).weights.support →
      ∀ i : Fin t, v i ∈ μ.weights.support
  | 0, _, _, i => i.elim0
  | t + 1, v, hv, i => by
    obtain ⟨a, ha, hrest⟩ := mem_support_bind hv
    obtain ⟨w, hw, rfl⟩ := StdSimplex.exists_of_mem_support_map hrest
    refine Fin.cases ?_ ?_ i
    · simpa using ha
    · intro j
      simpa using mem_support_simplexIID hw j

/-- Updating a single coordinate `i₀` in `simplexIID μ t` can be factored out as an independent
draw from `μ` paired with `simplexIID μ t`. -/
theorem simplexExpect_simplexIID_update {α : Type*} (μ : StdSimplex ℝ α) :
    ∀ {t : ℕ} (i₀ : Fin t) (g : (Fin t → α) → ℝ),
      simplexExpect (simplexIID μ t) g =
        simplexExpect (simplexIID μ t) fun v =>
          simplexExpect μ fun a => g (Function.update v i₀ a)
  | 0, i₀, _ => i₀.elim0
  | t + 1, i₀, g => by
    refine Fin.cases ?_ ?_ i₀
    · simp only [simplexIID, simplexExpect_bind, simplexExpect_map, Function.comp_def]
      have hupd (a : α) (w : Fin t → α) (b : α) :
          Function.update (Fin.cons a w : Fin (t + 1) → α) 0 b =
            (Fin.cons b w : Fin (t + 1) → α) := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp
      simp_rw [hupd]
      rw [simplexExpect_const]
      unfold simplexExpect Finsupp.sum
      dsimp only
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => by ring
    · intro j₀
      simp only [simplexIID, simplexExpect_bind, simplexExpect_map, Function.comp_def]
      have hupd (a : α) (w : Fin t → α) (b : α) :
          Function.update (Fin.cons a w : Fin (t + 1) → α) j₀.succ b =
            (Fin.cons a (Function.update w j₀ b) : Fin (t + 1) → α) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]; simp
        · intro k
          by_cases hk : k = j₀
          · subst hk; simp
          · simp [hk, Fin.succ_inj]
      simp_rw [hupd]
      refine simplexExpect_congr μ fun a _ => ?_
      exact simplexExpect_simplexIID_update μ j₀ fun w => g (Fin.cons a w)

/-! ### the query complexity definitions: The query process `P(B, Q)`  -/

/-- Outcome trace of running the randomized simulation process `P(B, Q)`:
- `output : S` is the label of the leaf reached in `B`;
- `path : List Bool` is the sequence of branches followed from the root of `B` to that leaf;
- `queried : Fin t → Bool` records the final values of `QUERY_1, ..., QUERY_t`;
- `counts : Fin t → ℕ` records the final values of `N_1, ..., N_t`. -/
structure ProcessOutcome (t : ℕ) (S : Type*) where
  /-- Leaf label reached by `B`. -/
  output : S
  /-- Root-to-leaf path taken in `B`. -/
  path : List Bool
  /-- Whether each outer coordinate `z_k` was queried. -/
  queried : Fin t → Bool
  /-- Number of simulated queries to `x_k` before (and including) querying `z_k`. -/
  counts : Fin t → ℕ

/-- Prepend branch `b` to the recorded path of a `ProcessOutcome`. -/
@[expose] def ProcessOutcome.consPath {t : ℕ} {S : Type*} (b : Bool)
    (o : ProcessOutcome t S) : ProcessOutcome t S :=
  { o with path := b :: o.path }

/-- Randomized simulation process `P(B, μs)` for a fixed tuple `μs : Fin t → DistPair m` of
distribution pairs, starting from state `(queried, counts)` on outer input `z : Fin t → Bool`. -/
@[expose] noncomputable def queryProcessFixed {t m : ℕ} {S : Type*} :
    DecisionTree (Fin t × Fin m) S → (Fin t → Bool) → (Fin t → DistPair m) →
      (Fin t → Bool) → (Fin t → ℕ) → StdSimplex ℝ (ProcessOutcome t S)
  | .leaf s, _, _, queried, counts =>
    StdSimplex.single ⟨s, [], queried, counts⟩
  | .node (i, j) t₀ t₁, z, μs, queried, counts =>
    let p₀ := coordProb (μs i).1 j false
    let p₁ := coordProb (μs i).2 j false
    let μs₀ := Function.update μs i (condPairOr (μs i) j false)
    let μs₁ := Function.update μs i (condPairOr (μs i) j true)
    if queried i then
      let p := if z i then p₁ else p₀
      have hp0 : 0 ≤ p := by
        dsimp only [p]; split_ifs <;> exact coordProb_nonneg _ _ _
      have hp1 : p ≤ 1 := by
        dsimp only [p]; split_ifs <;> exact coordProb_le_one _ _ _
      simplexMix2 p hp0 hp1
        ((queryProcessFixed t₀ z μs₀ queried counts).map (ProcessOutcome.consPath false))
        ((queryProcessFixed t₁ z μs₁ queried counts).map (ProcessOutcome.consPath true))
    else
      let counts' := Function.update counts i (counts i + 1)
      let queried' := Function.update queried i true
      let w₀ := min p₀ p₁
      let w₁ := min (1 - p₀) (1 - p₁)
      let Δ := |p₀ - p₁|
      have hw₀ : 0 ≤ w₀ := le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have hw₁ : 0 ≤ w₁ :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      have hΔ : 0 ≤ Δ := abs_nonneg _
      have hsum : w₀ + w₁ + Δ = 1 := by
        linarith [abs_sub_add_min_add_min_one_sub p₀ p₁]
      let conflictBranch :=
        if (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁) then
          (queryProcessFixed t₀ z μs₀ queried' counts').map (ProcessOutcome.consPath false)
        else
          (queryProcessFixed t₁ z μs₁ queried' counts').map (ProcessOutcome.consPath true)
      simplexMix3 w₀ w₁ Δ hw₀ hw₁ hΔ hsum
        ((queryProcessFixed t₀ z μs₀ queried counts').map (ProcessOutcome.consPath false))
        ((queryProcessFixed t₁ z μs₁ queried counts').map (ProcessOutcome.consPath true))
        conflictBranch

/-- Definition: independently sample `μs ~ Q^t`, initialize
`QUERY_k = false`, `N_k = 0`, and run `queryProcessFixed B z μs`. -/
@[expose] noncomputable def queryProcess {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (Q : DistPairFamily m) (z : Fin t → Bool) :
    StdSimplex ℝ (ProcessOutcome t S) :=
  simplexBind (simplexIID Q t) fun μs =>
    queryProcessFixed B z μs (fun _ => false) (fun _ => 0)

/-! ### Exact simulation of leaf and vertex reach probabilities -/

/-- The root-to-leaf branch path followed by input `x` in decision tree `B`. -/
@[expose] def treePath {ι S : Type*} : DecisionTree ι S → (ι → Bool) → List Bool
  | .leaf _, _ => []
  | .node q t₀ t₁, x => x q :: cond (x q) (treePath t₁ x) (treePath t₀ x)

/-- Product-distribution marginalization step: splitting a product distribution over `Fin t`
on coordinate `(i, j)` agrees with conditioning the `i`-th coordinate distribution. -/
private theorem gammaFixed_split {t m : ℕ} (μs : Fin t → DistPair m) (z : Fin t → Bool)
    (i : Fin t) (j : Fin m) (F : (Fin t × Fin m → Bool) → ℝ) :
    let p := if z i then coordProb (μs i).2 j false else coordProb (μs i).1 j false
    let μs₀ := Function.update μs i (condPairOr (μs i) j false)
    let μs₁ := Function.update μs i (condPairOr (μs i) j true)
    (∑ x : Fin t × Fin m → Bool, (gammaFixed μs z x).toReal * F x) =
      p * (∑ x : Fin t × Fin m → Bool, (gammaFixed μs₀ z x).toReal * F x) +
      (1 - p) * (∑ x : Fin t × Fin m → Bool, (gammaFixed μs₁ z x).toReal * F x) := by
  classical
  intro p μs₀ μs₁
  let ν : Fin t → PMF (Fin m → Bool) := fun k => if z k then (μs k).2 else (μs k).1
  let ν₀ : Fin t → PMF (Fin m → Bool) := fun k => if z k then (μs₀ k).2 else (μs₀ k).1
  let ν₁ : Fin t → PMF (Fin m → Bool) := fun k => if z k then (μs₁ k).2 else (μs₁ k).1
  have hν_eq (μs' : Fin t → DistPair m) (ν' : Fin t → PMF (Fin m → Bool))
      (hν' : ∀ k, ν' k = if z k then (μs' k).2 else (μs' k).1) :
      (∑ x : Fin t × Fin m → Bool, (gammaFixed μs' z x).toReal * F x) =
        ∑ y : Fin t → Fin m → Bool, (PMF.pi ν' y).toReal * F (Function.uncurry y) := by
    have hmap : gammaFixed μs' z = (PMF.pi ν').map Function.uncurry := by
      unfold gammaFixed
      congr 1
      ext y
      simp [PMF.pi_apply, hν']
    rw [hmap]
    -- Use equivalence `Equiv.curry` to reindex the sum
    have hbij : ∀ y : Fin t → Fin m → Bool,
        ((PMF.pi ν').map Function.uncurry (Function.uncurry y)).toReal = (PMF.pi ν' y).toReal := by
      intro y
      rw [PMF.map_apply]
      rw [tsum_eq_single y]
      · simp
      · intro y' hy'
        have hne : Function.uncurry y ≠ Function.uncurry y' := fun h =>
          hy' (Function.uncurry_injective h.symm)
        simp [hne]
    calc ∑ x : Fin t × Fin m → Bool, (((PMF.pi ν').map Function.uncurry) x).toReal * F x
        = ∑ y : Fin t → Fin m → Bool,
            (((PMF.pi ν').map Function.uncurry) (Function.uncurry y)).toReal *
              F (Function.uncurry y) := by
          exact ((Equiv.curry (Fin t) (Fin m) Bool).symm.sum_comp fun x =>
            (((PMF.pi ν').map Function.uncurry) x).toReal * F x).symm
      _ = ∑ y : Fin t → Fin m → Bool, (PMF.pi ν' y).toReal * F (Function.uncurry y) := by
          refine Finset.sum_congr rfl fun y _ => by rw [hbij y]
  rw [hν_eq μs ν (fun _ => rfl), hν_eq μs₀ ν₀ (fun _ => rfl), hν_eq μs₁ ν₁ (fun _ => rfl)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpi (ν' : Fin t → PMF (Fin m → Bool)) :
      (PMF.pi ν' y).toReal = ∏ k : Fin t, (ν' k (y k)).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [hpi ν, hpi ν₀, hpi ν₁]
  have hrest_eq (ν' : Fin t → PMF (Fin m → Bool)) (hneq : ∀ k, k ≠ i → ν' k = ν k) :
      ∏ k : Fin t, (ν' k (y k)).toReal =
        (ν' i (y i)).toReal * ∏ k ∈ Finset.univ.erase i, (ν k (y k)).toReal := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (ν' k (y k)).toReal) (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hneq k (Finset.ne_of_mem_erase hk)]
  have hν₀_ne : ∀ k, k ≠ i → ν₀ k = ν k := by
    intro k hk; simp [ν₀, ν, μs₀, hk]
  have hν₁_ne : ∀ k, k ≠ i → ν₁ k = ν k := by
    intro k hk; simp [ν₁, ν, μs₁, hk]
  rw [hrest_eq ν (fun _ _ => rfl), hrest_eq ν₀ hν₀_ne, hrest_eq ν₁ hν₁_ne]
  have hp_eq : p = coordProb (ν i) j false := by
    dsimp only [p, ν]; split_ifs <;> rfl
  have h1p_eq : 1 - p = coordProb (ν i) j true := by
    rw [hp_eq, coordProb_true_eq_one_sub]
  have hν₀_i : ν₀ i = condCoordOr (ν i) j false := by
    dsimp only [ν₀, ν, μs₀]
    rw [Function.update_self]
    cases z i <;> rfl
  have hν₁_i : ν₁ i = condCoordOr (ν i) j true := by
    dsimp only [ν₁, ν, μs₁]
    rw [Function.update_self]
    cases z i <;> rfl
  have hcoord_split (μ : PMF (Fin m → Bool)) (u : Fin m → Bool) :
      coordProb μ j false * (condCoordOr μ j false u).toReal +
        coordProb μ j true * (condCoordOr μ j true u).toReal = (μ u).toReal := by
    have hside (b : Bool) :
        coordProb μ j b * (condCoordOr μ j b u).toReal =
          if u j = b then (μ u).toReal else 0 := by
      by_cases hpos : 0 < coordProb μ j b
      · have hpos' : 0 < pmfMass μ (fun x => x j = b) := hpos
        rw [condCoordOr, dite_eq_left hpos, condPMF_apply_toReal _ _ hpos' u]
        by_cases hub : u j = b
        · simp only [hub, ↓reduceIte]
          exact mul_div_cancel₀ _ hpos'.ne'
        · simp [hub]
      · have h0 : coordProb μ j b = 0 := le_antisymm (not_lt.mp hpos) (coordProb_nonneg _ _ _)
        rw [h0, zero_mul]
        by_cases hub : u j = b
        · simp only [hub, ↓reduceIte]
          have hle : (μ u).toReal ≤ coordProb μ j b := by
            unfold coordProb pmfMass
            calc (μ u).toReal = (if u j = b then (μ u).toReal else 0) := by simp [hub]
              _ ≤ ∑ w : Fin m → Bool, if w j = b then (μ w).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun w => if w j = b then (μ w).toReal else 0)
                  (fun w _ => by split_ifs <;> positivity) (Finset.mem_univ u)
          exact (le_antisymm (hle.trans_eq h0) ENNReal.toReal_nonneg).symm
        · simp [hub]
    rw [hside false, hside true]
    cases u j <;> simp
  have hstep := hcoord_split (ν i) (y i)
  rw [← hp_eq, ← h1p_eq, ← hν₀_i, ← hν₁_i] at hstep
  have hmul : (p * (ν₀ i (y i)).toReal + (1 - p) * (ν₁ i (y i)).toReal) *
      (∏ k ∈ Finset.univ.erase i, (ν k (y k)).toReal) * F (Function.uncurry y) =
      (ν i (y i)).toReal * (∏ k ∈ Finset.univ.erase i, (ν k (y k)).toReal) *
        F (Function.uncurry y) := by
    rw [hstep]
  linarith

/-- For any fixed `μs`, the joint distribution of `(output, path)` produced by
`queryProcessFixed B z μs` is identical to running `B` on `x ~ gammaFixed μs z`. -/
theorem queryProcessFixed_expect_outPath {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (z : Fin t → Bool) (μs : Fin t → DistPair m)
    (queried : Fin t → Bool) (counts : Fin t → ℕ) (G : S → List Bool → ℝ) :
    simplexExpect (queryProcessFixed B z μs queried counts) (fun o => G o.output o.path) =
      ∑ x : Fin t × Fin m → Bool, (gammaFixed μs z x).toReal * G (B.eval x) (treePath B x) := by
  induction B generalizing μs queried counts G with
  | leaf s =>
    simp only [queryProcessFixed, simplexExpect_single, DecisionTree.eval_leaf, treePath]
    rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    set p₀ := coordProb (μs i).1 j false
    set p₁ := coordProb (μs i).2 j false
    set p := if z i then p₁ else p₀
    set μs₀ := Function.update μs i (condPairOr (μs i) j false)
    set μs₁ := Function.update μs i (condPairOr (μs i) j true)
    have hsplit := gammaFixed_split μs z i j (fun x =>
      G ((DecisionTree.node (i, j) t₀ t₁).eval x) (treePath (.node (i, j) t₀ t₁) x))
    -- On `μs₀`, `x (i, j) = false` whenever `p > 0`
    have hbranch₀ :
        p * (∑ x : Fin t × Fin m → Bool,
            (gammaFixed μs₀ z x).toReal *
              G ((DecisionTree.node (i, j) t₀ t₁).eval x) (treePath (.node (i, j) t₀ t₁) x)) =
        p * (∑ x : Fin t × Fin m → Bool,
            (gammaFixed μs₀ z x).toReal * G (t₀.eval x) (false :: treePath t₀ x)) := by
      rcases eq_or_lt_of_le (show 0 ≤ p by
          dsimp only [p]; split_ifs <;> exact coordProb_nonneg _ _ _) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmem : x ∈ (gammaFixed μs₀ z).support
        · -- `x (i, j) = false`
          have hxij : x (i, j) = false := by
            unfold gammaFixed at hmem
            obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
            have hyi := (PMF.mem_support_pi_iff _ _).mp hy i
            have hcond : 0 < coordProb (if z i then (μs i).2 else (μs i).1) j false := by
              cases hzi : z i <;> simpa [p, hzi] using hpos
            have hyi' :
                y i ∈ (condCoordOr (if z i then (μs i).2 else (μs i).1) j false).support := by
              cases hzi : z i <;> simpa [μs₀, condPairOr, hzi] using hyi
            exact (condCoordOr_support_subset _ j false hcond hyi').2
          simp [DecisionTree.eval_node, treePath, hxij]
        · have hzero : gammaFixed μs₀ z x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
          simp [hzero]
    have hbranch₁ :
        (1 - p) * (∑ x : Fin t × Fin m → Bool,
            (gammaFixed μs₁ z x).toReal *
              G ((DecisionTree.node (i, j) t₀ t₁).eval x) (treePath (.node (i, j) t₀ t₁) x)) =
        (1 - p) * (∑ x : Fin t × Fin m → Bool,
            (gammaFixed μs₁ z x).toReal * G (t₁.eval x) (true :: treePath t₁ x)) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - p by
          have : p ≤ 1 := by dsimp only [p]; split_ifs <;> exact coordProb_le_one _ _ _
          linarith) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmem : x ∈ (gammaFixed μs₁ z).support
        · have hxij : x (i, j) = true := by
            unfold gammaFixed at hmem
            obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
            have hyi := (PMF.mem_support_pi_iff _ _).mp hy i
            have hcond : 0 < coordProb (if z i then (μs i).2 else (μs i).1) j true := by
              rw [coordProb_true_eq_one_sub]
              cases hzi : z i <;> simpa [p, hzi] using hpos
            have hyi' :
                y i ∈ (condCoordOr (if z i then (μs i).2 else (μs i).1) j true).support := by
              cases hzi : z i <;> simpa [μs₁, condPairOr, hzi] using hyi
            exact (condCoordOr_support_subset _ j true hcond hyi').2
          simp [DecisionTree.eval_node, treePath, hxij]
        · have hzero : gammaFixed μs₁ z x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
          simp [hzero]
    rw [hsplit, hbranch₀, hbranch₁]
    simp only [queryProcessFixed]
    by_cases hq : queried i = true
    · rw [ite_eq_left hq]
      rw [simplexExpect_mix2, simplexExpect_map, simplexExpect_map]
      have h0 := ih₀ μs₀ queried counts (fun s path => G s (false :: path))
      have h1 := ih₁ μs₁ queried counts (fun s path => G s (true :: path))
      simpa [Function.comp_def, ProcessOutcome.consPath, p, p₀, p₁, μs₀, μs₁] using
        congrArg₂ (fun a b => p * a + (1 - p) * b) h0 h1
    · rw [ite_eq_right hq]
      rw [simplexExpect_mix3, simplexExpect_map, simplexExpect_map]
      set counts' := Function.update counts i (counts i + 1)
      set queried' := Function.update queried i true
      set E₀ := ∑ x : Fin t × Fin m → Bool,
        (gammaFixed μs₀ z x).toReal * G (t₀.eval x) (false :: treePath t₀ x)
      set E₁ := ∑ x : Fin t × Fin m → Bool,
        (gammaFixed μs₁ z x).toReal * G (t₁.eval x) (true :: treePath t₁ x)
      have h0a : simplexExpect (queryProcessFixed t₀ z μs₀ queried counts')
          (fun o => G o.output (false :: o.path)) = E₀ :=
        ih₀ μs₀ queried counts' (fun s path => G s (false :: path))
      have h1a : simplexExpect (queryProcessFixed t₁ z μs₁ queried counts')
          (fun o => G o.output (true :: o.path)) = E₁ :=
        ih₁ μs₁ queried counts' (fun s path => G s (true :: path))
      have h0b : simplexExpect (queryProcessFixed t₀ z μs₀ queried' counts')
          (fun o => G o.output (false :: o.path)) = E₀ :=
        ih₀ μs₀ queried' counts' (fun s path => G s (false :: path))
      have h1b : simplexExpect (queryProcessFixed t₁ z μs₁ queried' counts')
          (fun o => G o.output (true :: o.path)) = E₁ :=
        ih₁ μs₁ queried' counts' (fun s path => G s (true :: path))
      by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
      · rw [ite_eq_left hge, simplexExpect_map]
        change min p₀ p₁ * simplexExpect (queryProcessFixed t₀ z μs₀ queried counts')
            (fun o => G o.output (false :: o.path)) +
            min (1 - p₀) (1 - p₁) * simplexExpect (queryProcessFixed t₁ z μs₁ queried counts')
              (fun o => G o.output (true :: o.path)) +
            |p₀ - p₁| * simplexExpect (queryProcessFixed t₀ z μs₀ queried' counts')
              (fun o => G o.output (false :: o.path)) = p * E₀ + (1 - p) * E₁
        rw [h0a, h1a, h0b]
        cases hzi : z i
        · simp only [hzi, Bool.false_eq_true, ↓reduceIte, ge_iff_le] at hge
          have hp_eq : p = p₀ := by simp [p, hzi]
          rw [hp_eq, min_eq_right hge, min_eq_left (by linarith), abs_of_nonneg (by linarith)]
          ring
        · simp only [hzi, ↓reduceIte, ge_iff_le] at hge
          have hp_eq : p = p₁ := by simp [p, hzi]
          rw [hp_eq, min_eq_left hge, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
          ring
      · rw [ite_eq_right hge, simplexExpect_map]
        push Not at hge
        change min p₀ p₁ * simplexExpect (queryProcessFixed t₀ z μs₀ queried counts')
            (fun o => G o.output (false :: o.path)) +
            min (1 - p₀) (1 - p₁) * simplexExpect (queryProcessFixed t₁ z μs₁ queried counts')
              (fun o => G o.output (true :: o.path)) +
            |p₀ - p₁| * simplexExpect (queryProcessFixed t₁ z μs₁ queried' counts')
              (fun o => G o.output (true :: o.path)) = p * E₀ + (1 - p) * E₁
        rw [h0a, h1a, h1b]
        cases hzi : z i
        · simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hge
          have hp_eq : p = p₀ := by simp [p, hzi]
          rw [hp_eq, min_eq_left hge.le, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
          ring
        · simp only [hzi, ↓reduceIte] at hge
          have hp_eq : p = p₁ := by simp [p, hzi]
          rw [hp_eq, min_eq_right hge.le, min_eq_left (by linarith), abs_of_nonneg (by linarith)]
          ring

/-- Averaging `gammaFixed μs z` over `μs ~ simplexIID Q t` equals `gammaOfZ Q z`. -/
theorem simplexExpect_gammaFixed_eq_gammaOfZ {t m : ℕ} (Q : DistPairFamily m) (z : Fin t → Bool)
    (F : (Fin t × Fin m → Bool) → ℝ) :
    simplexExpect (simplexIID Q t) (fun μs =>
        ∑ x : Fin t × Fin m → Bool, (gammaFixed μs z x).toReal * F x) =
      ∑ x : Fin t × Fin m → Bool, (gammaOfZ Q z x).toReal * F x := by
  classical
  -- Rewrite both sides in curried coordinates `y : Fin t → Fin m → Bool`
  let singleDist (b : Bool) : PMF (Fin m → Bool) :=
    (PMF.ofFintype (fun p : Q.weights.support => ENNReal.ofReal (Q.weights p.1)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => Q.weights_nonneg p.1]
      have hsum : (∑ p : Q.weights.support, Q.weights p.1) = 1 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x => Q.weights x)]
        exact Q.total
      rw [hsum, ENNReal.ofReal_one]).bind fun p => if b then p.1.2 else p.1.1
  have hsingle (b : Bool) (u : Fin m → Bool) :
      (singleDist b u).toReal =
        simplexExpect Q fun p => ((if b then p.2 else p.1) u).toReal := by
    dsimp only [singleDist]
    rw [PMF.bind_apply_toReal]
    calc ∑ p : Q.weights.support,
          ((PMF.ofFintype (fun q : Q.weights.support => ENNReal.ofReal (Q.weights q.1)) _)
              p).toReal *
            ((if b then p.1.2 else p.1.1) u).toReal
        = ∑ p : Q.weights.support, Q.weights p.1 * ((if b then p.1.2 else p.1.1) u).toReal := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (Q.weights_nonneg p.1)]
      _ = ∑ p ∈ Q.weights.support, Q.weights p * ((if b then p.2 else p.1) u).toReal := by
          rw [Finset.univ_eq_attach,
            Finset.sum_attach (f := fun p => Q.weights p * ((if b then p.2 else p.1) u).toReal)]
      _ = simplexExpect Q fun p => ((if b then p.2 else p.1) u).toReal := rfl
  have hcurried (d : PMF (Fin t → Fin m → Bool)) :
      (∑ x : Fin t × Fin m → Bool, (d.map Function.uncurry x).toReal * F x) =
        ∑ y : Fin t → Fin m → Bool, (d y).toReal * F (Function.uncurry y) := by
    have hbij (y : Fin t → Fin m → Bool) :
        (d.map Function.uncurry (Function.uncurry y)).toReal = (d y).toReal := by
      rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'
        have hne : Function.uncurry y ≠ Function.uncurry y' := fun h =>
          hy' (Function.uncurry_injective h.symm)
        simp [hne]
    calc ∑ x : Fin t × Fin m → Bool, (d.map Function.uncurry x).toReal * F x
        = ∑ y : Fin t → Fin m → Bool,
            (d.map Function.uncurry (Function.uncurry y)).toReal * F (Function.uncurry y) :=
          ((Equiv.curry (Fin t) (Fin m) Bool).symm.sum_comp fun x =>
            (d.map Function.uncurry x).toReal * F x).symm
      _ = ∑ y : Fin t → Fin m → Bool, (d y).toReal * F (Function.uncurry y) :=
          Finset.sum_congr rfl fun y _ => by rw [hbij y]
  have hLHS : simplexExpect (simplexIID Q t) (fun μs =>
        ∑ x : Fin t × Fin m → Bool, (gammaFixed μs z x).toReal * F x) =
      ∑ y : Fin t → Fin m → Bool,
        simplexExpect (simplexIID Q t) (fun μs =>
          ∏ k : Fin t, ((if z k then (μs k).2 else (μs k).1) (y k)).toReal) *
          F (Function.uncurry y) := by
    have h1 : ∀ μs, (∑ x : Fin t × Fin m → Bool, (gammaFixed μs z x).toReal * F x) =
        ∑ y : Fin t → Fin m → Bool,
          (∏ k : Fin t, ((if z k then (μs k).2 else (μs k).1) (y k)).toReal) *
            F (Function.uncurry y) := by
      intro μs
      unfold gammaFixed
      rw [hcurried]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [h1]
    unfold simplexExpect Finsupp.sum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μs _ => by ring
  rw [hLHS]
  change _ = ∑ x : Fin t × Fin m → Bool,
    ((PMF.pi fun i : Fin t => singleDist (z i)).map Function.uncurry x).toReal * F x
  rw [hcurried]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hsingle]
  -- Prove by induction on `t` that expectation of product under `simplexIID Q t` equals product
  clear hLHS hcurried hsingle singleDist F
  induction t with
  | zero =>
    simp [simplexIID, simplexExpect_single]
  | succ t ih =>
    simp only [simplexIID, simplexExpect_bind, simplexExpect_map, Function.comp_def]
    have hstep (p : DistPair m) (rest : Fin t → DistPair m) :
        (∏ k : Fin (t + 1),
            ((if z k then ((Fin.cons p rest : Fin (t + 1) → DistPair m) k).2
              else ((Fin.cons p rest : Fin (t + 1) → DistPair m) k).1) (y k)).toReal) =
          ((if z 0 then p.2 else p.1) (y 0)).toReal *
            ∏ k : Fin t, ((if z k.succ then (rest k).2 else (rest k).1) (y k.succ)).toReal := by
      rw [Fin.prod_univ_succ]
      simp
    simp_rw [hstep, simplexExpect_mul_const]
    rw [ih (fun k => z k.succ) (fun k => y k.succ) (Finset.mem_univ _)]
    rw [Fin.prod_univ_succ]
    unfold simplexExpect Finsupp.sum
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring

/-- Main theorem: for every deterministic decision tree `B` on `({0,1}^m)^t`, every consistent
family `Q`, every `z ∈ {0,1}^t`, and every vertex `v` (specified as a branch path `v : List Bool`),
the probability `Pr[A_z(v, Q)]` that `P(B, Q)` on `z` reaches `v` equals the probability
`Pr[B_z(v, Q)]` that `B` on `x ~ γ_z(Q)` reaches `v`. -/
theorem queryProcess_reach_prob {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (Q : DistPairFamily m) (z : Fin t → Bool)
    (v : List Bool) :
    simplexExpect (queryProcess B Q z) (fun o => if v <+: o.path then (1 : ℝ) else 0) =
      ∑ x : Fin t × Fin m → Bool,
        (gammaOfZ Q z x).toReal * (if v <+: treePath B x then (1 : ℝ) else 0) := by
  unfold queryProcess
  rw [simplexExpect_bind]
  simp_rw [queryProcessFixed_expect_outPath B z _ _ _ (fun _ path => if v <+: path then 1 else 0)]
  exact simplexExpect_gammaFixed_eq_gammaOfZ Q z _

/-- Output distribution corollary: for any predicate `R : S → Prop`, the probability that
`P(B, Q)` on `z` outputs `s` satisfying `R s` equals `Pr_{x ~ γ_z(Q)}[R (B.eval x)]`. -/
theorem queryProcess_output_prob {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (Q : DistPairFamily m) (z : Fin t → Bool)
    (R : S → Prop) [DecidablePred R] :
    simplexExpect (queryProcess B Q z) (fun o => if R o.output then (1 : ℝ) else 0) =
      ∑ x : Fin t × Fin m → Bool,
        (gammaOfZ Q z x).toReal * (if R (B.eval x) then (1 : ℝ) else 0) := by
  unfold queryProcess
  rw [simplexExpect_bind]
  simp_rw [queryProcessFixed_expect_outPath B z _ _ _ (fun s _ => if R s then 1 else 0)]
  exact simplexExpect_gammaFixed_eq_gammaOfZ Q z _

/-! ### Relating `P(B, Q)` to max-conflict complexity and `FULL` trees -/

/-- Embed a 1-block decision tree `B : DecisionTree (Fin m) S` into `Fin 1 × Fin m`. -/
@[expose] def liftSingleBlock {m : ℕ} {S : Type*} (B : DecisionTree (Fin m) S) :
    DecisionTree (Fin 1 × Fin m) S :=
  B.mapQueries fun j => (0, j)

private theorem simplexExpect_map_consPath_queried {t : ℕ} {S : Type*} (b : Bool)
    (μ : StdSimplex ℝ (ProcessOutcome t S)) (i : Fin t) :
    simplexExpect (μ.map (ProcessOutcome.consPath b))
        (fun o => if o.queried i then (1 : ℝ) else 0) =
      simplexExpect μ (fun o => if o.queried i then (1 : ℝ) else 0) := by
  rw [simplexExpect_map]
  rfl

private theorem simplexExpect_map_consPath_counts {t : ℕ} {S : Type*} (b : Bool)
    (μ : StdSimplex ℝ (ProcessOutcome t S)) (i : Fin t) :
    simplexExpect (μ.map (ProcessOutcome.consPath b)) (fun o => (o.counts i : ℝ)) =
      simplexExpect μ (fun o => (o.counts i : ℝ)) := by
  rw [simplexExpect_map]
  rfl

/-- For `t = 1` and fixed pair `p`, the probability that `P(B, p)` queries `z_0` equals
`haltProb B p`, and the expected value of `N_0` equals `counts 0 + visitExp B p`. -/
theorem queryProcessFixed_single_stats {m : ℕ} {S : Type*} (B : DecisionTree (Fin m) S)
    (z : Fin 1 → Bool) (p : DistPair m) (n₀ : ℕ) :
    simplexExpect (queryProcessFixed (liftSingleBlock B) z (fun _ => p) (fun _ => false)
        (fun _ => n₀)) (fun o => if o.queried 0 then (1 : ℝ) else 0) = haltProb B p ∧
    simplexExpect (queryProcessFixed (liftSingleBlock B) z (fun _ => p) (fun _ => false)
        (fun _ => n₀)) (fun o => (o.counts 0 : ℝ)) = (n₀ : ℝ) + visitExp B p := by
  -- Helper: once `queried 0 = true`, `queried 0` stays `true` and `counts 0` stays constant
  have hstay : ∀ (U : DecisionTree (Fin m) S) (q : DistPair m) (c : ℕ),
      simplexExpect (queryProcessFixed (liftSingleBlock U) z (fun _ => q) (fun _ => true)
          (fun _ => c)) (fun o => if o.queried 0 then (1 : ℝ) else 0) = 1 ∧
      simplexExpect (queryProcessFixed (liftSingleBlock U) z (fun _ => q) (fun _ => true)
          (fun _ => c)) (fun o => (o.counts 0 : ℝ)) = (c : ℝ) := by
    intro U
    induction U with
    | leaf s =>
      intro q c
      simp [liftSingleBlock, DecisionTree.mapQueries, queryProcessFixed, simplexExpect_single]
    | node j t₀ t₁ ih₀ ih₁ =>
      intro q c
      simp only [liftSingleBlock, DecisionTree.mapQueries, queryProcessFixed, ↓reduceIte]
      have hupd (r : DistPair m) : Function.update (fun _ : Fin 1 => q) 0 r = fun _ => r := by
        funext k; rw [Fin.eq_zero k]; simp
      simp only [hupd]
      constructor
      · rw [simplexExpect_mix2, simplexExpect_map_consPath_queried,
          simplexExpect_map_consPath_queried]
        have h0 := (ih₀ (condPairOr q j false) c).1
        have h1 := (ih₁ (condPairOr q j true) c).1
        dsimp only [liftSingleBlock] at h0 h1
        rw [h0, h1]
        ring
      · rw [simplexExpect_mix2, simplexExpect_map_consPath_counts,
          simplexExpect_map_consPath_counts]
        have h0 := (ih₀ (condPairOr q j false) c).2
        have h1 := (ih₁ (condPairOr q j true) c).2
        dsimp only [liftSingleBlock] at h0 h1
        rw [h0, h1]
        ring
  induction B generalizing p n₀ with
  | leaf s =>
    simp [liftSingleBlock, DecisionTree.mapQueries, queryProcessFixed, simplexExpect_single,
      haltProb, visitExp]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [liftSingleBlock, DecisionTree.mapQueries, queryProcessFixed, Bool.false_eq_true,
      ↓reduceIte, haltProb, visitExp]
    have hupd_p (r : DistPair m) : Function.update (fun _ : Fin 1 => p) 0 r = fun _ => r := by
      funext k; rw [Fin.eq_zero k]; simp
    have hupd_q : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true := by
      funext k; rw [Fin.eq_zero k]; simp
    have hupd_c : Function.update (fun _ : Fin 1 => n₀) 0 (n₀ + 1) = fun _ => n₀ + 1 := by
      funext k; rw [Fin.eq_zero k]; simp
    simp only [hupd_p, hupd_q, hupd_c]
    set p₀ := coordProb p.1 j false
    set p₁ := coordProb p.2 j false
    have hsum := abs_sub_add_min_add_min_one_sub p₀ p₁
    constructor
    · rw [simplexExpect_mix3, simplexExpect_map_consPath_queried,
        simplexExpect_map_consPath_queried]
      have h0 := (ih₀ (condPairOr p j false) (n₀ + 1)).1
      have h1 := (ih₁ (condPairOr p j true) (n₀ + 1)).1
      dsimp only [liftSingleBlock] at h0 h1
      have hconf : simplexExpect
          (if (if z 0 then p₁ else p₀) ≥ (if z 0 then p₀ else p₁) then
            (queryProcessFixed (liftSingleBlock t₀) z (fun _ => condPairOr p j false)
              (fun _ => true) (fun _ => n₀ + 1)).map (ProcessOutcome.consPath false)
          else
            (queryProcessFixed (liftSingleBlock t₁) z (fun _ => condPairOr p j true)
              (fun _ => true) (fun _ => n₀ + 1)).map (ProcessOutcome.consPath true))
          (fun o => if o.queried 0 then (1 : ℝ) else 0) = 1 := by
        by_cases hge : (if z 0 then p₁ else p₀) ≥ (if z 0 then p₀ else p₁)
        · rw [ite_eq_left hge, simplexExpect_map_consPath_queried]
          exact (hstay t₀ (condPairOr p j false) (n₀ + 1)).1
        · rw [ite_eq_right hge, simplexExpect_map_consPath_queried]
          exact (hstay t₁ (condPairOr p j true) (n₀ + 1)).1
      dsimp only [liftSingleBlock] at hconf
      rw [h0, h1, hconf]
      ring
    · rw [simplexExpect_mix3, simplexExpect_map_consPath_counts,
        simplexExpect_map_consPath_counts]
      have h0 := (ih₀ (condPairOr p j false) (n₀ + 1)).2
      have h1 := (ih₁ (condPairOr p j true) (n₀ + 1)).2
      dsimp only [liftSingleBlock] at h0 h1
      have hconf : simplexExpect
          (if (if z 0 then p₁ else p₀) ≥ (if z 0 then p₀ else p₁) then
            (queryProcessFixed (liftSingleBlock t₀) z (fun _ => condPairOr p j false)
              (fun _ => true) (fun _ => n₀ + 1)).map (ProcessOutcome.consPath false)
          else
            (queryProcessFixed (liftSingleBlock t₁) z (fun _ => condPairOr p j true)
              (fun _ => true) (fun _ => n₀ + 1)).map (ProcessOutcome.consPath true))
          (fun o => (o.counts 0 : ℝ)) = ((n₀ + 1 : ℕ) : ℝ) := by
        by_cases hge : (if z 0 then p₁ else p₀) ≥ (if z 0 then p₀ else p₁)
        · rw [ite_eq_left hge, simplexExpect_map_consPath_counts]
          exact (hstay t₀ (condPairOr p j false) (n₀ + 1)).2
        · rw [ite_eq_right hge, simplexExpect_map_consPath_counts]
          exact (hstay t₁ (condPairOr p j true) (n₀ + 1)).2
      dsimp only [liftSingleBlock] at hconf
      rw [h0, h1, hconf, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Characterization: for a single-block tree `B` on `{0,1}^m`, `(B, Q)` is `FULL` if and
only if `P(B, Q)` queries `z` with probability `1`. -/
theorem isFullFamily_iff_queryProcess_queried_eq_one {m : ℕ} {S : Type*}
    (B : DecisionTree (Fin m) S) (Q : DistPairFamily m) (z : Fin 1 → Bool) :
    IsFullFamily B Q ↔
      simplexExpect (queryProcess (liftSingleBlock B) Q z)
        (fun o => if o.queried 0 then (1 : ℝ) else 0) = 1 := by
  have hprob :
      simplexExpect (queryProcess (liftSingleBlock B) Q z)
          (fun o => if o.queried 0 then (1 : ℝ) else 0) =
        haltProbFamily B Q := by
    unfold queryProcess haltProbFamily
    simp only [simplexIID, simplexExpect_bind, simplexExpect_map, simplexExpect_single,
      Function.comp_def]
    have hcons (p : DistPair m) :
        (Fin.cons p Fin.elim0 : Fin 1 → DistPair m) = fun _ : Fin 1 => p := by
      funext k; rw [Fin.eq_zero k]; rfl
    simp_rw [hcons, (queryProcessFixed_single_stats B z _ 0).1]
    rfl
  rw [hprob]
  constructor
  · intro hfull
    unfold haltProbFamily
    calc (Q.weights.sum fun p w => w * haltProb B p)
        = Q.weights.sum fun p w => w * 1 := by
          unfold Finsupp.sum
          exact Finset.sum_congr rfl fun p hp => by dsimp only; rw [hfull p hp]
      _ = 1 := by simp [Q.total]
  · intro h1 p hp
    by_contra hne
    have hlt : haltProb B p < 1 := lt_of_le_of_ne (haltProb_le_one B p) hne
    have hstrict : haltProbFamily B Q < 1 := by
      unfold haltProbFamily Finsupp.sum
      calc ∑ q ∈ Q.weights.support, Q.weights q * haltProb B q
          < ∑ q ∈ Q.weights.support, Q.weights q * 1 :=
            Finset.sum_lt_sum
              (fun q _ => mul_le_mul_of_nonneg_left (haltProb_le_one B q) (Q.weights_nonneg q))
              ⟨p, hp, mul_lt_mul_of_pos_left hlt
                ((Q.weights_nonneg p).lt_of_ne' (Finsupp.mem_support_iff.mp hp))⟩
        _ = 1 := by
            simp only [mul_one]
            exact Q.total
    linarith

/-- Characterization: if `(B, Q)` is `FULL`, then `χ(B, Q) = E[N_1(B, 1, Q)]`. -/
theorem conflictFamily_eq_queryProcess_expect {m : ℕ} {S : Type*} {B : DecisionTree (Fin m) S}
    {Q : DistPairFamily m} (hfull : IsFullFamily B Q) (z : Fin 1 → Bool) :
    conflictFamily B Q =
      simplexExpect (queryProcess (liftSingleBlock B) Q z) (fun o => (o.counts 0 : ℝ)) := by
  rw [conflictFamily_eq_visitExpFamily_of_full hfull]
  unfold queryProcess visitExpFamily
  simp only [simplexIID, simplexExpect_bind, simplexExpect_map, simplexExpect_single,
    Function.comp_def]
  have hcons (p : DistPair m) :
      (Fin.cons p Fin.elim0 : Fin 1 → DistPair m) = fun _ : Fin 1 => p := by
    funext k; rw [Fin.eq_zero k]; rfl
  simp_rw [hcons, (queryProcessFixed_single_stats B z _ 0).2, Nat.cast_zero, zero_add]
  rfl

/-- Definition: `(B, Q)` is `FULL` if for every
`z ∈ {0,1}^t` and every `i ∈ Fin t`, `P(B, Q)` queries `z_i` with probability `1`. -/
@[expose] def IsFullMulti {t m : ℕ} {S : Type*} (B : DecisionTree (Fin t × Fin m) S)
    (Q : DistPairFamily m) : Prop :=
  ∀ (z : Fin t → Bool) (i : Fin t),
    simplexExpect (queryProcess B Q z) (fun o => if o.queried i then (1 : ℝ) else 0) = 1

end CslibFrontier.Computability.QueryComplexity.MaxConflict
