module

public import CslibFrontier.Computability.QueryComplexity.MaxConflict.Defs
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.Minimax.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conflict Complexity, Max-Conflict Complexity, and Sabotage Complexity

Defines the halting probability `haltProb`, expected visit count `visitExp`, conflict cost,
conflict complexity `χ(g)`, max-conflict complexity `χ̄(g)`, and randomized sabotage complexity
`RS(g)` of a partial Boolean function `g : {0,1}^m → {0,1,*}`, and proves `RS(g) ≤ χ̄(g)`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace CslibFrontier.Computability.QueryComplexity.MaxConflict

/-! ### Coordinate conditioning and totalized conditional distributions -/

/-- The probability under `μ` that coordinate `i` equals `b`. -/
@[expose] noncomputable def coordProb {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m)
    (b : Bool) : ℝ :=
  pmfMass μ (fun x => x i = b)

theorem coordProb_nonneg {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) (b : Bool) :
    0 ≤ coordProb μ i b :=
  pmfMass_nonneg μ _

theorem coordProb_le_one {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) (b : Bool) :
    coordProb μ i b ≤ 1 :=
  pmfMass_le_one μ _

theorem coordProb_false_add_true {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) :
    coordProb μ i false + coordProb μ i true = 1 := by
  unfold coordProb pmfMass
  rw [← Finset.sum_add_distrib]
  calc
    ∑ x : Fin m → Bool,
        ((if x i = false then (μ x).toReal else 0) + (if x i = true then (μ x).toReal else 0))
      = ∑ x : Fin m → Bool, (μ x).toReal := by
          refine Finset.sum_congr rfl fun x _ => ?_
          cases x i <;> simp
    _ = 1 := PMF.sum_toReal μ

theorem coordProb_true_eq_one_sub {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) :
    coordProb μ i true = 1 - coordProb μ i false := by
  linarith [coordProb_false_add_true μ i]

/-- Condition `μ` on `x i = b` when `coordProb μ i b > 0`, falling back to `μ` otherwise. -/
@[expose] noncomputable def condCoordOr {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m)
    (b : Bool) : PMF (Fin m → Bool) :=
  if h : 0 < coordProb μ i b then condPMF μ (fun x => x i = b) h else μ

theorem condCoordOr_support_subset {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) (b : Bool)
    (hpos : 0 < coordProb μ i b) {x : Fin m → Bool}
    (hx : x ∈ (condCoordOr μ i b).support) : x ∈ μ.support ∧ x i = b := by
  rw [condCoordOr, dite_eq_left hpos] at hx
  exact condPMF_support_subset μ (fun x => x i = b) hpos hx

theorem condCoordOr_support_le {m : ℕ} (μ : PMF (Fin m → Bool)) (i : Fin m) (b : Bool) :
    (condCoordOr μ i b).support ⊆ μ.support := by
  intro x hx
  by_cases hpos : 0 < coordProb μ i b
  · exact (condCoordOr_support_subset μ i b hpos hx).1
  · rwa [condCoordOr, dite_eq_right hpos] at hx

/-- Conditioning a distribution pair `(μ₀, μ₁)` on `x i = b`. -/
@[expose] noncomputable def condPairOr {m : ℕ} (p : DistPair m) (i : Fin m)
    (b : Bool) : DistPair m :=
  (condCoordOr p.1 i b, condCoordOr p.2 i b)

theorem PairConsistentWith.condPairOr {m : ℕ} {p : DistPair m} {g : PartialBoolFun m}
    (hp : PairConsistentWith p g) (i : Fin m) (b : Bool) :
    PairConsistentWith (condPairOr p i b) g :=
  ⟨fun x hx => hp.1 x (condCoordOr_support_le p.1 i b hx),
    fun x hx => hp.2 x (condCoordOr_support_le p.2 i b hx)⟩

/-- Elementary identity `|p₀ - p₁| + min p₀ p₁ + min (1 - p₀) (1 - p₁) = 1`. -/
theorem abs_sub_add_min_add_min_one_sub (p₀ p₁ : ℝ) :
    |p₀ - p₁| + min p₀ p₁ + min (1 - p₀) (1 - p₁) = 1 := by
  rcases le_total p₀ p₁ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, min_eq_left (by linarith)]
    ring

/-! ### Random walk quantities: `haltProb`, `visitExp`, `conflictCost`  -/

/-- The probability `∑_{v internal} Δ(v) R(v)` that the conflict random walk on `T` under
`(μ₀, μ₁)` halts at an internal node before reaching a leaf. -/
@[expose] noncomputable def haltProb {m : ℕ} {β : Type*} :
    DecisionTree (Fin m) β → DistPair m → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    |p₀ - p₁| + min p₀ p₁ * haltProb t₀ (condPairOr p i false) +
      min (1 - p₀) (1 - p₁) * haltProb t₁ (condPairOr p i true)

/-- The expected number of internal nodes `∑_{v internal} R(v)` visited by the conflict random walk
on `T` under `(μ₀, μ₁)`. -/
@[expose] noncomputable def visitExp {m : ℕ} {β : Type*} :
    DecisionTree (Fin m) β → DistPair m → ℝ
  | .leaf _, _ => 0
  | .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    1 + min p₀ p₁ * visitExp t₀ (condPairOr p i false) +
      min (1 - p₀) (1 - p₁) * visitExp t₁ (condPairOr p i true)

/-- Auxiliary conflict cost with root depth `d`: `∑_{v internal} (d - 1 + d_T(v)) Δ(v) R(v)`. -/
@[expose] noncomputable def conflictCostAux {m : ℕ} {β : Type*} :
    ℕ → DecisionTree (Fin m) β → DistPair m → ℝ
  | _, .leaf _, _ => 0
  | d, .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    (d : ℝ) * |p₀ - p₁| + min p₀ p₁ * conflictCostAux (d + 1) t₀ (condPairOr p i false) +
      min (1 - p₀) (1 - p₁) * conflictCostAux (d + 1) t₁ (condPairOr p i true)

/-- Definition: `χ(T, (μ₀, μ₁)) = ∑_{v ∈ T} d_T(v) Δ(v) R(v)` (with root depth
equal to `1`). -/
@[expose] noncomputable def conflictCost {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (p : DistPair m) : ℝ :=
  conflictCostAux 1 T p

/-- Definition: `(T, (μ₀, μ₁))` is `FULL` if the random walk halts with probability `1`. -/
@[expose] def IsFullPair {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) : Prop :=
  haltProb T p = 1

/-- Definition: `(T, Q)` is `FULL` if `(T, p)` is `FULL` for every `p ∈ supp(Q)`. -/
@[expose] def IsFullFamily {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    (Q : DistPairFamily m) : Prop :=
  ∀ p ∈ Q.weights.support, IsFullPair T p

/-- Expected conflict cost `χ(T, Q) = E_{(μ₀, μ₁) ~ Q}[χ(T, (μ₀, μ₁))]`. -/
@[expose] noncomputable def conflictFamily {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (Q : DistPairFamily m) : ℝ :=
  Q.weights.sum fun p w => w * conflictCost T p

/-- Expected visit count `E_{p ~ Q}[visitExp T p]`. -/
@[expose] noncomputable def visitExpFamily {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (Q : DistPairFamily m) : ℝ :=
  Q.weights.sum fun p w => w * visitExp T p

/-- Expected halt probability `E_{p ~ Q}[haltProb T p]`. -/
@[expose] noncomputable def haltProbFamily {m : ℕ} {β : Type*}
    (T : DecisionTree (Fin m) β) (Q : DistPairFamily m) : ℝ :=
  Q.weights.sum fun p w => w * haltProb T p

theorem haltProb_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    0 ≤ haltProb T p := by
  induction T generalizing p with
  | leaf _ => simp [haltProb]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [haltProb]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have := ih₀ (condPairOr p i false)
    have := ih₁ (condPairOr p i true)
    positivity

theorem haltProb_le_one {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    haltProb T p ≤ 1 := by
  induction T generalizing p with
  | leaf _ => simp [haltProb]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [haltProb]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have hc0 : min (coordProb p.1 i false) (coordProb p.2 i false) *
        haltProb t₀ (condPairOr p i false) ≤
        min (coordProb p.1 i false) (coordProb p.2 i false) :=
      mul_le_of_le_one_right h0 (ih₀ _)
    have hc1 : min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) *
        haltProb t₁ (condPairOr p i true) ≤
        min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      mul_le_of_le_one_right h1 (ih₁ _)
    linarith [abs_sub_add_min_add_min_one_sub (coordProb p.1 i false) (coordProb p.2 i false)]

theorem visitExp_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    0 ≤ visitExp T p := by
  induction T generalizing p with
  | leaf _ => simp [visitExp]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [visitExp]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have := ih₀ (condPairOr p i false)
    have := ih₁ (condPairOr p i true)
    positivity

theorem visitExp_le_depth {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    visitExp T p ≤ T.depth := by
  induction T generalizing p with
  | leaf _ => simp [visitExp]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [visitExp, DecisionTree.depth_node, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have hd0 : (t₀.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    have hd1 : (t₁.depth : ℝ) ≤ (max t₀.depth t₁.depth : ℕ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    have hle0 : min (coordProb p.1 i false) (coordProb p.2 i false) *
        visitExp t₀ (condPairOr p i false) ≤
        min (coordProb p.1 i false) (coordProb p.2 i false) * (max t₀.depth t₁.depth : ℕ) :=
      mul_le_mul_of_nonneg_left ((ih₀ _).trans hd0) h0
    have hle1 : min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) *
        visitExp t₁ (condPairOr p i true) ≤
        min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) * (max t₀.depth t₁.depth : ℕ) :=
      mul_le_mul_of_nonneg_left ((ih₁ _).trans hd1) h1
    have hsum : min (coordProb p.1 i false) (coordProb p.2 i false) +
        min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) ≤ 1 := by
      have habs := abs_nonneg (coordProb p.1 i false - coordProb p.2 i false)
      linarith [abs_sub_add_min_add_min_one_sub (coordProb p.1 i false) (coordProb p.2 i false)]
    have hm : (min (coordProb p.1 i false) (coordProb p.2 i false) +
        min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false)) *
        (max t₀.depth t₁.depth : ℕ) ≤ (max t₀.depth t₁.depth : ℕ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) hsum
    linarith

theorem conflictCostAux_succ {m : ℕ} {β : Type*} (d : ℕ) (T : DecisionTree (Fin m) β)
    (p : DistPair m) :
    conflictCostAux (d + 1) T p = conflictCostAux d T p + haltProb T p := by
  induction T generalizing d p with
  | leaf _ => simp [conflictCostAux, haltProb]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [conflictCostAux, haltProb, Nat.cast_add, Nat.cast_one]
    rw [ih₀, ih₁]
    ring

theorem conflictCost_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β) (p : DistPair m) :
    0 ≤ conflictCost T p := by
  have haux : ∀ d (U : DecisionTree (Fin m) β) q, 0 ≤ conflictCostAux d U q := by
    intro d U
    induction U generalizing d with
    | leaf _ => intro _; simp [conflictCostAux]
    | node i t₀ t₁ ih₀ ih₁ =>
      intro q
      simp only [conflictCostAux]
      have h0 : 0 ≤ min (coordProb q.1 i false) (coordProb q.2 i false) :=
        le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have h1 : 0 ≤ min (1 - coordProb q.1 i false) (1 - coordProb q.2 i false) :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      have := ih₀ (d + 1) (condPairOr q i false)
      have := ih₁ (d + 1) (condPairOr q i true)
      positivity
  exact haux 1 T p

theorem conflictCost_le_visitExp {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    (p : DistPair m) : conflictCost T p ≤ visitExp T p := by
  induction T generalizing p with
  | leaf _ => simp [conflictCost, conflictCostAux, visitExp]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [conflictCost, conflictCostAux, visitExp, Nat.cast_one, one_mul]
    rw [conflictCostAux_succ 1 t₀, conflictCostAux_succ 1 t₁]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have hc0 : conflictCostAux 1 t₀ (condPairOr p i false) ≤ visitExp t₀ (condPairOr p i false) :=
      ih₀ _
    have hc1 : conflictCostAux 1 t₁ (condPairOr p i true) ≤ visitExp t₁ (condPairOr p i true) :=
      ih₁ _
    have hh0 : haltProb t₀ (condPairOr p i false) ≤ 1 := haltProb_le_one _ _
    have hh1 : haltProb t₁ (condPairOr p i true) ≤ 1 := haltProb_le_one _ _
    have hm0 := mul_le_mul_of_nonneg_left (add_le_add hc0 hh0) h0
    have hm1 := mul_le_mul_of_nonneg_left (add_le_add hc1 hh1) h1
    linarith [abs_sub_add_min_add_min_one_sub (coordProb p.1 i false) (coordProb p.2 i false)]

/-- When `(T, p)` is `FULL`, `χ(T, p) = ∑_v d_T(v) Δ(v) R(v)` equals `visitExp T p = ∑_v R(v)`. -/
theorem conflictCost_eq_visitExp_of_full {m : ℕ} {β : Type*} {T : DecisionTree (Fin m) β}
    {p : DistPair m} (hfull : IsFullPair T p) : conflictCost T p = visitExp T p := by
  induction T generalizing p with
  | leaf _ =>
    exfalso
    simp [IsFullPair, haltProb] at hfull
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [IsFullPair, haltProb] at hfull
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    set w₀ := min p₀ p₁
    set w₁ := min (1 - p₀) (1 - p₁)
    have hw₀ : 0 ≤ w₀ := le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have hw₁ : 0 ≤ w₁ :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have hsum := abs_sub_add_min_add_min_one_sub p₀ p₁
    have hH₀ : haltProb t₀ (condPairOr p i false) ≤ 1 := haltProb_le_one _ _
    have hH₁ : haltProb t₁ (condPairOr p i true) ≤ 1 := haltProb_le_one _ _
    have hw₀_eq : w₀ * haltProb t₀ (condPairOr p i false) = w₀ := by
      have : w₁ * haltProb t₁ (condPairOr p i true) ≤ w₁ := mul_le_of_le_one_right hw₁ hH₁
      have : w₀ * haltProb t₀ (condPairOr p i false) ≤ w₀ := mul_le_of_le_one_right hw₀ hH₀
      linarith
    have hw₁_eq : w₁ * haltProb t₁ (condPairOr p i true) = w₁ := by
      have : w₁ * haltProb t₁ (condPairOr p i true) ≤ w₁ := mul_le_of_le_one_right hw₁ hH₁
      linarith
    have hc₀ : w₀ * conflictCost t₀ (condPairOr p i false) =
        w₀ * visitExp t₀ (condPairOr p i false) := by
      rcases eq_or_lt_of_le hw₀ with h0 | hpos
      · simp [← h0]
      · have hf₀ : IsFullPair t₀ (condPairOr p i false) := by
          unfold IsFullPair
          nlinarith
        rw [ih₀ hf₀]
    have hc₁ : w₁ * conflictCost t₁ (condPairOr p i true) =
        w₁ * visitExp t₁ (condPairOr p i true) := by
      rcases eq_or_lt_of_le hw₁ with h0 | hpos
      · simp [← h0]
      · have hf₁ : IsFullPair t₁ (condPairOr p i true) := by
          unfold IsFullPair
          nlinarith
        rw [ih₁ hf₁]
    simp only [conflictCost, conflictCostAux, visitExp, Nat.cast_one, one_mul]
    rw [conflictCostAux_succ 1 t₀, conflictCostAux_succ 1 t₁]
    change |p₀ - p₁| + w₀ * (conflictCost t₀ (condPairOr p i false) +
        haltProb t₀ (condPairOr p i false)) +
        w₁ * (conflictCost t₁ (condPairOr p i true) + haltProb t₁ (condPairOr p i true)) =
      1 + w₀ * visitExp t₀ (condPairOr p i false) + w₁ * visitExp t₁ (condPairOr p i true)
    linarith

/-- Any deterministic decision tree `T` that separates `supp(p.1)` and `supp(p.2)` (e.g., `T`
computes `g` and `p` is consistent with `g`) is automatically `FULL`. -/
theorem isFullPair_of_separates {m : ℕ} {β : Type*} {T : DecisionTree (Fin m) β} {p : DistPair m}
    (hsep : ∀ x ∈ p.1.support, ∀ y ∈ p.2.support, T.eval x ≠ T.eval y) :
    IsFullPair T p := by
  induction T generalizing p with
  | leaf b =>
    obtain ⟨x, hx⟩ := p.1.support_nonempty
    obtain ⟨y, hy⟩ := p.2.support_nonempty
    exact absurd rfl (hsep x hx y hy)
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold IsFullPair
    simp only [haltProb]
    set p₀ := coordProb p.1 i false
    set p₁ := coordProb p.2 i false
    set w₀ := min p₀ p₁
    set w₁ := min (1 - p₀) (1 - p₁)
    have h0 : w₀ * haltProb t₀ (condPairOr p i false) = w₀ := by
      rcases eq_or_lt_of_le (le_min (coordProb_nonneg p.1 i false)
          (coordProb_nonneg p.2 i false)) with hzero | hpos
      · have hw0 : w₀ = 0 := hzero.symm
        rw [hw0, zero_mul]
      · have hp₀ : 0 < coordProb p.1 i false := lt_of_lt_of_le hpos (min_le_left _ _)
        have hp₁ : 0 < coordProb p.2 i false := lt_of_lt_of_le hpos (min_le_right _ _)
        have hfull₀ : haltProb t₀ (condPairOr p i false) = 1 := by
          apply ih₀
          intro x hx y hy
          obtain ⟨hx₁, hxi⟩ := condCoordOr_support_subset p.1 i false hp₀ hx
          obtain ⟨hy₁, hyi⟩ := condCoordOr_support_subset p.2 i false hp₁ hy
          have hne := hsep x hx₁ y hy₁
          simpa [DecisionTree.eval_node, hxi, hyi] using hne
        rw [hfull₀, mul_one]
    have h1 : w₁ * haltProb t₁ (condPairOr p i true) = w₁ := by
      rcases eq_or_lt_of_le (le_min (sub_nonneg.mpr (coordProb_le_one p.1 i false))
          (sub_nonneg.mpr (coordProb_le_one p.2 i false))) with hzero | hpos
      · have hw1 : w₁ = 0 := hzero.symm
        rw [hw1, zero_mul]
      · have hp₀ : 0 < coordProb p.1 i true := by
          rw [coordProb_true_eq_one_sub]
          exact lt_of_lt_of_le hpos (min_le_left _ _)
        have hp₁ : 0 < coordProb p.2 i true := by
          rw [coordProb_true_eq_one_sub]
          exact lt_of_lt_of_le hpos (min_le_right _ _)
        have hfull₁ : haltProb t₁ (condPairOr p i true) = 1 := by
          apply ih₁
          intro x hx y hy
          obtain ⟨hx₁, hxi⟩ := condCoordOr_support_subset p.1 i true hp₀ hx
          obtain ⟨hy₁, hyi⟩ := condCoordOr_support_subset p.2 i true hp₁ hy
          have hne := hsep x hx₁ y hy₁
          simpa [DecisionTree.eval_node, hxi, hyi] using hne
        rw [hfull₁, mul_one]
    rw [show min p₀ p₁ * haltProb t₀ (condPairOr p i false) = w₀ from h0,
      show min (1 - p₀) (1 - p₁) * haltProb t₁ (condPairOr p i true) = w₁ from h1]
    exact abs_sub_add_min_add_min_one_sub p₀ p₁

theorem isFullPair_of_computes {m : ℕ} {T : DecisionTree (Fin m) Bool} {g : PartialBoolFun m}
    {p : DistPair m} (hT : TreeComputesPartial T g) (hp : PairConsistentWith p g) :
    IsFullPair T p := by
  apply isFullPair_of_separates
  intro x hx y hy
  have htx := treeComputesPartial_iff.mp hT x false (hp.1 x hx)
  have hty := treeComputesPartial_iff.mp hT y true (hp.2 y hy)
  rw [htx, hty]
  decide

theorem isFullFamily_of_computes {m : ℕ} {T : DecisionTree (Fin m) Bool} {g : PartialBoolFun m}
    {Q : DistPairFamily m} (hT : TreeComputesPartial T g) (hQ : FamilyConsistentWith Q g) :
    IsFullFamily T Q :=
  fun p hp => isFullPair_of_computes hT (hQ p hp)

theorem conflictFamily_eq_visitExpFamily_of_full {m : ℕ} {β : Type*}
    {T : DecisionTree (Fin m) β} {Q : DistPairFamily m} (hfull : IsFullFamily T Q) :
    conflictFamily T Q = visitExpFamily T Q := by
  unfold conflictFamily visitExpFamily Finsupp.sum
  refine Finset.sum_congr rfl fun p hp => ?_
  dsimp only
  rw [conflictCost_eq_visitExp_of_full (hfull p hp)]

/-! ### Conflict complexity `χ(g)` and max-conflict complexity `χ̄(g)`  -/

/-- Minimum conflict cost `min_T χ(T, p)` over all deterministic trees `T` computing `g`. -/
@[expose] noncomputable def minConflictPair {m : ℕ} (g : PartialBoolFun m) (p : DistPair m) : ℝ :=
  sInf {c | ∃ T : DecisionTree (Fin m) Bool, TreeComputesPartial T g ∧ conflictCost T p = c}

/-- Minimum conflict cost `min_T χ(T, Q)` over all deterministic trees `T` computing `g`. -/
@[expose] noncomputable def minConflictFamily {m : ℕ} (g : PartialBoolFun m)
    (Q : DistPairFamily m) : ℝ :=
  sInf {c | ∃ T : DecisionTree (Fin m) Bool, TreeComputesPartial T g ∧ conflictFamily T Q = c}

/-- Definition: `χ(g) = sup_{(μ₀, μ₁)} inf_T χ(T, (μ₀, μ₁))`.
Returns `0` when no consistent pair exists (i.e. `g` is constant on its valid inputs). -/
@[expose] noncomputable def conflictComplexity {m : ℕ} (g : PartialBoolFun m) : ℝ :=
  sSup {c | ∃ p : DistPair m, PairConsistentWith p g ∧ minConflictPair g p = c}

/-- Definition: `χ̄(g) = sup_Q inf_T χ(T, Q)`.
Returns `0` when no consistent family `Q` exists. -/
@[expose] noncomputable def maxConflictComplexity {m : ℕ} (g : PartialBoolFun m) : ℝ :=
  sSup {c | ∃ Q : DistPairFamily m, FamilyConsistentWith Q g ∧ minConflictFamily g Q = c}

theorem minConflictPair_bddBelow {m : ℕ} (g : PartialBoolFun m) (p : DistPair m) :
    BddBelow {c | ∃ T : DecisionTree (Fin m) Bool,
      TreeComputesPartial T g ∧ conflictCost T p = c} :=
  ⟨0, by rintro c ⟨T, -, rfl⟩; exact conflictCost_nonneg T p⟩

theorem minConflictPair_nonempty {m : ℕ} (g : PartialBoolFun m) (p : DistPair m) :
    {c | ∃ T : DecisionTree (Fin m) Bool,
      TreeComputesPartial T g ∧ conflictCost T p = c}.Nonempty := by
  obtain ⟨T, hT, -⟩ := exists_treeComputesRel g.toRel_total
  exact ⟨conflictCost T p, T, hT, rfl⟩

theorem minConflictPair_nonneg {m : ℕ} (g : PartialBoolFun m) (p : DistPair m) :
    0 ≤ minConflictPair g p :=
  le_csInf (minConflictPair_nonempty g p) (by rintro c ⟨T, -, rfl⟩; exact conflictCost_nonneg T p)

theorem minConflictPair_le {m : ℕ} (g : PartialBoolFun m) (p : DistPair m)
    {T : DecisionTree (Fin m) Bool} (hT : TreeComputesPartial T g) :
    minConflictPair g p ≤ conflictCost T p :=
  csInf_le (minConflictPair_bddBelow g p) ⟨T, hT, rfl⟩

theorem minConflictPair_le_card {m : ℕ} (g : PartialBoolFun m) (p : DistPair m) :
    minConflictPair g p ≤ m := by
  obtain ⟨T, hT, hd⟩ := exists_treeComputesRel g.toRel_total
  have h1 := minConflictPair_le g p hT
  have h2 := (conflictCost_le_visitExp T p).trans (visitExp_le_depth T p)
  have h3 : (T.depth : ℝ) ≤ m := by exact_mod_cast hd.trans (by simp)
  exact h1.trans (h2.trans h3)

theorem conflictFamily_nonneg {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    (Q : DistPairFamily m) : 0 ≤ conflictFamily T Q :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Q.weights_nonneg p) (conflictCost_nonneg T p)

theorem conflictFamily_le_depth {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    (Q : DistPairFamily m) : conflictFamily T Q ≤ T.depth :=
  StdSimplex.sum_mul_le_of_forall_le fun p _ =>
    (conflictCost_le_visitExp T p).trans (visitExp_le_depth T p)

theorem minConflictFamily_bddBelow {m : ℕ} (g : PartialBoolFun m) (Q : DistPairFamily m) :
    BddBelow {c | ∃ T : DecisionTree (Fin m) Bool,
      TreeComputesPartial T g ∧ conflictFamily T Q = c} :=
  ⟨0, by rintro c ⟨T, -, rfl⟩; exact conflictFamily_nonneg T Q⟩

theorem minConflictFamily_nonempty {m : ℕ} (g : PartialBoolFun m) (Q : DistPairFamily m) :
    {c | ∃ T : DecisionTree (Fin m) Bool,
      TreeComputesPartial T g ∧ conflictFamily T Q = c}.Nonempty := by
  obtain ⟨T, hT, -⟩ := exists_treeComputesRel g.toRel_total
  exact ⟨conflictFamily T Q, T, hT, rfl⟩

theorem minConflictFamily_nonneg {m : ℕ} (g : PartialBoolFun m) (Q : DistPairFamily m) :
    0 ≤ minConflictFamily g Q :=
  le_csInf (minConflictFamily_nonempty g Q)
    (by rintro c ⟨T, -, rfl⟩; exact conflictFamily_nonneg T Q)

theorem minConflictFamily_le {m : ℕ} (g : PartialBoolFun m) (Q : DistPairFamily m)
    {T : DecisionTree (Fin m) Bool} (hT : TreeComputesPartial T g) :
    minConflictFamily g Q ≤ conflictFamily T Q :=
  csInf_le (minConflictFamily_bddBelow g Q) ⟨T, hT, rfl⟩

theorem minConflictFamily_le_card {m : ℕ} (g : PartialBoolFun m) (Q : DistPairFamily m) :
    minConflictFamily g Q ≤ m := by
  obtain ⟨T, hT, hd⟩ := exists_treeComputesRel g.toRel_total
  have h1 := minConflictFamily_le g Q hT
  have h2 := conflictFamily_le_depth T Q
  have h3 : (T.depth : ℝ) ≤ m := by exact_mod_cast hd.trans (by simp)
  exact h1.trans (h2.trans h3)

theorem conflictComplexity_bddAbove {m : ℕ} (g : PartialBoolFun m) :
    BddAbove {c | ∃ p : DistPair m, PairConsistentWith p g ∧ minConflictPair g p = c} :=
  ⟨m, by rintro c ⟨p, -, rfl⟩; exact minConflictPair_le_card g p⟩

theorem maxConflictComplexity_bddAbove {m : ℕ} (g : PartialBoolFun m) :
    BddAbove {c | ∃ Q : DistPairFamily m, FamilyConsistentWith Q g ∧ minConflictFamily g Q = c} :=
  ⟨m, by rintro c ⟨Q, -, rfl⟩; exact minConflictFamily_le_card g Q⟩

theorem minConflictPair_le_conflictComplexity {m : ℕ} {g : PartialBoolFun m} {p : DistPair m}
    (hp : PairConsistentWith p g) : minConflictPair g p ≤ conflictComplexity g :=
  le_csSup (conflictComplexity_bddAbove g) ⟨p, hp, rfl⟩

theorem minConflictFamily_le_maxConflictComplexity {m : ℕ} {g : PartialBoolFun m}
    {Q : DistPairFamily m} (hQ : FamilyConsistentWith Q g) :
    minConflictFamily g Q ≤ maxConflictComplexity g :=
  le_csSup (maxConflictComplexity_bddAbove g) ⟨Q, hQ, rfl⟩

theorem conflictComplexity_nonneg {m : ℕ} (g : PartialBoolFun m) : 0 ≤ conflictComplexity g := by
  by_cases hne : {c | ∃ p : DistPair m, PairConsistentWith p g ∧ minConflictPair g p = c}.Nonempty
  · obtain ⟨c, p, hp, rfl⟩ := hne
    exact (minConflictPair_nonneg g p).trans (minConflictPair_le_conflictComplexity hp)
  · rw [conflictComplexity, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem maxConflictComplexity_nonneg {m : ℕ} (g : PartialBoolFun m) :
    0 ≤ maxConflictComplexity g := by
  by_cases hne : {c | ∃ Q : DistPairFamily m,
      FamilyConsistentWith Q g ∧ minConflictFamily g Q = c}.Nonempty
  · obtain ⟨c, Q, hQ, rfl⟩ := hne
    exact (minConflictFamily_nonneg g Q).trans (minConflictFamily_le_maxConflictComplexity hQ)
  · rw [maxConflictComplexity, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Max-conflict complexity is at least conflict complexity: `χ(g) ≤ χ̄(g)`. -/
theorem conflictComplexity_le_maxConflictComplexity {m : ℕ} (g : PartialBoolFun m) :
    conflictComplexity g ≤ maxConflictComplexity g := by
  by_cases hne : {c | ∃ p : DistPair m, PairConsistentWith p g ∧ minConflictPair g p = c}.Nonempty
  · refine csSup_le hne ?_
    rintro c ⟨p, hp, rfl⟩
    let Q : DistPairFamily m := StdSimplex.single p
    have hQ : FamilyConsistentWith Q g := by
      intro q hq
      have : q = p := by
        simpa [Q] using hq
      exact this ▸ hp
    have heq : minConflictFamily g Q = minConflictPair g p := by
      unfold minConflictFamily minConflictPair
      congr 1
      ext r
      simp [conflictFamily, Q]
    rw [← heq]
    exact minConflictFamily_le_maxConflictComplexity hQ
  · rw [conflictComplexity, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact maxConflictComplexity_nonneg g

/-- If `g` is non-constant on valid inputs, then `1 ≤ χ(g)`. -/
theorem one_le_conflictComplexity {m : ℕ} {g : PartialBoolFun m}
    {x₀ x₁ : Fin m → Bool} (hx₀ : g x₀ = some false) (hx₁ : g x₁ = some true) :
    1 ≤ conflictComplexity g := by
  let p : DistPair m := (PMF.pure x₀, PMF.pure x₁)
  have hp : PairConsistentWith p g := by
    constructor
    · intro x hx
      have : x = x₀ := by simpa [p] using hx
      exact this ▸ hx₀
    · intro y hy
      have : y = x₁ := by simpa [p] using hy
      exact this ▸ hx₁
  refine le_trans ?_ (minConflictPair_le_conflictComplexity hp)
  refine le_csInf (minConflictPair_nonempty g p) ?_
  rintro c ⟨T, hT, rfl⟩
  rw [conflictCost_eq_visitExp_of_full (isFullPair_of_computes hT hp)]
  cases T with
  | leaf b =>
    have h0 := treeComputesPartial_iff.mp hT x₀ false hx₀
    have h1 := treeComputesPartial_iff.mp hT x₁ true hx₁
    simp only [DecisionTree.eval_leaf] at h0 h1
    rw [h0] at h1
    cases h1
  | node i t₀ t₁ =>
    simp only [visitExp]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have := visitExp_nonneg t₀ (condPairOr p i false)
    have := visitExp_nonneg t₁ (condPairOr p i true)
    nlinarith

/-! ### Sabotage complexity `RS(g)` and the lower bound `χ̄(g) ≥ RS(g)` -/

/-- Separation depth `sep_T(x, y)`: the depth (root = 1) of the node in `T` where `x` and `y`
first disagree on the queried coordinate (or `0` if they reach the same leaf). -/
@[expose] def sepDepth {m : ℕ} {β : Type*} :
    DecisionTree (Fin m) β → (Fin m → Bool) → (Fin m → Bool) → ℕ
  | .leaf _, _, _ => 0
  | .node i t₀ t₁, x, y =>
    if x i ≠ y i then 1
    else 1 + cond (x i) (sepDepth t₁ x y) (sepDepth t₀ x y)

theorem coordProb_pure {m : ℕ} (x : Fin m → Bool) (i : Fin m) (b : Bool) :
    coordProb (PMF.pure x) i b = if x i = b then 1 else 0 := by
  unfold coordProb pmfMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [PMF.pure_apply, hyx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem condCoordOr_pure_of_eq {m : ℕ} (x : Fin m → Bool) (i : Fin m) (b : Bool)
    (hxi : x i = b) : condCoordOr (PMF.pure x) i b = PMF.pure x := by
  have hpos : 0 < coordProb (PMF.pure x) i b := by
    rw [coordProb_pure, ite_eq_left hxi]
    norm_num
  have hmass : pmfMass (PMF.pure x) (fun y => y i = b) = 1 := by
    simpa [coordProb, ite_eq_left hxi] using coordProb_pure x i b
  ext y
  rw [condCoordOr, dite_eq_left hpos]
  dsimp only [condPMF]
  rw [PMF.ofFintype_apply, hmass, div_one]
  by_cases hyx : y = x
  · subst hyx
    simp [hxi]
  · simp [PMF.pure_apply, hyx]

/-- On singleton distributions `(δ_x, δ_y)` separated by `T`, conflict complexity equals separation
depth: `χ(T, (δ_x, δ_y)) = sep_T(x, y)`. -/
theorem conflictCost_pure_eq_sepDepth {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    {x y : Fin m → Bool} (hsep : T.eval x ≠ T.eval y) :
    conflictCost T (PMF.pure x, PMF.pure y) = (sepDepth T x y : ℝ) := by
  have hfull : IsFullPair T (PMF.pure x, PMF.pure y) := by
    apply isFullPair_of_separates
    intro u hu v hv
    have hu' : u = x := by simpa using hu
    have hv' : v = y := by simpa using hv
    rwa [hu', hv']
  rw [conflictCost_eq_visitExp_of_full hfull]
  clear hfull
  induction T with
  | leaf _ => exact absurd rfl hsep
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [visitExp, sepDepth, coordProb_pure]
    cases hx : x i <;> cases hy : y i
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.cond_false, Nat.cast_add, Nat.cast_one]
      have hc₀ : condPairOr (PMF.pure x, PMF.pure y) i false = (PMF.pure x, PMF.pure y) := by
        simp [condPairOr, condCoordOr_pure_of_eq x i false hx, condCoordOr_pure_of_eq y i false hy]
      rw [hc₀, ih₀ (by simpa [DecisionTree.eval_node, hx, hy] using hsep)]
      norm_num
    · simp
    · simp
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.cond_true, Nat.cast_add, Nat.cast_one]
      have hc₁ : condPairOr (PMF.pure x, PMF.pure y) i true = (PMF.pure x, PMF.pure y) := by
        simp [condPairOr, condCoordOr_pure_of_eq x i true hx, condCoordOr_pure_of_eq y i true hy]
      rw [hc₁, ih₁ (by simpa [DecisionTree.eval_node, hx, hy] using hsep)]
      norm_num

/-- Pruning repeated queries never increases separation depth on agreeing inputs. -/
theorem sepDepth_prune_le {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) β)
    (ρ : BitString.PartialAssignment (Fin m)) {x y : Fin m → Bool}
    (hx : ρ.Agrees x) (hy : ρ.Agrees y) :
    sepDepth (T.prune ρ) x y ≤ sepDepth T x y := by
  induction T generalizing ρ with
  | leaf _ => simp [DecisionTree.prune, sepDepth]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | some b =>
      have hxi : x i = b := hx i b hρ
      have hyi : y i = b := hy i b hρ
      cases b with
      | false =>
        simp only [DecisionTree.prune, hρ, sepDepth, hxi, hyi, ne_eq, not_true_eq_false,
          ↓reduceIte, Bool.cond_false]
        exact (ih₀ ρ hx hy).trans (Nat.le_add_left _ _)
      | true =>
        simp only [DecisionTree.prune, hρ, sepDepth, hxi, hyi, ne_eq, not_true_eq_false,
          ↓reduceIte, Bool.cond_true]
        exact (ih₁ ρ hx hy).trans (Nat.le_add_left _ _)
    | none =>
      simp only [DecisionTree.prune, hρ, sepDepth]
      split_ifs with hne
      · exact le_rfl
      · push Not at hne
        cases hxi : x i with
        | false =>
          have hyi : y i = false := hne.symm.trans hxi
          simp only [Bool.cond_false]
          exact Nat.add_le_add_left (ih₀ _ (hx.update hxi) (hy.update hyi)) 1
        | true =>
          have hyi : y i = true := hne.symm.trans hxi
          simp only [Bool.cond_true]
          exact Nat.add_le_add_left (ih₁ _ (hx.update hxi) (hy.update hyi)) 1

/-- Finite representation of Boolean decision trees on `Fin m` of depth at most `d`, used to apply
von Neumann's finite minimax theorem cleanly. -/
@[expose] def BoundedTree (m : ℕ) : ℕ → Type
  | 0 => Bool
  | d + 1 => Bool ⊕ (Fin m × BoundedTree m d × BoundedTree m d)

instance instFintypeBoundedTree (m : ℕ) : ∀ d, Fintype (BoundedTree m d)
  | 0 => inferInstanceAs (Fintype Bool)
  | d + 1 =>
    letI := instFintypeBoundedTree m d
    inferInstanceAs (Fintype (Bool ⊕ (Fin m × BoundedTree m d × BoundedTree m d)))

/-- Convert a `BoundedTree m d` to a `DecisionTree (Fin m) Bool`. -/
@[expose] def BoundedTree.toTree {m : ℕ} : ∀ {d : ℕ}, BoundedTree m d → DecisionTree (Fin m) Bool
  | 0, b => .leaf b
  | _ + 1, .inl b => .leaf b
  | _ + 1, .inr (i, t₀, t₁) => .node i t₀.toTree t₁.toTree

/-- Convert any `DecisionTree (Fin m) Bool` of depth at most `d` to a `BoundedTree m d`. -/
@[expose] def BoundedTree.ofTree {m : ℕ} :
    ∀ {d : ℕ} (T : DecisionTree (Fin m) Bool), T.depth ≤ d → BoundedTree m d
  | 0, .leaf b, _ => b
  | 0, .node _ _ _, h => absurd h (by simp [DecisionTree.depth_node])
  | _ + 1, .leaf b, _ => .inl b
  | _ + 1, .node i t₀ t₁, h =>
    .inr (i,
      BoundedTree.ofTree t₀ ((le_max_left _ _).trans (Nat.le_of_succ_le_succ h)),
      BoundedTree.ofTree t₁ ((le_max_right _ _).trans (Nat.le_of_succ_le_succ h)))

theorem BoundedTree.toTree_ofTree {m : ℕ} :
    ∀ {d : ℕ} (T : DecisionTree (Fin m) Bool) (h : T.depth ≤ d),
      (BoundedTree.ofTree T h).toTree = T
  | 0, .leaf _, _ => rfl
  | 0, .node _ _ _, h => absurd h (by simp [DecisionTree.depth_node])
  | _ + 1, .leaf _, _ => rfl
  | _ + 1, .node _ t₀ t₁, h => by
    simp only [BoundedTree.ofTree, BoundedTree.toTree,
      BoundedTree.toTree_ofTree t₀ _, BoundedTree.toTree_ofTree t₁ _]

/-- A zero-error randomized decision tree for partial Boolean function `g`: a finitely supported
distribution over deterministic trees all computing `g`. -/
@[expose] def IsZeroErrorFor {m : ℕ} (𝒯 : RandomizedDecisionTree (Fin m) Bool)
    (g : PartialBoolFun m) : Prop :=
  ∀ T ∈ 𝒯.weights.support, TreeComputesPartial T g

/-- Expected separation depth of a zero-error randomized tree `𝒯` on pair `(x, y)`. -/
@[expose] noncomputable def expectedSepDepth {m : ℕ} (𝒯 : RandomizedDecisionTree (Fin m) Bool)
    (x y : Fin m → Bool) : ℝ :=
  𝒯.weights.sum fun T w => w * (sepDepth T x y : ℝ)

/-- **Sabotage complexity** `RS(g)`: the infimum over zero-error
randomized decision trees `𝒯` computing `g` of `max_{g(x) = 0, g(y) = 1} E_{T ~ 𝒯}[sep_T(x, y)]`
(encoded as `sInf` of achievable upper bounds `c ≥ 0`; `0` when `g` is constant on valid inputs). -/
@[expose] noncomputable def sabotageComplexity {m : ℕ} (g : PartialBoolFun m) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ 𝒯 : RandomizedDecisionTree (Fin m) Bool,
    IsZeroErrorFor 𝒯 g ∧
      ∀ x y, g x = some false → g y = some true → expectedSepDepth 𝒯 x y ≤ c}

theorem sabotageComplexity_le {m : ℕ} {g : PartialBoolFun m}
    {𝒯 : RandomizedDecisionTree (Fin m) Bool} {c : ℝ} (hc0 : 0 ≤ c)
    (h𝒯 : IsZeroErrorFor 𝒯 g)
    (hbound : ∀ x y, g x = some false → g y = some true → expectedSepDepth 𝒯 x y ≤ c) :
    sabotageComplexity g ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc0, 𝒯, h𝒯, hbound⟩

/-- Main theorem (`χ̄(g) ≥ RS(g)`): max-conflict complexity is always at least
sabotage complexity for any partial Boolean function `g : {0,1}^m → {0,1,*}`. -/
theorem maxConflictComplexity_ge_sabotageComplexity {m : ℕ} (g : PartialBoolFun m) :
    sabotageComplexity g ≤ maxConflictComplexity g := by
  classical
  let X₀ := {x : Fin m → Bool // g x = some false}
  let X₁ := {y : Fin m → Bool // g y = some true}
  by_cases hne : Nonempty (X₀ × X₁)
  · -- Non-trivial case: apply von Neumann's minimax theorem on pruned trees vs valid `(x, y)` pairs
    let I := {t : BoundedTree m m // TreeComputesPartial t.toTree g}
    have hI_nonempty : Nonempty I := by
      obtain ⟨T, hT, hd⟩ := exists_treeComputesRel g.toRel_total
      have hdm : T.depth ≤ m := by simpa using hd
      refine ⟨⟨BoundedTree.ofTree T hdm, ?_⟩⟩
      rwa [BoundedTree.toTree_ofTree]
    let M : I → (X₀ × X₁) → ℝ := fun t xy => (sepDepth t.1.toTree xy.1.1 xy.2.1 : ℝ)
    obtain ⟨v, ⟨pTree, hpTree⟩, qPair, hqPair⟩ := Cslib.Probability.exists_isMinimaxValue M
    -- Part 1: `RS(g) ≤ v` using the row mixed strategy `pTree`
    have hRS_le_v : sabotageComplexity g ≤ v := by
      let 𝒯 : RandomizedDecisionTree (Fin m) Bool := pTree.map fun t => t.1.toTree
      have h𝒯 : IsZeroErrorFor 𝒯 g := by
        intro T hT
        obtain ⟨t, -, rfl⟩ := StdSimplex.exists_of_mem_support_map hT
        exact t.2
      have hbound : ∀ x y, g x = some false → g y = some true → expectedSepDepth 𝒯 x y ≤ v := by
        intro x y hx hy
        have hsum :
            expectedSepDepth 𝒯 x y = ∑ t : I, pTree.weights t * M t (⟨x, hx⟩, ⟨y, hy⟩) := by
          unfold expectedSepDepth 𝒯
          rw [StdSimplex.weights_map,
            Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
            Finsupp.sum_fintype _ _ fun _ => zero_mul _]
        rw [hsum]
        exact hpTree (⟨x, hx⟩, ⟨y, hy⟩)
      obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
      have hv0 : 0 ≤ v := by
        have hnn : 0 ≤ expectedSepDepth 𝒯 x₀ y₀ :=
          Finset.sum_nonneg fun T _ => mul_nonneg (𝒯.weights_nonneg T) (Nat.cast_nonneg _)
        exact hnn.trans (hbound x₀ y₀ hx₀ hy₀)
      exact sabotageComplexity_le hv0 h𝒯 hbound
    -- Part 2: `v ≤ χ̄(g)` via lifting `qPair` to a distribution `Q` over singletons `(δ_x, δ_y)`
    have hv_le_chiBar : v ≤ maxConflictComplexity g := by
      let Q : DistPairFamily m := qPair.map fun xy => (PMF.pure xy.1.1, PMF.pure xy.2.1)
      have hQ : FamilyConsistentWith Q g := by
        intro p hp
        obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, -, rfl⟩ := StdSimplex.exists_of_mem_support_map hp
        exact ⟨fun u hu => by
            have : u = x := by simpa using hu
            exact this ▸ hx,
          fun w hw => by
            have : w = y := by simpa using hw
            exact this ▸ hy⟩
      refine le_trans ?_ (minConflictFamily_le_maxConflictComplexity hQ)
      refine le_csInf (minConflictFamily_nonempty g Q) ?_
      rintro c ⟨T, hT, rfl⟩
      -- Prune `T` to depth `≤ m` without increasing separation depth
      let T' := T.prune BitString.PartialAssignment.empty
      have hT' : TreeComputesPartial T' g := by
        intro x
        simpa [T', DecisionTree.eval_prune_empty] using hT x
      have hd' : T'.depth ≤ m := by
        simpa [T'] using DecisionTree.depth_prune_empty_le_card T
      let t₀ : I := ⟨BoundedTree.ofTree T' hd', by rwa [BoundedTree.toTree_ofTree]⟩
      have hle_v : v ≤ ∑ xy : X₀ × X₁, qPair.weights xy * M t₀ xy := hqPair t₀
      refine hle_v.trans ?_
      have hQsum : conflictFamily T Q =
          ∑ xy : X₀ × X₁,
            qPair.weights xy * conflictCost T (PMF.pure xy.1.1, PMF.pure xy.2.1) := by
        unfold conflictFamily Q
        rw [StdSimplex.weights_map,
          Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
          Finsupp.sum_fintype _ _ fun _ => zero_mul _]
      rw [hQsum]
      refine Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left ?_ (qPair.weights_nonneg xy)
      have hsep : T.eval xy.1.1 ≠ T.eval xy.2.1 := by
        rw [treeComputesPartial_iff.mp hT xy.1.1 false xy.1.2,
          treeComputesPartial_iff.mp hT xy.2.1 true xy.2.2]
        decide
      rw [conflictCost_pure_eq_sepDepth T hsep]
      change (sepDepth (BoundedTree.ofTree T' hd').toTree xy.1.1 xy.2.1 : ℝ) ≤
        sepDepth T xy.1.1 xy.2.1
      rw [BoundedTree.toTree_ofTree]
      exact_mod_cast sepDepth_prune_le T BitString.PartialAssignment.empty
        (BitString.PartialAssignment.agrees_empty _) (BitString.PartialAssignment.agrees_empty _)
    exact hRS_le_v.trans hv_le_chiBar
  · -- Degenerate case: `g⁻¹(0)` or `g⁻¹(1)` is empty, so `RS(g) = 0 ≤ χ̄(g)`
    have hRS0 : sabotageComplexity g ≤ 0 := by
      obtain ⟨T, hT, -⟩ := exists_treeComputesRel g.toRel_total
      refine sabotageComplexity_le le_rfl (𝒯 := StdSimplex.single T) (fun U hU => by
        have : U = T := by simpa using hU
        exact this ▸ hT) ?_
      intro x y hx hy
      exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hne
    exact hRS0.trans (maxConflictComplexity_nonneg g)

end CslibFrontier.Computability.QueryComplexity.MaxConflict
