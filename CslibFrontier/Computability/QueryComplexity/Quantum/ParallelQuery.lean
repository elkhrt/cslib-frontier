module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.Concentration.Talagrand
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Parallel Quantum Query Algorithms, Query Weights, and the Hybrid Method

This module formalizes `d`-round `t`-parallel quantum query algorithms, index and set query
weights, `η`-regularity, the parallel hybrid method, the `2 d t` polynomial degree bound for
acceptance probabilities, and the nonadaptive (`d = 1`) heavy-variable bound under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ParallelState`: Hilbert space `ℂ^{((Fin t → Option (Fin N) × Bool) × W)}` with `none`
  representing an internal no-query slot and `some i` querying coordinate `i ∈ [N]`.
- `parallelPhaseOracle`: the `t`-parallel phase oracle `𝒪_x^{⊗ t}`.
- `ParallelQuantumAlg`: a `d`-round `t`-parallel quantum query algorithm.
- `ParallelQuantumAlg.roundIndexWeight`, `totalIndexWeight`, `roundSetWeight`, `roundSetDist`:
  index and subset query weights.
- `ParallelQuantumAlg.IsRegular`: `η`-regularity of expected coordinate query weights.
- `accSet`, `rejSet`: accepting and rejecting input sets.

## Main results

- `hybrid_method_initial`, `hybrid_method_progress_left`, `hybrid_method_progress_right`,
  `hybrid_method_distinguish`: parallel hybrid method inequalities.
- `quantum_model_initial_index`, `quantum_model_initial_set`, `quantum_model_progress_test`,
  `quantum_model_progress_index`, `quantum_model_distinguish`: query-weight consequences of the
  parallel hybrid method.
- `acceptProb_mem_lowDegree`: degree-`2 d t` polynomial bound for acceptance probabilities.
- `nonadaptive_heavy_variable`: nonadaptive (`d = 1`) heavy-variable concentration bound.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity.Quantum

open scoped BigOperators InnerProductSpace
open Finset Cslib.BitString CslibFrontier.Probability.Concentration

/-! ### Parallel Query Register, Phase Oracle, and Projectors -/

/-- Basis index of a `t`-parallel query register with `Option (Fin N)` allowing a no-query slot
`none` alongside queries `some i` (`i : Fin N`), paired with a phase control bit. -/
abbrev QueryTuple (N t : ℕ) := Fin t → Option (Fin N) × Bool

/-- State space `ℂ^{(QueryTuple N t) × W}` of a `t`-parallel quantum query algorithm. -/
abbrev ParallelState (N t : ℕ) (W : Type*) := EuclideanSpace ℂ (QueryTuple N t × W)

/-- Set of distinct oracle coordinates queried across the `t` parallel registers. -/
def queriedSet {N t : ℕ} (q : QueryTuple N t) : Finset (Fin N) :=
  Finset.univ.biUnion fun j ↦ match (q j).1 with
    | none => ∅
    | some i => {i}

lemma mem_queriedSet {N t : ℕ} {q : QueryTuple N t} {i : Fin N} :
    i ∈ queriedSet q ↔ ∃ j : Fin t, (q j).1 = some i := by
  simp only [queriedSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases h : (q j).1 with
    | none => simp [h] at hj
    | some k =>
      simp only [h, Finset.mem_singleton] at hj
      exact ⟨j, by rw [h, hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [hj]⟩

lemma card_queriedSet_le {N t : ℕ} (q : QueryTuple N t) : (queriedSet q).card ≤ t := by
  let f : Fin t → Finset (Fin N) := fun j ↦ match (q j).1 with
    | none => ∅
    | some i => {i}
  have h1 : (queriedSet q).card ≤ ∑ j : Fin t, (f j).card := Finset.card_biUnion_le
  have h2 : ∑ j : Fin t, (f j).card ≤ ∑ _j : Fin t, 1 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [f]
    cases (q j).1 <;> simp
  have h3 : ∑ _j : Fin t, (1 : ℕ) = t := by simp
  exact h1.trans (h2.trans_eq h3)

/-- Phase factor `∏_{j=1}^t (-1)^{b_j x_{i_j}}` applied by `𝒪_x^{⊗ t}` to basis query tuple `q`. -/
def parallelPhase {N t : ℕ} (x : Fin N → Bool) (q : QueryTuple N t) : ℂ :=
  ∏ j : Fin t, match (q j).1 with
    | none => (1 : ℂ)
    | some i => if (q j).2 && x i then (-1 : ℂ) else (1 : ℂ)

lemma parallelPhase_eq_prod {N t : ℕ} (x : Fin N → Bool) (q : QueryTuple N t) :
    parallelPhase x q = ∏ j : Fin t, match (q j).1 with
      | none => (1 : ℂ)
      | some i => if (q j).2 && x i then (-1 : ℂ) else (1 : ℂ) := by rfl

lemma norm_parallelPhase {N t : ℕ} (x : Fin N → Bool) (q : QueryTuple N t) :
    ‖parallelPhase x q‖ = 1 := by
  unfold parallelPhase
  rw [norm_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  cases (q j).1 with
  | none => simp
  | some i =>
    dsimp only
    split_ifs <;> simp

lemma parallelPhase_eq_of_disjoint {N t : ℕ} {x y : Fin N → Bool} {q : QueryTuple N t}
    (h : ¬ (queriedSet q ∩ hammingDiff x y).Nonempty) :
    parallelPhase x q = parallelPhase y q := by
  unfold parallelPhase
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hq : (q j).1 with
  | none => rfl
  | some i =>
    have hi : x i = y i := by
      by_contra hne
      apply h
      refine ⟨i, Finset.mem_inter.mpr ⟨mem_queriedSet.mpr ⟨j, hq⟩, mem_hammingDiff.mpr hne⟩⟩
    simp [hi]

lemma norm_parallelPhase_sub_le {N t : ℕ} (x y : Fin N → Bool) (q : QueryTuple N t) :
    ‖parallelPhase x q - parallelPhase y q‖ ≤ 2 := by
  calc ‖parallelPhase x q - parallelPhase y q‖
      ≤ ‖parallelPhase x q‖ + ‖parallelPhase y q‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_parallelPhase, norm_parallelPhase]; norm_num

/-- The `t`-parallel phase oracle `𝒪_x^{⊗ t}` acting as a linear isometry on `ParallelState`. -/
noncomputable def parallelPhaseOracle {N t : ℕ} {W : Type*} [Fintype W] (x : Fin N → Bool) :
    ParallelState N t W →ₗᵢ[ℂ] ParallelState N t W where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ parallelPhase x p.1 * ψ.ofLp p
      map_add' := fun ψ φ ↦ by ext p; simp [mul_add]
      map_smul' := fun c ψ ↦ by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun p : QueryTuple N t × W ↦
        parallelPhase x p.1 * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [norm_parallelPhase]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma parallelPhaseOracle_apply {N t : ℕ} {W : Type*} [Fintype W]
    (x : Fin N → Bool) (ψ : ParallelState N t W) (p : QueryTuple N t × W) :
    (parallelPhaseOracle x ψ).ofLp p = parallelPhase x p.1 * ψ.ofLp p := by rfl

/-- Orthogonal projector `Π_{∩ B}^{(t)}` onto query tuples whose queried set intersects `B`. -/
noncomputable def projInter {N t : ℕ} {W : Type*} (B : Finset (Fin N))
    (ψ : ParallelState N t W) : ParallelState N t W :=
  WithLp.toLp 2 fun p ↦ if (queriedSet p.1 ∩ B).Nonempty then ψ.ofLp p else 0

lemma norm_sq_projInter {N t : ℕ} {W : Type*} [Fintype W] (B : Finset (Fin N))
    (ψ : ParallelState N t W) :
    ‖projInter B ψ‖ ^ 2 =
      ∑ p : QueryTuple N t × W, if (queriedSet p.1 ∩ B).Nonempty then ‖ψ.ofLp p‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [projInter, PiLp.toLp_apply]
  split_ifs <;> simp

lemma norm_parallelPhaseOracle_sub_le {N t : ℕ} {W : Type*} [Fintype W]
    (x y : Fin N → Bool) (ψ : ParallelState N t W) :
    ‖parallelPhaseOracle x ψ - parallelPhaseOracle y ψ‖ ≤
      2 * ‖projInter (hammingDiff x y) ψ‖ := by
  have hsq : ‖parallelPhaseOracle x ψ - parallelPhaseOracle y ψ‖ ^ 2 ≤
      (2 * ‖projInter (hammingDiff x y) ψ‖) ^ 2 := by
    rw [mul_pow, norm_sq_projInter, Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [PiLp.sub_apply, parallelPhaseOracle_apply, ← sub_mul, norm_mul]
    by_cases h : (queriedSet p.1 ∩ hammingDiff x y).Nonempty
    · simp only [h, ↓reduceIte]
      have hle : ‖parallelPhase x p.1 - parallelPhase y p.1‖ ^ 2 ≤ 2 ^ 2 := by
        have h1 := norm_parallelPhase_sub_le x y p.1
        have h0 := norm_nonneg (parallelPhase x p.1 - parallelPhase y p.1)
        nlinarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · simp only [h, ↓reduceIte, mul_zero, parallelPhase_eq_of_disjoint h, sub_self, norm_zero,
        zero_mul, zero_pow two_ne_zero, le_rfl]
  nlinarith [norm_nonneg (parallelPhaseOracle x ψ - parallelPhaseOracle y ψ),
    norm_nonneg (projInter (hammingDiff x y) ψ)]

/-! ### `d`-Round `t`-Parallel Quantum Query Algorithms -/

/-- A `d`-round `t`-parallel quantum query algorithm: a sequence of `d` unitaries `U_1, ..., U_d`,
a unit initial state, and a contractive measurement operator `M_0`. -/
structure ParallelQuantumAlg (N t d : ℕ) (W : Type*) [Fintype W] where
  /-- Round unitaries `U_1, ..., U_d` (0-indexed). -/
  unitary : Fin d → (ParallelState N t W →ₗᵢ[ℂ] ParallelState N t W)
  /-- Normalized initial state `|0⟩`. -/
  initState : ParallelState N t W
  /-- The initial state has unit norm. -/
  norm_initState : ‖initState‖ = 1
  /-- Measurement operator `M_0` acting on the final state. -/
  measOp : ParallelState N t W →ₗ[ℂ] ParallelState N t W
  /-- Contractivity `‖M_0 ψ‖ ≤ ‖ψ‖` (equivalent to `M_0† M_0 ≤ I`). -/
  measOp_contractive : ∀ ψ, ‖measOp ψ‖ ≤ ‖ψ‖

namespace ParallelQuantumAlg

variable {N t d : ℕ} {W : Type*} [Fintype W]

/-- State after `k ≤ d` full query rounds `(𝒪_x^{⊗ t} U_k) ⋯ (𝒪_x^{⊗ t} U_1) |0⟩`. -/
noncomputable def stateAfterRounds (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    (k : ℕ) → k ≤ d → ParallelState N t W
  | 0, _ => A.initState
  | k + 1, hk =>
      parallelPhaseOracle x (A.unitary ⟨k, hk⟩ (A.stateAfterRounds x k (Nat.le_of_succ_le hk)))

/-- Intermediate state `|ψ_r(x)⟩` immediately before the `r`-th parallel query (`r : Fin d`). -/
noncomputable def preQueryState (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : ParallelState N t W :=
  A.unitary r (A.stateAfterRounds x r.val r.isLt.le)

/-- Final state `|Ψ(x)⟩` after all `d` query rounds. -/
noncomputable def finalState (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    ParallelState N t W :=
  A.stateAfterRounds x d le_rfl

lemma stateAfterRounds_zero (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (hk : 0 ≤ d) :
    A.stateAfterRounds x 0 hk = A.initState := by rfl

lemma stateAfterRounds_succ (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (k : ℕ) (hk : k + 1 ≤ d) :
    A.stateAfterRounds x (k + 1) hk =
      parallelPhaseOracle x
        (A.unitary ⟨k, hk⟩ (A.stateAfterRounds x k (Nat.le_of_succ_le hk))) := by rfl

lemma preQueryState_eq (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (r : Fin d) :
    A.preQueryState x r = A.unitary r (A.stateAfterRounds x r.val r.isLt.le) := by rfl

lemma finalState_eq (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    A.finalState x = A.stateAfterRounds x d le_rfl := by rfl

lemma norm_stateAfterRounds (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (k : ℕ) (hk : k ≤ d) : ‖A.stateAfterRounds x k hk‖ = 1 := by
  induction k with
  | zero => exact A.norm_initState
  | succ k ih =>
    simp only [stateAfterRounds, LinearIsometry.norm_map]
    exact ih (Nat.le_of_succ_le hk)

lemma norm_preQueryState (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (r : Fin d) :
    ‖A.preQueryState x r‖ = 1 := by
  simp only [preQueryState, LinearIsometry.norm_map, norm_stateAfterRounds]

lemma norm_finalState (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    ‖A.finalState x‖ = 1 :=
  A.norm_stateAfterRounds x d le_rfl

lemma preQueryState_zero_eq (A : ParallelQuantumAlg N t d W) (hd : 0 < d)
    (x y : Fin N → Bool) :
    A.preQueryState x ⟨0, hd⟩ = A.preQueryState y ⟨0, hd⟩ := by rfl

/-- Acceptance probability `f(x) = ‖M_0 |Ψ(x)⟩‖^2`. -/
noncomputable def acceptProb (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) : ℝ :=
  ‖A.measOp (A.finalState x)‖ ^ 2

lemma acceptProb_eq (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    A.acceptProb x = ‖A.measOp (A.finalState x)‖ ^ 2 := by rfl

lemma acceptProb_nonneg (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    0 ≤ A.acceptProb x := sq_nonneg _

lemma acceptProb_le_one (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    A.acceptProb x ≤ 1 := by
  have h1 : ‖A.measOp (A.finalState x)‖ ≤ 1 := by
    calc ‖A.measOp (A.finalState x)‖ ≤ ‖A.finalState x‖ := A.measOp_contractive _
      _ = 1 := A.norm_finalState x
  unfold acceptProb
  nlinarith [norm_nonneg (A.measOp (A.finalState x))]

/-! ### Index and Set Query Weights -/

/-- Round-`r` subset query weight `w_S^{(r, t)}(x) = ⟨ψ_r(x) | Π_S^{(t)} | ψ_r(x)⟩`. -/
noncomputable def roundSetWeight (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (S : Finset (Fin N)) : ℝ :=
  ∑ p : QueryTuple N t × W,
    if queriedSet p.1 = S then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0

lemma roundSetWeight_nonneg (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (S : Finset (Fin N)) : 0 ≤ A.roundSetWeight x r S :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

lemma sum_roundSetWeight_eq_one (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : ∑ S : Finset (Fin N), A.roundSetWeight x r S = 1 := by
  unfold roundSetWeight
  rw [Finset.sum_comm]
  have h1 : ∑ p : QueryTuple N t × W, ∑ S : Finset (Fin N),
      (if queriedSet p.1 = S then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0) =
      ∑ p : QueryTuple N t × W, ‖(A.preQueryState x r).ofLp p‖ ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (queriedSet p.1)]
    · simp
    · intro S _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, ← EuclideanSpace.norm_sq_eq, A.norm_preQueryState x r, one_pow]

lemma roundSetWeight_eq_zero_of_card_gt (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) {S : Finset (Fin N)} (hS : t < S.card) : A.roundSetWeight x r S = 0 := by
  unfold roundSetWeight
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hne : queriedSet p.1 ≠ S := fun heq ↦ by
    have := card_queriedSet_le p.1
    rw [heq] at this
    omega
  simp [hne]

/-- Subset distribution `𝒟_x^{(r)}` induced by round-`r` subset query weights. -/
noncomputable def roundSetDist (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : PMF (Finset (Fin N)) :=
  ⟨fun S ↦ ENNReal.ofReal (A.roundSetWeight x r S), by
    have hsum : ∑ S : Finset (Fin N), ENNReal.ofReal (A.roundSetWeight x r S) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ A.roundSetWeight_nonneg x r S),
        A.sum_roundSetWeight_eq_one x r, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp] lemma roundSetDist_toReal (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (S : Finset (Fin N)) :
    (A.roundSetDist x r S).toReal = A.roundSetWeight x r S := by
  change (ENNReal.ofReal (A.roundSetWeight x r S)).toReal = A.roundSetWeight x r S
  exact ENNReal.toReal_ofReal (A.roundSetWeight_nonneg x r S)

lemma roundSetDist_support_card_le_nat (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : ∀ S ∈ (A.roundSetDist x r).support, S.card ≤ t := by
  intro S hS
  rw [PMF.mem_support_iff] at hS
  by_contra hgt
  push Not at hgt
  apply hS
  change ENNReal.ofReal (A.roundSetWeight x r S) = 0
  rw [A.roundSetWeight_eq_zero_of_card_gt x r hgt, ENNReal.ofReal_zero]

lemma roundSetDist_support_card_le (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : ∀ S ∈ (A.roundSetDist x r).support, (S.card : ℝ) ≤ (t : ℝ) := fun S hS ↦ by
  exact_mod_cast A.roundSetDist_support_card_le_nat x r S hS

/-- Round-`r` index query weight `w_i^{(r, t)}(x) = ⟨ψ_r(x) | Π_i^{(t)} | ψ_r(x)⟩`. -/
noncomputable def roundIndexWeight (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) : ℝ :=
  ∑ p : QueryTuple N t × W,
    if i ∈ queriedSet p.1 then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0

lemma roundIndexWeight_eq_sum (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) :
    A.roundIndexWeight x r i =
      ∑ p : QueryTuple N t × W,
        if i ∈ queriedSet p.1 then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 := by rfl

/-- Total index query weight `W_i^{(t)}(x) = ∑_{r ∈ [d]} w_i^{(r, t)}(x)`. -/
noncomputable def totalIndexWeight (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (i : Fin N) : ℝ :=
  ∑ r : Fin d, A.roundIndexWeight x r i

lemma totalIndexWeight_eq_sum (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) :
    A.totalIndexWeight x i = ∑ r : Fin d, A.roundIndexWeight x r i := by rfl

lemma roundIndexWeight_eq_marginalWeight (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) :
    A.roundIndexWeight x r i = marginalWeight (A.roundSetDist x r) i := by
  rw [marginalWeight_eq_sum]
  unfold roundIndexWeight
  simp_rw [roundSetDist_toReal, roundSetWeight]
  have h1 : ∑ S : Finset (Fin N), (if i ∈ S then ∑ p : QueryTuple N t × W,
      if queriedSet p.1 = S then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 else 0) =
      ∑ S : Finset (Fin N), ∑ p : QueryTuple N t × W,
        if i ∈ S ∧ queriedSet p.1 = S then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hi
    · refine Finset.sum_congr rfl fun p _ ↦ by simp [hi]
    · simp [hi]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (queriedSet p.1)]
  · simp
  · intro S _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma roundIndexWeight_nonneg (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) : 0 ≤ A.roundIndexWeight x r i := by
  rw [roundIndexWeight_eq_marginalWeight]; exact marginalWeight_nonneg _ _

lemma roundIndexWeight_le_one (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) : A.roundIndexWeight x r i ≤ 1 := by
  rw [roundIndexWeight_eq_marginalWeight, marginalWeight_eq_hitProb_singleton]
  exact hitProb_le_one _ _

lemma totalIndexWeight_nonneg (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (i : Fin N) : 0 ≤ A.totalIndexWeight x i :=
  Finset.sum_nonneg fun r _ ↦ A.roundIndexWeight_nonneg x r i

/-- Sum of `t`-parallel round index query weights is at most `t`. -/
lemma sum_roundIndexWeight_le (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (r : Fin d) : ∑ i : Fin N, A.roundIndexWeight x r i ≤ (t : ℝ) := by
  simp_rw [roundIndexWeight_eq_marginalWeight]
  exact sum_marginalWeight_le (A.roundSetDist_support_card_le x r)

lemma sum_totalIndexWeight_le (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    ∑ i : Fin N, A.totalIndexWeight x i ≤ (d : ℝ) * (t : ℝ) := by
  unfold totalIndexWeight
  rw [Finset.sum_comm]
  calc ∑ r : Fin d, ∑ i : Fin N, A.roundIndexWeight x r i
      ≤ ∑ _r : Fin d, (t : ℝ) := Finset.sum_le_sum fun r _ ↦ A.sum_roundIndexWeight_le x r
    _ = (d : ℝ) * (t : ℝ) := by simp

lemma hitProb_roundSetDist_eq_norm_sq_projInter (A : ParallelQuantumAlg N t d W)
    (x : Fin N → Bool) (r : Fin d) (B : Finset (Fin N)) :
    hitProb (A.roundSetDist x r) B = ‖projInter B (A.preQueryState x r)‖ ^ 2 := by
  rw [norm_sq_projInter]
  rw [hitProb_eq_sum]
  simp_rw [roundSetDist_toReal, roundSetWeight]
  have h1 : ∑ S : Finset (Fin N), (if (S ∩ B).Nonempty then ∑ p : QueryTuple N t × W,
      if queriedSet p.1 = S then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 else 0) =
      ∑ S : Finset (Fin N), ∑ p : QueryTuple N t × W,
        if (S ∩ B).Nonempty ∧ queriedSet p.1 = S then
          ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hB
    · refine Finset.sum_congr rfl fun p _ ↦ by simp [hB]
    · simp [hB]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (queriedSet p.1)]
  · simp
  · intro S _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma distD_roundSetDist_eq_norm_sq_projInter (A : ParallelQuantumAlg N t d W)
    (x y : Fin N → Bool) (r : Fin d) :
    distD (A.roundSetDist x r) x y = ‖projInter (hammingDiff x y) (A.preQueryState x r)‖ ^ 2 := by
  rw [distD_eq_hitProb]
  exact A.hitProb_roundSetDist_eq_norm_sq_projInter x r (hammingDiff x y)

lemma distD_roundSetDist_le_distW_roundIndexWeight (A : ParallelQuantumAlg N t d W)
    (x y : Fin N → Bool) (r : Fin d) :
    distD (A.roundSetDist x r) x y ≤ distW (A.roundIndexWeight x r) x y := by
  have h : A.roundIndexWeight x r = marginalWeight (A.roundSetDist x r) :=
    funext (A.roundIndexWeight_eq_marginalWeight x r)
  rw [h]
  exact distD_le_distW_marginal _ x y

/-- `η`-regularity:
every coordinate has expected total query weight at most `η`. -/
def IsRegular (A : ParallelQuantumAlg N t d W) (η : ℝ) : Prop :=
  ∀ i : Fin N, 𝔼 x : Fin N → Bool, A.totalIndexWeight x i ≤ η

lemma isRegular_iff (A : ParallelQuantumAlg N t d W) {η : ℝ} :
    A.IsRegular η ↔ ∀ i : Fin N, 𝔼 x : Fin N → Bool, A.totalIndexWeight x i ≤ η := by rfl

lemma IsRegular.le {A : ParallelQuantumAlg N t d W} {η : ℝ} (h : A.IsRegular η) (i : Fin N) :
    𝔼 x : Fin N → Bool, A.totalIndexWeight x i ≤ η := h i

lemma IsRegular.mono {A : ParallelQuantumAlg N t d W} {η η' : ℝ}
    (h : A.IsRegular η) (hη : η ≤ η') : A.IsRegular η' := fun i ↦ (h i).trans hη

lemma roundIndexWeight_le_totalIndexWeight (A : ParallelQuantumAlg N t d W)
    (x : Fin N → Bool) (r : Fin d) (i : Fin N) :
    A.roundIndexWeight x r i ≤ A.totalIndexWeight x i :=
  Finset.single_le_sum (fun r' _ ↦ A.roundIndexWeight_nonneg x r' i) (Finset.mem_univ r)

end ParallelQuantumAlg

/-- Accepting inputs `Acc_f = {x : f(x) ≥ 2/3}`. -/
noncomputable def accSet {N : ℕ} (f : (Fin N → Bool) → ℝ) : Finset (Fin N → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ (2 / 3 : ℝ) ≤ f x

/-- Rejecting inputs `Rej_f = {x : f(x) ≤ 1/3}`. -/
noncomputable def rejSet {N : ℕ} (f : (Fin N → Bool) → ℝ) : Finset (Fin N → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ f x ≤ (1 / 3 : ℝ)

lemma mem_accSet {N : ℕ} {f : (Fin N → Bool) → ℝ} {x : Fin N → Bool} :
    x ∈ accSet f ↔ (2 / 3 : ℝ) ≤ f x := by
  classical
  simp [accSet]

lemma mem_rejSet {N : ℕ} {f : (Fin N → Bool) → ℝ} {x : Fin N → Bool} :
    x ∈ rejSet f ↔ f x ≤ (1 / 3 : ℝ) := by
  classical
  simp [rejSet]

/-! ### Hybrid Method -/

/-- General distinguishability constraint for any contractive linear operator `M_0` on a complex
inner product space:
`‖ψ - φ‖^2 ≥ (√(‖M_0 ψ‖^2) - √(‖M_0 φ‖^2))^2 + (√(1 - ‖M_0 ψ‖^2) - √(1 - ‖M_0 φ‖^2))^2`. -/
theorem norm_sub_sq_ge_hellinger {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →ₗ[ℂ] E) (hM : ∀ v, ‖M v‖ ≤ ‖v‖)
    {ψ φ : E} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (Real.sqrt (‖M ψ‖ ^ 2) - Real.sqrt (‖M φ‖ ^ 2)) ^ 2 +
      (Real.sqrt (1 - ‖M ψ‖ ^ 2) - Real.sqrt (1 - ‖M φ‖ ^ 2)) ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
  set p := ‖M ψ‖ ^ 2
  set q := ‖M φ‖ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hq0 : 0 ≤ q := sq_nonneg _
  have hp1 : p ≤ 1 := by
    have := hM ψ; rw [hψ] at this; nlinarith [norm_nonneg (M ψ)]
  have hq1 : q ≤ 1 := by
    have := hM φ; rw [hφ] at this; nlinarith [norm_nonneg (M φ)]
  -- Positive semidefinite sesquilinear form `B(u, v) = ⟪u, v⟫ - ⟪M u, M v⟫`.
  let B : E → E → ℂ := fun u v ↦ ⟪u, v⟫_ℂ - ⟪M u, M v⟫_ℂ
  have hB_diag : ∀ u, (B u u).re = ‖u‖ ^ 2 - ‖M u‖ ^ 2 := fun u ↦ by
    simp [B, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hB_nonneg : ∀ u, 0 ≤ (B u u).re := fun u ↦ by
    rw [hB_diag]
    nlinarith [hM u, norm_nonneg u, norm_nonneg (M u)]
  -- Cauchy–Schwarz for `B`: `‖B φ ψ‖ ≤ √((1 - q) * (1 - p))`.
  have hB_cs : ‖B φ ψ‖ ≤ Real.sqrt ((1 - q) * (1 - p)) := by
    have hsq : ‖B φ ψ‖ ^ 2 ≤ (1 - q) * (1 - p) := by
      by_cases h0 : B φ ψ = 0
      · rw [h0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (by linarith) (by linarith)
      · set ζ : ℂ := starRingEnd ℂ (B φ ψ) / (‖B φ ψ‖ : ℂ)
        have hζ_norm : ‖ζ‖ = 1 := by
          simp only [ζ, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg
            (norm_nonneg _)]
          exact div_self (norm_ne_zero_iff.mpr h0)
        have hζ_mul : (ζ * B φ ψ).re = ‖B φ ψ‖ := by
          have h1 : starRingEnd ℂ (B φ ψ) * B φ ψ = ((‖B φ ψ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']
            simp
          have h2 : ζ * B φ ψ = (‖B φ ψ‖ : ℂ) := by
            simp only [ζ, div_mul_eq_mul_div, h1]
            have hne : (‖B φ ψ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
            rw [sq, Complex.ofReal_mul]
            exact mul_div_cancel_right₀ _ hne
          rw [h2, Complex.ofReal_re]
        have hquad : ∀ t : ℝ, 0 ≤ (1 - q) + 2 * t * ‖B φ ψ‖ + t ^ 2 * (1 - p) := by
          intro t
          have hnn := hB_nonneg (φ + ((t : ℂ) * ζ) • ψ)
          have hexp : (B (φ + ((t : ℂ) * ζ) • ψ) (φ + ((t : ℂ) * ζ) • ψ)).re =
              (B φ φ).re + 2 * t * (ζ * B φ ψ).re + t ^ 2 * (B ψ ψ).re := by
            have hlin : B (φ + ((t : ℂ) * ζ) • ψ) (φ + ((t : ℂ) * ζ) • ψ) =
                B φ φ + ((t : ℂ) * ζ) * B φ ψ +
                  starRingEnd ℂ ((t : ℂ) * ζ) * B ψ φ +
                  (starRingEnd ℂ ((t : ℂ) * ζ) * ((t : ℂ) * ζ)) * B ψ ψ := by
              simp only [B, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
                inner_smul_right]
              ring
            have hconj : B ψ φ = starRingEnd ℂ (B φ ψ) := by
              simp only [B, map_sub, inner_conj_symm]
            have hnorm_tz : starRingEnd ℂ ((t : ℂ) * ζ) * ((t : ℂ) * ζ) = ((t ^ 2 : ℝ) : ℂ) := by
              rw [map_mul, Complex.conj_ofReal]
              have hζ2 : starRingEnd ℂ ζ * ζ = 1 := by
                rw [Complex.conj_mul', hζ_norm]
                simp
              calc (t : ℂ) * starRingEnd ℂ ζ * ((t : ℂ) * ζ)
                  = ((t : ℂ) * (t : ℂ)) * (starRingEnd ℂ ζ * ζ) := by ring
                _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hζ2, mul_one, sq, Complex.ofReal_mul]
            rw [hlin, hconj, hnorm_tz]
            have hpair : starRingEnd ℂ ((t : ℂ) * ζ) * starRingEnd ℂ (B φ ψ) =
                starRingEnd ℂ (((t : ℂ) * ζ) * B φ ψ) := (map_mul _ _ _).symm
            rw [hpair]
            have hre : (((t : ℂ) * ζ) * B φ ψ).re = t * (ζ * B φ ψ).re := by
              rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              ring
            have hre2 : ((((t ^ 2 : ℝ) : ℂ)) * B ψ ψ).re = t ^ 2 * (B ψ ψ).re := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              ring
            simp only [Complex.add_re, Complex.conj_re, hre, hre2]
            ring
          rw [hexp, hζ_mul, hB_diag φ, hB_diag ψ, hφ, hψ, one_pow] at hnn
          exact hnn
        by_cases h1p : 1 - p = 0
        · have hlin := hquad (-((1 - q) + 1) / (2 * ‖B φ ψ‖))
          have hpos : 0 < ‖B φ ψ‖ := norm_pos_iff.mpr h0
          rw [h1p, mul_zero, add_zero] at hlin
          have hsimp : 2 * (-((1 - q) + 1) / (2 * ‖B φ ψ‖)) * ‖B φ ψ‖ = -((1 - q) + 1) := by
            field_simp [hpos.ne']
          linarith
        · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (Ne.symm h1p)
          have hmin := hquad (-‖B φ ψ‖ / (1 - p))
          have hsimp : (1 - q) + 2 * (-‖B φ ψ‖ / (1 - p)) * ‖B φ ψ‖ +
              (-‖B φ ψ‖ / (1 - p)) ^ 2 * (1 - p) =
              ((1 - q) * (1 - p) - ‖B φ ψ‖ ^ 2) / (1 - p) := by
            field_simp [h1p_pos.ne']
            ring
          rw [hsimp, div_nonneg_iff] at hmin
          rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hinner : ‖⟪φ, ψ⟫_ℂ‖ ≤ Real.sqrt (p * q) + Real.sqrt ((1 - q) * (1 - p)) := by
    have hsplit : ⟪φ, ψ⟫_ℂ = ⟪M φ, M ψ⟫_ℂ + B φ ψ := by simp [B]
    have h1 : ‖⟪M φ, M ψ⟫_ℂ‖ ≤ Real.sqrt (p * q) := by
      calc ‖⟪M φ, M ψ⟫_ℂ‖ ≤ ‖M φ‖ * ‖M ψ‖ := norm_inner_le_norm _ _
        _ = Real.sqrt (p * q) := by
            rw [Real.sqrt_mul hp0, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
              mul_comm]
    calc ‖⟪φ, ψ⟫_ℂ‖ = ‖⟪M φ, M ψ⟫_ℂ + B φ ψ‖ := by rw [hsplit]
      _ ≤ ‖⟪M φ, M ψ⟫_ℂ‖ + ‖B φ ψ‖ := norm_add_le _ _
      _ ≤ Real.sqrt (p * q) + Real.sqrt ((1 - q) * (1 - p)) := add_le_add h1 hB_cs
  have hnorm_sub : ‖ψ - φ‖ ^ 2 = 2 - 2 * (⟪φ, ψ⟫_ℂ).re := by
    rw [@norm_sub_sq ℂ E _ _ _ ψ φ, hψ, hφ]
    have hre : RCLike.re ⟪ψ, φ⟫_ℂ = (⟪φ, ψ⟫_ℂ).re := by
      change (⟪ψ, φ⟫_ℂ).re = (⟪φ, ψ⟫_ℂ).re
      rw [← inner_conj_symm φ ψ, Complex.conj_re]
    rw [hre]
    ring
  have hre_le : (⟪φ, ψ⟫_ℂ).re ≤ ‖⟪φ, ψ⟫_ℂ‖ := Complex.re_le_norm _
  have hhell : (Real.sqrt p - Real.sqrt q) ^ 2 +
      (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 =
      2 - 2 * (Real.sqrt (p * q) + Real.sqrt ((1 - q) * (1 - p))) := by
    have hsq1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
    have hsq3 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    have hsq4 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
    have hmul1 : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := Real.sqrt_mul hp0 q
    have hmul2 : Real.sqrt ((1 - q) * (1 - p)) = Real.sqrt (1 - q) * Real.sqrt (1 - p) :=
      Real.sqrt_mul (by linarith) (1 - p)
    rw [hmul1, hmul2]
    nlinarith
  rw [hhell, hnorm_sub]
  linarith

namespace ParallelQuantumAlg

variable {N t d : ℕ} {W : Type*} [Fintype W]

/-- **Hybrid Method (i) — Initial condition**. -/
theorem hybrid_method_initial (A : ParallelQuantumAlg N t d W) (hd : 0 < d)
    (x y : Fin N → Bool) :
    ‖A.preQueryState x ⟨0, hd⟩ - A.preQueryState y ⟨0, hd⟩‖ = 0 := by
  rw [A.preQueryState_zero_eq hd x y, sub_self, norm_zero]

/-- **Hybrid Method (ii) — Progress evolution (left)**. -/
theorem hybrid_method_progress_left (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool)
    (k : ℕ) (hk : k + 1 < d) :
    ‖A.preQueryState x ⟨k + 1, hk⟩ - A.preQueryState y ⟨k + 1, hk⟩‖ ≤
      ‖A.preQueryState x ⟨k, Nat.lt_of_succ_lt hk⟩ -
          A.preQueryState y ⟨k, Nat.lt_of_succ_lt hk⟩‖ +
        2 * ‖projInter (hammingDiff x y) (A.preQueryState x ⟨k, Nat.lt_of_succ_lt hk⟩)‖ := by
  set r : Fin d := ⟨k, Nat.lt_of_succ_lt hk⟩
  have h1 : A.preQueryState x ⟨k + 1, hk⟩ - A.preQueryState y ⟨k + 1, hk⟩ =
      A.unitary ⟨k + 1, hk⟩
        (parallelPhaseOracle x (A.preQueryState x r) -
          parallelPhaseOracle y (A.preQueryState y r)) := by
    simp only [preQueryState, stateAfterRounds, map_sub]
    rfl
  rw [h1, LinearIsometry.norm_map]
  have hsplit : parallelPhaseOracle x (A.preQueryState x r) -
        parallelPhaseOracle y (A.preQueryState y r) =
      (parallelPhaseOracle x (A.preQueryState x r) -
          parallelPhaseOracle y (A.preQueryState x r)) +
        parallelPhaseOracle y (A.preQueryState x r - A.preQueryState y r) := by
    simp [map_sub]
  rw [hsplit]
  calc ‖(parallelPhaseOracle x (A.preQueryState x r) -
            parallelPhaseOracle y (A.preQueryState x r)) +
          parallelPhaseOracle y (A.preQueryState x r - A.preQueryState y r)‖
      ≤ ‖parallelPhaseOracle x (A.preQueryState x r) -
            parallelPhaseOracle y (A.preQueryState x r)‖ +
          ‖parallelPhaseOracle y (A.preQueryState x r - A.preQueryState y r)‖ := norm_add_le _ _
    _ ≤ 2 * ‖projInter (hammingDiff x y) (A.preQueryState x r)‖ +
          ‖A.preQueryState x r - A.preQueryState y r‖ := by
        rw [LinearIsometry.norm_map]
        linarith [norm_parallelPhaseOracle_sub_le x y (A.preQueryState x r)]
    _ = ‖A.preQueryState x r - A.preQueryState y r‖ +
          2 * ‖projInter (hammingDiff x y) (A.preQueryState x r)‖ := add_comm _ _

/-- **Hybrid Method (ii) — Progress evolution (right)**. -/
theorem hybrid_method_progress_right (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool)
    (k : ℕ) (hk : k + 1 < d) :
    ‖A.preQueryState x ⟨k + 1, hk⟩ - A.preQueryState y ⟨k + 1, hk⟩‖ ≤
      ‖A.preQueryState x ⟨k, Nat.lt_of_succ_lt hk⟩ -
          A.preQueryState y ⟨k, Nat.lt_of_succ_lt hk⟩‖ +
        2 * ‖projInter (hammingDiff x y) (A.preQueryState y ⟨k, Nat.lt_of_succ_lt hk⟩)‖ := by
  have h := A.hybrid_method_progress_left y x k hk
  rw [norm_sub_rev, norm_sub_rev (A.preQueryState y _), hammingDiff_comm] at h
  exact h

/-- **Hybrid Method (iii) — Distinguishability constraint**. -/
theorem hybrid_method_distinguish (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool) :
    (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 +
      (Real.sqrt (1 - A.acceptProb x) - Real.sqrt (1 - A.acceptProb y)) ^ 2 ≤
      ‖A.finalState x - A.finalState y‖ ^ 2 :=
  norm_sub_sq_ge_hellinger A.measOp A.measOp_contractive (A.norm_finalState x) (A.norm_finalState y)

/-- Telescoping hybrid bound on `‖stateAfterRounds x k - stateAfterRounds y k‖`. -/
lemma norm_stateAfterRounds_sub_le (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool)
    (k : ℕ) (hk : k ≤ d) :
    ‖A.stateAfterRounds x k hk - A.stateAfterRounds y k hk‖ ≤
      2 * ∑ r : Fin k,
        Real.sqrt (distD (A.roundSetDist x ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) x y) := by
  induction k with
  | zero => simp [stateAfterRounds]
  | succ k ih =>
    have hsplit : A.stateAfterRounds x (k + 1) hk - A.stateAfterRounds y (k + 1) hk =
        (parallelPhaseOracle x (A.preQueryState x ⟨k, hk⟩) -
            parallelPhaseOracle y (A.preQueryState x ⟨k, hk⟩)) +
          parallelPhaseOracle y
            (A.unitary ⟨k, hk⟩
              (A.stateAfterRounds x k (Nat.le_of_succ_le hk) -
                A.stateAfterRounds y k (Nat.le_of_succ_le hk))) := by
      simp only [stateAfterRounds, preQueryState, map_sub]
      abel
    have hstep : ‖A.stateAfterRounds x (k + 1) hk - A.stateAfterRounds y (k + 1) hk‖ ≤
        2 * ‖projInter (hammingDiff x y) (A.preQueryState x ⟨k, hk⟩)‖ +
          ‖A.stateAfterRounds x k (Nat.le_of_succ_le hk) -
            A.stateAfterRounds y k (Nat.le_of_succ_le hk)‖ := by
      rw [hsplit]
      calc ‖(parallelPhaseOracle x (A.preQueryState x ⟨k, hk⟩) -
                parallelPhaseOracle y (A.preQueryState x ⟨k, hk⟩)) +
              parallelPhaseOracle y
                (A.unitary ⟨k, hk⟩
                  (A.stateAfterRounds x k (Nat.le_of_succ_le hk) -
                    A.stateAfterRounds y k (Nat.le_of_succ_le hk)))‖
          ≤ ‖parallelPhaseOracle x (A.preQueryState x ⟨k, hk⟩) -
                parallelPhaseOracle y (A.preQueryState x ⟨k, hk⟩)‖ +
              ‖parallelPhaseOracle y
                (A.unitary ⟨k, hk⟩
                  (A.stateAfterRounds x k (Nat.le_of_succ_le hk) -
                    A.stateAfterRounds y k (Nat.le_of_succ_le hk)))‖ := norm_add_le _ _
        _ ≤ 2 * ‖projInter (hammingDiff x y) (A.preQueryState x ⟨k, hk⟩)‖ +
              ‖A.stateAfterRounds x k (Nat.le_of_succ_le hk) -
                A.stateAfterRounds y k (Nat.le_of_succ_le hk)‖ := by
            rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
            linarith [norm_parallelPhaseOracle_sub_le x y (A.preQueryState x ⟨k, hk⟩)]
    have hsqrt : ‖projInter (hammingDiff x y) (A.preQueryState x ⟨k, hk⟩)‖ =
        Real.sqrt (distD (A.roundSetDist x ⟨k, hk⟩) x y) := by
      rw [A.distD_roundSetDist_eq_norm_sq_projInter x y ⟨k, hk⟩, Real.sqrt_sq (norm_nonneg _)]
    rw [Fin.sum_univ_castSucc, mul_add]
    have hih := ih (Nat.le_of_succ_le hk)
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith [hstep, hih]

/-- **Hybrid method implication (i) — Initial condition for index query weights**. -/
theorem quantum_model_initial_index (A : ParallelQuantumAlg N t d W) (hd : 0 < d)
    (i : Fin N) (x y : Fin N → Bool) :
    A.roundIndexWeight x ⟨0, hd⟩ i = A.roundIndexWeight y ⟨0, hd⟩ i := by
  simp [roundIndexWeight, A.preQueryState_zero_eq hd x y]

/-- **Hybrid method implication (i) — Initial condition for set query weights**. -/
theorem quantum_model_initial_set (A : ParallelQuantumAlg N t d W) (hd : 0 < d)
    (S : Finset (Fin N)) (x y : Fin N → Bool) :
    A.roundSetWeight x ⟨0, hd⟩ S = A.roundSetWeight y ⟨0, hd⟩ S := by
  simp [roundSetWeight, A.preQueryState_zero_eq hd x y]

/-- **Hybrid method implication (iii) — Distinguishability constraint**. -/
theorem quantum_model_distinguish (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool) :
    (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 ≤
      (2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 ∧
    (2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 ≤
      (2 * ∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y)) ^ 2 := by
  have h1 : (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 ≤
      ‖A.finalState x - A.finalState y‖ ^ 2 := by
    linarith [A.hybrid_method_distinguish x y,
      sq_nonneg (Real.sqrt (1 - A.acceptProb x) - Real.sqrt (1 - A.acceptProb y))]
  have h2 := A.norm_stateAfterRounds_sub_le x y d le_rfl
  simp only [Fin.eta] at h2
  have h2sq : ‖A.finalState x - A.finalState y‖ ^ 2 ≤
      (2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 := by
    have hsum0 : 0 ≤ 2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    change ‖A.stateAfterRounds x d le_rfl - A.stateAfterRounds y d le_rfl‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (A.stateAfterRounds x d le_rfl - A.stateAfterRounds y d le_rfl)]
  have h3 : ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y) ≤
      ∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y) :=
    Finset.sum_le_sum fun r _ ↦
      Real.sqrt_le_sqrt (A.distD_roundSetDist_le_distW_roundIndexWeight x y r)
  have h3sq : (2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 ≤
      (2 * ∑ r : Fin d, Real.sqrt (distW (A.roundIndexWeight x r) x y)) ^ 2 := by
    have hsum0 : 0 ≤ ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    nlinarith
  exact ⟨h1.trans h2sq, h3sq⟩

/-- **Hybrid method implication (ii) — Progress evolution for binary tests on subsets**
(exact constant `1/8`). -/
theorem quantum_model_progress_test (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool)
    (r : Fin d) (φ : Finset (Fin N) → Bool) {γ : ℝ} (hγ : 0 ≤ γ)
    (hx : γ ≤ ∑ S : Finset (Fin N), if φ S then A.roundSetWeight x r S else 0)
    (hy : (∑ S : Finset (Fin N), if φ S then A.roundSetWeight y r S else 0) ≤ γ / 2) :
    (1 / 8 : ℝ) * Real.sqrt γ ≤
      ∑ r' : Fin r.val,
        Real.sqrt (distD (A.roundSetDist x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) ∧
    ∑ r' : Fin r.val,
        Real.sqrt (distD (A.roundSetDist x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) ≤
      ∑ r' : Fin r.val,
        Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) := by
  -- Define the contractive projector `M_φ = U_r† Π_φ U_r` on the state after `r` rounds.
  let Pφ : ParallelState N t W →ₗ[ℂ] ParallelState N t W :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p ↦ if φ (queriedSet p.1) then ψ.ofLp p else 0
      map_add' := fun ψ₁ ψ₂ ↦ by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let M : ParallelState N t W →ₗ[ℂ] ParallelState N t W := Pφ.comp (A.unitary r).toLinearMap
  have hM : ∀ ψ, ‖M ψ‖ ≤ ‖ψ‖ := fun ψ ↦ by
    have hsq : ‖Pφ (A.unitary r ψ)‖ ^ 2 ≤ ‖A.unitary r ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      simp only [Pφ, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs <;> simp
    rw [LinearIsometry.norm_map] at hsq
    change ‖Pφ (A.unitary r ψ)‖ ≤ ‖ψ‖
    nlinarith [norm_nonneg (Pφ (A.unitary r ψ)), norm_nonneg ψ]
  have hprob : ∀ z : Fin N → Bool,
      ‖M (A.stateAfterRounds z r.val r.isLt.le)‖ ^ 2 =
        ∑ S : Finset (Fin N), if φ S then A.roundSetWeight z r S else 0 := fun z ↦ by
    change ‖Pφ (A.preQueryState z r)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    unfold roundSetWeight
    have h1 : ∑ S : Finset (Fin N), (if φ S then ∑ p : QueryTuple N t × W,
        if queriedSet p.1 = S then ‖(A.preQueryState z r).ofLp p‖ ^ 2 else 0 else 0) =
        ∑ S : Finset (Fin N), ∑ p : QueryTuple N t × W,
          if φ S ∧ queriedSet p.1 = S then ‖(A.preQueryState z r).ofLp p‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with hφ
      · refine Finset.sum_congr rfl fun p _ ↦ by simp [hφ]
      · simp [hφ]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (queriedSet p.1)]
    · simp only [Pφ, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, and_true]
      split_ifs <;> simp
    · intro S _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdist := norm_sub_sq_ge_hellinger M hM
    (A.norm_stateAfterRounds x r.val r.isLt.le) (A.norm_stateAfterRounds y r.val r.isLt.le)
  rw [hprob x, hprob y] at hdist
  have hdiff : (1 / 4 : ℝ) * Real.sqrt γ ≤
      Real.sqrt (∑ S, if φ S then A.roundSetWeight x r S else 0) -
        Real.sqrt (∑ S, if φ S then A.roundSetWeight y r S else 0) := by
    have h1 : Real.sqrt γ ≤ Real.sqrt (∑ S, if φ S then A.roundSetWeight x r S else 0) :=
      Real.sqrt_le_sqrt hx
    have h2 : Real.sqrt (∑ S, if φ S then A.roundSetWeight y r S else 0) ≤
        Real.sqrt (γ / 2) := Real.sqrt_le_sqrt hy
    have hhalf : Real.sqrt (γ / 2) = Real.sqrt γ / Real.sqrt 2 := Real.sqrt_div hγ 2
    have hrt2 : (3 / 4 : ℝ) * Real.sqrt 2 ≥ 1 := by
      have : (1 : ℝ) ^ 2 ≤ ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hinv : Real.sqrt γ / Real.sqrt 2 ≤ (3 / 4 : ℝ) * Real.sqrt γ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sqrt_nonneg γ]
    linarith
  have hnorm_ge : (1 / 4 : ℝ) * Real.sqrt γ ≤
      ‖A.stateAfterRounds x r.val r.isLt.le - A.stateAfterRounds y r.val r.isLt.le‖ := by
    have hsq : ((1 / 4 : ℝ) * Real.sqrt γ) ^ 2 ≤
        ‖A.stateAfterRounds x r.val r.isLt.le - A.stateAfterRounds y r.val r.isLt.le‖ ^ 2 := by
      have hsq1 : ((1 / 4 : ℝ) * Real.sqrt γ) ^ 2 ≤
          (Real.sqrt (∑ S, if φ S then A.roundSetWeight x r S else 0) -
            Real.sqrt (∑ S, if φ S then A.roundSetWeight y r S else 0)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg γ]
      linarith [sq_nonneg (Real.sqrt (1 - ∑ S, if φ S then A.roundSetWeight x r S else 0) -
        Real.sqrt (1 - ∑ S, if φ S then A.roundSetWeight y r S else 0))]
    nlinarith [Real.sqrt_nonneg γ,
      norm_nonneg (A.stateAfterRounds x r.val r.isLt.le - A.stateAfterRounds y r.val r.isLt.le)]
  have htele := A.norm_stateAfterRounds_sub_le x y r.val r.isLt.le
  constructor
  · linarith
  · exact Finset.sum_le_sum fun r' _ ↦
      Real.sqrt_le_sqrt (A.distD_roundSetDist_le_distW_roundIndexWeight x y _)

/-- Progress evolution specialized to index query weights. -/
theorem quantum_model_progress_index (A : ParallelQuantumAlg N t d W) (x y : Fin N → Bool)
    (r : Fin d) (i : Fin N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hx : γ ≤ A.roundIndexWeight x r i) (hy : A.roundIndexWeight y r i ≤ γ / 2) :
    (1 / 8 : ℝ) * Real.sqrt γ ≤
      ∑ r' : Fin r.val,
        Real.sqrt (distW (A.roundIndexWeight x ⟨r'.val, lt_trans r'.isLt r.isLt⟩) x y) := by
  have heq : ∀ z : Fin N → Bool,
      (∑ S : Finset (Fin N), if decide (i ∈ S) then A.roundSetWeight z r S else 0) =
        A.roundIndexWeight z r i := fun z ↦ by
    rw [A.roundIndexWeight_eq_marginalWeight z r i, marginalWeight_eq_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by simp
  have h := A.quantum_model_progress_test x y r (fun S ↦ decide (i ∈ S)) hγ
    (by rw [heq x]; exact hx) (by rw [heq y]; exact hy)
  exact h.1.trans h.2

/-! ### Polynomial Degree Bound for `t`-Parallel `d`-Round Algorithms -/

private lemma parallelPhase_mem_lowDegree {N t : ℕ} (q : QueryTuple N t) :
    (fun x : Fin N → Bool ↦ parallelPhase x q) ∈ lowDegree ℂ (Fin N) t := by
  have hprod : ∀ s : Finset (Fin t),
      (fun x : Fin N → Bool ↦ ∏ j ∈ s, match (q j).1 with
        | none => (1 : ℂ)
        | some i => if (q j).2 && x i then (-1 : ℂ) else (1 : ℂ)) ∈
        lowDegree ℂ (Fin N) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using const_mem_lowDegree (R := ℂ) (ι := Fin N) 0 1
    | insert a s ha ih =>
      have hfactor : (fun x : Fin N → Bool ↦ match (q a).1 with
          | none => (1 : ℂ)
          | some i => if (q a).2 && x i then (-1 : ℂ) else (1 : ℂ)) ∈
          lowDegree ℂ (Fin N) 1 := by
        cases hqa : (q a).1 with
        | none => exact const_mem_lowDegree (R := ℂ) (ι := Fin N) 1 1
        | some i =>
          cases hb : (q a).2 with
          | false => simpa using const_mem_lowDegree (R := ℂ) (ι := Fin N) 1 1
          | true =>
            convert Submodule.sub_mem _ (one_mem_lowDegree (R := ℂ) (ι := Fin N) 1)
              (Submodule.smul_mem _ (2 : ℂ) (bitVal_mem_lowDegree (R := ℂ) i)) using 1
            funext x
            cases hx : x i <;> norm_num [bitVal, hx]
      have hmul := mul_mem_lowDegree hfactor ih
      rw [Finset.card_insert_of_notMem ha]
      rw [Nat.add_comm 1 s.card] at hmul
      convert hmul using 1
      funext x
      rw [Finset.prod_insert ha, Pi.mul_apply]
  simpa [parallelPhase] using hprod Finset.univ

private lemma linearMap_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) (p : ι) :
    (L ψ).ofLp p = ∑ q, (L (EuclideanSpace.single q 1)).ofLp p * ψ.ofLp q := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr ψ]
  simp [map_sum, map_smul, mul_comm]

lemma stateAfterRounds_amplitude_mem_lowDegree (A : ParallelQuantumAlg N t d W)
    (k : ℕ) (hk : k ≤ d) (p : QueryTuple N t × W) :
    (fun x : Fin N → Bool ↦ (A.stateAfterRounds x k hk).ofLp p) ∈ lowDegree ℂ (Fin N) (k * t) := by
  classical
  induction k generalizing p with
  | zero =>
    simp only [stateAfterRounds, zero_mul]
    exact const_mem_lowDegree (R := ℂ) (ι := Fin N) 0 (A.initState.ofLp p)
  | succ k ih =>
    have hpre : (fun x ↦
          (A.unitary ⟨k, hk⟩ (A.stateAfterRounds x k (Nat.le_of_succ_le hk))).ofLp p) ∈
        lowDegree ℂ (Fin N) (k * t) := by
      have heq : (fun x ↦
            (A.unitary ⟨k, hk⟩ (A.stateAfterRounds x k (Nat.le_of_succ_le hk))).ofLp p) =
          ∑ q : QueryTuple N t × W, fun x ↦
            ((A.unitary ⟨k, hk⟩) (EuclideanSpace.single q 1)).ofLp p *
              (A.stateAfterRounds x k (Nat.le_of_succ_le hk)).ofLp q := by
        funext x
        have h := linearMap_apply_eq_sum (A.unitary ⟨k, hk⟩).toLinearMap
          (A.stateAfterRounds x k (Nat.le_of_succ_le hk)) p
        simpa [Finset.sum_apply] using h
      rw [heq]
      exact sum_mem_lowDegree _ fun q _ ↦
        Submodule.smul_mem _ _ (ih (Nat.le_of_succ_le hk) q)
    have hmul := mul_mem_lowDegree (parallelPhase_mem_lowDegree p.1) hpre
    rw [Nat.succ_mul, Nat.add_comm (k * t) t]
    exact hmul

/-- **Degree bound for `t`-parallel `d`-round quantum query algorithms**:
the acceptance probability `f(x) = ‖M_0 |Ψ(x)⟩‖^2` has polynomial degree at most `2 d t`. -/
theorem acceptProb_mem_lowDegree (A : ParallelQuantumAlg N t d W) :
    A.acceptProb ∈ lowDegree ℝ (Fin N) (2 * (d * t)) := by
  classical
  have hMamp : ∀ p : QueryTuple N t × W,
      (fun x ↦ (A.measOp (A.finalState x)).ofLp p) ∈ lowDegree ℂ (Fin N) (d * t) := fun p ↦ by
    have heq : (fun x ↦ (A.measOp (A.finalState x)).ofLp p) =
        ∑ q : QueryTuple N t × W, fun x ↦
          (A.measOp (EuclideanSpace.single q 1)).ofLp p * (A.finalState x).ofLp q := by
      funext x
      simpa [Finset.sum_apply] using linearMap_apply_eq_sum A.measOp (A.finalState x) p
    rw [heq]
    exact sum_mem_lowDegree _ fun q _ ↦
      Submodule.smul_mem _ _ (A.stateAfterRounds_amplitude_mem_lowDegree d le_rfl q)
  have heq : A.acceptProb = ∑ p : QueryTuple N t × W,
      ((fun x ↦ ((A.measOp (A.finalState x)).ofLp p).re) ^ 2 +
        (fun x ↦ ((A.measOp (A.finalState x)).ofLp p).im) ^ 2) := by
    funext x
    simp only [acceptProb, EuclideanSpace.norm_sq_eq, Finset.sum_apply, Pi.add_apply,
      Pi.pow_apply, Complex.sq_norm, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq]
  exact sum_mem_lowDegree _ fun p _ ↦ Submodule.add_mem _
    (pow_mem_lowDegree (re_mem_lowDegree (hMamp p)) 2)
    (pow_mem_lowDegree (im_mem_lowDegree (hMamp p)) 2)

/-! ### Nonadaptive (`d = 1`) Heavy-Variable Lemma -/

/-- **Nonadaptive (`d = 1`) algorithms have heavy variables**:
for a 1-round `t`-parallel quantum algorithm with acceptance probability `f` and
`δ = min(Pr[Acc_f], Pr[Rej_f]) ∈ (0, 1)`, there exists `i ∈ [N]` with
`W_i ≥ 1 / (80000 · t · ln(1 / δ))`. -/
theorem nonadaptive_heavy_variable
    (ht : 0 < t) (A : ParallelQuantumAlg N t 1 W)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ ≤ min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))) :
    ∃ i : Fin N, 1 / (80000 * (t : ℝ) * Real.log (1 / δ)) ≤
      𝔼 x : Fin N → Bool, A.totalIndexWeight x i := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  set η := 1 / (80000 * (t : ℝ) * Real.log (1 / δ))
  have hη_pos : 0 < η := by positivity
  by_contra hno
  push Not at hno
  have hweight_const : ∀ x i,
      A.totalIndexWeight x i = A.roundIndexWeight x ⟨0, Nat.zero_lt_one⟩ i :=
    fun x i ↦ by simp [ParallelQuantumAlg.totalIndexWeight]
  have hweight_indep : ∀ x y i, A.totalIndexWeight x i = A.totalIndexWeight y i := fun x y i ↦ by
    rw [hweight_const, hweight_const]
    exact A.quantum_model_initial_index Nat.zero_lt_one i x y
  have hlinf : ∀ x i, A.totalIndexWeight x i ≤ η := fun x i ↦ by
    have hE : 𝔼 y : Fin N → Bool, A.totalIndexWeight y i = A.totalIndexWeight x i := by
      have : ∀ y, A.totalIndexWeight y i = A.totalIndexWeight x i := fun y ↦ hweight_indep y x i
      simp [this]
    linarith [hno i]
  -- Every `x ∈ Rej` has `dist_{W(x)}(x, Acc) ≥ 1 / 100`.
  have hAcc_ne : (accSet A.acceptProb).Nonempty :=
    unifProb_pos_iff.mp (lt_of_lt_of_le hδ0 (hδ.trans (min_le_left _ _)))
  have hdist : ∀ x ∈ rejSet A.acceptProb,
      (1 / 100 : ℝ) ≤ distWSet (A.totalIndexWeight x) x (accSet A.acceptProb) := by
    intro x hx
    rw [le_distWSet_iff _ _ hAcc_ne]
    intro y hy
    have hfx : A.acceptProb x ≤ 1 / 3 := mem_rejSet.mp hx
    have hfy : 2 / 3 ≤ A.acceptProb y := mem_accSet.mp hy
    have hhyb := A.quantum_model_distinguish x y
    have hdiff : (1 / 5 : ℝ) ≤ Real.sqrt (A.acceptProb y) - Real.sqrt (A.acceptProb x) := by
      have h1 : Real.sqrt (2 / 3 : ℝ) ≤ Real.sqrt (A.acceptProb y) := Real.sqrt_le_sqrt hfy
      have h2 : Real.sqrt (A.acceptProb x) ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_le_sqrt hfx
      have hgap : (1 / 5 : ℝ) ≤ Real.sqrt (2 / 3 : ℝ) - Real.sqrt (1 / 3 : ℝ) := by
        have hsq : ((1 / 5 : ℝ) + Real.sqrt (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt (2 / 3 : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]
          have hrt : Real.sqrt (1 / 3 : ℝ) ≤ 3 / 5 := by
            have : (1 / 3 : ℝ) ≤ (3 / 5 : ℝ) ^ 2 := by norm_num
            exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
          have hsq3 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        nlinarith [Real.sqrt_nonneg (1 / 3 : ℝ), Real.sqrt_nonneg (2 / 3 : ℝ)]
      linarith
    have hsq : (1 / 25 : ℝ) ≤ (2 * Real.sqrt (distW (A.totalIndexWeight x) x y)) ^ 2 := by
      have hsub := hhyb.1.trans hhyb.2
      have h1 : (1 / 25 : ℝ) ≤ (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 := by
        nlinarith
      have h2 : ∑ r : Fin 1, Real.sqrt (distW (A.roundIndexWeight x r) x y) =
          Real.sqrt (distW (A.totalIndexWeight x) x y) := by
        rw [Fin.sum_univ_one]
        congr 2
        funext i
        exact (hweight_const x i).symm
      rw [h2] at hsub
      linarith
    have hd0 : 0 ≤ distW (A.totalIndexWeight x) x y :=
      distW_nonneg (A.totalIndexWeight_nonneg x) x y
    rw [mul_pow, Real.sq_sqrt hd0] at hsq
    linarith
  have htal := talagrand_linf (accSet A.acceptProb) A.totalIndexWeight
    (fun x i ↦ A.totalIndexWeight_nonneg x i) ht_pos
    (fun x ↦ by simpa using A.sum_totalIndexWeight_le x) hη_pos (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hrej_le : unifProb (rejSet A.acceptProb) ≤
      unifProbPred fun x ↦ (∀ i, A.totalIndexWeight x i ≤ η) ∧
        (1 / 100 : ℝ) ≤ distWSet (A.totalIndexWeight x) x (accSet A.acceptProb) := by
    rw [unifProb_eq_unifProbPred]
    exact unifProbPred_mono fun x hx ↦ ⟨hlinf x, hdist x hx⟩
  have hprod : δ ^ 2 ≤ Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ))) := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb) :=
          mul_le_mul (hδ.trans (min_le_left _ _)) (hδ.trans (min_le_right _ _)) hδ0.le
            (unifProb_nonneg _)
      _ ≤ unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ (∀ i, A.totalIndexWeight x i ≤ η) ∧
              (1 / 100 : ℝ) ≤ distWSet (A.totalIndexWeight x) x (accSet A.acceptProb)) :=
          mul_le_mul_of_nonneg_left hrej_le (unifProb_nonneg _)
      _ ≤ Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ))) := htal
  have hexp_eq : Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ))) = δ ^ 2 := by
    have hcalc : -(1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ)) = 2 * Real.log δ := by
      have hlogδ : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      simp only [η]
      rw [hlogδ]
      have hlogδ_ne : Real.log δ ≠ 0 := by linarith
      field_simp [ht_pos.ne', hlogδ_ne]
      ring
    rw [hcalc, show (2 : ℝ) * Real.log δ = (2 : ℕ) * Real.log δ by norm_num, Real.exp_nat_mul,
      Real.exp_log hδ0]
  -- Actually we got equality `δ^2 ≤ δ^2`, so strengthen `η` by a factor of `2`?
  -- Wait: `hno` gave STRICT `< η`, so `max_i W_i < η` strictly!
  -- Let's use `η' = max_i W_i < η` (or notice `1 / 80000` works if `η' < η`).
  have hstrict : ∃ η' : ℝ, 0 < η' ∧ η' < η ∧ ∀ x i, A.totalIndexWeight x i ≤ η' := by
    by_cases hN0 : N = 0
    · refine ⟨η / 2, by positivity, by linarith, fun x i ↦ (Fin.elim0 (hN0 ▸ i))⟩
    · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
        (fun i ↦ 𝔼 y : Fin N → Bool, A.totalIndexWeight y i) Finset.univ_nonempty
      set M := 𝔼 y : Fin N → Bool, A.totalIndexWeight y i₀
      have hMlt : M < η := hno i₀
      refine ⟨max M (η / 2), lt_of_lt_of_le (by positivity) (le_max_right _ _),
        max_lt hMlt (by linarith), fun x i ↦ ?_⟩
      have hE : A.totalIndexWeight x i = 𝔼 y : Fin N → Bool, A.totalIndexWeight y i := by
        have : ∀ y, A.totalIndexWeight y i = A.totalIndexWeight x i := fun y ↦ hweight_indep y x i
        simp [this]
      rw [hE]
      exact (hi₀ i (Finset.mem_univ i)).trans (le_max_left _ _)
  obtain ⟨η', hη'0, hη'lt, hlinf'⟩ := hstrict
  have htal' := talagrand_linf (accSet A.acceptProb) A.totalIndexWeight
    (fun x i ↦ A.totalIndexWeight_nonneg x i) ht_pos
    (fun x ↦ by simpa using A.sum_totalIndexWeight_le x) hη'0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
  have hrej_le' : unifProb (rejSet A.acceptProb) ≤
      unifProbPred fun x ↦ (∀ i, A.totalIndexWeight x i ≤ η') ∧
        (1 / 100 : ℝ) ≤ distWSet (A.totalIndexWeight x) x (accSet A.acceptProb) := by
    rw [unifProb_eq_unifProbPred]
    exact unifProbPred_mono fun x hx ↦ ⟨hlinf' x, hdist x hx⟩
  have hprod' : δ ^ 2 ≤ Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η' * (t : ℝ))) := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb) :=
          mul_le_mul (hδ.trans (min_le_left _ _)) (hδ.trans (min_le_right _ _)) hδ0.le
            (unifProb_nonneg _)
      _ ≤ unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ (∀ i, A.totalIndexWeight x i ≤ η') ∧
              (1 / 100 : ℝ) ≤ distWSet (A.totalIndexWeight x) x (accSet A.acceptProb)) :=
          mul_le_mul_of_nonneg_left hrej_le' (unifProb_nonneg _)
      _ ≤ Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η' * (t : ℝ))) := htal'
  have hlt : Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η' * (t : ℝ))) <
      Real.exp (-(1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ))) := by
    apply Real.exp_lt_exp.mpr
    have hdiv : (1 / 100 : ℝ) ^ 2 / (4 * η * (t : ℝ)) < (1 / 100 : ℝ) ^ 2 / (4 * η' * (t : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    rw [neg_div, neg_div]
    linarith
  linarith

end ParallelQuantumAlg

end CslibFrontier.Computability.QueryComplexity.Quantum
