module

public import CslibFrontier.Computability.QueryComplexity.MaxConflict.ConflictVsRand
public import CslibFrontier.Computability.QueryComplexity.MaxConflict.QueryProcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition Theorems for Randomized Query Complexity via Max-Conflict Complexity

Proves the coordinate-collapse reduction, expected outer-query lower bound, and truncated
randomized simulator bound, yielding the max-conflict composition theorem
`(1 / 9) · R_{4/9}(f) · χ̄(g) ≤ R_{1/3}(f ∘ g^n)` and the randomized query composition theorem
`(1 / (9 √52)) · R_{4/9}(f) · √(R_{1/3}(g)) ≤ R_{1/3}(f ∘ g^n)`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Cslib Convexity Probability

namespace CslibFrontier.Computability.QueryComplexity.MaxConflict

/-! ### Part 1: Leaf-extension inequality for non-FULL trees -/

/-- Replace every unlabeled leaf of `T` by a copy of `S`. -/
@[expose] def graftUniform {ι β : Type*} :
    DecisionTree ι Unit → DecisionTree ι β → DecisionTree ι β
  | .leaf (), S => S
  | .node i t₀ t₁, S => .node i (graftUniform t₀ S) (graftUniform t₁ S)

theorem eval_graftUniform {ι β : Type*} (T : DecisionTree ι Unit) (S : DecisionTree ι β)
    (x : ι → Bool) : (graftUniform T S).eval x = S.eval x := by
  induction T with
  | leaf u => cases u; rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x i <;> simp [graftUniform, DecisionTree.eval_node, hx, ih₀, ih₁]

theorem treeComputesPartial_graftUniform {m : ℕ} (T : DecisionTree (Fin m) Unit)
    {S : DecisionTree (Fin m) Bool} {g : PartialBoolFun m} (hS : TreeComputesPartial S g) :
    TreeComputesPartial (graftUniform T S) g := by
  intro x
  rw [eval_graftUniform]
  exact hS x

/-- Unnormalized leaf-reach subdistribution of an unlabeled tree `T` starting from pair `p`:
assigns each conditioned leaf pair `q` the probability `R_T(ℓ; p)` that the conflict random walk
reaches leaf `ℓ` without halting. -/
@[expose] noncomputable def leafSubdist {m : ℕ} :
    DecisionTree (Fin m) Unit → DistPair m → (DistPair m →₀ ℝ)
  | .leaf (), p => Finsupp.single p 1
  | .node i t₀ t₁, p =>
    let p₀ := coordProb p.1 i false
    let p₁ := coordProb p.2 i false
    (min p₀ p₁) • leafSubdist t₀ (condPairOr p i false) +
      (min (1 - p₀) (1 - p₁)) • leafSubdist t₁ (condPairOr p i true)

theorem leafSubdist_nonneg {m : ℕ} (T : DecisionTree (Fin m) Unit) (p q : DistPair m) :
    0 ≤ leafSubdist T p q := by
  classical
  induction T generalizing p with
  | leaf u =>
    cases u
    simp only [leafSubdist, Finsupp.single_apply]
    split_ifs <;> norm_num
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [leafSubdist, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h0 : 0 ≤ min (coordProb p.1 i false) (coordProb p.2 i false) :=
      le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
    have h1 : 0 ≤ min (1 - coordProb p.1 i false) (1 - coordProb p.2 i false) :=
      le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
    have := ih₀ (condPairOr p i false)
    have := ih₁ (condPairOr p i true)
    positivity

theorem leafSubdist_sum {m : ℕ} (T : DecisionTree (Fin m) Unit) (p : DistPair m) :
    (leafSubdist T p).sum (fun _ w => w) = 1 - haltProb T p := by
  induction T generalizing p with
  | leaf u =>
    cases u
    simp [leafSubdist, haltProb]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [leafSubdist, haltProb]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]
    rw [ih₀, ih₁]
    linarith [abs_sub_add_min_add_min_one_sub (coordProb p.1 i false) (coordProb p.2 i false)]

theorem leafSubdist_support_consistent {m : ℕ} {g : PartialBoolFun m}
    (T : DecisionTree (Fin m) Unit) {p : DistPair m} (hp : PairConsistentWith p g) :
    ∀ q ∈ (leafSubdist T p).support, PairConsistentWith q g := by
  classical
  induction T generalizing p with
  | leaf u =>
    cases u
    intro q hq
    have hqp : q = p := by simpa [leafSubdist] using hq
    exact hqp ▸ hp
  | node i t₀ t₁ ih₀ ih₁ =>
    intro q hq
    simp only [leafSubdist] at hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with h0 | h1
    · exact ih₀ (hp.condPairOr i false) q (Finsupp.support_smul h0)
    · exact ih₁ (hp.condPairOr i true) q (Finsupp.support_smul h1)

theorem visitExp_graftUniform {m : ℕ} {β : Type*} (T : DecisionTree (Fin m) Unit)
    (S : DecisionTree (Fin m) β) (p : DistPair m) :
    visitExp (graftUniform T S) p =
      visitExp T p + (leafSubdist T p).sum fun q w => w * visitExp S q := by
  induction T generalizing p with
  | leaf u =>
    cases u
    simp [graftUniform, visitExp, leafSubdist]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [graftUniform, visitExp, leafSubdist]
    rw [ih₀, ih₁, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_smul_index' (fun _ => zero_mul _),
      Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    ring

/-- **Key leaf-extension inequality**: for any unlabeled tree `T` on `{0,1}^m` and any consistent
family `Q` for `g`,
`minConflictFamily g Q ≤ visitExpFamily T Q + (1 - haltProbFamily T Q) · χ̄(g)`. -/
theorem leaf_extension_ineq {m : ℕ} {g : PartialBoolFun m} (T : DecisionTree (Fin m) Unit)
    {Q : DistPairFamily m} (hQ : FamilyConsistentWith Q g) :
    minConflictFamily g Q ≤
      visitExpFamily T Q + (1 - haltProbFamily T Q) * maxConflictComplexity g := by
  classical
  -- Aggregate unnormalized leaf measure `M = ∑_{p ~ Q} Q(p) • leafSubdist T p`
  let M : DistPair m →₀ ℝ := Q.weights.sum fun p w => w • leafSubdist T p
  have hM_nonneg : ∀ q, 0 ≤ M q := by
    intro q
    dsimp only [M]
    rw [Finsupp.sum_apply]
    exact Finset.sum_nonneg fun p _ => by
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (Q.weights_nonneg p) (leafSubdist_nonneg T p q)
  have hM_supp : ∀ q ∈ M.support, PairConsistentWith q g := by
    intro q hq
    have hne : M q ≠ 0 := Finsupp.mem_support_iff.mp hq
    dsimp only [M] at hne
    rw [Finsupp.sum_apply] at hne
    obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hterm
    exact leafSubdist_support_consistent T (hQ p hp) q (Finsupp.mem_support_iff.mpr hterm.2)
  have hM_sum_fn (F : DistPair m → ℝ) :
      M.sum (fun q w => w * F q) =
        Q.weights.sum fun p w => w * (leafSubdist T p).sum fun q v => v * F q := by
    dsimp only [M]
    rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
  have hM_total : M.sum (fun _ w => w) = 1 - haltProbFamily T Q := by
    have h1 := hM_sum_fn (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have h2 : (Q.weights.sum fun p w => w * (leafSubdist T p).sum fun _ v => v) =
        Q.weights.sum fun p w => w * (1 - haltProb T p) := by
      refine Finsupp.sum_congr fun p _ => by rw [leafSubdist_sum]
    rw [h2]
    unfold haltProbFamily Finsupp.sum
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have htot : ∑ p ∈ Q.weights.support, Q.weights p = 1 := Q.total
    rw [htot]
  have hrem_nn : 0 ≤ 1 - haltProbFamily T Q := by
    rw [← hM_total]
    exact Finset.sum_nonneg fun q _ => hM_nonneg q
  have hgraft_eq (S : DecisionTree (Fin m) Bool) (hS : TreeComputesPartial S g) :
      conflictFamily (graftUniform T S) Q =
        visitExpFamily T Q + M.sum fun q w => w * visitExp S q := by
    rw [conflictFamily_eq_visitExpFamily_of_full
      (isFullFamily_of_computes (treeComputesPartial_graftUniform T hS) hQ)]
    rw [hM_sum_fn]
    unfold visitExpFamily Finsupp.sum
    simp_rw [visitExp_graftUniform, mul_add, Finset.sum_add_distrib]
    rfl
  rcases eq_or_lt_of_le hrem_nn with hzero | hpos
  · -- `1 - haltProbFamily T Q = 0`: `M = 0`, attach any tree `S` computing `g`
    have hM0 : M = 0 := by
      ext q
      have htot0 : ∑ r ∈ M.support, M r = 0 := by
        simpa [Finsupp.sum] using hM_total.trans hzero.symm
      by_cases hq : q ∈ M.support
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hM_nonneg r)).mp htot0 q hq
      · exact Finsupp.notMem_support_iff.mp hq
    obtain ⟨S, hS, -⟩ := exists_treeComputesRel g.toRel_total
    have hle := minConflictFamily_le g Q (treeComputesPartial_graftUniform T hS)
    rw [hgraft_eq S hS, hM0] at hle
    simpa [← hzero] using hle
  · -- `1 - haltProbFamily T Q > 0`: normalize `M` to a consistent family `Q'`
    set r := 1 - haltProbFamily T Q
    let Q' : DistPairFamily m :=
      { weights := r⁻¹ • M
        nonneg := fun q => by
          simp only [Finsupp.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hpos.le) (hM_nonneg q)
        total := by
          rw [Finsupp.sum_smul_index' (fun _ => rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum, hM_total, inv_mul_cancel₀ hpos.ne'] }
    have hQ' : FamilyConsistentWith Q' g := fun q hq => hM_supp q (Finsupp.support_smul hq)
    -- Show `minConflictFamily g Q ≤ visitExpFamily T Q + r * (χ̄(g) + ε)` for every `ε > 0`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : minConflictFamily g Q' < maxConflictComplexity g + ε / r :=
      (minConflictFamily_le_maxConflictComplexity hQ').trans_lt (by
        linarith [div_pos hε hpos])
    obtain ⟨c, ⟨S, hS, rfl⟩, hc⟩ := (csInf_lt_iff (minConflictFamily_bddBelow g Q')
      (minConflictFamily_nonempty g Q')).mp hlt
    have hSfull := conflictFamily_eq_visitExpFamily_of_full (isFullFamily_of_computes hS hQ')
    have hscale : M.sum (fun q w => w * visitExp S q) = r * visitExpFamily S Q' := by
      unfold visitExpFamily Q'
      dsimp only
      rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
      simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hle := minConflictFamily_le g Q (treeComputesPartial_graftUniform T hS)
    rw [hgraft_eq S hS, hscale, ← hSfull] at hle
    have hr_mul : r * conflictFamily S Q' ≤ r * (maxConflictComplexity g + ε / r) :=
      mul_le_mul_of_nonneg_left hc.le hpos.le
    have hr_rhs : r * (maxConflictComplexity g + ε / r) = r * maxConflictComplexity g + ε := by
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']
    linarith

/-! ### Part 2: Coordinate collapse and direct sum query bound -/

/-- Collapse all coordinates `k ≠ i₀` of a multi-block tree `B` using the exact transition
probabilities of the randomized simulation process on fixed `μs, z, queried`, producing a
random 1-block decision tree
on `{0,1}^m` independent of `μs i₀`. -/
@[expose] noncomputable def collapseTree {t m : ℕ} {S : Type*} (i₀ : Fin t) :
    DecisionTree (Fin t × Fin m) S → (Fin t → Bool) → (Fin t → DistPair m) →
      (Fin t → Bool) → StdSimplex ℝ (DecisionTree (Fin m) Unit)
  | .leaf _, _, _, _ => StdSimplex.single (.leaf ())
  | .node (i, j) t₀ t₁, z, μs, queried =>
    if i = i₀ then
      simplexBind (collapseTree i₀ t₀ z μs queried) fun u₀ =>
        (collapseTree i₀ t₁ z μs queried).map fun u₁ => .node j u₀ u₁
    else
      let p₀ := coordProb (μs i).1 j false
      let p₁ := coordProb (μs i).2 j false
      let μs₀ := Function.update μs i (condPairOr (μs i) j false)
      let μs₁ := Function.update μs i (condPairOr (μs i) j true)
      if queried i then
        let p := if z i then p₁ else p₀
        have hp0 : 0 ≤ p := by dsimp only [p]; split_ifs <;> exact coordProb_nonneg _ _ _
        have hp1 : p ≤ 1 := by dsimp only [p]; split_ifs <;> exact coordProb_le_one _ _ _
        simplexMix2 p hp0 hp1 (collapseTree i₀ t₀ z μs₀ queried)
          (collapseTree i₀ t₁ z μs₁ queried)
      else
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
            collapseTree i₀ t₀ z μs₀ queried'
          else
            collapseTree i₀ t₁ z μs₁ queried'
        simplexMix3 w₀ w₁ Δ hw₀ hw₁ hΔ hsum
          (collapseTree i₀ t₀ z μs₀ queried)
          (collapseTree i₀ t₁ z μs₁ queried)
          conflictBranch

private theorem simplexExpect_map_consPath_queried' {t : ℕ} {S : Type*} (b : Bool)
    (μ : StdSimplex ℝ (ProcessOutcome t S)) (i : Fin t) :
    simplexExpect (μ.map (ProcessOutcome.consPath b))
        (fun o => if o.queried i then (1 : ℝ) else 0) =
      simplexExpect μ (fun o => if o.queried i then (1 : ℝ) else 0) := by
  rw [simplexExpect_map]
  rfl

private theorem simplexExpect_map_consPath_counts' {t : ℕ} {S : Type*} (b : Bool)
    (μ : StdSimplex ℝ (ProcessOutcome t S)) (i : Fin t) :
    simplexExpect (μ.map (ProcessOutcome.consPath b)) (fun o => (o.counts i : ℝ)) =
      simplexExpect μ (fun o => (o.counts i : ℝ)) := by
  rw [simplexExpect_map]
  rfl

/-- Monotonicity of `queried` and constancy of `counts` once `queried i₀ = true`. -/
private theorem queryProcessFixed_after_queried {t m : ℕ} {S : Type*} (i₀ : Fin t)
    (B : DecisionTree (Fin t × Fin m) S) (z : Fin t → Bool) (μs : Fin t → DistPair m)
    (queried : Fin t → Bool) (counts : Fin t → ℕ) (hq : queried i₀ = true) :
    simplexExpect (queryProcessFixed B z μs queried counts)
        (fun o => if o.queried i₀ then (1 : ℝ) else 0) = 1 ∧
      simplexExpect (queryProcessFixed B z μs queried counts)
        (fun o => (o.counts i₀ : ℝ)) = (counts i₀ : ℝ) := by
  induction B generalizing μs queried counts with
  | leaf s =>
    simp [queryProcessFixed, simplexExpect_single, hq]
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    simp only [queryProcessFixed]
    by_cases hqi : queried i = true
    · rw [ite_eq_left hqi]
      constructor
      · rw [simplexExpect_mix2, simplexExpect_map_consPath_queried',
          simplexExpect_map_consPath_queried']
        have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried counts hq).1
        have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried counts hq).1
        rw [h0, h1]; ring
      · rw [simplexExpect_mix2, simplexExpect_map_consPath_counts',
          simplexExpect_map_consPath_counts']
        have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried counts hq).2
        have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried counts hq).2
        rw [h0, h1]; ring
    · rw [ite_eq_right hqi]
      have hne : i₀ ≠ i := fun h => hqi (h ▸ hq)
      have hq' : Function.update queried i true i₀ = true := by
        rw [Function.update_of_ne hne]; exact hq
      have hc' : Function.update counts i (counts i + 1) i₀ = counts i₀ :=
        Function.update_of_ne hne _ _
      have hsum := abs_sub_add_min_add_min_one_sub
        (coordProb (μs i).1 j false) (coordProb (μs i).2 j false)
      set p₀ := coordProb (μs i).1 j false
      set p₁ := coordProb (μs i).2 j false
      by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
      · rw [ite_eq_left hge]
        constructor
        · rw [simplexExpect_mix3, simplexExpect_map_consPath_queried',
            simplexExpect_map_consPath_queried', simplexExpect_map_consPath_queried']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
            (Function.update counts i (counts i + 1)) hq).1
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
            (Function.update counts i (counts i + 1)) hq).1
          have h2 := (ih₀ (Function.update μs i (condPairOr (μs i) j false))
            (Function.update queried i true) (Function.update counts i (counts i + 1)) hq').1
          rw [h0, h1, h2]; linarith
        · rw [simplexExpect_mix3, simplexExpect_map_consPath_counts',
            simplexExpect_map_consPath_counts', simplexExpect_map_consPath_counts']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
            (Function.update counts i (counts i + 1)) hq).2
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
            (Function.update counts i (counts i + 1)) hq).2
          have h2 := (ih₀ (Function.update μs i (condPairOr (μs i) j false))
            (Function.update queried i true) (Function.update counts i (counts i + 1)) hq').2
          rw [h0, h1, h2, hc']; nlinarith
      · rw [ite_eq_right hge]
        constructor
        · rw [simplexExpect_mix3, simplexExpect_map_consPath_queried',
            simplexExpect_map_consPath_queried', simplexExpect_map_consPath_queried']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
            (Function.update counts i (counts i + 1)) hq).1
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
            (Function.update counts i (counts i + 1)) hq).1
          have h2 := (ih₁ (Function.update μs i (condPairOr (μs i) j true))
            (Function.update queried i true) (Function.update counts i (counts i + 1)) hq').1
          rw [h0, h1, h2]; linarith
        · rw [simplexExpect_mix3, simplexExpect_map_consPath_counts',
            simplexExpect_map_consPath_counts', simplexExpect_map_consPath_counts']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
            (Function.update counts i (counts i + 1)) hq).2
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
            (Function.update counts i (counts i + 1)) hq).2
          have h2 := (ih₁ (Function.update μs i (condPairOr (μs i) j true))
            (Function.update queried i true) (Function.update counts i (counts i + 1)) hq').2
          rw [h0, h1, h2, hc']; nlinarith

/-- Exact coordinate-collapse identity: for any `i₀` with `queried i₀ = false` and any pair `p`
placed at coordinate `i₀`, the probability that `queryProcessFixed` queries `z_{i₀}` and the
expected increment of `N_{i₀}` equal the `collapseTree`-averaged `haltProb` and
`visitExp` on `p`. -/
theorem collapseTree_stats {t m : ℕ} {S : Type*} (i₀ : Fin t)
    (B : DecisionTree (Fin t × Fin m) S) (z : Fin t → Bool) (μs : Fin t → DistPair m)
    (queried : Fin t → Bool) (counts : Fin t → ℕ) (hq : queried i₀ = false) (p : DistPair m) :
    simplexExpect (queryProcessFixed B z (Function.update μs i₀ p) queried counts)
        (fun o => if o.queried i₀ then (1 : ℝ) else 0) =
      simplexExpect (collapseTree i₀ B z μs queried) (fun T => haltProb T p) ∧
    simplexExpect (queryProcessFixed B z (Function.update μs i₀ p) queried counts)
        (fun o => (o.counts i₀ : ℝ)) =
      (counts i₀ : ℝ) +
        simplexExpect (collapseTree i₀ B z μs queried) (fun T => visitExp T p) := by
  induction B generalizing μs queried counts p with
  | leaf s =>
    simp [queryProcessFixed, collapseTree, simplexExpect_single, haltProb, visitExp, hq]
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    by_cases hii : i = i₀
    · subst hii
      simp only [queryProcessFixed, collapseTree, hq, ↓reduceIte, Bool.false_eq_true,
        Function.update_self, Function.update_idem]
      set p₀ := coordProb p.1 j false
      set p₁ := coordProb p.2 j false
      set w₀ := min p₀ p₁
      set w₁ := min (1 - p₀) (1 - p₁)
      set Δ := |p₀ - p₁|
      have hsum := abs_sub_add_min_add_min_one_sub p₀ p₁
      have hq' : Function.update queried i true i = true := Function.update_self _ _ _
      have hc' : Function.update counts i (counts i + 1) i = counts i + 1 :=
        Function.update_self _ _ _
      constructor
      · rw [simplexExpect_mix3, simplexExpect_map_consPath_queried',
          simplexExpect_map_consPath_queried', simplexExpect_bind]
        simp_rw [simplexExpect_map, Function.comp_def, haltProb]
        have h0 := (ih₀ μs queried (Function.update counts i (counts i + 1)) hq
          (condPairOr p j false)).1
        have h1 := (ih₁ μs queried (Function.update counts i (counts i + 1)) hq
          (condPairOr p j true)).1
        have hconf : simplexExpect
            (if (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁) then
              (queryProcessFixed t₀ z (Function.update μs i (condPairOr p j false))
                (Function.update queried i true) (Function.update counts i (counts i + 1))).map
                (ProcessOutcome.consPath false)
            else
              (queryProcessFixed t₁ z (Function.update μs i (condPairOr p j true))
                (Function.update queried i true) (Function.update counts i (counts i + 1))).map
                (ProcessOutcome.consPath true))
            (fun o => if o.queried i then (1 : ℝ) else 0) = 1 := by
          by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
          · rw [ite_eq_left hge, simplexExpect_map_consPath_queried']
            exact (queryProcessFixed_after_queried i t₀ z _ _ _ hq').1
          · rw [ite_eq_right hge, simplexExpect_map_consPath_queried']
            exact (queryProcessFixed_after_queried i t₁ z _ _ _ hq').1
        have hrhs :
            simplexExpect (collapseTree i t₀ z μs queried) (fun u₀ =>
              simplexExpect (collapseTree i t₁ z μs queried) (fun u₁ =>
                Δ + w₀ * haltProb u₀ (condPairOr p j false) +
                  w₁ * haltProb u₁ (condPairOr p j true))) =
            Δ + w₀ * simplexExpect (collapseTree i t₀ z μs queried)
                (fun u₀ => haltProb u₀ (condPairOr p j false)) +
              w₁ * simplexExpect (collapseTree i t₁ z μs queried)
                (fun u₁ => haltProb u₁ (condPairOr p j true)) := by
          simp_rw [simplexExpect_add, simplexExpect_const, simplexExpect_mul_const]
        rw [h0, h1, hconf, hrhs]
        ring
      · rw [simplexExpect_mix3, simplexExpect_map_consPath_counts',
          simplexExpect_map_consPath_counts', simplexExpect_bind]
        simp_rw [simplexExpect_map, Function.comp_def, visitExp]
        have h0 := (ih₀ μs queried (Function.update counts i (counts i + 1)) hq
          (condPairOr p j false)).2
        have h1 := (ih₁ μs queried (Function.update counts i (counts i + 1)) hq
          (condPairOr p j true)).2
        rw [hc'] at h0 h1
        have hconf : simplexExpect
            (if (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁) then
              (queryProcessFixed t₀ z (Function.update μs i (condPairOr p j false))
                (Function.update queried i true) (Function.update counts i (counts i + 1))).map
                (ProcessOutcome.consPath false)
            else
              (queryProcessFixed t₁ z (Function.update μs i (condPairOr p j true))
                (Function.update queried i true) (Function.update counts i (counts i + 1))).map
                (ProcessOutcome.consPath true))
            (fun o => (o.counts i : ℝ)) = ((counts i + 1 : ℕ) : ℝ) := by
          by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
          · rw [ite_eq_left hge, simplexExpect_map_consPath_counts']
            exact (queryProcessFixed_after_queried i t₀ z _ _
              (Function.update counts i (counts i + 1)) hq').2.trans (by rw [hc'])
          · rw [ite_eq_right hge, simplexExpect_map_consPath_counts']
            exact (queryProcessFixed_after_queried i t₁ z _ _
              (Function.update counts i (counts i + 1)) hq').2.trans (by rw [hc'])
        have hrhs :
            simplexExpect (collapseTree i t₀ z μs queried) (fun u₀ =>
              simplexExpect (collapseTree i t₁ z μs queried) (fun u₁ =>
                1 + w₀ * visitExp u₀ (condPairOr p j false) +
                  w₁ * visitExp u₁ (condPairOr p j true))) =
            1 + w₀ * simplexExpect (collapseTree i t₀ z μs queried)
                (fun u₀ => visitExp u₀ (condPairOr p j false)) +
              w₁ * simplexExpect (collapseTree i t₁ z μs queried)
                (fun u₁ => visitExp u₁ (condPairOr p j true)) := by
          simp_rw [simplexExpect_add, simplexExpect_const, simplexExpect_mul_const]
        rw [h0, h1, hconf, hrhs, Nat.cast_add, Nat.cast_one]
        nlinarith
    · -- `i ≠ i₀`: coordinate `i` transitions independently of `μs i₀ = p`
      have hcomm (r : DistPair m) :
          Function.update (Function.update μs i₀ p) i r =
            Function.update (Function.update μs i r) i₀ p :=
        Function.update_comm (Ne.symm hii) _ _ _
      have hlookup : Function.update μs i₀ p i = μs i := Function.update_of_ne hii _ _
      simp only [queryProcessFixed, collapseTree, hii, ↓reduceIte, hlookup, hcomm]
      have hq' : Function.update queried i true i₀ = false := by
        rw [Function.update_of_ne (Ne.symm hii)]; exact hq
      have hc' : Function.update counts i (counts i + 1) i₀ = counts i₀ :=
        Function.update_of_ne (Ne.symm hii) _ _
      by_cases hqi : queried i = true
      · rw [ite_eq_left hqi, ite_eq_left hqi]
        constructor
        · rw [simplexExpect_mix2, simplexExpect_mix2, simplexExpect_map_consPath_queried',
            simplexExpect_map_consPath_queried']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried counts hq p).1
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried counts hq p).1
          rw [h0, h1]
        · rw [simplexExpect_mix2, simplexExpect_mix2, simplexExpect_map_consPath_counts',
            simplexExpect_map_consPath_counts']
          have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried counts hq p).2
          have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried counts hq p).2
          rw [h0, h1]; ring
      · rw [ite_eq_right hqi, ite_eq_right hqi]
        have hsum := abs_sub_add_min_add_min_one_sub
          (coordProb (μs i).1 j false) (coordProb (μs i).2 j false)
        set p₀ := coordProb (μs i).1 j false
        set p₁ := coordProb (μs i).2 j false
        by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
        · rw [ite_eq_left hge, ite_eq_left hge]
          constructor
          · rw [simplexExpect_mix3, simplexExpect_mix3, simplexExpect_map_consPath_queried',
              simplexExpect_map_consPath_queried', simplexExpect_map_consPath_queried']
            have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
              (Function.update counts i (counts i + 1)) hq p).1
            have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
              (Function.update counts i (counts i + 1)) hq p).1
            have h2 := (ih₀ (Function.update μs i (condPairOr (μs i) j false))
              (Function.update queried i true) (Function.update counts i (counts i + 1)) hq' p).1
            rw [h0, h1, h2]
          · rw [simplexExpect_mix3, simplexExpect_mix3, simplexExpect_map_consPath_counts',
              simplexExpect_map_consPath_counts', simplexExpect_map_consPath_counts']
            have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
              (Function.update counts i (counts i + 1)) hq p).2
            have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
              (Function.update counts i (counts i + 1)) hq p).2
            have h2 := (ih₀ (Function.update μs i (condPairOr (μs i) j false))
              (Function.update queried i true) (Function.update counts i (counts i + 1)) hq' p).2
            rw [hc'] at h0 h1 h2
            rw [h0, h1, h2]; nlinarith
        · rw [ite_eq_right hge, ite_eq_right hge]
          constructor
          · rw [simplexExpect_mix3, simplexExpect_mix3, simplexExpect_map_consPath_queried',
              simplexExpect_map_consPath_queried', simplexExpect_map_consPath_queried']
            have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
              (Function.update counts i (counts i + 1)) hq p).1
            have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
              (Function.update counts i (counts i + 1)) hq p).1
            have h2 := (ih₁ (Function.update μs i (condPairOr (μs i) j true))
              (Function.update queried i true) (Function.update counts i (counts i + 1)) hq' p).1
            rw [h0, h1, h2]
          · rw [simplexExpect_mix3, simplexExpect_mix3, simplexExpect_map_consPath_counts',
              simplexExpect_map_consPath_counts', simplexExpect_map_consPath_counts']
            have h0 := (ih₀ (Function.update μs i (condPairOr (μs i) j false)) queried
              (Function.update counts i (counts i + 1)) hq p).2
            have h1 := (ih₁ (Function.update μs i (condPairOr (μs i) j true)) queried
              (Function.update counts i (counts i + 1)) hq p).2
            have h2 := (ih₁ (Function.update μs i (condPairOr (μs i) j true))
              (Function.update queried i true) (Function.update counts i (counts i + 1)) hq' p).2
            rw [hc'] at h0 h1 h2
            rw [h0, h1, h2]; nlinarith

/-- Pathwise bound: the sum of all counters `N_i` after running `queryProcessFixed` increases by
at most `B.depth`. -/
theorem queryProcessFixed_sum_counts_le {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (z : Fin t → Bool) (μs : Fin t → DistPair m)
    (queried : Fin t → Bool) (counts : Fin t → ℕ) :
    ∀ o ∈ (queryProcessFixed B z μs queried counts).weights.support,
      ∑ i : Fin t, o.counts i ≤ (∑ i : Fin t, counts i) + B.depth := by
  induction B generalizing μs queried counts with
  | leaf s =>
    intro o ho
    have hoeq : o = ⟨s, [], queried, counts⟩ := by simpa [queryProcessFixed] using ho
    subst hoeq
    simp
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    intro o ho
    simp only [queryProcessFixed] at ho
    by_cases hqi : queried i = true
    · rw [ite_eq_left hqi] at ho
      rcases mem_support_mix2 ho with h0 | h1
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h0
        have hle := ih₀ _ queried counts o' ho'
        simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
        have := le_max_left t₀.depth t₁.depth
        omega
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h1
        have hle := ih₁ _ queried counts o' ho'
        simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
        have := le_max_right t₀.depth t₁.depth
        omega
    · rw [ite_eq_right hqi] at ho
      have hsum_upd :
          ∑ k : Fin t, Function.update counts i (counts i + 1) k = (∑ k : Fin t, counts k) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
          ← Finset.add_sum_erase _ counts (Finset.mem_univ i)]
        have heq : ∑ k ∈ Finset.univ.erase i, Function.update counts i (counts i + 1) k =
            ∑ k ∈ Finset.univ.erase i, counts k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [heq]; omega
      set p₀ := coordProb (μs i).1 j false
      set p₁ := coordProb (μs i).2 j false
      by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
      · rw [ite_eq_left hge] at ho
        rcases mem_support_mix3 ho with h0 | h1 | h2
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h0
          have hle := ih₀ _ queried _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_left t₀.depth t₁.depth
          omega
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h1
          have hle := ih₁ _ queried _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_right t₀.depth t₁.depth
          omega
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h2
          have hle := ih₀ _ _ _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_left t₀.depth t₁.depth
          omega
      · rw [ite_eq_right hge] at ho
        rcases mem_support_mix3 ho with h0 | h1 | h2
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h0
          have hle := ih₀ _ queried _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_left t₀.depth t₁.depth
          omega
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h1
          have hle := ih₁ _ queried _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_right t₀.depth t₁.depth
          omega
        · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h2
          have hle := ih₁ _ _ _ o' ho'
          rw [hsum_upd] at hle
          simp only [ProcessOutcome.consPath, DecisionTree.depth_node]
          have := le_max_right t₀.depth t₁.depth
          omega

/-- **Direct-sum expected query bound**: for any deterministic tree `B` on `({0,1}^m)^t`,
any consistent family `Q` for `g`, and any outer input `z ∈ {0,1}^t`,
`χ̄(g) · E[∑_i 1[QUERY_i = 1]] ≤ B.depth + t · (χ̄(g) - minConflictFamily g Q)`. -/
theorem queryProcess_expected_queries_bound {t m : ℕ} {S : Type*} {g : PartialBoolFun m}
    (B : DecisionTree (Fin t × Fin m) S) {Q : DistPairFamily m} (hQ : FamilyConsistentWith Q g)
    (z : Fin t → Bool) :
    maxConflictComplexity g *
        simplexExpect (queryProcess B Q z)
          (fun o => ∑ i : Fin t, if o.queried i then (1 : ℝ) else 0) ≤
      (B.depth : ℝ) + (t : ℝ) * (maxConflictComplexity g - minConflictFamily g Q) := by
  -- Per-coordinate inequality via `collapseTree_stats` and `leaf_extension_ineq`
  have hcoord (i₀ : Fin t) :
      minConflictFamily g Q ≤
        simplexExpect (queryProcess B Q z) (fun o => (o.counts i₀ : ℝ)) +
          (1 - simplexExpect (queryProcess B Q z)
            (fun o => if o.queried i₀ then (1 : ℝ) else 0)) * maxConflictComplexity g := by
    unfold queryProcess
    rw [simplexExpect_bind, simplexExpect_bind]
    have hupd_c := simplexExpect_simplexIID_update Q i₀
      (fun μs => simplexExpect (queryProcessFixed B z μs (fun _ => false) (fun _ => 0))
        (fun o => (o.counts i₀ : ℝ)))
    have hupd_q := simplexExpect_simplexIID_update Q i₀
      (fun μs => simplexExpect (queryProcessFixed B z μs (fun _ => false) (fun _ => 0))
        (fun o => if o.queried i₀ then (1 : ℝ) else 0))
    rw [hupd_c, hupd_q]
    have hpt (μs : Fin t → DistPair m) :
        minConflictFamily g Q ≤
          simplexExpect Q (fun p =>
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0)) (fun o => (o.counts i₀ : ℝ))) +
          (1 - simplexExpect Q (fun p =>
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0))
              (fun o => if o.queried i₀ then (1 : ℝ) else 0))) * maxConflictComplexity g := by
      let 𝒯 := collapseTree i₀ B z μs (fun _ => false)
      have hV : simplexExpect Q (fun p =>
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0)) (fun o => (o.counts i₀ : ℝ))) =
          simplexExpect 𝒯 (fun T => visitExpFamily T Q) := by
        have hstep (p : DistPair m) :
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0)) (fun o => (o.counts i₀ : ℝ)) =
            simplexExpect 𝒯 (fun T => visitExp T p) := by
          simpa using (collapseTree_stats i₀ B z μs (fun _ => false) (fun _ => 0) rfl p).2
        simp_rw [hstep]
        unfold simplexExpect visitExpFamily Finsupp.sum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
      have hH : simplexExpect Q (fun p =>
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0))
              (fun o => if o.queried i₀ then (1 : ℝ) else 0)) =
          simplexExpect 𝒯 (fun T => haltProbFamily T Q) := by
        have hstep (p : DistPair m) :
            simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
              (fun _ => false) (fun _ => 0))
              (fun o => if o.queried i₀ then (1 : ℝ) else 0) =
            simplexExpect 𝒯 (fun T => haltProb T p) :=
          (collapseTree_stats i₀ B z μs (fun _ => false) (fun _ => 0) rfl p).1
        simp_rw [hstep]
        unfold simplexExpect haltProbFamily Finsupp.sum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
      rw [hV, hH]
      have h1 : (1 - simplexExpect 𝒯 (fun T => haltProbFamily T Q)) * maxConflictComplexity g =
          simplexExpect 𝒯 (fun T => (1 - haltProbFamily T Q) * maxConflictComplexity g) := by
        calc (1 - simplexExpect 𝒯 (fun T => haltProbFamily T Q)) * maxConflictComplexity g
            = simplexExpect 𝒯 (fun T => (1 : ℝ) + (-1) * haltProbFamily T Q) *
                maxConflictComplexity g := by
              rw [simplexExpect_add, simplexExpect_const, simplexExpect_mul_const]
              ring
          _ = simplexExpect 𝒯 (fun T => (1 - haltProbFamily T Q) * maxConflictComplexity g) := by
              rw [mul_comm, ← simplexExpect_mul_const]
              refine simplexExpect_congr 𝒯 fun T _ => by ring
      rw [h1, ← simplexExpect_add]
      calc minConflictFamily g Q
          = simplexExpect 𝒯 (fun _ => minConflictFamily g Q) := (simplexExpect_const 𝒯 _).symm
        _ ≤ simplexExpect 𝒯 (fun T =>
              visitExpFamily T Q + (1 - haltProbFamily T Q) * maxConflictComplexity g) :=
            simplexExpect_mono 𝒯 fun T _ => leaf_extension_ineq T hQ
    calc minConflictFamily g Q
        = simplexExpect (simplexIID Q t) (fun _ => minConflictFamily g Q) :=
          (simplexExpect_const _ _).symm
      _ ≤ simplexExpect (simplexIID Q t) (fun μs =>
            simplexExpect Q (fun p =>
              simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
                (fun _ => false) (fun _ => 0)) (fun o => (o.counts i₀ : ℝ))) +
            (1 - simplexExpect Q (fun p =>
              simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
                (fun _ => false) (fun _ => 0))
                (fun o => if o.queried i₀ then (1 : ℝ) else 0))) * maxConflictComplexity g) :=
          simplexExpect_mono _ fun μs _ => hpt μs
      _ = _ := by
          have hsub (μs : Fin t → DistPair m) :
              (1 - simplexExpect Q (fun p =>
                simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
                  (fun _ => false) (fun _ => 0))
                  (fun o => if o.queried i₀ then (1 : ℝ) else 0))) * maxConflictComplexity g =
              maxConflictComplexity g + (-maxConflictComplexity g) *
                simplexExpect Q (fun p =>
                  simplexExpect (queryProcessFixed B z (Function.update μs i₀ p)
                    (fun _ => false) (fun _ => 0))
                    (fun o => if o.queried i₀ then (1 : ℝ) else 0)) := by ring
          simp_rw [hsub, simplexExpect_add, simplexExpect_const, simplexExpect_mul_const]
          ring
  -- Sum the per-coordinate inequality over `i₀ : Fin t`
  have hsum_coord :
      (t : ℝ) * minConflictFamily g Q ≤
        (∑ i : Fin t, simplexExpect (queryProcess B Q z) (fun o => (o.counts i : ℝ))) +
          ((t : ℝ) - ∑ i : Fin t, simplexExpect (queryProcess B Q z)
            (fun o => if o.queried i then (1 : ℝ) else 0)) * maxConflictComplexity g := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hswap (F : Fin t → ProcessOutcome t S → ℝ) :
      (∑ i : Fin t, simplexExpect (queryProcess B Q z) (F i)) =
        simplexExpect (queryProcess B Q z) (fun o => ∑ i : Fin t, F i o) := by
    unfold simplexExpect Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    dsimp only
    rw [Finset.mul_sum]
  rw [hswap (fun i o => (o.counts i : ℝ)),
    hswap (fun i o => if o.queried i then (1 : ℝ) else 0)] at hsum_coord
  have hcounts_le :
      simplexExpect (queryProcess B Q z) (fun o => ∑ i : Fin t, (o.counts i : ℝ)) ≤
        (B.depth : ℝ) := by
    calc simplexExpect (queryProcess B Q z) (fun o => ∑ i : Fin t, (o.counts i : ℝ))
        ≤ simplexExpect (queryProcess B Q z) (fun _ => (B.depth : ℝ)) := by
          refine simplexExpect_mono _ fun o ho => ?_
          obtain ⟨μs, -, ho'⟩ := mem_support_bind ho
          have hnat := queryProcessFixed_sum_counts_le B z μs (fun _ => false) (fun _ => 0) o ho'
          simp only [Finset.sum_const_zero, zero_add] at hnat
          exact_mod_cast hnat
      _ = (B.depth : ℝ) := simplexExpect_const _ _
  linarith

/-! ### Part 3: Truncated randomized simulator `simTree` and composition theorems -/

/-- The Boolean flag vector indicating which coordinates are fixed in
`known : Fin n → Option Bool`. -/
@[expose] def knownFlag {n : ℕ} (known : Fin n → Option Bool) : Fin n → Bool :=
  fun i => (known i).isSome

/-- `known` agrees with input `z` on every already-queried coordinate. -/
@[expose] def KnownAgrees {n : ℕ} (known : Fin n → Option Bool) (z : Fin n → Bool) : Prop :=
  ∀ i b, known i = some b → z i = b

/-- Number of newly queried coordinates (false in `q₀`, true in `q`). -/
@[expose] def newQueries {n : ℕ} (q₀ q : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => q₀ i = false ∧ q i = true).card

/-- Truncated randomized decision-tree simulator of the randomized simulation process with query
budget `rem`: returns a finitely supported distribution over deterministic decision trees for `f`
of depth at most `rem`, aborting with fallback output `s₀` if a `(rem + 1)`-st query to `z` is
attempted. -/
@[expose] noncomputable def simTree {n m : ℕ} {S : Type*} :
    DecisionTree (Fin n × Fin m) S → (Fin n → DistPair m) → (Fin n → Option Bool) →
      ℕ → S → RandomizedDecisionTree (Fin n) S
  | .leaf s, _, _, _, _ => StdSimplex.single (.leaf s)
  | .node (i, j) t₀ t₁, μs, known, rem, s₀ =>
    let p₀ := coordProb (μs i).1 j false
    let p₁ := coordProb (μs i).2 j false
    let μs₀ := Function.update μs i (condPairOr (μs i) j false)
    let μs₁ := Function.update μs i (condPairOr (μs i) j true)
    match known i with
    | some b =>
      let p := if b then p₁ else p₀
      have hp0 : 0 ≤ p := by dsimp only [p]; split_ifs <;> exact coordProb_nonneg _ _ _
      have hp1 : p ≤ 1 := by dsimp only [p]; split_ifs <;> exact coordProb_le_one _ _ _
      simplexMix2 p hp0 hp1 (simTree t₀ μs₀ known rem s₀) (simTree t₁ μs₁ known rem s₀)
    | none =>
      let w₀ := min p₀ p₁
      let w₁ := min (1 - p₀) (1 - p₁)
      let Δ := |p₀ - p₁|
      have hw₀ : 0 ≤ w₀ := le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have hw₁ : 0 ≤ w₁ :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      have hΔ : 0 ≤ Δ := abs_nonneg _
      have hsum : w₀ + w₁ + Δ = 1 := by
        linarith [abs_sub_add_min_add_min_one_sub p₀ p₁]
      let conflictTree : RandomizedDecisionTree (Fin n) S :=
        match rem with
        | 0 => StdSimplex.single (.leaf s₀)
        | rem' + 1 =>
          let leftDist :=
            if p₀ ≥ p₁ then simTree t₀ μs₀ (Function.update known i (some false)) rem' s₀
            else simTree t₁ μs₁ (Function.update known i (some false)) rem' s₀
          let rightDist :=
            if p₁ ≥ p₀ then simTree t₀ μs₀ (Function.update known i (some true)) rem' s₀
            else simTree t₁ μs₁ (Function.update known i (some true)) rem' s₀
          simplexBind leftDist fun L => rightDist.map fun R => .node i L R
      simplexMix3 w₀ w₁ Δ hw₀ hw₁ hΔ hsum
        (simTree t₀ μs₀ known rem s₀)
        (simTree t₁ μs₁ known rem s₀)
        conflictTree

/-- Every tree in the support of `simTree` has depth at most `rem`. -/
theorem depth_simTree_le {n m : ℕ} {S : Type*} (B : DecisionTree (Fin n × Fin m) S)
    (μs : Fin n → DistPair m) (known : Fin n → Option Bool) (rem : ℕ) (s₀ : S) :
    ∀ T ∈ (simTree B μs known rem s₀).weights.support, T.depth ≤ rem := by
  induction B generalizing μs known rem with
  | leaf s =>
    intro T hT
    have hTeq : T = .leaf s := by simpa [simTree] using hT
    subst hTeq
    simp
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    intro T hT
    simp only [simTree] at hT
    cases hk : known i with
    | some b =>
      rw [hk] at hT
      rcases mem_support_mix2 hT with h0 | h1
      · exact ih₀ _ known rem T h0
      · exact ih₁ _ known rem T h1
    | none =>
      rw [hk] at hT
      rcases mem_support_mix3 hT with h0 | h1 | h2
      · exact ih₀ _ known rem T h0
      · exact ih₁ _ known rem T h1
      · cases rem with
        | zero =>
          have hTeq : T = .leaf s₀ := by simpa using h2
          subst hTeq
          simp
        | succ rem' =>
          dsimp only at h2
          obtain ⟨L, hL, hR⟩ := mem_support_bind h2
          obtain ⟨R, hR', rfl⟩ := StdSimplex.exists_of_mem_support_map hR
          have hLd : L.depth ≤ rem' := by
            split_ifs at hL
            · exact ih₀ _ _ rem' L hL
            · exact ih₁ _ _ rem' L hL
          have hRd : R.depth ≤ rem' := by
            split_ifs at hR'
            · exact ih₀ _ _ rem' R hR'
            · exact ih₁ _ _ rem' R hR'
          simp only [DecisionTree.depth_node]
          omega

/-- Monotonicity of `queried` in `queryProcessFixed`: once `queried k = true`, it remains `true`
on every outcome in the support. -/
private theorem queryProcessFixed_queried_mono {t m : ℕ} {S : Type*}
    (B : DecisionTree (Fin t × Fin m) S) (z : Fin t → Bool) (μs : Fin t → DistPair m)
    (queried : Fin t → Bool) (counts : Fin t → ℕ) :
    ∀ o ∈ (queryProcessFixed B z μs queried counts).weights.support,
      ∀ k, queried k = true → o.queried k = true := by
  induction B generalizing μs queried counts with
  | leaf s =>
    intro o ho k hk
    have hoeq : o = ⟨s, [], queried, counts⟩ := by simpa [queryProcessFixed] using ho
    subst hoeq; exact hk
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    intro o ho k hk
    simp only [queryProcessFixed] at ho
    by_cases hqi : queried i = true
    · rw [ite_eq_left hqi] at ho
      rcases mem_support_mix2 ho with h0 | h1
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h0
        exact ih₀ _ queried counts o' ho' k hk
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h1
        exact ih₁ _ queried counts o' ho' k hk
    · rw [ite_eq_right hqi] at ho
      rcases mem_support_mix3 ho with h0 | h1 | h2
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h0
        exact ih₀ _ queried _ o' ho' k hk
      · obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h1
        exact ih₁ _ queried _ o' ho' k hk
      · by_cases hge :
            (if z i then coordProb (μs i).2 j false else coordProb (μs i).1 j false) ≥
            (if z i then coordProb (μs i).1 j false else coordProb (μs i).2 j false)
        · rw [ite_eq_left hge] at h2
          obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h2
          apply ih₀ _ _ _ o' ho' k
          by_cases hki : k = i
          · subst hki; simp
          · rw [Function.update_of_ne hki]; exact hk
        · rw [ite_eq_right hge] at h2
          obtain ⟨o', ho', rfl⟩ := StdSimplex.exists_of_mem_support_map h2
          apply ih₁ _ _ _ o' ho' k
          by_cases hki : k = i
          · subst hki; simp
          · rw [Function.update_of_ne hki]; exact hk

open Classical in
/-- Coupling error bound for `simTree`: on every `z` agreeing with `known`, the error of `simTree`
against `f` is bounded by the untruncated error of `queryProcessFixed` plus the probability that
`queryProcessFixed` makes more than `rem` new queries to `z`. -/
theorem relRandError_simTree_le {n m : ℕ} {S : Type*} (f : (Fin n → Bool) → S → Prop)
    (B : DecisionTree (Fin n × Fin m) S) (μs : Fin n → DistPair m) (known : Fin n → Option Bool)
    (rem : ℕ) (s₀ : S) (z : Fin n → Bool) (hagree : KnownAgrees known z) :
    relRandError (simTree B μs known rem s₀) f z ≤
      simplexExpect (queryProcessFixed B z μs (knownFlag known) (fun _ => 0)) fun o =>
        (if f z o.output then (0 : ℝ) else 1) +
          (if rem < newQueries (knownFlag known) o.queried then (1 : ℝ) else 0) := by
  -- Rewrite `relRandError` as `simplexExpect`
  have hrel (R : RandomizedDecisionTree (Fin n) S) :
      relRandError R f z = simplexExpect R (fun T => if f z (T.eval z) then 0 else 1) := rfl
  rw [hrel]
  -- Generalize `counts` since the RHS does not depend on `counts`
  suffices hgen : ∀ (counts : Fin n → ℕ),
      simplexExpect (simTree B μs known rem s₀) (fun T => if f z (T.eval z) then 0 else 1) ≤
        simplexExpect (queryProcessFixed B z μs (knownFlag known) counts) fun o =>
          (if f z o.output then (0 : ℝ) else 1) +
            (if rem < newQueries (knownFlag known) o.queried then (1 : ℝ) else 0) from
    hgen (fun _ => 0)
  induction B generalizing μs known rem with
  | leaf s =>
    intro counts
    simp only [simTree, queryProcessFixed, simplexExpect_single, DecisionTree.eval_leaf]
    have h0 : newQueries (knownFlag known) (knownFlag known) = 0 := by
      unfold newQueries
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h
      rw [h.1] at h
      exact absurd h.2 (by decide)
    rw [h0]
    simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
    exact le_rfl
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i, j⟩
    intro counts
    simp only [simTree, queryProcessFixed]
    cases hk : known i with
    | some b =>
      have hzb : z i = b := hagree i b hk
      have hflag : knownFlag known i = true := by simp [knownFlag, hk]
      simp only [hflag, ↓reduceIte, hzb]
      rw [simplexExpect_mix2, simplexExpect_mix2, simplexExpect_map, simplexExpect_map]
      have h0 := ih₀ (Function.update μs i (condPairOr (μs i) j false)) known rem hagree counts
      have h1 := ih₁ (Function.update μs i (condPairOr (μs i) j true)) known rem hagree counts
      have hp0 : 0 ≤ (if b then coordProb (μs i).2 j false else coordProb (μs i).1 j false) := by
        split_ifs <;> exact coordProb_nonneg _ _ _
      have hp1 : (if b then coordProb (μs i).2 j false else coordProb (μs i).1 j false) ≤ 1 := by
        split_ifs <;> exact coordProb_le_one _ _ _
      exact add_le_add (mul_le_mul_of_nonneg_left h0 hp0)
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1))
    | none =>
      have hflag : knownFlag known i = false := by simp [knownFlag, hk]
      simp only [hflag, Bool.false_eq_true, ↓reduceIte]
      rw [simplexExpect_mix3, simplexExpect_mix3, simplexExpect_map, simplexExpect_map]
      set p₀ := coordProb (μs i).1 j false
      set p₁ := coordProb (μs i).2 j false
      set w₀ := min p₀ p₁
      set w₁ := min (1 - p₀) (1 - p₁)
      set Δ := |p₀ - p₁|
      have hw₀ : 0 ≤ w₀ := le_min (coordProb_nonneg _ _ _) (coordProb_nonneg _ _ _)
      have hw₁ : 0 ≤ w₁ :=
        le_min (sub_nonneg.mpr (coordProb_le_one _ _ _)) (sub_nonneg.mpr (coordProb_le_one _ _ _))
      have hΔ : 0 ≤ Δ := abs_nonneg _
      have h0 := ih₀ (Function.update μs i (condPairOr (μs i) j false)) known rem hagree
        (Function.update counts i (counts i + 1))
      have h1 := ih₁ (Function.update μs i (condPairOr (μs i) j true)) known rem hagree
        (Function.update counts i (counts i + 1))
      -- Relate `newQueries (knownFlag known)` and `newQueries (update (knownFlag known) i true)`
      have hnew_succ (q : Fin n → Bool) (hqi : q i = true) :
          newQueries (knownFlag known) q =
            newQueries (Function.update (knownFlag known) i true) q + 1 := by
        unfold newQueries
        have hmem : i ∈ Finset.univ.filter (fun k => knownFlag known k = false ∧ q k = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hflag, hqi⟩
        rw [← Finset.card_erase_add_one hmem]
        congr 2
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      have hflag_upd (b : Bool) :
          knownFlag (Function.update known i (some b)) =
            Function.update (knownFlag known) i true := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [knownFlag]
        · simp [knownFlag, Function.update_of_ne hki]
      have hagree_upd : KnownAgrees (Function.update known i (some (z i))) z := by
        intro k b hkb
        by_cases hki : k = i
        · subst hki; simp only [Function.update_self, Option.some.injEq] at hkb; exact hkb
        · rw [Function.update_of_ne hki] at hkb; exact hagree k b hkb
      -- Bound the conflict branch
      have hconf :
          simplexExpect
            (match rem with
              | 0 => StdSimplex.single (DecisionTree.leaf s₀)
              | rem' + 1 =>
                simplexBind
                  (if p₀ ≥ p₁ then simTree t₀ (Function.update μs i (condPairOr (μs i) j false))
                      (Function.update known i (some false)) rem' s₀
                    else simTree t₁ (Function.update μs i (condPairOr (μs i) j true))
                      (Function.update known i (some false)) rem' s₀)
                  fun L =>
                    (if p₁ ≥ p₀ then simTree t₀ (Function.update μs i (condPairOr (μs i) j false))
                        (Function.update known i (some true)) rem' s₀
                      else simTree t₁ (Function.update μs i (condPairOr (μs i) j true))
                        (Function.update known i (some true)) rem' s₀).map
                      fun R => DecisionTree.node i L R)
            (fun T : DecisionTree (Fin n) S => if f z (T.eval z) then 0 else 1) ≤
          simplexExpect
            (if (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁) then
              (queryProcessFixed t₀ z (Function.update μs i (condPairOr (μs i) j false))
                (Function.update (knownFlag known) i true)
                (Function.update counts i (counts i + 1))).map (ProcessOutcome.consPath false)
            else
              (queryProcessFixed t₁ z (Function.update μs i (condPairOr (μs i) j true))
                (Function.update (knownFlag known) i true)
                (Function.update counts i (counts i + 1))).map (ProcessOutcome.consPath true))
            (fun o => (if f z o.output then (0 : ℝ) else 1) +
              (if rem < newQueries (knownFlag known) o.queried then (1 : ℝ) else 0)) := by
        cases rem with
        | zero =>
          rw [simplexExpect_single]
          have hle1 : (if f z ((DecisionTree.leaf s₀).eval z) then (0 : ℝ) else 1) ≤ 1 := by
            split_ifs <;> norm_num
          refine hle1.trans ?_
          by_cases hge : (if z i then p₁ else p₀) ≥ (if z i then p₀ else p₁)
          · rw [ite_eq_left hge, simplexExpect_map]
            calc (1 : ℝ) = simplexExpect _ (fun _ => 1) := (simplexExpect_const _ 1).symm
              _ ≤ _ := by
                refine simplexExpect_mono _ fun o ho => ?_
                have hqi : o.queried i = true :=
                  queryProcessFixed_queried_mono t₀ z _ _ _ o ho i (Function.update_self _ _ _)
                have hpos : 0 < newQueries (knownFlag known) o.queried := by
                  rw [hnew_succ o.queried hqi]; omega
                simp only [Function.comp_def, ProcessOutcome.consPath, hpos, ↓reduceIte]
                by_cases hf : f z o.output <;> simp [hf]
          · rw [ite_eq_right hge, simplexExpect_map]
            calc (1 : ℝ) = simplexExpect _ (fun _ => 1) := (simplexExpect_const _ 1).symm
              _ ≤ _ := by
                refine simplexExpect_mono _ fun o ho => ?_
                have hqi : o.queried i = true :=
                  queryProcessFixed_queried_mono t₁ z _ _ _ o ho i (Function.update_self _ _ _)
                have hpos : 0 < newQueries (knownFlag known) o.queried := by
                  rw [hnew_succ o.queried hqi]; omega
                simp only [Function.comp_def, ProcessOutcome.consPath, hpos, ↓reduceIte]
                by_cases hf : f z o.output <;> simp [hf]
        | succ rem' =>
          dsimp only
          rw [simplexExpect_bind]
          simp_rw [simplexExpect_map, Function.comp_def, DecisionTree.eval_node]
          by_cases hzi : z i = true
          · simp only [hzi, Bool.cond_true, ↓reduceIte]
            rw [simplexExpect_const]
            have hagree' : KnownAgrees (Function.update known i (some true)) z := by
              simpa [hzi] using hagree_upd
            split_ifs with hge
            · rw [simplexExpect_map]
              have hrec := ih₀ (Function.update μs i (condPairOr (μs i) j false))
                (Function.update known i (some true)) rem' hagree'
                (Function.update counts i (counts i + 1))
              rw [hflag_upd true] at hrec
              refine hrec.trans (le_of_eq (simplexExpect_congr _ fun o ho => ?_))
              have hqi : o.queried i = true :=
                queryProcessFixed_queried_mono t₀ z _ _ _ o ho i (Function.update_self _ _ _)
              simp [ProcessOutcome.consPath, hnew_succ o.queried hqi]
              by_cases hf : f z o.output <;> simp [hf]
            · rw [simplexExpect_map]
              have hrec := ih₁ (Function.update μs i (condPairOr (μs i) j true))
                (Function.update known i (some true)) rem' hagree'
                (Function.update counts i (counts i + 1))
              rw [hflag_upd true] at hrec
              refine hrec.trans (le_of_eq (simplexExpect_congr _ fun o ho => ?_))
              have hqi : o.queried i = true :=
                queryProcessFixed_queried_mono t₁ z _ _ _ o ho i (Function.update_self _ _ _)
              simp [ProcessOutcome.consPath, hnew_succ o.queried hqi]
              by_cases hf : f z o.output <;> simp [hf]
          · have hzi' : z i = false := Bool.eq_false_iff.mpr hzi
            simp only [hzi', Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
            simp_rw [simplexExpect_const]
            have hagree' : KnownAgrees (Function.update known i (some false)) z := by
              simpa [hzi'] using hagree_upd
            split_ifs with hge
            · rw [simplexExpect_map]
              have hrec := ih₀ (Function.update μs i (condPairOr (μs i) j false))
                (Function.update known i (some false)) rem' hagree'
                (Function.update counts i (counts i + 1))
              rw [hflag_upd false] at hrec
              refine hrec.trans (le_of_eq (simplexExpect_congr _ fun o ho => ?_))
              have hqi : o.queried i = true :=
                queryProcessFixed_queried_mono t₀ z _ _ _ o ho i (Function.update_self _ _ _)
              simp [ProcessOutcome.consPath, hnew_succ o.queried hqi]
              by_cases hf : f z o.output <;> simp [hf]
            · rw [simplexExpect_map]
              have hrec := ih₁ (Function.update μs i (condPairOr (μs i) j true))
                (Function.update known i (some false)) rem' hagree'
                (Function.update counts i (counts i + 1))
              rw [hflag_upd false] at hrec
              refine hrec.trans (le_of_eq (simplexExpect_congr _ fun o ho => ?_))
              have hqi : o.queried i = true :=
                queryProcessFixed_queried_mono t₁ z _ _ _ o ho i (Function.update_self _ _ _)
              simp [ProcessOutcome.consPath, hnew_succ o.queried hqi]
              by_cases hf : f z o.output <;> simp [hf]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h0 hw₀) (mul_le_mul_of_nonneg_left h1 hw₁))
        (mul_le_mul_of_nonneg_left hconf hΔ)

/-- Main theorem (`R_{1/3}(f ∘ g^n) ∈ Ω(R_{4/9}(f) · χ̄(g))`):
for every total relation `f ⊆ {0,1}^n × S` and every partial Boolean function
`g : {0,1}^m → {0,1,*}`,
`(1 / 9) · R_{4/9}(f) · χ̄(g) ≤ R_{1/3}(f ∘ g^n)`. -/
theorem randQueryComplexity_compose_ge_maxConflict {n m : ℕ} {S : Type*}
    {f : (Fin n → Bool) → S → Prop} (hf : ∀ z, ∃ s, f z s) (g : PartialBoolFun m) :
    (1 / 9 : ℝ) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) * maxConflictComplexity g ≤
      (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel f g) : ℝ) := by
  classical
  set χbar := maxConflictComplexity g
  set D := randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel f g)
  by_cases hχ0 : χbar ≤ 0
  · have hχeq : χbar = 0 := le_antisymm hχ0 (maxConflictComplexity_nonneg g)
    rw [hχeq, mul_zero]
    exact Nat.cast_nonneg _
  push Not at hχ0
  -- Choose a hardest input distribution `η` for `f` at error `4/9` via Yao minimax
  obtain ⟨η, hη_eq⟩ := minimax_principle (4 / 9 : ℝ≥0) hf
  rw [← hη_eq]
  -- Show `(1 / 9) * D_{4/9}^η(f) * χ̄(g) ≤ D + n * δ` for every `δ > 0`
  suffices hforall : ∀ δ : ℝ, 0 < δ →
      (distQueryComplexity (4 / 9 : ℝ≥0) η f : ℝ) ≤ 9 * ((D : ℝ) + (n : ℝ) * δ) / χbar by
    have hle : (distQueryComplexity (4 / 9 : ℝ≥0) η f : ℝ) ≤ 9 * (D : ℝ) / χbar := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ := (ε * χbar) / (9 * ((n : ℝ) + 1))
      have hδ : 0 < δ := by positivity
      have h1 := hforall δ hδ
      have h2 : 9 * ((D : ℝ) + (n : ℝ) * δ) / χbar ≤ 9 * (D : ℝ) / χbar + ε := by
        rw [mul_add, add_div]
        have hterm : 9 * ((n : ℝ) * δ) / χbar ≤ ε := by
          dsimp only [δ]
          have hcalc : 9 * ((n : ℝ) * (ε * χbar / (9 * ((n : ℝ) + 1)))) / χbar =
              ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
            field_simp [hχ0.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
          rw [hcalc]
          refine mul_le_of_le_one_right hε.le ?_
          rw [div_le_one (by positivity)]
          linarith
        linarith
      exact h1.trans h2
    rw [le_div_iff₀ hχ0] at hle
    linarith
  intro δ hδ
  -- Pick a consistent family `Q` with `minConflictFamily g Q > χ̄(g) - δ`
  have hne : {c | ∃ Q : DistPairFamily m,
      FamilyConsistentWith Q g ∧ minConflictFamily g Q = c}.Nonempty := by
    by_contra hemp
    have h0 : χbar = 0 := by
      dsimp only [χbar]
      rw [maxConflictComplexity, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
    linarith
  obtain ⟨c, ⟨Q, hQ, rfl⟩, hQ_close⟩ :=
    (lt_csSup_iff (maxConflictComplexity_bddAbove g) hne).mp (show χbar - δ < χbar by linarith)
  -- Construct `γ_η(Q)` and obtain a deterministic tree `B` for `f ∘ g^n` of depth `≤ D`
  let ηPMF : PMF (Fin n → Bool) := PMF.ofStdSimplex η
  have hη_apply (z : Fin n → Bool) : (ηPMF z).toReal = η.weights z := by
    simp [ηPMF, PMF.ofStdSimplex, ENNReal.toReal_ofReal (η.weights_nonneg z)]
  let γPMF : PMF (Fin n × Fin m → Bool) := gammaOfDist ηPMF Q
  let γSimplex : StdSimplex ℝ (Fin n × Fin m → Bool) := PMF.toStdSimplex γPMF
  obtain ⟨B, hBerr, hBdepth⟩ := exists_distTreeOn_eq (1 / 3 : ℝ≥0) γSimplex (composeRel_total hf g)
  have hBdepth_le : B.depth ≤ D :=
    hBdepth.le.trans (distQueryComplexityOn_le_randQueryComplexityOn (1 / 3 : ℝ≥0) γSimplex
      (composeRel_total hf g))
  -- Truncation budget `K = ⌊9 * (D + n * δ) / χ̄(g)⌋`
  let K : ℕ := Nat.floor (9 * ((D : ℝ) + (n : ℝ) * δ) / χbar)
  have hK_le : (K : ℝ) ≤ 9 * ((D : ℝ) + (n : ℝ) * δ) / χbar :=
    Nat.floor_le (by positivity)
  have hK_gt : 9 * ((D : ℝ) + (n : ℝ) * δ) / χbar < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  -- Build the randomized simulator tree `R_sim` for `f` of depth `≤ K`
  obtain ⟨s₀, -⟩ := hf (fun _ => false)
  let R_sim : RandomizedDecisionTree (Fin n) S :=
    simplexBind (simplexIID Q n) fun μs => simTree B μs (fun _ => none) K s₀
  have hR_depth : ∀ T ∈ R_sim.weights.support, T.depth ≤ K := by
    intro T hT
    obtain ⟨μs, -, hT'⟩ := mem_support_bind hT
    exact depth_simTree_le B μs (fun _ => none) K s₀ T hT'
  -- Bound the `η`-average error of `R_sim` against `f` by `1/3 + 1/9 = 4/9`
  have havg_err :
      simplexExpect η (fun z => relRandError R_sim f z) ≤ ((4 / 9 : ℝ≥0) : ℝ) := by
    -- Pointwise bound on `z`: `relRandError R_sim f z ≤ err_untrunc(z) + Pr[queries > K]`
    have hpt (z : Fin n → Bool) :
        relRandError R_sim f z ≤
          simplexExpect (queryProcess B Q z) (fun o => if f z o.output then 0 else 1) +
            simplexExpect (queryProcess B Q z)
              (fun o => if K < newQueries (fun _ => false) o.queried then (1 : ℝ) else 0) := by
      have h1 : relRandError R_sim f z =
          simplexExpect (simplexIID Q n) fun μs =>
            relRandError (simTree B μs (fun _ => none) K s₀) f z := by
        exact simplexExpect_bind (simplexIID Q n)
          (fun μs => simTree B μs (fun _ => none) K s₀)
          (fun T => if f z (T.eval z) then 0 else 1)
      rw [h1, ← simplexExpect_add]
      unfold queryProcess
      rw [simplexExpect_bind]
      refine simplexExpect_mono (simplexIID Q n) fun μs _ => ?_
      have hflag0 : knownFlag (fun _ : Fin n => (none : Option Bool)) = fun _ => false := rfl
      have hagree0 : KnownAgrees (fun _ : Fin n => (none : Option Bool)) z := by
        intro _ _ h; cases h
      simpa [hflag0] using relRandError_simTree_le f B μs (fun _ => none) K s₀ z hagree0
    -- Term 2 (Markov bound on `Pr[queries > K]`): at most `1/9` for EVERY `z`
    have hmarkov (z : Fin n → Bool) :
        simplexExpect (queryProcess B Q z)
          (fun o => if K < newQueries (fun _ => false) o.queried then (1 : ℝ) else 0) ≤
          (1 / 9 : ℝ) := by
      have hind (o : ProcessOutcome n S) :
          (if K < newQueries (fun _ => false) o.queried then (1 : ℝ) else 0) ≤
            (∑ i : Fin n, if o.queried i then (1 : ℝ) else 0) / ((K : ℝ) + 1) := by
        have hcard : (newQueries (fun _ => false) o.queried : ℝ) =
            ∑ i : Fin n, if o.queried i then (1 : ℝ) else 0 := by
          unfold newQueries
          rw [Finset.sum_boole]
          have hfeq : (Finset.univ.filter fun i : Fin n => false = false ∧ o.queried i = true) =
              (Finset.univ.filter fun i : Fin n => o.queried i = true) := by
            ext i; simp
          rw [hfeq]
        rw [← hcard]
        split_ifs with hlt
        · rw [le_div_iff₀ (by positivity)]
          have : K + 1 ≤ newQueries (fun _ => false) o.queried := hlt
          rw [one_mul]
          exact_mod_cast this
        · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      have hE_le := simplexExpect_mono (queryProcess B Q z) fun o _ => hind o
      have hdiv : simplexExpect (queryProcess B Q z)
            (fun o => (∑ i : Fin n, if o.queried i then (1 : ℝ) else 0) / ((K : ℝ) + 1)) =
          simplexExpect (queryProcess B Q z)
            (fun o => ∑ i : Fin n, if o.queried i then (1 : ℝ) else 0) / ((K : ℝ) + 1) := by
        simp_rw [div_eq_inv_mul, simplexExpect_mul_const]
      rw [hdiv] at hE_le
      have hds := queryProcess_expected_queries_bound B hQ z
      have hBcast : (B.depth : ℝ) ≤ (D : ℝ) := by exact_mod_cast hBdepth_le
      have hgap : χbar - minConflictFamily g Q ≤ δ := by linarith
      have hE_q :
          simplexExpect (queryProcess B Q z)
              (fun o => ∑ i : Fin n, if o.queried i then (1 : ℝ) else 0) ≤
            ((D : ℝ) + (n : ℝ) * δ) / χbar := by
        rw [le_div_iff₀ hχ0]
        have hn_mul : (n : ℝ) * (χbar - minConflictFamily g Q) ≤ (n : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
        linarith
      refine hE_le.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h9 : ((D : ℝ) + (n : ℝ) * δ) / χbar < (1 / 9 : ℝ) * ((K : ℝ) + 1) := by
        have : 9 * (((D : ℝ) + (n : ℝ) * δ) / χbar) < (K : ℝ) + 1 := by
          simpa [mul_div_assoc] using hK_gt
        linarith
      linarith
    -- Term 1 (`η`-average of untruncated error): equals `relDistError B γSimplex (composeRel f g)`
    have huntrunc :
        simplexExpect η (fun z =>
          simplexExpect (queryProcess B Q z) (fun o => if f z o.output then 0 else 1)) =
        relDistError B γSimplex (composeRel f g) := by
      have hperz (z : Fin n → Bool) :
          simplexExpect (queryProcess B Q z) (fun o => if f z o.output then 0 else 1) =
            ∑ x : Fin n × Fin m → Bool,
              (gammaOfZ Q z x).toReal * (if composeRel f g x (B.eval x) then (0 : ℝ) else 1) := by
        have h8 := queryProcess_output_prob B Q z (fun s => ¬ f z s)
        have hlhs :
            simplexExpect (queryProcess B Q z) (fun o => if f z o.output then (0 : ℝ) else 1) =
            simplexExpect (queryProcess B Q z) (fun o => if ¬ f z o.output then (1 : ℝ) else 0) :=
          simplexExpect_congr _ fun o _ => by by_cases h : f z o.output <;> simp [h]
        rw [hlhs, h8]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ (gammaOfZ Q z).support
        · -- Every `x ∈ supp(γ_z(Q))` satisfies `g (x_i) = some (z i)` for all `i`,
          -- so `composeRel f g x s ↔ f z s`
          have hgx : ∀ i, g (fun j => x (i, j)) = some (z i) := by
            unfold gammaOfZ at hx
            obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
            intro i
            have hyi := (PMF.mem_support_pi_iff _ _).mp hy i
            obtain ⟨p, -, hpy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hyi
            cases hzi : z i
            · simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hpy
              exact (hQ p.1 p.2).1 (y i) hpy
            · simp only [hzi, ↓reduceIte] at hpy
              exact (hQ p.1 p.2).2 (y i) hpy
          have hiff : composeRel f g x (B.eval x) ↔ f z (B.eval x) := by
            constructor
            · intro hcomp; exact hcomp z hgx
            · intro hfz z' hz'
              have : z' = z := funext fun i => Option.some.inj ((hz' i).symm.trans (hgx i))
              exact this ▸ hfz
          by_cases hfz : f z (B.eval x) <;> simp [hfz, hiff]
        · have hzero : gammaOfZ Q z x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
          simp [hzero]
      simp_rw [hperz]
      unfold simplexExpect relDistError StdSimplex.errorProb
      rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      have hγx : γSimplex.weights x = (γPMF x).toReal := by
        simp [γSimplex, PMF.toStdSimplex]
      rw [hγx]
      dsimp only [γPMF, gammaOfDist]
      rw [PMF.bind_apply_toReal]
      refine Finset.sum_congr rfl fun z _ => by rw [hη_apply z]
    calc simplexExpect η (fun z => relRandError R_sim f z)
        ≤ simplexExpect η (fun z =>
            simplexExpect (queryProcess B Q z) (fun o => if f z o.output then 0 else 1) +
              (1 / 9 : ℝ)) := by
          refine simplexExpect_mono η fun z _ => (hpt z).trans (add_le_add le_rfl (hmarkov z))
      _ = simplexExpect η (fun z =>
            simplexExpect (queryProcess B Q z) (fun o => if f z o.output then 0 else 1)) +
          (1 / 9 : ℝ) := by
          rw [simplexExpect_add, simplexExpect_const]
      _ = relDistError B γSimplex (composeRel f g) + (1 / 9 : ℝ) := by rw [huntrunc]
      _ ≤ ((1 / 3 : ℝ≥0) : ℝ) + (1 / 9 : ℝ) := add_le_add hBerr le_rfl
      _ = ((4 / 9 : ℝ≥0) : ℝ) := by push_cast; ring
  -- Average over `R_sim` to extract a single deterministic tree of depth `≤ K` with error `≤ 4/9`
  obtain ⟨T, hTsupp, hTerr⟩ :=
    StdSimplex.exists_mem_support_le_sum_mul R_sim fun T => relDistError T η f
  have hswap_err :
      (R_sim.weights.sum fun T w => w * relDistError T η f) =
        simplexExpect η (fun z => relRandError R_sim f z) := by
    unfold relDistError relRandError simplexExpect StdSimplex.errorProb Finsupp.sum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap_err] at hTerr
  have hdist_le : distQueryComplexity (4 / 9 : ℝ≥0) η f ≤ K :=
    (distQueryComplexity_le_depth (hTerr.trans havg_err)).trans (hR_depth T hTsupp)
  exact (Nat.cast_le.mpr hdist_le).trans hK_le

/-- Main theorem:
for any total relation `f ⊆ {0,1}^n × S` and any partial Boolean function
`g : {0,1}^m → {0,1,*}`,
`R_{1/3}(f ∘ g^n) ≥ (1 / (9 √52)) · R_{4/9}(f) · √(R_{1/3}(g))`. -/
theorem randQueryComplexity_compose_ge_sqrt_rand {n m : ℕ} {S : Type*}
    {f : (Fin n → Bool) → S → Prop} (hf : ∀ z, ∃ s, f z s) (g : PartialBoolFun m) :
    (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) *
        Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel) ≤
      (randQueryComplexityOn (1 / 3 : ℝ≥0) (composeRel f g) : ℝ) := by
  have h3 := sqrt_randQueryComplexity_le_maxConflictComplexity g
  have h4 := randQueryComplexity_compose_ge_maxConflict hf g
  have hmul :
      (1 / 9 : ℝ) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) *
          ((1 / Real.sqrt 52) * Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel)) ≤
        (1 / 9 : ℝ) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) * maxConflictComplexity g :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have heq :
      (1 / (9 * Real.sqrt 52)) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) *
          Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel) =
        (1 / 9 : ℝ) * (randQueryComplexity (4 / 9 : ℝ≥0) f : ℝ) *
          ((1 / Real.sqrt 52) * Real.sqrt (randQueryComplexity (1 / 3 : ℝ≥0) g.toRel)) := by
    ring
  rw [heq]
  exact hmul.trans h4

end CslibFrontier.Computability.QueryComplexity.MaxConflict
