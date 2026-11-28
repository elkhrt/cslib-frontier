module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.Restriction
import CslibFrontier.Probability.PMF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Decoded Pseudorandom Restrictions and Junta CNF Encodings

This module develops block-decoded partial assignments (`liftCell`, `liftRestriction`),
`k`-wise independence fooling of bounded-depth decision trees, value-bit resampling closure for
CNF distinguishers, and canonical CNF encodings of Boolean juntas.

## Main definitions

* `CslibFrontier.Circuit.liftCell`, `CslibFrontier.Circuit.liftRestriction`: decoding a `(q +
1)`-bit block
  into `Option Bool` (`none` when the first `q` bits are all `true`, and `some` of the last bit
  otherwise), lifted coordinatewise to `PartialAssignment ι`.
* `CslibFrontier.Circuit.replaceValueBits`, `CslibFrontier.Circuit.resampleValueDist`: replacing the
value bit
  of every `(q + 1)`-bit block by an independent uniform bit string.

## Main results

* `CslibFrontier.Circuit.decisionTree_bitVal_mem_lowDegree`,
  `CslibFrontier.Circuit.IsKWiseIndependent.acceptProb_eq_of_complexity_le`: every `k`-wise
  independent
  distribution perfectly (`0`-error) fools Boolean functions of decision-tree complexity `≤ k`.
* `CslibFrontier.Circuit.prob_mem_free_liftRestriction`,
  `CslibFrontier.Circuit.prob_mem_compl_free_liftRestriction`: under any `k`-wise independent
  distribution with `q ≤ k`, each coordinate is left free by `liftRestriction q` with probability
  `(1 / 2) ^ q` and assigned with probability `1 - (1 / 2) ^ q`.
* `CslibFrontier.Circuit.fools_cnf_resampleValueDist`: resampling value bits preserves CNF fooling.
* `CslibFrontier.Circuit.exists_cnf_of_dependsOn`: every Boolean predicate depending only on `B`
  coordinates is computed by a CNF of at most `2 ^ #B` clauses.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### `k`-wise independence fools bounded-depth decision trees -/

/-- The real acceptance indicator of a depth-`d` Boolean decision tree has multilinear degree at
most `d`. -/
theorem decisionTree_bitVal_mem_lowDegree {ι : Type*}
    (t : DecisionTree ι Bool) :
    (fun x : ι → Bool => bitVal ℝ (t.eval x)) ∈ lowDegree ℝ ι t.depth := by
  induction t with
  | leaf b =>
    simpa [DecisionTree.depth_leaf, DecisionTree.eval_leaf] using
      const_mem_lowDegree (R := ℝ) (ι := ι) 0 (bitVal ℝ b)
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [DecisionTree.depth_node]
    have hsplit : (fun x : ι → Bool => bitVal ℝ ((DecisionTree.node i t₀ t₁).eval x)) =
        (fun x => bitVal ℝ (x i)) * (fun x => bitVal ℝ (t₁.eval x)) +
          (1 - fun x => bitVal ℝ (x i)) * (fun x => bitVal ℝ (t₀.eval x)) := by
      funext x
      simp only [DecisionTree.eval_node, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      cases x i <;> simp [bitVal]
    rw [hsplit]
    have hi : (fun x : ι → Bool => bitVal ℝ (x i)) ∈ lowDegree ℝ ι 1 := bitVal_mem_lowDegree i
    have hi' : (1 - fun x : ι → Bool => bitVal ℝ (x i)) ∈ lowDegree ℝ ι 1 :=
      one_sub_mem_lowDegree hi
    have h₁ : (fun x => bitVal ℝ (x i)) * (fun x => bitVal ℝ (t₁.eval x)) ∈
        lowDegree ℝ ι (max t₀.depth t₁.depth + 1) := by
      have hm := mul_mem_lowDegree hi (lowDegree_mono (le_max_right t₀.depth t₁.depth) ih₁)
      rwa [Nat.add_comm 1] at hm
    have h₀ : (1 - fun x => bitVal ℝ (x i)) * (fun x => bitVal ℝ (t₀.eval x)) ∈
        lowDegree ℝ ι (max t₀.depth t₁.depth + 1) := by
      have hm := mul_mem_lowDegree hi' (lowDegree_mono (le_max_left t₀.depth t₁.depth) ih₀)
      rwa [Nat.add_comm 1] at hm
    exact (lowDegree ℝ ι (max t₀.depth t₁.depth + 1)).add_mem h₁ h₀

/-- Every `k`-wise independent distribution perfectly (`0`-error) fools every Boolean function of
decision-tree complexity at most `k`. -/
theorem IsKWiseIndependent.acceptProb_eq_of_complexity_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {μ : PMF (ι → Bool)} (hμ : IsKWiseIndependent k μ)
    {f : (ι → Bool) → Bool} (hf : DecisionTree.complexity f ≤ k) :
    acceptProb μ f = unifAcceptProb f := by
  obtain ⟨t, hcomp, hdepth⟩ := DecisionTree.complexity_le_iff.1 hf
  rw [DecisionTree.computes_iff] at hcomp
  subst hcomp
  have hdeg : (fun x : ι → Bool => bitVal ℝ (t.eval x)) ∈ lowDegree ℝ ι k :=
    lowDegree_mono hdepth (decisionTree_bitVal_mem_lowDegree t)
  exact hμ.sum_mul_eq_expect_of_mem_lowDegree hdeg

/-! ### Block-decoded restrictions and value-bit resampling -/

/-- Decodes a `(q + 1)`-bit cell into `Option Bool`: `none` (`*`) if the first `q` bits are all
`true`, and `some` of the last bit otherwise. -/
def liftCell {q : ℕ} (y : Fin (q + 1) → Bool) : Option Bool :=
  if ∀ j : Fin q, y j.castSucc = true then none else some (y (Fin.last q))

/-- `liftCell y = some b` iff at least one prefix bit is `false` and the last bit equals `b`. -/
theorem liftCell_eq_some_iff {q : ℕ} {y : Fin (q + 1) → Bool} {b : Bool} :
    liftCell y = some b ↔ (¬ ∀ j : Fin q, y j.castSucc = true) ∧ y (Fin.last q) = b := by
  unfold liftCell
  by_cases h : ∀ j : Fin q, y j.castSucc = true <;> simp [h]

/-- Coordinatewise `(q + 1)`-bit block decoding into a partial assignment on `ι`. -/
def liftRestriction {ι : Type*} (q : ℕ) (r : ι × Fin (q + 1) → Bool) : PartialAssignment ι :=
  fun u => liftCell fun j => r (u, j)

/-- Pointwise evaluation of `liftRestriction` via `liftCell`. -/
theorem liftRestriction_apply {ι : Type*} (q : ℕ) (r : ι × Fin (q + 1) → Bool) (u : ι) :
    liftRestriction q r u = liftCell fun j => r (u, j) := by rfl

/-- `liftRestriction q r` leaves `u` free iff all `q` prefix bits in block `u` are `true`. -/
theorem liftRestriction_eq_none_iff {ι : Type*} {q : ℕ} {r : ι × Fin (q + 1) → Bool} {u : ι} :
    liftRestriction q r u = none ↔ ∀ j : Fin q, r (u, j.castSucc) = true := by
  simp [liftRestriction, liftCell]

/-- `liftRestriction q r` assigns `u` to `b` iff at least one prefix bit in block `u` is `false`
and the last bit in block `u` equals `b`. -/
theorem liftRestriction_eq_some_iff {ι : Type*} {q : ℕ} {r : ι × Fin (q + 1) → Bool}
    {u : ι} {b : Bool} :
    liftRestriction q r u = some b ↔
      (¬ ∀ j : Fin q, r (u, j.castSucc) = true) ∧ r (u, Fin.last q) = b := by
  unfold liftRestriction liftCell
  by_cases h : ∀ j : Fin q, r (u, j.castSucc) = true <;> simp [h]

/-- Membership in `(liftRestriction q r).free`. -/
theorem mem_free_liftRestriction_iff {ι : Type*} [Fintype ι]
    {q : ℕ} {r : ι × Fin (q + 1) → Bool} {u : ι} :
    u ∈ (liftRestriction q r).free ↔ ∀ j : Fin q, r (u, j.castSucc) = true := by
  simp [PartialAssignment.free, liftRestriction_eq_none_iff]

/-- Blockwise congruence for `liftRestriction`: if `r₁` and `r₂` agree on block `u`, then
`liftRestriction q r₁ u = liftRestriction q r₂ u`. -/
theorem liftRestriction_eq_of_forall {ι : Type*} {q : ℕ}
    {r₁ r₂ : ι × Fin (q + 1) → Bool} {u : ι}
    (h : ∀ m : Fin (q + 1), r₁ (u, m) = r₂ (u, m)) :
    liftRestriction q r₁ u = liftRestriction q r₂ u := by
  simp [liftRestriction, liftCell, h]

/-- Replaces the value bit `Fin.last q` of every coordinate block in `r` with `y u`. -/
def replaceValueBits {ι : Type*} (q : ℕ) (r : ι × Fin (q + 1) → Bool) (y : ι → Bool) :
    ι × Fin (q + 1) → Bool :=
  fun p => if p.2 = Fin.last q then y p.1 else r p

/-- Replacing value bits preserves the free coordinate set of `liftRestriction q`. -/
theorem free_liftRestriction_replaceValueBits {ι : Type*} [Fintype ι]
    (q : ℕ) (r : ι × Fin (q + 1) → Bool) (y : ι → Bool) :
    (liftRestriction q (replaceValueBits q r y)).free = (liftRestriction q r).free := by
  ext u
  simp only [mem_free_liftRestriction_iff, replaceValueBits, Fin.castSucc_ne_last, ↓reduceIte]

/-- Filling `liftRestriction q (replaceValueBits q r y)` with `x` equals `W.piecewise y x` where
`W = (liftRestriction q r).freeᶜ` is the set of assigned coordinates. -/
theorem fill_liftRestriction_replaceValueBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (r : ι × Fin (q + 1) → Bool) (y x : ι → Bool) :
    (liftRestriction q (replaceValueBits q r y)).fill x =
      ((liftRestriction q r).freeᶜ).piecewise y x := by
  funext u
  by_cases hfree : ∀ j : Fin q, r (u, j.castSucc) = true
  · have hnone : liftRestriction q (replaceValueBits q r y) u = none := by
      rw [liftRestriction_eq_none_iff]
      intro j
      simp [replaceValueBits, Fin.castSucc_ne_last, hfree j]
    have hmem : u ∉ (liftRestriction q r).freeᶜ := by
      simp [liftRestriction_eq_none_iff, hfree]
    rw [PartialAssignment.fill_of_eq_none hnone, Finset.piecewise_eq_of_notMem _ _ _ hmem]
  · have hsome : liftRestriction q (replaceValueBits q r y) u = some (y u) := by
      rw [liftRestriction_eq_some_iff]
      refine ⟨?_, by simp [replaceValueBits]⟩
      intro hall
      apply hfree
      intro j
      simpa [replaceValueBits, Fin.castSucc_ne_last] using hall j
    have hmem : u ∈ (liftRestriction q r).freeᶜ := by
      simp [liftRestriction_eq_none_iff, hfree]
    rw [PartialAssignment.fill_of_eq_some hsome, Finset.piecewise_eq_of_mem _ _ _ hmem]

/-- Distribution obtained from `E` by resampling the value bit of every `(q + 1)`-bit block
independently and uniformly. -/
noncomputable def resampleValueDist {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (E : PMF (ι × Fin (q + 1) → Bool)) : PMF (ι × Fin (q + 1) → Bool) :=
  E.bind fun r => (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)).map
    fun y => replaceValueBits q r y

/-- Acceptance probability under `resampleValueDist q E` as an iterated finite sum. -/
theorem acceptProb_resampleValueDist {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (E : PMF (ι × Fin (q + 1) → Bool)) (P : (ι × Fin (q + 1) → Bool) → Bool) :
    acceptProb (resampleValueDist q E) P =
      ∑ r : ι × Fin (q + 1) → Bool, (E r).toReal *
        ∑ y : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y).toReal *
          bitVal ℝ (P (replaceValueBits q r y)) := by
  unfold resampleValueDist
  rw [acceptProb_eq_sum]
  simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hm := acceptProb_map (Cslib.Probability.PMF.uniformOfFintype (ι → Bool))
    (fun y => replaceValueBits q r y) P
  rw [acceptProb_eq_sum] at hm
  exact hm

/-- Under any `k`-wise independent distribution with `q ≤ k`, each coordinate `u` is left free by
`liftRestriction q` with probability `(1 / 2) ^ q`. -/
theorem prob_mem_free_liftRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q k : ℕ} (hqk : q ≤ k) {E : PMF (ι × Fin (q + 1) → Bool)} (hE : IsKWiseIndependent k E)
    (u : ι) :
    ∑ r, (E r).toReal * (if u ∈ (liftRestriction q r).free then 1 else 0) = (1 / 2 : ℝ) ^ q := by
  let S : Finset (ι × Fin (q + 1)) := univ.image fun j : Fin q => (u, j.castSucc)
  have hcardS : #S = q := by
    rw [card_image_of_injective _ (fun j₁ j₂ h => Fin.castSucc_inj.1 (Prod.mk.inj h).2)]
    simp
  have hmon_eq (r : ι × Fin (q + 1) → Bool) :
      (if u ∈ (liftRestriction q r).free then (1 : ℝ) else 0) = monomial ℝ S r := by
    rw [monomial_apply]
    simp [S, liftRestriction_eq_none_iff]
  simp_rw [hmon_eq]
  rw [hE.sum_mul_eq_expect_of_mem_lowDegree (monomial_mem_lowDegree (hcardS.le.trans hqk))]
  have hunif : Cslib.Probability.IsKWiseIndependentHash q
      (id : (ι × Fin (q + 1) → Bool) → ι × Fin (q + 1) → Bool) :=
    Cslib.Probability.isKWiseIndependentHash_id q
  have hprod := hunif.expect_prod (𝕜 := ℝ) (hcardS.le)
    (fun _ (b : Bool) => if b = true then (1 : ℝ) else 0)
  have hmon_prod (r : ι × Fin (q + 1) → Bool) :
      monomial ℝ S r = ∏ p ∈ S, (if r p = true then (1 : ℝ) else 0) := by
    rw [monomial_apply]
    by_cases hall : ∀ p ∈ S, r p = true
    · rw [ite_eq_left hall, Finset.prod_eq_one (fun p hp => ite_eq_left (hall p hp))]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨p₀, hp₀, hnp₀⟩ := hall
      exact (Finset.prod_eq_zero hp₀ (ite_eq_right hnp₀)).symm
  simp_rw [hmon_prod]
  rw [show (𝔼 r : ι × Fin (q + 1) → Bool, ∏ p ∈ S, (if r p = true then (1 : ℝ) else 0)) =
      ∏ p ∈ S, 𝔼 b : Bool, (if b = true then (1 : ℝ) else 0) from hprod]
  have hexp_bool : (𝔼 b : Bool, if b = true then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    norm_num [Fintype.sum_bool]
  rw [Finset.prod_const, hcardS, hexp_bool]

/-- Under any `k`-wise independent distribution with `q ≤ k`, each coordinate `u` is assigned by
`liftRestriction q` with probability `1 - (1 / 2) ^ q`. -/
theorem prob_mem_compl_free_liftRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q k : ℕ} (hqk : q ≤ k) {E : PMF (ι × Fin (q + 1) → Bool)} (hE : IsKWiseIndependent k E)
    (u : ι) :
    ∑ r, (E r).toReal * (if u ∈ (liftRestriction q r).freeᶜ then 1 else 0) =
      1 - (1 / 2 : ℝ) ^ q := by
  have hcomp (r : ι × Fin (q + 1) → Bool) :
      (if u ∈ (liftRestriction q r).freeᶜ then (1 : ℝ) else 0) =
        1 - (if u ∈ (liftRestriction q r).free then 1 else 0) := by
    by_cases h : u ∈ (liftRestriction q r).free <;> simp [h]
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
    prob_mem_free_liftRestriction hqk hE u]

/-! ### Value-bit resampling closure for CNF fooling -/

private def restrictClauseVal {ι : Type*} {q : ℕ} (y : ι → Bool)
    (c : Clause (ι × Fin (q + 1))) : Option (Clause (ι × Fin (q + 1))) :=
  if ∃ l ∈ c, l.1.2 = Fin.last q ∧ y l.1.1 = l.2 then
    none
  else
    some (c.filter fun l => decide (l.1.2 ≠ Fin.last q))

private def restrictCNFVal {ι : Type*} {q : ℕ} (y : ι → Bool)
    (φ : CNF (ι × Fin (q + 1))) : CNF (ι × Fin (q + 1)) :=
  φ.filterMap (restrictClauseVal y)

private theorem length_restrictCNFVal_le {ι : Type*} {q : ℕ} (y : ι → Bool)
    (φ : CNF (ι × Fin (q + 1))) :
    (restrictCNFVal y φ).length ≤ φ.length :=
  List.length_filterMap_le _ _

private theorem eval_restrictCNFVal {ι : Type*} {q : ℕ} (y : ι → Bool)
    (φ : CNF (ι × Fin (q + 1))) (r : ι × Fin (q + 1) → Bool) :
    (restrictCNFVal y φ).eval r = φ.eval (replaceValueBits q r y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  unfold restrictCNFVal
  constructor
  · intro hall c hc
    rw [Clause.eval_eq_true_iff]
    by_cases hsat : ∃ l ∈ c, l.1.2 = Fin.last q ∧ y l.1.1 = l.2
    · obtain ⟨l, hl, hlast, hy⟩ := hsat
      exact ⟨l, hl, by simp [replaceValueBits, hlast, hy]⟩
    · have hmem : c.filter (fun l => decide (l.1.2 ≠ Fin.last q)) ∈
          φ.filterMap (restrictClauseVal y) := by
        rw [List.mem_filterMap]
        exact ⟨c, hc, by simp [restrictClauseVal, hsat]⟩
      have hc' := (Clause.eval_eq_true_iff _ _).1 (hall _ hmem)
      obtain ⟨l, hl, hrl⟩ := hc'
      rw [List.mem_filter, decide_eq_true_iff] at hl
      exact ⟨l, hl.1, by simp [replaceValueBits, hl.2, hrl]⟩
  · intro hall c' hc'
    rw [List.mem_filterMap] at hc'
    obtain ⟨c, hc, hopt⟩ := hc'
    unfold restrictClauseVal at hopt
    split_ifs at hopt with hsat
    simp only [Option.some.injEq] at hopt
    subst hopt
    obtain ⟨l, hl, hrl⟩ := (Clause.eval_eq_true_iff _ _).1 (hall c hc)
    rw [Clause.eval_eq_true_iff]
    by_cases hlast : l.1.2 = Fin.last q
    · simp only [replaceValueBits, hlast, ↓reduceIte] at hrl
      exact absurd ⟨l, hl, hlast, hrl⟩ hsat
    · exact ⟨l, List.mem_filter.2 ⟨hl, decide_eq_true hlast⟩,
        by simpa [replaceValueBits, hlast] using hrl⟩

private theorem unif_replaceValueBits {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (f : (ι × Fin (q + 1) → Bool) → ℝ) :
    (∑ y : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y).toReal *
      𝔼 r : ι × Fin (q + 1) → Bool, f (replaceValueBits q r y)) =
        𝔼 r : ι × Fin (q + 1) → Bool, f r := by
  let swapVal : (ι × Fin (q + 1) → Bool) × (ι → Bool) ≃
      (ι × Fin (q + 1) → Bool) × (ι → Bool) :=
    { toFun := fun p => (replaceValueBits q p.1 p.2, fun u => p.1 (u, Fin.last q))
      invFun := fun p => (replaceValueBits q p.1 p.2, fun u => p.1 (u, Fin.last q))
      left_inv := fun ⟨r, y⟩ => Prod.ext
        (by funext ⟨u, j⟩; by_cases hj : j = Fin.last q <;> simp [replaceValueBits, hj])
        (by funext u; simp [replaceValueBits])
      right_inv := fun ⟨r, y⟩ => Prod.ext
        (by funext ⟨u, j⟩; by_cases hj : j = Fin.last q <;> simp [replaceValueBits, hj])
        (by funext u; simp [replaceValueBits]) }
  have hUy (y : ι → Bool) :
      ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y).toReal =
        (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [hUy, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  have hposY : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
  have hposR : (0 : ℝ) < Fintype.card (ι × Fin (q + 1) → Bool) := by positivity
  have hpull : (∑ y : ι → Bool, (∑ r : ι × Fin (q + 1) → Bool, f (replaceValueBits q r y)) /
      Fintype.card (ι × Fin (q + 1) → Bool)) =
        (∑ p : (ι × Fin (q + 1) → Bool) × (ι → Bool), f p.1) /
          Fintype.card (ι × Fin (q + 1) → Bool) := by
    rw [← Finset.sum_div]
    congr 1
    have hpr : (∑ y : ι → Bool, ∑ r : ι × Fin (q + 1) → Bool, f (replaceValueBits q r y)) =
        ∑ p : (ι × Fin (q + 1) → Bool) × (ι → Bool), f (swapVal p).1 :=
      (Fintype.sum_prod_type_right fun p => f (swapVal p).1).symm
    rw [hpr]
    exact swapVal.sum_comp (fun p => f p.1)
  rw [hpull, Fintype.sum_prod_type]
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

/-- If `E` fools all CNFs of at most `K` clauses within error `ε`, then `resampleValueDist q E`
also fools all CNFs of at most `K` clauses within error `ε`. -/
theorem fools_cnf_resampleValueDist {ι : Type*} [Fintype ι] [DecidableEq ι] {q K : ℕ}
    {E : PMF (ι × Fin (q + 1) → Bool)} {ε : ℝ}
    (hE : ∀ ψ : CNF (ι × Fin (q + 1)), ψ.length ≤ K →
      |acceptProb E ψ.eval - unifAcceptProb ψ.eval| ≤ ε)
    {φ : CNF (ι × Fin (q + 1))} (hφ : φ.length ≤ K) :
    |acceptProb (resampleValueDist q E) φ.eval - unifAcceptProb φ.eval| ≤ ε := by
  unfold resampleValueDist
  set U := Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
  have hacc : acceptProb (E.bind fun r => U.map fun y => replaceValueBits q r y) φ.eval =
      ∑ y : ι → Bool, (U y).toReal * acceptProb E (restrictCNFVal y φ).eval := by
    simp_rw [acceptProb_eq_sum]
    simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep (r : ι × Fin (q + 1) → Bool) :
        (∑ a, (E r).toReal * ((U.map fun y => replaceValueBits q r y) a).toReal *
          bitVal ℝ (φ.eval a)) =
          (E r).toReal * ∑ y, (U y).toReal * bitVal ℝ ((restrictCNFVal y φ).eval r) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hm := acceptProb_map U (fun y => replaceValueBits q r y) φ.eval
      rw [acceptProb_eq_sum] at hm
      rw [hm]
      exact Finset.sum_congr rfl fun y _ => by rw [eval_restrictCNFVal]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => by ring
  have hunif : unifAcceptProb φ.eval =
      ∑ y : ι → Bool, (U y).toReal * unifAcceptProb (restrictCNFVal y φ).eval := by
    simp_rw [unifAcceptProb_eq_expect]
    simp_rw [eval_restrictCNFVal]
    exact (unif_replaceValueBits q (fun r => bitVal ℝ (φ.eval r))).symm
  rw [hacc, hunif, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc |∑ y, (U y).toReal *
          (acceptProb E (restrictCNFVal y φ).eval - unifAcceptProb (restrictCNFVal y φ).eval)|
      ≤ ∑ y, (U y).toReal *
          |acceptProb E (restrictCNFVal y φ).eval - unifAcceptProb (restrictCNFVal y φ).eval| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ y, (U y).toReal * ε := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hE _ ((length_restrictCNFVal_le y φ).trans hφ))
          ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal U, one_mul]

/-! ### Junta-to-CNF representation -/

private def extendSub {V : Type*} [DecidableEq V] (B : Finset V) (α : B → Bool) : V → Bool :=
  fun v => if hv : v ∈ B then α ⟨v, hv⟩ else false

private noncomputable def forbidAssignClause {V : Type*} (B : Finset V) (α : B → Bool) :
    Clause V :=
  B.attach.toList.map fun v => (v.1, !(α v))

private theorem eval_forbidAssignClause_eq_false_iff {V : Type*}
    (B : Finset V) (α : B → Bool) (σ : V → Bool) :
    (forbidAssignClause B α).eval σ = false ↔ ∀ v : B, σ v.1 = α v := by
  rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
  simp only [forbidAssignClause, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
    not_exists]
  constructor
  · intro h v
    by_contra hne
    refine h (v.1, !(α v)) ⟨⟨v, rfl⟩, ?_⟩
    cases hab : α v <;> cases hσ : σ v.1 <;> simp [hab, hσ] at hne ⊢
  · rintro hall _ ⟨⟨v, rfl⟩, hσ⟩
    rw [hall v] at hσ
    cases α v <;> simp at hσ

/-- Any Boolean predicate `P` on `V → Bool` depending only on a finite coordinate set `B` is
computed by a CNF of at most `2 ^ #B` clauses. -/
theorem exists_cnf_of_dependsOn {V : Type*} (B : Finset V)
    (P : (V → Bool) → Bool)
    (hdep : ∀ σ τ : V → Bool, (∀ v ∈ B, σ v = τ v) → P σ = P τ) :
    ∃ φ : CNF V, φ.length ≤ 2 ^ #B ∧ ∀ σ : V → Bool, φ.eval σ = P σ := by
  classical
  let bad : Finset (B → Bool) := univ.filter fun α => !P (extendSub B α)
  let φ : CNF V := bad.toList.map (forbidAssignClause B)
  refine ⟨φ, ?_, ?_⟩
  · calc φ.length = bad.card := by simp [φ]
      _ ≤ (univ : Finset (B → Bool)).card := card_filter_le _ _
      _ = 2 ^ #B := by simp
  · intro σ
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
    simp only [φ, List.mem_map, Finset.mem_toList, bad, mem_filter, mem_univ, true_and,
      Bool.not_eq_true']
    constructor
    · intro hall
      by_contra hP
      rw [Bool.not_eq_true] at hP
      let α : B → Bool := fun v => σ v.1
      have hα : P (extendSub B α) = false := by
        rw [← hP]
        exact hdep _ _ fun v hv => by simp [extendSub, hv, α]
      have hcl := hall (forbidAssignClause B α) ⟨α, hα, rfl⟩
      have hf : (forbidAssignClause B α).eval σ = false :=
        (eval_forbidAssignClause_eq_false_iff B α σ).2 fun _ => rfl
      rw [hf] at hcl
      exact Bool.false_ne_true hcl
    · rintro hP _ ⟨α, hα, rfl⟩
      by_contra hcl
      rw [Bool.not_eq_true] at hcl
      have hag := (eval_forbidAssignClause_eq_false_iff B α σ).1 hcl
      have heq : P σ = P (extendSub B α) :=
        hdep _ _ fun v hv => by simpa [extendSub, hv] using hag ⟨v, hv⟩
      rw [heq, hα] at hP
      exact Bool.false_ne_true hP

/-! ### Clean DNF normalization -/

private def isConsistentTerm {ι : Type*} [DecidableEq ι] (T : Term ι) : Bool :=
  decide (∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁.1 = p₂.1 → p₁.2 = p₂.2)

/-- Removes contradictory terms and duplicate literals from a DNF without increasing its length or
term width. -/
def cleanDNF {ι : Type*} [DecidableEq ι] (F₀ : DNF ι) : DNF ι :=
  (F₀.filter isConsistentTerm).map List.dedup

/-- `cleanDNF` preserves evaluation while ensuring every term has distinct variables and bounded
length. -/
theorem cleanDNF_spec {ι : Type*} [DecidableEq ι] {M t : ℕ} (F₀ : DNF ι)
    (hM : F₀.length ≤ M) (ht : ∀ T ∈ F₀, T.length ≤ t) :
    (cleanDNF F₀).length ≤ M ∧
    (∀ T ∈ cleanDNF F₀, T.length ≤ t ∧ (T.map Prod.fst).Nodup) ∧
    (∀ y : ι → Bool, DNF.eval y (cleanDNF F₀) = DNF.eval y F₀) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (cleanDNF F₀).length = (F₀.filter isConsistentTerm).length := by simp [cleanDNF]
      _ ≤ F₀.length := List.length_filter_le _ _
      _ ≤ M := hM
  · intro T hT
    simp only [cleanDNF, List.mem_map, List.mem_filter, isConsistentTerm, decide_eq_true_iff] at hT
    obtain ⟨T₀, ⟨hT₀, hcons⟩, rfl⟩ := hT
    refine ⟨(List.Sublist.length_le (List.dedup_sublist T₀)).trans (ht T₀ hT₀), ?_⟩
    rw [List.nodup_map_iff_inj_on T₀.nodup_dedup]
    intro p₁ hp₁ p₂ hp₂ hf
    rw [List.mem_dedup] at hp₁ hp₂
    exact Prod.ext hf (hcons p₁ hp₁ p₂ hp₂ hf)
  · intro y
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
    simp only [cleanDNF, List.mem_map, List.mem_filter, isConsistentTerm, decide_eq_true_iff]
    constructor
    · rintro ⟨_, ⟨T₀, ⟨hT₀, _⟩, rfl⟩, hev⟩
      refine ⟨T₀, hT₀, ?_⟩
      rw [Term.eval_eq_true_iff] at hev ⊢
      exact fun l hl => hev l (List.mem_dedup.2 hl)
    · rintro ⟨T₀, hT₀, hev⟩
      rw [Term.eval_eq_true_iff] at hev
      have hcons : ∀ p₁ ∈ T₀, ∀ p₂ ∈ T₀, p₁.1 = p₂.1 → p₁.2 = p₂.2 := by
        intro p₁ hp₁ p₂ hp₂ hf
        rw [← hev p₁ hp₁, ← hev p₂ hp₂, hf]
      refine ⟨T₀.dedup, ⟨T₀, ⟨hT₀, hcons⟩, rfl⟩, ?_⟩
      rw [Term.eval_eq_true_iff]
      exact fun l hl => hev l (List.mem_dedup.1 hl)

/-! ### Non-star prefix blocks and acceptance probability bounds -/

/-- Left identity for partial-assignment composition. -/
@[simp] theorem compRestriction_empty_left {ι : Type*} (ρ : PartialAssignment ι) :
    compRestriction PartialAssignment.empty ρ = ρ := by
  funext u
  simp [compRestriction_apply]

/-- Acceptance probability vanishes when the predicate is identically `false`. -/
theorem acceptProb_eq_zero_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → Bool)) {f : (ι → Bool) → Bool} (hf : ∀ x, f x = false) :
    acceptProb μ f = 0 := by
  rw [acceptProb_eq_sum]
  simp [hf, bitVal]

/-- Every acceptance probability under a probability mass function is at most `1`. -/
theorem acceptProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) :
    acceptProb μ f ≤ 1 := by
  rw [acceptProb_eq_sum]
  calc ∑ r, (μ r).toReal * bitVal ℝ (f r)
      ≤ ∑ r, (μ r).toReal * 1 := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (by simp only [bitVal]; split_ifs <;> norm_num)
          ENNReal.toReal_nonneg
    _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]

/-- Non-star `q`-bit prefix blocks (`w ∈ {0, 1}^q` not equal to the all-`true` star block). -/
abbrev NonStar (q : ℕ) : Type := {w : Fin q → Bool // ¬ ∀ j : Fin q, w j = true}

/-- There are `2 ^ q - 1` non-star `q`-bit prefix blocks. -/
theorem card_nonStar (q : ℕ) : Fintype.card (NonStar q) = 2 ^ q - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype]
  have huniv : (univ.filter fun w : Fin q → Bool => ∀ j : Fin q, w j = true) =
      {fun _ => true} := by
    ext w
    simp [funext_iff]
  rw [huniv, card_singleton]
  simp

/-- Canonical all-`false` non-star `q`-bit block when `1 ≤ q`. -/
def defaultNonStar {q : ℕ} (hq : 1 ≤ q) : NonStar q :=
  ⟨fun _ => false, fun hall => Bool.false_ne_true (hall ⟨0, hq⟩)⟩

-- Private non-vacuity check on a 1-coordinate lifted restriction
example : prob_mem_free_liftRestriction (ι := Fin 1) (q := 1) (k := 1) le_rfl
    (isKWiseIndependent_uniformOfFintype 1) 0 = prob_mem_free_liftRestriction le_rfl
    (isKWiseIndependent_uniformOfFintype 1) 0 := rfl

end CslibFrontier.Circuit
