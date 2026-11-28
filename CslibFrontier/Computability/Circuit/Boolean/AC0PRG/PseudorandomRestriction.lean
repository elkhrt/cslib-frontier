module

public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.AjtaiWigderson
public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.DerandomizedSwitching
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Pseudorandom Restrictions and `AC⁰` Collapse

This module formalizes bottom-fan-in pruning and multi-round pseudorandom restriction collapse of
unbounded-fan-in Boolean circuits (`AC⁰`) to bounded-depth decision trees using block-decoded
restrictions (`liftRestriction`) and the Trevisan–Xue derandomized switching lemma.

## Main definitions

* `CslibFrontier.Circuit.ac0RestrSet`: the set of coordinates assigned by composing an initial
  `6`-bit block-decoded restriction `r₀` with `m` subsequent `q`-bit block-decoded restrictions.
* `CslibFrontier.Circuit.ac0RestrDist`: the distribution of `ac0RestrSet q r₀ rs` under independent
draws
  `r₀ ~ E₀` and `rs ~ iidPMF E₁ m`.

## Main results

* `CslibFrontier.Circuit.exists_cnf_of_complexity_le`: every Boolean function of decision-tree
complexity
  at most `t` is computed by a `t`-CNF of at most `2 ^ t` clauses.
* `CslibFrontier.Circuit.pruning_clause_complexity_gt`: bottom-fan-in pruning of an arbitrary clause
  under `liftRestriction q` from any `(q * t)`-clause CNF-fooling distribution.
* `CslibFrontier.Circuit.sixtyFive_div_128_pow_le`: numerical decay `(65 / 128) ^ t ≤ (1 / 2) ^ L`
  whenever `1.1 * L ≤ t`.
* `CslibFrontier.Circuit.prob_mem_ac0RestrDist`: exact coordinatewise assignment probability
  `1 - (1 / 64) * ((1 / 2) ^ q) ^ m` under `6`-wise and `q`-wise independent block distributions.
* `CslibFrontier.Circuit.exists_ac0RestrSet_circuit`: depth-preserving `AC⁰` circuit construction
for
  `u ↦ decide (u ∈ ac0RestrSet q r₀ rs)` when prefix coordinates satisfy `HasTopAnd`.
* `CslibFrontier.Circuit.ac0_collapse_prob_le`: multi-round collapse of any `f ∈ ac0Functions N d S`
to a
  decision tree of depth at most `t` under `(W ~ ac0RestrDist q E₀ E₁ (d - 1), y ~ Unif)`.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### Bounded-depth decision trees as bounded-width CNFs -/

private def treeToCNF {ι : Type*} : DecisionTree ι Bool → CNF ι
  | .leaf true => []
  | .leaf false => [[]]
  | .node i t₀ t₁ =>
    ((treeToCNF t₀).map fun c => (i, true) :: c) ++
      ((treeToCNF t₁).map fun c => (i, false) :: c)

private theorem treeToCNF_spec {ι : Type*} :
    ∀ T : DecisionTree ι Bool,
      (treeToCNF T).length ≤ 2 ^ T.depth ∧
      (∀ c ∈ treeToCNF T, c.length ≤ T.depth) ∧
      (∀ x : ι → Bool, CNF.eval x (treeToCNF T) = T.eval x)
  | .leaf true => ⟨by simp [treeToCNF], by simp [treeToCNF], fun x => by simp [treeToCNF]⟩
  | .leaf false =>
    ⟨by simp [treeToCNF], by simp [treeToCNF],
      fun x => by simp [treeToCNF, CNF.eval_cons, Clause.eval_nil]⟩
  | .node i t₀ t₁ => by
    obtain ⟨hl₀, hw₀, he₀⟩ := treeToCNF_spec t₀
    obtain ⟨hl₁, hw₁, he₁⟩ := treeToCNF_spec t₁
    refine ⟨?_, ?_, ?_⟩
    · simp only [treeToCNF, List.length_append, List.length_map, DecisionTree.depth_node]
      have hm₀ : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hm₁ : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpow : 2 ^ (max t₀.depth t₁.depth + 1) =
          2 ^ max t₀.depth t₁.depth + 2 ^ max t₀.depth t₁.depth := by ring
      omega
    · intro c hc
      simp only [treeToCNF, List.mem_append, List.mem_map] at hc
      rw [DecisionTree.depth_node]
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩
      · have h := hw₀ c₀ hc₀; simp; omega
      · have h := hw₁ c₁ hc₁; simp; omega
    · intro x
      simp only [treeToCNF, CNF.eval_append, DecisionTree.eval_node]
      cases hxi : x i
      · have hleft : CNF.eval x ((treeToCNF t₀).map fun c => (i, true) :: c) = t₀.eval x := by
          rw [← he₀ x, Bool.eq_iff_iff, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
          exact forall_congr' fun c => imp_congr_right fun _ => by
            simp [Clause.eval_cons, Literal.eval_mk, hxi]
        have hright : CNF.eval x ((treeToCNF t₁).map fun c => (i, false) :: c) = true := by
          rw [CNF.eval_map_eq_true_iff]
          intro c _; simp [Clause.eval_cons, Literal.eval_mk, hxi]
        simp [hleft, hright]
      · have hleft : CNF.eval x ((treeToCNF t₀).map fun c => (i, true) :: c) = true := by
          rw [CNF.eval_map_eq_true_iff]
          intro c _; simp [Clause.eval_cons, Literal.eval_mk, hxi]
        have hright : CNF.eval x ((treeToCNF t₁).map fun c => (i, false) :: c) = t₁.eval x := by
          rw [← he₁ x, Bool.eq_iff_iff, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
          exact forall_congr' fun c => imp_congr_right fun _ => by
            simp [Clause.eval_cons, Literal.eval_mk, hxi]
        simp [hleft, hright]

/-- Every Boolean function on a finite coordinate set with `DecisionTree.complexity f ≤ t` is
computed by a `t`-CNF of at most `2 ^ t` clauses. -/
theorem exists_cnf_of_complexity_le {ι : Type*} [Finite ι] {t : ℕ} {f : (ι → Bool) → Bool}
    (hf : DecisionTree.complexity f ≤ t) :
    ∃ C : CNF ι, C.length ≤ 2 ^ t ∧ (∀ c ∈ C, c.length ≤ t) ∧ ∀ x : ι → Bool, C.eval x = f x := by
  obtain ⟨T, hcomp, hdepth⟩ := DecisionTree.complexity_le_iff.1 hf
  obtain ⟨hlen, hw, hev⟩ := treeToCNF_spec T
  have hf_eq := DecisionTree.computes_iff.1 hcomp
  exact ⟨treeToCNF T, hlen.trans (Nat.pow_le_pow_right (by omega) hdepth),
    fun c hc => (hw c hc).trans hdepth, fun x => (hev x).trans (congrFun hf_eq x)⟩

/-! ### Bottom-fan-in clause pruning under `liftRestriction` -/

private def notSomeLitCNF {ι : Type*} (q : ℕ) (l : Literal ι) : CNF (ι × Fin (q + 1)) :=
  (List.finRange q).map fun j => [((l.1, j.castSucc), true), ((l.1, Fin.last q), !l.2)]

private theorem eval_notSomeLitCNF_eq_true_iff {ι : Type*} (q : ℕ) (l : Literal ι)
    (r : ι × Fin (q + 1) → Bool) :
    CNF.eval r (notSomeLitCNF q l) = true ↔ liftRestriction q r l.1 ≠ some l.2 := by
  rw [notSomeLitCNF, CNF.eval_map_eq_true_iff, ne_eq, liftRestriction_eq_some_iff]
  simp only [List.mem_finRange, true_implies, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
    Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro hall ⟨hns, hval⟩
    apply hns
    intro j
    rcases hall j with hj | hlast
    · exact hj
    · rw [hval] at hlast
      cases l.2 <;> simp at hlast
  · intro hnot j
    by_cases hj : r (l.1, j.castSucc) = true
    · exact Or.inl hj
    · refine Or.inr ?_
      have hns : ¬ ∀ k : Fin q, r (l.1, k.castSucc) = true := fun hall => hj (hall j)
      have hne : r (l.1, Fin.last q) ≠ l.2 := fun heq => hnot ⟨hns, heq⟩
      cases h : r (l.1, Fin.last q) <;> cases hb : l.2 <;> simp_all

private theorem card_cell_ne_some (q : ℕ) (b : Bool) :
    #(univ.filter fun w : Fin (q + 1) → Bool => liftCell w ≠ some b) = 2 ^ q + 1 := by
  classical
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (q + 1) → Bool))) (p := fun w => liftCell w = some b)
  have hsome : #(univ.filter fun w : Fin (q + 1) → Bool => liftCell w = some b) = 2 ^ q - 1 := by
    let e : NonStar q ≃ {w : Fin (q + 1) → Bool // liftCell w = some b} :=
      { toFun := fun ⟨u, hu⟩ => ⟨Fin.lastCases b u,
          liftCell_eq_some_iff.2 ⟨by simpa [Fin.lastCases_castSucc] using hu, by simp⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨fun j => w j.castSucc, (liftCell_eq_some_iff.1 hw).1⟩
        left_inv := fun ⟨u, _⟩ => by ext j; simp [Fin.lastCases_castSucc]
        right_inv := fun ⟨w, hw⟩ => by
          ext k
          have hlast : w (Fin.last q) = b := (liftCell_eq_some_iff.1 hw).2
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [hlast]
          · simp }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, card_nonStar]
  have hcard_all : #(univ : Finset (Fin (q + 1) → Bool)) = 2 * 2 ^ q := by simp [pow_succ']
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
  rw [hsome, hcard_all] at hcomp
  have hne_eq : (univ.filter fun w : Fin (q + 1) → Bool => liftCell w ≠ some b) =
      univ.filter (fun w : Fin (q + 1) → Bool => ¬ liftCell w = some b) := rfl
  rw [hne_eq]
  omega

private theorem unif_notSome_prefix {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) :
    ∀ (pfx : Clause ι), (pfx.map Prod.fst).Nodup →
      unifAcceptProb (fun r : ι × Fin (q + 1) → Bool =>
        CNF.eval r (pfx.flatMap (notSomeLitCNF q))) =
        (((2 : ℝ) ^ q + 1) / (2 : ℝ) ^ (q + 1)) ^ pfx.length
  | [], _ => by
    unfold unifAcceptProb
    rw [← sum_uniformOfFintype_mul]
    simp only [List.flatMap_nil, CNF.eval_nil, bitVal, ↓reduceIte, mul_one,
      Cslib.Probability.PMF.sum_toReal, List.length_nil, pow_zero]
  | l :: ls, hnd => by
    classical
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := unif_notSome_prefix q ls hnd.2
    let e : ((Fin (q + 1) → Bool) × ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool)) ≃
        (ι × Fin (q + 1) → Bool) :=
      { toFun := fun ⟨w, r'⟩ ⟨u, m⟩ => if h : u = l.1 then w m else r' (⟨u, h⟩, m)
        invFun := fun r => (fun m => r (l.1, m), fun ⟨⟨u, _⟩, m⟩ => r (u, m))
        left_inv := fun ⟨w, r'⟩ => by
          ext x
          · simp
          · rcases x with ⟨⟨u, hu⟩, m⟩; simp [hu]
        right_inv := fun r => by
          funext ⟨u, m⟩
          by_cases h : u = l.1 <;> simp [h] }
    have hev (w : Fin (q + 1) → Bool) (r' : {u : ι // u ≠ l.1} × Fin (q + 1) → Bool) :
        bitVal ℝ (CNF.eval (e (w, r')) ((l :: ls).flatMap (notSomeLitCNF q))) =
          (if liftCell w ≠ some l.2 then (1 : ℝ) else 0) *
            bitVal ℝ (CNF.eval
              (fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2))
              (ls.flatMap (notSomeLitCNF q))) := by
      let r₁ := e (w, r')
      let r₂ : ι × Fin (q + 1) → Bool :=
        fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2)
      have hhead : CNF.eval r₁ (notSomeLitCNF q l) = decide (liftCell w ≠ some l.2) := by
        rw [Bool.eq_iff_iff, eval_notSomeLitCNF_eq_true_iff, decide_eq_true_iff,
          liftRestriction_apply]
        have hfun : (fun j : Fin (q + 1) => r₁ (l.1, j)) = w := by funext j; simp [r₁, e]
        rw [hfun]
      have htail : CNF.eval r₁ (ls.flatMap (notSomeLitCNF q)) =
          CNF.eval r₂ (ls.flatMap (notSomeLitCNF q)) := by
        rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
        refine forall_congr' fun l' => imp_congr_right fun hl' => ?_
        have hne : l'.1 ≠ l.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hl')
        rw [eval_notSomeLitCNF_eq_true_iff, eval_notSomeLitCNF_eq_true_iff,
          liftRestriction_eq_of_forall (r₁ := r₁) (r₂ := r₂) fun m => by
            dsimp only [r₁, r₂, e]; simp [hne]]
      rw [List.flatMap_cons, CNF.eval_append, hhead, htail]
      by_cases hw : liftCell w ≠ some l.2 <;>
        cases CNF.eval r₂ (ls.flatMap (notSomeLitCNF q)) <;> simp [hw, bitVal]
    have hcard_split : (Fintype.card (ι × Fin (q + 1) → Bool) : ℝ) =
        (2 : ℝ) ^ (q + 1) * Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool) := by
      have hn : Fintype.card (ι × Fin (q + 1) → Bool) =
          2 ^ (q + 1) * Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool) := by
        rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      exact_mod_cast hn
    have hsum_lhs : unifAcceptProb (fun r => CNF.eval r ((l :: ls).flatMap (notSomeLitCNF q))) =
        ((∑ w : Fin (q + 1) → Bool, if liftCell w ≠ some l.2 then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (q + 1)) *
        ((∑ r' : {u : ι // u ≠ l.1} × Fin (q + 1) → Bool,
          bitVal ℝ (CNF.eval
            (fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2))
            (ls.flatMap (notSomeLitCNF q)))) /
          Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool)) := by
      rw [unifAcceptProb_eq_expect, ← sum_uniformOfFintype_mul, ← e.sum_comp]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.sum_prod_type]
      simp_rw [hev, ← Finset.mul_sum, ← Finset.sum_mul, hcard_split]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (q + 1) := by positivity
      have hpos2 : (0 : ℝ) < Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool) := by
        positivity
      field_simp [hpos1.ne', hpos2.ne']
    have hsum_rhs : unifAcceptProb (fun r => CNF.eval r (ls.flatMap (notSomeLitCNF q))) =
        (∑ r' : {u : ι // u ≠ l.1} × Fin (q + 1) → Bool,
          bitVal ℝ (CNF.eval
            (fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2))
            (ls.flatMap (notSomeLitCNF q)))) /
          Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool) := by
      rw [unifAcceptProb_eq_expect, ← sum_uniformOfFintype_mul, ← e.sum_comp]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.sum_prod_type]
      have hindep (w : Fin (q + 1) → Bool) (r' : {u : ι // u ≠ l.1} × Fin (q + 1) → Bool) :
          CNF.eval (e (w, r')) (ls.flatMap (notSomeLitCNF q)) =
            CNF.eval (fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2))
              (ls.flatMap (notSomeLitCNF q)) := by
        rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
        refine forall_congr' fun l' => imp_congr_right fun hl' => ?_
        have hne : l'.1 ≠ l.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hl')
        rw [eval_notSomeLitCNF_eq_true_iff, eval_notSomeLitCNF_eq_true_iff,
          liftRestriction_eq_of_forall (r₁ := e (w, r'))
            (r₂ := fun p => if h : p.1 = l.1 then false else r' (⟨p.1, h⟩, p.2))
            fun m => by simp [e, hne]]
      simp_rw [hindep, ← Finset.mul_sum]
      have hcw : (Fintype.card (Fin (q + 1) → Bool) : ℝ) = (2 : ℝ) ^ (q + 1) := by simp
      rw [Finset.sum_const, card_univ, nsmul_eq_mul]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (q + 1) := by positivity
      have hpos2 : (0 : ℝ) < Fintype.card ({u : ι // u ≠ l.1} × Fin (q + 1) → Bool) := by
        positivity
      rw [hcw, hcard_split]
      field_simp [hpos1.ne', hpos2.ne']
    have hcell_sum : (∑ w : Fin (q + 1) → Bool,
        if liftCell w ≠ some l.2 then (1 : ℝ) else 0) = (2 : ℝ) ^ q + 1 := by
      rw [Finset.sum_boole]
      norm_cast
      exact card_cell_ne_some q l.2
    rw [hsum_lhs, hcell_sum, ← hsum_rhs, ih, List.length_cons, pow_succ']
    ring

/-- **Bottom-Fan-In Clause Pruning Lemma**:
For any clause `c : Clause ι`, threshold `t ≥ 1`, block size `q`, and distribution `E` on
`ι × Fin (q + 1) → Bool` fooling `(q * t)`-clause CNFs within error `ε₀`, the probability under
`r ~ E` that `c|_{liftRestriction q r}` has decision-tree complexity strictly greater than `t` is
at most `((2 ^ q + 1) / 2 ^ (q + 1)) ^ t + ε₀`. -/
theorem pruning_clause_complexity_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q t : ℕ} (_ht1 : 1 ≤ t) {ε₀ : ℝ}
    {E : PMF (ι × Fin (q + 1) → Bool)}
    (hE : ∀ ψ : CNF (ι × Fin (q + 1)), ψ.length ≤ q * t →
      |acceptProb E ψ.eval - unifAcceptProb ψ.eval| ≤ ε₀)
    (c : Clause ι) :
    acceptProb E (fun r => decide (t < DecisionTree.complexity (fun x =>
      c.eval ((liftRestriction q r).fill x)))) ≤
      (((2 : ℝ) ^ q + 1) / (2 : ℝ) ^ (q + 1)) ^ t + ε₀ := by
  have hε0 : 0 ≤ ε₀ := (abs_nonneg _).trans (hE [] (by simp))
  by_cases hcons : ∀ p₁ ∈ c, ∀ p₂ ∈ c, p₁.1 = p₂.1 → p₁.2 = p₂.2
  · let cd : Clause ι := c.dedup
    have hnd : (cd.map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on c.nodup_dedup]
      intro p₁ hp₁ p₂ hp₂ hf
      rw [List.mem_dedup] at hp₁ hp₂
      exact Prod.ext hf (hcons p₁ hp₁ p₂ hp₂ hf)
    have hcd_ev (y : ι → Bool) : Clause.eval y cd = Clause.eval y c := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
      exact ⟨fun ⟨l, hl, h⟩ => ⟨l, List.mem_dedup.1 hl, h⟩,
        fun ⟨l, hl, h⟩ => ⟨l, List.mem_dedup.2 hl, h⟩⟩
    by_cases hshort : cd.length ≤ t
    · rw [acceptProb_eq_zero_of_forall E fun r => by
        have hle : DecisionTree.complexity (fun x => c.eval ((liftRestriction q r).fill x)) ≤
          t := by
          let g := fun x : ι → Bool => c.eval ((liftRestriction q r).fill x)
          let T := DecisionTree.queryAll g (cd.map Prod.fst) (fun _ => false)
          refine (DecisionTree.complexity_le_depth (t := T) ?_).trans ?_
          · rw [DecisionTree.computes_iff]
            funext x
            rw [DecisionTree.eval_queryAll]
            simp only [g, ← hcd_ev]
            rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
            refine exists_congr fun l => and_congr_right fun hl => ?_
            have hmem : l.1 ∈ cd.map Prod.fst := List.mem_map_of_mem hl
            cases liftRestriction q r l.1 <;> simp [PartialAssignment.fill, hmem]
          · exact (DecisionTree.depth_queryAll_le _ _ _).trans
              (by simpa [List.length_map] using hshort)
        simp [not_lt_of_ge hle]]
      positivity
    · push Not at hshort
      let pfx : Clause ι := cd.take t
      have hpfx_len : pfx.length = t := List.length_take_of_le (by omega)
      have hpfx_nd : (pfx.map Prod.fst).Nodup :=
        ((List.take_sublist t cd).map Prod.fst).nodup hnd
      let ψ : CNF (ι × Fin (q + 1)) := pfx.flatMap (notSomeLitCNF q)
      have hψ_len : ψ.length ≤ q * t := by
        have hmap : (pfx.map fun l => (notSomeLitCNF q l).length) =
          List.replicate pfx.length q := by
          ext idx a; simp [notSomeLitCNF]
        simp [ψ, List.length_flatMap, hmap, hpfx_len, Nat.mul_comm]
      have hind (r : ι × Fin (q + 1) → Bool) :
          bitVal ℝ (decide (t < DecisionTree.complexity (fun x =>
            c.eval ((liftRestriction q r).fill x)))) ≤ bitVal ℝ (CNF.eval r ψ) := by
        by_cases hψ : CNF.eval r ψ = true
        · simp only [hψ, bitVal]; split_ifs <;> norm_num
        · rw [Bool.not_eq_true] at hψ
          have hex : ∃ l ∈ pfx, liftRestriction q r l.1 = some l.2 := by
            by_contra hno
            push Not at hno
            have htrue : CNF.eval r ψ = true := by
              rw [CNF.eval_flatMap_eq_true_iff]
              exact fun l hl => (eval_notSomeLitCNF_eq_true_iff q l r).2 (hno l hl)
            rw [htrue] at hψ
            exact Bool.false_ne_true hψ.symm
          obtain ⟨l, hl, hsome⟩ := hex
          have hmem_c : l ∈ c := List.mem_dedup.1 (List.mem_of_mem_take hl)
          have hconst : (fun x => c.eval ((liftRestriction q r).fill x)) = fun _ => true := by
            funext x
            rw [Clause.eval_eq_true_iff]
            exact ⟨l, hmem_c, PartialAssignment.fill_of_eq_some hsome x⟩
          have hc0 : DecisionTree.complexity (fun x => c.eval ((liftRestriction q r).fill x)) =
            0 := by
            rw [hconst]; exact DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
          simp [hc0, hψ, bitVal]
      have hmono : acceptProb E (fun r => decide (t < DecisionTree.complexity (fun x =>
          c.eval ((liftRestriction q r).fill x)))) ≤ acceptProb E ψ.eval :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hind r) ENNReal.toReal_nonneg
      have hfool := (le_abs_self _).trans (hE ψ hψ_len)
      have hunif := unif_notSome_prefix q pfx hpfx_nd
      rw [hpfx_len] at hunif
      change unifAcceptProb ψ.eval = _ at hunif
      linarith
  · push Not at hcons
    obtain ⟨p₁, hp₁, p₂, hp₂, hf, hne⟩ := hcons
    rw [acceptProb_eq_zero_of_forall E fun r => by
      have hconst : (fun x => c.eval ((liftRestriction q r).fill x)) = fun _ => true := by
        funext x
        rw [Clause.eval_eq_true_iff]
        cases hval : ((liftRestriction q r).fill x) p₁.1 <;> cases hb₁ : p₁.2 <;>
          cases hb₂ : p₂.2
        · exact absurd (hb₁.trans hb₂.symm) hne
        · exact ⟨p₁, hp₁, hval.trans hb₁.symm⟩
        · exact ⟨p₂, hp₂, by rw [← hf, hval, hb₂]⟩
        · exact absurd (hb₁.trans hb₂.symm) hne
        · exact absurd (hb₁.trans hb₂.symm) hne
        · exact ⟨p₂, hp₂, by rw [← hf, hval, hb₂]⟩
        · exact ⟨p₁, hp₁, hval.trans hb₁.symm⟩
        · exact absurd (hb₁.trans hb₂.symm) hne
      have hc0 : DecisionTree.complexity (fun x => c.eval ((liftRestriction q r).fill x)) = 0 := by
        rw [hconst]; exact DecisionTree.complexity_eq_zero_iff.2 fun _ _ => rfl
      simp [hc0]]
    positivity

/-- Numerical inequality `(65 / 128) ^ t ≤ (1 / 2) ^ L` whenever `1.1 * L ≤ t`. -/
theorem sixtyFive_div_128_pow_le {t : ℕ} {L : ℝ} (_hL : 0 ≤ L)
    (ht : (11 / 10 : ℝ) * L ≤ (t : ℝ)) :
    ((65 : ℝ) / 128) ^ t ≤ (1 / 2 : ℝ) ^ L := by
  have h11 : ((65 : ℝ) / 128) ^ (11 : ℕ) ≤ ((1 / 2 : ℝ) ^ (10 / 11 : ℝ)) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (10 / 11 : ℝ)), ← Real.rpow_mul (by norm_num)]
    have hmul : (10 / 11 : ℝ) * ((11 : ℕ) : ℝ) = (10 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
    norm_num
  have hbase : (65 : ℝ) / 128 ≤ (1 / 2 : ℝ) ^ (10 / 11 : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (by positivity) (by omega : (11 : ℕ) ≠ 0)
    linarith
  have hexp : L ≤ (10 / 11 : ℝ) * (t : ℝ) := by linarith
  calc ((65 : ℝ) / 128) ^ t
      ≤ ((1 / 2 : ℝ) ^ (10 / 11 : ℝ)) ^ t := pow_le_pow_left₀ (by norm_num) hbase t
    _ = (1 / 2 : ℝ) ^ ((10 / 11 : ℝ) * (t : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (1 / 2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp

/-! ### Multi-round pseudorandom restriction distribution and circuit construction -/

/-- The set of coordinates assigned by composing an initial `6`-bit lifted restriction `r₀` with `m`
subsequent `q`-bit lifted restrictions `rs 0, ..., rs (m - 1)`. -/
def ac0RestrSet {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (r₀ : ι × Fin 7 → Bool) {m : ℕ} (rs : Fin m → (ι × Fin (q + 1) → Bool)) : Finset ι :=
  (liftRestriction 6 r₀).freeᶜ ∪ univ.biUnion fun a => (liftRestriction q (rs a)).freeᶜ

/-- Membership characterization for `ac0RestrSet`: `u ∉ ac0RestrSet q r₀ rs` iff all prefix bits in
block `u` of `r₀` and of every `rs a` equal `true`. -/
theorem notMem_ac0RestrSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (r₀ : ι × Fin 7 → Bool) {m : ℕ} (rs : Fin m → (ι × Fin (q + 1) → Bool)) (u : ι) :
    u ∉ ac0RestrSet q r₀ rs ↔
      (∀ j : Fin 6, r₀ (u, j.castSucc) = true) ∧
        ∀ a : Fin m, ∀ j : Fin q, rs a (u, j.castSucc) = true := by
  simp [ac0RestrSet, liftRestriction_eq_none_iff]

/-- The distribution on `Finset ι` of `ac0RestrSet q r₀ rs` under independent draws `r₀ ~ E₀` and
`rs ~ iidPMF E₁ m`. -/
noncomputable def ac0RestrDist {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (E₀ : PMF (ι × Fin 7 → Bool)) (E₁ : PMF (ι × Fin (q + 1) → Bool)) (m : ℕ) :
    PMF (Finset ι) :=
  E₀.bind fun r₀ => (iidPMF E₁ m).map fun rs => ac0RestrSet q r₀ rs

/-- Every set in `(ac0RestrDist q E₀ E₁ m).support` is `ac0RestrSet q r₀ rs` for `r₀ ∈ E₀.support`
and `rs a ∈ E₁.support`. -/
theorem mem_support_ac0RestrDist {ι : Type*} [Fintype ι] [DecidableEq ι] {q m : ℕ}
    {E₀ : PMF (ι × Fin 7 → Bool)} {E₁ : PMF (ι × Fin (q + 1) → Bool)} {W : Finset ι}
    (hW : W ∈ (ac0RestrDist q E₀ E₁ m).support) :
    ∃ (r₀ : ι × Fin 7 → Bool) (rs : Fin m → (ι × Fin (q + 1) → Bool)),
      r₀ ∈ E₀.support ∧ (∀ a : Fin m, rs a ∈ E₁.support) ∧ ac0RestrSet q r₀ rs = W := by
  rw [ac0RestrDist, PMF.mem_support_bind_iff] at hW
  rcases hW with ⟨r₀, hr₀, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨rs, hrs, rfl⟩
  exact ⟨r₀, rs, hr₀, mem_support_iidPMF hrs, rfl⟩

private theorem sum_pmf_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (F : β → ℝ) :
    (∑ b : β, ((μ.map g) b).toReal * F b) = ∑ a : α, (μ a).toReal * F (g a) := by
  classical
  have hmap (b : β) : ((μ.map g) b).toReal = ∑ a with g a = b, (μ a).toReal := by
    have hf : (μ.map g) b = ∑ a with g a = b, μ a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by by_cases h : b = g a <;> simp [h, eq_comm]
    rw [hf, ENNReal.toReal_sum fun a _ => PMF.apply_ne_top μ a]
  simp_rw [hmap, Finset.sum_mul]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset β))
    (g := g) (fun _ _ => mem_univ _) (fun a => (μ a).toReal * F (g a))
  exact Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
    rw [(mem_filter.1 ha).2]) hfib

/-- Under `6`-wise independent `E₀` and `q`-wise independent `E₁`, every coordinate `u : ι` belongs
to `W ~ ac0RestrDist q E₀ E₁ m` with exact probability `1 - (1 / 64) * ((1 / 2) ^ q) ^ m`. -/
theorem prob_mem_ac0RestrDist {ι : Type*} [Fintype ι] [DecidableEq ι] {q k₀ k₁ : ℕ}
    (hk₀ : 6 ≤ k₀) (hk₁ : q ≤ k₁)
    {E₀ : PMF (ι × Fin 7 → Bool)} (hE₀ : IsKWiseIndependent k₀ E₀)
    {E₁ : PMF (ι × Fin (q + 1) → Bool)} (hE₁ : IsKWiseIndependent k₁ E₁)
    (m : ℕ) (u : ι) :
    ∑ W : Finset ι, ((ac0RestrDist q E₀ E₁ m) W).toReal * (if u ∈ W then 1 else 0) =
      1 - (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ q) ^ m := by
  have hind_iid : ∀ r : ℕ,
      ∑ rs : Fin r → (ι × Fin (q + 1) → Bool), ((iidPMF E₁ r) rs).toReal *
        (if ∀ a : Fin r, u ∈ (liftRestriction q (rs a)).free then (1 : ℝ) else 0) =
        ((1 / 2 : ℝ) ^ q) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [iidPMF_zero, Finset.sum_eq_single Fin.elim0]
      · rw [PMF.pure_apply_self]; simp
      · intro rs _ hne; exact absurd (Subsingleton.elim rs Fin.elim0) hne
      · intro h; exact absurd (mem_univ Fin.elim0) h
    | succ r ih =>
      rw [iidPMF_succ]
      simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hstep (hd : ι × Fin (q + 1) → Bool) :
          ∑ x, (((iidPMF E₁ r).map fun as =>
              Fin.cons (α := fun _ => ι × Fin (q + 1) → Bool) hd as) x).toReal *
              (if ∀ a : Fin (r + 1), u ∈ (liftRestriction q (x a)).free then (1 : ℝ) else 0) =
            (if u ∈ (liftRestriction q hd).free then (1 : ℝ) else 0) *
              ((1 / 2 : ℝ) ^ q) ^ r := by
        rw [sum_pmf_map (iidPMF E₁ r)
          (fun as => Fin.cons (α := fun _ => ι × Fin (q + 1) → Bool) hd as)
          (fun x => if ∀ a : Fin (r + 1), u ∈ (liftRestriction q (x a)).free then (1 : ℝ) else 0)]
        have hsplit (tl : Fin r → (ι × Fin (q + 1) → Bool)) :
            (if ∀ a : Fin (r + 1), u ∈ (liftRestriction q
                (Fin.cons (α := fun _ => ι × Fin (q + 1) → Bool) hd tl a)).free
              then (1 : ℝ) else 0) =
              (if u ∈ (liftRestriction q hd).free then (1 : ℝ) else 0) *
                (if ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free then (1 : ℝ) else 0) := by
          simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
          by_cases h0 : u ∈ (liftRestriction q hd).free <;>
            by_cases h2 : ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free
          · rw [ite_eq_left ⟨h0, h2⟩, ite_eq_left h0, ite_eq_left h2]; ring
          · have hn : ¬ (u ∈ (liftRestriction q hd).free ∧
              ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free) := fun h => h2 h.2
            rw [ite_eq_right hn, ite_eq_right h2]; ring
          · have hn : ¬ (u ∈ (liftRestriction q hd).free ∧
              ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free) := fun h => h0 h.1
            rw [ite_eq_right hn, ite_eq_right h0]; ring
          · have hn : ¬ (u ∈ (liftRestriction q hd).free ∧
              ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free) := fun h => h0 h.1
            rw [ite_eq_right hn, ite_eq_right h0]; ring
        simp_rw [hsplit]
        have hcomm : (∑ tl, ((iidPMF E₁ r) tl).toReal *
            ((if u ∈ (liftRestriction q hd).free then (1 : ℝ) else 0) *
              (if ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free then (1 : ℝ) else 0))) =
            (if u ∈ (liftRestriction q hd).free then (1 : ℝ) else 0) *
              ∑ tl, ((iidPMF E₁ r) tl).toReal *
                (if ∀ a : Fin r, u ∈ (liftRestriction q (tl a)).free then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun tl _ => by ring
        rw [hcomm, ih]
      simp_rw [mul_assoc, ← Finset.mul_sum, hstep, ← mul_assoc, ← Finset.sum_mul]
      rw [prob_mem_free_liftRestriction hk₁ hE₁ u, pow_succ']
  have hexpand : ∑ W : Finset ι, ((ac0RestrDist q E₀ E₁ m) W).toReal * (if u ∈ W then 1 else 0) =
      ∑ r₀, (E₀ r₀).toReal * ∑ rs, ((iidPMF E₁ m) rs).toReal *
        (if u ∈ ac0RestrSet q r₀ rs then (1 : ℝ) else 0) := by
    unfold ac0RestrDist
    simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact sum_pmf_map (iidPMF E₁ m) (fun rs => ac0RestrSet q r₀ rs)
      (fun W => if u ∈ W then (1 : ℝ) else 0)
  have hcompl (r₀ : ι × Fin 7 → Bool) (rs : Fin m → (ι × Fin (q + 1) → Bool)) :
      (if u ∈ ac0RestrSet q r₀ rs then (1 : ℝ) else 0) =
        1 - (if u ∈ (liftRestriction 6 r₀).free then (1 : ℝ) else 0) *
          (if ∀ a : Fin m, u ∈ (liftRestriction q (rs a)).free then (1 : ℝ) else 0) := by
    have hiff : u ∉ ac0RestrSet q r₀ rs ↔
        u ∈ (liftRestriction 6 r₀).free ∧ ∀ a : Fin m, u ∈ (liftRestriction q (rs a)).free := by
      simp [ac0RestrSet]
    by_cases hmem : u ∈ ac0RestrSet q r₀ rs
    · rw [ite_eq_left hmem]
      by_cases h0 : u ∈ (liftRestriction 6 r₀).free
      · have h1 : ¬ ∀ a : Fin m, u ∈ (liftRestriction q (rs a)).free :=
          fun h1 => hiff.2 ⟨h0, h1⟩ hmem
        rw [ite_eq_left h0, ite_eq_right h1]; ring
      · rw [ite_eq_right h0]; ring
    · obtain ⟨h0, h1⟩ := hiff.1 hmem
      rw [ite_eq_right hmem, ite_eq_left h0, ite_eq_left h1]; ring
  rw [hexpand]
  have hr₀_prob := prob_mem_free_liftRestriction hk₀ hE₀ u
  have h64 : ((1 / 2 : ℝ) ^ (6 : ℕ)) = 1 / 64 := by norm_num
  rw [h64] at hr₀_prob
  have hfactor : ∑ r₀, (E₀ r₀).toReal * ∑ rs, ((iidPMF E₁ m) rs).toReal *
      (1 - (if u ∈ (liftRestriction 6 r₀).free then (1 : ℝ) else 0) *
        (if ∀ a : Fin m, u ∈ (liftRestriction q (rs a)).free then (1 : ℝ) else 0)) =
      1 - (∑ r₀, (E₀ r₀).toReal * (if u ∈ (liftRestriction 6 r₀).free then (1 : ℝ) else 0)) *
        (∑ rs, ((iidPMF E₁ m) rs).toReal *
          (if ∀ a : Fin m, u ∈ (liftRestriction q (rs a)).free then (1 : ℝ) else 0)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal,
      mul_sub, mul_one, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun rs _ => by ring
  simp_rw [hcompl]
  rw [hfactor, hr₀_prob, hind_iid m]

/-- **Depth-Preserving Circuit for `u ↦ decide (u ∈ ac0RestrSet q r₀ rs)`**:
If `1 ≤ d_E` and every prefix-bit slice `u ↦ r₀ (u, j.castSucc)` and `u ↦ rs a (u, j.castSucc)` on
`BitString n` satisfies `HasTopAnd n d_E s_E`, then `u ↦ decide (u ∈ ac0RestrSet q r₀ rs)` belongs
to `ac0SizeFunctions n d_E ((6 + m * q) * s_E + 2)` (no increase in AND/OR depth). -/
theorem exists_ac0RestrSet_circuit {n q m d_E s_E : ℕ} (hd : 1 ≤ d_E)
    (r₀ : BitString n × Fin 7 → Bool)
    (rs : Fin m → (BitString n × Fin (q + 1) → Bool))
    (hr₀ : ∀ j : Fin 6, HasTopAnd n d_E s_E (fun u => r₀ (u, j.castSucc)))
    (hrs : ∀ (a : Fin m) (j : Fin q), HasTopAnd n d_E s_E (fun u => rs a (u, j.castSucc))) :
    (fun u : BitString n => decide (u ∈ ac0RestrSet q r₀ rs)) ∈
      ac0SizeFunctions n d_E ((6 + m * q) * s_E + 2) := by
  let e_prod : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let fs : Fin (6 + m * q) → BooleanFunction n :=
    Fin.addCases (fun j u => r₀ (u, j.castSucc))
      (fun k u => rs (e_prod k).1 (u, (e_prod k).2.castSucc))
  have hfs : ∀ idx : Fin (6 + m * q), HasTopAnd n d_E s_E (fs idx) := fun idx =>
    Fin.addCases (fun j => by simpa [fs] using hr₀ j)
      (fun k => by simpa [fs] using hrs (e_prod k).1 (e_prod k).2) idx
  have hmerge := exists_and_merge_circuit hd fs hfs
  obtain ⟨C_free, hcomp_free, hd_free, hs_free⟩ :=
    mem_ac0SizeFunctions_iff.1 (HasTopAnd.mem_ac0SizeFunctions hd hmerge)
  let gNot : Circuit Unbounded.signature 1 1 :=
    Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not (fun _ => 0)
  rw [mem_ac0SizeFunctions_iff]
  refine ⟨gNot.comp C_free, ?_, ?_, ?_⟩
  · intro u
    funext o
    rw [Subsingleton.elim o 0, Bool.eq_iff_iff]
    simp only [gNot, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_not,
      congrFun (hcomp_free u) 0, single, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_iff]
    rw [← not_iff_not, not_not, notMem_ac0RestrSet_iff]
    constructor
    · intro hall
      refine ⟨fun j => by simpa [fs] using hall (Fin.castAdd (m * q) j), fun a j => ?_⟩
      have h1 := hall (Fin.natAdd 6 (finProdFinEquiv (a, j)))
      dsimp only [fs, e_prod] at h1
      rw [Fin.addCases_right, Equiv.symm_apply_apply] at h1
      exact h1
    · rintro ⟨h0, h1⟩ idx
      exact Fin.addCases (fun j => by simpa [fs] using h0 j)
        (fun k => by simpa [fs] using h1 (e_prod k).1 (e_prod k).2) idx
  · calc (gNot.comp C_free).depthWith Unbounded.andOrCost
        ≤ gNot.depthWith Unbounded.andOrCost + C_free.depthWith Unbounded.andOrCost :=
          Circuit.depthWith_comp_le _ _ _
      _ ≤ 0 + d_E := Nat.add_le_add (by simp [gNot]) hd_free
      _ = d_E := Nat.zero_add d_E
  · simp only [gNot, Circuit.size_comp, Circuit.size_oneGate]
    omega

/-! ### Uniform value-resampling equivalence and multi-round `AC⁰` collapse -/

private theorem piecewise_piecewise_union {ι : Type*} [DecidableEq ι]
    (W₁ W₂ : Finset ι) (y₁ y₂ x : ι → Bool) :
    W₁.piecewise y₁ (W₂.piecewise y₂ x) = (W₁ ∪ W₂).piecewise (W₁.piecewise y₁ y₂) x := by
  funext u
  by_cases h₁ : u ∈ W₁
  · simp [h₁]
  · by_cases h₂ : u ∈ W₂ <;> simp [h₁, h₂]

private theorem expect_piecewise_unif {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₀ : Finset ι) (F : (ι → Bool) → ℝ) :
    (∑ y₀ : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y₀).toReal *
      ∑ y₁ : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y₁).toReal *
        F (W₀.piecewise y₀ y₁)) =
      ∑ y : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) y).toReal * F y := by
  let e : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
    { toFun := fun ⟨y₀, y₁⟩ => (W₀.piecewise y₀ y₁, W₀.piecewise y₁ y₀)
      invFun := fun ⟨z₀, z₁⟩ => (W₀.piecewise z₀ z₁, W₀.piecewise z₁ z₀)
      left_inv := fun ⟨y₀, y₁⟩ => by ext u <;> (by_cases hu : u ∈ W₀ <;> simp [hu])
      right_inv := fun ⟨z₀, z₁⟩ => by ext u <;> (by_cases hu : u ∈ W₀ <;> simp [hu]) }
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  have hsum : (∑ y₀ : ι → Bool, ∑ y₁ : ι → Bool, F (W₀.piecewise y₀ y₁)) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ z₀ : ι → Bool, F z₀ := by
    rw [← Fintype.sum_prod_type (f := fun p : (ι → Bool) × (ι → Bool) => F (W₀.piecewise p.1 p.2))]
    have hfn_eq : (fun p : (ι → Bool) × (ι → Bool) => F (W₀.piecewise p.1 p.2)) =
        fun p => F (e p).1 := funext fun ⟨_, _⟩ => rfl
    rw [hfn_eq, e.sum_comp (fun p : (ι → Bool) × (ι → Bool) => F p.1), Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  have hpos : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
  field_simp [hpos.ne']

private structure FlatGates (N : ℕ) where
  k : ℕ
  fn : Fin k → BitString N → Bool
  depth : Fin k → ℕ
  trivClause : Fin k → Clause (Fin N)
  children : Fin k → List (Fin k × Bool)
  depth_pos : ∀ j : Fin k, 1 ≤ depth j
  children_len : ∀ j : Fin k, (children j).length ≤ 2 * k
  children_depth : ∀ (j : Fin k) (cp : Fin k × Bool), cp ∈ children j → depth cp.1 < depth j
  eval_eq : ∀ (j : Fin k) (x : BitString N),
    fn j x = (Clause.eval x (trivClause j) || (children j).any fun cp => fn cp.1 x == cp.2)

private def evalFlatWire {N k : ℕ} (fn : Fin k → BitString N → Bool) (x : BitString N) :
    (Fin N ⊕ Fin k) × Bool → Bool
  | (.inl i, pol) => x i == pol
  | (.inr j, pol) => fn j x == pol

private def flatWireDepth {N k : ℕ} (depth : Fin k → ℕ) : (Fin N ⊕ Fin k) → ℕ
  | .inl _ => 0
  | .inr j => depth j

private noncomputable def appendFlatGate {N : ℕ} (G : FlatGates N) (d_new : ℕ)
    (hd_pos : 1 ≤ d_new) (raw : List ((Fin N ⊕ Fin G.k) × Bool)) (flip : Bool → Bool)
    (hraw_d : ∀ p ∈ raw, flatWireDepth G.depth p.1 + 1 ≤ d_new) : FlatGates N := by
  classical
  let tc : Clause (Fin N) := raw.filterMap fun
    | (.inl i, pol) => some (i, flip pol)
    | (.inr _, _) => none
  let ch_old : List (Fin G.k × Bool) := (raw.filterMap fun
    | (.inl _, _) => none
    | (.inr j, pol) => some (j, flip pol)).dedup
  have hch_len : ch_old.length ≤ 2 * (G.k + 1) := by
    have hnd_ch : ch_old.Nodup := List.nodup_dedup _
    have hn := List.Nodup.length_le_card hnd_ch
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hn
    omega
  exact
    { k := G.k + 1
      fn := Fin.snoc G.fn fun x => (Clause.eval x tc || ch_old.any fun cp => G.fn cp.1 x == cp.2)
      depth := Fin.snoc G.depth d_new
      trivClause := Fin.snoc G.trivClause tc
      children := Fin.snoc (fun j => (G.children j).map fun cp => (cp.1.castSucc, cp.2))
        (ch_old.map fun cp => (cp.1.castSucc, cp.2))
      depth_pos := Fin.lastCases (by simpa using hd_pos) fun i => by simpa using G.depth_pos i
      children_len := Fin.lastCases (by simpa using hch_len) fun j => by
        have := G.children_len j; simp; omega
      children_depth := Fin.lastCases
        (fun cp hcp => by
          rw [Fin.snoc_last] at hcp
          obtain ⟨cp₀, hcp₀, rfl⟩ := List.mem_map.1 hcp
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hm := List.mem_dedup.1 hcp₀
          simp only [List.mem_filterMap] at hm
          obtain ⟨⟨i | j, pol⟩, hitem, hget⟩ := hm
          · simp at hget
          · simp only [Option.some.injEq] at hget
            have hj_eq : j = cp₀.1 := congrArg Prod.fst hget
            subst hj_eq
            have hd_in := hraw_d (.inr cp₀.1, pol) hitem
            simp only [flatWireDepth] at hd_in
            omega)
        (fun j cp hcp => by
          rw [Fin.snoc_castSucc] at hcp
          obtain ⟨cp₀, hcp₀, rfl⟩ := List.mem_map.1 hcp
          simpa using G.children_depth j cp₀ hcp₀)
      eval_eq := Fin.lastCases
        (fun x => by simp [List.any_map, Function.comp_def])
        (fun j x => by simpa [List.any_map, Function.comp_def] using G.eval_eq j x) }

private theorem eval_appendFlatGate_last {N : ℕ} (G : FlatGates N) (d_new : ℕ)
    (hd_pos : 1 ≤ d_new) (raw : List ((Fin N ⊕ Fin G.k) × Bool)) (flip : Bool → Bool)
    (hraw_d : ∀ p ∈ raw, flatWireDepth G.depth p.1 + 1 ≤ d_new) (x : BitString N) :
    ((appendFlatGate G d_new hd_pos raw flip hraw_d).fn (Fin.last G.k) x = true) ↔
      ∃ p ∈ raw, evalFlatWire G.fn x (p.1, flip p.2) = true := by
  classical
  simp only [appendFlatGate, Fin.snoc_last, Bool.or_eq_true, Clause.eval_eq_true_iff,
    List.any_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨l, hl, hlx⟩ | ⟨cp, hcp, hcpx⟩)
    · simp only [List.mem_filterMap] at hl
      obtain ⟨⟨i | j, pol⟩, hmem, hget⟩ := hl
      · simp only [Option.some.injEq] at hget; subst hget
        exact ⟨(.inl i, pol), hmem, by simpa [evalFlatWire] using hlx⟩
      · simp at hget
    · rw [List.mem_dedup, List.mem_filterMap] at hcp
      obtain ⟨⟨i | j, pol⟩, hmem, hget⟩ := hcp
      · simp at hget
      · simp only [Option.some.injEq] at hget; subst hget
        exact ⟨(.inr j, pol), hmem, by simpa [evalFlatWire] using hcpx⟩
  · rintro ⟨⟨i | j, pol⟩, hmem, hev⟩
    · refine Or.inl ⟨(i, flip pol), ?_, by simpa [evalFlatWire] using hev⟩
      rw [List.mem_filterMap]
      exact ⟨(.inl i, pol), hmem, rfl⟩
    · refine Or.inr ⟨(j, flip pol), ?_, by simpa [evalFlatWire] using hev⟩
      rw [List.mem_dedup, List.mem_filterMap]
      exact ⟨(.inr j, pol), hmem, rfl⟩

private theorem exists_flatGates {N : ℕ} :
    ∀ {g : ℕ} (p : Program Unbounded.signature N g),
      ∃ (G : FlatGates N) (wmap : Wire N g → (Fin N ⊕ Fin G.k) × Bool),
        G.k = p.cost Unbounded.andOrCost ∧
        (∀ w : Wire N g, flatWireDepth G.depth (wmap w).1 ≤
          p.wireDepthsWith Unbounded.andOrCost w) ∧
        (∀ (x : BitString N) (w : Wire N g),
          evalFlatWire G.fn x (wmap w) = p.trace Unbounded.interpretation x w)
  | 0, .empty =>
    ⟨{ k := 0
       fn := Fin.elim0
       depth := Fin.elim0
       trivClause := Fin.elim0
       children := Fin.elim0
       depth_pos := fun j => j.elim0
       children_len := fun j => j.elim0
       children_depth := fun j => j.elim0
       eval_eq := fun j => j.elim0 },
     fun
       | .input i => ((.inl i), true)
       | .gate k => k.elim0,
     by simp [Program.cost_empty],
     fun
       | .input _ => by simp [flatWireDepth]
       | .gate k => k.elim0,
     fun x => fun
       | .input i => by simp [evalFlatWire]
       | .gate k => k.elim0⟩
  | g + 1, .gate q ⟨op, wires⟩ => by
    obtain ⟨G, wmap, hk, hdepth, heval⟩ := exists_flatGates q
    cases op with
    | not =>
      let wmap' : Wire N (g + 1) → (Fin N ⊕ Fin G.k) × Bool := fun
        | .input i => wmap (.input i)
        | .gate k => Fin.lastCases ((wmap (wires 0)).1, !(wmap (wires 0)).2)
            (fun j => wmap (.gate j)) k
      refine ⟨G, wmap', by simp [Program.cost_gate, hk], ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [wmap', Wire.Renaming.castSucc_apply] using hdepth (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [wmap', Fin.lastCases_last]
            have hd0 := hdepth (wires 0)
            have hsup : q.wireDepthsWith Unbounded.andOrCost (wires 0) ≤
                (q.gate ⟨.not, wires⟩).wireDepthsWith Unbounded.andOrCost (.gate (Fin.last g)) := by
              rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
              simpa using Line.wireDepth_add_le_depthWith Unbounded.andOrCost
                (⟨Unbounded.Op.not, wires⟩ : Line Unbounded.signature N g)
                (q.wireDepthsWith Unbounded.andOrCost) 0
            exact hd0.trans hsup
          · simpa [wmap', Wire.Renaming.castSucc_apply] using hdepth (.gate j)
      · intro x w
        cases w with
        | input i => simpa [wmap', Wire.Renaming.castSucc_apply] using heval x (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · rw [q.trace_gate_last ⟨.not, wires⟩ Unbounded.interpretation x]
            simp only [wmap', Fin.lastCases_last]
            have hx := heval x (wires 0)
            rcases hw : wmap (wires 0) with ⟨i | j, pol⟩
            · rw [hw, evalFlatWire] at hx
              simp only [evalFlatWire, Unbounded.interpretation_not, ← hx]
              cases x i <;> cases pol <;> rfl
            · rw [hw, evalFlatWire] at hx
              simp only [evalFlatWire, Unbounded.interpretation_not, ← hx]
              cases G.fn j x <;> cases pol <;> rfl
          · simpa [wmap', Wire.Renaming.castSucc_apply] using heval x (.gate j)
    | and m =>
      let raw := (List.finRange m).map fun a => wmap (wires a)
      let d_new : ℕ := (q.gate ⟨.and m, wires⟩).wireDepthsWith Unbounded.andOrCost
        (.gate (Fin.last g))
      have hd_pos : 1 ≤ d_new := by
        dsimp only [d_new]
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        exact Line.cost_le_depthWith Unbounded.andOrCost
          (⟨Unbounded.Op.and m, wires⟩ : Line Unbounded.signature N g)
          (q.wireDepthsWith Unbounded.andOrCost)
      have hraw_d : ∀ p ∈ raw, flatWireDepth G.depth p.1 + 1 ≤ d_new := by
        intro p hp
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
        have hda := hdepth (wires a)
        have hsup : q.wireDepthsWith Unbounded.andOrCost (wires a) + 1 ≤ d_new := by
          dsimp only [d_new]
          rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          exact Line.wireDepth_add_le_depthWith Unbounded.andOrCost
            (⟨Unbounded.Op.and m, wires⟩ : Line Unbounded.signature N g)
            (q.wireDepthsWith Unbounded.andOrCost) a
        omega
      let G' := appendFlatGate G d_new hd_pos raw Bool.not hraw_d
      let liftOld : (Fin N ⊕ Fin G.k) × Bool → (Fin N ⊕ Fin G'.k) × Bool :=
        fun p => (Sum.map id Fin.castSucc p.1, p.2)
      let wmap' : Wire N (g + 1) → (Fin N ⊕ Fin G'.k) × Bool := fun
        | .input i => liftOld (wmap (.input i))
        | .gate k => Fin.lastCases ((.inr (Fin.last G.k)), false)
            (fun j => liftOld (wmap (.gate j))) k
      have hpres_d (p : (Fin N ⊕ Fin G.k) × Bool) :
          flatWireDepth G'.depth (liftOld p).1 = flatWireDepth G.depth p.1 := by
        rcases p with ⟨i | j, _⟩ <;> simp [liftOld, flatWireDepth, G', appendFlatGate]
      have hpres_ev (x : BitString N) (p : (Fin N ⊕ Fin G.k) × Bool) :
          evalFlatWire G'.fn x (liftOld p) = evalFlatWire G.fn x p := by
        rcases p with ⟨i | j, _⟩ <;> simp [liftOld, evalFlatWire, G', appendFlatGate]
      refine ⟨G', wmap', by simp [G', appendFlatGate, Program.cost_gate, hk], ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [wmap', hpres_d, Wire.Renaming.castSucc_apply] using hdepth (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [wmap', Fin.lastCases_last]
            simp only [flatWireDepth, G', appendFlatGate, Fin.snoc_last]
            exact le_rfl
          · simpa [wmap', hpres_d, Wire.Renaming.castSucc_apply] using hdepth (.gate j)
      · intro x w
        cases w with
        | input i => simpa [wmap', hpres_ev, Wire.Renaming.castSucc_apply] using heval x (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · rw [q.trace_gate_last ⟨.and m, wires⟩ Unbounded.interpretation x, Bool.eq_iff_iff]
            simp only [wmap', Fin.lastCases_last, evalFlatWire, beq_false, Bool.not_eq_true',
              Unbounded.interpretation_and, decide_eq_true_iff]
            rw [← Bool.not_eq_true, not_iff_comm, not_forall,
              eval_appendFlatGate_last G d_new hd_pos raw Bool.not hraw_d x]
            simp only [raw, List.mem_map, List.mem_finRange, true_and]
            constructor
            · rintro ⟨a, hna⟩
              refine ⟨wmap (wires a), ⟨a, rfl⟩, ?_⟩
              have hx := heval x (wires a)
              rcases hw : wmap (wires a) with ⟨i | j, pol⟩ <;>
                (rw [hw] at hx; simp only [evalFlatWire] at hx ⊢;
                  cases pol <;> simp_all)
            · rintro ⟨_, ⟨a, rfl⟩, hev⟩
              refine ⟨a, ?_⟩
              have hx := heval x (wires a)
              rcases hw : wmap (wires a) with ⟨i | j, pol⟩ <;>
                (rw [hw] at hx hev; simp only [evalFlatWire] at hx hev;
                  cases pol <;> simp_all)
          · simpa [wmap', hpres_ev, Wire.Renaming.castSucc_apply] using heval x (.gate j)
    | or m =>
      let raw := (List.finRange m).map fun a => wmap (wires a)
      let d_new : ℕ := (q.gate ⟨.or m, wires⟩).wireDepthsWith Unbounded.andOrCost
        (.gate (Fin.last g))
      have hd_pos : 1 ≤ d_new := by
        dsimp only [d_new]
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
        exact Line.cost_le_depthWith Unbounded.andOrCost
          (⟨Unbounded.Op.or m, wires⟩ : Line Unbounded.signature N g)
          (q.wireDepthsWith Unbounded.andOrCost)
      have hraw_d : ∀ p ∈ raw, flatWireDepth G.depth p.1 + 1 ≤ d_new := by
        intro p hp
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
        have hda := hdepth (wires a)
        have hsup : q.wireDepthsWith Unbounded.andOrCost (wires a) + 1 ≤ d_new := by
          dsimp only [d_new]
          rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
          exact Line.wireDepth_add_le_depthWith Unbounded.andOrCost
            (⟨Unbounded.Op.or m, wires⟩ : Line Unbounded.signature N g)
            (q.wireDepthsWith Unbounded.andOrCost) a
        omega
      let G' := appendFlatGate G d_new hd_pos raw id hraw_d
      let liftOld : (Fin N ⊕ Fin G.k) × Bool → (Fin N ⊕ Fin G'.k) × Bool :=
        fun p => (Sum.map id Fin.castSucc p.1, p.2)
      let wmap' : Wire N (g + 1) → (Fin N ⊕ Fin G'.k) × Bool := fun
        | .input i => liftOld (wmap (.input i))
        | .gate k => Fin.lastCases ((.inr (Fin.last G.k)), true)
            (fun j => liftOld (wmap (.gate j))) k
      have hpres_d (p : (Fin N ⊕ Fin G.k) × Bool) :
          flatWireDepth G'.depth (liftOld p).1 = flatWireDepth G.depth p.1 := by
        rcases p with ⟨i | j, _⟩ <;> simp [liftOld, flatWireDepth, G', appendFlatGate]
      have hpres_ev (x : BitString N) (p : (Fin N ⊕ Fin G.k) × Bool) :
          evalFlatWire G'.fn x (liftOld p) = evalFlatWire G.fn x p := by
        rcases p with ⟨i | j, _⟩ <;> simp [liftOld, evalFlatWire, G', appendFlatGate]
      refine ⟨G', wmap', by simp [G', appendFlatGate, Program.cost_gate, hk], ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [wmap', hpres_d, Wire.Renaming.castSucc_apply] using hdepth (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [wmap', Fin.lastCases_last]
            simp only [flatWireDepth, G', appendFlatGate, Fin.snoc_last]
            exact le_rfl
          · simpa [wmap', hpres_d, Wire.Renaming.castSucc_apply] using hdepth (.gate j)
      · intro x w
        cases w with
        | input i => simpa [wmap', hpres_ev, Wire.Renaming.castSucc_apply] using heval x (.input i)
        | gate k =>
          refine Fin.lastCases ?_ (fun j => ?_) k
          · rw [q.trace_gate_last ⟨.or m, wires⟩ Unbounded.interpretation x, Bool.eq_iff_iff]
            simp only [wmap', Fin.lastCases_last, evalFlatWire, beq_true,
              Unbounded.interpretation_or, decide_eq_true_iff]
            rw [eval_appendFlatGate_last G d_new hd_pos raw id hraw_d x]
            simp only [raw, List.mem_map, List.mem_finRange, true_and, id_eq]
            exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => ⟨a, (heval x (wires a)).symm.trans h⟩,
              fun ⟨a, h⟩ => ⟨wmap (wires a), ⟨a, rfl⟩, (heval x (wires a)).trans h⟩⟩
          · simpa [wmap', hpres_ev, Wire.Renaming.castSucc_apply] using heval x (.gate j)

private def goodAtLevel {N : ℕ} (G : FlatGates N) (t m : ℕ) (W : Finset (Fin N))
    (y : BitString N) : Prop :=
  (∀ j : Fin G.k, DecisionTree.complexity (fun x => (G.trivClause j).eval (W.piecewise y x)) ≤ t) ∧
    ∀ j : Fin G.k, G.depth j ≤ m + 1 →
      DecisionTree.complexity (fun x => G.fn j (W.piecewise y x)) ≤ t

private theorem single_gate_step_prob_le {N q S t : ℕ} (hq : 1 ≤ q) (_hS : 1 ≤ S) (ht1 : 1 ≤ t)
    {ε₁ : ℝ} {E₁ : PMF (Fin N × Fin (q + 1) → Bool)}
    (hE₁ : ∀ ψ : CNF (Fin N × Fin (q + 1)),
      ψ.length ≤ ((2 * S + 1) * 2 ^ t) * 2 ^ (t * (q + 1)) →
        |acceptProb E₁ ψ.eval - unifAcceptProb ψ.eval| ≤ ε₁)
    (G : FlatGates N) (hGk : G.k ≤ S) {m : ℕ} {W₀ : Finset (Fin N)} {y₀ : BitString N}
    (hgood : goodAtLevel G t m W₀ y₀)
    (j : Fin G.k) (hj_d : G.depth j = m + 2) :
    (∑ r : Fin N × Fin (q + 1) → Bool, (E₁ r).toReal *
      ∑ y₁ : BitString N, ((Cslib.Probability.PMF.uniformOfFintype (BitString N)) y₁).toReal *
        if t < DecisionTree.complexity (fun x =>
          G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
        then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (2 * t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ t +
        ε₁ * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) +
          Real.logb 2 ((2 * S + 1) * 2 ^ t : ℕ))) := by
  have htc_dt : DecisionTree.complexity
      (fun x => !(G.trivClause j).eval (W₀.piecewise y₀ x)) ≤ t := by
    rw [DecisionTree.complexity_not]; exact hgood.1 j
  obtain ⟨C_tc, hC_tc_len, hC_tc_w, hC_tc_ev⟩ := exists_cnf_of_complexity_le htc_dt
  have hch_dt : ∀ idx : Fin (G.children j).length,
      DecisionTree.complexity (fun x =>
        !(G.fn ((G.children j)[idx.val]).1 (W₀.piecewise y₀ x) ==
          ((G.children j)[idx.val]).2)) ≤ t := by
    intro idx
    have hd_lt := G.children_depth j ((G.children j)[idx.val]) (List.getElem_mem idx.isLt)
    have hcomp := DecisionTree.complexity_comp_le
      (fun b : Bool => !(b == ((G.children j)[idx.val]).2))
      (fun x => G.fn ((G.children j)[idx.val]).1 (W₀.piecewise y₀ x))
    exact hcomp.trans (hgood.2 _ (by omega))
  choose C_ch hC_ch_len hC_ch_w hC_ch_ev using fun idx => exists_cnf_of_complexity_le (hch_dt idx)
  let C_all : CNF (Fin N) := C_tc ++ (List.finRange (G.children j).length).flatMap C_ch
  have hC_all_len : C_all.length ≤ (2 * S + 1) * 2 ^ t := by
    have hsum : ((List.finRange (G.children j).length).map fun idx => (C_ch idx).length).sum ≤
        (G.children j).length * 2 ^ t := by
      have := List.sum_le_length_nsmul
        ((List.finRange (G.children j).length).map fun idx => (C_ch idx).length) (2 ^ t)
        (fun x hx => by obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hx; exact hC_ch_len idx)
      simpa using this
    have hch_le : (G.children j).length ≤ 2 * S := (G.children_len j).trans (by omega)
    calc C_all.length = C_tc.length +
            ((List.finRange (G.children j).length).map fun idx => (C_ch idx).length).sum := by
          simp [C_all, List.length_flatMap]
      _ ≤ 2 ^ t + (G.children j).length * 2 ^ t := Nat.add_le_add hC_tc_len hsum
      _ ≤ 2 ^ t + (2 * S) * 2 ^ t := Nat.add_le_add_left (Nat.mul_le_mul_right _ hch_le) _
      _ = (2 * S + 1) * 2 ^ t := by ring
  have hC_all_w : ∀ c ∈ C_all, c.length ≤ t := by
    intro c hc
    simp only [C_all, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hc
    rcases hc with hc₀ | ⟨idx, hc₁⟩
    · exact hC_tc_w c hc₀
    · exact hC_ch_w idx c hc₁
  have hC_all_ev (z : BitString N) : CNF.eval z C_all = !G.fn j (W₀.piecewise y₀ z) := by
    dsimp only [C_all]
    rw [G.eval_eq j (W₀.piecewise y₀ z), Bool.not_or, CNF.eval_append, hC_tc_ev z]
    congr 1
    rw [Bool.eq_iff_iff, CNF.eval_flatMap_eq_true_iff]
    simp only [List.mem_finRange, true_implies, hC_ch_ev, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro hall cp hcp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcp
      simpa using hall ⟨idx, hidx⟩
    · intro hall idx
      have := hall ((G.children j)[idx.val]) (List.getElem_mem idx.isLt)
      simp [this]
  have hfool_res : ∀ ψ : CNF (Fin N × Fin (q + 1)),
      ψ.length ≤ ((2 * S + 1) * 2 ^ t) * 2 ^ (t * (q + 1)) →
        |acceptProb (resampleValueDist q E₁) ψ.eval - unifAcceptProb ψ.eval| ≤ ε₁ :=
    fun _ hψ => fools_cnf_resampleValueDist hE₁ hψ
  have hdsl := derandomized_switching_lemma (q := q) (M := (2 * S + 1) * 2 ^ t) (t := t) (s := t)
    hq (Nat.mul_pos (by omega) (Nat.one_le_pow t 2 (by omega))) ht1 hfool_res C_all hC_all_len
    hC_all_w
  have hexpand : acceptProb (resampleValueDist q E₁) (fun r =>
      decide (t < DecisionTree.complexity (fun x =>
        CNF.eval ((liftRestriction q r).fill x) C_all))) =
      ∑ r : Fin N × Fin (q + 1) → Bool, (E₁ r).toReal *
        ∑ y₁ : BitString N, ((Cslib.Probability.PMF.uniformOfFintype (BitString N)) y₁).toReal *
          if t < DecisionTree.complexity (fun x =>
            G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
          then (1 : ℝ) else 0 := by
    rw [acceptProb_resampleValueDist]
    refine Finset.sum_congr rfl fun r _ => congrArg ((E₁ r).toReal * ·)
      (Finset.sum_congr rfl fun y₁ _ => congrArg (_ * ·) ?_)
    have hcomp_eq : DecisionTree.complexity (fun x =>
        CNF.eval ((liftRestriction q (replaceValueBits q r y₁)).fill x) C_all) =
        DecisionTree.complexity (fun x =>
          G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x))) := by
      have hfn_eq : (fun x =>
          CNF.eval ((liftRestriction q (replaceValueBits q r y₁)).fill x) C_all) =
          fun x => !G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)) := by
        funext x
        rw [fill_liftRestriction_replaceValueBits, hC_all_ev]
      rw [hfn_eq, DecisionTree.complexity_not]
    simp [hcomp_eq, bitVal]
  rw [← hexpand]
  simpa [Nat.two_mul] using hdsl

/-- **Multi-Round `AC⁰` Pseudorandom Restriction Collapse**:
For any `f ∈ ac0Functions N d S` (`1 ≤ d`, `1 ≤ S`), width/depth parameter `1 ≤ t`, block size
`1 ≤ q`, initial distribution `E₀` fooling `(6 * t)`-clause CNFs within `ε₀`, and switching
distribution `E₁` fooling `((2 * S + 1) * 2 ^ t) * 2 ^ (t * (q + 1))`-clause CNFs within `ε₁`,
the probability over `W ~ ac0RestrDist q E₀ E₁ (d - 1)` and `y ~ Unif(BitString N)` that
`x ↦ f (W.piecewise y x)` has decision-tree complexity strictly greater than `t` is at most
`S * ((65 / 128) ^ t + ε₀) + S * (2 ^ (2 * t + 1) * (5 * t / 2 ^ q) ^ t +
  ε₁ * 2 ^ ((t + 1) * (2 * t + log₂ ((2 * S + 1) * 2 ^ t))))`. -/
theorem ac0_collapse_prob_le {N d S q t : ℕ} (_hd : 1 ≤ d) (hS : 1 ≤ S) (hq : 1 ≤ q)
    (ht1 : 1 ≤ t) {ε₀ ε₁ : ℝ}
    {E₀ : PMF (Fin N × Fin 7 → Bool)}
    (hE₀ : ∀ ψ : CNF (Fin N × Fin 7), ψ.length ≤ 6 * t →
      |acceptProb E₀ ψ.eval - unifAcceptProb ψ.eval| ≤ ε₀)
    {E₁ : PMF (Fin N × Fin (q + 1) → Bool)}
    (hE₁ : ∀ ψ : CNF (Fin N × Fin (q + 1)),
      ψ.length ≤ ((2 * S + 1) * 2 ^ t) * 2 ^ (t * (q + 1)) →
        |acceptProb E₁ ψ.eval - unifAcceptProb ψ.eval| ≤ ε₁)
    {f : BooleanFunction N} (hf : f ∈ ac0Functions N d S) :
    (∑ W : Finset (Fin N), ((ac0RestrDist q E₀ E₁ (d - 1)) W).toReal *
      ∑ y : BitString N, ((Cslib.Probability.PMF.uniformOfFintype (BitString N)) y).toReal *
        if t < DecisionTree.complexity (fun x => f (W.piecewise y x)) then (1 : ℝ) else 0) ≤
      (S : ℝ) * (((65 : ℝ) / 128) ^ t + ε₀) +
        (S : ℝ) * ((2 : ℝ) ^ (2 * t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ t +
          ε₁ * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) +
            Real.logb 2 ((2 * S + 1) * 2 ^ t : ℕ)))) := by
  classical
  obtain ⟨C, hcomp, hCd, hCS⟩ := mem_ac0Functions_iff.1 hf
  obtain ⟨G, wmap, hGk_eq, hGd, hGev⟩ := exists_flatGates C.program
  have hGk : G.k ≤ S := hGk_eq.trans_le hCS
  let U := Cslib.Probability.PMF.uniformOfFintype (BitString N)
  set δ₀ : ℝ := ((65 : ℝ) / 128) ^ t + ε₀
  set δ₁ : ℝ := (2 : ℝ) ^ (2 * t + 1) * (5 * (t : ℝ) / (2 : ℝ) ^ q) ^ t +
    ε₁ * (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + Real.logb 2 ((2 * S + 1) * 2 ^ t : ℕ)))
  have hδ₀_nn : 0 ≤ δ₀ := by
    have := (abs_nonneg _).trans (hE₀ [] (by simp)); positivity
  have hδ₁_nn : 0 ≤ δ₁ := by
    have := (abs_nonneg _).trans (hE₁ [] (by simp)); positivity
  have hround0 : (∑ r₀ : Fin N × Fin 7 → Bool, (E₀ r₀).toReal *
      ∑ y : BitString N, (U y).toReal *
        if goodAtLevel G t 0 ((liftRestriction 6 r₀).freeᶜ) y then (0 : ℝ) else 1) ≤
      (G.k : ℝ) * δ₀ := by
    have hfool0 : ∀ ψ : CNF (Fin N × Fin 7), ψ.length ≤ 6 * t →
        |acceptProb (resampleValueDist 6 E₀) ψ.eval - unifAcceptProb ψ.eval| ≤ ε₀ :=
      fun _ hψ => fools_cnf_resampleValueDist hE₀ hψ
    have hgate0 (j : Fin G.k) :
        (∑ r₀ : Fin N × Fin 7 → Bool, (E₀ r₀).toReal *
          ∑ y : BitString N, (U y).toReal *
            if t < DecisionTree.complexity (fun x =>
              (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
            then (1 : ℝ) else 0) ≤ δ₀ := by
      have hp := pruning_clause_complexity_gt (q := 6) ht1 hfool0 (G.trivClause j)
      have hexp : acceptProb (resampleValueDist 6 E₀) (fun r' => decide (t <
          DecisionTree.complexity (fun x =>
            (G.trivClause j).eval ((liftRestriction 6 r').fill x)))) =
          ∑ r₀ : Fin N × Fin 7 → Bool, (E₀ r₀).toReal *
            ∑ y : BitString N, (U y).toReal *
              if t < DecisionTree.complexity (fun x =>
                (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
              then (1 : ℝ) else 0 := by
        rw [acceptProb_resampleValueDist]
        exact Finset.sum_congr rfl fun r₀ _ => congrArg ((E₀ r₀).toReal * ·)
          (Finset.sum_congr rfl fun y _ => congrArg ((U y).toReal * ·)
            (by simp [fill_liftRestriction_replaceValueBits, bitVal]))
      rw [← hexp]
      have h65 : (((2 : ℝ) ^ (6 : ℕ) + 1) / (2 : ℝ) ^ (6 + 1)) = 65 / 128 := by norm_num
      rw [h65] at hp
      exact hp
    have hind0 (r₀ : Fin N × Fin 7 → Bool) (y : BitString N) :
        (if goodAtLevel G t 0 ((liftRestriction 6 r₀).freeᶜ) y then (0 : ℝ) else 1) ≤
          ∑ j : Fin G.k, if t < DecisionTree.complexity (fun x =>
            (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
          then (1 : ℝ) else 0 := by
      split_ifs with hg
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · have hex_bad : ∃ j : Fin G.k, t < DecisionTree.complexity (fun x =>
            (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x)) := by
          by_contra hall
          push Not at hall
          apply hg
          refine ⟨hall, fun j hj => ?_⟩
          have hd1 : G.depth j = 1 := le_antisymm hj (G.depth_pos j)
          have hch_nil : G.children j = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro cp hcp
            have hlt := G.children_depth j cp hcp
            have hp := G.depth_pos cp.1
            omega
          have hfn_tc : (fun x => G.fn j (((liftRestriction 6 r₀).freeᶜ).piecewise y x)) =
              fun x => (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x) := by
            funext x; simp [G.eval_eq j, hch_nil]
          rw [hfn_tc]; exact hall j
        obtain ⟨j₀, hj₀⟩ := hex_bad
        exact (by simp [hj₀] : (1 : ℝ) ≤ _) |>.trans
          (single_le_sum (f := fun j : Fin G.k => if t < DecisionTree.complexity (fun x =>
            (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
            then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ j₀))
    calc ∑ r₀, (E₀ r₀).toReal * ∑ y, (U y).toReal *
            (if goodAtLevel G t 0 ((liftRestriction 6 r₀).freeᶜ) y then (0 : ℝ) else 1)
        ≤ ∑ r₀, (E₀ r₀).toReal * ∑ y, (U y).toReal *
            ∑ j : Fin G.k, if t < DecisionTree.complexity (fun x =>
              (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
            then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hind0 r₀ y)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = ∑ j : Fin G.k, ∑ r₀, (E₀ r₀).toReal * ∑ y, (U y).toReal *
            (if t < DecisionTree.complexity (fun x =>
              (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
            then (1 : ℝ) else 0) := by
          have hsw (r₀ : Fin N × Fin 7 → Bool) :
              (E₀ r₀).toReal * ∑ y, (U y).toReal * ∑ j : Fin G.k,
                  (if t < DecisionTree.complexity (fun x =>
                    (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
                  then (1 : ℝ) else 0) =
                ∑ j : Fin G.k, (E₀ r₀).toReal * ∑ y, (U y).toReal *
                  (if t < DecisionTree.complexity (fun x =>
                    (G.trivClause j).eval (((liftRestriction 6 r₀).freeᶜ).piecewise y x))
                  then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
          simp_rw [hsw]
          exact Finset.sum_comm
      _ ≤ ∑ _j : Fin G.k, δ₀ := Finset.sum_le_sum fun j _ => hgate0 j
      _ = (G.k : ℝ) * δ₀ := by simp
  have hrounds : ∀ m : ℕ,
      (∑ r₀, (E₀ r₀).toReal * ∑ rs : Fin m → _, ((iidPMF E₁ m) rs).toReal *
        ∑ y, (U y).toReal *
          if goodAtLevel G t m (ac0RestrSet q r₀ rs) y then (0 : ℝ) else 1) ≤
        (G.k : ℝ) * δ₀ + ((univ.filter fun j : Fin G.k =>
          2 ≤ G.depth j ∧ G.depth j ≤ m + 1).card : ℝ) * δ₁ := by
    intro m
    induction m with
    | zero =>
      have hset0 (r₀ : Fin N × Fin 7 → Bool) (rs : Fin 0 → _) :
          ac0RestrSet q r₀ rs = (liftRestriction 6 r₀).freeᶜ := by
        ext u; simp [ac0RestrSet]
      have hfil0 : (univ.filter fun j : Fin G.k => 2 ≤ G.depth j ∧ G.depth j ≤ 1) = ∅ := by
        ext j; simp; omega
      simp_rw [hset0, iidPMF_zero, hfil0, card_empty, Nat.cast_zero, zero_mul, add_zero]
      have hpure_sum (r₀ : Fin N × Fin 7 → Bool) :
          (∑ rs : Fin 0 → (Fin N × Fin (q + 1) → Bool),
            (PMF.pure (Fin.elim0 : Fin 0 → (Fin N × Fin (q + 1) → Bool)) rs).toReal *
            ∑ y, (U y).toReal *
              if goodAtLevel G t 0 ((liftRestriction 6 r₀).freeᶜ) y then (0 : ℝ) else 1) =
            ∑ y, (U y).toReal *
              if goodAtLevel G t 0 ((liftRestriction 6 r₀).freeᶜ) y then (0 : ℝ) else 1 := by
        rw [Finset.sum_eq_single Fin.elim0]
        · rw [PMF.pure_apply_self]; simp
        · intro rs _ hne; exact absurd (Subsingleton.elim rs Fin.elim0) hne
        · intro h; exact absurd (mem_univ Fin.elim0) h
      simp_rw [hpure_sum]
      exact hround0
    | succ m ih =>
      let L_cur := univ.filter fun j : Fin G.k => G.depth j = m + 2
      have hcard_split : (univ.filter fun j : Fin G.k =>
          2 ≤ G.depth j ∧ G.depth j ≤ m + 2).card =
          (univ.filter fun j : Fin G.k => 2 ≤ G.depth j ∧ G.depth j ≤ m + 1).card + L_cur.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext j; simp only [L_cur, mem_union, mem_filter, mem_univ, true_and]; omega
        · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hone_step (W₀ : Finset (Fin N)) (y₀ : BitString N) :
          (∑ r : Fin N × Fin (q + 1) → Bool, (E₁ r).toReal *
            ∑ y₁, (U y₁).toReal *
              if goodAtLevel G t (m + 1) (W₀ ∪ (liftRestriction q r).freeᶜ)
                (W₀.piecewise y₀ y₁) then (0 : ℝ) else 1) ≤
            (if goodAtLevel G t m W₀ y₀ then (0 : ℝ) else 1) + (L_cur.card : ℝ) * δ₁ := by
        by_cases hg : goodAtLevel G t m W₀ y₀
        · rw [ite_eq_left hg, zero_add]
          have hind_step (r : Fin N × Fin (q + 1) → Bool) (y₁ : BitString N) :
              (if goodAtLevel G t (m + 1) (W₀ ∪ (liftRestriction q r).freeᶜ)
                (W₀.piecewise y₀ y₁) then (0 : ℝ) else 1) ≤
                ∑ j ∈ L_cur, if t < DecisionTree.complexity (fun x =>
                  G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                then (1 : ℝ) else 0 := by
            split_ifs with hg'
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · have hex_j : ∃ j ∈ L_cur, t < DecisionTree.complexity (fun x =>
                  G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x))) := by
                by_contra hall
                push Not at hall
                apply hg'
                have hmono_dt (h : BitString N → Bool)
                    (hh : DecisionTree.complexity (fun x => h (W₀.piecewise y₀ x)) ≤ t) :
                    DecisionTree.complexity (fun x =>
                      h ((W₀ ∪ (liftRestriction q r).freeᶜ).piecewise
                        (W₀.piecewise y₀ y₁) x)) ≤ t := by
                  let ρ₁ : PartialAssignment (Fin N) := fun u =>
                    if u ∈ (liftRestriction q r).freeᶜ then some (y₁ u) else none
                  have hfill_eq : (fun x => h ((W₀ ∪ (liftRestriction q r).freeᶜ).piecewise
                      (W₀.piecewise y₀ y₁) x)) =
                      (fun z => h (W₀.piecewise y₀ z)) ∘ ρ₁.fill := by
                    funext x
                    simp only [Function.comp_apply, ← piecewise_piecewise_union]
                    congr 2
                    funext u
                    cases hlr : liftRestriction q r u <;>
                      simp [ρ₁, PartialAssignment.fill, hlr]
                  rw [hfill_eq]
                  exact (DecisionTree.complexity_comp_fill_le ρ₁ _).trans hh
                refine ⟨fun j => hmono_dt (fun z => (G.trivClause j).eval z) (hg.1 j),
                  fun j hj => ?_⟩
                by_cases hle : G.depth j ≤ m + 1
                · exact hmono_dt _ (hg.2 j hle)
                · have heq : G.depth j = m + 2 := by omega
                  have hrew : (fun x => G.fn j ((W₀ ∪ (liftRestriction q r).freeᶜ).piecewise
                      (W₀.piecewise y₀ y₁) x)) =
                      fun x => G.fn j (W₀.piecewise y₀
                        (((liftRestriction q r).freeᶜ).piecewise y₁ x)) := by
                    funext x; rw [piecewise_piecewise_union]
                  rw [hrew]
                  exact hall j (mem_filter.2 ⟨mem_univ j, heq⟩)
              obtain ⟨j₀, hj₀L, hj₀⟩ := hex_j
              exact (by simp [hj₀] : (1 : ℝ) ≤ _) |>.trans
                (single_le_sum (f := fun j : Fin G.k => if t < DecisionTree.complexity (fun x =>
                  G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                  then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hj₀L)
          calc ∑ r, (E₁ r).toReal * ∑ y₁, (U y₁).toReal *
                  (if goodAtLevel G t (m + 1) (W₀ ∪ (liftRestriction q r).freeᶜ)
                    (W₀.piecewise y₀ y₁) then (0 : ℝ) else 1)
              ≤ ∑ r, (E₁ r).toReal * ∑ y₁, (U y₁).toReal *
                  ∑ j ∈ L_cur, if t < DecisionTree.complexity (fun x =>
                    G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                  then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_left (hind_step r y₁)
                    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
            _ = ∑ j ∈ L_cur, ∑ r, (E₁ r).toReal * ∑ y₁, (U y₁).toReal *
                  (if t < DecisionTree.complexity (fun x =>
                    G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                  then (1 : ℝ) else 0) := by
                have hsw (r : Fin N × Fin (q + 1) → Bool) :
                    (E₁ r).toReal * ∑ y₁, (U y₁).toReal * ∑ j ∈ L_cur,
                        (if t < DecisionTree.complexity (fun x =>
                          G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                        then (1 : ℝ) else 0) =
                      ∑ j ∈ L_cur, (E₁ r).toReal * ∑ y₁, (U y₁).toReal *
                        (if t < DecisionTree.complexity (fun x =>
                          G.fn j (W₀.piecewise y₀ (((liftRestriction q r).freeᶜ).piecewise y₁ x)))
                        then (1 : ℝ) else 0) := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
                simp_rw [hsw]
                exact Finset.sum_comm
            _ ≤ ∑ _j ∈ L_cur, δ₁ := Finset.sum_le_sum fun j hj =>
                single_gate_step_prob_le hq hS ht1 hE₁ G hGk hg j (mem_filter.1 hj).2
            _ = (L_cur.card : ℝ) * δ₁ := by simp
        · rw [ite_eq_right hg]
          have hle1 : (∑ r, (E₁ r).toReal * ∑ y₁, (U y₁).toReal *
              if goodAtLevel G t (m + 1) (W₀ ∪ (liftRestriction q r).freeᶜ)
                (W₀.piecewise y₀ y₁) then (0 : ℝ) else 1) ≤ 1 := by
            calc _ ≤ ∑ r, (E₁ r).toReal * ∑ y₁, (U y₁).toReal * 1 :=
                  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_left
                      (by split_ifs <;> norm_num) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
              _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
          have hnn : 0 ≤ (L_cur.card : ℝ) * δ₁ := by positivity
          linarith
      have hiid_unfold (r₀ : Fin N × Fin 7 → Bool) :
          (∑ rs : Fin (m + 1) → _, ((iidPMF E₁ (m + 1)) rs).toReal *
            ∑ y, (U y).toReal *
              if goodAtLevel G t (m + 1) (ac0RestrSet q r₀ rs) y then (0 : ℝ) else 1) =
            ∑ rs_tl : Fin m → _, ((iidPMF E₁ m) rs_tl).toReal *
              ∑ y₀, (U y₀).toReal * ∑ r_hd, (E₁ r_hd).toReal * ∑ y₁, (U y₁).toReal *
                if goodAtLevel G t (m + 1)
                  ((ac0RestrSet q r₀ rs_tl) ∪ (liftRestriction q r_hd).freeᶜ)
                  ((ac0RestrSet q r₀ rs_tl).piecewise y₀ y₁) then (0 : ℝ) else 1 := by
        rw [iidPMF_succ]
        simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hmap_hd (r_hd : Fin N × Fin (q + 1) → Bool) :
            (∑ rs, (E₁ r_hd).toReal *
              (((iidPMF E₁ m).map fun as => Fin.cons r_hd as) rs).toReal *
              ∑ y, (U y).toReal *
                if goodAtLevel G t (m + 1) (ac0RestrSet q r₀ rs) y then (0 : ℝ) else 1) =
            (E₁ r_hd).toReal * ∑ rs_tl, ((iidPMF E₁ m) rs_tl).toReal *
              ∑ y₀, (U y₀).toReal * ∑ y₁, (U y₁).toReal *
                if goodAtLevel G t (m + 1)
                  ((ac0RestrSet q r₀ rs_tl) ∪ (liftRestriction q r_hd).freeᶜ)
                  ((ac0RestrSet q r₀ rs_tl).piecewise y₀ y₁) then (0 : ℝ) else 1 := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          rw [sum_pmf_map (iidPMF E₁ m)
            (fun as => Fin.cons (α := fun _ => Fin N × Fin (q + 1) → Bool) r_hd as)
            (fun rs => ∑ y, (U y).toReal *
              if goodAtLevel G t (m + 1) (ac0RestrSet q r₀ rs) y then (0 : ℝ) else 1)]
          refine Finset.sum_congr rfl fun rs_tl _ => congrArg (((iidPMF E₁ m) rs_tl).toReal * ·) ?_
          have hset_eq : ac0RestrSet q r₀
              (Fin.cons (α := fun _ => Fin N × Fin (q + 1) → Bool) r_hd rs_tl) =
              (ac0RestrSet q r₀ rs_tl) ∪ (liftRestriction q r_hd).freeᶜ := by
            ext u
            simp only [ac0RestrSet, mem_union, mem_biUnion, mem_univ, true_and,
              Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
            tauto
          rw [hset_eq, ← expect_piecewise_unif (ac0RestrSet q r₀ rs_tl)]
        simp_rw [hmap_hd]
        have hcomm3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
            (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) (F : α → β → γ → ℝ) :
            (∑ x, a x * ∑ y, b y * ∑ z, c z * F x y z) =
              ∑ y, b y * ∑ z, c z * ∑ x, a x * F x y z := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
        exact hcomm3 (fun r_hd : Fin N × Fin (q + 1) → Bool => (E₁ r_hd).toReal)
          (fun rs_tl : Fin m → (Fin N × Fin (q + 1) → Bool) => ((iidPMF E₁ m) rs_tl).toReal)
          (fun y₀ : BitString N => (U y₀).toReal)
          (fun (r_hd : Fin N × Fin (q + 1) → Bool)
            (rs_tl : Fin m → (Fin N × Fin (q + 1) → Bool)) (y₀ : BitString N) =>
            ∑ y₁, (U y₁).toReal *
              if goodAtLevel G t (m + 1)
                ((ac0RestrSet q r₀ rs_tl) ∪ (liftRestriction q r_hd).freeᶜ)
                ((ac0RestrSet q r₀ rs_tl).piecewise y₀ y₁) then (0 : ℝ) else 1)
      simp_rw [hiid_unfold]
      calc ∑ r₀, (E₀ r₀).toReal * ∑ rs_tl, ((iidPMF E₁ m) rs_tl).toReal *
              ∑ y₀, (U y₀).toReal * ∑ r_hd, (E₁ r_hd).toReal * ∑ y₁, (U y₁).toReal *
                (if goodAtLevel G t (m + 1)
                  ((ac0RestrSet q r₀ rs_tl) ∪ (liftRestriction q r_hd).freeᶜ)
                  ((ac0RestrSet q r₀ rs_tl).piecewise y₀ y₁) then (0 : ℝ) else 1)
          ≤ ∑ r₀, (E₀ r₀).toReal * ∑ rs_tl, ((iidPMF E₁ m) rs_tl).toReal *
              ∑ y₀, (U y₀).toReal *
                ((if goodAtLevel G t m (ac0RestrSet q r₀ rs_tl) y₀ then (0 : ℝ) else 1) +
                  (L_cur.card : ℝ) * δ₁) :=
            Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun rs_tl _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun y₀ _ => mul_le_mul_of_nonneg_left
                  (hone_step _ _) ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        _ = (∑ r₀, (E₀ r₀).toReal * ∑ rs_tl, ((iidPMF E₁ m) rs_tl).toReal *
              ∑ y₀, (U y₀).toReal *
                (if goodAtLevel G t m (ac0RestrSet q r₀ rs_tl) y₀ then (0 : ℝ) else 1)) +
              (L_cur.card : ℝ) * δ₁ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal, one_mul, mul_add, Finset.sum_add_distrib,
              ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul,
              mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ (G.k : ℝ) * δ₀ + ((univ.filter fun j : Fin G.k =>
              2 ≤ G.depth j ∧ G.depth j ≤ m + 2).card : ℝ) * δ₁ := by
            rw [hcard_split, Nat.cast_add, add_mul]
            linarith [ih]
  have hout_good (W : Finset (Fin N)) (y : BitString N) (hg : goodAtLevel G t (d - 1) W y) :
      DecisionTree.complexity (fun x => f (W.piecewise y x)) ≤ t := by
    have hf_eq (x : BitString N) : f (W.piecewise y x) =
        evalFlatWire G.fn (W.piecewise y x) (wmap (C.outputs 0)) := by
      have hc := congrFun (hcomp (W.piecewise y x)) 0
      simp only [single] at hc
      exact hc.symm.trans (hGev (W.piecewise y x) (C.outputs 0)).symm
    simp_rw [hf_eq]
    rcases hw : wmap (C.outputs 0) with ⟨i | j, pol⟩
    · let T := DecisionTree.queryAll
        (fun x : BitString N => (W.piecewise y x) i == pol) [i] (fun _ => false)
      refine (DecisionTree.complexity_le_depth (t := T) ?_).trans ?_
      · rw [DecisionTree.computes_iff]
        funext x
        rw [DecisionTree.eval_queryAll]
        by_cases hi : i ∈ W <;> simp [evalFlatWire, hi]
      · exact (DecisionTree.depth_queryAll_le _ _ _).trans ht1
    · have hj_d : G.depth j ≤ d := by
        have h1 := hGd (C.outputs 0)
        rw [hw, flatWireDepth] at h1
        exact h1.trans ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hCd)
      have hj_le : G.depth j ≤ (d - 1) + 1 := by omega
      exact (DecisionTree.complexity_comp_le (fun b : Bool => b == pol)
        (fun x => G.fn j (W.piecewise y x))).trans (hg.2 j hj_le)
  have hexpand_dist :
      (∑ W : Finset (Fin N), ((ac0RestrDist q E₀ E₁ (d - 1)) W).toReal *
        ∑ y : BitString N, (U y).toReal *
          if t < DecisionTree.complexity (fun x => f (W.piecewise y x)) then (1 : ℝ) else 0) =
      ∑ r₀, (E₀ r₀).toReal * ∑ rs : Fin (d - 1) → _, ((iidPMF E₁ (d - 1)) rs).toReal *
        ∑ y, (U y).toReal *
          if t < DecisionTree.complexity (fun x => f ((ac0RestrSet q r₀ rs).piecewise y x))
          then (1 : ℝ) else 0 := by
    unfold ac0RestrDist
    simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact sum_pmf_map (iidPMF E₁ (d - 1)) (fun rs => ac0RestrSet q r₀ rs)
      (fun W => ∑ y, (U y).toReal *
        if t < DecisionTree.complexity (fun x => f (W.piecewise y x)) then (1 : ℝ) else 0)
  rw [hexpand_dist]
  have hle_good :
      (∑ r₀, (E₀ r₀).toReal * ∑ rs : Fin (d - 1) → _, ((iidPMF E₁ (d - 1)) rs).toReal *
        ∑ y, (U y).toReal *
          if t < DecisionTree.complexity (fun x => f ((ac0RestrSet q r₀ rs).piecewise y x))
          then (1 : ℝ) else 0) ≤
      ∑ r₀, (E₀ r₀).toReal * ∑ rs : Fin (d - 1) → _, ((iidPMF E₁ (d - 1)) rs).toReal *
        ∑ y, (U y).toReal *
          if goodAtLevel G t (d - 1) (ac0RestrSet q r₀ rs) y then (0 : ℝ) else 1 := by
    refine Finset.sum_le_sum fun r₀ _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun rs _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    by_cases hg : goodAtLevel G t (d - 1) (ac0RestrSet q r₀ rs) y
    · simp [hg, not_lt_of_ge (hout_good _ y hg)]
    · split_ifs <;> norm_num
  have hcard_le_S : ((univ.filter fun j : Fin G.k =>
      2 ≤ G.depth j ∧ G.depth j ≤ (d - 1) + 1).card : ℝ) ≤ S := by
    have hn : (univ.filter fun j : Fin G.k =>
        2 ≤ G.depth j ∧ G.depth j ≤ (d - 1) + 1).card ≤ S :=
      (card_le_univ _).trans (by simpa using hGk)
    exact_mod_cast hn
  have hGk_S : (G.k : ℝ) ≤ S := by exact_mod_cast hGk
  exact (hle_good.trans (hrounds (d - 1))).trans
    (add_le_add (mul_le_mul_of_nonneg_right hGk_S hδ₀_nn)
      (mul_le_mul_of_nonneg_right hcard_le_S hδ₁_nn))

-- Private non-vacuity check on a concrete multi-round pseudorandom restriction circuit
example : (fun u : BitString 1 =>
    decide (u ∈ ac0RestrSet 1 (fun _ : BitString 1 × Fin 7 => true)
      (Fin.elim0 : Fin 0 → (BitString 1 × Fin 2 → Bool)))) ∈
    ac0SizeFunctions 1 1 8 := by
  have htrue : HasTopAnd 1 1 1 (fun _ : BitString 1 => true) := by
    simpa using exists_and_merge_circuit (n := 1) (M := 0) (d := 1) (S := 0) le_rfl
      Fin.elim0 fun i => i.elim0
  exact exists_ac0RestrSet_circuit (q := 1) (m := 0) le_rfl (fun _ => true) Fin.elim0
    (fun _ => htrue) fun a => a.elim0

end CslibFrontier.Circuit
