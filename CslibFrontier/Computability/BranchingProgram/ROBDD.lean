module

public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.BranchingProgram.OBDD
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Finset.Max

/-!
# Canonical Reduced OBDDs and Bryant's Minimality Theorem

Given a finite variable ordering `order : Fin N ≃ V` and any Boolean function
`f : (V → Bool) → Bool`, the *canonical reduced OBDD*
(`CslibFrontier.BranchingPrograms.OBDD.robdd`) has one sink per attained output value of `f` and
one internal node per reachable cofactor at level `k : Fin N` that essentially depends on
`order k`.

This module constructs `robdd` as an `OBDD.OrderedGraph` and proves its canonicity and minimality
properties under standard Lean axioms:

* Exact semantics (`CslibFrontier.BranchingPrograms.OBDD.eval_robdd`).
* Exact essential variable support (`CslibFrontier.BranchingPrograms.OBDD.queriesVar_robdd_iff`):
  a variable `x` labels a query node of `robdd order f` if and only if `f` essentially depends on
  `x`.
* Minimality (`CslibFrontier.BranchingPrograms.OBDD.size_robdd_le`): for every OBDD `D` computing
  `f` in variable order `order`, `(robdd order f).size ≤ D.size`.

## Main definitions

* `CslibFrontier.BranchingPrograms.OBDD.splice`,
  `CslibFrontier.BranchingPrograms.OBDD.cofactor`,
  `CslibFrontier.BranchingPrograms.OBDD.IsCofactorAt`: prefix-spliced cofactors of a Boolean
  function along a variable order.
* `CslibFrontier.BranchingPrograms.OBDD.ROBDDNode`,
  `CslibFrontier.BranchingPrograms.OBDD.robddGraph`,
  `CslibFrontier.BranchingPrograms.OBDD.robdd`: the canonical reduced OBDD construction.

## Main results

* `CslibFrontier.BranchingPrograms.OBDD.eval_robdd`: `robdd order f` computes `f`.
* `CslibFrontier.BranchingPrograms.OBDD.queriesVar_robdd_iff`: exact essential support of
  `robdd order f`.
* `CslibFrontier.BranchingPrograms.OBDD.size_robdd_le`: minimality of the canonical reduced OBDD.
* `CslibFrontier.BranchingPrograms.OBDD.size_robdd_eq_of_eval_eq`: semantic invariance of
  canonical reduced OBDD size.
-/

public section

namespace CslibFrontier.BranchingPrograms

namespace OBDD

open Cslib.BranchingPrograms

variable {N : ℕ} {V : Type*} (order : Fin N ≃ V)

/-- Override assignment `a` with prefix assignment `p` on all variables of `order`-index `< k`. -/
def splice (k : ℕ) (p a : V → Bool) (v : V) : Bool :=
  if (order.symm v).val < k then p v else a v

/-- The level-`k` cofactor of `f` induced by prefix `p`: fixes all variables of `order`-index `< k`
to `p` and evaluates `f`. -/
def cofactor (f : (V → Bool) → Bool) (k : ℕ) (p : V → Bool) : (V → Bool) → Bool :=
  fun a => f (splice order k p a)

/-- `g` is a reachable cofactor of `f` at level `k` under `order`. -/
def IsCofactorAt (f : (V → Bool) → Bool) (k : ℕ) (g : (V → Bool) → Bool) : Prop :=
  ∃ p : V → Bool, cofactor order f k p = g

/-- The canonical node type of the reduced OBDD for `f` under `order`: reachable Boolean sink
values together with reachable level-`k` cofactors that essentially depend on `order k`. -/
abbrev ROBDDNode [DecidableEq V] (f : (V → Bool) → Bool) : Type _ :=
  {b : Bool // ∃ a, f a = b} ⊕
    (Σ k : Fin N, {g : (V → Bool) → Bool //
      IsCofactorAt order f k.val g ∧ dependsOn g (order k)})

private theorem splice_zero (p a : V → Bool) : splice order 0 p a = a := by
  funext v
  simp [splice]

private theorem splice_ge_length {k : ℕ} (hk : N ≤ k) (p a : V → Bool) :
    splice order k p a = p := by
  funext v
  simp [splice, lt_of_lt_of_le (order.symm v).isLt hk]

private theorem cofactor_zero (f : (V → Bool) → Bool) (p : V → Bool) :
    cofactor order f 0 p = f := by
  funext a
  simp [cofactor, splice_zero]

private theorem splice_update_head [DecidableEq V] (k : Fin N) (p a : V → Bool) (b : Bool) :
    splice order k.val p (Function.update a (order k) b) =
      splice order (k.val + 1) (Function.update p (order k) b) a := by
  funext v
  by_cases hlt : (order.symm v).val < k.val
  · have hne : v ≠ order k := fun h => by subst h; simp at hlt
    have hlt1 : (order.symm v).val < k.val + 1 := Nat.lt_succ_of_lt hlt
    simp [splice, hlt, hlt1, Function.update, hne]
  · by_cases heq : v = order k
    · subst heq
      simp [splice]
    · have hne_val : (order.symm v).val ≠ k.val := fun h =>
        heq (by have := Fin.ext h; simpa using congrArg order this)
      have hnot1 : ¬ (order.symm v).val < k.val + 1 := by omega
      simp [splice, hlt, hnot1, Function.update, heq]

private theorem cofactor_update_head [DecidableEq V] (f : (V → Bool) → Bool) (k : Fin N)
    (p a : V → Bool) (b : Bool) :
    cofactor order f k.val p (Function.update a (order k) b) =
      cofactor order f (k.val + 1) (Function.update p (order k) b) a := by
  simp only [cofactor, splice_update_head]

private theorem cofactor_congr_suffix {f : (V → Bool) → Bool} {k : ℕ} {p a b : V → Bool}
    (h : ∀ j : Fin N, k ≤ j.val → a (order j) = b (order j)) :
    cofactor order f k p a = cofactor order f k p b := by
  simp only [cofactor]
  congr 1
  funext v
  by_cases hlt : (order.symm v).val < k
  · simp [splice, hlt]
  · simp only [splice, hlt, ite_false]
    simpa using h (order.symm v) (not_lt.mp hlt)

private theorem cofactor_eq_of_not_dependsOn_range [DecidableEq V] (f : (V → Bool) → Bool)
    (p : V → Bool) {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ N)
    (hnd : ∀ j : Fin N, m ≤ j.val → j.val < k →
      ¬ dependsOn (cofactor order f m p) (order j)) :
    cofactor order f m p = cofactor order f k p := by
  have step : ∀ (t : ℕ), m ≤ t → t ≤ k →
      ∀ a : V → Bool, cofactor order f m p a = cofactor order f m p (splice order t p a) := by
    intro t hmt htk
    induction t with
    | zero =>
      intro a
      simp [splice_zero]
    | succ t ih =>
      intro a
      by_cases hm : m ≤ t
      · have htN : t < N := lt_of_lt_of_le (Nat.lt_of_succ_le htk) hk
        rw [ih hm (Nat.le_of_succ_le htk) a]
        have hnt := hnd ⟨t, htN⟩ hm (Nat.lt_of_succ_le htk)
        have hupd : Function.update (splice order t p a) (order ⟨t, htN⟩) (p (order ⟨t, htN⟩)) =
            splice order (t + 1) p a := by
          funext v
          by_cases hv : v = order ⟨t, htN⟩
          · subst hv; simp [splice]
          · have hnv : (order.symm v).val ≠ t := fun h =>
              hv (by have : order.symm v = ⟨t, htN⟩ := Fin.ext h; simpa using congrArg order this)
            have hiff : ((order.symm v).val < t + 1) ↔ ((order.symm v).val < t) := by omega
            simp [Function.update, hv, splice, hiff]
        rw [← hupd]
        by_contra hne
        apply hnt
        rw [dependsOn_iff]
        refine ⟨splice order t p a, ?_⟩
        cases hb : splice order t p a (order ⟨t, htN⟩) <;>
          cases hp : p (order ⟨t, htN⟩)
        · exfalso
          rw [hp, ← hb, Function.update_eq_self] at hne
          exact hne rfl
        · rw [hp] at hne
          have h0 : Function.update (splice order t p a) (order ⟨t, htN⟩) false =
              splice order t p a := Function.update_eq_self_iff.mpr hb.symm
          rw [h0]
          exact hne
        · rw [hp] at hne
          have h1 : Function.update (splice order t p a) (order ⟨t, htN⟩) true =
              splice order t p a := Function.update_eq_self_iff.mpr hb.symm
          rw [h1]
          exact Ne.symm hne
        · exfalso
          rw [hp, ← hb, Function.update_eq_self] at hne
          exact hne rfl
      · have hmt_eq : m = t + 1 := by omega
        subst hmt_eq
        refine cofactor_congr_suffix order fun j hj => ?_
        simp [splice, not_lt.mpr hj]
  funext a
  rw [step k hmk le_rfl a]
  simp only [cofactor]
  congr 1
  funext v
  by_cases hltm : (order.symm v).val < m
  · have hltk : (order.symm v).val < k := lt_of_lt_of_le hltm hmk
    simp [splice, hltm, hltk]
  · simp [splice, hltm]

private theorem cofactor_const_of_not_dependsOn [DecidableEq V] (f : (V → Bool) → Bool)
    (p : V → Bool) {m : ℕ} (hm : m ≤ N)
    (hnd : ∀ j : Fin N, m ≤ j.val → ¬ dependsOn (cofactor order f m p) (order j))
    (a : V → Bool) :
    cofactor order f m p a = f p := by
  have heq := cofactor_eq_of_not_dependsOn_range order f p hm le_rfl (fun j hj _ => hnd j hj)
  have h1 := congrFun heq a
  rw [h1, cofactor, splice_ge_length order le_rfl]

private noncomputable def resolveNode [DecidableEq V] (f : (V → Bool) → Bool) (m : ℕ)
    (p : V → Bool) : ROBDDNode order f := by
  classical
  by_cases hex : ∃ j : Fin N, m ≤ j.val ∧ dependsOn (cofactor order f m p) (order j)
  · let S : Finset (Fin N) := Finset.univ.filter fun j =>
      m ≤ j.val ∧ dependsOn (cofactor order f m p) (order j)
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let k : Fin N := S.min' hS
    have hk_mem := Finset.mem_filter.mp (S.min'_mem hS)
    have hmk : m ≤ k.val := hk_mem.2.1
    have hdep : dependsOn (cofactor order f m p) (order k) := hk_mem.2.2
    have hmin : ∀ j : Fin N, m ≤ j.val → j.val < k.val →
        ¬ dependsOn (cofactor order f m p) (order j) := by
      intro j hmj hjk hdj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hdj⟩
      exact absurd (S.min'_le j hjS) (not_le.mpr hjk)
    have hcof : IsCofactorAt order f k.val (cofactor order f m p) :=
      ⟨p, (cofactor_eq_of_not_dependsOn_range order f p hmk k.isLt.le hmin).symm⟩
    exact Sum.inr ⟨k, ⟨cofactor order f m p, hcof, hdep⟩⟩
  · exact Sum.inl ⟨f p, ⟨p, rfl⟩⟩

private theorem resolveNode_spec [DecidableEq V] (f : (V → Bool) → Bool) (m : ℕ) (hm : m ≤ N)
    (p : V → Bool) :
    (∀ b hb, resolveNode order f m p = Sum.inl ⟨b, hb⟩ →
      ∀ a, cofactor order f m p a = b) ∧
    (∀ k g hg, resolveNode order f m p = Sum.inr ⟨k, ⟨g, hg⟩⟩ →
      m ≤ k.val ∧ g = cofactor order f m p) := by
  classical
  unfold resolveNode
  split_ifs with hex
  · refine ⟨fun b hb h => (by cases h), fun k g hg h => ?_⟩
    cases h
    exact ⟨(Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter fun j : Fin N =>
        m ≤ j.val ∧ dependsOn (cofactor order f m p) (order j)) _)).2.1, rfl⟩
  · push Not at hex
    refine ⟨fun b hb h => ?_, fun k g hg h => (by cases h)⟩
    cases h
    exact cofactor_const_of_not_dependsOn order f p hm hex

/-- The ordered graph of the canonical reduced OBDD for `f` under variable ordering `order`. -/
noncomputable def robddGraph [DecidableEq V] (f : (V → Bool) → Bool) :
    OrderedGraph (orderLT order) (ROBDDNode order f) where
  start := resolveNode order f 0 (fun _ => false)
  node v :=
    match v with
    | Sum.inl ⟨b, _⟩ => .sink b
    | Sum.inr ⟨k, ⟨_, hg, _⟩⟩ =>
      .branch (order k) fun b =>
        resolveNode order f (k.val + 1) (Function.update (Classical.choose hg) (order k) b)
  rank v :=
    match v with
    | Sum.inl _ => 0
    | Sum.inr ⟨k, _⟩ => N - k.val
  rank_lt v x next b hv := by
    cases v with
    | inl s => cases hv
    | inr p =>
      rcases p with ⟨k, ⟨g, hg, hdep⟩⟩
      dsimp only at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      dsimp only
      cases hr : resolveNode order f (k.val + 1)
          (Function.update (Classical.choose hg) (order k) b) with
      | inl s => exact Nat.sub_pos_of_lt k.isLt
      | inr q =>
        rcases q with ⟨k', ⟨g', hg'⟩⟩
        have hle := (resolveNode_spec order f (k.val + 1) k.isLt _).2 k' g' hg' hr
        have hlt : k.val < k'.val := Nat.lt_of_succ_le hle.1
        exact Nat.sub_lt_sub_left k.isLt hlt
  ordered v x next b y next' hv hw := by
    cases v with
    | inl s => cases hv
    | inr p =>
      rcases p with ⟨k, ⟨g, hg, hdep⟩⟩
      dsimp only at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      dsimp only at hw
      cases hr : resolveNode order f (k.val + 1)
          (Function.update (Classical.choose hg) (order k) b) with
      | inl s => rw [hr] at hw; cases hw
      | inr q =>
        rcases q with ⟨k', ⟨g', hg'⟩⟩
        rw [hr] at hw
        dsimp only at hw
        obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hw
        have hle := (resolveNode_spec order f (k.val + 1) k.isLt _).2 k' g' hg' hr
        rw [orderLT_iff]
        simp only [Equiv.symm_apply_apply]
        exact Nat.lt_of_succ_le hle.1

@[instance_reducible]
private noncomputable def fintypeROBDDNode [DecidableEq V] (f : (V → Bool) → Bool) :
    Fintype (ROBDDNode order f) := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin N) order
  infer_instance

/-- The canonical reduced OBDD (ROBDD) computing `f` under variable order `order`. -/
noncomputable def robdd [DecidableEq V] (f : (V → Bool) → Bool) : OBDD (orderLT order) :=
  let := fintypeROBDDNode order f
  (robddGraph order f).toOBDD

private theorem evalNode_robddGraph [DecidableEq V] (f : (V → Bool) → Bool) (a : V → Bool) :
    ∀ (r : ℕ) (v : ROBDDNode order f),
      (robddGraph order f).rank v = r →
      (let := fintypeROBDDNode order f; (robddGraph order f).evalNode a v) =
        match v with
        | Sum.inl ⟨b, _⟩ => b
        | Sum.inr ⟨_, ⟨g, _⟩⟩ => g a := by
  let := fintypeROBDDNode order f
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    cases v with
    | inl s =>
      rcases s with ⟨b, hb⟩
      exact (robddGraph order f).evalNode_sink a rfl
    | inr p =>
      rcases p with ⟨k, ⟨g, hg, hdep⟩⟩
      have hnode : (robddGraph order f).node (Sum.inr ⟨k, ⟨g, hg, hdep⟩⟩) =
          .branch (order k) fun b =>
            resolveNode order f (k.val + 1)
              (Function.update (Classical.choose hg) (order k) b) := rfl
      rw [(robddGraph order f).evalNode_branch a hnode]
      set q := resolveNode order f (k.val + 1)
        (Function.update (Classical.choose hg) (order k) (a (order k))) with hq
      have hrank : (robddGraph order f).rank q < r := by
        rw [← hr]
        exact (robddGraph order f).rank_lt _ (order k) _ (a (order k)) hnode
      rw [ih _ hrank q rfl]
      have hspec := resolveNode_spec order f (k.val + 1) k.isLt
        (Function.update (Classical.choose hg) (order k) (a (order k)))
      have hg_eq : g = cofactor order f k.val (Classical.choose hg) :=
        (Classical.choose_spec hg).symm
      have ha_upd : cofactor order f (k.val + 1)
          (Function.update (Classical.choose hg) (order k) (a (order k))) a = g a := by
        rw [← cofactor_update_head, Function.update_eq_self, ← hg_eq]
      cases hq' : q with
      | inl s =>
        rcases s with ⟨b, hb⟩
        exact (hspec.1 b hb (hq ▸ hq') a).symm.trans ha_upd
      | inr p' =>
        rcases p' with ⟨k', ⟨g', hg'⟩⟩
        dsimp only
        rw [(hspec.2 k' g' hg' (hq ▸ hq')).2, ha_upd]

/-- The canonical reduced OBDD computes `f` on every assignment. -/
@[simp] theorem eval_robdd [DecidableEq V] (f : (V → Bool) → Bool) (a : V → Bool) :
    (robdd order f).eval a = f a := by
  let := fintypeROBDDNode order f
  rw [robdd, OrderedGraph.eval_toOBDD]
  have hspec := resolveNode_spec order f 0 (Nat.zero_le N) (fun _ => false)
  have hval := evalNode_robddGraph order f a _ (robddGraph order f).start rfl
  rw [hval]
  dsimp only [robddGraph]
  cases hst : resolveNode order f 0 (fun _ => false) with
  | inl s =>
    rcases s with ⟨b, hb⟩
    dsimp only
    have := hspec.1 b hb hst a
    rw [cofactor_zero] at this
    exact this.symm
  | inr p =>
    rcases p with ⟨k, ⟨g, hg⟩⟩
    dsimp only
    have := (hspec.2 k g hg hst).2
    rw [this, cofactor_zero]

/-- The canonical reduced OBDD queries a variable `x` if and only if `f` essentially depends on
`x`. -/
theorem queriesVar_robdd_iff [DecidableEq V] (f : (V → Bool) → Bool) (x : V) :
    (robdd order f).queriesVar x ↔ dependsOn f x := by
  let := fintypeROBDDNode order f
  constructor
  · intro hq
    rw [robdd, OrderedGraph.queriesVar_toOBDD_iff] at hq
    obtain ⟨v, next, hv⟩ := hq
    cases v with
    | inl s => cases hv
    | inr p =>
      rcases p with ⟨k, ⟨g, ⟨p₀, hp₀⟩, hdepg⟩⟩
      obtain ⟨a, ha⟩ := (dependsOn_iff g (order k)).mp hdepg
      dsimp only [robddGraph] at hv
      obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hv
      rw [dependsOn_iff]
      refine ⟨splice order k.val p₀ a, ?_⟩
      rw [← hp₀] at ha
      simp only [cofactor] at ha
      have hupd : ∀ b : Bool,
          Function.update (splice order k.val p₀ a) (order k) b =
            splice order k.val p₀ (Function.update a (order k) b) := by
        intro b
        funext v
        by_cases hlt : (order.symm v).val < k.val
        · have hne : v ≠ order k := fun h => by subst h; simp at hlt
          simp [Function.update, hne, splice, hlt]
        · by_cases hv' : v = order k
          · subst hv'; simp [splice]
          · simp [Function.update, hv', splice, hlt]
      rw [hupd false, hupd true]
      exact ha
  · intro hdep
    exact (robdd order f).queriesVar_of_dependsOn
      ((dependsOn_congr (eval_robdd order f) x).mpr hdep)

/-- Follow `D` on assignment `p` while the current node queries a variable of `order`-index `< k`,
returning the first node that is either a sink or queries a variable of `order`-index `≥ k`. -/
private def followPrefix (D : OBDD (orderLT order)) (k : ℕ) (p : V → Bool)
    (v : Fin D.size) : Fin D.size :=
  match hstep : stepAt D.program.nodes v with
  | .sink _ => v
  | .branch x next =>
    if (order.symm x).val < k then
      have : (next (p x)).val < v.val := stepAt_branch_lt D.program.nodes v hstep (p x)
      followPrefix D k p (next (p x))
    else v
termination_by v.val

private theorem followPrefix_sink (D : OBDD (orderLT order)) (k : ℕ) (p : V → Bool)
    {v : Fin D.size} {b : Bool} (hs : stepAt D.program.nodes v = .sink b) :
    followPrefix order D k p v = v := by
  conv_lhs => unfold followPrefix
  split <;> rename_i hstep
  · rfl
  · rw [hs] at hstep; cases hstep

private theorem followPrefix_branch (D : OBDD (orderLT order)) (k : ℕ) (p : V → Bool)
    {v : Fin D.size} {x : V} {next : Bool → Fin D.size}
    (hs : stepAt D.program.nodes v = .branch x next) :
    followPrefix order D k p v =
      if (order.symm x).val < k then followPrefix order D k p (next (p x)) else v := by
  conv_lhs => unfold followPrefix
  split <;> rename_i hstep
  · rw [hs] at hstep; cases hstep
  · rw [hs] at hstep
    obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hstep
    rfl

private theorem followPrefix_spec (D : OBDD (orderLT order)) (k : ℕ) (p : V → Bool)
    (v : Fin D.size) :
    let u := followPrefix order D k p v
    (∀ x next, stepAt D.program.nodes u = .branch x next → k ≤ (order.symm x).val) ∧
    (∀ a : V → Bool, D.evalNode (splice order k p a) v = D.evalNode a u) := by
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    cases hs : stepAt D.program.nodes v with
    | sink b =>
      rw [followPrefix_sink order D k p hs]
      refine ⟨fun _ _ hc => (by rw [hs] at hc; cases hc), fun a => ?_⟩
      rw [D.evalNode_sink _ hs, D.evalNode_sink _ hs]
    | branch x next =>
      rw [followPrefix_branch order D k p hs]
      by_cases hlt : (order.symm x).val < k
      · simp only [hlt, ite_true]
        have hstep_lt : (next (p x)).val < m := hval ▸ stepAt_branch_lt D.program.nodes v hs (p x)
        obtain ⟨hge, heval⟩ := ih (next (p x)).val hstep_lt (next (p x)) rfl
        refine ⟨hge, fun a => ?_⟩
        rw [D.evalNode_branch _ hs]
        simp only [splice, hlt, ite_true]
        exact heval a
      · simp only [hlt, ite_false]
        have hge : k ≤ (order.symm x).val := not_lt.mp hlt
        have : IsTrans V (orderLT order) := ⟨fun _ _ _ => orderLT_trans order⟩
        refine ⟨fun y _ hy => ?_, fun a => ?_⟩
        · rw [hs] at hy
          obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hy
          exact hge
        · refine D.evalNode_congr_of_ge (x := x) (fun y hy => ?_) v (fun z _ hz => ?_)
          · have hyge : k ≤ (order.symm y).val := by
              rcases hy with rfl | hxy
              · exact hge
              · exact le_trans hge (le_of_lt ((orderLT_iff order x y).mp hxy))
            simp [splice, not_lt.mpr hyge]
          · rw [hs] at hz
            exact Or.inl (BranchingProgram.Step.branch.inj hz).1.symm

/-- **Bryant's Minimality Theorem**: for any variable order `order : Fin N ≃ V` and any OBDD `D`
computing `f` in that order, the canonical reduced OBDD `robdd order f` has size at most `D.size`.
-/
theorem size_robdd_le [DecidableEq V] (f : (V → Bool) → Bool) (D : OBDD (orderLT order))
    (hD : ∀ a, D.eval a = f a) :
    (robdd order f).size ≤ D.size := by
  classical
  let := fintypeROBDDNode order f
  let emb : ROBDDNode order f → Fin D.size := fun v =>
    match v with
    | Sum.inl ⟨_, hb⟩ => (D.exists_sink_of_evalNode (Classical.choose hb) D.program.start).choose
    | Sum.inr ⟨k, ⟨_, hg, _⟩⟩ =>
      followPrefix order D k.val (Classical.choose hg) D.program.start
  have hemb_sink : ∀ (b : Bool) (hb : ∃ a, f a = b),
      stepAt D.program.nodes (emb (Sum.inl ⟨b, hb⟩)) = .sink b := by
    intro b hb
    have h1 := (D.exists_sink_of_evalNode (Classical.choose hb) D.program.start).choose_spec
    have h2 : D.evalNode (Classical.choose hb) D.program.start = b := by
      rw [← eval_eq_evalNode_start, hD, Classical.choose_spec hb]
    exact h1.trans (congrArg BranchingProgram.Step.sink h2)
  have hemb_branch : ∀ (k : Fin N) (g : (V → Bool) → Bool)
      (hg : IsCofactorAt order f k.val g) (hdep : dependsOn g (order k)),
      (∃ next, stepAt D.program.nodes (emb (Sum.inr ⟨k, ⟨g, hg, hdep⟩⟩)) =
        .branch (order k) next) ∧
      (∀ a, D.evalNode a (emb (Sum.inr ⟨k, ⟨g, hg, hdep⟩⟩)) = g a) := by
    intro k g hg hdep
    set u := emb (Sum.inr ⟨k, ⟨g, hg, hdep⟩⟩)
    obtain ⟨hge, heval⟩ := followPrefix_spec order D k.val (Classical.choose hg) D.program.start
    have hev : ∀ a, D.evalNode a u = g a := fun a => by
      rw [← heval a, ← eval_eq_evalNode_start, hD]
      exact congrFun (Classical.choose_spec hg) a
    refine ⟨?_, hev⟩
    cases hs : stepAt D.program.nodes u with
    | sink c =>
      exfalso
      obtain ⟨a, ha⟩ := (dependsOn_iff g (order k)).mp hdep
      apply ha
      rw [← hev, ← hev, D.evalNode_sink _ hs, D.evalNode_sink _ hs]
    | branch x next =>
      have hkx : k.val ≤ (order.symm x).val := hge x next hs
      by_cases heq : x = order k
      · exact ⟨next, heq ▸ rfl⟩
      · exfalso
        have hlt : k.val < (order.symm x).val := by
          have hne : (order.symm x).val ≠ k.val := fun h =>
            heq (by have := Fin.ext h; simpa using congrArg order this)
          omega
        obtain ⟨a, ha⟩ := (dependsOn_iff g (order k)).mp hdep
        apply ha
        rw [← hev, ← hev]
        have : IsTrans V (orderLT order) := ⟨fun _ _ _ => orderLT_trans order⟩
        refine D.evalNode_congr_of_ge (x := x) (fun y hy => ?_) u (fun z _ hz => ?_)
        · have hyne : y ≠ order k := by
            rintro rfl
            rcases hy with rfl | hxy
            · exact heq rfl
            · rw [orderLT_iff] at hxy
              exact absurd hxy (not_lt.mpr (by simpa using hlt.le))
          simp [Function.update, hyne]
        · rw [hs] at hz
          exact Or.inl (BranchingProgram.Step.branch.inj hz).1.symm
  have hinj : Function.Injective emb := by
    intro v₁ v₂ heq
    cases v₁ with
    | inl s₁ =>
      rcases s₁ with ⟨b₁, hb₁⟩
      cases v₂ with
      | inl s₂ =>
        rcases s₂ with ⟨b₂, hb₂⟩
        have h1 := hemb_sink b₁ hb₁
        have h2 := hemb_sink b₂ hb₂
        rw [heq, h2] at h1
        have := BranchingProgram.Step.sink.inj h1
        subst this
        rfl
      | inr p₂ =>
        rcases p₂ with ⟨k₂, ⟨g₂, hg₂, hd₂⟩⟩
        have h1 := hemb_sink b₁ hb₁
        obtain ⟨⟨next₂, h2⟩, _⟩ := hemb_branch k₂ g₂ hg₂ hd₂
        rw [heq, h2] at h1
        cases h1
    | inr p₁ =>
      rcases p₁ with ⟨k₁, ⟨g₁, hg₁, hd₁⟩⟩
      cases v₂ with
      | inl s₂ =>
        rcases s₂ with ⟨b₂, hb₂⟩
        obtain ⟨⟨next₁, h1⟩, _⟩ := hemb_branch k₁ g₁ hg₁ hd₁
        have h2 := hemb_sink b₂ hb₂
        rw [heq, h2] at h1
        cases h1
      | inr p₂ =>
        rcases p₂ with ⟨k₂, ⟨g₂, hg₂, hd₂⟩⟩
        obtain ⟨⟨next₁, h1⟩, hev₁⟩ := hemb_branch k₁ g₁ hg₁ hd₁
        obtain ⟨⟨next₂, h2⟩, hev₂⟩ := hemb_branch k₂ g₂ hg₂ hd₂
        rw [heq, h2] at h1
        have hk : k₁ = k₂ := order.injective (BranchingProgram.Step.branch.inj h1).1.symm
        subst hk
        have hg : g₁ = g₂ := funext fun a => by rw [← hev₁ a, heq, hev₂ a]
        subst hg
        rfl
  calc
    (robdd order f).size = Fintype.card (ROBDDNode order f) := by
      rw [robdd, OrderedGraph.size_toOBDD]
    _ ≤ Fintype.card (Fin D.size) := Fintype.card_le_of_injective emb hinj
    _ = D.size := Fintype.card_fin D.size

/-- Canonical reduced OBDD size depends only on the Boolean function `f` and variable order `order`.
-/
theorem size_robdd_eq_of_eval_eq [DecidableEq V] {f₁ f₂ : (V → Bool) → Bool}
    (h : ∀ a, f₁ a = f₂ a) :
    (robdd order f₁).size = (robdd order f₂).size := by
  have heq : f₁ = f₂ := funext h
  rw [heq]

/-! ### Layered (complete) OBDDs from `ReadOnceProgram` and product width -/

section Layered

variable {S₁ S₂ S : Type*}

/-- Product of two `ReadOnceProgram`s combining their Boolean outputs via `op`. Its width is the
product of the two widths. -/
def readOnceProd (op : Bool → Bool → Bool) (P₁ : ReadOnceProgram N S₁ Bool)
    (P₂ : ReadOnceProgram N S₂ Bool) : ReadOnceProgram N (S₁ × S₂) Bool where
  start := (P₁.start, P₂.start)
  step i s b := (P₁.step i s.1 b, P₂.step i s.2 b)
  accept s := op (P₁.accept s.1) (P₂.accept s.2)

private theorem finalState_readOnceProd (op : Bool → Bool → Bool)
    (P₁ : ReadOnceProgram N S₁ Bool) (P₂ : ReadOnceProgram N S₂ Bool) (x : Fin N → Bool) :
    (readOnceProd op P₁ P₂).finalState x = (P₁.finalState x, P₂.finalState x) := by
  have hfold : ∀ (m : ℕ) (f₁ : Fin m → S₁ → S₁) (f₂ : Fin m → S₂ → S₂) (s₁ : S₁) (s₂ : S₂),
      Fin.foldl m (fun p i => (f₁ i p.1, f₂ i p.2)) (s₁, s₂) =
        (Fin.foldl m (fun s i => f₁ i s) s₁, Fin.foldl m (fun s i => f₂ i s) s₂) := by
    intro m
    induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro f₁ f₂ s₁ s₂
      rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ]
      exact ih (fun i => f₁ i.succ) (fun i => f₂ i.succ) (f₁ 0 s₁) (f₂ 0 s₂)
  exact hfold N (fun i s => P₁.step i s (x i)) (fun i s => P₂.step i s (x i)) P₁.start P₂.start

/-- Evaluating `readOnceProd op P₁ P₂` applies `op` to `P₁.eval` and `P₂.eval`. -/
@[simp] theorem eval_readOnceProd (op : Bool → Bool → Bool)
    (P₁ : ReadOnceProgram N S₁ Bool) (P₂ : ReadOnceProgram N S₂ Bool) (x : Fin N → Bool) :
    (readOnceProd op P₁ P₂).eval x = op (P₁.eval x) (P₂.eval x) := by
  rw [ReadOnceProgram.eval, finalState_readOnceProd]
  rfl

/-- The ordered graph associated to a `ReadOnceProgram` under the variable ordering `order`. -/
def readOnceGraph (P : ReadOnceProgram N S Bool) :
    OrderedGraph (orderLT order) (Fin (N + 1) × S) where
  start := (0, P.start)
  node p :=
    if h : p.1.val < N then
      .branch (order ⟨p.1.val, h⟩) fun b =>
        ((⟨p.1.val, h⟩ : Fin N).succ, P.step ⟨p.1.val, h⟩ p.2 b)
    else
      .sink (P.accept p.2)
  rank p := N - p.1.val
  rank_lt p x next b hp := by
    by_cases h : p.1.val < N
    · simp only [h, dite_true] at hp
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
      exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)
    · simp only [h, dite_false] at hp
      cases hp
  ordered p x next b y next' hp hq := by
    by_cases h : p.1.val < N
    · simp only [h, dite_true] at hp
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
      by_cases h' : p.1.val + 1 < N
      · simp only [Fin.val_succ, h', dite_true] at hq
        obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hq
        rw [orderLT_iff]
        simp [Fin.lt_def]
      · simp only [Fin.val_succ, h', dite_false] at hq
        cases hq
    · simp only [h, dite_false] at hp
      cases hp

/-- Compile a `ReadOnceProgram` of width `Fintype.card S` into a complete OBDD in variable order
`order`, with size `(N + 1) * Fintype.card S`. -/
noncomputable def ofReadOnceProgram [Fintype S] (P : ReadOnceProgram N S Bool) :
    OBDD (orderLT order) :=
  (readOnceGraph order P).toOBDD

/-- The size of `ofReadOnceProgram order P` is `(N + 1) * Fintype.card S`. -/
@[simp] theorem size_ofReadOnceProgram [Fintype S] (P : ReadOnceProgram N S Bool) :
    (ofReadOnceProgram order P).size = (N + 1) * Fintype.card S := by
  simp [ofReadOnceProgram, OrderedGraph.size_toOBDD]

private theorem evalNode_readOnceGraph [Fintype S] (P : ReadOnceProgram N S Bool) (a : V → Bool) :
    ∀ (k : ℕ) (t : Fin (N + 1)) (s : S), N - t.val = k →
      (readOnceGraph order P).evalNode a (t, s) = P.accept (P.runFrom (a ∘ order) t.val s) := by
  intro k
  induction k with
  | zero =>
    intro t s hk
    have ht : N ≤ t.val := by omega
    have hnode : (readOnceGraph order P).node (t, s) = .sink (P.accept s) := by
      simp [readOnceGraph, not_lt.mpr ht]
    rw [(readOnceGraph order P).evalNode_sink a hnode, P.runFrom_of_le (a ∘ order) ht]
  | succ k ih =>
    intro t s hk
    have ht : t.val < N := by omega
    have hnode : (readOnceGraph order P).node (t, s) =
        .branch (order ⟨t.val, ht⟩) fun b =>
          ((⟨t.val, ht⟩ : Fin N).succ, P.step ⟨t.val, ht⟩ s b) := by
      simp [readOnceGraph, ht]
    rw [(readOnceGraph order P).evalNode_branch a hnode,
      ih (⟨t.val, ht⟩ : Fin N).succ (P.step ⟨t.val, ht⟩ s (a (order ⟨t.val, ht⟩)))
        (by simp only [Fin.val_succ]; omega)]
    rw [P.runFrom_step (a ∘ order) ht s]
    rfl

/-- Evaluating `ofReadOnceProgram order P` agrees with `P.eval (a ∘ order)`. -/
@[simp] theorem eval_ofReadOnceProgram [Fintype S] (P : ReadOnceProgram N S Bool) (a : V → Bool) :
    (ofReadOnceProgram order P).eval a = P.eval (a ∘ order) := by
  rw [ofReadOnceProgram, OrderedGraph.eval_toOBDD]
  change (readOnceGraph order P).evalNode a (0, P.start) = _
  rw [evalNode_readOnceGraph order P a N 0 P.start (by simp), Fin.val_zero,
    P.runFrom_zero, ReadOnceProgram.eval]

/-- Combining two layered OBDDs via `readOnceProd` yields a reduced OBDD of size at most
`(N + 1) * (Fintype.card S₁ * Fintype.card S₂)`. -/
theorem size_robdd_le_of_readOnceProgram [DecidableEq V] [Fintype S]
    (f : (V → Bool) → Bool) (P : ReadOnceProgram N S Bool)
    (hP : ∀ a, P.eval (a ∘ order) = f a) :
    (robdd order f).size ≤ (N + 1) * Fintype.card S := by
  calc
    (robdd order f).size ≤ (ofReadOnceProgram order P).size :=
      size_robdd_le order f (ofReadOnceProgram order P) (fun a => by simp [hP a])
    _ = (N + 1) * Fintype.card S := size_ofReadOnceProgram order P

end Layered

end OBDD

end CslibFrontier.BranchingPrograms
