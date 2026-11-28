module

public import CslibFrontier.Logics.Propositional.ResXor.Closure
public import CslibFrontier.Logics.Propositional.ResXor.WinningStrategy

import CslibFrontier.Logics.Propositional.Resolution.Restrict
import Mathlib.Data.Nat.Prime.Basic

/-!
# Affine Restrictions of Parity Decision DAGs and Lifted CNFs

Interaction between affine restrictions, lifted CNF formulas, and parity decision DAGs:

- Restricting parity decision DAGs (`ParityDAG.restrict`) and lifted CNFs
  (`liftCNF_restrict_block`, `liftCNF_restrictBy_blocks`) while preserving refutation validity.
- `H`-good affine restrictions (`IsHGoodWith`, `IsHGood`) and subgraph restriction
  (`ParityDAG.refutes_subgraph_restrict`).
- Constructing an `H`-good affine restriction of bounded block-size that satisfies a low-rank
  linear system whenever the induced partial assignment on its closure lies in `H`.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL

local instance instFactPrimeTwoRestr : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Restricting a parity decision DAG by an affine restriction -/

namespace ParityDAG

variable {X : Type*} [Fintype X]

/-- Whether a node `v` of `G` survives restriction by `ρ` (i.e. `Φ_v|_ρ` is satisfiable). -/
@[expose] def NodeSurvives (G : ParityDAG X) (ρ : AffineRestriction X) (v : G.V) : Prop :=
  (ρ.applySys (G.sys v)).Satisfiable

/-- Whether the `α`-edge out of non-sink `v` survives restriction by `ρ`. -/
@[expose] def EdgeSurvives (G : ParityDAG X) (ρ : AffineRestriction X) (v : G.V) (α : ZMod 2) :
    Prop :=
  G.isSink v = false ∧
  (∃ x : X → ZMod 2, (ρ.applyEq (G.query v, α)).Satisfies x) ∧
  G.NodeSurvives ρ (G.child v α)

/-- Every surviving non-sink node has at least one surviving outgoing edge. -/
theorem exists_edgeSurvives_of_nodeSurvives (G : ParityDAG X) (ρ : AffineRestriction X)
    {v : G.V} (hns : G.isSink v = false) (hv : G.NodeSurvives ρ v) :
    G.EdgeSurvives ρ v 0 ∨ G.EdgeSurvives ρ v 1 := by
  obtain ⟨x, hx⟩ := hv
  rw [AffineRestriction.satisfies_applySys_iff] at hx
  set α := evalForm (G.query v) (ρ.extend x) with hα
  have hchild : (G.sys (G.child v α)).Satisfies (ρ.extend x) :=
    G.edge_implies v α hns (ρ.extend x) (LinSys.satisfies_cons_iff.2 ⟨hα.symm, hx⟩)
  have hedge : G.EdgeSurvives ρ v α :=
    ⟨hns, ⟨x, (AffineRestriction.satisfies_applyEq_iff ρ (G.query v, α) x).2 hα.symm⟩,
      ⟨x, (AffineRestriction.satisfies_applySys_iff ρ _ x).2 hchild⟩⟩
  rcases zmod2_eq_zero_or_one α with h0 | h1
  · exact Or.inl (h0 ▸ hedge)
  · exact Or.inr (h1 ▸ hedge)

/-- If a non-sink node `v` has only the `α`-edge surviving, then `Φ_v|_ρ ⊨ Φ_{v_α}|_ρ`. -/
theorem applySys_implies_child_of_not_other (G : ParityDAG X) (ρ : AffineRestriction X)
    {v : G.V} (hns : G.isSink v = false) (α : ZMod 2)
    (hnot : ¬ G.EdgeSurvives ρ v (α + 1)) :
    (ρ.applySys (G.sys v)).Implies (ρ.applySys (G.sys (G.child v α))) := by
  intro x hx
  rw [AffineRestriction.satisfies_applySys_iff] at hx ⊢
  set β := evalForm (G.query v) (ρ.extend x) with hβ
  have hchild : (G.sys (G.child v β)).Satisfies (ρ.extend x) :=
    G.edge_implies v β hns (ρ.extend x) (LinSys.satisfies_cons_iff.2 ⟨hβ.symm, hx⟩)
  have hβeq : β = α := by
    by_contra hne
    have hβα : β = α + 1 := by
      rcases zmod2_eq_zero_or_one α with h0 | h1 <;>
        rcases zmod2_eq_zero_or_one β with hb0 | hb1 <;> simp_all
    exact hnot ⟨hns, ⟨x, (AffineRestriction.satisfies_applyEq_iff ρ _ x).2 (hβα ▸ hβ.symm)⟩,
      ⟨x, (AffineRestriction.satisfies_applySys_iff ρ _ x).2 (hβα ▸ hchild)⟩⟩
  exact hβeq ▸ hchild

/-- Retained vertex predicate for `G|_ρ`: surviving sinks or surviving branching nodes. -/
def Retained (G : ParityDAG X) (ρ : AffineRestriction X) (v : G.V) : Prop :=
  G.NodeSurvives ρ v ∧
  (G.isSink v = true ∨ (G.EdgeSurvives ρ v 0 ∧ G.EdgeSurvives ρ v 1))

/-- Contract chains of out-degree-1 nodes from a surviving node `v` to a retained node. -/
noncomputable def collapse (G : ParityDAG X) (ρ : AffineRestriction X)
    (v : G.V) (hv : G.NodeSurvives ρ v) : { u : G.V // G.Retained ρ u } := by
  classical
  exact
    if hs : G.isSink v = true then
      ⟨v, hv, Or.inl hs⟩
    else
      have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
      if hboth : G.EdgeSurvives ρ v 0 ∧ G.EdgeSurvives ρ v 1 then
        ⟨v, hv, Or.inr hboth⟩
      else if h0 : G.EdgeSurvives ρ v 0 then
        have hlt0 : G.topo (G.child v 0) < G.topo v := G.topo_child v 0 hns
        G.collapse ρ (G.child v 0) h0.2.2
      else
        have h1 : G.EdgeSurvives ρ v 1 :=
          (G.exists_edgeSurvives_of_nodeSurvives ρ hns hv).resolve_left h0
        have hlt1 : G.topo (G.child v 1) < G.topo v := G.topo_child v 1 hns
        G.collapse ρ (G.child v 1) h1.2.2
termination_by G.topo v

/-- `collapse` never increases `topo`. -/
theorem topo_collapse_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (v : G.V) (hv : G.NodeSurvives ρ v) :
    G.topo (G.collapse ρ v hv).1 ≤ G.topo v := by
  unfold collapse
  split_ifs with hs hboth h0
  · exact le_rfl
  · exact le_rfl
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    exact (G.topo_collapse_le ρ (G.child v 0) h0.2.2).trans (Nat.le_of_lt (G.topo_child v 0 hns))
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    have h1 := (G.exists_edgeSurvives_of_nodeSurvives ρ hns hv).resolve_left h0
    exact (G.topo_collapse_le ρ (G.child v 1) h1.2.2).trans (Nat.le_of_lt (G.topo_child v 1 hns))
termination_by G.topo v
decreasing_by
  all_goals exact G.topo_child v _ (Bool.eq_false_iff.2 hs)

/-- `collapse` never increases `depthFrom`. -/
theorem depthFrom_collapse_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (v : G.V) (hv : G.NodeSurvives ρ v) :
    G.depthFrom (G.collapse ρ v hv).1 ≤ G.depthFrom v := by
  unfold collapse
  split_ifs with hs hboth h0
  · exact le_rfl
  · exact le_rfl
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    exact (G.depthFrom_collapse_le ρ (G.child v 0) h0.2.2).trans
      (Nat.le_of_lt (G.depthFrom_child_lt hns 0))
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    have h1 := (G.exists_edgeSurvives_of_nodeSurvives ρ hns hv).resolve_left h0
    exact (G.depthFrom_collapse_le ρ (G.child v 1) h1.2.2).trans
      (Nat.le_of_lt (G.depthFrom_child_lt hns 1))
termination_by G.topo v
decreasing_by
  all_goals exact G.topo_child v _ (Bool.eq_false_iff.2 hs)

/-- Semantic implication across `collapse`: `Φ_v|_ρ ⊨ Φ_{collapse v}|_ρ`. -/
theorem applySys_implies_collapse (G : ParityDAG X) (ρ : AffineRestriction X)
    (v : G.V) (hv : G.NodeSurvives ρ v) :
    (ρ.applySys (G.sys v)).Implies (ρ.applySys (G.sys (G.collapse ρ v hv).1)) := by
  unfold collapse
  split_ifs with hs hboth h0
  · exact LinSys.Implies.refl _
  · exact LinSys.Implies.refl _
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    have hnot1 : ¬ G.EdgeSurvives ρ v (0 + 1) := by
      simpa using fun h1 => hboth ⟨h0, h1⟩
    exact LinSys.Implies.trans (G.applySys_implies_child_of_not_other ρ hns 0 hnot1)
      (G.applySys_implies_collapse ρ (G.child v 0) h0.2.2)
  · have hns : G.isSink v = false := Bool.eq_false_iff.2 hs
    have h1 := (G.exists_edgeSurvives_of_nodeSurvives ρ hns hv).resolve_left h0
    have hnot0 : ¬ G.EdgeSurvives ρ v (1 + 1) := by
      simpa using h0
    exact LinSys.Implies.trans (G.applySys_implies_child_of_not_other ρ hns 1 hnot0)
      (G.applySys_implies_collapse ρ (G.child v 1) h1.2.2)
termination_by G.topo v
decreasing_by
  all_goals exact G.topo_child v _ (Bool.eq_false_iff.2 hs)

/-- Restricted parity decision DAG `G|_ρ` assuming `Φ_{src}|_ρ` is identically true. -/
noncomputable def restrict (G : ParityDAG X) (ρ : AffineRestriction X)
    (hsrc : ∀ x : X → ZMod 2, (ρ.applySys (G.sys G.src)).Satisfies x) : ParityDAG X := by
  classical
  have hsrc_surv : G.NodeSurvives ρ G.src := ⟨0, hsrc 0⟩
  let root := G.collapse ρ G.src hsrc_surv
  have hroot_valid : ∀ x : X → ZMod 2, (ρ.applySys (G.sys root.1)).Satisfies x :=
    fun x => G.applySys_implies_collapse ρ G.src hsrc_surv x (hsrc x)
  exact
    { V := { u : G.V // G.Retained ρ u }
      src := root
      isSink := fun u => G.isSink u.1
      sys := fun u => if u = root then [] else ρ.applySys (G.sys u.1)
      query := fun u => (ρ.applyForm (G.query u.1)).1
      child := fun u β =>
        if hs : G.isSink u.1 = false then
          let α := β + (ρ.applyForm (G.query u.1)).2
          have hboth : G.EdgeSurvives ρ u.1 0 ∧ G.EdgeSurvives ρ u.1 1 :=
            u.2.2.resolve_left (by simp [hs])
          have hsurv : G.NodeSurvives ρ (G.child u.1 α) := by
            rcases zmod2_eq_zero_or_one α with h0 | h1
            · rw [h0]; exact hboth.1.2.2
            · rw [h1]; exact hboth.2.2.2
          G.collapse ρ (G.child u.1 α) hsurv
        else
          u
      topo := fun u => G.topo u.1
      topo_child := fun u β hu => by
        dsimp only at hu ⊢
        simp only [hu, ↓reduceDIte]
        exact (G.topo_collapse_le ρ _ _).trans_lt (G.topo_child u.1 _ hu)
      edge_implies := fun u β hu => by
        dsimp only at hu ⊢
        simp only [hu, ↓reduceDIte]
        intro x hx
        rw [LinSys.satisfies_cons_iff] at hx
        have hu_sat : (ρ.applySys (G.sys u.1)).Satisfies x := by
          split_ifs at hx with hroot
          · subst hroot; exact hroot_valid x
          · exact hx.2
        have hqu : evalForm (G.query u.1) (ρ.extend x) =
            β + (ρ.applyForm (G.query u.1)).2 := by
          rw [← AffineRestriction.evalAff_applyForm, evalAff_eq]
          have h1 : evalForm (ρ.applyForm (G.query u.1)).1 x = β := hx.1
          rw [h1]
        have hchild : (ρ.applySys (G.sys (G.child u.1 (β +
          (ρ.applyForm (G.query u.1)).2)))).Satisfies
            x := by
          rw [AffineRestriction.satisfies_applySys_iff]
          exact G.edge_implies u.1 _ hu (ρ.extend x)
            (LinSys.satisfies_cons_iff.2 ⟨hqu,
              (AffineRestriction.satisfies_applySys_iff ρ _ x).1 hu_sat⟩)
        have hcol := G.applySys_implies_collapse ρ _ ⟨x, hchild⟩ x hchild
        split_ifs
        · exact LinSys.satisfies_nil x
        · exact hcol }

/-- `G.restrict ρ hsrc` has size at most `G.size`. -/
theorem size_restrict_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (hsrc : ∀ x, (ρ.applySys (G.sys G.src)).Satisfies x) :
    (G.restrict ρ hsrc).size ≤ G.size := by
  classical
  rw [ParityDAG.size_eq_card, ParityDAG.size_eq_card]
  have h1 : Fintype.card (G.restrict ρ hsrc).V = Fintype.card { u : G.V // G.Retained ρ u } :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1]
  exact Fintype.card_subtype_le (G.Retained ρ)

/-- Every finset `D` of nodes falsified by `ρ` reduces the size of `G|_ρ` by at least `#D`. -/
theorem size_restrict_add_falsified_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (hsrc : ∀ x, (ρ.applySys (G.sys G.src)).Satisfies x)
    (D : Finset G.V) (hD : ∀ v ∈ D, ¬ G.NodeSurvives ρ v) :
    (G.restrict ρ hsrc).size + D.card ≤ G.size := by
  classical
  let R : Finset G.V := Finset.univ.filter (G.Retained ρ)
  have hcardR : (G.restrict ρ hsrc).size = R.card := by
    rw [ParityDAG.size_eq_card]
    have h1 : Fintype.card (G.restrict ρ hsrc).V = Fintype.card { u : G.V // G.Retained ρ u } :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, Fintype.card_subtype]
  have hdisj : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro v hvR hvD
    exact hD v hvD (Finset.mem_filter.1 hvR).2.1
  rw [hcardR, ← Finset.card_union_of_disjoint hdisj, ParityDAG.size_eq_card]
  exact Finset.card_le_univ (R ∪ D)

/-- `depthFrom` in `G.restrict ρ hsrc` is bounded by `depthFrom` in `G`. -/
private theorem depthFrom_restrict_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (hsrc : ∀ x, (ρ.applySys (G.sys G.src)).Satisfies x)
    (u : (G.restrict ρ hsrc).V) :
    (G.restrict ρ hsrc).depthFrom u ≤ G.depthFrom u.1 := by
  by_cases hns : (G.restrict ρ hsrc).isSink u = false
  · rw [ParityDAG.depthFrom_of_isSink_false _ hns]
    have hnsG : G.isSink u.1 = false := hns
    have hc0 := G.depthFrom_restrict_le ρ hsrc ((G.restrict ρ hsrc).child u 0)
    have hc1 := G.depthFrom_restrict_le ρ hsrc ((G.restrict ρ hsrc).child u 1)
    have hstep (β : ZMod 2) : G.depthFrom ((G.restrict ρ hsrc).child u β).1 < G.depthFrom u.1 := by
      have hboth : G.EdgeSurvives ρ u.1 0 ∧ G.EdgeSurvives ρ u.1 1 :=
        u.2.2.resolve_left (by simp [hnsG])
      have hsurv : G.NodeSurvives ρ (G.child u.1 (β + (ρ.applyForm (G.query u.1)).2)) := by
        rcases zmod2_eq_zero_or_one (β + (ρ.applyForm (G.query u.1)).2) with h0 | h1
        · rw [h0]; exact hboth.1.2.2
        · rw [h1]; exact hboth.2.2.2
      have heq : ((G.restrict ρ hsrc).child u β).1 =
          (G.collapse ρ (G.child u.1 (β + (ρ.applyForm (G.query u.1)).2)) hsurv).1 := by
        simp [restrict, hnsG]
      rw [heq]
      exact (G.depthFrom_collapse_le ρ _ hsurv).trans_lt (G.depthFrom_child_lt hnsG _)
    have h0 := hstep 0
    have h1 := hstep 1
    omega
  · have ht : (G.restrict ρ hsrc).isSink u = true := Bool.eq_true_of_not_eq_false hns
    rw [ParityDAG.depthFrom_sink _ ht]
    exact Nat.zero_le _
termination_by G.topo u.1
decreasing_by
  all_goals exact (G.restrict ρ hsrc).topo_child u _ hns

/-- `G.restrict ρ hsrc` has depth at most `G.depth`. -/
theorem depth_restrict_le (G : ParityDAG X) (ρ : AffineRestriction X)
    (hsrc : ∀ x, (ρ.applySys (G.sys G.src)).Satisfies x) :
    (G.restrict ρ hsrc).depth ≤ G.depth := by
  calc
    (G.restrict ρ hsrc).depth = (G.restrict ρ hsrc).depthFrom (G.restrict ρ hsrc).src :=
      ParityDAG.depth_eq_depthFrom _
    _ ≤ G.depthFrom (G.restrict ρ hsrc).src.1 := G.depthFrom_restrict_le ρ hsrc _
    _ ≤ G.depthFrom G.src := G.depthFrom_collapse_le ρ G.src ⟨0, hsrc 0⟩
    _ = G.depth := (ParityDAG.depth_eq_depthFrom G).symm

/-- if every sink of `G` is inconsistent with a clause of `φ`, `ρ` satisfies `G.sys G.src`, `τ` is a
plain sub-restriction of `ρ` (agreeing with `ρ` on its domain), every clause of `φ.restrictBy τ`
contains some clause of `ψ`, and `ψ` avoids `ρ.support \ partialDom τ`, then `G|_ρ` refutes `ψ`. -/
theorem refutes_restrict_of_sinks (G : ParityDAG X) {φ ψ : CNF X}
    (hsinks : ∀ v : G.V, G.isSink v = true →
      ∃ c ∈ φ, ∀ x : X → ZMod 2, (G.sys v).Satisfies x →
        c.eval (fun i => f2ToBool (x i)) = false)
    (ρ : AffineRestriction X)
    (hsrc : ∀ x : X → ZMod 2, (ρ.applySys (G.sys G.src)).Satisfies x)
    (τ : X → Option Bool)
    (hτ_agree : ∀ i b, τ i = some b → ρ.assign i = some (0, boolToF2 b))
    (hsub : ∀ c ∈ φ.restrictBy τ, ∃ d ∈ ψ, ∀ l ∈ d, l ∈ c)
    (havoid : ∀ d ∈ ψ, ∀ l ∈ d, ρ.assign l.1 = none) :
    (G.restrict ρ hsrc).Refutes ψ := by
  have hroot_valid : ∀ x : X → ZMod 2,
      (ρ.applySys (G.sys (G.restrict ρ hsrc).src.1)).Satisfies x :=
    fun x => G.applySys_implies_collapse ρ G.src ⟨0, hsrc 0⟩ x (hsrc x)
  refine ⟨?_, ?_⟩
  · simp [restrict]
  · intro u hu
    have hu_sink : G.isSink u.1 = true := hu
    obtain ⟨c, hcφ, hcincon⟩ := hsinks u.1 hu_sink
 -- `τ` cannot satisfy any literal of `c`, because `Φ_u|_ρ` is satisfiable.
    have hnsat : ∀ l ∈ c, τ l.1 ≠ some l.2 := by
      intro l hl hτl
      obtain ⟨x₀, hx₀⟩ := u.2.1
      rw [AffineRestriction.satisfies_applySys_iff] at hx₀
      have hf := hcincon (ρ.extend x₀) hx₀
      have hl_val : f2ToBool (ρ.extend x₀ l.1) = l.2 := by
        rw [AffineRestriction.extend_of_some ρ x₀ (hτ_agree l.1 l.2 hτl)]
        simp [evalAff_eq]
      have htrue : c.eval (fun i => f2ToBool (ρ.extend x₀ i)) = true :=
        (Clause.eval_eq_true_iff _ c).2 ⟨l, hl, hl_val⟩
      simp [htrue] at hf
    have hc'mem : c.filter (fun l => decide (τ l.1 = none)) ∈ φ.restrictBy τ :=
      CNF.mem_restrictBy.2 ⟨c, hcφ, hnsat, rfl⟩
    obtain ⟨d, hdψ, hdsub⟩ := hsub _ hc'mem
    refine ⟨d, hdψ, fun x hx => ?_⟩
    have hu_sat : (ρ.applySys (G.sys u.1)).Satisfies x := by
      dsimp only [restrict] at hx
      split_ifs at hx with hroot
      · rw [hroot]; exact hroot_valid x
      · exact hx
    rw [AffineRestriction.satisfies_applySys_iff] at hu_sat
    have hcf : c.eval (fun i => f2ToBool (ρ.extend x i)) = false := hcincon (ρ.extend x) hu_sat
    rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff] at hcf ⊢
    rintro ⟨l, hld, hlx⟩
    have hlc : l ∈ c := (List.mem_filter.1 (hdsub l hld)).1
    have hnone : ρ.assign l.1 = none := havoid d hdψ l hld
    have heq : ρ.extend x l.1 = x l.1 := AffineRestriction.extend_of_none ρ x hnone
    exact hcf ⟨l, hlc, by rw [heq, hlx]⟩

/-- if `G` refutes `φ` and `ρ = ρ₁ ∪ ρ₂` with `ρ₁` plain (represented by
`τ`), every clause of `φ|_τ` contains a clause of `ψ`, and `ψ` avoids the support of `ρ`, then
`G|_ρ` refutes `ψ`. -/
theorem refutes_restrict {G : ParityDAG X} {φ ψ : CNF X}
    (hG : G.Refutes φ) (ρ : AffineRestriction X)
    (τ : X → Option Bool)
    (hτ_agree : ∀ i b, τ i = some b → ρ.assign i = some (0, boolToF2 b))
    (hsub : ∀ c ∈ φ.restrictBy τ, ∃ d ∈ ψ, ∀ l ∈ d, l ∈ c)
    (havoid : ∀ d ∈ ψ, ∀ l ∈ d, ρ.assign l.1 = none) :
    (G.restrict ρ (fun x => (AffineRestriction.satisfies_applySys_iff ρ _ x).2
      (by rw [hG.1]; exact LinSys.satisfies_nil _))).Refutes ψ :=
  G.refutes_restrict_of_sinks hG.2 ρ
    (fun x => (AffineRestriction.satisfies_applySys_iff ρ _ x).2
      (by rw [hG.1]; exact LinSys.satisfies_nil _)) τ hτ_agree hsub havoid

end ParityDAG

/-! ### Restricting lifted CNF formulas -/

section LiftRestrict

variable {m ℓ : ℕ} {g : Gadget ℓ}

/-- Restricting a non-tautological CNF for `g^a` by a partial assignment that forces `g = a`
eliminates every clause. -/
private theorem restrictBy_gadgetCNF_of_forces_eq (gc : GadgetCNF g) (a : Bool)
    (τ : Fin ℓ → Option Bool)
    (hforce : ∀ z : Fin ℓ → Bool, (∀ j b, τ j = some b → z j = b) → g z = a) :
    (gc.cnf a).restrictBy τ = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  obtain ⟨d, hd, hnsat, _⟩ := CNF.mem_restrictBy.1 hc
 -- Build an assignment `z` extending `τ` that falsifies every remaining literal of `d`.
  let z : Fin ℓ → Bool := fun j =>
    match τ j with
    | some b => b
    | none => decide ((j, false) ∈ d)
  have hz_ext : ∀ j b, τ j = some b → z j = b := fun j b h => by simp [z, h]
  have hgz : g z = a := hforce z hz_ext
  have hdeval : d.eval z = true := by
    have hev := gc.eval_cnf a z
    rw [hgz, beq_self_eq_true] at hev
    exact (CNF.eval_eq_true_iff z (gc.cnf a)).1 hev d hd
  obtain ⟨⟨j, b⟩, hjb, hzb⟩ := (Clause.eval_eq_true_iff z d).1 hdeval
  cases hτj : τ j with
  | some b' =>
    have hb' : b' = b := by simpa [z, hτj] using hzb
    exact hnsat (j, b) hjb (hb' ▸ hτj)
  | none =>
    cases b
    · simp only [z, hτj, decide_eq_false_iff_not] at hzb
      exact hzb hjb
    · simp only [z, hτj, decide_eq_true_eq] at hzb
      exact gc.noTaut a d hd j ⟨hjb, hzb⟩

/-- Helper: every clause of `(cnfOr φ₁ φ₂).restrictBy τ` is of the form `c₁' ++ c₂'` with
`c₁' ∈ φ₁.restrictBy τ` and `c₂' ∈ φ₂.restrictBy τ`. -/
private theorem mem_restrictBy_cnfOr {V : Type*} {φ₁ φ₂ : CNF V} {τ : V → Option Bool}
    {c : Clause V} :
    c ∈ (cnfOr φ₁ φ₂).restrictBy τ ↔
      ∃ c₁ ∈ φ₁.restrictBy τ, ∃ c₂ ∈ φ₂.restrictBy τ, c = c₁ ++ c₂ := by
  simp only [CNF.mem_restrictBy, mem_cnfOr]
  constructor
  · rintro ⟨d, ⟨d₁, hd₁, d₂, hd₂, rfl⟩, hnsat, rfl⟩
    refine ⟨d₁.filter (fun l => decide (τ l.1 = none)),
      ⟨d₁, hd₁, fun l hl => hnsat l (List.mem_append_left _ hl), rfl⟩,
      d₂.filter (fun l => decide (τ l.1 = none)),
      ⟨d₂, hd₂, fun l hl => hnsat l (List.mem_append_right _ hl), rfl⟩,
      List.filter_append d₁ d₂⟩
  · rintro ⟨_, ⟨d₁, hd₁, hn₁, rfl⟩, _, ⟨d₂, hd₂, hn₂, rfl⟩, rfl⟩
    exact ⟨d₁ ++ d₂, ⟨d₁, hd₁, d₂, hd₂, rfl⟩, fun l hl =>
      (List.mem_append.1 hl).elim (hn₁ l) (hn₂ l), List.filter_append d₁ d₂⟩

/-- Helper: if `φ.restrictBy τ` is empty, then `(cnfOr φ ψ).restrictBy τ` is empty. -/
private theorem restrictBy_cnfOr_of_left_nil {V : Type*} {φ ψ : CNF V} {τ : V → Option Bool}
    (h : φ.restrictBy τ = []) : (cnfOr φ ψ).restrictBy τ = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  obtain ⟨c₁, hc₁, _, _, _⟩ := mem_restrictBy_cnfOr.1 hc
  simp [h] at hc₁

/-- Helper: `φ.restrictBy τ = φ` when `τ` is `none` on all variables of `φ`. -/
private theorem restrictBy_eq_self_of_none {V : Type*} {φ : CNF V} {τ : V → Option Bool}
    (h : ∀ c ∈ φ, ∀ l ∈ c, τ l.1 = none) : φ.restrictBy τ = φ := by
  unfold CNF.restrictBy
  have h1 : φ.filter (fun c => decide (∀ l ∈ c, τ l.1 ≠ some l.2)) = φ :=
    List.filter_eq_self.2 fun c hc => decide_eq_true fun l hl => by simp [h c hc l hl]
  rw [h1]
  have h2 : φ.map (fun c => c.filter fun l => decide (τ l.1 = none)) = φ.map id :=
    List.map_congr_left fun c hc => List.filter_eq_self.2 fun l hl => decide_eq_true (h c hc l hl)
  rwa [List.map_id] at h2

/-- if a partial assignment `τ` on lifted variables
`Fin m × Fin ℓ` is supported only on blocks in `partialDom σ` and forces `g` to `σ i` on every
block `i ∈ partialDom σ`, then `(φ ∘ g)|_τ` is semantically equivalent to `(φ|_σ) ∘ g` and every
clause of `(φ ∘ g)|_τ` contains a clause of `(φ|_σ) ∘ g`. -/
theorem liftCNF_restrictBy_blocks (gc : GadgetCNF g) (φ : CNF (Fin m))
    (τ : Fin m × Fin ℓ → Option Bool) (σ : Fin m → Option Bool)
    (hsupp : ∀ i j, σ i = none → τ (i, j) = none)
    (hforce : ∀ i a, σ i = some a → ForcesBlock g τ i a) :
    (∀ x : Fin m × Fin ℓ → Bool,
      ((liftCNF gc φ).restrictBy τ).eval x = (liftCNF gc (φ.restrictBy σ)).eval x) ∧
    (∀ c ∈ (liftCNF gc φ).restrictBy τ,
      ∃ d ∈ liftCNF gc (φ.restrictBy σ), ∀ l ∈ d, l ∈ c) := by
 -- First establish clause-level containment and equivalence for a single clause `C`.
  have hclause : ∀ (C : Clause (Fin m)),
      (∀ x : Fin m × Fin ℓ → Bool,
        ((liftClause gc C).restrictBy τ).eval x =
          if ∀ l ∈ C, σ l.1 ≠ some l.2 then
            (liftClause gc (C.filter fun l => decide (σ l.1 = none))).eval x
          else true) ∧
      (∀ c ∈ (liftClause gc C).restrictBy τ,
        (∀ l ∈ C, σ l.1 ≠ some l.2) ∧
        ∃ d ∈ liftClause gc (C.filter fun l => decide (σ l.1 = none)), ∀ l ∈ d, l ∈ c) := by
    intro C
    induction C with
    | nil =>
      refine ⟨fun x => by simp [liftClause_nil, CNF.restrictBy], fun c hc => ?_⟩
      simp only [liftClause_nil, CNF.mem_restrictBy, List.mem_singleton] at hc
      obtain ⟨_, rfl, _, rfl⟩ := hc
      exact ⟨by simp, [], by simp [liftClause_nil], by simp⟩
    | cons lit rest ih =>
      obtain ⟨ih_eval, ih_sub⟩ := ih
      let headCNF : CNF (Fin m × Fin ℓ) := (gc.cnf lit.2).relabel (fun j => (lit.1, j))
      have hhead_eval : ∀ x : Fin m × Fin ℓ → Bool,
          (headCNF.restrictBy τ).eval x =
            match σ lit.1 with
            | none => (g (fun j => x (lit.1, j)) == lit.2)
            | some a => (a == lit.2) := by
        intro x
        cases hσ : σ lit.1 with
        | none =>
          have hnone : ∀ c ∈ headCNF, ∀ l ∈ c, τ l.1 = none := by
            intro c hc l hl
            obtain ⟨c₀, _, rfl⟩ := List.mem_map.1 hc
            obtain ⟨l₀, _, rfl⟩ := List.mem_map.1 hl
            exact hsupp lit.1 l₀.1 hσ
          rw [restrictBy_eq_self_of_none hnone]
          simp [headCNF, Function.comp_def, gc.eval_cnf]
        | some a =>
          let x' : Fin m × Fin ℓ → Bool := fun p =>
            match τ p with
            | some b => b
            | none => x p
          have hx' : ∀ p b, τ p = some b → x' p = b := fun p b hp => by simp [x', hp]
          have heq1 : (headCNF.restrictBy τ).eval x = (headCNF.restrictBy τ).eval x' := by
            refine CNF.eval_congr fun p hp => ?_
            obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hp
            have hpn : τ p = none := CNF.eq_none_of_mem_restrictBy hc hb
            simp [x', hpn]
          rw [heq1, CNF.eval_restrictBy hx']
          simp only [headCNF, CNF.eval_relabel, Function.comp_def, gc.eval_cnf]
          have hgx' : g (fun j => x' (lit.1, j)) = a :=
            hforce lit.1 a hσ (fun j => x' (lit.1, j)) (fun j b h => hx' (lit.1, j) b h)
          rw [hgx']
      have hhead_nil : ∀ a, σ lit.1 = some a → a = lit.2 → headCNF.restrictBy τ = [] := by
        intro a hσ ha
        subst ha
        have hnil := restrictBy_gadgetCNF_of_forces_eq gc lit.2 (fun j => τ (lit.1, j))
          (hforce lit.1 lit.2 hσ)
        rw [List.eq_nil_iff_forall_not_mem] at hnil ⊢
        intro c hc
        obtain ⟨d, hd, hns, rfl⟩ := CNF.mem_restrictBy.1 hc
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
        refine hnil (d₀.filter fun l => decide (τ (lit.1, l.1) = none)) ?_
        refine CNF.mem_restrictBy.2 ⟨d₀, hd₀, fun l hl => ?_, rfl⟩
        exact hns ((lit.1, l.1), l.2) (List.mem_map.2 ⟨l, hl, rfl⟩)
      have hhead_same : σ lit.1 = none → headCNF.restrictBy τ = headCNF := fun hσ =>
        restrictBy_eq_self_of_none fun c hc l hl => by
          obtain ⟨c₀, _, rfl⟩ := List.mem_map.1 hc
          obtain ⟨l₀, _, rfl⟩ := List.mem_map.1 hl
          exact hsupp lit.1 l₀.1 hσ
      constructor
      · intro x
        have hev_or : ((liftClause gc (lit :: rest)).restrictBy τ).eval x =
            ((headCNF.restrictBy τ).eval x || ((liftClause gc rest).restrictBy τ).eval x) := by
          rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, Bool.or_eq_true, CNF.eval_eq_true_iff,
            CNF.eval_eq_true_iff]
          simp only [liftClause_cons, mem_restrictBy_cnfOr]
          constructor
          · intro h
            by_cases h1 : ∀ c₁ ∈ headCNF.restrictBy τ, c₁.eval x = true
            · exact Or.inl h1
            · push Not at h1
              obtain ⟨c₁, hc₁, hne₁⟩ := h1
              refine Or.inr fun c₂ hc₂ => ?_
              have h12 := h (c₁ ++ c₂) ⟨c₁, hc₁, c₂, hc₂, rfl⟩
              rw [Clause.eval_eq_true_iff] at h12
              obtain ⟨l, hl, hlx⟩ := h12
              rcases List.mem_append.1 hl with hl₁ | hl₂
              · exact absurd ((Clause.eval_eq_true_iff x c₁).2 ⟨l, hl₁, hlx⟩) hne₁
              · exact (Clause.eval_eq_true_iff x c₂).2 ⟨l, hl₂, hlx⟩
          · rintro (h1 | h2) c ⟨c₁, hc₁, c₂, hc₂, rfl⟩
            · rw [Clause.eval_eq_true_iff]
              obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c₁).1 (h1 c₁ hc₁)
              exact ⟨l, List.mem_append_left _ hl, hlx⟩
            · rw [Clause.eval_eq_true_iff]
              obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c₂).1 (h2 c₂ hc₂)
              exact ⟨l, List.mem_append_right _ hl, hlx⟩
        rw [hev_or, hhead_eval, ih_eval]
        cases hσ : σ lit.1 with
        | none =>
          dsimp only
          by_cases hrest : ∀ l ∈ rest, σ l.1 ≠ some l.2
          · have hall : ∀ l ∈ lit :: rest, σ l.1 ≠ some l.2 := by
              intro l hl
              rcases List.mem_cons.1 hl with rfl | hl
              · simp [hσ]
              · exact hrest l hl
            rw [ite_eq_left_iff.2 (fun h => absurd hrest h),
              ite_eq_left_iff.2 (fun h => absurd hall h)]
            simp only [List.filter_cons, hσ, decide_true, ↓reduceIte, eval_liftClause,
              Clause.eval_cons, Literal.eval]
          · have hall : ¬ ∀ l ∈ lit :: rest, σ l.1 ≠ some l.2 := fun h =>
              hrest fun l hl => h l (List.mem_cons_of_mem _ hl)
            rw [ite_eq_right_iff.2 (fun h => absurd h hrest),
              ite_eq_right_iff.2 (fun h => absurd h hall), Bool.or_true]
        | some a =>
          dsimp only
          by_cases hal : a = lit.2
          · subst hal
            have hall : ¬ ∀ l ∈ lit :: rest, σ l.1 ≠ some l.2 := fun h =>
              h lit List.mem_cons_self hσ
            rw [ite_eq_right_iff.2 (fun h => absurd h hall), beq_self_eq_true, Bool.true_or]
          · have hbeq : (a == lit.2) = false := beq_false_of_ne hal
            have hfilter : (lit :: rest).filter (fun l => decide (σ l.1 = none)) =
                rest.filter (fun l => decide (σ l.1 = none)) := by
              simp [hσ]
            have hall_iff : (∀ l ∈ lit :: rest, σ l.1 ≠ some l.2) ↔
                (∀ l ∈ rest, σ l.1 ≠ some l.2) := by
              constructor
              · intro h l hl; exact h l (List.mem_cons_of_mem _ hl)
              · intro h l hl
                rcases List.mem_cons.1 hl with rfl | hl
                · simp [hσ, hal]
                · exact h l hl
            rw [hbeq, Bool.false_or, hfilter]
            by_cases hrest : ∀ l ∈ rest, σ l.1 ≠ some l.2
            · rw [ite_eq_left_iff.2 (fun h => absurd hrest h),
                ite_eq_left_iff.2 (fun h => absurd (hall_iff.2 hrest) h)]
            · rw [ite_eq_right_iff.2 (fun h => absurd h hrest),
                ite_eq_right_iff.2 (fun h => absurd (hall_iff.1 h) hrest)]
      · intro c hc
        simp only [liftClause_cons, mem_restrictBy_cnfOr] at hc
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
        obtain ⟨hns_rest, d₂, hd₂, hsub₂⟩ := ih_sub c₂ hc₂
        cases hσ : σ lit.1 with
        | none =>
          rw [hhead_same hσ] at hc₁
          refine ⟨fun l hl => ?_, c₁ ++ d₂, ?_, fun l hl => ?_⟩
          · rcases List.mem_cons.1 hl with rfl | hl
            · simp [hσ]
            · exact hns_rest l hl
          · simp only [List.filter_cons, hσ, decide_true, ↓reduceIte, liftClause_cons, mem_cnfOr]
            exact ⟨c₁, hc₁, d₂, hd₂, rfl⟩
          · rcases List.mem_append.1 hl with hl | hl
            · exact List.mem_append_left _ hl
            · exact List.mem_append_right _ (hsub₂ l hl)
        | some a =>
          by_cases hal : a = lit.2
          · rw [hhead_nil a hσ hal] at hc₁
            simp at hc₁
          · refine ⟨fun l hl => ?_, d₂, ?_, fun l hl => List.mem_append_right _ (hsub₂ l hl)⟩
            · rcases List.mem_cons.1 hl with rfl | hl
              · simp [hσ, hal]
              · exact hns_rest l hl
            · simpa [List.filter_cons, hσ] using hd₂
  constructor
  · intro x
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
    constructor
    · intro h d hd
      obtain ⟨C', hC', hdC'⟩ := (mem_liftCNF_iff gc).1 hd
      obtain ⟨C, hCφ, hns, rfl⟩ := CNF.mem_restrictBy.1 hC'
      have hev := (hclause C).1 x
      rw [ite_eq_left_iff.2 (fun h => absurd hns h)] at hev
      have hC_eval : ((liftClause gc C).restrictBy τ).eval x = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        refine h c ?_
        obtain ⟨c₀, hc₀, hns₀, rfl⟩ := CNF.mem_restrictBy.1 hc
        exact CNF.mem_restrictBy.2 ⟨c₀, (mem_liftCNF_iff gc).2 ⟨C, hCφ, hc₀⟩, hns₀, rfl⟩
      rw [hC_eval] at hev
      exact (CNF.eval_eq_true_iff x _).1 hev.symm d hdC'
    · intro h c hc
      obtain ⟨c₀, hc₀, hns₀, rfl⟩ := CNF.mem_restrictBy.1 hc
      obtain ⟨C, hCφ, hc₀C⟩ := (mem_liftCNF_iff gc).1 hc₀
      have hc_mem : c₀.filter (fun l => decide (τ l.1 = none)) ∈ (liftClause gc C).restrictBy τ :=
        CNF.mem_restrictBy.2 ⟨c₀, hc₀C, hns₀, rfl⟩
      obtain ⟨hnsC, d, hd, hsub⟩ := (hclause C).2 _ hc_mem
      have hd_mem : d ∈ liftCNF gc (φ.restrictBy σ) :=
        (mem_liftCNF_iff gc).2 ⟨_, CNF.mem_restrictBy.2 ⟨C, hCφ, hnsC, rfl⟩, hd⟩
      have hdeval := h d hd_mem
      obtain ⟨l, hld, hlx⟩ := (Clause.eval_eq_true_iff x d).1 hdeval
      exact (Clause.eval_eq_true_iff x _).2 ⟨l, hsub l hld, hlx⟩
  · intro c hc
    obtain ⟨c₀, hc₀, hns₀, rfl⟩ := CNF.mem_restrictBy.1 hc
    obtain ⟨C, hCφ, hc₀C⟩ := (mem_liftCNF_iff gc).1 hc₀
    have hc_mem : c₀.filter (fun l => decide (τ l.1 = none)) ∈ (liftClause gc C).restrictBy τ :=
      CNF.mem_restrictBy.2 ⟨c₀, hc₀C, hns₀, rfl⟩
    obtain ⟨hnsC, d, hd, hsub⟩ := (hclause C).2 _ hc_mem
    exact ⟨d, (mem_liftCNF_iff gc).2 ⟨_, CNF.mem_restrictBy.2 ⟨C, hCφ, hnsC, rfl⟩, hd⟩, hsub⟩

/-- restricting `φ ∘ g` on a single block `i` by a partial
assignment `τ` that forces `g = a` on block `i` produces a formula semantically equivalent to
`(φ|_{yᵢ := a}) ∘ g` such that every clause of the former contains a clause of the latter. -/
theorem liftCNF_restrict_block (gc : GadgetCNF g) (φ : CNF (Fin m)) (i : Fin m) (a : Bool)
    (τ : Fin m × Fin ℓ → Option Bool)
    (hsupp : ∀ i' j, i' ≠ i → τ (i', j) = none)
    (hforce : ForcesBlock g τ i a) :
    (∀ x : Fin m × Fin ℓ → Bool,
      ((liftCNF gc φ).restrictBy τ).eval x =
        (liftCNF gc (φ.restrictBy (Function.update emptyPartial i (some a)))).eval x) ∧
    (∀ c ∈ (liftCNF gc φ).restrictBy τ,
      ∃ d ∈ liftCNF gc (φ.restrictBy (Function.update emptyPartial i (some a))), ∀ l ∈ d, l ∈ c) :=
  liftCNF_restrictBy_blocks gc φ τ (Function.update emptyPartial i (some a))
    (fun i' j h => hsupp i' j fun heq => by subst heq; simp at h)
    (fun i' b h => by
      by_cases hi : i' = i
      · subst hi
        simp only [Function.update_self, Option.some.injEq] at h
        exact h ▸ hforce
      · simp [Function.update_of_ne hi, emptyPartial_apply] at h)

end LiftRestrict

/-! ### `H`-good affine restrictions and subgraph restriction -/

section HGood

variable {m ℓ : ℕ}

/-- The plain (constant-valued) part of an affine restriction `σ`: retains only assignments
whose linear part is zero. -/
noncomputable def AffineRestriction.plainPart {X : Type*} (σ : AffineRestriction X) :
    X → Option Bool := by
  classical
  exact fun x => match σ.assign x with
    | some (f, c) => if f = 0 then some (f2ToBool c) else none
    | none => none

/-- `plainPart` agrees with `σ` on its domain. -/
theorem AffineRestriction.plainPart_agree {X : Type*} (σ : AffineRestriction X)
    {x : X} {b : Bool} (h : σ.plainPart x = some b) :
    σ.assign x = some (0, boolToF2 b) := by
  simp only [plainPart] at h
  cases hσ : σ.assign x with
  | none => simp [hσ] at h
  | some a =>
    rcases a with ⟨f, c⟩
    simp only [hσ] at h
    by_cases hf : f = 0
    · subst hf
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp [hf] at h

/-- `plainPart` evaluates to `some b` whenever `assign x = some (0, boolToF2 b)`. -/
theorem AffineRestriction.plainPart_of_assign_zero {X : Type*} (σ : AffineRestriction X)
    {x : X} {b : Bool} (h : σ.assign x = some (0, boolToF2 b)) :
    σ.plainPart x = some b := by
  simp [plainPart, h]

/-- `plainPart` evaluates to `none` whenever `assign x = none`. -/
theorem AffineRestriction.plainPart_of_assign_none {X : Type*} (σ : AffineRestriction X)
    {x : X} (h : σ.assign x = none) : σ.plainPart x = none := by
  simp [plainPart, h]

/-- an affine restriction `σ` on lifted variables `Fin m × Fin ℓ` is
**`H`-good** with induced unlifted partial assignment `ρ` if:
- `σ` is block-respecting and `touchedBlocks σ = partialDom ρ`;
- `ρ ∈ H` (hence `bsize σ = |partialDom ρ| ≤ w`);
- on every touched block `i` (with `ρ i = some a`), at most one variable `j₀` is non-constant
 (principal), and the constant assignments `σ.plainPart` on block `i` already force `g = a`
 regardless of the remaining variable. -/
@[expose] def IsHGoodWith (g : Gadget ℓ) (H : Set (Fin m → Option Bool))
    (σ : AffineRestriction (Fin m × Fin ℓ)) (ρ : Fin m → Option Bool) : Prop :=
  IsBlockRespecting σ ∧
  touchedBlocks σ = partialDom ρ ∧
  ρ ∈ H ∧
  (∀ i a, ρ i = some a →
    ForcesBlock g σ.plainPart i a ∧
    ∃ j₀ : Fin ℓ, ∀ j : Fin ℓ, j ≠ j₀ → (σ.plainPart (i, j)).isSome)

/-- `σ` is `H`-good if there exists an induced `ρ ∈ H` witnessing `IsHGoodWith`. -/
@[expose] def IsHGood (g : Gadget ℓ) (H : Set (Fin m → Option Bool))
    (σ : AffineRestriction (Fin m × Fin ℓ)) : Prop :=
  ∃ ρ, IsHGoodWith g H σ ρ

/-- Any solution `y` of an `H`-good restriction `σ` induces `ρ` on all blocks in `partialDom ρ`. -/
theorem IsHGoodWith.induced_eq {g : Gadget ℓ} {H : Set (Fin m → Option Bool)}
    {σ : AffineRestriction (Fin m × Fin ℓ)} {ρ : Fin m → Option Bool}
    (hσ : IsHGoodWith g H σ ρ) {y : Fin m × Fin ℓ → ZMod 2}
    (hy : σ.toLinSys.Satisfies y) {i : Fin m} {a : Bool} (hi : ρ i = some a) :
    inducedFull g y i = a := by
  rw [inducedFull_apply]
  have hyeq := (AffineRestriction.satisfies_toLinSys_iff σ y).1 hy
  refine (hσ.2.2.2 i a hi).1 (fun j => f2ToBool (y (i, j))) fun j b hjb => ?_
  have hass := σ.plainPart_agree hjb
  have hyij : y (i, j) = boolToF2 b := by
    conv_lhs => rw [hyeq]
    rw [AffineRestriction.extend_of_some σ y hass]
    simp [evalAff_eq]
  rw [hyij, f2ToBool_boolToF2]

/-- The empty affine restriction is `H`-good whenever `emptyPartial ∈ H`. -/
theorem isHGoodWith_empty (g : Gadget ℓ) {H : Set (Fin m → Option Bool)}
    (hH : emptyPartial ∈ H) :
    IsHGoodWith g H AffineRestriction.empty emptyPartial := by
  refine ⟨fun i => Or.inr fun j => AffineRestriction.empty_assign (i, j), ?_, hH,
    fun i a h => by rw [emptyPartial_apply] at h; cases h⟩
  rw [touchedBlocks_empty, partialDom_empty]

/-- let `σ` be an `H`-good affine restriction inducing `ρ ∈ H`, let `G` be a
parity decision DAG refuting `φ ∘ g`, and let `v` be a node of `G` such that `σ ⊨ Φ_v`. Then
`G_v|_σ` refutes `(φ|_ρ) ∘ g`. -/
theorem ParityDAG.refutes_subgraph_restrict {g : Gadget ℓ} (gc : GadgetCNF g)
    {φ : CNF (Fin m)} {H : Set (Fin m → Option Bool)}
    {σ : AffineRestriction (Fin m × Fin ℓ)} {ρ : Fin m → Option Bool}
    (hσ : IsHGoodWith g H σ ρ) {G : ParityDAG (Fin m × Fin ℓ)}
    (hG : G.Refutes (liftCNF gc φ)) (v : G.V)
    (himp : σ.toLinSys.Implies (G.sys v)) :
    ((G.subgraph v).restrict σ
      ((AffineRestriction.toLinSys_implies_iff_applySys_valid σ (G.sys v)).1 himp)).Refutes
      (liftCNF gc (φ.restrictBy ρ)) := by
  have hsupp : ∀ i j, ρ i = none → σ.plainPart (i, j) = none := by
    intro i j hρi
    have hnot : i ∉ touchedBlocks σ := by
      rw [hσ.2.1, mem_partialDom_iff, hρi]
      simp
    have hnone : σ.assign (i, j) = none := by
      by_contra hne
      have his : (σ.assign (i, j)).isSome := Option.isSome_iff_ne_none.2 hne
      exact hnot ((mem_touchedBlocks_iff σ i).2 ⟨j, his⟩)
    simp [AffineRestriction.plainPart, hnone]
  have hforce : ∀ i a, ρ i = some a → ForcesBlock g σ.plainPart i a :=
    fun i a h => (hσ.2.2.2 i a h).1
  have hprop42 := liftCNF_restrictBy_blocks gc φ σ.plainPart ρ hsupp hforce
  refine (G.subgraph v).refutes_restrict_of_sinks hG.2 σ
    ((AffineRestriction.toLinSys_implies_iff_applySys_valid σ (G.sys v)).1 himp)
    σ.plainPart (fun _ _ h => σ.plainPart_agree h) hprop42.2 ?_
  intro d hd l hl
  obtain ⟨C, hC, hdC⟩ := (mem_liftCNF_iff gc).1 hd
 -- Every variable `(i, j)` in `liftClause gc C` has `i` appearing in `C ∈ φ.restrictBy ρ`,
 -- hence `ρ i = none`, hence `i ∉ touchedBlocks σ`, hence `σ.assign (i, j) = none`.
  have hli_in_C : ∃ b : Bool, (l.1.1, b) ∈ C := by
    have hmem_clause : ∀ (C₀ : Clause (Fin m)) (d₀ : Clause (Fin m × Fin ℓ)),
        d₀ ∈ liftClause gc C₀ → ∀ lit ∈ d₀, ∃ b : Bool, (lit.1.1, b) ∈ C₀ := by
      intro C₀
      induction C₀ with
      | nil =>
        intro d₀ hd₀ lit hlit
        simp only [liftClause_nil, List.mem_singleton] at hd₀
        subst hd₀; cases hlit
      | cons l₀ rest ih =>
        intro d₀ hd₀ lit hlit
        simp only [liftClause_cons, mem_cnfOr] at hd₀
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hd₀
        rcases List.mem_append.1 hlit with h1 | h2
        · obtain ⟨c₁, _, rfl⟩ := List.mem_map.1 hd₁
          obtain ⟨l₁, _, rfl⟩ := List.mem_map.1 h1
          exact ⟨l₀.2, List.mem_cons_self⟩
        · obtain ⟨b, hb⟩ := ih d₂ hd₂ lit h2
          exact ⟨b, List.mem_cons_of_mem _ hb⟩
    exact hmem_clause C d hdC l hl
  obtain ⟨b, hb⟩ := hli_in_C
  have hρnone : ρ l.1.1 = none := CNF.eq_none_of_mem_restrictBy hC hb
  have hnot : l.1.1 ∉ touchedBlocks σ := by
    rw [hσ.2.1, mem_partialDom_iff, hρnone]; simp
  by_contra hne
  exact hnot ((mem_touchedBlocks_iff σ _).2 ⟨l.1.2, Option.isSome_iff_ne_none.2 hne⟩)

/-- Helper: extending a partial assignment `τ ∈ H` to a finite set of additional blocks `E`
when `#(partialDom τ ∪ E) ≤ w`. -/
theorem IsGoodSet.exists_extend_finset {φ : CNF (Fin m)} {w : ℕ}
    {H : Set (Fin m → Option Bool)} (hH : IsGoodSet φ w H)
    {τ : Fin m → Option Bool} (hτ : τ ∈ H) (E : Finset (Fin m))
    (hcard : (partialDom τ ∪ E).card ≤ w) :
    ∃ τ' ∈ H, PartialSub τ τ' ∧ partialDom τ' = partialDom τ ∪ E := by
  induction E using Finset.induction_on generalizing τ with
  | empty => exact ⟨τ, hτ, PartialSub.refl τ, by simp⟩
  | @insert i E hiE ih =>
    by_cases hiτ : i ∈ partialDom τ
    · have hunion : partialDom τ ∪ insert i E = partialDom τ ∪ E := by
        ext x; by_cases hx : x = i <;> simp [hx, hiτ]
      rw [hunion] at hcard ⊢
      exact ih hτ hcard
    · have hcard1 : (partialDom τ ∪ E).card ≤ w :=
        (Finset.card_le_card (Finset.union_subset_union_right (Finset.subset_insert i E))).trans
          hcard
      obtain ⟨τ₁, hτ₁H, hsub₁, hdom₁⟩ := ih hτ hcard1
      have hiτ₁ : τ₁ i = none := by
        by_contra hne
        have him : i ∈ partialDom τ₁ :=
          (mem_partialDom_iff τ₁ i).2 (Option.isSome_iff_ne_none.2 hne)
        rw [hdom₁, Finset.mem_union] at him
        exact him.elim hiτ hiE
      have hlt : (partialDom τ₁).card < w := by
        have hnot : i ∉ partialDom τ₁ := by rw [mem_partialDom_iff, hiτ₁]; simp
        have hins : (insert i (partialDom τ₁)).card ≤ w := by
          rw [hdom₁, ← Finset.union_insert]
          exact hcard
        rw [Finset.card_insert_of_notMem hnot] at hins
        omega
      obtain ⟨a, haH⟩ := hH.2.2.2 τ₁ hτ₁H hlt i hiτ₁
      refine ⟨Function.update τ₁ i (some a), haH,
        hsub₁.trans (partialSub_update_of_none hiτ₁ a), ?_⟩
      rw [partialDom_update_some, hdom₁, Finset.union_insert]

/-- let `g` be `1`-stifling, `H` be a set of `w`-good assignments for `φ`,
and `Φ` be a linear system over lifted variables with `rank Φ ≤ w` admitting a solution `x`
whose induced assignment restricted to `Cl(L(Φ))` belongs to `H`. Then `Φ` is satisfied by an
`H`-good affine restriction `σ` of block-size at most `rank Φ`. -/
theorem exists_hGood_satisfies_of_closure_mem {g : Gadget ℓ} (hg : IsOneStifling g)
    {φ : CNF (Fin m)} {w : ℕ} {H : Set (Fin m → Option Bool)} (hH : IsGoodSet φ w H)
    {Φ : LinSys (Fin m × Fin ℓ)} (hrank : Φ.rank ≤ w)
    {x : Fin m × Fin ℓ → ZMod 2} (hx : Φ.Satisfies x)
    (hcl : restrictAssign (inducedFull g x) (closure Φ.forms) ∈ H) :
    ∃ (σ : AffineRestriction (Fin m × Fin ℓ)) (ρ : Fin m → Option Bool),
      IsHGoodWith g H σ ρ ∧ σ.toLinSys.Implies Φ ∧ bsize σ ≤ Φ.rank := by
  classical
  set S := closure Φ.forms
  set V := Φ.spanForms
  set W := V.map (removeBlocksLM S)
  set r := Module.finrank (ZMod 2) W
  have hS_eq : S = closureSubspace V := by
    change closure Φ.forms = closureSubspace Φ.spanForms
    rw [closure_eq_closureSubspace, LinSys.spanForms_eq_span]
  have hsafe : IsSafeSubspace W := by
    change IsSafeSubspace (V.map (removeBlocksLM S))
    rw [hS_eq]
    exact isSafeSubspace_map_closureSubspace V
  obtain ⟨b, piv, hinj, hpiv⟩ := hsafe
  have hcard_le : S.card + r ≤ Φ.rank := by
    have h1 := closure_card_add_finrank_le Φ.forms
    rw [span_removeBlocksSet, ← LinSys.spanForms_eq_span, ← LinSys.rank_eq_finrank] at h1
    exact h1
 -- Every pivot block `(piv t).1` lies outside `S`.
  have hpiv_not_S : ∀ t : Fin r, (piv t).1 ∉ S := fun t htS => by
    obtain ⟨f, _, hfeq⟩ := (b t).2
    have h0 := congrFun hfeq (piv t)
    simp only [removeBlocksLM_apply, removeBlocks_apply_of_mem htS] at h0
    have h1 := hpiv t t
    simp only [↓reduceIte] at h1
    exact one_ne_zero (h1.symm.trans h0.symm)
  let P : Finset (Fin m) := Finset.univ.image fun t : Fin r => (piv t).1
  have hP_card : P.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSP_disj : Disjoint S P := by
    rw [Finset.disjoint_right]
    intro i hiP
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hiP
    exact hpiv_not_S t
 -- Extend `τ₀ = restrictAssign (inducedFull g x) S ∈ H` to `S ∪ P`.
  let τ₀ := restrictAssign (inducedFull g x) S
  have hSP_le : (partialDom τ₀ ∪ P).card ≤ w := by
    rw [partialDom_restrictAssign, Finset.card_union_of_disjoint hSP_disj, hP_card]
    omega
  obtain ⟨ρ, hρH, hτ₀_sub, hρ_dom⟩ := hH.exists_extend_finset hcl P hSP_le
  rw [partialDom_restrictAssign] at hρ_dom
 -- For each `t : Fin r`, pick a stifling assignment on block `(piv t).1` forcing `g = ρ (piv t).1`
 -- regardless of coordinate `(piv t).2`.
  have hstifle : ∀ t : Fin r, ∃ z : Fin ℓ → Bool,
      ∀ y : Fin ℓ → Bool, (∀ j, j ≠ (piv t).2 → y j = z j) →
        g y = (ρ (piv t).1).getD false := fun t =>
    hg.2 (piv t).2 ((ρ (piv t).1).getD false)
  choose zStifle hzStifle using hstifle
 -- First build the plain assignment `cVal` on `(S × Fin ℓ)` and all non-pivot coords of `P`.
  let isPivotVar (p : Fin m × Fin ℓ) : Prop := ∃ t : Fin r, piv t = p
 -- On every block `i ∈ P`, `tOfBlock i` recovers the unique `t : Fin r` with `(piv t).1 = i`.
  have hblock_t : ∀ i : Fin m, i ∈ P → ∃ t : Fin r, (piv t).1 = i := fun i hi => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hi
    exact ⟨t, ht⟩
  let constAssign (p : Fin m × Fin ℓ) : Option (ZMod 2) :=
    if p.1 ∈ S then some (x p)
    else if hp : p.1 ∈ P then
      let t := (hblock_t p.1 hp).choose
      if p.2 = (piv t).2 then none else some (boolToF2 (zStifle t p.2))
    else none
 -- Lift each basis form `b t ∈ W` back to an equation `(g_t, a_t) ∈ Φ.spanEqs` so
 -- `removeBlocks S g_t = b t` and `evalForm g_t x = a_t`.
  have hlift_eq : ∀ t : Fin r, ∃ (g_t : LinForm (Fin m × Fin ℓ)) (a_t : ZMod 2),
      (g_t, a_t) ∈ Φ.spanEqs ∧ removeBlocks S g_t = (b t).1 := fun t => by
    obtain ⟨f, hfV, hfeq⟩ := (b t).2
    change f ∈ Φ.spanForms at hfV
    rw [← LinSys.map_fst_spanEqs Φ] at hfV
    obtain ⟨⟨g_t, a_t⟩, hmem, hfg⟩ := hfV
    dsimp at hfg
    subst hfg
    rw [removeBlocksLM_apply] at hfeq
    exact ⟨g_t, a_t, hmem, hfeq⟩
  choose gLift aLift hgLift_mem hgLift_rem using hlift_eq
 -- Define the affine form assigned to pivot `piv t`:
 -- Since `gLift t (piv s) = δ_{t, s}`, solving `evalForm (gLift t) y = aLift t` for `y (piv t)`
 -- after substituting `constAssign` gives an affine form supported strictly outside `S ∪ P`.
  let pivForm (t : Fin r) : AffForm (Fin m × Fin ℓ) :=
    (fun q => if q.1 ∈ S ∪ P then 0 else gLift t q,
     aLift t + ∑ q : Fin m × Fin ℓ, match constAssign q with
       | some c => gLift t q * c
       | none => 0)
 -- Build the full affine restriction `σ` supported on `(S ∪ P) × Fin ℓ`.
  let σ : AffineRestriction (Fin m × Fin ℓ) :=
    { assign := fun p =>
        match constAssign p with
        | some c => some (0, c)
        | none =>
          if hp : p.1 ∈ P then
            let t := (hblock_t p.1 hp).choose
            if p.2 = (piv t).2 then some (pivForm t) else none
          else none
      indep := fun p a ha q hq => by
 -- Any `q` with `σ.assign q ≠ none` satisfies `q.1 ∈ S ∪ P`.
        have hqSP : q.1 ∈ S ∪ P := by
          by_contra hnot
          have hqS : q.1 ∉ S := fun h => hnot (Finset.mem_union_left _ h)
          have hqP : q.1 ∉ P := fun h => hnot (Finset.mem_union_right _ h)
          have hc : constAssign q = none := by simp [constAssign, hqS, hqP]
          simp [hc, hqP] at hq
        cases hc : constAssign p with
        | some c =>
          simp only [hc, Option.some.injEq] at ha
          subst ha; rfl
        | none =>
          simp only [hc] at ha
          split_ifs at ha with hp hp2
          · simp only [Option.some.injEq] at ha
            subst ha
            simp [pivForm, hqSP] }
 -- Helper facts about `σ` on blocks `S`, `P`, and `(S ∪ P)ᶜ`.
  have hσ_of_S : ∀ i j, i ∈ S → σ.assign (i, j) = some (0, x (i, j)) := fun i j hiS => by
    simp [σ, constAssign, hiS]
  have hσ_piv : ∀ t : Fin r, σ.assign (piv t) = some (pivForm t) := fun t => by
    have htP : (piv t).1 ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have htS : (piv t).1 ∉ S := hpiv_not_S t
    have hch : (hblock_t (piv t).1 htP).choose = t := hinj (hblock_t (piv t).1 htP).choose_spec
    have hc : constAssign (piv t) = none := by simp [constAssign, htS, htP, hch]
    simp [σ, hc, htP, hch]
  have hσ_nonpiv_P : ∀ t : Fin r, ∀ j : Fin ℓ, j ≠ (piv t).2 →
      σ.assign ((piv t).1, j) = some (0, boolToF2 (zStifle t j)) := fun t j hj => by
    have htP : (piv t).1 ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have htS : (piv t).1 ∉ S := hpiv_not_S t
    have hch : (hblock_t (piv t).1 htP).choose = t := hinj (hblock_t (piv t).1 htP).choose_spec
    simp [σ, constAssign, htS, htP, hch, hj]
  have hσ_none : ∀ i j, i ∉ S ∪ P → σ.assign (i, j) = none := fun i j hi => by
    have hiS : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
    have hiP : i ∉ P := fun h => hi (Finset.mem_union_right _ h)
    simp [σ, constAssign, hiS, hiP]
 -- Verify `touchedBlocks σ = S ∪ P = partialDom ρ` and `IsBlockRespecting σ`.
  have hblock : IsBlockRespecting σ := by
    intro i
    by_cases hiS : i ∈ S
    · exact Or.inl fun j => by simp [hσ_of_S i j hiS]
    · by_cases hiP : i ∈ P
      · obtain ⟨t, rfl⟩ := hblock_t i hiP
        refine Or.inl fun j => ?_
        by_cases hj : j = (piv t).2
        · subst hj
          have h1 := hσ_piv t
          simp [h1]
        · simp [hσ_nonpiv_P t j hj]
      · exact Or.inr fun j => hσ_none i j (by simp [hiS, hiP])
  have htouched : touchedBlocks σ = partialDom ρ := by
    rw [hρ_dom]
    ext i
    simp only [mem_touchedBlocks_iff, Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      by_contra hnot
      rw [hσ_none i j (by simpa [Finset.mem_union] using hnot)] at hj
      simp at hj
    · intro hi
      have hj0 : Fin ℓ := ⟨0, hg.1⟩
      rcases hi with hiS | hiP
      · exact ⟨hj0, by simp [hσ_of_S i hj0 hiS]⟩
      · obtain ⟨t, rfl⟩ := hblock_t i hiP
        exact ⟨(piv t).2, by
          have h1 := hσ_piv t
          simp [h1]⟩
 -- Verify `IsHGoodWith g H σ ρ`.
  have hgood : IsHGoodWith g H σ ρ := by
    refine ⟨hblock, htouched, hρH, fun i a hi => ?_⟩
    have hiSP : i ∈ S ∪ P := by
      rw [← hρ_dom, mem_partialDom_iff, hi]
      simp
    rcases Finset.mem_union.1 hiSP with hiS | hiP
    · -- On block `i ∈ S`, all variables are fixed to `x (i, j)` and `a = inducedFull g x i`.
      have ha : inducedFull g x i = a := by
        have h1 : τ₀ i = some (inducedFull g x i) := restrictAssign_apply_of_mem _ hiS
        exact Option.some.inj ((hτ₀_sub i _ h1).symm.trans hi)
      refine ⟨fun z hz => ?_, ⟨0, hg.1⟩, fun j _ => by
        simp [AffineRestriction.plainPart, hσ_of_S i j hiS]⟩
      have hzx : z = fun j => f2ToBool (x (i, j)) := by
        ext j
        exact hz j (f2ToBool (x (i, j))) (by simp [AffineRestriction.plainPart, hσ_of_S i j hiS])
      rw [hzx, ← inducedFull_apply g x i]
      exact ha
    · -- On block `i = (piv t).1 ∈ P`, all `j ≠ (piv t).2` are fixed to `zStifle t j`.
      obtain ⟨t, rfl⟩ := hblock_t i hiP
      refine ⟨fun z hz => ?_, (piv t).2, fun j hj => by
        simp [AffineRestriction.plainPart, hσ_nonpiv_P t j hj]⟩
      have h1 := hzStifle t z fun j hj =>
        hz j (zStifle t j) (by simp [AffineRestriction.plainPart, hσ_nonpiv_P t j hj])
      simpa [hi] using h1
 -- Verify `σ.toLinSys.Implies Φ`.
  have himp : σ.toLinSys.Implies Φ := by
    intro y hy
    have hyeq := (AffineRestriction.satisfies_toLinSys_iff σ y).1 hy
 -- First show `y` agrees with `x` on all blocks in `S`.
    have hyS : ∀ p : Fin m × Fin ℓ, p.1 ∈ S → y p = x p := fun p hpS => by
      conv_lhs => rw [hyeq]
      rw [AffineRestriction.extend_of_some σ y (hσ_of_S p.1 p.2 hpS)]
      simp [evalAff_eq]
 -- Next show `y` satisfies every lifted basis equation `(gLift t, aLift t)`.
    have hy_basis : ∀ t : Fin r, LinEq.Satisfies y (gLift t, aLift t) := fun t => by
      have hpy : y (piv t) = evalAff (pivForm t) y := by
        conv_lhs => rw [hyeq]
        exact AffineRestriction.extend_of_some σ y (hσ_piv t)
 -- Split `evalForm (gLift t) y` into `piv t`, `constAssign` positions, and `(S ∪ P)ᶜ`.
      have hconst_val : ∀ q : Fin m × Fin ℓ, ∀ c, constAssign q = some c → y q = c :=
        fun q c hqc => by
          have hass : σ.assign q = some (0, c) := by simp [σ, hqc]
          conv_lhs => rw [hyeq]
          rw [AffineRestriction.extend_of_some σ y hass]
          simp [evalAff_eq]
      have hterm : ∀ q : Fin m × Fin ℓ,
          gLift t q * y q =
            (if q = piv t then y (piv t) else 0) +
            (if q.1 ∈ S ∪ P then 0 else gLift t q) * y q +
            match constAssign q with
            | some c => gLift t q * c
            | none => 0 := fun q => by
        by_cases hqSP : q.1 ∈ S ∪ P
        · simp only [hqSP, ↓reduceIte, zero_mul, add_zero]
          by_cases hqp : q = piv t
          · subst hqp
            have htP : (piv t).1 ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ t)
            have htS : (piv t).1 ∉ S := hpiv_not_S t
            have hch : (hblock_t (piv t).1 htP).choose = t :=
              hinj (hblock_t (piv t).1 htP).choose_spec
            have hc : constAssign (piv t) = none := by simp [constAssign, htS, htP, hch]
            have hrem := congrFun (hgLift_rem t) (piv t)
            rw [removeBlocks_apply_of_notMem htS] at hrem
            have h1 : gLift t (piv t) = 1 := by
              rw [hrem, hpiv t t]; simp
            simp [hc, h1]
          · simp only [hqp, ↓reduceIte, zero_add]
            rcases Finset.mem_union.1 hqSP with hqS | hqP
            · have hc : constAssign q = some (x q) := by simp [constAssign, hqS]
              rw [hc, hconst_val q (x q) hc]
            · obtain ⟨s, hs⟩ := hblock_t q.1 hqP
              have hsS : q.1 ∉ S := hs ▸ hpiv_not_S s
              have hch : (hblock_t q.1 hqP).choose = s :=
                hinj (by dsimp only; rw [(hblock_t q.1 hqP).choose_spec, hs])
              by_cases hq2 : q.2 = (piv s).2
              · have hqs : q = piv s := Prod.ext hs.symm hq2
                have hst : t ≠ s := fun heq => hqp (heq ▸ hqs)
                have hrem := congrFun (hgLift_rem t) (piv s)
                rw [removeBlocks_apply_of_notMem (hpiv_not_S s)] at hrem
                have h0 : gLift t q = 0 := by
                  rw [hqs, hrem, hpiv t s]
                  simp only [hst, ↓reduceIte]
                have hc : constAssign q = none := by simp [constAssign, hsS, hqP, hch, hq2]
                simp [hc, h0]
              · have hc : constAssign q = some (boolToF2 (zStifle s q.2)) := by
                  simp [constAssign, hsS, hqP, hch, hq2]
                rw [hc, hconst_val q _ hc]
        · have hne : q ≠ piv t := fun heq => hqSP (Finset.mem_union_right _
            (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)))
          have hqS : q.1 ∉ S := fun h => hqSP (Finset.mem_union_left _ h)
          have hqP : q.1 ∉ P := fun h => hqSP (Finset.mem_union_right _ h)
          have hc : constAssign q = none := by simp [constAssign, hqS, hqP]
          simp [hqSP, hne, hc]
      rw [LinEq.satisfies_iff, evalForm_eq_sum]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hpy, pivForm, evalAff_eq,
        evalForm_eq_sum]
      set A := ∑ q : Fin m × Fin ℓ, (if q.1 ∈ S ∪ P then (0 : ZMod 2) else gLift t q) * y q
      set B := ∑ q : Fin m × Fin ℓ, match constAssign q with
        | some c => gLift t q * c
        | none => (0 : ZMod 2)
      calc
        A + (aLift t + B) + A + B = (A + A) + (B + B) + aLift t := by ac_rfl
        _ = aLift t := by simp
 -- Now take any equation `(f, a) ∈ Φ`: decompose `removeBlocks S f ∈ W` in basis `b`.
    intro ⟨f, a⟩ hfa
    have hfW : removeBlocks S f ∈ W :=
      ⟨f, by
        change f ∈ Φ.spanForms
        rw [LinSys.spanForms_eq_span]
        exact Submodule.subset_span (LinSys.mem_forms_iff.2 ⟨a, hfa⟩),
       removeBlocksLM_apply S f⟩
    let coef := b.repr ⟨removeBlocks S f, hfW⟩
    let gcomb : LinForm (Fin m × Fin ℓ) := ∑ t : Fin r, (coef t) • gLift t
    let acomb : ZMod 2 := ∑ t : Fin r, coef t * aLift t
    have hcomb_mem : (gcomb, acomb) ∈ Φ.spanEqs := by
      have heq : (gcomb, acomb) = ∑ t : Fin r, (coef t) • (gLift t, aLift t) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simp [gcomb]
        · rw [Prod.snd_sum]; simp [acomb]
      rw [heq]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hgLift_mem t)
    have hcomb_sat : LinEq.Satisfies y (gcomb, acomb) := by
      have heq : (gcomb, acomb) = ∑ t : Fin r, (coef t) • (gLift t, aLift t) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simp [gcomb]
        · rw [Prod.snd_sum]; simp [acomb]
      rw [heq]
      have hsum : ∀ (I : Finset (Fin r)),
          LinEq.Satisfies y (∑ t ∈ I, (coef t) • (gLift t, aLift t)) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | insert t I ht ih =>
          rw [Finset.sum_insert ht]
          exact LinEq.satisfies_add (LinEq.satisfies_smul _ (hy_basis t)) ih
      exact hsum Finset.univ
 -- Show `f + gcomb` vanishes outside `S`, so `evalForm (f + gcomb) y = evalForm (f + gcomb) x`.
    have hdiff_supp : ∀ p : Fin m × Fin ℓ, p.1 ∉ S → (f + gcomb) p = 0 := fun p hpS => by
      have hrep := congrFun (congrArg Subtype.val (b.sum_repr ⟨removeBlocks S f, hfW⟩)) p
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrep
      have hrem_f : removeBlocks S f p = f p := removeBlocks_apply_of_notMem hpS
      have hrem_g : gcomb p = ∑ t : Fin r, coef t * (b t).1 p := by
        simp only [gcomb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have := congrFun (hgLift_rem t) p
        rw [removeBlocks_apply_of_notMem hpS] at this
        rw [this]
      rw [Pi.add_apply, hrem_g, hrep, hrem_f, zmod2_add_self]
    have hdiff_eval : evalForm (f + gcomb) y = evalForm (f + gcomb) x := by
      rw [evalForm_eq_sum, evalForm_eq_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpS : p.1 ∈ S
      · rw [hyS p hpS]
      · simp [hdiff_supp p hpS]
    have hfx : evalForm f x = a := hx (f, a) hfa
    have hgx : evalForm gcomb x = acomb := LinSys.satisfies_spanEqs hx hcomb_mem
    have hgy : evalForm gcomb y = acomb := hcomb_sat
    simp only [evalForm_add, hfx, hgx, hgy] at hdiff_eval
    change evalForm f y = a
    have h2 := congrArg (· + acomb) hdiff_eval
    simpa [add_assoc] using h2
 -- Finally bound `bsize σ ≤ Φ.rank`.
  have hbsize : bsize σ ≤ Φ.rank := by
    rw [bsize_eq_card_touchedBlocks, htouched, hρ_dom, Finset.card_union_of_disjoint hSP_disj,
      hP_card]
    exact hcard_le
  exact ⟨σ, ρ, hgood, himp, hbsize⟩

end HGood

end CslibFrontier.Logics.Propositional.ResXor

end
