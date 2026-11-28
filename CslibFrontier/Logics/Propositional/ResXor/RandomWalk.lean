module

public import CslibFrontier.Logics.Propositional.ResXor.PMFUtils
public import CslibFrontier.Logics.Propositional.ResXor.Restriction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random Walk over Parity Decision DAGs

Random-walk sampling algorithm on a parity decision DAG refuting a gadget-lifted CNF formula:

- Disjoint composition of affine restrictions (`AffineRestriction.compose`) and span identities.
- Random-walk state (`WalkState`) tracking path validity, `H`-goodness, block-size, and branching
  counts.
- Satisfiability with arbitrary assignments on untouched blocks, non-sink endpoint invariant,
  martingale analysis yielding a constant-probability path-length lower bound, and closure-goodness
  for every sampled path.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL
open scoped ENNReal

local instance instFactPrimeTwoRP : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Composition of disjoint affine restrictions -/

namespace AffineRestriction

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Compose two affine restrictions `ρ` and `π` where `π` is supported outside `ρ.support`
and `π`'s right-hand sides vanish on `ρ.support`. -/
def compose (ρ π : AffineRestriction X)
    (hdisj : ∀ x, ρ.assign x ≠ none → π.assign x = none)
    (hind : ∀ x a, π.assign x = some a → ∀ y, ρ.assign y ≠ none → a.1 y = 0) :
    AffineRestriction X where
  assign x :=
    match ρ.assign x with
    | some a => some (π.applyAff a)
    | none => π.assign x
  indep x a ha y hy := by
    have hy_or : ρ.assign y ≠ none ∨ π.assign y ≠ none := by
      cases hρy : ρ.assign y with
      | some _ => exact Or.inl (by simp)
      | none =>
        simp only [hρy] at hy
        exact Or.inr hy
    cases hρx : ρ.assign x with
    | some a₀ =>
      simp only [hρx, Option.some.injEq] at ha
      subst ha
      rcases hy_or with hρy | hπy
      · have hπy0 : π.assign y = none := hdisj y hρy
        rw [applyAff_fst, π.applyForm_fst_of_none a₀.1 hπy0]
        have ha₀y : a₀.1 y = 0 := ρ.indep x a₀ hρx y hρy
        rw [ha₀y, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        cases hπi : π.assign i with
        | none => rfl
        | some b => simp [hind i b hπi y hρy]
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hπy
        rw [applyAff_fst]
        exact π.applyForm_fst_eq_zero_of_some a₀.1 hb
    | none =>
      simp only [hρx] at ha
      rcases hy_or with hρy | hπy
      · exact hind x a ha y hρy
      · exact π.indep x a ha y hπy

omit [DecidableEq X] in
/-- Extending by `ρ.compose π` equals applying `π.extend` followed by `ρ.extend`. -/
theorem extend_compose (ρ π : AffineRestriction X)
    (hdisj : ∀ x, ρ.assign x ≠ none → π.assign x = none)
    (hind : ∀ x a, π.assign x = some a → ∀ y, ρ.assign y ≠ none → a.1 y = 0)
    (x : X → ZMod 2) :
    (ρ.compose π hdisj hind).extend x = ρ.extend (π.extend x) := by
  ext i
  cases hρi : ρ.assign i with
  | some a =>
    have h1 : (ρ.compose π hdisj hind).assign i = some (π.applyAff a) := by simp [compose, hρi]
    rw [extend_of_some _ x h1, evalAff_applyAff, extend_of_some ρ _ hρi]
  | none =>
    rw [extend_of_none ρ _ hρi]
    cases hπi : π.assign i with
    | some b =>
      have h2 : (ρ.compose π hdisj hind).assign i = some b := by simp [compose, hρi, hπi]
      rw [extend_of_some _ x h2, extend_of_some π _ hπi]
    | none =>
      have h3 : (ρ.compose π hdisj hind).assign i = none := by simp [compose, hρi, hπi]
      rw [extend_of_none _ x h3, extend_of_none π _ hπi]

/-- Satisfaction of `(ρ.compose π).toLinSys` is equivalent to satisfying both `ρ` and `π`. -/
theorem satisfies_toLinSys_compose_iff (ρ π : AffineRestriction X)
    (hdisj : ∀ x, ρ.assign x ≠ none → π.assign x = none)
    (hind : ∀ x a, π.assign x = some a → ∀ y, ρ.assign y ≠ none → a.1 y = 0)
    (y : X → ZMod 2) :
    (ρ.compose π hdisj hind).toLinSys.Satisfies y ↔
      ρ.toLinSys.Satisfies y ∧ π.toLinSys.Satisfies y := by
  rw [satisfies_toLinSys_iff, satisfies_toLinSys_iff, satisfies_toLinSys_iff, extend_compose]
  constructor
  · intro h
    have hπ : y = π.extend y := by
      ext i
      cases hπi : π.assign i with
      | none => rw [extend_of_none π y hπi]
      | some b =>
        have hρi : ρ.assign i = none := by
          by_contra hne
          have := hdisj i hne
          simp [hπi] at this
        conv_lhs => rw [h]
        rw [extend_of_none ρ _ hρi]
    refine ⟨?_, hπ⟩
    conv_lhs => rw [h, ← hπ]
  · rintro ⟨hρ, hπ⟩
    rw [← hπ, ← hρ]

/-- Linear span of forms of `ρ.compose π` equals the join of the spans of `ρ` and `π`. -/
theorem spanForms_compose (ρ π : AffineRestriction X)
    (hdisj : ∀ x, ρ.assign x ≠ none → π.assign x = none)
    (hind : ∀ x a, π.assign x = some a → ∀ y, ρ.assign y ≠ none → a.1 y = 0) :
    (ρ.compose π hdisj hind).toLinSys.spanForms =
      ρ.toLinSys.spanForms ⊔ π.toLinSys.spanForms := by
  have h1 : (ρ.compose π hdisj hind).toLinSys.Implies (ρ.toLinSys ++ π.toLinSys) := by
    intro y hy
    rw [LinSys.satisfies_append_iff]
    exact (satisfies_toLinSys_compose_iff ρ π hdisj hind y).1 hy
  have h2 : (ρ.toLinSys ++ π.toLinSys).Implies (ρ.compose π hdisj hind).toLinSys := by
    intro y hy
    rw [LinSys.satisfies_append_iff] at hy
    exact (satisfies_toLinSys_compose_iff ρ π hdisj hind y).2 hy
  have hsat1 : (ρ.compose π hdisj hind).toLinSys.Satisfiable := satisfiable_toLinSys _
  have hsat2 : (ρ.toLinSys ++ π.toLinSys).Satisfiable := by
    obtain ⟨y, hy⟩ := hsat1
    exact ⟨y, h1 y hy⟩
  have hle1 := LinSys.spanForms_le_of_implies hsat1 h1
  have hle2 := LinSys.spanForms_le_of_implies hsat2 h2
  have happ : (ρ.toLinSys ++ π.toLinSys).spanForms =
      ρ.toLinSys.spanForms ⊔ π.toLinSys.spanForms := by
    rw [LinSys.spanForms_eq_span, LinSys.spanForms_eq_span, LinSys.spanForms_eq_span,
      ← Submodule.span_union]
    congr 1
    ext f
    simp [LinSys.mem_forms_iff, List.mem_append, exists_or]
  exact le_antisymm (hle2.trans happ.le) (happ.symm.le.trans hle1)

omit [DecidableEq X] in
private theorem applyAff_zero_fst (ρ : AffineRestriction X) (c : ZMod 2) :
    ρ.applyAff (0, c) = (0, c) := by
  classical
  have h0 : ρ.applyForm 0 = (0, 0) := by
    have h2 : (ρ.applyForm 0).2 = 0 := by simpa [evalAff_eq] using ρ.evalAff_applyForm 0 0
    refine Prod.ext (funext fun q => ?_) h2
    have hq := ρ.evalAff_applyForm 0 (Pi.single q 1)
    simp only [evalAff_eq, h2, add_zero, evalForm_zero] at hq
    have hsum : evalForm (ρ.applyForm 0).1 (Pi.single q 1) = (ρ.applyForm 0).1 q := by
      simp [evalForm_eq_sum, Pi.single_apply]
    rwa [hsum] at hq
  exact Prod.ext (by simp [h0]) (by simp [h0])

end AffineRestriction

/-- Rank of a linear system is at most its number of equations. -/
theorem LinSys.rank_le_length {X : Type*} (Φ : LinSys X) :
    Φ.rank ≤ Φ.length := by
  classical
  have hset : Φ.forms = ((Φ.map Prod.fst).toFinset : Set (LinForm X)) := by
    ext f
    simp [LinSys.mem_forms_iff]
  rw [LinSys.rank_eq_finrank, LinSys.spanForms_eq_span, hset]
  exact (finrank_span_finset_le_card _).trans
    ((List.toFinset_card_le _).trans (by simp))

/-! ### Random walk construction and –5.5 -/

section RandomWalk

variable {m ℓ : ℕ} {g : Gadget ℓ} {φ : CNF (Fin m)} {w : ℕ}
  {H : Set (Fin m → Option Bool)} {G : ParityDAG (Fin m × Fin ℓ)}

/-- State of the random walk algorithm in the result, bundling all invariants and the Branch-A
counter for the martingale proof of the result. -/
structure WalkState (g : Gadget ℓ) (H : Set (Fin m → Option Bool)) (w : ℕ)
    (G : ParityDAG (Fin m × Fin ℓ)) where
  /-- Current path `p` from `G.src`. -/
  path : List (ZMod 2)
  /-- Validity of `p` in `G`. -/
  valid : G.ValidPath G.src path
  /-- Current `H`-good affine restriction `ρ`. -/
  ρ : AffineRestriction (Fin m × Fin ℓ)
  /-- Unlifted partial assignment `σ ∈ H` induced by `ρ`. -/
  σ : Fin m → Option Bool
  /-- `ρ` is `H`-good with induced assignment `σ`. -/
  hGood : IsHGoodWith g H ρ σ
  /-- Path length invariant `|p| ≤ ⌊w / 2⌋`. -/
  hlen : path.length ≤ w / 2
  /-- Block-size invariant `|I| ≤ ⌊w / 2⌋`. -/
  hbsize : bsize ρ ≤ w / 2
  /-- Semantic implication invariant `ρ ⊨ Ψ_p`. -/
  himp : ρ.toLinSys.Implies (G.pathSys G.src path)
  /-- Number of Branch-A steps executed so far. -/
  branchA : ℕ
  /-- Every non-Branch-A block touched by `ρ` came from Branch B and extended `path` by 1. -/
  hbranch : bsize ρ ≤ branchA + path.length

/-- Initial state at the source of `G` with empty restriction `ρ = ∅`. -/
def WalkState.init (hH : IsGoodSet φ w H) : WalkState g H w G where
  path := []
  valid := trivial
  ρ := AffineRestriction.empty
  σ := emptyPartial
  hGood := isHGoodWith_empty g hH.1
  hlen := Nat.zero_le _
  hbsize := by simp
  himp := fun _ _ => by rw [G.pathSys_nil]; exact LinSys.satisfies_nil _
  branchA := 0
  hbranch := by simp

@[simp] theorem WalkState.init_path (hH : IsGoodSet φ w H) :
    (WalkState.init (g := g) (H := H) (w := w) (G := G) hH).path = [] := by
  unfold WalkState.init; rfl

@[simp] theorem WalkState.init_ρ (hH : IsGoodSet φ w H) :
    (WalkState.init (g := g) (H := H) (w := w) (G := G) hH).ρ = AffineRestriction.empty := by
  unfold WalkState.init; rfl

/-- for any `WalkState` `s` and any partial assignment `π` on blocks outside
`touchedBlocks s.ρ`, the combined system `s.ρ ∧ π` is satisfiable. -/
theorem satisfies_with_untouched_partial (s : WalkState g H w G) (π : Fin m × Fin ℓ → Option Bool)
    (hπ : ∀ i j, i ∈ touchedBlocks s.ρ → π (i, j) = none) :
    ∃ y : Fin m × Fin ℓ → ZMod 2,
      s.ρ.toLinSys.Satisfies y ∧ ∀ p b, π p = some b → y p = boolToF2 b := by
  let x : Fin m × Fin ℓ → ZMod 2 := fun p =>
    match π p with
    | some b => boolToF2 b
    | none => 0
  refine ⟨s.ρ.extend x, AffineRestriction.satisfies_toLinSys_extend s.ρ x, fun p b hp => ?_⟩
  have hnot : p.1 ∉ touchedBlocks s.ρ := fun hi => by
    have := hπ p.1 p.2 hi
    simp [hp] at this
  have hnone : s.ρ.assign p = none := by
    by_contra hne
    exact hnot ((mem_touchedBlocks_iff s.ρ p.1).2 ⟨p.2, Option.isSome_iff_ne_none.2 hne⟩)
  rw [AffineRestriction.extend_of_none s.ρ x hnone]
  simp [x, hp]

/-- while the invariants of `WalkState` hold, the endpoint of `s.path` cannot be
a sink of `G`. -/
theorem endpoint_isSink_false (gc : GadgetCNF g) (hg : IsOneStifling g) (hH : IsGoodSet φ w H)
    (hG : G.Refutes (liftCNF gc φ)) (s : WalkState g H w G) :
    G.isSink (G.endpoint G.src s.path) = false := by
  by_contra hns
  have hsink : G.isSink (G.endpoint G.src s.path) = true := Bool.eq_true_of_not_eq_false hns
  obtain ⟨d, hd, hdincon⟩ := hG.2 _ hsink
  obtain ⟨C, hCφ, hdC⟩ := (mem_liftCNF_iff gc).1 hd
  have hnf : ¬ PartialFalsifies s.σ C := hH.2.2.1 s.σ s.hGood.2.2.1 C hCφ
  have hex_lit : ∃ l ∈ C, s.σ l.1 ≠ some (!l.2) := by
    by_contra hall
    push Not at hall
    exact hnf hall
  obtain ⟨l₀, hl₀C, hl₀σ⟩ := hex_lit
  let τ : Fin m → Bool := fun i =>
    match s.σ i with
    | some b => b
    | none => if i = l₀.1 then l₀.2 else false
  have hτC : C.eval τ = true := by
    rw [Clause.eval_eq_true_iff]
    refine ⟨l₀, hl₀C, ?_⟩
    cases hσl : s.σ l₀.1 with
    | none => simp [τ, hσl]
    | some b =>
      have hb : b = l₀.2 := by
        by_contra hne
        apply hl₀σ
        rw [hσl]
        congr 1
        exact Bool.eq_not_of_ne hne
      simp [τ, hσl, hb]
  have hpre : ∀ i : Fin m, ∃ z : Fin ℓ → Bool, g z = τ i := fun i => hg.exists_eval_eq (τ i)
  choose zPre hzPre using hpre
  let π : Fin m × Fin ℓ → Option Bool := fun p =>
    if p.1 ∈ touchedBlocks s.ρ then none else some (zPre p.1 p.2)
  obtain ⟨y, hy_ρ, hy_π⟩ := satisfies_with_untouched_partial s π (fun i j hi => by simp [π, hi])
  have hy_sys : (G.sys (G.endpoint G.src s.path)).Satisfies y :=
    G.path_implies_of_src hG s.valid y (s.himp y hy_ρ)
  have hy_ind : inducedFull g y = τ := by
    ext i
    by_cases hi : i ∈ touchedBlocks s.ρ
    · have his : (s.σ i).isSome := by
        rw [s.hGood.2.1] at hi
        exact (mem_partialDom_iff s.σ i).1 hi
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 his
      have h1 := s.hGood.induced_eq hy_ρ ha
      simpa [τ, ha] using h1
    · have heq : (fun j => f2ToBool (y (i, j))) = zPre i := by
        ext j
        have h1 := hy_π (i, j) (zPre i j) (by simp [π, hi])
        rw [h1, f2ToBool_boolToF2]
      rw [inducedFull_apply, heq]
      exact hzPre i
  have hd_true : d.eval (fun p => f2ToBool (y p)) = true := by
    have hlift : (liftClause gc C).eval (fun p => f2ToBool (y p)) = true := by
      rw [eval_liftClause]
      have : (fun i => g (fun j => f2ToBool (y (i, j)))) = τ := by
        ext i; rw [← inducedFull_apply g y i, hy_ind]
      rw [this]
      exact hτC
    exact (CNF.eval_eq_true_iff _ _).1 hlift d hdC
  have hd_false := hdincon y hy_sys
  simp [hd_true] at hd_false

/-- for any `WalkState` `s`, `Ψ_p` admits a solution `τ` and a block set
`J ⊇ Cl(L(Ψ_p))` such that `induced_g(τ)|_J ∈ H`. -/
theorem exists_solution_closure_good (hg : IsOneStifling g) (hH : IsGoodSet φ w H)
    (s : WalkState g H w G) :
    ∃ (τ : Fin m × Fin ℓ → ZMod 2) (J : Finset (Fin m)),
      (G.pathSys G.src s.path).Satisfies τ ∧
      closure (G.pathSys G.src s.path).forms ⊆ J ∧
      restrictAssign (inducedFull g τ) J ∈ H := by
  set I := touchedBlocks s.ρ
  set C := closure (G.pathSys G.src s.path).forms
  have hC_card : C.card ≤ w / 2 :=
    ((closure_card_le_finrank _).trans (LinSys.rank_le_length _)).trans
      (by simpa using s.hlen)
  have hdom : partialDom s.σ = I := s.hGood.2.1.symm
  have hunion_card : (partialDom s.σ ∪ C).card ≤ w := by
    rw [hdom]
    have h1 : (I ∪ C).card ≤ I.card + C.card := Finset.card_union_le I C
    have h2 : I.card ≤ w / 2 := by
      have := s.hbsize
      rwa [bsize_eq_card_touchedBlocks] at this
    omega
  obtain ⟨σ', hσ'H, hsub, hdom'⟩ := hH.exists_extend_finset s.hGood.2.2.1 C hunion_card
  have hpre : ∀ i : Fin m, ∃ z : Fin ℓ → Bool, g z = (σ' i).getD false :=
    fun i => hg.exists_eval_eq ((σ' i).getD false)
  choose zPre hzPre using hpre
  let π : Fin m × Fin ℓ → Option Bool := fun p =>
    if p.1 ∈ I then none else some (zPre p.1 p.2)
  obtain ⟨τ, hτ_ρ, hτ_π⟩ := satisfies_with_untouched_partial s π (fun i j hi => by
    have hi' : i ∈ I := hi
    simp [π, hi'])
  refine ⟨τ, I ∪ C, s.himp τ hτ_ρ, Finset.subset_union_right, ?_⟩
  have heq : restrictAssign (inducedFull g τ) (I ∪ C) = σ' := by
    funext i
    by_cases hi : i ∈ I ∪ C
    · rw [restrictAssign_apply_of_mem _ hi]
      have his : (σ' i).isSome := by
        rw [← hdom, ← hdom'] at hi
        exact (mem_partialDom_iff σ' i).1 hi
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 his
      rw [ha]
      congr 1
      by_cases hiI : i ∈ I
      · have his0 : (s.σ i).isSome := by
          rw [← hdom] at hiI
          exact (mem_partialDom_iff s.σ i).1 hiI
        obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 his0
        have haeq : a₀ = a := Option.some.inj ((hsub i a₀ ha₀).symm.trans ha)
        rw [← haeq]
        exact s.hGood.induced_eq hτ_ρ ha₀
      · have heqz : (fun j => f2ToBool (τ (i, j))) = zPre i := by
          ext j
          have h1 := hτ_π (i, j) (zPre i j) (by simp [π, hiI])
          rw [h1, f2ToBool_boolToF2]
        rw [inducedFull_apply, heqz, hzPre i]
        simp [ha]
    · rw [restrictAssign_apply_of_notMem _ hi]
      by_contra hne
      have his : (σ' i).isSome := Option.isSome_iff_ne_none.2 (Ne.symm hne)
      have him : i ∈ partialDom σ' := (mem_partialDom_iff σ' i).2 his
      rw [hdom', hdom] at him
      exact hi him
  rwa [heq]

/-- Extend `s.path` by one edge when `f|_ρ` is already constant `a`. -/
def WalkState.extendConst (s : WalkState g H w G) (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (hlen : s.path.length < w / 2)
    (hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0) :
    WalkState g H w G :=
  let v := G.endpoint G.src s.path
  let a := (s.ρ.applyForm (G.query v)).2
  { path := s.path ++ [a]
    valid := G.validPath_append s.valid ⟨endpoint_isSink_false gc hg hH hG s, trivial⟩
    ρ := s.ρ
    σ := s.σ
    hGood := s.hGood
    hlen := by simp; omega
    hbsize := s.hbsize
    himp := fun y hy => by
      rw [G.pathSys_append, LinSys.satisfies_append_iff]
      refine ⟨s.himp y hy, ?_⟩
      simp only [ParityDAG.pathSys_cons, ParityDAG.pathSys_nil, LinSys.satisfies_cons_iff,
        LinSys.satisfies_nil, and_true, LinEq.satisfies_iff]
      have hyeq := (AffineRestriction.satisfies_toLinSys_iff s.ρ y).1 hy
      have h1 := AffineRestriction.evalAff_applyForm s.ρ (G.query v) y
      rw [← hyeq, evalAff_eq, hconst, evalForm_zero, zero_add] at h1
      exact h1.symm
    branchA := s.branchA
    hbranch := by
      have := s.hbranch
      simp; omega }

@[simp] theorem WalkState.extendConst_ρ (s : WalkState g H w G) (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ))
    (hlen : s.path.length < w / 2)
    (hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0) :
    (s.extendConst gc hg hH hG hlen hconst).ρ = s.ρ := by
  unfold WalkState.extendConst; rfl

/-- Branch A update: fix all variables of untouched block `i` to `β ∈ g⁻¹(α)`. -/
def WalkState.branchAUpdate (s : WalkState g H w G) (hg : IsOneStifling g)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (hi : i ∉ touchedBlocks s.ρ) (α : Bool)
    (hα : Function.update s.σ i (some α) ∈ H) (β : Fin ℓ → Bool) (hβ : g β = α) :
    WalkState g H w G :=
  let π : AffineRestriction (Fin m × Fin ℓ) :=
    AffineRestriction.ofPartialAssign fun p => if p.1 = i then some (β p.2) else none
  have hdisj : ∀ p, s.ρ.assign p ≠ none → π.assign p = none := fun p hp => by
    have hpI : p.1 ∈ touchedBlocks s.ρ :=
      (mem_touchedBlocks_iff s.ρ p.1).2 ⟨p.2, Option.isSome_iff_ne_none.2 hp⟩
    have hne : p.1 ≠ i := fun heq => hi (heq ▸ hpI)
    simp [π, hne]
  have hind : ∀ p a, π.assign p = some a → ∀ q, s.ρ.assign q ≠ none → a.1 q = 0 :=
    fun p a ha _ _ => by
      have hp := AffineRestriction.isPlain_ofPartialAssign _ p a ha
      simp [hp]
  let ρ' := s.ρ.compose π hdisj hind
  let σ' := Function.update s.σ i (some α)
  have hρ'_i : ∀ j, ρ'.assign (i, j) = some (0, boolToF2 (β j)) := fun j => by
    have hnone : s.ρ.assign (i, j) = none := by
      by_contra hne
      exact hi ((mem_touchedBlocks_iff s.ρ i).2 ⟨j, Option.isSome_iff_ne_none.2 hne⟩)
    simp [ρ', AffineRestriction.compose, hnone, π]
  have htouched : touchedBlocks ρ' = insert i (touchedBlocks s.ρ) := by
    ext u
    simp only [mem_touchedBlocks_iff, Finset.mem_insert]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hu : u = i
      · exact Or.inl hu
      · refine Or.inr ⟨j, ?_⟩
        cases hρu : s.ρ.assign (u, j) with
        | some _ => simp
        | none =>
          simp [ρ', AffineRestriction.compose, hρu, π, hu] at hj
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨⟨0, hg.1⟩, by simp [hρ'_i]⟩
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hj
        exact ⟨j, by simp [ρ', AffineRestriction.compose, ha]⟩
  have hGood' : IsHGoodWith g H ρ' σ' := by
    refine ⟨?_, ?_, hα, ?_⟩
    · intro u
      by_cases hu : u = i
      · subst hu; exact Or.inl fun j => by simp [hρ'_i]
      · rcases s.hGood.1 u with hall | hnone
        · exact Or.inl fun j => by
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hall j)
            simp [ρ', AffineRestriction.compose, ha]
        · exact Or.inr fun j => by
            simp [ρ', AffineRestriction.compose, hnone j, π, hu]
    · rw [htouched, s.hGood.2.1, partialDom_update_some]
    · intro u a hu
      by_cases hui : u = i
      · subst hui
        have ha : a = α := Option.some.inj (by simpa [σ'] using hu.symm)
        subst ha
        refine ⟨fun z hz => ?_, ⟨0, hg.1⟩, fun j _ => by
          rw [ρ'.plainPart_of_assign_zero (hρ'_i j)]; rfl⟩
        have hzeq : z = β := by
          ext j
          exact hz j (β j) (ρ'.plainPart_of_assign_zero (hρ'_i j))
        rw [hzeq, hβ]
      · have hu0 : s.σ u = some a := by simpa [σ', Function.update_of_ne hui] using hu
        obtain ⟨hforce0, j₀, hj₀⟩ := s.hGood.2.2.2 u a hu0
        have hplain : ∀ j b, s.ρ.plainPart (u, j) = some b → ρ'.plainPart (u, j) = some b := by
          intro j b hjb
          have hass := s.ρ.plainPart_agree hjb
          have hcomp : ρ'.assign (u, j) = some (0, boolToF2 b) := by
            simp only [ρ', AffineRestriction.compose, hass, π.applyAff_zero_fst]
          exact ρ'.plainPart_of_assign_zero hcomp
        refine ⟨fun z hz => hforce0 z fun j b hjb => hz j b (hplain j b hjb), j₀, fun j hj => ?_⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hj₀ j hj)
        simp [hplain j b hb]
  { path := s.path
    valid := s.valid
    ρ := ρ'
    σ := σ'
    hGood := hGood'
    hlen := s.hlen
    hbsize := by
      rw [bsize_eq_card_touchedBlocks, htouched, Finset.card_insert_of_notMem hi]
      rw [bsize_eq_card_touchedBlocks] at hbsize
      exact hbsize
    himp := fun y hy =>
      s.himp y ((AffineRestriction.satisfies_toLinSys_compose_iff s.ρ π hdisj hind y).1 hy).1
    branchA := s.branchA + 1
    hbranch := by
      rw [bsize_eq_card_touchedBlocks, htouched, Finset.card_insert_of_notMem hi]
      have hbr := s.hbranch
      rw [bsize_eq_card_touchedBlocks] at hbr
      omega }

/-- Subspace of forms added in Branch A on block `i`. -/
def branchAForms {m ℓ : ℕ} (i : Fin m) : Finset (LinForm (Fin m × Fin ℓ)) :=
  Finset.univ.image fun k : Fin ℓ => Pi.single (i, k) (1 : ZMod 2)

/-- Membership characterization for `branchAForms`. -/
theorem mem_branchAForms_iff {m ℓ : ℕ} (i : Fin m) (f : LinForm (Fin m × Fin ℓ)) :
    f ∈ branchAForms i ↔ ∃ k : Fin ℓ, Pi.single (i, k) (1 : ZMod 2) = f := by
  simp [branchAForms]

/-- Subspace of forms added in Branch B on block `i`, coordinate `j`, and query form `f`. -/
def branchBForms {m ℓ : ℕ} (i : Fin m) (j : Fin ℓ) (f : LinForm (Fin m × Fin ℓ)) :
    Finset (LinForm (Fin m × Fin ℓ)) :=
  insert f ((Finset.univ.erase j).image fun k : Fin ℓ => Pi.single (i, k) (1 : ZMod 2))

/-- Explicit insertion expansion of `branchBForms`. -/
theorem branchBForms_eq_insert {m ℓ : ℕ} (i : Fin m) (j : Fin ℓ) (f : LinForm (Fin m × Fin ℓ)) :
    branchBForms i j f =
      insert f ((Finset.univ.erase j).image fun k : Fin ℓ => Pi.single (i, k) (1 : ZMod 2)) := by
  unfold branchBForms; rfl

theorem WalkState.branchAUpdate_ρ_implies (s : WalkState g H w G) (hg : IsOneStifling g)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (hi : i ∉ touchedBlocks s.ρ) (α : Bool)
    (hα : Function.update s.σ i (some α) ∈ H) (β : Fin ℓ → Bool) (hβ : g β = α) :
    (s.branchAUpdate hg hbsize i hi α hα β hβ).ρ.toLinSys.Implies s.ρ.toLinSys := fun y hy => by
  rw [WalkState.branchAUpdate] at hy
  dsimp only at hy
  exact ((AffineRestriction.satisfies_toLinSys_compose_iff s.ρ _ _ _ y).1 hy).1

theorem WalkState.branchAUpdate_ρ_assign (s : WalkState g H w G) (hg : IsOneStifling g)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (hi : i ∉ touchedBlocks s.ρ) (α : Bool)
    (hα : Function.update s.σ i (some α) ∈ H) (β : Fin ℓ → Bool) (hβ : g β = α) (k : Fin ℓ) :
    (s.branchAUpdate hg hbsize i hi α hα β hβ).ρ.assign (i, k) = some (0, boolToF2 (β k)) := by
  have hnone : s.ρ.assign (i, k) = none := by
    by_contra hne
    exact hi ((mem_touchedBlocks_iff s.ρ i).2 ⟨k, Option.isSome_iff_ne_none.2 hne⟩)
  simp [WalkState.branchAUpdate, AffineRestriction.compose, hnone]

theorem WalkState.branchAUpdate_spanForms_le (s : WalkState g H w G) (hg : IsOneStifling g)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (hi : i ∉ touchedBlocks s.ρ) (α : Bool)
    (hα : Function.update s.σ i (some α) ∈ H) (β : Fin ℓ → Bool) (hβ : g β = α) :
    (s.branchAUpdate hg hbsize i hi α hα β hβ).ρ.toLinSys.spanForms ≤
      s.ρ.toLinSys.spanForms ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _) := by
  rw [WalkState.branchAUpdate]
  dsimp only
  rw [AffineRestriction.spanForms_compose]
  refine sup_le le_sup_left (Submodule.span_le.2 ?_)
  rintro q ⟨a, hqa⟩
  rw [AffineRestriction.mem_toLinSys_iff] at hqa
  obtain ⟨p, b, hp, hpeq⟩ := hqa
  simp only [AffineRestriction.ofPartialAssign_assign] at hp
  split_ifs at hp with hp1
  · simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    simp only [Prod.mk.injEq] at hpeq
    obtain ⟨rfl, _⟩ := hpeq
    rw [add_zero]
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    simp only [Finset.mem_coe, branchAForms, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨p.2, by rw [← hp1]⟩
  · simp at hp

/-- Branch B update: stifle block `i` off `j` to force `g = α`, assign `x_{i, j}` so `f = b`,
and immediately extend `path` by edge `b`. -/
def WalkState.branchBUpdate (s : WalkState g H w G) (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) :
    WalkState g H w G :=
  let v := G.endpoint G.src s.path
  let f := G.query v
  let f₀ := (s.ρ.applyForm f).1
  let c₀ := (s.ρ.applyForm f).2
  have hi : i ∉ touchedBlocks s.ρ := fun hiI => by
    have hall : ∀ j' : Fin ℓ, (s.ρ.assign (i, j')).isSome := by
      rcases s.hGood.1 i with h1 | h2
      · exact h1
      · obtain ⟨j', hj'⟩ := (mem_touchedBlocks_iff s.ρ i).1 hiI
        simp [h2 j'] at hj'
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hall j)
    have h0 := s.ρ.applyForm_fst_eq_zero_of_some f ha
    exact absurd (hfij.symm.trans h0) (by decide)
  let cB : ZMod 2 := (∑ j' ∈ Finset.univ.erase j, f₀ (i, j') * boolToF2 (z j')) + c₀ + b
  let affB : AffForm (Fin m × Fin ℓ) := (fun q => if q.1 = i then 0 else f₀ q, cB)
  let π : AffineRestriction (Fin m × Fin ℓ) :=
    { assign := fun p =>
        if p.1 = i then
          if p.2 = j then some affB else some (0, boolToF2 (z p.2))
        else none
      indep := fun p a ha q hq => by
        have hqi : q.1 = i := by
          by_contra hne; simp [hne] at hq
        split_ifs at ha with hp1 hp2
        · simp only [Option.some.injEq] at ha; subst ha; simp [affB, hqi]
        · simp only [Option.some.injEq] at ha; subst ha; rfl }
  have hdisj : ∀ p, s.ρ.assign p ≠ none → π.assign p = none := fun p hp => by
    have hpI : p.1 ∈ touchedBlocks s.ρ :=
      (mem_touchedBlocks_iff s.ρ p.1).2 ⟨p.2, Option.isSome_iff_ne_none.2 hp⟩
    have hne : p.1 ≠ i := fun heq => hi (heq ▸ hpI)
    simp [π, hne]
  have hind : ∀ p a, π.assign p = some a → ∀ q, s.ρ.assign q ≠ none → a.1 q = 0 :=
    fun p a ha q hq => by
      obtain ⟨aq, haq⟩ := Option.ne_none_iff_exists'.1 hq
      have hf₀q : f₀ q = 0 := s.ρ.applyForm_fst_eq_zero_of_some f haq
      dsimp only [π] at ha
      split_ifs at ha with hp1 hp2
      · simp only [Option.some.injEq] at ha; subst ha
        simp [affB, hf₀q]
      · simp only [Option.some.injEq] at ha; subst ha; rfl
  let ρ' := s.ρ.compose π hdisj hind
  let σ' := Function.update s.σ i (some α)
  have hρ'_nonj : ∀ j', j' ≠ j → ρ'.assign (i, j') = some (0, boolToF2 (z j')) := fun j' hj' => by
    have hnone : s.ρ.assign (i, j') = none := by
      by_contra hne
      exact hi ((mem_touchedBlocks_iff s.ρ i).2 ⟨j', Option.isSome_iff_ne_none.2 hne⟩)
    simp [ρ', AffineRestriction.compose, hnone, π, hj']
  have hρ'_j : ρ'.assign (i, j) = some affB := by
    have hnone : s.ρ.assign (i, j) = none := by
      by_contra hne
      exact hi ((mem_touchedBlocks_iff s.ρ i).2 ⟨j, Option.isSome_iff_ne_none.2 hne⟩)
    simp [ρ', AffineRestriction.compose, hnone, π]
  have htouched : touchedBlocks ρ' = insert i (touchedBlocks s.ρ) := by
    ext u
    simp only [mem_touchedBlocks_iff, Finset.mem_insert]
    constructor
    · rintro ⟨j', hj'⟩
      by_cases hu : u = i
      · exact Or.inl hu
      · refine Or.inr ⟨j', ?_⟩
        cases hρu : s.ρ.assign (u, j') with
        | some _ => simp
        | none => simp [ρ', AffineRestriction.compose, hρu, π, hu] at hj'
    · rintro (rfl | ⟨j', hj'⟩)
      · exact ⟨j, by simp [hρ'_j]⟩
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hj'
        exact ⟨j', by simp [ρ', AffineRestriction.compose, ha]⟩
  have hGood' : IsHGoodWith g H ρ' σ' := by
    refine ⟨?_, ?_, hα, ?_⟩
    · intro u
      by_cases hu : u = i
      · subst hu
        refine Or.inl fun j' => ?_
        by_cases hj' : j' = j
        · subst hj'; simp [hρ'_j]
        · simp [hρ'_nonj j' hj']
      · rcases s.hGood.1 u with hall | hnone
        · exact Or.inl fun j' => by
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hall j')
            simp [ρ', AffineRestriction.compose, ha]
        · exact Or.inr fun j' => by
            simp [ρ', AffineRestriction.compose, hnone j', π, hu]
    · rw [htouched, s.hGood.2.1, partialDom_update_some]
    · intro u a hu
      by_cases hui : u = i
      · subst hui
        have ha : a = α := Option.some.inj (by simpa [σ'] using hu.symm)
        subst ha
        refine ⟨fun y hy => hz y fun j' hj' =>
          hy j' (z j') (ρ'.plainPart_of_assign_zero (hρ'_nonj j' hj')),
          j, fun j' hj' => by rw [ρ'.plainPart_of_assign_zero (hρ'_nonj j' hj')]; rfl⟩
      · have hu0 : s.σ u = some a := by simpa [σ', Function.update_of_ne hui] using hu
        obtain ⟨hforce0, j₀, hj₀⟩ := s.hGood.2.2.2 u a hu0
        have hplain : ∀ j' b', s.ρ.plainPart (u, j') = some b' →
          ρ'.plainPart (u, j') = some b' := by
          intro j' b' hjb
          have hass := s.ρ.plainPart_agree hjb
          have hcomp : ρ'.assign (u, j') = some (0, boolToF2 b') := by
            simp only [ρ', AffineRestriction.compose, hass, π.applyAff_zero_fst]
          exact ρ'.plainPart_of_assign_zero hcomp
        refine ⟨fun y hy => hforce0 y fun j' b' hjb => hy j' b' (hplain j' b' hjb),
          j₀, fun j' hj' => ?_⟩
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hj₀ j' hj')
        simp [hplain j' b' hb']
 -- Show `ρ'` forces `f = b`.
  have hforces_f : ∀ y : Fin m × Fin ℓ → ZMod 2, ρ'.toLinSys.Satisfies y → evalForm f y = b := by
    intro y hy
    have hyeq := (AffineRestriction.satisfies_toLinSys_iff ρ' y).1 hy
    have h1 : evalForm f y = evalAff (s.ρ.applyForm f) (π.extend y) := by
      conv_lhs => rw [hyeq, AffineRestriction.extend_compose]
      exact (AffineRestriction.evalAff_applyForm s.ρ f (π.extend y)).symm
    rw [h1, evalAff_eq]
    change evalForm f₀ (π.extend y) + c₀ = b
    have hterm : ∀ q : Fin m × Fin ℓ, f₀ q * π.extend y q =
        (if q.1 = i then
          if q.2 = j then evalAff affB y else f₀ q * boolToF2 (z q.2)
        else f₀ q * y q) := fun q => by
      by_cases hq1 : q.1 = i
      · by_cases hq2 : q.2 = j
        · have hqp : q = (i, j) := Prod.ext hq1 hq2
          have hass : π.assign (i, j) = some affB := by simp [π]
          have hf0 : f₀ (i, j) = 1 := hfij
          rw [hqp, AffineRestriction.extend_of_some π y hass, hf0]
          simp
        · have hass : π.assign q = some (0, boolToF2 (z q.2)) := by simp [π, hq1, hq2]
          rw [AffineRestriction.extend_of_some π y hass]
          simp [hq1, hq2, evalAff_eq]
      · have hass : π.assign q = none := by simp [π, hq1]
        rw [AffineRestriction.extend_of_none π y hass]
        simp [hq1]
    simp only [evalForm_eq_sum]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have he1 : ∑ j' ∈ Finset.univ.erase j,
        (if j' = j then evalAff affB y else f₀ (i, j') * boolToF2 (z j')) =
        ∑ j' ∈ Finset.univ.erase j, f₀ (i, j') * boolToF2 (z j') :=
      Finset.sum_congr rfl fun j' hj' => by simp [(Finset.mem_erase.1 hj').1]
    have he2 : ∑ u ∈ Finset.univ.erase i, ∑ j' : Fin ℓ,
        (if u = i then (if j' = j then evalAff affB y else f₀ (u, j') * boolToF2 (z j'))
        else f₀ (u, j') * y (u, j')) =
        ∑ u ∈ Finset.univ.erase i, ∑ j' : Fin ℓ, f₀ (u, j') * y (u, j') :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun j' _ => by
        simp [(Finset.mem_erase.1 hu).1]
    rw [he1, he2]
    have haff : evalAff affB y =
        (∑ u ∈ Finset.univ.erase i, ∑ j' : Fin ℓ, f₀ (u, j') * y (u, j')) + cB := by
      simp only [evalAff_eq, affB, evalForm_eq_sum, Fintype.sum_prod_type]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun j' _ => by
        simp [(Finset.mem_erase.1 hu).1]
    rw [haff]
    set A := ∑ u ∈ Finset.univ.erase i, ∑ j' : Fin ℓ, f₀ (u, j') * y (u, j')
    set B := ∑ j' ∈ Finset.univ.erase j, f₀ (i, j') * boolToF2 (z j')
    calc
      A + (B + c₀ + b) + B + A + c₀ = (A + A) + (B + B) + (c₀ + c₀) + b := by ac_rfl
      _ = b := by simp
  { path := s.path ++ [b]
    valid := G.validPath_append s.valid ⟨endpoint_isSink_false gc hg hH hG s, trivial⟩
    ρ := ρ'
    σ := σ'
    hGood := hGood'
    hlen := by simp; omega
    hbsize := by
      rw [bsize_eq_card_touchedBlocks, htouched, Finset.card_insert_of_notMem hi]
      rw [bsize_eq_card_touchedBlocks] at hbsize
      exact hbsize
    himp := fun y hy => by
      rw [G.pathSys_append, LinSys.satisfies_append_iff]
      refine ⟨s.himp y
        ((AffineRestriction.satisfies_toLinSys_compose_iff s.ρ π hdisj hind y).1 hy).1,
        ?_⟩
      simp only [ParityDAG.pathSys_cons, ParityDAG.pathSys_nil, LinSys.satisfies_cons_iff,
        LinSys.satisfies_nil, and_true, LinEq.satisfies_iff]
      exact hforces_f y hy
    branchA := s.branchA
    hbranch := by
      rw [bsize_eq_card_touchedBlocks, htouched, Finset.card_insert_of_notMem hi,
        List.length_append, List.length_singleton]
      have hbr := s.hbranch
      rw [bsize_eq_card_touchedBlocks] at hbr
      omega }

theorem WalkState.branchBUpdate_path (s : WalkState g H w G) (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ))
    (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2) (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) :
    (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).path = s.path ++ [b] := by
  unfold WalkState.branchBUpdate; rfl

theorem WalkState.branchBUpdate_ρ_implies (s : WalkState g H w G) (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ))
    (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2) (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) :
    (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).ρ.toLinSys.Implies
      s.ρ.toLinSys := fun y hy => by
  rw [WalkState.branchBUpdate] at hy
  dsimp only at hy
  exact ((AffineRestriction.satisfies_toLinSys_compose_iff s.ρ _ _ _ y).1 hy).1

theorem WalkState.branchBUpdate_ρ_assign_ne (s : WalkState g H w G) (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ))
    (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2) (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (hi : i ∉ touchedBlocks s.ρ)
    (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) {k : Fin ℓ} (hkj : k ≠ j) :
    (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).ρ.assign (i, k) =
      some (0, boolToF2 (z k)) := by
  have hnone : s.ρ.assign (i, k) = none := by
    by_contra hne
    exact hi ((mem_touchedBlocks_iff s.ρ i).2 ⟨k, Option.isSome_iff_ne_none.2 hne⟩)
  simp [WalkState.branchBUpdate, AffineRestriction.compose, hnone, hkj]

theorem WalkState.branchBUpdate_spanForms_le (s : WalkState g H w G) (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ))
    (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2) (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) :
    (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).ρ.toLinSys.spanForms ≤
      s.ρ.toLinSys.spanForms ⊔
        Submodule.span (ZMod 2) (branchBForms i j (G.query (G.endpoint G.src s.path)) : Set _) := by
  set f := G.query (G.endpoint G.src s.path)
  set V := s.ρ.toLinSys.spanForms
  rw [WalkState.branchBUpdate]
  dsimp only
  rw [AffineRestriction.spanForms_compose]
  refine sup_le le_sup_left (Submodule.span_le.2 ?_)
  rintro q ⟨a, hqa⟩
  rw [AffineRestriction.mem_toLinSys_iff] at hqa
  obtain ⟨p, b, hp, hpeq⟩ := hqa
  dsimp only at hp
  by_cases hp1 : p.1 = i
  · by_cases hp2 : p.2 = j
    · simp only [hp1, hp2, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      simp only [Prod.mk.injEq] at hpeq
      obtain ⟨rfl, _⟩ := hpeq
      have hp_eq : p = (i, j) := Prod.ext hp1 hp2
      rw [hp_eq]
      have hf_diff_V : f + (s.ρ.applyForm f).1 ∈ V := by
        have himp_eq : ∀ y, s.ρ.toLinSys.Satisfies y →
            LinEq.Satisfies y (f + (s.ρ.applyForm f).1, (s.ρ.applyForm f).2) := fun y hy => by
          have hyeq := (AffineRestriction.satisfies_toLinSys_iff s.ρ y).1 hy
          have hev := AffineRestriction.evalAff_applyForm s.ρ f y
          rw [← hyeq, evalAff_eq] at hev
          rw [LinEq.satisfies_iff, evalForm_add, ← hev, add_right_comm, zmod2_add_self, zero_add]
        have hmem := (LinSys.implies_eq_iff_mem_spanEqs
          (AffineRestriction.satisfiable_toLinSys s.ρ) _).1 himp_eq
        change f + (s.ρ.applyForm f).1 ∈ s.ρ.toLinSys.spanForms
        rw [← LinSys.map_fst_spanEqs]
        exact ⟨_, hmem, rfl⟩
      have hdecomp : Pi.single (i, j) (1 : ZMod 2) +
          (fun q : Fin m × Fin ℓ => if q.1 = i then 0 else (s.ρ.applyForm f).1 q) =
          (f + (s.ρ.applyForm f).1) + f +
          ∑ k ∈ Finset.univ.erase j, (s.ρ.applyForm f).1 (i, k) •
            Pi.single (i, k) (1 : ZMod 2) := by
        ext ⟨u, k'⟩
        by_cases hu : u = i
        · rw [hu]
          by_cases hk' : k' = j
          · rw [hk']
            simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, add_zero, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            have hsum0 : ∑ k ∈ Finset.univ.erase j,
                (s.ρ.applyForm f).1 (i, k) * (if (i, j) = (i, k) then (1 : ZMod 2) else 0) =
                0 := Finset.sum_eq_zero fun k hk => by
              have hne : (i, j) ≠ (i, k) := fun heq =>
                (Finset.mem_erase.1 hk).1 (congrArg Prod.snd heq).symm
              simp [hne]
            rw [hsum0, add_zero, add_assoc, add_comm ((s.ρ.applyForm f).1 (i, j)),
              ← add_assoc, zmod2_add_self, zero_add, hfij]
          · have hkmem : k' ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hk', Finset.mem_univ _⟩
            simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, add_zero, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            have hne : (i, k') ≠ (i, j) := fun heq => hk' (congrArg Prod.snd heq)
            simp only [hne, ↓reduceIte]
            have hsum : ∑ k ∈ Finset.univ.erase j,
                (s.ρ.applyForm f).1 (i, k) *
                  (if (i, k') = (i, k) then (1 : ZMod 2) else 0) =
                (s.ρ.applyForm f).1 (i, k') := by
              rw [Finset.sum_eq_single k']
              · simp
              · intro k _ hkne
                have : (i, k') ≠ (i, k) := fun heq => hkne (congrArg Prod.snd heq).symm
                simp [this]
              · intro hnot; exact absurd hkmem hnot
            rw [hsum]
            have hff : f (i, k') + (s.ρ.applyForm f).1 (i, k') + f (i, k') =
                (s.ρ.applyForm f).1 (i, k') := by
              rw [add_right_comm, zmod2_add_self, zero_add]
            rw [hff, zmod2_add_self]
        · have hne : (u, k') ≠ (i, j) := fun heq => hu (congrArg Prod.fst heq)
          simp only [Pi.add_apply, Pi.single_apply, hne, hu, ↓reduceIte, zero_add,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsum0 : ∑ k ∈ Finset.univ.erase j,
              (s.ρ.applyForm f).1 (i, k) * (if (u, k') = (i, k) then (1 : ZMod 2) else 0) =
              0 := Finset.sum_eq_zero fun k _ => by
            have : (u, k') ≠ (i, k) := fun heq => hu (congrArg Prod.fst heq)
            simp [this]
          rw [hsum0, add_zero, add_right_comm, zmod2_add_self, zero_add]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left hf_diff_V)
        (Submodule.mem_sup_right (Submodule.subset_span (by simp [branchBForms])))) ?_
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.mem_sup_right (Submodule.subset_span ?_))
      simp only [Finset.mem_coe, branchBForms, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨k, hk, rfl⟩
    · simp only [hp1, hp2, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      simp only [Prod.mk.injEq] at hpeq
      obtain ⟨rfl, _⟩ := hpeq
      rw [add_zero]
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      simp only [Finset.mem_coe, branchBForms, Finset.mem_insert, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact Or.inr ⟨p.2, hp2, by rw [← hp1]⟩
  · simp [hp1] at hp

/-- One-step deterministic choice of `(i, j, α, z)` when `f|_ρ` is non-constant. -/
theorem exists_branch_choices (hg : IsOneStifling g) (hH : IsGoodSet φ w H)
    (s : WalkState g H w G) (hbsize : bsize s.ρ < w / 2)
    (hnc : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 ≠ 0) :
    ∃ (i : Fin m) (j : Fin ℓ) (α : Bool) (z : Fin ℓ → Bool),
      (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1 ∧
      i ∉ touchedBlocks s.ρ ∧
      Function.update s.σ i (some α) ∈ H ∧
      ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α := by
  set f := G.query (G.endpoint G.src s.path)
  have hex : ∃ p : Fin m × Fin ℓ, (s.ρ.applyForm f).1 p = 1 := by
    by_contra hall
    push Not at hall
    apply hnc
    ext p
    rcases zmod2_eq_zero_or_one ((s.ρ.applyForm f).1 p) with h | h
    · exact h
    · exact absurd h (hall p)
  obtain ⟨⟨i, j⟩, hfij⟩ := hex
  have hi : i ∉ touchedBlocks s.ρ := fun hiI => by
    have hall : ∀ j' : Fin ℓ, (s.ρ.assign (i, j')).isSome := by
      rcases s.hGood.1 i with h1 | h2
      · exact h1
      · obtain ⟨j', hj'⟩ := (mem_touchedBlocks_iff s.ρ i).1 hiI
        simp [h2 j'] at hj'
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hall j)
    have h0 := s.ρ.applyForm_fst_eq_zero_of_some f ha
    exact absurd (hfij.symm.trans h0) (by decide)
  have hσi : s.σ i = none := by
    by_contra hne
    have him : i ∈ partialDom s.σ := (mem_partialDom_iff s.σ i).2 (Option.isSome_iff_ne_none.2 hne)
    rw [← s.hGood.2.1] at him
    exact hi him
  have hcard_lt : (partialDom s.σ).card < w := by
    rw [← s.hGood.2.1]
    have : bsize s.ρ < w / 2 := hbsize
    rw [bsize_eq_card_touchedBlocks] at this
    omega
  obtain ⟨α, hα⟩ := hH.2.2.2 s.σ s.hGood.2.2.1 hcard_lt i hσi
  obtain ⟨z, hz⟩ := hg.2 j α
  exact ⟨i, j, α, z, hfij, hi, hα, hz⟩

/-- Branch A increments `bsize s.ρ` by exactly `1`. -/
private theorem bsize_branchAUpdate (hg : IsOneStifling g) (s : WalkState g H w G)
    (hbsize : bsize s.ρ < w / 2)
    (i : Fin m) (hi : i ∉ touchedBlocks s.ρ) (α : Bool)
    (hα : Function.update s.σ i (some α) ∈ H) (β : Fin ℓ → Bool) (hβ : g β = α) :
    bsize (s.branchAUpdate hg hbsize i hi α hα β hβ).ρ = bsize s.ρ + 1 := by
  have ht : touchedBlocks (s.branchAUpdate hg hbsize i hi α hα β hβ).ρ =
      insert i (touchedBlocks s.ρ) := by
    ext u
    simp only [mem_touchedBlocks_iff, Finset.mem_insert]
    constructor
    · rintro ⟨j', hj'⟩
      by_cases hu : u = i
      · exact Or.inl hu
      · refine Or.inr ⟨j', ?_⟩
        cases hρu : s.ρ.assign (u, j') with
        | some _ => simp
        | none => simp [WalkState.branchAUpdate, AffineRestriction.compose, hρu, hu] at hj'
    · rintro (hu | ⟨j', hj'⟩)
      · subst hu
        refine ⟨⟨0, hg.1⟩, ?_⟩
        have hnone : s.ρ.assign (u, ⟨0, hg.1⟩) = none := by
          by_contra hne
          exact hi ((mem_touchedBlocks_iff s.ρ u).2
            ⟨⟨0, hg.1⟩, Option.isSome_iff_ne_none.2 hne⟩)
        simp [WalkState.branchAUpdate, AffineRestriction.compose, hnone]
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hj'
        exact ⟨j', by simp [WalkState.branchAUpdate, AffineRestriction.compose, ha]⟩
  rw [bsize_eq_card_touchedBlocks, ht, Finset.card_insert_of_notMem hi,
    ← bsize_eq_card_touchedBlocks]

/-- Branch B increments `bsize s.ρ` by exactly `1`. -/
private theorem bsize_branchBUpdate (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (s : WalkState g H w G)
    (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2) (i : Fin m) (j : Fin ℓ)
    (hfij : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 (i, j) = 1)
    (hi : i ∉ touchedBlocks s.ρ) (α : Bool) (hα : Function.update s.σ i (some α) ∈ H)
    (z : Fin ℓ → Bool) (hz : ∀ y : Fin ℓ → Bool, (∀ j', j' ≠ j → y j' = z j') → g y = α)
    (b : ZMod 2) :
    bsize (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).ρ = bsize s.ρ + 1 := by
  have ht : touchedBlocks (s.branchBUpdate gc hg hH hG hlen hbsize i j hfij α hα z hz b).ρ =
      insert i (touchedBlocks s.ρ) := by
    ext u
    simp only [mem_touchedBlocks_iff, Finset.mem_insert]
    constructor
    · rintro ⟨j', hj'⟩
      by_cases hu : u = i
      · exact Or.inl hu
      · refine Or.inr ⟨j', ?_⟩
        cases hρu : s.ρ.assign (u, j') with
        | some _ => simp
        | none => simp [WalkState.branchBUpdate, AffineRestriction.compose, hρu, hu] at hj'
    · rintro (hu | ⟨j', hj'⟩)
      · subst hu
        refine ⟨j, ?_⟩
        have hnone : s.ρ.assign (u, j) = none := by
          by_contra hne
          exact hi ((mem_touchedBlocks_iff s.ρ u).2 ⟨j, Option.isSome_iff_ne_none.2 hne⟩)
        simp [WalkState.branchBUpdate, AffineRestriction.compose, hnone]
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hj'
        exact ⟨j', by simp [WalkState.branchBUpdate, AffineRestriction.compose, ha]⟩
  rw [bsize_eq_card_touchedBlocks, ht, Finset.card_insert_of_notMem hi,
    ← bsize_eq_card_touchedBlocks]

/-- Recursive sampling distribution of the result returning final `WalkState`. -/
noncomputable def walkStep (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) :
    ℕ → WalkState g H w G → PMF (WalkState g H w G)
  | 0, s => PMF.pure s
  | fuel + 1, s => by
    classical
    exact
      if hlen : s.path.length < w / 2 then
        if hbsize : bsize s.ρ < w / 2 then
          if hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0 then
            walkStep gc hg hH hG fuel (s.extendConst gc hg hH hG hlen hconst)
          else
            let ch := exists_branch_choices hg hH s hbsize hconst
            let i := ch.choose
            let j := ch.choose_spec.choose
            let α := ch.choose_spec.choose_spec.choose
            let z := ch.choose_spec.choose_spec.choose_spec.choose
            let hspec := ch.choose_spec.choose_spec.choose_spec.choose_spec
            have hpre_ne : (gadgetPreimage g α).Nonempty :=
              hg.isOneSubspaceResilient.preimage_nonempty hg.1 α
            (uniformFintypePMF Bool).bind fun c =>
              if c then
                (uniformFinsetPMF (gadgetPreimage g α) hpre_ne).bind fun β =>
                  if hβ : g β = α then
                    walkStep gc hg hH hG fuel
                      (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
                  else PMF.pure s
              else
                (uniformFintypePMF (ZMod 2)).bind fun b =>
                  walkStep gc hg hH hG fuel
                    (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                      hspec.2.2.2 b)
        else PMF.pure s
      else PMF.pure s

theorem walkStep_zero (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (s : WalkState g H w G) :
    walkStep gc hg hH hG 0 s = PMF.pure s := by
  unfold walkStep; rfl

theorem walkStep_succ_of_not_hlen (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (fuel : ℕ) (s : WalkState g H w G)
    (h : ¬ s.path.length < w / 2) :
    walkStep gc hg hH hG (fuel + 1) s = PMF.pure s := by
  unfold walkStep; simp [h]

theorem walkStep_succ_of_not_hbsize (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (fuel : ℕ) (s : WalkState g H w G)
    (hlen : s.path.length < w / 2) (h : ¬ bsize s.ρ < w / 2) :
    walkStep gc hg hH hG (fuel + 1) s = PMF.pure s := by
  unfold walkStep; simp [hlen, h]

theorem walkStep_succ_const (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (fuel : ℕ) (s : WalkState g H w G)
    (hlen : s.path.length < w / 2) (hbsize : bsize s.ρ < w / 2)
    (hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0) :
    walkStep gc hg hH hG (fuel + 1) s =
      walkStep gc hg hH hG fuel (s.extendConst gc hg hH hG hlen hconst) := by
  conv_lhs => unfold walkStep
  simp [hlen, hbsize, hconst]

theorem walkStep_succ_nonconst (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (fuel : ℕ) (s : WalkState g H w G)
    (hlen : s.path.length < w / 2) (hbsize : bsize s.ρ < w / 2)
    (hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 ≠ 0) :
    let ch := exists_branch_choices hg hH s hbsize hconst
    let i := ch.choose
    let j := ch.choose_spec.choose
    let α := ch.choose_spec.choose_spec.choose
    let z := ch.choose_spec.choose_spec.choose_spec.choose
    let hspec := ch.choose_spec.choose_spec.choose_spec.choose_spec
    let hpre_ne : (gadgetPreimage g α).Nonempty :=
      hg.isOneSubspaceResilient.preimage_nonempty hg.1 α
    walkStep gc hg hH hG (fuel + 1) s =
      ((uniformFintypePMF Bool).bind fun c =>
        if c then
          (uniformFinsetPMF (gadgetPreimage g α) hpre_ne).bind fun β =>
            if hβ : g β = α then
              PMF.pure (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
            else PMF.pure s
        else
          (uniformFintypePMF (ZMod 2)).bind fun b =>
            PMF.pure
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                hspec.2.2.2 b)).bind (walkStep gc hg hH hG fuel) := by
  intro ch i j α z hspec hpre_ne
  conv_lhs => unfold walkStep
  simp only [hlen, ↓reduceDIte, hbsize, hconst, PMF.bind_bind]
  refine congrArg _ (funext fun c => ?_)
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
    rfl
  · simp only [↓reduceIte, PMF.bind_bind]
    refine PMF.ext fun s' => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun β => ?_
    by_cases hβmem : β ∈ (uniformFinsetPMF (gadgetPreimage g α) hpre_ne).support
    · rw [mem_support_uniformFinsetPMF_iff] at hβmem
      have hβ : g β = α := mem_gadgetPreimage_iff.1 hβmem
      have hpure :
          ((if h : g β = α then
              PMF.pure (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β h)
            else PMF.pure s).bind (walkStep gc hg hH hG fuel)) s' =
            walkStep gc hg hH hG fuel (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
              s' := by
        simp only [hβ, ↓reduceDIte, PMF.pure_bind]
      have hbind_eq :
          ∑' a, (if h : g β = α then
              PMF.pure (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β h)
            else PMF.pure s) a * walkStep gc hg hH hG fuel a s' =
            walkStep gc hg hH hG fuel (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
              s' := by
        simpa [PMF.bind_apply] using hpure
      rw [hbind_eq]
      have hlhs :
          (if h : g β = α then
              walkStep gc hg hH hG fuel (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β h)
            else PMF.pure s) s' =
            walkStep gc hg hH hG fuel (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
              s' := by
        simp only [hβ, ↓reduceDIte]
      exact congrArg₂ (· * ·) rfl hlhs
    · rw [PMF.mem_support_iff, not_not] at hβmem
      have h0 : uniformFinsetPMF (gadgetPreimage g α) hpre_ne β = 0 := hβmem
      change uniformFinsetPMF (gadgetPreimage g α) hpre_ne β * _ =
        uniformFinsetPMF (gadgetPreimage g α) hpre_ne β * _
      rw [h0, zero_mul, zero_mul]

/-- Every state in the support of `walkStep fuel s` is terminal when `fuel` is large enough. -/
theorem walkStep_support_terminal (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) :
    ∀ (fuel : ℕ) (s : WalkState g H w G),
      (w / 2 - s.path.length) + (w / 2 - bsize s.ρ) ≤ fuel →
      ∀ s' ∈ (walkStep gc hg hH hG fuel s).support,
        s'.path.length = w / 2 ∨ bsize s'.ρ = w / 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hfuel s' hs'
    simp only [walkStep, PMF.mem_support_pure_iff] at hs'
    subst hs'
    have := s'.hlen; have := s'.hbsize
    omega
  | succ fuel ih =>
    intro s hfuel s' hs'
    unfold walkStep at hs'
    dsimp only at hs'
    split_ifs at hs' with hlen hbsize hconst
    · refine ih _ ?_ s' hs'
      simp only [WalkState.extendConst, List.length_append, List.length_singleton]
      omega
    · rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨c, _, hc⟩ := hs'
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff] at hc
        obtain ⟨b, _, hb⟩ := hc
        refine ih _ ?_ s' hb
        let ch := exists_branch_choices hg hH s hbsize hconst
        have h1 : (s.branchBUpdate gc hg hH hG hlen hbsize ch.choose ch.choose_spec.choose
            ch.choose_spec.choose_spec.choose_spec.choose_spec.1
            ch.choose_spec.choose_spec.choose
            ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
            ch.choose_spec.choose_spec.choose_spec.choose
            ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 b).path.length =
            s.path.length + 1 := by simp [WalkState.branchBUpdate]
        have h3 := bsize_branchBUpdate gc hg hH hG s hlen hbsize ch.choose ch.choose_spec.choose
          ch.choose_spec.choose_spec.choose_spec.choose_spec.1
          ch.choose_spec.choose_spec.choose_spec.choose_spec.2.1
          ch.choose_spec.choose_spec.choose
          ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
          ch.choose_spec.choose_spec.choose_spec.choose
          ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 b
        omega
      · simp only [↓reduceIte, PMF.mem_support_bind_iff] at hc
        obtain ⟨β, hβmem, hβs⟩ := hc
        rw [mem_support_uniformFinsetPMF_iff] at hβmem
        let ch := exists_branch_choices hg hH s hbsize hconst
        have hβ : g β = ch.choose_spec.choose_spec.choose := mem_gadgetPreimage_iff.1 hβmem
        simp only [hβ, ↓reduceDIte] at hβs
        refine ih _ ?_ s' hβs
        have h1 : (s.branchAUpdate hg hbsize ch.choose
            ch.choose_spec.choose_spec.choose_spec.choose_spec.2.1
            ch.choose_spec.choose_spec.choose
            ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 β hβ).path.length =
            s.path.length := rfl
        have h2 := bsize_branchAUpdate hg s hbsize ch.choose
          ch.choose_spec.choose_spec.choose_spec.choose_spec.2.1
          ch.choose_spec.choose_spec.choose
          ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 β hβ
        omega
    · simp only [PMF.mem_support_pure_iff] at hs'
      subst hs'
      have := s'.hbsize
      exact Or.inr (by omega)
    · simp only [PMF.mem_support_pure_iff] at hs'
      subst hs'
      have := s'.hlen
      exact Or.inl (by omega)

/-- Martingale potential for the result: `2 * branchA + (w / 2 - bsize ρ)` (scaled by 2 so it
is a natural number!). -/
private def branchAPotential (s : WalkState g H w G) : ℝ≥0∞ :=
  ((2 * s.branchA + (w / 2 - bsize s.ρ) : ℕ) : ℝ≥0∞)

/-- Exact martingale property of `branchAPotential` under `walkStep`. -/
private theorem pmfExpect_branchAPotential (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) :
    ∀ (fuel : ℕ) (s : WalkState g H w G),
      pmfExpect (walkStep gc hg hH hG fuel s) branchAPotential = branchAPotential s := by
  intro fuel
  induction fuel with
  | zero => intro s; simp [walkStep, pmfExpect_pure]
  | succ fuel ih =>
    intro s
    conv_lhs => unfold walkStep
    dsimp only
    split_ifs with hlen hbsize hconst
    · rw [ih]
      rfl
    · let ch := exists_branch_choices hg hH s hbsize hconst
      let i := ch.choose
      let j := ch.choose_spec.choose
      let α := ch.choose_spec.choose_spec.choose
      let z := ch.choose_spec.choose_spec.choose_spec.choose
      let hspec := ch.choose_spec.choose_spec.choose_spec.choose_spec
      let hpre_ne : (gadgetPreimage g α).Nonempty :=
        hg.isOneSubspaceResilient.preimage_nonempty hg.1 α
      rw [pmfExpect_bind, pmfExpect_uniformOfFintype]
      simp only [Fintype.card_bool, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
 -- Branch A expectation
      have hA : pmfExpect
          ((uniformFinsetPMF (gadgetPreimage g α) hpre_ne).bind fun β =>
            if hβ : g β = α then
              walkStep gc hg hH hG fuel
                (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
            else PMF.pure s)
          branchAPotential = ((2 * s.branchA + (w / 2 - bsize s.ρ) + 1 : ℕ) : ℝ≥0∞) := by
        rw [pmfExpect_bind, pmfExpect_uniformOfFinset]
        have hterm : ∀ β ∈ gadgetPreimage g α,
            pmfExpect (if hβ : g β = α then
              walkStep gc hg hH hG fuel
                (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
            else PMF.pure s) branchAPotential =
              ((2 * s.branchA + (w / 2 - bsize s.ρ) + 1 : ℕ) : ℝ≥0∞) := by
          intro β hβmem
          have hβ : g β = α := mem_gadgetPreimage_iff.1 hβmem
          simp only [hβ, ↓reduceDIte, ih, branchAPotential]
          have hbA : (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ).branchA =
              s.branchA + 1 := rfl
          have hbs := bsize_branchAUpdate hg s hbsize i hspec.2.1 α hspec.2.2.1 β hβ
          rw [hbA, hbs]
          congr 1
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hpos : (gadgetPreimage g α).card ≠ 0 := hpre_ne.card_ne_zero
        rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hpos) (ENNReal.natCast_ne_top _), one_mul]
 -- Branch B expectation
      have hB : pmfExpect
          ((uniformFintypePMF (ZMod 2)).bind fun b =>
            walkStep gc hg hH hG fuel
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                hspec.2.2.2 b))
          branchAPotential = ((2 * s.branchA + (w / 2 - bsize s.ρ) - 1 : ℕ) : ℝ≥0∞) := by
        rw [pmfExpect_bind, pmfExpect_uniformOfFintype]
        have hterm : ∀ b : ZMod 2,
            pmfExpect (walkStep gc hg hH hG fuel
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                hspec.2.2.2 b)) branchAPotential =
              ((2 * s.branchA + (w / 2 - bsize s.ρ) - 1 : ℕ) : ℝ≥0∞) := by
          intro b
          rw [ih, branchAPotential]
          have hbB : (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                hspec.2.2.2 b).branchA = s.branchA := rfl
          have hbs := bsize_branchBUpdate gc hg hH hG s hlen hbsize i j hspec.1 hspec.2.1
            α hspec.2.2.1 z hspec.2.2.2 b
          rw [hbB, hbs]
          congr 1
          omega
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
        have h2ne : ((2 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
        rw [ENNReal.inv_mul_cancel h2ne (ENNReal.natCast_ne_top _), one_mul]
      change (2 : ℝ≥0∞)⁻¹ * (pmfExpect _ branchAPotential + pmfExpect _ branchAPotential) =
        branchAPotential s
      rw [hA, hB]
      have hpos : 1 ≤ 2 * s.branchA + (w / 2 - bsize s.ρ) := by omega
      have hsum : (((2 * s.branchA + (w / 2 - bsize s.ρ) + 1 : ℕ) : ℝ≥0∞) +
          ((2 * s.branchA + (w / 2 - bsize s.ρ) - 1 : ℕ) : ℝ≥0∞)) =
          (2 : ℝ≥0∞) * branchAPotential s := by
        have h2c : (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) := rfl
        rw [h2c, branchAPotential, ← Nat.cast_add, ← Nat.cast_mul]
        congr 1
        omega
      rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    · simp [pmfExpect_pure]
    · simp [pmfExpect_pure]

/-- with probability at least `1 / 4`, the sampled path has length at least
`(w - 1) / 6` (equivalently `6 * s.path.length + 1 ≥ w`). -/
theorem prob_path_length_ge (gc : GadgetCNF g) (hg : IsOneStifling g)
    (hH : IsGoodSet φ w H) (hG : G.Refutes (liftCNF gc φ)) (hw : 0 < w) :
    ((4 : ℝ≥0∞)⁻¹) ≤
      pmfProb (walkStep gc hg hH hG (2 * (w / 2)) (WalkState.init hH))
        {s | ((w : ℝ) - 1) / 6 ≤ (s.path.length : ℝ)} := by
  set D := walkStep gc hg hH hG (2 * (w / 2)) (WalkState.init hH)
  set k := w / 2
  by_cases hk0 : k = 0
  · -- When `k = 0`, `w = 1`, so `(w - 1) / 6 = 0 ≤ path.length` holds with probability `1 ≥ 1/4`.
    have hw1 : w = 1 := by omega
    have hall : pmfProb D {s | ((w : ℝ) - 1) / 6 ≤ (s.path.length : ℝ)} = 1 := by
      have : {s : WalkState g H w G | ((w : ℝ) - 1) / 6 ≤ (s.path.length : ℝ)} = Set.univ := by
        ext s; simp [hw1]
      rw [this, pmfProb_eq_expect]
      simpa using pmfExpect_const D 1
    rw [hall]
    exact ENNReal.inv_le_one.2 (by norm_num)
 -- For `k ≥ 1`: every state in `D.support` with `3 * path.length < k` satisfies `3 *
 -- branchAPotential ≥
 -- 4 * k`.
  have hterm : ∀ s ∈ D.support, s.path.length = k ∨ bsize s.ρ = k :=
    walkStep_support_terminal gc hg hH hG (2 * k) (WalkState.init hH) (by omega)
  let Bad : Set (WalkState g H w G) := {s | 3 * s.path.length < k}
  have hbad_pot : ∀ s ∈ D.support, s ∈ Bad → ((4 * k : ℕ) : ℝ≥0∞) ≤ 3 * branchAPotential s := by
    intro s hs hbad
    have hlt : 3 * s.path.length < k := hbad
    have hbs : bsize s.ρ = k := (hterm s hs).resolve_left (by omega)
    have hbr := s.hbranch
    rw [branchAPotential, hbs, Nat.sub_self, add_zero]
    have h3 : (3 : ℝ≥0∞) * ((2 * s.branchA : ℕ) : ℝ≥0∞) = ((3 * (2 * s.branchA) : ℕ) : ℝ≥0∞) := by
      push_cast; rfl
    rw [h3]
    exact Nat.cast_le.2 (by omega)
  have hmarkov : ((4 * k : ℕ) : ℝ≥0∞) * pmfProb D Bad ≤ 3 * pmfExpect D branchAPotential := by
    calc
      ((4 * k : ℕ) : ℝ≥0∞) * pmfProb D Bad
          = pmfExpect D (fun s => ((4 * k : ℕ) : ℝ≥0∞) * Bad.indicator (fun _ => 1) s) := by
        rw [pmfProb_eq_expect, pmfExpect_const_mul]
      _ ≤ pmfExpect D (fun s => 3 * branchAPotential s) := by
        refine pmfExpect_mono_on_support D fun s hs => ?_
        by_cases hsb : s ∈ Bad
        · rw [Set.indicator_of_mem hsb, mul_one]
          exact hbad_pot s hs hsb
        · simp [hsb]
      _ = 3 * pmfExpect D branchAPotential := pmfExpect_const_mul D 3 branchAPotential
  have hexp : pmfExpect D branchAPotential = (k : ℝ≥0∞) := by
    rw [pmfExpect_branchAPotential, branchAPotential]
    simp only [WalkState.init, bsize_empty, mul_zero, zero_add, Nat.sub_zero]
    rfl
  rw [hexp] at hmarkov
  have hbad_le : pmfProb D Bad ≤ (3 : ℝ≥0∞) / 4 := by
    have hkne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hk0
    have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have h4 : (4 : ℝ≥0∞) * pmfProb D Bad ≤ 3 := by
      have h1 : (4 * pmfProb D Bad) * (k : ℝ≥0∞) ≤ 3 * (k : ℝ≥0∞) := by
        have hmul : ((4 * k : ℕ) : ℝ≥0∞) = 4 * (k : ℝ≥0∞) := by push_cast; rfl
        rw [hmul] at hmarkov
        calc
          4 * pmfProb D Bad * (k : ℝ≥0∞) = 4 * (k : ℝ≥0∞) * pmfProb D Bad := mul_right_comm _ _ _
          _ ≤ 3 * (k : ℝ≥0∞) := hmarkov
      have h2 := mul_le_mul' h1 (le_refl (k : ℝ≥0∞)⁻¹)
      rw [mul_assoc, ENNReal.mul_inv_cancel hkne hktop, mul_one] at h2
      rw [mul_assoc, ENNReal.mul_inv_cancel hkne hktop, mul_one] at h2
      exact h2
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact h4
  have hgood_ge : (4 : ℝ≥0∞)⁻¹ ≤ pmfProb D Badᶜ := by
    have hsum := pmfProb_compl_add D Bad
    have h34 : (3 : ℝ≥0∞) / 4 + (4 : ℝ≥0∞)⁻¹ = 1 := by
      rw [div_eq_mul_inv]
      have : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + 1 * (4 : ℝ≥0∞)⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ := by
        rw [← add_mul]; norm_num
      rw [one_mul] at this
      rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    by_contra hlt
    push Not at hlt
    have hfin : pmfProb D Bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one D Bad)
    have hlt2 : pmfProb D Bad + pmfProb D Badᶜ < (3 : ℝ≥0∞) / 4 + (4 : ℝ≥0∞)⁻¹ :=
      ENNReal.add_lt_add_of_le_of_lt hfin hbad_le hlt
    rw [hsum, h34] at hlt2
    exact lt_irrefl _ hlt2
  refine hgood_ge.trans (pmfProb_mono D fun s hs => ?_)
  have hge : k ≤ 3 * s.path.length := Nat.le_of_not_lt hs
  have h6 : w - 1 ≤ 6 * s.path.length := by omega
  have h6r : ((w : ℝ) - 1) ≤ 6 * (s.path.length : ℝ) := by
    have : ((w - 1 : ℕ) : ℝ) ≤ (6 * s.path.length : ℕ) := Nat.cast_le.2 h6
    rw [Nat.cast_sub hw, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
    exact this
  change ((w : ℝ) - 1) / 6 ≤ (s.path.length : ℝ)
  linarith


end RandomWalk

end CslibFrontier.Logics.Propositional.ResXor

end
