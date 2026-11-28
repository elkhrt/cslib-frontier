module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CDCL.UnitProp

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Tauto

/-!
# Classical CDCL Implication Graphs, Conflict Cuts, and UIPs

Implication graphs associated with classical CDCL conflict trails over `Cslib.Logic.PL`, conflict
cuts, semantic characterizations of conflict clauses, unique implication points (UIPs), and
asserting cut clauses.

## Main definitions

* `CslibFrontier.Logics.Propositional.CDCL.ImplVertex`,
  `CslibFrontier.Logics.Propositional.CDCL.ImplEdge`,
  `CslibFrontier.Logics.Propositional.CDCL.ImplWalk`
* `CslibFrontier.Logics.Propositional.CDCL.ConflictCut`,
  `CslibFrontier.Logics.Propositional.CDCL.CutCrosses`
* `CslibFrontier.Logics.Propositional.CDCL.IsUIP`,
  `CslibFrontier.Logics.Propositional.CDCL.IsCutClause`,
  `CslibFrontier.Logics.Propositional.CDCL.IsAssertingCutClause`

## Main results

* `CslibFrontier.Logics.Propositional.CDCL.prop_sem_cc`,
  `CslibFrontier.Logics.Propositional.CDCL.prop_sem_cc_minimal`: equivalence between conflict cuts
  in the implication graph and conflict clauses derivable by unit propagation.
* `CslibFrontier.Logics.Propositional.CDCL.prop_sem_uip`: characterization of unique implication
  points via asserting cut clauses.
-/

public section

namespace CslibFrontier.Logics.Propositional.CDCL

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Implication Graph, Walks, and Conflict Cuts -/

/-- Vertices of the classical implication graph: `some x` for unit literal `x` and `none` for the
conflict vertex `⊥`. -/
abbrev ImplVertex (V : Type*) : Type _ := Option (Literal V)

/-- Directed edges `(u, v)` of the implication graph of `ct`: an edge `(some x, some y)` means
`¬x` is a falsified antecedent literal (`¬x ≠ y`) in the reason clause of propagated unit `y`, and
`(some x, none)` means `¬x ∈ ct.botReason`. -/
def ImplEdge {φ : Set (Clause V)} (ct : ClassConflictTrail φ) :
    ImplVertex V → ImplVertex V → Prop
  | some x, some y => ∃ R, ⟨y, some R⟩ ∈ ct.trail ∧ x.negate ∈ R ∧ x.negate ≠ y
  | some x, none => x.negate ∈ ct.botReason
  | none, _ => False

/-- Explicit vertex-list walk in the implication graph from `u` to `w`. -/
inductive ImplWalk {φ : Set (Clause V)} (ct : ClassConflictTrail φ) :
    ImplVertex V → ImplVertex V → List (ImplVertex V) → Prop
  | nil (v : ImplVertex V) : ImplWalk ct v v [v]
  | cons {u v w : ImplVertex V} {p : List (ImplVertex V)}
      (he : ImplEdge ct u v) (hp : ImplWalk ct v w p) :
      ImplWalk ct u w (u :: p)

/-- The starting vertex of a walk belongs to the walk. -/
theorem ImplWalk.head_mem {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u w : ImplVertex V} {p : List (ImplVertex V)} (hp : ImplWalk ct u w p) : u ∈ p := by
  cases hp <;> exact List.mem_cons_self ..

/-- The ending vertex of a walk belongs to the walk. -/
theorem ImplWalk.last_mem {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u w : ImplVertex V} {p : List (ImplVertex V)} (hp : ImplWalk ct u w p) : w ∈ p := by
  induction hp with
  | nil _ => exact List.mem_cons_self ..
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Concatenating two walks `u ↝ v` and `v ↝ w` yields a walk `u ↝ w` whose vertex set is
precisely the union of the two walks. -/
theorem ImplWalk.concat {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u v w : ImplVertex V} {p₁ p₂ : List (ImplVertex V)}
    (hp₁ : ImplWalk ct u v p₁) (hp₂ : ImplWalk ct v w p₂) :
    ∃ p, ImplWalk ct u w p ∧ ∀ z, z ∈ p ↔ z ∈ p₁ ∨ z ∈ p₂ := by
  induction hp₁ with
  | nil a =>
    refine ⟨p₂, hp₂, fun z ↦ ⟨fun h ↦ Or.inr h, ?_⟩⟩
    rintro (h | h)
    · rw [List.mem_singleton.mp h]; exact hp₂.head_mem
    · exact h
  | cons he _ ih =>
    rcases ih hp₂ with ⟨p, hp, hmem⟩
    refine ⟨_ :: p, .cons he hp, fun z ↦ ?_⟩
    simp only [List.mem_cons, hmem]
    tauto

/-- Splitting a walk `u ↝ w` at any intermediate vertex `v ∈ p` into prefix and suffix walks. -/
theorem ImplWalk.split_at {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u w v : ImplVertex V} {p : List (ImplVertex V)}
    (hp : ImplWalk ct u w p) (hv : v ∈ p) :
    ∃ p₁ p₂, ImplWalk ct u v p₁ ∧ ImplWalk ct v w p₂ ∧
      (∀ z ∈ p₁, z ∈ p) ∧ (∀ z ∈ p₂, z ∈ p) := by
  induction hp with
  | nil a =>
    rcases List.mem_singleton.mp hv with rfl
    exact ⟨[v], [v], .nil v, .nil v, fun _ h ↦ h, fun _ h ↦ h⟩
  | @cons a b c rest he hrest ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨[v], v :: rest, .nil v, .cons he hrest,
        fun z hz ↦ List.mem_singleton.mp hz ▸ List.mem_cons_self .., fun _ h ↦ h⟩
    · rcases ih hv' with ⟨p₁, p₂, hp₁, hp₂, hsub₁, hsub₂⟩
      refine ⟨a :: p₁, p₂, .cons he hp₁, hp₂, ?_, fun z hz ↦ List.mem_cons_of_mem _ (hsub₂ z hz)⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub₁ z hz')

/-- Every literal `x` at the source of an implication edge belongs to `classTrailLits ct.trail`. -/
theorem implEdge_mem_left {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {x : Literal V} {v : ImplVertex V} (he : ImplEdge ct (some x) v) :
    x ∈ classTrailLits ct.trail := by
  cases v with
  | none =>
    have hbot := (classUnitPropBot_iff ..).mp ct.bot_prop x.negate he
    rwa [negate_negate] at hbot
  | some y =>
    rcases he with ⟨R, hmem, hxR, hne'⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    have hspec := ct.valid.getElem_spec hj
    rw [hget] at hspec
    have hxin := hspec.2.others x.negate hxR hne'
    rw [negate_negate] at hxin
    rcases (mem_classTrailLits_iff ..).mp hxin with ⟨e, he_take, rfl⟩
    exact (mem_classTrailLits_iff ..).mpr ⟨e, List.mem_of_mem_take he_take, rfl⟩

/-- Every implication edge between trail literals goes strictly forward in trail index order
(the implication graph is a DAG). -/
theorem implEdge_index_lt {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {i j : ℕ} (hi : i < ct.trail.length) (hj : j < ct.trail.length)
    (he : ImplEdge ct (some (ct.trail[i]).lit) (some (ct.trail[j]).lit)) :
    i < j := by
  rcases he with ⟨R, hmem, hxR, _⟩
  obtain ⟨j', hj', hget'⟩ := List.getElem_of_mem hmem
  have hj_eq : j' = j := ct.valid.nodup_vars hj' hj (by rw [hget'])
  subst hj_eq
  have hspec := ct.valid.getElem_spec hj'
  rw [hget'] at hspec
  have hne' : (ct.trail[i]).lit.negate ≠ (ct.trail[j']).lit := by
    intro heq
    have h1 := congrArg Prod.fst heq
    simp only [Std.Sat.Literal.negate] at h1
    have hij := ct.valid.nodup_vars hi hj' h1
    subst hij
    have h2 := congrArg Prod.snd heq
    simp [Std.Sat.Literal.negate] at h2
  have hxin := hspec.2.others _ hxR hne'
  rw [negate_negate] at hxin
  rcases (mem_classTrailLits_iff ..).mp hxin with ⟨e, he_take, helit⟩
  obtain ⟨i', hi', hget_i'⟩ := List.getElem_of_mem he_take
  have hi'_lt : i' < j' := by
    have : i' < (ct.trail.take j').length := hi'
    rw [List.length_take] at this
    omega
  have hi'_len : i' < ct.trail.length := lt_trans hi'_lt hj'
  have hget_orig : (ct.trail[i']).lit = (ct.trail[i]).lit := by
    rw [← List.getElem_take (h := hi'), hget_i', helit]
  have hi_eq : i' = i := ct.valid.nodup_vars hi'_len hi (by rw [hget_orig])
  omega

/-- Every walk between trail literals is monotonically nondecreasing in trail index, and strictly
increasing if the walk has distinct endpoints. -/
theorem implWalk_index_le {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u w : ImplVertex V} {p : List (ImplVertex V)} (hp : ImplWalk ct u w p) :
    ∀ {i j : ℕ} (hi : i < ct.trail.length) (hj : j < ct.trail.length),
      u = some (ct.trail[i]).lit → w = some (ct.trail[j]).lit →
      i ≤ j ∧ (u ≠ w → i < j) := by
  induction hp with
  | nil v =>
    intro i j hi hj hu hw
    have heq : (ct.trail[i]).lit = (ct.trail[j]).lit := Option.some.inj (hu.symm.trans hw)
    have hij : i = j := ct.valid.nodup_vars hi hj (by rw [heq])
    subst hij
    exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
  | @cons a b c rest he hrest ih =>
    intro i j hi hj ha hc
    cases b with
    | none =>
      cases hrest with
      | nil _ => simp at hc
      | cons hbad _ => exact hbad.elim
    | some y =>
      cases ha
      have hy_mem : y ∈ classTrailLits ct.trail := by
        rcases he with ⟨R, hmem, _, _⟩
        exact (mem_classTrailLits_iff ..).mpr ⟨⟨y, some R⟩, hmem, rfl⟩
      rcases (mem_classTrailLits_iff ..).mp hy_mem with ⟨e, he_mem, rfl⟩
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem he_mem
      have hik : i < k := implEdge_index_lt hi hk (hgetk ▸ he)
      have ⟨hkj, _⟩ := ih hk hj (by rw [hgetk]) hc
      exact ⟨le_of_lt (lt_of_lt_of_le hik hkj), fun _ ↦ lt_of_lt_of_le hik hkj⟩

/-- Decisions have in-degree 0 in the implication graph. -/
theorem not_implEdge_to_decision {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u : ImplVertex V} {d : Literal V} (hd : ⟨d, none⟩ ∈ ct.trail) :
    ¬ ImplEdge ct u (some d) := by
  cases u with
  | none => intro h; exact h
  | some x =>
    rintro ⟨R, hmem, _, _⟩
    obtain ⟨i, hi, hgeti⟩ := List.getElem_of_mem hd
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hmem
    have hij : i = j := ct.valid.nodup_vars hi hj (by rw [hgeti, hgetj])
    subst hij
    rw [hgeti] at hgetj
    have := congrArg ClassTrailEntry.reason hgetj
    simp at this

/-- Predicate: `d` is a decision literal on `ct`. -/
def IsClassDecision {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (d : Literal V) : Prop :=
  ⟨d, none⟩ ∈ ct.trail

/-- A **conflict cut** `(S, T)` of the implication graph (`T = Sᶜ`): `S` consists of trail unit
vertices, contains all decisions, and excludes the conflict vertex `none` (`⊥`). -/
def ConflictCut {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (S : Set (ImplVertex V)) : Prop :=
  (∀ d, IsClassDecision ct d → some d ∈ S) ∧
  none ∉ S ∧
  ∀ v ∈ S, ∃ x ∈ classTrailLits ct.trail, v = some x

/-- Literal `x` has an outgoing edge `(some x, v)` crossing the cut `(S, Sᶜ)`. -/
def CutCrosses {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (S : Set (ImplVertex V))
    (x : Literal V) : Prop :=
  some x ∈ S ∧ ∃ v, v ∉ S ∧ ImplEdge ct (some x) v

/-- Any walk from a vertex in `S` to a vertex outside `S` crosses `(S, Sᶜ)` at some vertex `some x`
on the walk. -/
theorem implWalk_exists_cut_crossing {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {S : Set (ImplVertex V)} (hcut : ConflictCut ct S)
    {u w : ImplVertex V} {p : List (ImplVertex V)}
    (hp : ImplWalk ct u w p) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ x : Literal V, some x ∈ p ∧ CutCrosses ct S x := by
  induction hp with
  | nil v => exact (hw hu).elim
  | @cons a b c rest he hrest ih =>
    by_cases hb : b ∈ S
    · rcases ih hb hw with ⟨x, hxp, hcross⟩
      exact ⟨x, List.mem_cons_of_mem _ hxp, hcross⟩
    · rcases hcut.2.2 a hu with ⟨x, _, rfl⟩
      exact ⟨x, List.mem_cons_self .., hu, b, hb, he⟩

/-! ### Conflict Cuts and Semantic Conflict Clauses -/

/-- Let `ct` be a classical conflict trail
and `C` a clause with `¬C ⊆ U` (`negLitSet C ⊆ classTrailLits ct.trail`). The following three
statements are equivalent:
1. Classical unit propagation starting with units `¬C` and clauses `ct.reasonClauses` derives `⊥`.
2. Every walk in the implication graph from a decision to `⊥` passes through some `x ∈ ¬C`.
3. `C` is a weakening of a conflict-cut clause. -/
theorem prop_sem_cc {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (C : Clause V)
    (hCsub : negLitSet C ⊆ classTrailLits ct.trail) :
    let hCcons : ConsistentLitSet (negLitSet C) :=
      (consistentLitSet_iff _).mpr fun x hx hxn ↦
        (consistentLitSet_iff _).mp ct.valid.consistent x (hCsub hx) (hCsub hxn)
    (ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hCcons) .bot ↔
      ∀ d p, IsClassDecision ct d → ImplWalk ct (some d) none p →
        ∃ x : Literal V, some x ∈ p ∧ x.negate ∈ C) ∧
    ((∀ d p, IsClassDecision ct d → ImplWalk ct (some d) none p →
        ∃ x : Literal V, some x ∈ p ∧ x.negate ∈ C) ↔
      ∃ S : Set (ImplVertex V), ConflictCut ct S ∧
        ∀ x : Literal V, CutCrosses ct S x → x.negate ∈ C) := by
  intro hCcons
  -- Direction (1 → 2): contrapositive via the falsify-walk assignment.
  have h12 : ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hCcons) .bot →
      ∀ d p, IsClassDecision ct d → ImplWalk ct (some d) none p →
        ∃ x : Literal V, some x ∈ p ∧ x.negate ∈ C := by
    intro hup d p hd hp
    by_contra hnone
    push Not at hnone
    classical
    let σ : V → Bool := fun v ↦
      if hv : ∃ ℓ ∈ classTrailLits ct.trail, ℓ.1 = v then
        let ℓ := hv.choose
        if some ℓ ∈ p then !ℓ.2 else ℓ.2
      else false
    have hσ_trail : ∀ ℓ ∈ classTrailLits ct.trail,
        Literal.eval σ ℓ = if some ℓ ∈ p then false else true := by
      intro ℓ hℓ
      have hv : ∃ u ∈ classTrailLits ct.trail, u.1 = ℓ.1 := ⟨ℓ, hℓ, rfl⟩
      have hch_eq : hv.choose = ℓ := by
        rcases hv.choose_spec with ⟨hu_mem, hu_var⟩
        rcases (mem_classTrailLits_iff ..).mp hu_mem with ⟨e₁, he₁, he₁_eq⟩
        rcases (mem_classTrailLits_iff ..).mp hℓ with ⟨e₂, he₂, he₂_eq⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
        have hij : i = j := ct.valid.nodup_vars hi hj (by rw [he₁_eq, he₂_eq]; exact hu_var)
        subst hij
        rw [← he₁_eq, ← he₂_eq]
      rw [Literal.eval_mk]
      simp only [σ, hv, ↓reduceDIte, hch_eq]
      split_ifs <;> cases ℓ.2 <;> rfl
    have hpred : ∀ {u w : ImplVertex V} {q : List (ImplVertex V)},
        ImplWalk ct u w q → ∀ z ∈ q, z ≠ u →
          ∃ x : Literal V, some x ∈ q ∧ ImplEdge ct (some x) z := by
      intro u w q hq
      induction hq with
      | nil a =>
        intro z hz hne
        exact (hne (List.mem_singleton.mp hz)).elim
      | @cons a b c rest he hrest ih =>
        intro z hz hne
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hne rfl).elim
        · by_cases hzb : z = b
          · subst hzb
            cases a with
            | none => exact he.elim
            | some x => exact ⟨x, List.mem_cons_self .., he⟩
          · rcases ih z hz' hzb with ⟨x, hxq, hxe⟩
            exact ⟨x, List.mem_cons_of_mem _ hxq, hxe⟩
    have hσC : ∀ u ∈ negLitSet C, Literal.eval σ u = true := by
      intro u hu
      rw [hσ_trail u (hCsub hu)]
      have hnotp : some u ∉ p := fun hm ↦ hnone u hm ((mem_negLitSet_iff C u).mp hu)
      simp [hnotp]
    have hσR : ∀ R ∈ ct.reasonClauses, R.eval σ = true := by
      intro R hR
      rcases (ClassConflictTrail.mem_reasonClauses_iff ct R).mp hR with rfl | ⟨e, he_mem, hr⟩
      · rcases hpred hp none hp.last_mem (by simp) with ⟨x, hxp, hxe⟩
        have hx_trail : x ∈ classTrailLits ct.trail := implEdge_mem_left hxe
        have hσx : Literal.eval σ x = false := by
          rw [hσ_trail x hx_trail]; simp [hxp]
        have hσxn : Literal.eval σ x.negate = true := by
          rw [Literal.eval_negate, hσx]; rfl
        exact (Clause.eval_eq_true_iff σ ct.botReason).mpr
          ⟨x.negate, hxe, (Literal.eval_eq_true_iff σ x.negate).mp hσxn⟩
      · obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem he_mem
        have hspec := ct.valid.getElem_spec hj
        rw [hgetj, hr] at hspec
        by_cases hyp : some e.lit ∈ p
        · have hne_d : some e.lit ≠ some d := by
            intro heq
            have hlit : e.lit = d := Option.some.inj heq
            obtain ⟨i, hi, hgeti⟩ := List.getElem_of_mem hd
            have hij : i = j := ct.valid.nodup_vars hi hj (by rw [hgeti, hgetj, hlit])
            subst hij
            rw [hgeti] at hgetj
            have := congrArg ClassTrailEntry.reason hgetj
            rw [hr] at this
            simp at this
          rcases hpred hp (some e.lit) hyp hne_d with ⟨x, hxp, hxe⟩
          rcases hxe with ⟨R', hmem', hxR', hne_xy⟩
          obtain ⟨j', hj', hgetj'⟩ := List.getElem_of_mem hmem'
          have hjj' : j' = j := ct.valid.nodup_vars hj' hj (by rw [hgetj', hgetj])
          subst hjj'
          rw [hgetj] at hgetj'
          have hR_eq : R' = R := by
            have := congrArg ClassTrailEntry.reason hgetj'
            rw [hr] at this
            injection this with h
            exact h.symm
          subst hR_eq
          have hx_trail : x ∈ classTrailLits ct.trail :=
            implEdge_mem_left (ct := ct) (v := some e.lit) ⟨R', hmem', hxR', hne_xy⟩
          have hσx : Literal.eval σ x = false := by
            rw [hσ_trail x hx_trail]; simp [hxp]
          have hσxn : Literal.eval σ x.negate = true := by
            rw [Literal.eval_negate, hσx]; rfl
          exact (Clause.eval_eq_true_iff σ R').mpr
            ⟨x.negate, hxR', (Literal.eval_eq_true_iff σ x.negate).mp hσxn⟩
        · have hy_trail : e.lit ∈ classTrailLits ct.trail :=
            (mem_classTrailLits_iff ..).mpr ⟨e, he_mem, rfl⟩
          have hσy : Literal.eval σ e.lit = true := by
            rw [hσ_trail e.lit hy_trail]; simp [hyp]
          exact (Clause.eval_eq_true_iff σ R).mpr
            ⟨e.lit, hspec.2.mem, (Literal.eval_eq_true_iff σ e.lit).mp hσy⟩
    exact hup.sound hσR hσC
  -- Direction (2 → 3): explicit cut `S`.
  have h23 : (∀ d p, IsClassDecision ct d → ImplWalk ct (some d) none p →
        ∃ x : Literal V, some x ∈ p ∧ x.negate ∈ C) →
      ∃ S : Set (ImplVertex V), ConflictCut ct S ∧
        ∀ x : Literal V, CutCrosses ct S x → x.negate ∈ C := by
    intro hhit
    let S : Set (ImplVertex V) :=
      {v | ∃ x ∈ classTrailLits ct.trail, v = some x ∧
        ∃ d p, IsClassDecision ct d ∧ ImplWalk ct (some d) (some x) p ∧
          ∀ z : Literal V, some z ∈ p → z ≠ x → z.negate ∉ C}
    refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro d hd
      exact ⟨d, (mem_classTrailLits_iff ..).mpr ⟨⟨d, none⟩, hd, rfl⟩, rfl,
        d, [some d], hd, .nil _, fun z hz hne ↦ by
          rcases List.mem_singleton.mp hz with h
          exact (hne (Option.some.inj h)).elim⟩
    · rintro ⟨x, _, hEq, _⟩; simp at hEq
    · rintro v ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩
    · rintro x ⟨⟨x', _, hEq, d, p, hd, hp, havoid⟩, v, hv_notS, hedge⟩
      have hxx' : x' = x := Option.some.inj hEq.symm
      subst hxx'
      by_contra hxnotC
      rcases hp.concat (.cons hedge (.nil v)) with ⟨p', hp', hmem'⟩
      cases v with
      | none =>
        rcases hhit d p' hd hp' with ⟨z, hzp', hzC⟩
        rcases (hmem' (some z)).mp hzp' with hzp | htail
        · by_cases hzx : z = x'
          · exact hxnotC (hzx ▸ hzC)
          · exact havoid z hzp hzx hzC
        · rcases List.mem_cons.mp htail with h1 | h2
          · exact hxnotC ((Option.some.inj h1) ▸ hzC)
          · simp at h2
      | some y =>
        apply hv_notS
        have hy_trail : y ∈ classTrailLits ct.trail := by
          rcases hedge with ⟨R, hmem, _, _⟩
          exact (mem_classTrailLits_iff ..).mpr ⟨⟨y, some R⟩, hmem, rfl⟩
        refine ⟨y, hy_trail, rfl, d, p', hd, hp', fun z hzp' hzy hzC ↦ ?_⟩
        rcases (hmem' (some z)).mp hzp' with hzp | htail
        · by_cases hzx : z = x'
          · exact hxnotC (hzx ▸ hzC)
          · exact havoid z hzp hzx hzC
        · rcases List.mem_cons.mp htail with h1 | h2
          · exact hxnotC ((Option.some.inj h1) ▸ hzC)
          · rcases List.mem_singleton.mp h2 with h3
            exact hzy (Option.some.inj h3)
  -- Direction (3 → 1): replay unit propagation along the trail.
  have h31 : (∃ S : Set (ImplVertex V), ConflictCut ct S ∧
        ∀ x : Literal V, CutCrosses ct S x → x.negate ∈ C) →
      ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hCcons) .bot := by
    rintro ⟨S, hcut, hcross⟩
    have hreplay : ∀ (i : ℕ) (hi_le : i ≤ ct.trail.length),
        ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hCcons) .bot ∨
        ∃ (W : Set (Literal V)) (hW : ConsistentLitSet W),
          ClassUPReach ct.reasonClauses (.consistent (negLitSet C) hCcons) (.consistent W hW) ∧
          negLitSet C ⊆ W ∧
          ∀ j (hj : j < i),
            some (ct.trail[j]'(lt_of_lt_of_le hj hi_le)).lit ∉ S →
            (ct.trail[j]'(lt_of_lt_of_le hj hi_le)).lit ∈ W := by
      intro i
      induction i with
      | zero =>
        intro _
        exact Or.inr ⟨negLitSet C, hCcons, .refl, subset_rfl, fun _ hj _ ↦ by omega⟩
      | succ i ih =>
        intro hi_le
        rcases ih (Nat.le_of_succ_le hi_le) with hbot | ⟨W, hW, hreach, hCsubW, hcov⟩
        · exact Or.inl hbot
        · have hi_lt : i < ct.trail.length := Nat.lt_of_succ_le hi_le
          let y := (ct.trail[i]'hi_lt).lit
          by_cases hyS : some y ∈ S
          · refine Or.inr ⟨W, hW, hreach, hCsubW, fun j hj hjnotS ↦ ?_⟩
            by_cases hji : j < i
            · exact hcov j hji hjnotS
            · have hjeq : j = i := by omega
              subst hjeq
              exact (hjnotS hyS).elim
          · cases hr : (ct.trail[i]'hi_lt).reason with
            | none =>
              exfalso
              have hdec : IsClassDecision ct y := by
                have hmem := List.getElem_mem hi_lt
                rw [classTrailEntry_eq_mk hi_lt hr] at hmem
                exact hmem
              exact hyS (hcut.1 y hdec)
            | some R =>
              have hspec := ct.valid.getElem_spec hi_lt
              rw [hr] at hspec
              have hR_mem : R ∈ ct.reasonClauses :=
                (ClassConflictTrail.mem_reasonClauses_iff ct R).mpr
                  (Or.inr ⟨ct.trail[i]'hi_lt, List.getElem_mem hi_lt, hr⟩)
              have hall_other : ∀ l ∈ R, l ≠ y → l.negate ∈ W := by
                intro l hlR hne
                have hltake := hspec.2.others l hlR hne
                rcases (mem_classTrailLits_iff ..).mp hltake with ⟨e, he_take, helit⟩
                obtain ⟨j, hj_take, hgetj⟩ := List.getElem_of_mem he_take
                have hj_lt : j < i := by
                  have := hj_take; rw [List.length_take] at this; omega
                have hj_len : j < ct.trail.length := lt_trans hj_lt hi_lt
                have hget_orig : (ct.trail[j]'hj_len).lit = l.negate := by
                  rw [← List.getElem_take (h := hj_take), hgetj, helit]
                by_cases hjS : some l.negate ∈ S
                · have hedge : ImplEdge ct (some l.negate) (some y) := by
                    have hmem_i : ⟨y, some R⟩ ∈ ct.trail := by
                      have hmem := List.getElem_mem hi_lt
                      rw [classTrailEntry_eq_mk hi_lt hr] at hmem
                      exact hmem
                    refine ⟨R, hmem_i, by rwa [negate_negate], by rwa [negate_negate]⟩
                  exact hCsubW ((mem_negLitSet_iff C l.negate).mpr
                    (hcross l.negate ⟨hjS, some y, hyS, hedge⟩))
                · rw [← hget_orig]
                  exact hcov j hj_lt (hget_orig.symm ▸ hjS)
              by_cases hyW : y ∈ W
              · refine Or.inr ⟨W, hW, hreach, hCsubW, fun j hj hjnotS ↦ ?_⟩
                by_cases hji : j < i
                · exact hcov j hji hjnotS
                · have hjeq : j = i := by omega
                  subst hjeq; exact hyW
              · by_cases hynW : y.negate ∈ W
                · left
                  have hbotR : ClassUnitPropBot W R :=
                    (classUnitPropBot_iff ..).mpr fun l hlR ↦ by
                      by_cases hly : l = y
                      · exact hly ▸ hynW
                      · exact hall_other l hlR hly
                  exact hreach.tail (.bot hR_mem hbotR)
                · right
                  have hupR : ClassUnitPropLit W R y := ⟨hspec.2.mem, hyW, hynW, hall_other⟩
                  refine ⟨insert y W, consistentLitSet_insert hW hynW,
                    hreach.tail (.lit hR_mem hupR),
                    subset_trans hCsubW (Set.subset_insert _ _), fun j hj hjnotS ↦ ?_⟩
                  by_cases hji : j < i
                  · exact Set.mem_insert_of_mem _ (hcov j hji hjnotS)
                  · have hjeq : j = i := by omega
                    subst hjeq
                    exact Set.mem_insert _ _
    rcases hreplay ct.trail.length le_rfl with hbot | ⟨W, hW, hreach, hCsubW, hcov⟩
    · exact hbot
    · have hbotR : ClassUnitPropBot W ct.botReason :=
        (classUnitPropBot_iff ..).mpr fun l hl ↦ by
          have hx_trail : l.negate ∈ classTrailLits ct.trail :=
            (classUnitPropBot_iff ..).mp ct.bot_prop l hl
          rcases (mem_classTrailLits_iff ..).mp hx_trail with ⟨e, he_mem, helit⟩
          obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem he_mem
          by_cases hjS : some l.negate ∈ S
          · have hedge : ImplEdge ct (some l.negate) none := by
              change l.negate.negate ∈ ct.botReason
              rwa [negate_negate]
            exact hCsubW ((mem_negLitSet_iff C l.negate).mpr
              (hcross l.negate ⟨hjS, none, hcut.2.1, hedge⟩))
          · have hlit : (ct.trail[j]'hj).lit = l.negate := by rw [hgetj, helit]
            rw [← hlit]
            exact hcov j hj (hlit.symm ▸ hjS)
      exact hreach.tail (.bot
        ((ClassConflictTrail.mem_reasonClauses_iff ct _).mpr (Or.inl rfl)) hbotR)
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨h23, fun h ↦ h12 (h31 h)⟩⟩

/-- **Exact Minimality Companion for Conflict Cuts**: If `C` with
`¬C ⊆ U` hits every decision-to-`⊥` walk minimally by inclusion, then the canonical cut `(S, Sᶜ)`
has exact crossing set equal to `¬C`. -/
theorem prop_sem_cc_minimal {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (C : Clause V)
    (hCsub : negLitSet C ⊆ classTrailLits ct.trail)
    (hhit : ∀ d p, IsClassDecision ct d → ImplWalk ct (some d) none p →
      ∃ x : Literal V, some x ∈ p ∧ x.negate ∈ C)
    (hmin : ∀ x : Literal V, x.negate ∈ C →
      ∃ d p, IsClassDecision ct d ∧ ImplWalk ct (some d) none p ∧
        ∀ z : Literal V, some z ∈ p → z.negate ∈ C → z = x) :
    ∃ S : Set (ImplVertex V), ConflictCut ct S ∧
      ∀ x : Literal V, CutCrosses ct S x ↔ x.negate ∈ C := by
  let S : Set (ImplVertex V) :=
    {v | ∃ x ∈ classTrailLits ct.trail, v = some x ∧
      ∃ d p, IsClassDecision ct d ∧ ImplWalk ct (some d) (some x) p ∧
        ∀ z : Literal V, some z ∈ p → z ≠ x → z.negate ∉ C}
  have hcut : ConflictCut ct S := by
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      exact ⟨d, (mem_classTrailLits_iff ..).mpr ⟨⟨d, none⟩, hd, rfl⟩, rfl,
        d, [some d], hd, .nil _, fun z hz hne ↦ by
          rcases List.mem_singleton.mp hz with h
          exact (hne (Option.some.inj h)).elim⟩
    · rintro ⟨x, _, hEq, _⟩; simp at hEq
    · rintro v ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩
  refine ⟨S, hcut, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x', _, hEq, d, p, hd, hp, havoid⟩, v, hv_notS, hedge⟩
    have hxx' : x' = x := Option.some.inj hEq.symm
    subst hxx'
    by_contra hxnotC
    rcases hp.concat (.cons hedge (.nil v)) with ⟨p', hp', hmem'⟩
    cases v with
    | none =>
      rcases hhit d p' hd hp' with ⟨z, hzp', hzC⟩
      rcases (hmem' (some z)).mp hzp' with hzp | htail
      · by_cases hzx : z = x'
        · exact hxnotC (hzx ▸ hzC)
        · exact havoid z hzp hzx hzC
      · rcases List.mem_cons.mp htail with h1 | h2
        · exact hxnotC ((Option.some.inj h1) ▸ hzC)
        · simp at h2
    | some y =>
      apply hv_notS
      have hy_trail : y ∈ classTrailLits ct.trail := by
        rcases hedge with ⟨R, hmem, _, _⟩
        exact (mem_classTrailLits_iff ..).mpr ⟨⟨y, some R⟩, hmem, rfl⟩
      refine ⟨y, hy_trail, rfl, d, p', hd, hp', fun z hzp' hzy hzC ↦ ?_⟩
      rcases (hmem' (some z)).mp hzp' with hzp | htail
      · by_cases hzx : z = x'
        · exact hxnotC (hzx ▸ hzC)
        · exact havoid z hzp hzx hzC
      · rcases List.mem_cons.mp htail with h1 | h2
        · exact hxnotC ((Option.some.inj h1) ▸ hzC)
        · rcases List.mem_singleton.mp h2 with h3
          exact hzy (Option.some.inj h3)
  · intro hxC
    rcases hmin x hxC with ⟨d, p, hd, hp, huniq⟩
    have hx_in_p : some x ∈ p := by
      rcases hhit d p hd hp with ⟨z, hzp, hzC⟩
      exact (huniq z hzp hzC) ▸ hzp
    rcases hp.split_at hx_in_p with ⟨p₁, p₂, hp₁, hp₂, hsub₁, hsub₂⟩
    have hxS : some x ∈ S :=
      ⟨x, hCsub ((mem_negLitSet_iff C x).mpr hxC), rfl, d, p₁, hd, hp₁,
        fun z hzp₁ hzx hzC ↦ hzx (huniq z (hsub₁ _ hzp₁) hzC)⟩
    refine ⟨hxS, ?_⟩
    cases hp₂ with
    | @cons _ v _ rest hedge hrest =>
      refine ⟨v, ?_, hedge⟩
      intro hvS
      cases v with
      | none => exact hcut.2.1 hvS
      | some y =>
        have hy_notC : y.negate ∉ C := by
          intro hyC
          have hyx : y = x := huniq y (hsub₂ _ (List.mem_cons_of_mem _ hrest.head_mem)) hyC
          subst hyx
          rcases (mem_classTrailLits_iff ..).mp (hCsub ((mem_negLitSet_iff C y).mpr hxC)) with
            ⟨e, he, helit⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have hlt := implEdge_index_lt hi hi (by simpa [helit] using hedge)
          omega
        rcases hvS with ⟨y', _, hEq, d', q₁, hd', hq₁, havoid⟩
        have hyy' : y' = y := Option.some.inj hEq.symm
        subst hyy'
        rcases hq₁.concat hrest with ⟨q, hq, hqmem⟩
        rcases hhit d' q hd' hq with ⟨z, hzq, hzC⟩
        rcases (hqmem (some z)).mp hzq with hzq₁ | hzr
        · by_cases hzy : z = y'
          · exact hy_notC (hzy ▸ hzC)
          · exact havoid z hzq₁ hzy hzC
        · have hzx : z = x := huniq z (hsub₂ _ (List.mem_cons_of_mem _ hzr)) hzC
          subst hzx
          rcases hrest.split_at hzr with ⟨q_yx, _, hq_yx, _, _, _⟩
          rcases (mem_classTrailLits_iff ..).mp (hCsub ((mem_negLitSet_iff C z).mpr hxC)) with
            ⟨e₁, he₁, he₁_lit⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
          have hy_trail : y' ∈ classTrailLits ct.trail := by
            rcases hedge with ⟨R, hmem, _, _⟩
            exact (mem_classTrailLits_iff ..).mpr ⟨⟨y', some R⟩, hmem, rfl⟩
          rcases (mem_classTrailLits_iff ..).mp hy_trail with ⟨e₂, he₂, he₂_lit⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
          have hij : i < j := implEdge_index_lt hi hj (by simpa [he₁_lit, he₂_lit] using hedge)
          have hji : j ≤ i :=
            (implWalk_index_le hq_yx hj hi (by rw [he₂_lit]) (by rw [he₁_lit])).1
          omega

/-! ### Classical UIPs and Asserting Cut Clauses -/

/-- The unique last decision literal on a conflict trail with `classMaxLevel ct.trail > 0`. -/
def IsLastDecision {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (d : Literal V) : Prop :=
  0 < classMaxLevel ct.trail ∧
  let k := (classLevelPrefix ct.trail (classMaxLevel ct.trail - 1)).length
  ∃ hk : k < ct.trail.length, (ct.trail[k]'hk).lit = d

/-- Literal `ℓ` lies at the last decision level of `ct`. -/
def IsLastLevel {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (ℓ : Literal V) : Prop :=
  0 < classMaxLevel ct.trail ∧
  ∃ (i : ℕ) (hi : i < ct.trail.length),
    (ct.trail[i]'hi).lit = ℓ ∧
    (classLevelPrefix ct.trail (classMaxLevel ct.trail - 1)).length ≤ i

/-- Literal `ℓ` is a **Unique Implication Point (UIP)** if `ℓ` lies on the trail and every walk
from the last decision to `⊥` passes through `some ℓ`. -/
def IsUIP {φ : Set (Clause V)} (ct : ClassConflictTrail φ) (ℓ : Literal V) : Prop :=
  ℓ ∈ classTrailLits ct.trail ∧
  ∀ d p, IsLastDecision ct d → ImplWalk ct (some d) none p → some ℓ ∈ p

/-- `C` is the exact conflict clause of cut `S`. -/
def IsCutClause {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (S : Set (ImplVertex V)) (C : Clause V) : Prop :=
  ConflictCut ct S ∧ ∀ x : Literal V, x.negate ∈ C ↔ CutCrosses ct S x

/-- `C` is an **asserting conflict-cut clause asserting `¬ℓ`**: `C` is
the conflict clause of some cut `S`, `¬ℓ ∈ C`, `ℓ` is at the last decision level, and no other
literal of `¬C` lies at the last decision level. -/
def IsAssertingCutClause {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (C : Clause V) (ℓ : Literal V) : Prop :=
  (∃ S, IsCutClause ct S C) ∧
  ℓ.negate ∈ C ∧
  IsLastLevel ct ℓ ∧
  ∀ ℓ', ℓ'.negate ∈ C → IsLastLevel ct ℓ' → ℓ' = ℓ

/-- Under UP saturation prior to the last decision (standard CDCL invariant), every literal at the
last decision level and the conflict vertex `⊥` are reachable from the last decision in the
implication graph. -/
theorem reachable_from_lastDecision_of_saturated {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (hpos : 0 < classMaxLevel ct.trail)
    (hsat : ∀ R ∈ φ, ¬ ClassUnitPropagates
      (classLevelLits ct.trail (classMaxLevel ct.trail - 1)) R) :
    let k := (classLevelPrefix ct.trail (classMaxLevel ct.trail - 1)).length
    ∃ hk : k < ct.trail.length,
      (∀ j (hj : j < ct.trail.length), k ≤ j →
        ∃ p, ImplWalk ct (some (ct.trail[k]'hk).lit) (some (ct.trail[j]'hj).lit) p) ∧
      (∃ p, ImplWalk ct (some (ct.trail[k]'hk).lit) none p) := by
  intro k
  have hmax_eq : classMaxLevel ct.trail = (classMaxLevel ct.trail - 1) + 1 := by omega
  rcases classLastDecision_spec hmax_eq with ⟨hk_lt, ⟨_, hk_none⟩, htail_some⟩
  have hpref_take : classLevelPrefix ct.trail (classMaxLevel ct.trail - 1) = ct.trail.take k :=
    classLevelPrefix_eq_take ct.trail _
  have hreach_all : ∀ j (hj : j < ct.trail.length), k ≤ j →
      ∃ p, ImplWalk ct (some (ct.trail[k]'hk_lt).lit) (some (ct.trail[j]'hj).lit) p := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj hkj
      by_cases hjeq : j = k
      · subst hjeq; exact ⟨[some (ct.trail[k]'hj).lit], .nil _⟩
      · have hkj_lt : k < j := by omega
        have hsome := htail_some j hj hkj_lt
        cases hr : (ct.trail[j]'hj).reason with
        | none => simp [hr] at hsome
        | some R =>
          have hspec := ct.valid.getElem_spec hj
          rw [hr] at hspec
          have hex_last : ∃ l ∈ R, l ≠ (ct.trail[j]'hj).lit ∧
              l.negate ∉ classLevelLits ct.trail (classMaxLevel ct.trail - 1) := by
            by_contra hall
            push Not at hall
            have hy_not : (ct.trail[j]'hj).lit ∉
                classLevelLits ct.trail (classMaxLevel ct.trail - 1) := by
              intro hm
              rw [classLevelLits_eq, hpref_take] at hm
              rcases (mem_classTrailLits_iff ..).mp hm with ⟨e, he_take, helit⟩
              exact hspec.2.notMem ((mem_classTrailLits_iff ..).mpr
                ⟨e, List.take_subset_take_left _ (le_of_lt hkj_lt) he_take, helit⟩)
            have hyn_not : (ct.trail[j]'hj).lit.negate ∉
                classLevelLits ct.trail (classMaxLevel ct.trail - 1) := by
              intro hm
              rw [classLevelLits_eq, hpref_take] at hm
              rcases (mem_classTrailLits_iff ..).mp hm with ⟨e, he_take, helit⟩
              exact hspec.2.negate_notMem ((mem_classTrailLits_iff ..).mpr
                ⟨e, List.take_subset_take_left _ (le_of_lt hkj_lt) he_take, helit⟩)
            exact hsat R hspec.1 ((classUnitPropagates_iff ..).mpr
              (Or.inr ⟨(ct.trail[j]'hj).lit, ⟨hspec.2.mem, hy_not, hyn_not, hall⟩⟩))
          rcases hex_last with ⟨l, hlR, hne, hl_not_prev⟩
          have hl_take := hspec.2.others l hlR hne
          rcases (mem_classTrailLits_iff ..).mp hl_take with ⟨e, he_take, helit⟩
          obtain ⟨i, hi_take, hget_i⟩ := List.getElem_of_mem he_take
          have hi_lt : i < j := by
            have := hi_take; rw [List.length_take] at this; omega
          have hi_len : i < ct.trail.length := lt_trans hi_lt hj
          have hget_orig : (ct.trail[i]'hi_len).lit = l.negate := by
            rw [← List.getElem_take (h := hi_take), hget_i, helit]
          have hki : k ≤ i := by
            by_contra hik
            apply hl_not_prev
            rw [classLevelLits_eq, hpref_take]
            refine (mem_classTrailLits_iff ..).mpr ⟨ct.trail[i]'hi_len, ?_, hget_orig⟩
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_take]; omega, by simp⟩
          rcases ih i hi_lt hi_len hki with ⟨p₁, hp₁⟩
          have hedge : ImplEdge ct (some (ct.trail[i]'hi_len).lit) (some (ct.trail[j]'hj).lit) := by
            have hmem_j : ⟨(ct.trail[j]'hj).lit, some R⟩ ∈ ct.trail := by
              have hmem := List.getElem_mem hj
              rw [classTrailEntry_eq_mk hj hr] at hmem
              exact hmem
            refine ⟨R, hmem_j, ?_, ?_⟩
            · rw [hget_orig, negate_negate]; exact hlR
            · rw [hget_orig, negate_negate]; exact hne
          rcases hp₁.concat (.cons hedge (.nil _)) with ⟨p, hp, _⟩
          exact ⟨p, hp⟩
  refine ⟨hk_lt, hreach_all, ?_⟩
  have hex_bot : ∃ l ∈ ct.botReason,
      l.negate ∉ classLevelLits ct.trail (classMaxLevel ct.trail - 1) := by
    by_contra hall
    push Not at hall
    exact hsat ct.botReason ct.botReason_mem
      ((classUnitPropagates_iff ..).mpr (Or.inl ((classUnitPropBot_iff ..).mpr hall)))
  rcases hex_bot with ⟨l, hlR, hl_not_prev⟩
  rcases (mem_classTrailLits_iff ..).mp ((classUnitPropBot_iff ..).mp ct.bot_prop l hlR) with
    ⟨e, he_mem, helit⟩
  obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem he_mem
  have hget_orig : (ct.trail[j]'hj).lit = l.negate := by rw [hgetj, helit]
  have hkj : k ≤ j := by
    by_contra hjk
    apply hl_not_prev
    rw [classLevelLits_eq, hpref_take]
    refine (mem_classTrailLits_iff ..).mpr ⟨ct.trail[j]'hj, ?_, hget_orig⟩
    rw [List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_take]; omega, by simp⟩
  rcases hreach_all j hj hkj with ⟨p₁, hp₁⟩
  have hedge : ImplEdge ct (some (ct.trail[j]'hj).lit) none := by
    change (ct.trail[j]'hj).lit.negate ∈ ct.botReason
    rw [hget_orig, negate_negate]
    exact hlR
  rcases hp₁.concat (.cons hedge (.nil none)) with ⟨p, hp, _⟩
  exact ⟨p, hp⟩

/-- Helper: every `some z` reachable from a trail literal along a walk belongs to
`classTrailLits ct.trail`. -/
private theorem implWalk_mem_trail_of_start {φ : Set (Clause V)} {ct : ClassConflictTrail φ}
    {u w : ImplVertex V} {p : List (ImplVertex V)} (hp : ImplWalk ct u w p) :
    ∀ u₀, u = some u₀ → u₀ ∈ classTrailLits ct.trail →
      ∀ z, w = some z → z ∈ classTrailLits ct.trail := by
  induction hp with
  | nil _ =>
    intro u₀ h1 hu z h2
    exact (Option.some.inj (h2.symm.trans h1)) ▸ hu
  | @cons a b c rest he hrest ih =>
    intro u₀ h1 _ z h2
    cases b with
    | none =>
      cases hrest with
      | nil _ => simp at h2
      | cons hbad _ => exact hbad.elim
    | some y =>
      subst h1
      rcases he with ⟨R, hmem, _, _⟩
      exact ih y rfl ((mem_classTrailLits_iff ..).mpr ⟨⟨y, some R⟩, hmem, rfl⟩) z h2

/-- In a conflict trail's implication graph
with at least one decision (and UP saturated prior to the last decision), a literal `ℓ` is a UIP
iff there exists an asserting conflict-cut clause `C` asserting `¬ℓ`. -/
theorem prop_sem_uip {φ : Set (Clause V)} (ct : ClassConflictTrail φ)
    (hpos : 0 < classMaxLevel ct.trail)
    (hsat : ∀ R ∈ φ, ¬ ClassUnitPropagates
      (classLevelLits ct.trail (classMaxLevel ct.trail - 1)) R)
    (ℓ : Literal V) :
    IsUIP ct ℓ ↔ ∃ C : Clause V, IsAssertingCutClause ct C ℓ := by
  let k := (classLevelPrefix ct.trail (classMaxLevel ct.trail - 1)).length
  rcases reachable_from_lastDecision_of_saturated ct hpos hsat with ⟨hk_lt, hreach_all, ⟨p₀, hp₀⟩⟩
  let d_last := (ct.trail[k]'hk_lt).lit
  have hd_last : IsLastDecision ct d_last := ⟨hpos, hk_lt, rfl⟩
  have hd_mem : d_last ∈ classTrailLits ct.trail :=
    (mem_classTrailLits_iff ..).mpr ⟨ct.trail[k]'hk_lt, List.getElem_mem hk_lt, rfl⟩
  have hlast_lvl_of_walk : ∀ {p : List (ImplVertex V)} {w : ImplVertex V},
      ImplWalk ct (some d_last) w p → ∀ x : Literal V, some x ∈ p → IsLastLevel ct x := by
    intro p w hp x hxp
    rcases hp.split_at hxp with ⟨p₁, _, hp₁, _, _, _⟩
    have hx_mem : x ∈ classTrailLits ct.trail :=
      implWalk_mem_trail_of_start hp₁ d_last rfl hd_mem x rfl
    rcases (mem_classTrailLits_iff ..).mp hx_mem with ⟨e, he_mem, helit⟩
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem he_mem
    have hkj : k ≤ j :=
      (implWalk_index_le hp₁ hk_lt hj rfl (by rw [hgetj, helit])).1
    exact ⟨hpos, j, hj, by rw [hgetj, helit], hkj⟩
  constructor
  · intro huip
    classical
    let T : Set (ImplVertex V) :=
      {v | ∃ p, ImplWalk ct (some ℓ) none p ∧ v ∈ p ∧ v ≠ some ℓ}
    let S : Set (ImplVertex V) :=
      {v | ∃ x ∈ classTrailLits ct.trail, v = some x} \ T
    have hcut : ConflictCut ct S := by
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        refine ⟨⟨d, (mem_classTrailLits_iff ..).mpr ⟨⟨d, none⟩, hd, rfl⟩, rfl⟩, ?_⟩
        rintro ⟨p, hp, hdp, hne⟩
        rcases hp.split_at hdp with ⟨p₁, _, hp₁, _, _, _⟩
        have hbad : ∀ {a b : ImplVertex V} {q : List (ImplVertex V)},
            ImplWalk ct a b q → b = some d → a ≠ some d → False := by
          intro a b q hq
          induction hq with
          | nil _ => intro hb ha; exact ha hb
          | @cons a' b' c' r' he' hr' ih =>
            intro hc _
            cases hr' with
            | nil _ =>
              subst hc
              exact not_implEdge_to_decision hd he'
            | @cons _ b'' _ _ he'' hr'' =>
              by_cases hb'd : b' = some d
              · subst hb'd; exact not_implEdge_to_decision hd he'
              · exact ih hc hb'd
        exact hbad hp₁ rfl (Ne.symm hne)
      · rintro ⟨⟨x, _, hEq⟩, _⟩; simp at hEq
      · rintro v ⟨⟨x, hx, rfl⟩, _⟩; exact ⟨x, hx, rfl⟩
    let C : Clause V :=
      (ct.trail.filter (fun e ↦ decide (CutCrosses ct S e.lit))).map (fun e ↦ e.lit.negate)
    have hC_iff : ∀ x : Literal V, x.negate ∈ C ↔ CutCrosses ct S x := by
      intro x
      simp only [C, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨e, ⟨_, hcr⟩, hneg⟩
        have hxe : e.lit = x := by
          rw [← negate_negate e.lit, hneg, negate_negate]
        exact hxe ▸ hcr
      · intro hcr
        rcases hcut.2.2 (some x) hcr.1 with ⟨x', hx'_mem, hEq⟩
        have hxx' : x' = x := Option.some.inj hEq.symm
        subst hxx'
        rcases (mem_classTrailLits_iff ..).mp hx'_mem with ⟨e, he_mem, helit⟩
        exact ⟨e, ⟨he_mem, helit.symm ▸ hcr⟩, by rw [helit]⟩
    have hℓ_in_p₀ : some ℓ ∈ p₀ := huip.2 d_last p₀ hd_last hp₀
    have hℓ_last : IsLastLevel ct ℓ := hlast_lvl_of_walk hp₀ ℓ hℓ_in_p₀
    have hℓ_in_C : ℓ.negate ∈ C := by
      rw [hC_iff]
      refine ⟨⟨⟨ℓ, huip.1, rfl⟩, fun h ↦ by rcases h with ⟨_, _, _, hne⟩; exact hne rfl⟩, ?_⟩
      rcases hp₀.split_at hℓ_in_p₀ with ⟨_, p₂, _, hp₂, _, _⟩
      cases hp₂ with
      | @cons _ v _ rest hedge hrest =>
        have hv_ne : v ≠ some ℓ := by
          cases v with
          | none => simp
          | some y =>
            intro heq
            have hyℓ : y = ℓ := Option.some.inj heq
            subst hyℓ
            rcases (mem_classTrailLits_iff ..).mp huip.1 with ⟨e, he_mem, helit⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he_mem
            have := implEdge_index_lt hi hi (by simpa [helit] using hedge)
            omega
        have hvT : v ∈ T :=
          ⟨some ℓ :: rest, .cons hedge hrest, List.mem_cons_of_mem _ hrest.head_mem, hv_ne⟩
        exact ⟨v, fun hvS ↦ hvS.2 hvT, hedge⟩
    refine ⟨C, ⟨S, hcut, hC_iff⟩, hℓ_in_C, hℓ_last, ?_⟩
    intro ℓ' hℓ'C hℓ'_last
    by_contra hne
    have hcr' : CutCrosses ct S ℓ' := (hC_iff ℓ').mp hℓ'C
    rcases hcr' with ⟨hℓ'S, v, hv_notS, hedge⟩
    have hex_p₂ : ∃ p₂, ImplWalk ct (some ℓ') none p₂ ∧ some ℓ ∉ p₂ := by
      cases v with
      | none =>
        refine ⟨[some ℓ', none], .cons hedge (.nil none), ?_⟩
        intro hm
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hne (Option.some.inj h1.symm)
        · simp at h2
      | some y =>
        have hy_trail : y ∈ classTrailLits ct.trail := by
          rcases hedge with ⟨R, hmem, _, _⟩
          exact (mem_classTrailLits_iff ..).mpr ⟨⟨y, some R⟩, hmem, rfl⟩
        have hyT : some y ∈ T := by
          by_contra hnotT
          exact hv_notS ⟨⟨y, hy_trail, rfl⟩, hnotT⟩
        rcases hyT with ⟨q, hq, hyq, hy_ne⟩
        rcases hq.split_at hyq with ⟨q₁, q₂, hq₁, hq₂, _, _⟩
        refine ⟨some ℓ' :: q₂, .cons hedge hq₂, ?_⟩
        intro hm
        rcases List.mem_cons.mp hm with h1 | h2
        · exact hne (Option.some.inj h1.symm)
        · rcases hq₂.split_at h2 with ⟨q₃, _, hq₃, _, _, _⟩
          rcases (mem_classTrailLits_iff ..).mp huip.1 with ⟨e₁, he₁, he₁_lit⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
          rcases (mem_classTrailLits_iff ..).mp hy_trail with ⟨e₂, he₂, he₂_lit⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
          have hij : i < j :=
            (implWalk_index_le hq₁ hi hj (by rw [he₁_lit]) (by rw [he₂_lit])).2
              (fun h ↦ hy_ne h.symm)
          have hji : j ≤ i :=
            (implWalk_index_le hq₃ hj hi (by rw [he₂_lit]) (by rw [he₁_lit])).1
          omega
    rcases hex_p₂ with ⟨p₂, hp₂, hℓ_not_p₂⟩
    rcases hℓ'_last with ⟨_, j', hj', hgetj', hkj'⟩
    rcases hreach_all j' hj' hkj' with ⟨p₁, hp₁⟩
    rw [hgetj'] at hp₁
    have hℓ_not_p₁ : some ℓ ∉ p₁ := by
      intro hℓp₁
      rcases hp₁.split_at hℓp₁ with ⟨_, p₁₂, _, hp₁₂, _, _⟩
      rcases hp₁₂.concat hp₂ with ⟨q, hq, hqmem⟩
      have hℓ'inT : some ℓ' ∈ T :=
        ⟨q, hq, (hqmem (some ℓ')).mpr (Or.inr hp₂.head_mem), fun h ↦ hne (Option.some.inj h)⟩
      exact hℓ'S.2 hℓ'inT
    rcases hp₁.concat hp₂ with ⟨p_full, hp_full, hmem_full⟩
    have hℓ_in_full := huip.2 d_last p_full hd_last hp_full
    rcases (hmem_full (some ℓ)).mp hℓ_in_full with h1 | h2
    · exact hℓ_not_p₁ h1
    · exact hℓ_not_p₂ h2
  · rintro ⟨C, ⟨S, hcut, hC_iff⟩, hℓC, hℓ_last, huniq⟩
    have hℓ_trail : ℓ ∈ classTrailLits ct.trail := by
      rcases hℓ_last with ⟨_, i, hi, rfl, _⟩
      exact (mem_classTrailLits_iff ..).mpr ⟨ct.trail[i]'hi, List.getElem_mem hi, rfl⟩
    refine ⟨hℓ_trail, fun d p hd hp ↦ ?_⟩
    have hd_eq : d = d_last := by
      rcases hd with ⟨_, hk', hgetk'⟩
      exact hgetk'.symm
    subst hd_eq
    have hd_dec : IsClassDecision ct d_last := by
      have hmax_eq : classMaxLevel ct.trail = (classMaxLevel ct.trail - 1) + 1 := by omega
      rcases classLastDecision_spec hmax_eq with ⟨_, ⟨hk', hk_none⟩, _⟩
      have hmem := List.getElem_mem hk'
      rw [classTrailEntry_eq_mk hk' hk_none] at hmem
      exact hmem
    rcases implWalk_exists_cut_crossing hcut hp (hcut.1 d_last hd_dec) hcut.2.1 with
      ⟨x, hxp, hcross⟩
    have hxC : x.negate ∈ C := (hC_iff x).mpr hcross
    have hx_last : IsLastLevel ct x := hlast_lvl_of_walk hp x hxp
    have hx_eq : x = ℓ := huniq x hxC hx_last
    exact hx_eq ▸ hxp

end CslibFrontier.Logics.Propositional.CDCL
