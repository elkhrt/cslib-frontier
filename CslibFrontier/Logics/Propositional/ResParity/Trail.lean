module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.UnitProp

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel

/-!
# Parity CDCL Trails, Conflict Clauses, and Asserting Clauses

Conflict-like subspaces, parity CDCL trails, decision levels, valid and conflict trail invariants,
conflict clauses, asserting decision levels, and asserting clauses for XNF formulas.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.ConflictLike`,
  `CslibFrontier.Logics.Propositional.ResParity.ConflictLikeN`
* `CslibFrontier.Logics.Propositional.ResParity.TrailEntry`,
  `CslibFrontier.Logics.Propositional.ResParity.ValidTrail`,
  `CslibFrontier.Logics.Propositional.ResParity.ConflictTrail`
* `CslibFrontier.Logics.Propositional.ResParity.IsConflictClause`,
  `CslibFrontier.Logics.Propositional.ResParity.IsAssertingLevel`,
  `CslibFrontier.Logics.Propositional.ResParity.IsAssertingClause`

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.ValidTrail.consistent`,
  `CslibFrontier.Logics.Propositional.ResParity.ValidTrail.finrank_eq_length`,
  `CslibFrontier.Logics.Propositional.ResParity.ValidTrail.sound`
* `CslibFrontier.Logics.Propositional.ResParity.exists_isAssertingLevel_of_propagates`: existence
  of an asserting backtrack level from propagation.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

section ConflictLikeSec

variable {V : Type*} [Fintype V]

/-! ### Conflict-Like Subspaces -/

/-- A consistent subspace `U` is *conflict-like* with respect to `Δ` if unit propagation starting
from `U` and clauses `Δ` derives contradiction. -/
def ConflictLike (Δ : XNF V) (U : Submodule (ZMod 2) (AffineEq V)) : Prop :=
  ∃ hU : AffineEq.eqFalse ∉ U, UPReach Δ (.consistent U hU) .bot

/-- Quantitative conflict-like predicate: unit propagation starting from consistent `U` derives
contradiction using `k` equation propagations (plus the final contradiction step). -/
def ConflictLikeN (Δ : XNF V) (k : ℕ) (U : Submodule (ZMod 2) (AffineEq V)) : Prop :=
  ∃ hU : AffineEq.eqFalse ∉ U, UPReachEq Δ k (.consistent U hU) .bot

/-- Characterization of `ConflictLike`. -/
theorem conflictLike_iff (Δ : XNF V) (U : Submodule (ZMod 2) (AffineEq V)) :
    ConflictLike Δ U ↔ ∃ hU : AffineEq.eqFalse ∉ U, UPReach Δ (.consistent U hU) .bot := Iff.rfl

/-- Characterization of `ConflictLikeN`. -/
theorem conflictLikeN_iff (Δ : XNF V) (k : ℕ) (U : Submodule (ZMod 2) (AffineEq V)) :
    ConflictLikeN Δ k U ↔ ∃ hU : AffineEq.eqFalse ∉ U, UPReachEq Δ k (.consistent U hU) .bot :=
  Iff.rfl

/-- `ConflictLike Δ U` is equivalent to `∃ k, ConflictLikeN Δ k U`. -/
theorem conflictLike_iff_exists_conflictLikeN (Δ : XNF V)
    (U : Submodule (ZMod 2) (AffineEq V)) :
    ConflictLike Δ U ↔ ∃ k, ConflictLikeN Δ k U := by
  constructor
  · rintro ⟨hU, hreach⟩
    rcases hreach.exists_upReachEq with ⟨k, hk⟩
    exact ⟨k, hU, hk⟩
  · rintro ⟨k, hU, hk⟩
    exact ⟨hU, hk.toUPReach⟩

/-- Every clause `C ∈ Δ` has conflict-like linear negation (in 0 equation propagations). -/
theorem conflictLikeN_zero_of_mem {Δ : XNF V} {C : LinearClause V} (hC : C ∈ Δ) :
    ConflictLikeN Δ 0 C.linneg :=
  ⟨C.linneg_consistent, .botStep hC (UnitPropBot.of_le le_rfl)⟩

/-- Monotonicity of `ConflictLikeN` in the starting subspace. -/
theorem ConflictLikeN.mono_subspace {Δ : XNF V} {k : ℕ}
    {U₁ U₂ : Submodule (ZMod 2) (AffineEq V)}
    (h : ConflictLikeN Δ k U₁) (hle : U₁ ≤ U₂) (hU₂ : AffineEq.eqFalse ∉ U₂) :
    ∃ k' ≤ k, ConflictLikeN Δ k' U₂ := by
  rcases h with ⟨hU₁, hreach⟩
  rcases hreach.mono_subspace (hU₂ := hU₂) hle with ⟨k', hk', hbot⟩
  exact ⟨k', hk', hU₂, hbot⟩

/-- Monotonicity of `ConflictLike` in the starting subspace. -/
theorem ConflictLike.mono_subspace {Δ : XNF V} {U₁ U₂ : Submodule (ZMod 2) (AffineEq V)}
    (h : ConflictLike Δ U₁) (hle : U₁ ≤ U₂) (hU₂ : AffineEq.eqFalse ∉ U₂) :
    ConflictLike Δ U₂ := by
  rcases (conflictLike_iff_exists_conflictLikeN Δ U₁).mp h with ⟨k, hk⟩
  rcases hk.mono_subspace hle hU₂ with ⟨k', _, hk'⟩
  exact (conflictLike_iff_exists_conflictLikeN Δ U₂).mpr ⟨k', hk'⟩

/-- Monotonicity of `ConflictLike` in the clause set. -/
theorem ConflictLike.mono_clauses {Δ₁ Δ₂ : XNF V} {U : Submodule (ZMod 2) (AffineEq V)}
    (h : ConflictLike Δ₁ U) (hsub : Δ₁ ⊆ Δ₂) : ConflictLike Δ₂ U := by
  rcases h with ⟨hU, hreach⟩
  exact ⟨hU, hreach.mono_clauses hsub⟩

/-- Soundness of conflict-like subspaces: if `U` is conflict-like w.r.t. `Δ`, no assignment
satisfies both `Δ` and `U`. -/
theorem ConflictLike.sound {Δ : XNF V} {U : Submodule (ZMod 2) (AffineEq V)}
    (h : ConflictLike Δ U) {x : V → ZMod 2} (hxΔ : XNF.Satisfies x Δ) :
    ¬ ∀ u ∈ U, u.eval x := by
  rcases h with ⟨hU, hreach⟩
  exact fun hxU ↦ hreach.sound hxΔ U hU rfl hxU

/-- **Single-step conflict-like preservation under subspace addition**: if `V₁ = A ⊔ ⟨f⟩` is
conflict-like w.r.t. `Δ` in `k` steps, `C ∈ Δ` has `neg(C) = B ⊔ ⟨g⟩`, and
`W = A ⊔ B ⊔ ⟨f + g + 1⟩` is consistent, then `W` is conflict-like w.r.t. `Δ` in at most `k + 1`
equation propagations. -/
theorem conflictLikeN_of_subspaceAdd {Δ : XNF V} {k : ℕ}
    {V₁ W A B : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V} {f g : AffineEq V}
    (hV₁ : ConflictLikeN Δ k V₁) (hC : C ∈ Δ)
    (hV₁_eq : V₁ = A ⊔ Submodule.span (ZMod 2) {f})
    (hC_eq : C.linneg = B ⊔ Submodule.span (ZMod 2) {g})
    (hW_eq : W = A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse})
    (hWcons : AffineEq.eqFalse ∉ W) :
    ∃ k' ≤ k + 1, ConflictLikeN Δ k' W := by
  by_cases hV₁W : V₁ ≤ W
  · rcases hV₁.mono_subspace hV₁W hWcons with ⟨k', hk', hW⟩
    exact ⟨k', Nat.le_succ_of_le hk', hW⟩
  · by_cases hCW : C.linneg ≤ W
    · exact ⟨0, Nat.zero_le _, hWcons, .botStep hC (UnitPropBot.of_le hCW)⟩
    · have hfW : f ∉ W := by
        intro hf
        apply hV₁W
        rw [hV₁_eq]
        refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)
        rw [hW_eq]
        exact le_trans le_sup_left le_sup_left
      have hBW : B ≤ W := by
        rw [hW_eq]
        exact le_trans le_sup_right le_sup_left
      have hfgW : f + g + AffineEq.eqFalse ∈ W := by
        rw [hW_eq]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hf1W : f + AffineEq.eqFalse ∉ W := by
        intro hf1
        apply hCW
        rw [hC_eq]
        refine sup_le hBW ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        have hsum := W.add_mem hfgW hf1
        have heq : (f + g + AffineEq.eqFalse) + (f + AffineEq.eqFalse) = g := by
          calc (f + g + AffineEq.eqFalse) + (f + AffineEq.eqFalse)
              = (f + f) + (AffineEq.eqFalse + AffineEq.eqFalse) + g := by abel
            _ = g := by simp
        rwa [heq] at hsum
      have hCle : C.linneg ≤ W ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} := by
        rw [hC_eq]
        refine sup_le (le_trans hBW le_sup_left)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        rw [mem_sup_span_singleton_iff]
        right
        have heq : g + (f + AffineEq.eqFalse) = f + g + AffineEq.eqFalse := by abel
        rwa [heq]
      have hprop : UnitPropEq W C f := ⟨hCW, hCle, hfW, hf1W⟩
      have hWfcons : AffineEq.eqFalse ∉ W ⊔ Submodule.span (ZMod 2) {f} :=
        (consistent_sup_singleton_iff hWcons f).mpr hf1W
      have hV₁_le_Wf : V₁ ≤ W ⊔ Submodule.span (ZMod 2) {f} := by
        rw [hV₁_eq]
        exact sup_le (le_trans (hW_eq ▸ le_trans le_sup_left le_sup_left) le_sup_left) le_sup_right
      rcases hV₁.mono_subspace hV₁_le_Wf hWfcons with ⟨k', hk', _, hbot'⟩
      exact ⟨k' + 1, Nat.add_le_add_right hk' 1, hWcons, .eqStep hC hprop hbot'⟩

end ConflictLikeSec

/-! ### Trails, Decision Levels, Conflict Clauses, and Asserting Clauses -/

/-- An entry on the `CDCL(⊕)` trail: an equation `eq` together with its optional reason clause
(`none` denotes a decision `*`, `some R` denotes a unit propagation from `R`). -/
@[ext]
structure TrailEntry (V : Type*) [Fintype V] where
  /-- The affine equation added to the trail. -/
  eq : AffineEq V
  /-- `none` for a decision; `some R` for a unit propagation with reason clause `R`. -/
  reason : Option (LinearClause V)

variable {V : Type*} [Fintype V]

/-- Span of the first `k` equations on trail `T` (written `span(U_k)` in ``). -/
def trailSubspace (T : List (TrailEntry V)) (k : ℕ) : Submodule (ZMod 2) (AffineEq V) :=
  Submodule.span (ZMod 2) {f | ∃ e ∈ T.take k, e.eq = f}

/-- Span of all equations on trail `T`. -/
def trailTotalSubspace (T : List (TrailEntry V)) : Submodule (ZMod 2) (AffineEq V) :=
  trailSubspace T T.length

/-- Number of decisions among the first `k` entries of `T` (`level(f_k)` in ``). -/
def decisionLevel (T : List (TrailEntry V)) (k : ℕ) : ℕ :=
  ((T.take k).filter (fun e ↦ e.reason.isNone)).length

/-- Maximum decision level on trail `T` (`level(1)` in ``). -/
def maxLevel (T : List (TrailEntry V)) : ℕ :=
  decisionLevel T T.length

/-- Auxiliary recursive definition of the prefix of all trail entries at decision level `≤ ℓ`. -/
def levelPrefixAux (ℓ : ℕ) : ℕ → List (TrailEntry V) → List (TrailEntry V)
  | _, [] => []
  | cur, e :: rest =>
    let nxt := if e.reason.isNone then cur + 1 else cur
    if nxt ≤ ℓ then e :: levelPrefixAux ℓ nxt rest else []

/-- The prefix of `T` consisting of all units of decision level at most `ℓ`. -/
def levelPrefix (T : List (TrailEntry V)) (ℓ : ℕ) : List (TrailEntry V) :=
  levelPrefixAux ℓ 0 T

/-- Subspace spanned by all units on `T` of decision level at most `ℓ`. -/
def levelSubspace (T : List (TrailEntry V)) (ℓ : ℕ) : Submodule (ZMod 2) (AffineEq V) :=
  trailTotalSubspace (levelPrefix T ℓ)

/-- Number of propagated (non-decision) entries on trail `T`. -/
def numPropagated (T : List (TrailEntry V)) : ℕ :=
  (T.filter (fun e ↦ e.reason.isSome)).length

/-- A trail `T` is valid with respect to `Δ` if every entry is either a valid decision
(`f, f + 1 ∉ span(U_{i-1})`) or a valid unit propagation from a clause `R ∈ Δ`. -/
inductive ValidTrail (Δ : XNF V) : List (TrailEntry V) → Prop
  | nil : ValidTrail Δ []
  | decision {T : List (TrailEntry V)} {f : AffineEq V} :
      ValidTrail Δ T →
      f ∉ trailTotalSubspace T → f + AffineEq.eqFalse ∉ trailTotalSubspace T →
      ValidTrail Δ (T ++ [⟨f, none⟩])
  | propagate {T : List (TrailEntry V)} {f : AffineEq V} {R : LinearClause V} :
      ValidTrail Δ T → R ∈ Δ → UnitPropEq (trailTotalSubspace T) R f →
      ValidTrail Δ (T ++ [⟨f, some R⟩])

@[simp]
theorem trailSubspace_zero (T : List (TrailEntry V)) : trailSubspace T 0 = ⊥ := by
  simp [trailSubspace]

theorem trailTotalSubspace_nil : trailTotalSubspace ([] : List (TrailEntry V)) = ⊥ := by
  simp [trailTotalSubspace, trailSubspace]

theorem trailTotalSubspace_append_singleton (T : List (TrailEntry V)) (e : TrailEntry V) :
    trailTotalSubspace (T ++ [e]) =
      trailTotalSubspace T ⊔ Submodule.span (ZMod 2) {e.eq} := by
  simp only [trailTotalSubspace, trailSubspace, List.take_length, ← Submodule.span_union]
  congr 1; ext f
  simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha | rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨e, Or.inr rfl, rfl⟩

theorem trailTotalSubspace_eq (T : List (TrailEntry V)) :
    trailTotalSubspace T = trailSubspace T T.length := by rfl

theorem mem_trailTotalSubspace_of_mem {T : List (TrailEntry V)} {e : TrailEntry V} (he : e ∈ T) :
    e.eq ∈ trailTotalSubspace T :=
  Submodule.subset_span ⟨e, by simpa using he, rfl⟩

theorem levelSubspace_eq (T : List (TrailEntry V)) (ℓ : ℕ) :
    levelSubspace T ℓ = trailTotalSubspace (levelPrefix T ℓ) := by rfl

theorem trailSubspace_take_eq (T : List (TrailEntry V)) (k : ℕ) :
    trailTotalSubspace (T.take k) = trailSubspace T k := by
  rw [trailTotalSubspace, trailSubspace, List.take_length, trailSubspace]

theorem trailSubspace_mono (T : List (TrailEntry V)) {i j : ℕ} (h : i ≤ j) :
    trailSubspace T i ≤ trailSubspace T j := by
  apply Submodule.span_mono
  rintro f ⟨e, he, rfl⟩
  exact ⟨e, List.take_subset_take_left T h he, rfl⟩

theorem trailSubspace_le_total (T : List (TrailEntry V)) (k : ℕ) :
    trailSubspace T k ≤ trailTotalSubspace T := by
  rw [trailTotalSubspace, trailSubspace, trailSubspace, List.take_length]
  apply Submodule.span_mono
  rintro f ⟨e, he, rfl⟩
  exact ⟨e, List.mem_of_mem_take he, rfl⟩

theorem trailSubspace_succ (T : List (TrailEntry V)) {i : ℕ} (hi : i < T.length) :
    trailSubspace T (i + 1) =
      trailSubspace T i ⊔ Submodule.span (ZMod 2) {(T[i]).eq} := by
  rw [← trailSubspace_take_eq, List.take_succ_eq_append_getElem hi,
    trailTotalSubspace_append_singleton, trailSubspace_take_eq]

/-- Every valid trail spans a consistent subspace. -/
theorem ValidTrail.consistent {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T) :
    AffineEq.eqFalse ∉ trailTotalSubspace T := by
  induction h with
  | nil =>
    rw [trailTotalSubspace_nil]
    intro hm
    simp at hm
  | decision _ _ hf1 ih =>
    rw [trailTotalSubspace_append_singleton]
    exact (consistent_sup_singleton_iff ih _).mpr hf1
  | propagate _ _ hup ih =>
    rw [trailTotalSubspace_append_singleton]
    exact (consistent_sup_singleton_iff ih _).mpr hup.add_eqFalse_notMem

/-- Every valid trail is linearly independent, so `finrank (span T) = T.length`. -/
theorem ValidTrail.finrank_eq_length {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T) :
    Module.finrank (ZMod 2) (trailTotalSubspace T) = T.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction h with
  | nil =>
    rw [trailTotalSubspace_nil]
    exact finrank_bot (ZMod 2) (AffineEq V)
  | decision _ hf _ ih =>
    rw [trailTotalSubspace_append_singleton, finrank_sup_singleton_eq_add_one hf, ih,
      List.length_append, List.length_singleton]
  | propagate _ _ hup ih =>
    rw [trailTotalSubspace_append_singleton, finrank_sup_singleton_eq_add_one hup.notMem, ih,
      List.length_append, List.length_singleton]

/-- Every valid trail has length at most `|V|`. -/
theorem ValidTrail.length_le_card {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T) :
    T.length ≤ Fintype.card V := by
  rw [← h.finrank_eq_length]
  exact finrank_le_card_of_consistent h.consistent

/-- Monotonicity of `ValidTrail` under adding clauses to `Δ`. -/
theorem ValidTrail.mono_clauses {Δ₁ Δ₂ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ₁ T)
    (hsub : Δ₁ ⊆ Δ₂) : ValidTrail Δ₂ T := by
  induction h with
  | nil => exact .nil
  | decision _ hf hf1 ih => exact .decision ih hf hf1
  | propagate _ hR hup ih => exact .propagate ih (hsub hR) hup

/-- Every prefix `T.take k` of a valid trail is a valid trail. -/
theorem ValidTrail.take {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T) (k : ℕ) :
    ValidTrail Δ (T.take k) := by
  induction h generalizing k with
  | nil => simpa using ValidTrail.nil
  | @decision T₀ f hT hf hf1 ih =>
    by_cases hk : k ≤ T₀.length
    · rw [List.take_append_of_le_length hk]; exact ih k
    · have hk' : (T₀ ++ [(⟨f, none⟩ : TrailEntry V)]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hk']
      exact .decision hT hf hf1
  | @propagate T₀ f R hT hR hup ih =>
    by_cases hk : k ≤ T₀.length
    · rw [List.take_append_of_le_length hk]; exact ih k
    · have hk' : (T₀ ++ [(⟨f, some R⟩ : TrailEntry V)]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hk']
      exact .propagate hT hR hup

/-- Every entry `T[i]` of a valid trail satisfies either the decision or unit-propagation spec
with respect to `trailSubspace T i`. -/
theorem ValidTrail.getElem_spec {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T)
    {i : ℕ} (hi : i < T.length) :
    match (T[i]).reason with
    | none => (T[i]).eq ∉ trailSubspace T i ∧ (T[i]).eq + AffineEq.eqFalse ∉ trailSubspace T i
    | some R => R ∈ Δ ∧ UnitPropEq (trailSubspace T i) R (T[i]).eq := by
  induction h generalizing i with
  | nil => simp at hi
  | @decision T₀ f _ hf hf1 ih =>
    by_cases hi₀ : i < T₀.length
    · have hget : (T₀ ++ [⟨f, none⟩])[i] = T₀[i] := List.getElem_append_left hi₀
      have hsub : trailSubspace (T₀ ++ [⟨f, none⟩]) i = trailSubspace T₀ i := by
        simp [trailSubspace, List.take_append_of_le_length (le_of_lt hi₀)]
      simpa only [hget, hsub] using ih hi₀
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      have hget : (T₀ ++ [⟨f, none⟩])[T₀.length] = ⟨f, none⟩ := by simp
      have hsub : trailSubspace (T₀ ++ [⟨f, none⟩]) T₀.length = trailTotalSubspace T₀ := by
        simp [trailTotalSubspace, trailSubspace]
      simpa only [hget, hsub] using And.intro hf hf1
  | @propagate T₀ f R _ hR hup ih =>
    by_cases hi₀ : i < T₀.length
    · have hget : (T₀ ++ [⟨f, some R⟩])[i] = T₀[i] := List.getElem_append_left hi₀
      have hsub : trailSubspace (T₀ ++ [⟨f, some R⟩]) i = trailSubspace T₀ i := by
        simp [trailSubspace, List.take_append_of_le_length (le_of_lt hi₀)]
      simpa only [hget, hsub] using ih hi₀
    · have hieq : i = T₀.length := by simp at hi; omega
      subst hieq
      have hget : (T₀ ++ [⟨f, some R⟩])[T₀.length] = ⟨f, some R⟩ := by simp
      have hsub : trailSubspace (T₀ ++ [⟨f, some R⟩]) T₀.length = trailTotalSubspace T₀ := by
        simp [trailTotalSubspace, trailSubspace]
      simpa only [hget, hsub] using And.intro hR hup

/-- Soundness of a valid trail: every assignment satisfying `Δ` and all decisions on `T` satisfies
every equation in `trailTotalSubspace T`. -/
theorem ValidTrail.sound {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T)
    {x : V → ZMod 2} (hxΔ : XNF.Satisfies x Δ)
    (hdec : ∀ e ∈ T, e.reason = none → e.eq.eval x) :
    ∀ g ∈ trailTotalSubspace T, g.eval x := by
  induction h with
  | nil =>
    intro g hg
    rw [trailTotalSubspace_nil, Submodule.mem_bot] at hg
    subst hg; exact AffineEq.eval_zero x
  | @decision T₀ f _ _ _ ih =>
    have hprev := ih (fun e he hne ↦ hdec e (List.mem_append_left _ he) hne)
    have hfx : f.eval x :=
      hdec ⟨f, none⟩ (List.mem_append_right _ (List.mem_singleton_self _)) rfl
    intro g hg
    rw [trailTotalSubspace_append_singleton, mem_sup_span_singleton_iff] at hg
    rcases hg with h1 | h2
    · exact hprev g h1
    · simpa using AffineEq.eval_add_of_eval (hprev _ h2) hfx
  | @propagate T₀ f R _ hR hup ih =>
    have hprev := ih (fun e he hne ↦ hdec e (List.mem_append_left _ he) hne)
    have hfx : f.eval x := hup.sound hprev ((XNF.satisfies_iff x Δ).mp hxΔ R hR)
    intro g hg
    rw [trailTotalSubspace_append_singleton, mem_sup_span_singleton_iff] at hg
    rcases hg with h1 | h2
    · exact hprev g h1
    · simpa using AffineEq.eval_add_of_eval (hprev _ h2) hfx

/-- `levelPrefixAux` is always a prefix of the input list. -/
private theorem levelPrefixAux_eq_take (ℓ cur : ℕ) (T : List (TrailEntry V)) :
    levelPrefixAux ℓ cur T = T.take (levelPrefixAux ℓ cur T).length := by
  induction T generalizing cur with
  | nil => simp [levelPrefixAux]
  | cons e rest ih =>
    unfold levelPrefixAux
    dsimp only
    let nxt := if e.reason.isNone then cur + 1 else cur
    change (if nxt ≤ ℓ then e :: levelPrefixAux ℓ nxt rest else []) =
      (e :: rest).take (if nxt ≤ ℓ then e :: levelPrefixAux ℓ nxt rest else []).length
    by_cases h : nxt ≤ ℓ
    · simp only [h, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg (e :: ·) (ih nxt)
    · simp [h]

/-- `levelPrefix T ℓ` is a prefix `T.take k` of `T`. -/
theorem levelPrefix_eq_take (T : List (TrailEntry V)) (ℓ : ℕ) :
    levelPrefix T ℓ = T.take (levelPrefix T ℓ).length :=
  levelPrefixAux_eq_take ℓ 0 T

/-- `levelPrefix` preserves `ValidTrail`. -/
theorem ValidTrail.levelPrefix {Δ : XNF V} {T : List (TrailEntry V)} (h : ValidTrail Δ T)
    (ℓ : ℕ) : ValidTrail Δ (levelPrefix T ℓ) := by
  rw [levelPrefix_eq_take]
  exact h.take _

/-- Counting decisions in `levelPrefixAux`. -/
private theorem levelPrefixAux_append_singleton (ℓ cur : ℕ) (T : List (TrailEntry V))
    (e : TrailEntry V) :
    levelPrefixAux ℓ cur (T ++ [e]) =
      if cur + (T.filter (fun x ↦ x.reason.isNone)).length +
          (if e.reason.isNone then 1 else 0) ≤ ℓ
      then T ++ [e]
      else levelPrefixAux ℓ cur T := by
  induction T generalizing cur with
  | nil =>
    simp only [List.nil_append, levelPrefixAux, List.filter_nil, List.length_nil, add_zero]
    by_cases he : e.reason.isNone = true
    · simp [he]
    · simp [he]
  | cons a rest ih =>
    simp only [List.cons_append, List.filter_cons]
    unfold levelPrefixAux
    dsimp only
    by_cases ha : a.reason.isNone = true
    · simp only [ha, ↓reduceIte, List.length_cons]
      by_cases h1 : cur + 1 ≤ ℓ
      · simp only [h1, ↓reduceIte]
        rw [ih (cur + 1)]
        have hcond : (cur + 1 + (List.filter (fun x ↦ x.reason.isNone) rest).length +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ) ↔
            (cur + ((List.filter (fun x ↦ x.reason.isNone) rest).length + 1) +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ) := by omega
        by_cases hc : cur + 1 + (List.filter (fun x ↦ x.reason.isNone) rest).length +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ
        · simp only [hc, hcond.mp hc, ↓reduceIte]
        · simp only [hc, mt hcond.mpr hc, ↓reduceIte]
      · have hnot : ¬ (cur + ((List.filter (fun x ↦ x.reason.isNone) rest).length + 1) +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ) := by omega
        simp only [h1, hnot, ↓reduceIte]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : cur ≤ ℓ
      · simp only [h1, ↓reduceIte]
        rw [ih cur]
        by_cases hc : cur + (List.filter (fun x ↦ x.reason.isNone) rest).length +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
      · have hnot : ¬ (cur + (List.filter (fun x ↦ x.reason.isNone) rest).length +
            (if e.reason.isNone = true then 1 else 0) ≤ ℓ) := by omega
        simp only [h1, hnot, ↓reduceIte]

/-- `maxLevel` of the empty trail is `0`. -/
@[simp]
theorem maxLevel_nil : maxLevel ([] : List (TrailEntry V)) = 0 := by
  simp [maxLevel, decisionLevel]

/-- `levelPrefix` of the empty trail is `[]`. -/
@[simp]
theorem levelPrefix_nil (ℓ : ℕ) : levelPrefix ([] : List (TrailEntry V)) ℓ = [] := by
  simp [levelPrefix, levelPrefixAux]

/-- Appending an entry increments `maxLevel` by `1` iff it is a decision. -/
theorem maxLevel_append_singleton (T : List (TrailEntry V)) (e : TrailEntry V) :
    maxLevel (T ++ [e]) = maxLevel T + (if e.reason.isNone then 1 else 0) := by
  rw [maxLevel, decisionLevel, List.take_length, List.filter_append, List.length_append]
  have hT : (T.filter (fun x ↦ x.reason.isNone)).length = maxLevel T := by
    rw [maxLevel, decisionLevel, List.take_length]
  rw [hT]
  by_cases he : e.reason.isNone = true
  · simp [he]
  · simp [he]

/-- Appending an entry to `levelPrefix`. -/
theorem levelPrefix_append_singleton (T : List (TrailEntry V)) (e : TrailEntry V) (ℓ : ℕ) :
    levelPrefix (T ++ [e]) ℓ =
      if maxLevel (T ++ [e]) ≤ ℓ then T ++ [e] else levelPrefix T ℓ := by
  unfold levelPrefix
  rw [levelPrefixAux_append_singleton]
  have hmax := maxLevel_append_singleton T e
  have hfilt : (T.filter (fun x ↦ x.reason.isNone)).length = maxLevel T := by
    rw [maxLevel, decisionLevel, List.take_length]
  rw [hfilt, zero_add, ← hmax]

/-- `levelPrefix` at `ℓ ≥ maxLevel T` equals all of `T`. -/
theorem levelPrefix_of_ge_maxLevel {T : List (TrailEntry V)} {ℓ : ℕ} (h : maxLevel T ≤ ℓ) :
    levelPrefix T ℓ = T := by
  induction T using List.reverseRecOn with
  | nil => rfl
  | append_singleton T₀ e _ =>
    unfold levelPrefix
    rw [levelPrefixAux_append_singleton]
    have hmax := maxLevel_append_singleton T₀ e
    have hfilt : (T₀.filter (fun x ↦ x.reason.isNone)).length = maxLevel T₀ := by
      rw [maxLevel, decisionLevel, List.take_length]
    rw [hfilt, zero_add, ← hmax]
    simp only [h, ↓reduceIte]

/-- Decision level of `levelPrefix T ℓ` is `min (maxLevel T) ℓ`. -/
theorem maxLevel_levelPrefix (T : List (TrailEntry V)) (ℓ : ℕ) :
    maxLevel (levelPrefix T ℓ) = min (maxLevel T) ℓ := by
  induction T using List.reverseRecOn with
  | nil => simp [levelPrefix, levelPrefixAux, maxLevel, decisionLevel]
  | append_singleton T₀ e ih =>
    unfold levelPrefix
    rw [levelPrefixAux_append_singleton]
    have hmax := maxLevel_append_singleton T₀ e
    have hfilt : (T₀.filter (fun x ↦ x.reason.isNone)).length = maxLevel T₀ := by
      rw [maxLevel, decisionLevel, List.take_length]
    rw [hfilt, zero_add, ← hmax]
    by_cases hle : maxLevel (T₀ ++ [e]) ≤ ℓ
    · simp only [hle, ↓reduceIte]
      omega
    · simp only [hle, ↓reduceIte]
      change maxLevel (levelPrefix T₀ ℓ) = min (maxLevel (T₀ ++ [e])) ℓ
      rw [ih]
      by_cases he : e.reason.isNone = true
      · simp only [he, ↓reduceIte] at hmax
        omega
      · simp only [he, Bool.false_eq_true, ↓reduceIte, add_zero] at hmax
        omega

/-- Key structure of the last decision level: when `maxLevel T = d + 1`, letting
`k = (levelPrefix T d).length`, we have:
1. `k < T.length`,
2. `T[k].reason = none` (entry `k` is the last decision!),
3. `∀ j, k < j → j < T.length → T[j].reason.isSome` (every entry after `k` is propagated!). -/
theorem last_decision_spec {T : List (TrailEntry V)} {d : ℕ} (hmax : maxLevel T = d + 1) :
    let k := (levelPrefix T d).length
    k < T.length ∧ (∃ hk : k < T.length, (T[k]).reason = none) ∧
    ∀ j (hj : j < T.length), k < j → (T[j]).reason.isSome := by
  induction T using List.reverseRecOn generalizing d with
  | nil => simp [maxLevel, decisionLevel] at hmax
  | append_singleton T₀ e ih =>
    have hmax_eq := maxLevel_append_singleton T₀ e
    have hlp : levelPrefix (T₀ ++ [e]) d = levelPrefix T₀ d := by
      unfold levelPrefix
      rw [levelPrefixAux_append_singleton]
      have hfilt : (T₀.filter (fun x ↦ x.reason.isNone)).length = maxLevel T₀ := by
        rw [maxLevel, decisionLevel, List.take_length]
      rw [hfilt, zero_add, ← hmax_eq]
      have hnot : ¬ maxLevel (T₀ ++ [e]) ≤ d := by omega
      simp only [hnot, ↓reduceIte]
    by_cases he : e.reason.isNone = true
    · simp only [he, ↓reduceIte] at hmax_eq
      have hd : maxLevel T₀ = d := by omega
      have hlp0 : levelPrefix T₀ d = T₀ := levelPrefix_of_ge_maxLevel (le_of_eq hd)
      have hk : (levelPrefix (T₀ ++ [e]) d).length = T₀.length := by rw [hlp, hlp0]
      refine ⟨by rw [hk]; simp, ⟨by rw [hk]; simp, ?_⟩, ?_⟩
      · simp only [hk, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact Option.isNone_iff_eq_none.mp he
      · intro j hj hgt
        simp only [hk, List.length_append, List.length_singleton] at hj hgt
        omega
    · simp only [he, Bool.false_eq_true, ↓reduceIte, add_zero] at hmax_eq
      have hd : maxLevel T₀ = d + 1 := by omega
      rcases ih hd with ⟨hlt0, ⟨hk0, hnone0⟩, hsome0⟩
      have hk : (levelPrefix (T₀ ++ [e]) d).length = (levelPrefix T₀ d).length := by rw [hlp]
      refine ⟨by rw [hk]; simp; omega, ⟨by rw [hk]; simp; omega, ?_⟩, ?_⟩
      · simp only [hk]
        rw [List.getElem_append_left hk0]
        exact hnone0
      · intro j hj hgt
        simp only [hk] at hgt
        by_cases hj0 : j < T₀.length
        · rw [List.getElem_append_left hj0]
          exact hsome0 j hj0 hgt
        · have hjeq : j = T₀.length := by simp at hj; omega
          subst hjeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          cases hr : e.reason with
          | none => simp [hr] at he
          | some _ => rfl

/-- Monotonicity of `levelPrefix` in the level parameter. -/
theorem levelPrefix_mono_length (T : List (TrailEntry V)) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (levelPrefix T ℓ₁).length ≤ (levelPrefix T ℓ₂).length := by
  suffices hgen : ∀ cur, (levelPrefixAux ℓ₁ cur T).length ≤ (levelPrefixAux ℓ₂ cur T).length from
    hgen 0
  induction T with
  | nil => intro _; simp [levelPrefixAux]
  | cons e rest ih =>
    intro cur
    unfold levelPrefixAux
    dsimp only
    let nxt := if e.reason.isNone then cur + 1 else cur
    change (if nxt ≤ ℓ₁ then e :: levelPrefixAux ℓ₁ nxt rest else []).length ≤
      (if nxt ≤ ℓ₂ then e :: levelPrefixAux ℓ₂ nxt rest else []).length
    by_cases h1 : nxt ≤ ℓ₁
    · have h2 : nxt ≤ ℓ₂ := le_trans h1 h
      simp only [h1, h2, ↓reduceIte, List.length_cons]
      exact Nat.add_le_add_right (ih nxt) 1
    · simp only [h1, ↓reduceIte, List.length_nil]
      exact Nat.zero_le _

/-- `levelSubspace` is monotone in the level. -/
theorem levelSubspace_mono (T : List (TrailEntry V)) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    levelSubspace T ℓ₁ ≤ levelSubspace T ℓ₂ := by
  rw [levelSubspace, levelSubspace, levelPrefix_eq_take T ℓ₁, levelPrefix_eq_take T ℓ₂,
    trailSubspace_take_eq, trailSubspace_take_eq]
  exact trailSubspace_mono T (levelPrefix_mono_length T h)

/-- `levelSubspace T ℓ ≤ trailTotalSubspace T`. -/
theorem levelSubspace_le_total (T : List (TrailEntry V)) (ℓ : ℕ) :
    levelSubspace T ℓ ≤ trailTotalSubspace T := by
  rw [levelSubspace, levelPrefix_eq_take, trailSubspace_take_eq]
  exact trailSubspace_le_total T _

/-- Number of propagated units strictly above level `ℓ` equals
`numPropagated T - numPropagated (levelPrefix T ℓ)`. -/
theorem numPropagated_levelPrefix_add_tail (T : List (TrailEntry V)) (ℓ : ℕ) :
    numPropagated (levelPrefix T ℓ) +
      ((T.drop (levelPrefix T ℓ).length).filter (fun e ↦ e.reason.isSome)).length =
      numPropagated T := by
  conv_rhs => rw [← List.take_append_drop (levelPrefix T ℓ).length T]
  rw [← levelPrefix_eq_take T ℓ]
  simp [numPropagated, List.filter_append]

/-- The empty trail has zero propagated entries. -/
theorem numPropagated_nil : numPropagated ([] : List (TrailEntry V)) = 0 := by
  simp [numPropagated]

/-- Appending a single entry increments `numPropagated` iff its reason is `some _`. -/
theorem numPropagated_append_singleton (T : List (TrailEntry V)) (e : TrailEntry V) :
    numPropagated (T ++ [e]) = numPropagated T + if e.reason.isSome then 1 else 0 := by
  simp only [numPropagated, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

/-- If every entry on `T` is propagated, then `numPropagated T = T.length`. -/
theorem numPropagated_eq_length_of_forall_isSome {T : List (TrailEntry V)}
    (h : ∀ e ∈ T, e.reason.isSome = true) : numPropagated T = T.length := by
  unfold numPropagated
  rw [List.filter_eq_self.mpr h]

/-- A conflict trail for `Δ`: a valid trail `trail` together with a clause `botReason ∈ Δ`
falsified by `trailTotalSubspace trail`. -/
structure ConflictTrail (Δ : XNF V) where
  /-- Chronological trail of decisions and propagated units `f₁, …, fₘ`. -/
  trail : List (TrailEntry V)
  /-- Trail validity invariant. -/
  valid : ValidTrail Δ trail
  /-- Reason clause `R_⊥ ∈ Δ` deriving contradiction `1`. -/
  botReason : LinearClause V
  /-- `R_⊥` belongs to `Δ`. -/
  botReason_mem : botReason ∈ Δ
  /-- `neg(R_⊥) ≤ span(Uₘ)`. -/
  bot_prop : UnitPropBot (trailTotalSubspace trail) botReason

/-- The set of reason clauses `R` appearing in a conflict trail (including `R_⊥`). -/
def ConflictTrail.reasonClauses {Δ : XNF V} (ct : ConflictTrail Δ) : XNF V :=
  {C | C = ct.botReason ∨ ∃ e ∈ ct.trail, e.reason = some C}

/-- Membership characterization for `ConflictTrail.reasonClauses`. -/
theorem ConflictTrail.mem_reasonClauses_iff {Δ : XNF V} (ct : ConflictTrail Δ)
    (C : LinearClause V) :
    C ∈ ct.reasonClauses ↔ C = ct.botReason ∨ ∃ e ∈ ct.trail, e.reason = some C := Iff.rfl

/-- Every reason clause of a conflict trail belongs to `Δ`. -/
theorem ConflictTrail.reasonClauses_subset {Δ : XNF V} (ct : ConflictTrail Δ) :
    ct.reasonClauses ⊆ Δ := by
  intro C hC
  rcases hC with rfl | ⟨e, he, hreason⟩
  · exact ct.botReason_mem
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hspec := ct.valid.getElem_spec hi
    rw [hreason] at hspec
    exact hspec.1

/-- The set of reason clauses from trail indices `≥ stop` (plus `R_⊥`). -/
def ConflictTrail.tailReasonClauses {Δ : XNF V} (ct : ConflictTrail Δ) (stop : ℕ) : XNF V :=
  {C | C = ct.botReason ∨ ∃ e ∈ ct.trail.drop stop, e.reason = some C}

/-- Membership characterization for `ConflictTrail.tailReasonClauses`. -/
theorem ConflictTrail.mem_tailReasonClauses_iff {Δ : XNF V} (ct : ConflictTrail Δ) (stop : ℕ)
    (C : LinearClause V) :
    C ∈ ct.tailReasonClauses stop ↔
      C = ct.botReason ∨ ∃ e ∈ ct.trail.drop stop, e.reason = some C :=
  Iff.rfl

theorem ConflictTrail.tailReasonClauses_subset {Δ : XNF V} (ct : ConflictTrail Δ) (stop : ℕ) :
    ct.tailReasonClauses stop ⊆ ct.reasonClauses := by
  intro C hC
  rcases hC with rfl | ⟨e, he, hr⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, List.mem_of_mem_drop he, hr⟩

/-- A clause `C` is a **conflict clause** w.r.t. conflict trail `ct` if `neg(C) ≤ span(Uₘ)` and
`neg(C)` is conflict-like w.r.t. `ct.reasonClauses`. -/
def IsConflictClause {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) : Prop :=
  C.linneg ≤ trailTotalSubspace ct.trail ∧ ConflictLike ct.reasonClauses C.linneg

/-- Characterization of `IsConflictClause`. -/
theorem isConflictClause_iff {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) :
    IsConflictClause ct C ↔
      C.linneg ≤ trailTotalSubspace ct.trail ∧ ConflictLike ct.reasonClauses C.linneg := Iff.rfl

/-- `k` is the **asserting level** of a conflict clause `C` w.r.t. `ct` if `k` is the smallest
decision level at which unit propagation on `C` from `levelSubspace ct.trail k` produces some
propagation. -/
def IsAssertingLevel {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) (k : ℕ) : Prop :=
  UnitPropagates (levelSubspace ct.trail k) C ∧
  ∀ j < k, ¬ UnitPropagates (levelSubspace ct.trail j) C

/-- Characterization of `IsAssertingLevel`. -/
theorem isAssertingLevel_iff {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) (k : ℕ) :
    IsAssertingLevel ct C k ↔
      UnitPropagates (levelSubspace ct.trail k) C ∧
      ∀ j < k, ¬ UnitPropagates (levelSubspace ct.trail j) C := Iff.rfl

/-- A conflict clause `C` is **asserting** if its asserting level is strictly less than
`maxLevel ct.trail`. -/
def IsAssertingClause {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) : Prop :=
  IsConflictClause ct C ∧ ∃ k < maxLevel ct.trail, IsAssertingLevel ct C k

/-- Characterization of `IsAssertingClause`. -/
theorem isAssertingClause_iff {Δ : XNF V} (ct : ConflictTrail Δ) (C : LinearClause V) :
    IsAssertingClause ct C ↔
      IsConflictClause ct C ∧ ∃ k < maxLevel ct.trail, IsAssertingLevel ct C k := Iff.rfl

/-- Existence of a minimal asserting level whenever `C` propagates at some level `< d`. -/
theorem exists_isAssertingLevel_of_propagates {Δ : XNF V} (ct : ConflictTrail Δ)
    {C : LinearClause V} {k₀ : ℕ} (hk₀ : UnitPropagates (levelSubspace ct.trail k₀) C) :
    ∃ k ≤ k₀, IsAssertingLevel ct C k := by
  classical
  have hex : ∃ k, UnitPropagates (levelSubspace ct.trail k) C := ⟨k₀, hk₀⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hk₀, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

end CslibFrontier.Logics.Propositional.ResParity
