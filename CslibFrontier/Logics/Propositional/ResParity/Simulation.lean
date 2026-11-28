module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.InputRes

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel

/-!
# Polynomial Simulation of Parity Resolution by Parity CDCL

Absorption of subspaces under parity unit propagation, asserting-like decompositions, existence of
asserting-like decompositions along a subspace proof trace, absorption via parity CDCL clause
learning, and full polynomial simulation of `Res(⊕)` by `CDCL(⊕)` under arbitrary asserting
learning schemes.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.IsDecomposition`,
  `CslibFrontier.Logics.Propositional.ResParity.IsAbsorbed`,
  `CslibFrontier.Logics.Propositional.ResParity.IsAssertingLike`
* `CslibFrontier.Logics.Propositional.ResParity.SubspaceResTrace`,
  `CslibFrontier.Logics.Propositional.ResParity.OracleScheme`

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.prop_findassertlike`: finding an asserting-like
  decomposition from a `Res(⊕)` refutation.
* `CslibFrontier.Logics.Propositional.ResParity.prop_absorb`: absorbing an asserting-like
  decomposition with at most `2 * |V|` learned clauses.
* `CslibFrontier.Logics.Propositional.ResParity.thm_full_simulation`,
  `CslibFrontier.Logics.Propositional.ResParity.thm_full_simulation_addCoB`,
  `CslibFrontier.Logics.Propositional.ResParity.thm_full_simulation_anyAsserting`: polynomial
  simulation of `Res(⊕)` refutations by parity CDCL learning at most `2 * |V|² * M` clauses.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

variable {V : Type*} [Fintype V]

/-! ### Decompositions, Absorption, and Finding Asserting-Like Clauses -/

/-- A **decomposition** of a subspace `V₀` is a pair `(V', f)` with `V₀ = span(V', f)`. -/
def IsDecomposition (V₀ V' : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V) : Prop :=
  V₀ = V' ⊔ Submodule.span (ZMod 2) {f}

omit [Fintype V] in
/-- Characterization of `IsDecomposition`. -/
theorem isDecomposition_iff (V₀ V' : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V) :
    IsDecomposition V₀ V' f ↔ V₀ = V' ⊔ Submodule.span (ZMod 2) {f} := Iff.rfl

/-- A decomposition `(V', f)` is **absorbed** by `Δ` if unit propagation from `V'` (whenever `V'`
is consistent) either reaches contradiction or derives `f + 1`. -/
def IsAbsorbed (Δ : XNF V) (V' : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V) : Prop :=
  ∀ hV' : AffineEq.eqFalse ∉ V',
    UPReach Δ (.consistent V' hV') .bot ∨
    ∃ (W : Submodule (ZMod 2) (AffineEq V)) (hW : AffineEq.eqFalse ∉ W),
      UPReach Δ (.consistent V' hV') (.consistent W hW) ∧ f + AffineEq.eqFalse ∈ W

/-- Characterization of `IsAbsorbed`. -/
theorem isAbsorbed_iff (Δ : XNF V) (V' : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V) :
    IsAbsorbed Δ V' f ↔
      ∀ hV' : AffineEq.eqFalse ∉ V',
        UPReach Δ (.consistent V' hV') .bot ∨
        ∃ (W : Submodule (ZMod 2) (AffineEq V)) (hW : AffineEq.eqFalse ∉ W),
          UPReach Δ (.consistent V' hV') (.consistent W hW) ∧ f + AffineEq.eqFalse ∈ W :=
  Iff.rfl

/-- Absorption is monotone as clauses are added to `Δ`. -/
theorem IsAbsorbed.mono_clauses {Δ₁ Δ₂ : XNF V} {V' : Submodule (ZMod 2) (AffineEq V)}
    {f : AffineEq V} (h : IsAbsorbed Δ₁ V' f) (hsub : Δ₁ ⊆ Δ₂) : IsAbsorbed Δ₂ V' f := by
  rw [isAbsorbed_iff] at h ⊢
  intro hV'
  rcases h hV' with hbot | ⟨W, hW, hreach, hf1⟩
  · exact Or.inl (hbot.mono_clauses hsub)
  · exact Or.inr ⟨W, hW, hreach.mono_clauses hsub, hf1⟩

/-- A decomposition `(V', f)` of a conflict-like subspace `V₀` is **asserting-like for `Δ`** if
`(V', f)` is not absorbed by `Δ`. -/
def IsAssertingLike (Δ : XNF V) (V₀ V' : Submodule (ZMod 2) (AffineEq V))
    (f : AffineEq V) : Prop :=
  ConflictLike Δ V₀ ∧ IsDecomposition V₀ V' f ∧ ¬ IsAbsorbed Δ V' f

/-- Characterization of `IsAssertingLike`. -/
theorem isAssertingLike_iff (Δ : XNF V) (V₀ V' : Submodule (ZMod 2) (AffineEq V))
    (f : AffineEq V) :
    IsAssertingLike Δ V₀ V' f ↔
      ConflictLike Δ V₀ ∧ IsDecomposition V₀ V' f ∧ ¬ IsAbsorbed Δ V' f :=
  Iff.rfl

/-- Explicit trace of a `SubspaceResProof` recording the list `ds` of all `2 * M` decompositions
`(A, f)` and `(B, g)` used in addition steps. -/
inductive SubspaceResTrace (Δ : XNF V) :
    List (Submodule (ZMod 2) (AffineEq V) × AffineEq V) →
    List (Submodule (ZMod 2) (AffineEq V)) → Prop
  | nil : SubspaceResTrace Δ [] []
  | hyp {ds : List (Submodule (ZMod 2) (AffineEq V) × AffineEq V)}
      {ls : List (Submodule (ZMod 2) (AffineEq V))} {C : LinearClause V} :
      SubspaceResTrace Δ ds ls → C ∈ Δ → SubspaceResTrace Δ ds (C.linneg :: ls)
  | add {ds : List (Submodule (ZMod 2) (AffineEq V) × AffineEq V)}
      {ls : List (Submodule (ZMod 2) (AffineEq V))}
      {V₁ V₂ W A B : Submodule (ZMod 2) (AffineEq V)} {f g : AffineEq V} :
      SubspaceResTrace Δ ds ls →
      V₁ ∈ ls → V₂ ∈ ls →
      V₁ = A ⊔ Submodule.span (ZMod 2) {f} →
      V₂ = B ⊔ Submodule.span (ZMod 2) {g} →
      W = A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} →
      AffineEq.eqFalse ∉ W →
      SubspaceResTrace Δ ((A, f) :: (B, g) :: ds) (W :: ls)

/-- Every `M`-addition `SubspaceResProof` has a `SubspaceResTrace` recording exactly `2 * M`
decompositions. -/
theorem SubspaceResProof.exists_trace {Δ : XNF V} {M : ℕ}
    {ls : List (Submodule (ZMod 2) (AffineEq V))} (h : SubspaceResProof Δ M ls) :
    ∃ ds : List (Submodule (ZMod 2) (AffineEq V) × AffineEq V),
      ds.length = 2 * M ∧ SubspaceResTrace Δ ds ls := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | hyp _ hC ih =>
    rcases ih with ⟨ds, hlen, htr⟩
    exact ⟨ds, hlen, .hyp htr hC⟩
  | add _ h1 h2 hstep ih =>
    rcases ih with ⟨ds, hlen, htr⟩
    rcases (subspaceAddStep_iff ..).mp hstep with ⟨A, B, f, g, hV₁, hV₂, hW, hWcons⟩
    exact ⟨(A, f) :: (B, g) :: ds, by simp [hlen]; omega, .add htr h1 h2 hV₁ hV₂ hW hWcons⟩

/-- Helper: every `UPReach` from a `UPFixpoint` stays at that state. -/
private theorem upReach_eq_of_fixpoint {Δ : XNF V} {s₁ s₂ : UPState V}
    (h : UPReach Δ s₁ s₂) (hfix : UPFixpoint Δ s₁) : s₁ = s₂ := by
  rw [upReach_iff] at h
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact ((upFixpoint_iff ..).mp hfix _ hstep).elim

/-- Helper: every `UPReach` between consistent states monotonically enlarges the subspace. -/
private theorem upReach_consistent_le {Δ : XNF V}
    {U₁ U₂ : Submodule (ZMod 2) (AffineEq V)} {hU₁ : AffineEq.eqFalse ∉ U₁}
    {hU₂ : AffineEq.eqFalse ∉ U₂}
    (h : UPReach Δ (.consistent U₁ hU₁) (.consistent U₂ hU₂)) :
    U₁ ≤ U₂ := by
  rcases h.exists_upReachEq with ⟨k, hk⟩
  clear h
  generalize hs₁ : UPState.consistent U₁ hU₁ = s₁ at hk
  generalize hs₂ : UPState.consistent U₂ hU₂ = s₂ at hk
  induction hk generalizing U₁ hU₁ with
  | refl =>
    have hEq := hs₁.trans hs₂.symm
    injection hEq with hUeq
    exact hUeq ▸ le_rfl
  | botStep => cases hs₂
  | @eqStep _ U₀ hU₀ _ e _ _ hprop _ ih =>
    cases hs₁
    exact le_trans le_sup_left
      (ih (hU₁ := (consistent_sup_singleton_iff hU₀ e).mpr hprop.add_eqFalse_notMem) rfl hs₂)

/-- Key absorption-combination lemma: if `(A, f)` and `(B, g)` are both
absorbed by `Δ`, then consistent `W = span(A, B, f + g + 1)` is conflict-like w.r.t. `Δ`. -/
private theorem conflictLike_of_absorbed_pair {Δ : XNF V}
    {A B W : Submodule (ZMod 2) (AffineEq V)} {f g : AffineEq V}
    (hW : W = A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse})
    (hWcons : AffineEq.eqFalse ∉ W)
    (habsA : IsAbsorbed Δ A f) (habsB : IsAbsorbed Δ B g) :
    ConflictLike Δ W := by
  have hAW : A ≤ W := hW ▸ le_trans le_sup_left le_sup_left
  have hBW : B ≤ W := hW ▸ le_trans le_sup_right le_sup_left
  have hAcons : AffineEq.eqFalse ∉ A := fun h ↦ hWcons (hAW h)
  have hBcons : AffineEq.eqFalse ∉ B := fun h ↦ hWcons (hBW h)
  have hfgW : f + g + AffineEq.eqFalse ∈ W :=
    hW ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  rw [conflictLike_iff]
  refine ⟨hWcons, ?_⟩
  rcases (isAbsorbed_iff ..).mp habsA hAcons with hbotA | ⟨W_A, hW_A, hreachA, hf1A⟩
  · rcases hbotA.exists_upReachEq with ⟨k, hk⟩
    rcases hk.mono_subspace (hU₂ := hWcons) hAW with ⟨k', _, hbotW⟩
    exact hbotW.toUPReach
  · rcases hreachA.exists_upReachEq with ⟨kA, hkA⟩
    rcases hkA.mono_subspace (hU₂ := hWcons) hAW with
      ⟨k', _, hbotW⟩ | ⟨W₁, hW₁, k₁, _, hle1, hW_to_1⟩
    · exact hbotW.toUPReach
    · have hWW₁ : W ≤ W₁ := upReach_consistent_le hW_to_1.toUPReach
      have hf1W₁ : f + AffineEq.eqFalse ∈ W₁ := hle1 hf1A
      have hBW₁ : B ≤ W₁ := le_trans hBW hWW₁
      rcases (isAbsorbed_iff ..).mp habsB hBcons with hbotB | ⟨W_B, hW_B, hreachB, hg1B⟩
      · rcases hbotB.exists_upReachEq with ⟨kB, hkB⟩
        rcases hkB.mono_subspace (hU₂ := hW₁) hBW₁ with ⟨k', _, hbot1⟩
        exact hW_to_1.toUPReach.trans hbot1.toUPReach
      · rcases hreachB.exists_upReachEq with ⟨kB, hkB⟩
        rcases hkB.mono_subspace (hU₂ := hW₁) hBW₁ with
          ⟨k', _, hbot1⟩ | ⟨W₂, hW₂, k₂, _, hle2, h1_to_2⟩
        · exact hW_to_1.toUPReach.trans hbot1.toUPReach
        · exfalso
          have hW₁W₂ : W₁ ≤ W₂ := upReach_consistent_le h1_to_2.toUPReach
          have h1 : f + AffineEq.eqFalse ∈ W₂ := hW₁W₂ hf1W₁
          have h2 : g + AffineEq.eqFalse ∈ W₂ := hle2 hg1B
          have h3 : f + g + AffineEq.eqFalse ∈ W₂ := hW₁W₂ (hWW₁ hfgW)
          have hsum := W₂.add_mem (W₂.add_mem h1 h2) h3
          have heq : (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) +
              (f + g + AffineEq.eqFalse) = AffineEq.eqFalse := by
            calc (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + (f + g + AffineEq.eqFalse)
                = (f + f) + (g + g) + (AffineEq.eqFalse + AffineEq.eqFalse) +
                    AffineEq.eqFalse := by abel
              _ = AffineEq.eqFalse := by simp
          exact hW₂ (heq ▸ hsum)

/-- Given a `Res(⊕)`
refutation trace `SubspaceResTrace Δ₀ ds ls` (with `⊥ ∈ ls`) and any superset `Δ ⊇ Δ₀` for which
unit propagation alone cannot derive contradiction (`¬ ConflictLike Δ ⊥`), there exists a
decomposition `(V', f) ∈ ds` that is asserting-like for `Δ` (w.r.t. some consistent `V₀ ∈ ls`). -/
theorem prop_findassertlike_trace {Δ₀ Δ : XNF V}
    {ds : List (Submodule (ZMod 2) (AffineEq V) × AffineEq V)}
    {ls : List (Submodule (ZMod 2) (AffineEq V))}
    (htr : SubspaceResTrace Δ₀ ds ls) (hsub : Δ₀ ⊆ Δ)
    (hbot : (⊥ : Submodule (ZMod 2) (AffineEq V)) ∈ ls)
    (hno_up : ¬ ConflictLike Δ ⊥) :
    ∃ (V₀ : Submodule (ZMod 2) (AffineEq V)) (p : Submodule (ZMod 2) (AffineEq V) × AffineEq V),
      V₀ ∈ ls ∧ p ∈ ds ∧ IsAssertingLike Δ V₀ p.1 p.2 := by
  by_contra hnone
  push Not at hnone
  have hall : (∀ V₀ p, V₀ ∈ ls → p ∈ ds → ¬ IsAssertingLike Δ V₀ p.1 p.2) →
      ∀ W ∈ ls, ConflictLike Δ W := by
    clear hbot hno_up hnone
    induction htr with
    | nil => intro _ _ hm; exact (List.not_mem_nil hm).elim
    | @hyp ds' ls' C _ hC ih =>
      intro hno
      have ih' : ∀ W ∈ ls', ConflictLike Δ W := ih (fun V₀ p hV₀ hp ↦
        hno V₀ p (List.mem_cons_of_mem _ hV₀) hp)
      intro W hW
      rcases List.mem_cons.mp hW with rfl | hW'
      · exact (conflictLike_iff_exists_conflictLikeN ..).mpr
          ⟨0, conflictLikeN_zero_of_mem (hsub hC)⟩
      · exact ih' W hW'
    | @add ds' ls' V₁ V₂ W A B f g _ hV₁ hV₂ hA hB hW hWcons ih =>
      intro hno
      have ih' : ∀ X ∈ ls', ConflictLike Δ X := ih (fun V₀ p hV₀ hp ↦
        hno V₀ p (List.mem_cons_of_mem _ hV₀)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      have hcl₁ : ConflictLike Δ V₁ := ih' V₁ hV₁
      have hcl₂ : ConflictLike Δ V₂ := ih' V₂ hV₂
      have habsA : IsAbsorbed Δ A f := by
        by_contra hnot
        exact hno V₁ (A, f) (List.mem_cons_of_mem _ hV₁) (List.mem_cons_self ..)
          ((isAssertingLike_iff ..).mpr ⟨hcl₁, (isDecomposition_iff ..).mpr hA, hnot⟩)
      have habsB : IsAbsorbed Δ B g := by
        by_contra hnot
        exact hno V₂ (B, g) (List.mem_cons_of_mem _ hV₂)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          ((isAssertingLike_iff ..).mpr ⟨hcl₂, (isDecomposition_iff ..).mpr hB, hnot⟩)
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact conflictLike_of_absorbed_pair hW hWcons habsA habsB
      · exact ih' X hX'
  exact hno_up (hall hnone ⊥ hbot)

/-- If unit propagation alone cannot
derive contradiction from `Δ`, then every `Res(⊕)` refutation of `Δ` contains an addition step
whose left or right premise decomposition `(A, f)` or `(B, g)` is asserting-like for `Δ`. -/
theorem prop_findassertlike {Δ : XNF V} {M : ℕ}
    {ls : List (Submodule (ZMod 2) (AffineEq V))}
    (hpf : SubspaceResProof Δ M ls) (hbot : (⊥ : Submodule (ZMod 2) (AffineEq V)) ∈ ls)
    (hno_up : ¬ ConflictLike Δ ⊥) :
    ∃ (V₀ V' : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V),
      V₀ ∈ ls ∧ IsAssertingLike Δ V₀ V' f := by
  rcases hpf.exists_trace with ⟨ds, _, htr⟩
  rcases prop_findassertlike_trace htr subset_rfl hbot hno_up with ⟨V₀, ⟨V', f⟩, hV₀, _, hass⟩
  exact ⟨V₀, V', f, hV₀, hass⟩

/-! ### Absorption and Polynomial Simulation of `Res(⊕)` by `CDCL(⊕)` -/

/-- A deterministic asserting clause learning oracle bundled as a `LearningScheme`. -/
def OracleScheme
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V) :
    LearningScheme V :=
  fun ct hdec C ↦ C = learn ct hdec

/-- Every `OracleScheme` satisfying `hlearn` refines `AnyAssertingScheme`. -/
theorem CDCLRun.oracle_to_anyAsserting
    {learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V}
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {o₁ o₂ : CDCLOutcome V} (h : CDCLRun (OracleScheme learn) o₁ o₂) :
    CDCLRun AnyAssertingScheme o₁ o₂ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine .tail ih ?_
    cases hstep with
    | propagate hR hup => exact .propagate hR hup
    | learnBackjump ct htrail hdec hsch hlevel hk_lt =>
      subst hsch
      exact .learnBackjump ct htrail hdec ((anyAssertingScheme_iff ..).mpr (hlearn ct hdec))
        hlevel hk_lt
    | decide hfix hlen hf hf1 => exact .decide hfix hlen hf hf1
    | restart hfix hlen => exact .restart hfix hlen
    | returnUnsat ct htrail hnodec => exact .returnUnsat ct htrail hnodec
    | returnSat hfix hlen hsol => exact .returnSat hfix hlen hsol

/-- Helper: if `W ≤ U_*`, `U_*` is a consistent UP fixed point of `Δ`, and `R ∈ Δ` unit-propagates
`e` from `W`, then `e ∈ U_*`. -/
private theorem mem_fixpoint_of_unitPropEq {Δ : XNF V}
    {W U_star : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U_star}
    {R : LinearClause V} {e : AffineEq V}
    (hfix : UPFixpoint Δ (.consistent U_star hU)) (hR : R ∈ Δ)
    (hle : W ≤ U_star) (hup : UnitPropEq W R e) :
    e ∈ U_star := by
  by_contra heU
  by_cases he1U : e + AffineEq.eqFalse ∈ U_star
  · have hbot : UnitPropBot U_star R :=
      UnitPropBot.of_le (le_trans hup.le_sup
        (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr he1U)))
    exact (upFixpoint_iff ..).mp hfix .bot (.bot hR hbot)
  · by_cases hRle : R.linneg ≤ U_star
    · exact (upFixpoint_iff ..).mp hfix .bot (.bot hR (UnitPropBot.of_le hRle))
    · have hup' : UnitPropEq U_star R e :=
        ⟨hRle, le_trans hup.le_sup (sup_le_sup_right hle _), heU, he1U⟩
      exact (upFixpoint_iff ..).mp hfix _ (.eq hR hup')

/-- Helper: if `U` is consistent and every decision on a valid trail `T` lies in `U`, and `U_*` is
a consistent UP fixed point extending `U`, then `trailTotalSubspace T ≤ U_*`. -/
private theorem validTrail_le_fixpoint {Δ : XNF V} {T : List (TrailEntry V)}
    {U U_star : Submodule (ZMod 2) (AffineEq V)} {hU_star : AffineEq.eqFalse ∉ U_star}
    (hval : ValidTrail Δ T) (hfix : UPFixpoint Δ (.consistent U_star hU_star))
    (hUle : U ≤ U_star) (hdec : ∀ e ∈ T, e.reason = none → e.eq ∈ U) :
    trailTotalSubspace T ≤ U_star := by
  induction hval with
  | nil => rw [trailTotalSubspace_nil]; exact bot_le
  | @decision T₀ f _ _ _ ih =>
    rw [trailTotalSubspace_append_singleton]
    refine sup_le (ih fun e he hr ↦ hdec e (List.mem_append_left _ he) hr) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact hUle (hdec ⟨f, none⟩ (List.mem_append_right _ (List.mem_singleton_self _)) rfl)
  | @propagate T₀ f R _ hR hup ih =>
    have hprev := ih (fun e he hr ↦ hdec e (List.mem_append_left _ he) hr)
    rw [trailTotalSubspace_append_singleton]
    refine sup_le hprev ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact mem_fixpoint_of_unitPropEq hfix hR hprev hup

/-- Helper: `maxLevel T ≤ T.length`. -/
private theorem maxLevel_le_length (T : List (TrailEntry V)) : maxLevel T ≤ T.length := by
  induction T using List.reverseRecOn with
  | nil => simp [maxLevel_nil]
  | append_singleton T₀ e ih =>
    rw [maxLevel_append_singleton, List.length_append, List.length_singleton]
    split_ifs <;> omega

/-- Helper: appending entries to a trail `T` does not change `levelPrefix _ k` when
`k < maxLevel T`. -/
private theorem levelPrefix_append_of_lt_maxLevel (T tail : List (TrailEntry V)) {k : ℕ}
    (hk : k < maxLevel T) :
    levelPrefix (T ++ tail) k = levelPrefix T k := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton ts e ih =>
    rw [← List.append_assoc, levelPrefix_append_singleton, maxLevel_append_singleton]
    have hge : maxLevel T ≤ maxLevel (T ++ ts) := by
      clear ih hk
      induction ts using List.reverseRecOn with
      | nil => simp
      | append_singleton ts' e' ih' =>
        rw [← List.append_assoc, maxLevel_append_singleton]
        split_ifs <;> omega
    have hnot : ¬ (maxLevel (T ++ ts) + (if e.reason.isNone then 1 else 0) ≤ k) := by omega
    simp only [hnot, ↓reduceIte]
    exact ih

/-- Helper: a valid trail at full dimension `|V|` with no unit propagations witnesses
satisfiability of `Δ`. -/
private theorem satisfiable_of_full_validTrail {Δ : XNF V} {T : List (TrailEntry V)}
    (hval : ValidTrail Δ T) (hlen : T.length = Fintype.card V)
    (hno : ∀ R ∈ Δ, ¬ UnitPropagates (trailTotalSubspace T) R) :
    XNF.Satisfiable Δ := by
  have hfin : Module.finrank (ZMod 2) (trailTotalSubspace T) = Fintype.card V :=
    hval.finrank_eq_length.trans hlen
  rcases existsUnique_solution_of_finrank_eq_card hval.consistent hfin with ⟨x, hx, _⟩
  rw [XNF.satisfiable_iff]
  refine ⟨x, (XNF.satisfies_iff x Δ).mpr fun R hR ↦ ?_⟩
  by_contra hnot
  have hRle : R.linneg ≤ trailTotalSubspace T := by
    intro g hg
    have hgx : g.eval x := by
      have hneg : ∀ f ∈ R.eqs, ¬ f.eval x := by
        intro f hf hfx
        exact hnot ((LinearClause.eval_iff x R).mpr ⟨f, hf, hfx⟩)
      rw [LinearClause.linneg_eq_span] at hg
      exact (eval_span_iff x _).mpr (by
        rintro _ ⟨f, hf, rfl⟩
        exact (AffineEq.eval_add_eqFalse x f).mpr (hneg f hf)) g hg
    rcases mem_or_add_eqFalse_mem_of_finrank_eq_card hval.consistent hfin g with hm | hm1
    · exact hm
    · exfalso
      exact ((AffineEq.eval_add_eqFalse x g).mp (hx _ hm1)) hgx
  exact hno R hR ((unitPropagates_iff ..).mpr (Or.inl (UnitPropBot.of_le hRle)))

/-- Helper: saturating `CDCLStep.propagate` from a valid running state reaches either a conflict
trail or a UP fixed point, only appending propagated entries without changing `clauses`,
`numLearned`, or `maxLevel`. -/
private theorem cdcl_saturate_up (scheme : LearningScheme V)
    {st : CDCLState V} (hval : ValidTrail st.clauses st.trail) :
    ∃ st' : CDCLState V,
      CDCLRun scheme (.running st) (.running st') ∧
      st'.clauses = st.clauses ∧
      st'.numLearned = st.numLearned ∧
      ValidTrail st'.clauses st'.trail ∧
      maxLevel st'.trail = maxLevel st.trail ∧
      trailTotalSubspace st.trail ≤ trailTotalSubspace st'.trail ∧
      (∃ tail : List (TrailEntry V), st'.trail = st.trail ++ tail) ∧
      (∀ e ∈ st'.trail, e.reason = none → ∃ e' ∈ st.trail, e'.reason = none ∧ e'.eq = e.eq) ∧
      ((∃ R ∈ st'.clauses, UnitPropBot (trailTotalSubspace st'.trail) R) ∨
        (∀ R ∈ st'.clauses, ¬ UnitPropagates (trailTotalSubspace st'.trail) R)) := by
  suffices h : ∀ m (st : CDCLState V), ValidTrail st.clauses st.trail →
      Fintype.card V - st.trail.length ≤ m →
      ∃ st' : CDCLState V,
        CDCLRun scheme (.running st) (.running st') ∧
        st'.clauses = st.clauses ∧
        st'.numLearned = st.numLearned ∧
        ValidTrail st'.clauses st'.trail ∧
        maxLevel st'.trail = maxLevel st.trail ∧
        trailTotalSubspace st.trail ≤ trailTotalSubspace st'.trail ∧
        (∃ tail : List (TrailEntry V), st'.trail = st.trail ++ tail) ∧
        (∀ e ∈ st'.trail, e.reason = none → ∃ e' ∈ st.trail, e'.reason = none ∧ e'.eq = e.eq) ∧
        ((∃ R ∈ st'.clauses, UnitPropBot (trailTotalSubspace st'.trail) R) ∨
          (∀ R ∈ st'.clauses, ¬ UnitPropagates (trailTotalSubspace st'.trail) R)) from
    h (Fintype.card V - st.trail.length) st hval le_rfl
  intro m
  induction m with
  | zero =>
    intro st hval hm
    have hlen : st.trail.length = Fintype.card V := by
      have := hval.length_le_card; omega
    refine ⟨st, .refl, rfl, rfl, hval, rfl, le_rfl, ⟨[], by simp⟩,
      fun e he hr ↦ ⟨e, he, hr, rfl⟩, ?_⟩
    by_cases hbot : ∃ R ∈ st.clauses, UnitPropBot (trailTotalSubspace st.trail) R
    · exact Or.inl hbot
    · right
      intro R hR hprop
      rcases (unitPropagates_iff ..).mp hprop with hb | ⟨f, hf⟩
      · exact hbot ⟨R, hR, hb⟩
      · have hval' : ValidTrail st.clauses (st.trail ++ [⟨f, some R⟩]) :=
          ValidTrail.propagate hval hR hf
        have hlen' := hval'.length_le_card
        simp only [List.length_append, List.length_singleton] at hlen'
        omega
  | succ m ih =>
    intro st hval hm
    by_cases hbot : ∃ R ∈ st.clauses, UnitPropBot (trailTotalSubspace st.trail) R
    · exact ⟨st, .refl, rfl, rfl, hval, rfl, le_rfl, ⟨[], by simp⟩,
        fun e he hr ↦ ⟨e, he, hr, rfl⟩, Or.inl hbot⟩
    · by_cases heq : ∃ R ∈ st.clauses, ∃ f, UnitPropEq (trailTotalSubspace st.trail) R f
      · rcases heq with ⟨R, hR, f, hf⟩
        let st₁ : CDCLState V :=
          { clauses := st.clauses
            trail := st.trail ++ [⟨f, some R⟩]
            numLearned := st.numLearned
            numEqProps := st.numEqProps + 1
            numBotProps := st.numBotProps }
        have hstep : CDCLStep scheme (.running st) (.running st₁) := .propagate hR hf
        have hval₁ : ValidTrail st₁.clauses st₁.trail := ValidTrail.propagate hval hR hf
        have hlen₁ : st₁.trail.length = st.trail.length + 1 := by simp [st₁]
        have hle_card := hval₁.length_le_card
        rcases ih st₁ hval₁ (by omega) with
          ⟨st', hrun', hcl', hnl', hval', hmax', hsub', ⟨tail', htail'⟩, hdec', hdone⟩
        refine ⟨st', .head hstep hrun', hcl', hnl', hval', ?_, ?_, ?_, ?_, hdone⟩
        · rw [hmax']
          simp [st₁, maxLevel_append_singleton]
        · exact le_trans (by
            change trailTotalSubspace st.trail ≤ trailTotalSubspace (st.trail ++ [⟨f, some R⟩])
            rw [trailTotalSubspace_append_singleton]; exact le_sup_left) hsub'
        · exact ⟨⟨f, some R⟩ :: tail', by simpa [st₁, List.append_assoc] using htail'⟩
        · intro e he hr
          rcases hdec' e he hr with ⟨e₁, he₁, hr₁, heq₁⟩
          rcases List.mem_append.mp he₁ with hleft | hright
          · exact ⟨e₁, hleft, hr₁, heq₁⟩
          · rcases List.mem_singleton.mp hright with rfl
            simp at hr₁
      · refine ⟨st, .refl, rfl, rfl, hval, rfl, le_rfl, ⟨[], by simp⟩,
          fun e he hr ↦ ⟨e, he, hr, rfl⟩, Or.inr ?_⟩
        intro R hR hprop
        rcases (unitPropagates_iff ..).mp hprop with hb | ⟨f, hf⟩
        · exact hbot ⟨R, hR, hb⟩
        · exact heq ⟨R, hR, f, hf⟩

/-- Helper: given a consistent UP fixed point `U_*` of `st.clauses` extending `V'`, starting from
`st.trail = []` we can decide elements of `V'` with interleaved UP saturation until
`trailTotalSubspace st₁.trail = U_*`, without learning any clauses. -/
private theorem cdcl_decide_basis_to_fixpoint (scheme : LearningScheme V)
    {st : CDCLState V} {V' U_star : Submodule (ZMod 2) (AffineEq V)}
    {hU_star : AffineEq.eqFalse ∉ U_star}
    (hV'le : V' ≤ U_star)
    (hreach_star : UPReach st.clauses (.consistent V' (fun h ↦ hU_star (hV'le h)))
      (.consistent U_star hU_star))
    (hfix_star : UPFixpoint st.clauses (.consistent U_star hU_star))
    (hdim_lt : Module.finrank (ZMod 2) U_star < Fintype.card V)
    (htrail : st.trail = []) :
    ∃ st₁ : CDCLState V,
      CDCLRun scheme (.running st) (.running st₁) ∧
      st₁.clauses = st.clauses ∧
      st₁.numLearned = st.numLearned ∧
      ValidTrail st₁.clauses st₁.trail ∧
      trailTotalSubspace st₁.trail = U_star ∧
      (∀ e ∈ st₁.trail, e.reason = none → e.eq ∈ V') ∧
      (∀ R ∈ st₁.clauses, ¬ UnitPropagates (trailTotalSubspace st₁.trail) R) := by
  suffices h : ∀ m (st : CDCLState V),
      ValidTrail st.clauses st.trail →
      trailTotalSubspace st.trail ≤ U_star →
      (∀ e ∈ st.trail, e.reason = none → e.eq ∈ V') →
      Fintype.card V - st.trail.length ≤ m →
      UPFixpoint st.clauses (.consistent U_star hU_star) →
      UPReach st.clauses (.consistent V' (fun h ↦ hU_star (hV'le h)))
        (.consistent U_star hU_star) →
      ∃ st₁ : CDCLState V,
        CDCLRun scheme (.running st) (.running st₁) ∧
        st₁.clauses = st.clauses ∧
        st₁.numLearned = st.numLearned ∧
        ValidTrail st₁.clauses st₁.trail ∧
        trailTotalSubspace st₁.trail = U_star ∧
        (∀ e ∈ st₁.trail, e.reason = none → e.eq ∈ V') ∧
        (∀ R ∈ st₁.clauses, ¬ UnitPropagates (trailTotalSubspace st₁.trail) R) by
    have hval0 : ValidTrail st.clauses st.trail := htrail ▸ .nil
    have hle0 : trailTotalSubspace st.trail ≤ U_star := by
      rw [htrail, trailTotalSubspace_nil]; exact bot_le
    exact h (Fintype.card V - st.trail.length) st hval0 hle0
      (fun e he _ ↦ by rw [htrail] at he; exact (List.not_mem_nil he).elim) le_rfl
      hfix_star hreach_star
  intro m
  induction m with
  | zero =>
    intro st hval hle _ hm _ _
    have hfin := hval.finrank_eq_length
    have hsub_le := Submodule.finrank_mono hle
    omega
  | succ m ih =>
    intro st hval hle hdec hm hfixS hreachS
    rcases cdcl_saturate_up scheme hval with
      ⟨st', hrun', hcl', hnl', hval', _, hsub', _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.eq ∈ V' := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    have hfixS' : UPFixpoint st'.clauses (.consistent U_star hU_star) := hcl' ▸ hfixS
    have hle' : trailTotalSubspace st'.trail ≤ U_star :=
      validTrail_le_fixpoint hval' hfixS' hV'le hdec_st'
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · exfalso
      exact (upFixpoint_iff ..).mp hfixS' .bot
        (.bot hR (UnitPropBot.of_le (le_trans hbot.le hle')))
    · by_cases hV'sub : V' ≤ trailTotalSubspace st'.trail
      · have hfix_st' : UPFixpoint st'.clauses
            (.consistent (trailTotalSubspace st'.trail) hval'.consistent) := by
          rw [upFixpoint_iff]
          intro s' hstep
          cases hstep with
          | bot hR hb => exact hno_prop _ hR ((unitPropagates_iff ..).mpr (Or.inl hb))
          | eq hR heq => exact hno_prop _ hR ((unitPropagates_iff ..).mpr (Or.inr ⟨_, heq⟩))
        have hreach_from_V' : UPReach st'.clauses
            (.consistent V' (fun h ↦ hU_star (hV'le h)))
            (.consistent U_star hU_star) := hcl' ▸ hreachS
        rcases hreach_from_V'.exists_upReachEq with ⟨k, hk⟩
        have heq_star : trailTotalSubspace st'.trail = U_star := by
          rcases hk.mono_subspace (hU₂ := hval'.consistent) hV'sub with
            ⟨_, _, hbot_st'⟩ | ⟨W', hW', _, _, hUleW', hreachW'⟩
          · exact nomatch upReach_eq_of_fixpoint hbot_st'.toUPReach hfix_st'
          · have hW'eq := upReach_eq_of_fixpoint hreachW'.toUPReach hfix_st'
            have hW'sub : W' = trailTotalSubspace st'.trail := by
              injection hW'eq with h1; exact h1.symm
            exact le_antisymm hle' (hW'sub ▸ hUleW')
        exact ⟨st', hrun', hcl', hnl', hval', heq_star, hdec_st', hno_prop⟩
      · obtain ⟨v, hvV', hvnot⟩ : ∃ v ∈ V', v ∉ trailTotalSubspace st'.trail := by
          by_contra hall; push Not at hall; exact hV'sub hall
        have hv1not : v + AffineEq.eqFalse ∉ trailTotalSubspace st'.trail := by
          intro hm1
          have h1 := hle' hm1
          have h2 := hV'le hvV'
          have hsum := U_star.add_mem h2 h1
          exact hU_star ((AffineEq.add_add_cancel_left v AffineEq.eqFalse) ▸ hsum)
        have hlen_lt : st'.trail.length < Fintype.card V := by
          have h1 := hval'.finrank_eq_length
          have h2 := Submodule.finrank_mono hle'
          omega
        let st₂ : CDCLState V :=
          { clauses := st'.clauses
            trail := st'.trail ++ [⟨v, none⟩]
            numLearned := st'.numLearned
            numEqProps := st'.numEqProps
            numBotProps := st'.numBotProps }
        have hstep_dec : CDCLStep scheme (.running st') (.running st₂) :=
          .decide hno_prop hlen_lt hvnot hv1not
        have hval₂ : ValidTrail st₂.clauses st₂.trail := ValidTrail.decision hval' hvnot hv1not
        have hle₂ : trailTotalSubspace st₂.trail ≤ U_star := by
          change trailTotalSubspace (st'.trail ++ [⟨v, none⟩]) ≤ U_star
          rw [trailTotalSubspace_append_singleton]
          exact sup_le hle' ((Submodule.span_singleton_le_iff_mem _ _).mpr (hV'le hvV'))
        have hdec₂ : ∀ e ∈ st₂.trail, e.reason = none → e.eq ∈ V' := by
          intro e he hr
          rcases List.mem_append.mp he with hleft | hright
          · exact hdec_st' e hleft hr
          · rcases List.mem_singleton.mp hright with rfl
            exact hvV'
        have hlen_gt : st.trail.length < st₂.trail.length := by
          have hsub_dim : st.trail.length ≤ st'.trail.length := by
            rw [← hval.finrank_eq_length, ← hval'.finrank_eq_length]
            exact Submodule.finrank_mono hsub'
          simp only [st₂, List.length_append, List.length_singleton]
          omega
        rcases ih st₂ hval₂ hle₂ hdec₂ (by omega) hfixS' (hcl' ▸ hreachS) with
          ⟨st₁, hrun₁, hcl₁, hnl₁, hval₁, heq₁, hdec₁, hno₁⟩
        exact ⟨st₁, hrun'.trans (.head hstep_dec hrun₁), hcl₁.trans hcl', hnl₁.trans hnl',
          hval₁, heq₁, hdec₁, hno₁⟩

/-- Helper: resolving a conflict cascade from a running state `st` (whose decisions all lie in `V'`)
by repeatedly saturating UP and backjumping on conflicts; since each backjump strictly decreases
`maxLevel`, at most `maxLevel st.trail` new clauses are learned before reaching `.unsat` or a UP
fixed point (with all decisions still in `V'`). -/
private theorem cdcl_drain_cascade
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V)
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {V' : Submodule (ZMod 2) (AffineEq V)} :
    ∀ (d : ℕ) (st : CDCLState V),
      ValidTrail st.clauses st.trail →
      maxLevel st.trail ≤ d →
      (∀ e ∈ st.trail, e.reason = none → e.eq ∈ V') →
      ∃ o : CDCLOutcome V,
        CDCLRun (OracleScheme learn) (.running st) o ∧
        match o with
        | .unsat nL _ _ => nL ≤ st.numLearned + d
        | .running st' =>
          st.clauses ⊆ st'.clauses ∧
          ValidTrail st'.clauses st'.trail ∧
          (∀ e ∈ st'.trail, e.reason = none → e.eq ∈ V') ∧
          (∀ R ∈ st'.clauses, ¬ UnitPropagates (trailTotalSubspace st'.trail) R) ∧
          st'.numLearned ≤ st.numLearned + d
        | .sat _ => False := by
  intro d
  induction d with
  | zero =>
    intro st hval hd hdec
    rcases cdcl_saturate_up (OracleScheme learn) hval with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.eq ∈ V' := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · let ct : ConflictTrail st'.clauses := ⟨st'.trail, hval', R, hR, hbot⟩
      have hnodec : maxLevel ct.trail = 0 := by
        change maxLevel st'.trail = 0; omega
      have hstep := CDCLStep.returnUnsat (scheme := OracleScheme learn) ct rfl hnodec
      exact ⟨.unsat st'.numLearned st'.numEqProps (st'.numBotProps + 1),
        hrun'.trans (.single hstep), by omega⟩
    · exact ⟨.running st', hrun', hcl' ▸ subset_rfl, hval', hdec_st', hno_prop, by omega⟩
  | succ d ih =>
    intro st hval hd hdec
    rcases cdcl_saturate_up (OracleScheme learn) hval with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, hdec', hdone⟩
    have hdec_st' : ∀ e ∈ st'.trail, e.reason = none → e.eq ∈ V' := by
      intro e he hr
      rcases hdec' e he hr with ⟨e₀, he₀, hr₀, heq₀⟩
      exact heq₀ ▸ hdec e₀ he₀ hr₀
    rcases hdone with ⟨R, hR, hbot⟩ | hno_prop
    · let ct : ConflictTrail st'.clauses := ⟨st'.trail, hval', R, hR, hbot⟩
      by_cases hpos : 0 < maxLevel ct.trail
      · let C := learn ct hpos
        have hAss := hlearn ct hpos
        rcases ((isAssertingClause_iff ..).mp hAss).2 with ⟨k, hk_lt, hk_ass⟩
        let st₂ : CDCLState V :=
          { clauses := insert C st'.clauses
            trail := levelPrefix st'.trail k
            numLearned := st'.numLearned + 1
            numEqProps := st'.numEqProps
            numBotProps := st'.numBotProps + 1 }
        have hstep : CDCLStep (OracleScheme learn) (.running st') (.running st₂) :=
          .learnBackjump ct rfl hpos rfl hk_ass hk_lt
        have hval₂ : ValidTrail st₂.clauses st₂.trail :=
          (hval'.levelPrefix k).mono_clauses (Set.subset_insert _ _)
        have hmax₂ : maxLevel st₂.trail ≤ d := by
          change maxLevel (levelPrefix st'.trail k) ≤ d
          rw [maxLevel_levelPrefix]
          have : k < maxLevel st'.trail := hk_lt
          omega
        have hdec₂ : ∀ e ∈ st₂.trail, e.reason = none → e.eq ∈ V' := by
          intro e he hr
          have hmem : e ∈ st'.trail := by
            change e ∈ levelPrefix st'.trail k at he
            rw [levelPrefix_eq_take] at he
            exact List.mem_of_mem_take he
          exact hdec_st' e hmem hr
        rcases ih st₂ hval₂ hmax₂ hdec₂ with ⟨o, hrun₂, ho⟩
        refine ⟨o, hrun'.trans (.head hstep hrun₂), ?_⟩
        cases o with
        | unsat nL nE nB =>
          dsimp only [st₂] at ho; omega
        | running st_end =>
          rcases ho with ⟨hsub₂, hval_e, hdec_e, hno_e, hnl_e⟩
          refine ⟨subset_trans (hcl' ▸ Set.subset_insert C st'.clauses) hsub₂,
            hval_e, hdec_e, hno_e, ?_⟩
          dsimp only [st₂] at hnl_e; omega
        | sat _ => exact ho
      · have hnodec : maxLevel ct.trail = 0 := by omega
        have hstep := CDCLStep.returnUnsat (scheme := OracleScheme learn) ct rfl hnodec
        exact ⟨.unsat st'.numLearned st'.numEqProps (st'.numBotProps + 1),
          hrun'.trans (.single hstep), by omega⟩
    · exact ⟨.running st', hrun', hcl' ▸ subset_rfl, hval', hdec_st', hno_prop, by omega⟩

/-- One outer iteration of the absorption loop: assuming
`¬ IsAbsorbed Δ V' f` and `IsAssertingLike Δ V₀ V' f`, runs `CDCL(⊕)` from `trail = []`, learns
`≤ |V|` clauses, and either reaches `.unsat`, absorbs `(V', f)`, or returns to `trail = []` with
strictly larger UP fixed-point dimension of `V'`. -/
private theorem absorb_one_iteration
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V)
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {st : CDCLState V} {V₀ V' U_star : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    {hU_star : AffineEq.eqFalse ∉ U_star}
    (htrail : st.trail = [])
    (hass : IsAssertingLike st.clauses V₀ V' f)
    (hV'le : V' ≤ U_star)
    (hreach_star : UPReach st.clauses
      (.consistent V' (fun h ↦ hU_star (hV'le h))) (.consistent U_star hU_star))
    (hfix_star : UPFixpoint st.clauses (.consistent U_star hU_star)) :
    ∃ o : CDCLOutcome V,
      CDCLRun (OracleScheme learn) (.running st) o ∧
      match o with
      | .unsat nL _ _ => nL ≤ st.numLearned + Fintype.card V
      | .running st' =>
        st.clauses ⊆ st'.clauses ∧
        st'.numLearned ≤ st.numLearned + Fintype.card V ∧
        ((IsAbsorbed st'.clauses V' f ∧ (st'.trail = [] ∨ XNF.Satisfiable st.clauses)) ∨
          (st'.trail = [] ∧ ∃ (U' : Submodule (ZMod 2) (AffineEq V)) (hU' : AffineEq.eqFalse ∉ U'),
            ∃ hV'leU' : V' ≤ U',
              UPReach st'.clauses (.consistent V' (fun h ↦ hU' (hV'leU' h)))
                (.consistent U' hU') ∧
              UPFixpoint st'.clauses (.consistent U' hU') ∧
              Module.finrank (ZMod 2) U_star + 1 ≤ Module.finrank (ZMod 2) U'))
      | .sat _ => False := by
  rcases (isAssertingLike_iff ..).mp hass with ⟨hclV₀, hdecV₀, hnot_abs⟩
  have hV'cons : AffineEq.eqFalse ∉ V' := fun h ↦ hU_star (hV'le h)
  have hf1notU : f + AffineEq.eqFalse ∉ U_star := fun hf1 ↦
    hnot_abs ((isAbsorbed_iff ..).mpr fun _ ↦ Or.inr ⟨U_star, hU_star, hreach_star, hf1⟩)
  have hfnotU : f ∉ U_star := by
    intro hfU
    have hV₀le : V₀ ≤ U_star := by
      rw [(isDecomposition_iff ..).mp hdecV₀]
      exact sup_le hV'le ((Submodule.span_singleton_le_iff_mem _ _).mpr hfU)
    rcases (conflictLike_iff_exists_conflictLikeN ..).mp hclV₀ with ⟨_, hclN⟩
    rcases (conflictLikeN_iff ..).mp hclN with ⟨_, hreachV₀⟩
    rcases hreachV₀.mono_subspace (hU₂ := hU_star) hV₀le with ⟨_, _, hbotU⟩
    exact nomatch upReach_eq_of_fixpoint hbotU.toUPReach hfix_star
  have hU_f_cons : AffineEq.eqFalse ∉ U_star ⊔ Submodule.span (ZMod 2) {f} :=
    (consistent_sup_singleton_iff hU_star f).mpr hf1notU
  have hdim_lt : Module.finrank (ZMod 2) U_star < Fintype.card V := by
    have h1 := finrank_le_card_of_consistent hU_f_cons
    rw [finrank_sup_singleton_eq_add_one hfnotU] at h1
    omega
  -- Step 1: decide basis of `V'` with interleaved UP to reach `st₁` with `span = U_*`.
  rcases cdcl_decide_basis_to_fixpoint (OracleScheme learn) hV'le hreach_star hfix_star
      hdim_lt htrail with
    ⟨st₁, hrun₁, hcl₁, hnl₁, hval₁, hsp₁, hdec₁, hno₁⟩
  -- Step 2: decide `f` to reach `st₂`.
  have hlen₁_lt : st₁.trail.length < Fintype.card V := by
    rw [← hval₁.finrank_eq_length, hsp₁]; exact hdim_lt
  let st₂ : CDCLState V :=
    { clauses := st₁.clauses
      trail := st₁.trail ++ [⟨f, none⟩]
      numLearned := st₁.numLearned
      numEqProps := st₁.numEqProps
      numBotProps := st₁.numBotProps }
  have hstep_f : CDCLStep (OracleScheme learn) (.running st₁) (.running st₂) :=
    .decide hno₁ hlen₁_lt (hsp₁ ▸ hfnotU) (hsp₁ ▸ hf1notU)
  have hval₂ : ValidTrail st₂.clauses st₂.trail :=
    ValidTrail.decision hval₁ (hsp₁ ▸ hfnotU) (hsp₁ ▸ hf1notU)
  -- Step 3: saturate UP from `st₂`; must hit a contradiction because `V₀ ≤ span st₂.trail`.
  rcases cdcl_saturate_up (OracleScheme learn) hval₂ with
    ⟨st₃, hrun₃, hcl₃, hnl₃, hval₃, hmax₃, hsub₃, ⟨tail₃, htail₃⟩, _, hdone₃⟩
  have hUstar_le_st₃ : U_star ≤ trailTotalSubspace st₃.trail := by
    have h1 : U_star ≤ trailTotalSubspace st₂.trail := by
      change U_star ≤ trailTotalSubspace (st₁.trail ++ [⟨f, none⟩])
      rw [trailTotalSubspace_append_singleton, hsp₁]; exact le_sup_left
    exact le_trans h1 hsub₃
  have hV₀_le_st₃ : V₀ ≤ trailTotalSubspace st₃.trail := by
    have hV₀_le_st₂ : V₀ ≤ trailTotalSubspace st₂.trail := by
      rw [(isDecomposition_iff ..).mp hdecV₀]
      change V' ⊔ Submodule.span (ZMod 2) {f} ≤ trailTotalSubspace (st₁.trail ++ [⟨f, none⟩])
      rw [trailTotalSubspace_append_singleton, hsp₁]
      exact sup_le_sup_right hV'le _
    exact le_trans hV₀_le_st₂ hsub₃
  have hbot₃ : ∃ R ∈ st₃.clauses, UnitPropBot (trailTotalSubspace st₃.trail) R := by
    rcases hdone₃ with hb | hno₃
    · exact hb
    · exfalso
      have hfix₃ : UPFixpoint st₃.clauses
          (.consistent (trailTotalSubspace st₃.trail) hval₃.consistent) := by
        rw [upFixpoint_iff]
        intro s' hstep
        cases hstep with
        | bot hR hb => exact hno₃ _ hR ((unitPropagates_iff ..).mpr (Or.inl hb))
        | eq hR heq => exact hno₃ _ hR ((unitPropagates_iff ..).mpr (Or.inr ⟨_, heq⟩))
      have hcl₃' : ConflictLike st₃.clauses V₀ := (hcl₃.trans hcl₁) ▸ hclV₀
      rcases (conflictLike_iff_exists_conflictLikeN ..).mp hcl₃' with ⟨_, hclN⟩
      rcases (conflictLikeN_iff ..).mp hclN with ⟨_, hreachV₀⟩
      rcases hreachV₀.mono_subspace (hU₂ := hval₃.consistent) hV₀_le_st₃ with ⟨_, _, hbot_st₃⟩
      exact nomatch upReach_eq_of_fixpoint hbot_st₃.toUPReach hfix₃
  rcases hbot₃ with ⟨R_bot, hR_bot, hbot_prop⟩
  let ct : ConflictTrail st₃.clauses := ⟨st₃.trail, hval₃, R_bot, hR_bot, hbot_prop⟩
  have hmax₂_eq : maxLevel st₂.trail = maxLevel st₁.trail + 1 := by
    change maxLevel (st₁.trail ++ [⟨f, none⟩]) = maxLevel st₁.trail + 1
    rw [maxLevel_append_singleton]; simp
  have hmax_ct : maxLevel ct.trail = maxLevel st₁.trail + 1 := hmax₃.trans hmax₂_eq
  have hpos_ct : 0 < maxLevel ct.trail := by omega
  have hmax₁_le : maxLevel st₁.trail ≤ st₁.trail.length := maxLevel_le_length st₁.trail
  -- Step 4: learn first asserting clause `C₁` and backjump to `k₁ ≤ maxLevel st₁.trail`.
  let C₁ := learn ct hpos_ct
  have hAss₁ := hlearn ct hpos_ct
  rcases ((isAssertingClause_iff ..).mp hAss₁).2 with ⟨k₁, hk₁_lt, hk₁_ass⟩
  have hk₁_le : k₁ ≤ maxLevel st₁.trail := by omega
  have hpref_k₁ : levelPrefix st₃.trail k₁ = levelPrefix st₁.trail k₁ := by
    rw [htail₃, levelPrefix_append_of_lt_maxLevel st₂.trail tail₃ (by omega)]
    change levelPrefix (st₁.trail ++ [⟨f, none⟩]) k₁ = levelPrefix st₁.trail k₁
    rw [levelPrefix_append_singleton, maxLevel_append_singleton]
    have hnot : ¬ (maxLevel st₁.trail + (if (⟨f, none⟩ : TrailEntry V).reason.isNone then 1 else 0)
        ≤ k₁) := by simp; omega
    simp only [hnot, ↓reduceIte]
  have hL_le_Ustar : levelSubspace st₃.trail k₁ ≤ U_star := by
    rw [levelSubspace_eq, hpref_k₁, levelPrefix_eq_take, trailSubspace_take_eq, ← hsp₁]
    exact trailSubspace_le_total st₁.trail _
  let st₄ : CDCLState V :=
    { clauses := insert C₁ st₃.clauses
      trail := levelPrefix st₃.trail k₁
      numLearned := st₃.numLearned + 1
      numEqProps := st₃.numEqProps
      numBotProps := st₃.numBotProps + 1 }
  have hstep_learn : CDCLStep (OracleScheme learn) (.running st₃) (.running st₄) :=
    .learnBackjump ct rfl hpos_ct rfl hk₁_ass hk₁_lt
  have hval₄ : ValidTrail st₄.clauses st₄.trail :=
    (hval₃.levelPrefix k₁).mono_clauses (Set.subset_insert _ _)
  have hmax₄ : maxLevel st₄.trail ≤ maxLevel st₁.trail := by
    change maxLevel (levelPrefix st₃.trail k₁) ≤ maxLevel st₁.trail
    rw [maxLevel_levelPrefix]; omega
  have hdec₄ : ∀ e ∈ st₄.trail, e.reason = none → e.eq ∈ V' := by
    intro e he hr
    have hm : e ∈ st₁.trail := by
      change e ∈ levelPrefix st₃.trail k₁ at he
      rw [hpref_k₁, levelPrefix_eq_take] at he
      exact List.mem_of_mem_take he
    exact hdec₁ e hm hr
  have hrun_to_4 : CDCLRun (OracleScheme learn) (.running st) (.running st₄) :=
    ((hrun₁.trans (.head hstep_f hrun₃)).trans (.single hstep_learn))
  -- Step 5: drain conflict cascade from `st₄`.
  rcases cdcl_drain_cascade learn hlearn (maxLevel st₁.trail) st₄ hval₄ hmax₄ hdec₄ with
    ⟨o, hrun₅, ho⟩
  have hnl_bound : st₄.numLearned + maxLevel st₁.trail ≤ st.numLearned + Fintype.card V := by
    have : st₄.numLearned = st.numLearned + 1 := by
      change st₃.numLearned + 1 = st.numLearned + 1
      rw [hnl₃, hnl₁]
    omega
  cases o with
  | unsat nL nE nB =>
    exact ⟨.unsat nL nE nB, hrun_to_4.trans hrun₅, by omega⟩
  | sat _ => exact ho.elim
  | running st_end =>
    rcases ho with ⟨hsub₄, hval_e, hdec_e, hno_e, hnl_e⟩
    have hcl_sub : st.clauses ⊆ st_end.clauses := by
      intro D hD
      apply hsub₄
      exact Set.mem_insert_of_mem _ ((hcl₃.trans hcl₁) ▸ hD)
    have hC₁_end : C₁ ∈ st_end.clauses := hsub₄ (Set.mem_insert _ _)
    -- Analyze the UP fixed point of `st_end.clauses` starting from `V'`.
    rcases up_terminates st_end.clauses (.consistent V' hV'cons) with
      ⟨s_new, hreach_new, hfix_new⟩
    cases s_new with
    | bot =>
      have habs_e : IsAbsorbed st_end.clauses V' f :=
        (isAbsorbed_iff ..).mpr fun _ ↦ Or.inl hreach_new
      by_cases hlen_e : st_end.trail.length < Fintype.card V
      · let st_r : CDCLState V :=
          { clauses := st_end.clauses
            trail := []
            numLearned := st_end.numLearned
            numEqProps := st_end.numEqProps
            numBotProps := st_end.numBotProps }
        have hstep_r : CDCLStep (OracleScheme learn) (.running st_end) (.running st_r) :=
          .restart hno_e hlen_e
        exact ⟨.running st_r, (hrun_to_4.trans hrun₅).trans (.single hstep_r),
          hcl_sub, by dsimp only [st_r]; omega, Or.inl ⟨habs_e, Or.inl rfl⟩⟩
      · have hlen_eq : st_end.trail.length = Fintype.card V := by
          have := hval_e.length_le_card; omega
        have hsat_e : XNF.Satisfiable st_end.clauses :=
          satisfiable_of_full_validTrail hval_e hlen_eq hno_e
        have hsat_st : XNF.Satisfiable st.clauses := by
          rcases (XNF.satisfiable_iff _).mp hsat_e with ⟨x, hx⟩
          exact (XNF.satisfiable_iff _).mpr ⟨x, (XNF.satisfies_iff x _).mpr
            fun D hD ↦ (XNF.satisfies_iff x _).mp hx D (hcl_sub hD)⟩
        exact ⟨.running st_end, hrun_to_4.trans hrun₅,
          hcl_sub, by omega, Or.inl ⟨habs_e, Or.inr hsat_st⟩⟩
    | consistent U' hU' =>
      -- Show `U_* ≤ U'` via confluence of UP from `V'`.
      have hreach_Ustar_end : UPReach st_end.clauses (.consistent V' hV'cons)
          (.consistent U_star hU_star) := hreach_star.mono_clauses hcl_sub
      rcases upReach_confluent hreach_Ustar_end hreach_new with ⟨t, ht₁, ht₂⟩
      have ht_eq : t = .consistent U' hU' := (upReach_eq_of_fixpoint ht₂ hfix_new).symm
      subst ht_eq
      have hUstar_le_U' : U_star ≤ U' := upReach_consistent_le ht₁
      have hV'le_U' : V' ≤ U' := le_trans hV'le hUstar_le_U'
      -- Show `C₁` forces `finrank U_* + 1 ≤ finrank U'`.
      have hdim_inc : Module.finrank (ZMod 2) U_star + 1 ≤ Module.finrank (ZMod 2) U' := by
        have hprop_C₁ : UnitPropagates (levelSubspace st₃.trail k₁) C₁ :=
          ((isAssertingLevel_iff ..).mp hk₁_ass).1
        rcases (unitPropagates_iff ..).mp hprop_C₁ with hbotC₁ | ⟨e, hupe⟩
        · exfalso
          have hbotU' : UnitPropBot U' C₁ :=
            UnitPropBot.of_le (le_trans hbotC₁.le (le_trans hL_le_Ustar hUstar_le_U'))
          exact (upFixpoint_iff ..).mp hfix_new .bot (.bot hC₁_end hbotU')
        · have he_in_U' : e ∈ U' :=
            mem_fixpoint_of_unitPropEq hfix_new hC₁_end (le_trans hL_le_Ustar hUstar_le_U') hupe
          have he_not_Ustar : e ∉ U_star := by
            intro heU
            obtain ⟨h, hhC₁, hhnotL⟩ : ∃ h ∈ C₁.linneg, h ∉ levelSubspace st₃.trail k₁ := by
              by_contra hall; push Not at hall; exact hupe.not_le hall
            have hh_in_sup := hupe.le_sup hhC₁
            rw [mem_sup_span_singleton_iff] at hh_in_sup
            rcases hh_in_sup with hhL | hhadd
            · exact hhnotL hhL
            · have hh1_Ustar : h + AffineEq.eqFalse ∈ U_star := by
                have hsum := U_star.add_mem (hL_le_Ustar hhadd) heU
                have heq : h + (e + AffineEq.eqFalse) + e = h + AffineEq.eqFalse := by
                  calc h + (e + AffineEq.eqFalse) + e
                      = h + (e + e) + AffineEq.eqFalse := by abel
                    _ = h + AffineEq.eqFalse := by simp
                exact heq ▸ hsum
              have hh_st₃ : h ∈ trailTotalSubspace st₃.trail :=
                ((isConflictClause_iff ..).mp ((isAssertingClause_iff ..).mp hAss₁).1).1 hhC₁
              have hh1_st₃ : h + AffineEq.eqFalse ∈ trailTotalSubspace st₃.trail :=
                hUstar_le_st₃ hh1_Ustar
              have hbad := (trailTotalSubspace st₃.trail).add_mem hh_st₃ hh1_st₃
              exact hval₃.consistent ((AffineEq.add_add_cancel_left h AffineEq.eqFalse) ▸ hbad)
          have hsup_le : U_star ⊔ Submodule.span (ZMod 2) {e} ≤ U' :=
            sup_le hUstar_le_U' ((Submodule.span_singleton_le_iff_mem _ _).mpr he_in_U')
          calc Module.finrank (ZMod 2) U_star + 1
              = Module.finrank (ZMod 2)
                  ↥(U_star ⊔ Submodule.span (ZMod 2) {e}) :=
                (finrank_sup_singleton_eq_add_one he_not_Ustar).symm
            _ ≤ Module.finrank (ZMod 2) U' := Submodule.finrank_mono hsup_le
      by_cases hlen_e : st_end.trail.length < Fintype.card V
      · let st_r : CDCLState V :=
          { clauses := st_end.clauses
            trail := []
            numLearned := st_end.numLearned
            numEqProps := st_end.numEqProps
            numBotProps := st_end.numBotProps }
        have hstep_r : CDCLStep (OracleScheme learn) (.running st_end) (.running st_r) :=
          .restart hno_e hlen_e
        exact ⟨.running st_r, (hrun_to_4.trans hrun₅).trans (.single hstep_r),
          hcl_sub, by dsimp only [st_r]; omega,
          Or.inr ⟨rfl, U', hU', hV'le_U', hreach_new, hfix_new, hdim_inc⟩⟩
      · have hlen_eq : st_end.trail.length = Fintype.card V := by
          have := hval_e.length_le_card; omega
        have hsat_e : XNF.Satisfiable st_end.clauses :=
          satisfiable_of_full_validTrail hval_e hlen_eq hno_e
        have hsat_st : XNF.Satisfiable st.clauses := by
          rcases (XNF.satisfiable_iff _).mp hsat_e with ⟨x, hx⟩
          exact (XNF.satisfiable_iff _).mpr ⟨x, (XNF.satisfies_iff x _).mpr
            fun D hD ↦ (XNF.satisfies_iff x _).mp hx D (hcl_sub hD)⟩
        -- Full-dimension trail under `V'` forces `finrank U' = |V|`, hence `f + 1 ∈ U'`.
        have htrail_le_U' : trailTotalSubspace st_end.trail ≤ U' :=
          validTrail_le_fixpoint hval_e hfix_new hV'le_U' hdec_e
        have hfin_U' : Module.finrank (ZMod 2) U' = Fintype.card V := by
          have h1 : Fintype.card V ≤ Module.finrank (ZMod 2) U' := by
            rw [← hlen_eq, ← hval_e.finrank_eq_length]
            exact Submodule.finrank_mono htrail_le_U'
          have h2 := finrank_le_card_of_consistent hU'
          omega
        have hf1_U' : f + AffineEq.eqFalse ∈ U' := by
          rcases mem_or_add_eqFalse_mem_of_finrank_eq_card hU' hfin_U' f with hfU' | hf1U'
          · exfalso
            have hV₀_le_U' : V₀ ≤ U' := by
              rw [(isDecomposition_iff ..).mp hdecV₀]
              exact sup_le hV'le_U' ((Submodule.span_singleton_le_iff_mem _ _).mpr hfU')
            have hclV₀_e : ConflictLike st_end.clauses V₀ := hclV₀.mono_clauses hcl_sub
            rcases (conflictLike_iff_exists_conflictLikeN ..).mp hclV₀_e with ⟨_, hclN⟩
            rcases (conflictLikeN_iff ..).mp hclN with ⟨_, hreachV₀⟩
            rcases hreachV₀.mono_subspace (hU₂ := hU') hV₀_le_U' with ⟨_, _, hbotU'⟩
            exact nomatch upReach_eq_of_fixpoint hbotU'.toUPReach hfix_new
          · exact hf1U'
        have habs_e : IsAbsorbed st_end.clauses V' f :=
          (isAbsorbed_iff ..).mpr fun _ ↦ Or.inr ⟨U', hU', hreach_new, hf1_U'⟩
        exact ⟨.running st_end, hrun_to_4.trans hrun₅,
          hcl_sub, by omega, Or.inl ⟨habs_e, Or.inr hsat_st⟩⟩

/-- Given any asserting clause learning
oracle `learn` and any asserting-like decomposition `(V', f)` for `st.clauses` (`st.trail = []`),
there is a sequence of decisions and restarts of `CDCL(⊕)` that learns at most `|V|²` clauses and
either concludes unsatisfiability or absorbs `(V', f)` (returning to `trail = []` whenever
`st.clauses` is unsatisfiable). -/
theorem prop_absorb
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V)
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {st : CDCLState V} {V₀ V' : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    (htrail : st.trail = [])
    (hass : IsAssertingLike st.clauses V₀ V' f) :
    ∃ o : CDCLOutcome V,
      CDCLRun (OracleScheme learn) (.running st) o ∧
      match o with
      | .unsat nL _ _ => nL ≤ st.numLearned + (Fintype.card V) ^ 2
      | .running st' =>
        st.clauses ⊆ st'.clauses ∧
        IsAbsorbed st'.clauses V' f ∧
        (st'.trail = [] ∨ XNF.Satisfiable st.clauses) ∧
        st'.numLearned ≤ st.numLearned + (Fintype.card V) ^ 2
      | .sat _ => False := by
  suffices h : ∀ (m : ℕ) (st : CDCLState V)
      (U_star : Submodule (ZMod 2) (AffineEq V)) (hU_star : AffineEq.eqFalse ∉ U_star)
      (hV'le : V' ≤ U_star),
      st.trail = [] →
      IsAssertingLike st.clauses V₀ V' f →
      UPReach st.clauses (.consistent V' (fun h ↦ hU_star (hV'le h)))
        (.consistent U_star hU_star) →
      UPFixpoint st.clauses (.consistent U_star hU_star) →
      Fintype.card V - Module.finrank (ZMod 2) U_star ≤ m →
      ∃ o : CDCLOutcome V,
        CDCLRun (OracleScheme learn) (.running st) o ∧
        match o with
        | .unsat nL _ _ => nL ≤ st.numLearned + m * Fintype.card V
        | .running st' =>
          st.clauses ⊆ st'.clauses ∧
          IsAbsorbed st'.clauses V' f ∧
          (st'.trail = [] ∨ XNF.Satisfiable st.clauses) ∧
          st'.numLearned ≤ st.numLearned + m * Fintype.card V
        | .sat _ => False by
    have hV'cons : AffineEq.eqFalse ∉ V' := by
      intro hm
      exact ((isAssertingLike_iff ..).mp hass).2.2
        ((isAbsorbed_iff ..).mpr fun h ↦ (h hm).elim)
    rcases up_terminates st.clauses (.consistent V' hV'cons) with ⟨s_star, hreach_s, hfix_s⟩
    cases s_star with
    | bot =>
      exfalso
      exact ((isAssertingLike_iff ..).mp hass).2.2
        ((isAbsorbed_iff ..).mpr fun _ ↦ Or.inl hreach_s)
    | consistent U_star hU_star =>
      have hV'le : V' ≤ U_star := upReach_consistent_le hreach_s
      rcases h (Fintype.card V) st U_star hU_star hV'le htrail hass hreach_s hfix_s (by omega) with
        ⟨o, hrun, ho⟩
      refine ⟨o, hrun, ?_⟩
      cases o with
      | unsat nL nE nB => simpa [sq] using ho
      | running st' => simpa [sq] using ho
      | sat _ => exact ho
  intro m
  induction m with
  | zero =>
    intro st U_star hU_star hV'le _ hass hreach_s hfix_s hm
    exfalso
    rcases (isAssertingLike_iff ..).mp hass with ⟨hclV₀, hdecV₀, hnot_abs⟩
    have hf1notU : f + AffineEq.eqFalse ∉ U_star := fun hf1 ↦
      hnot_abs ((isAbsorbed_iff ..).mpr fun _ ↦ Or.inr ⟨U_star, hU_star, hreach_s, hf1⟩)
    have hfnotU : f ∉ U_star := by
      intro hfU
      have hV₀le : V₀ ≤ U_star := by
        rw [(isDecomposition_iff ..).mp hdecV₀]
        exact sup_le hV'le ((Submodule.span_singleton_le_iff_mem _ _).mpr hfU)
      rcases (conflictLike_iff_exists_conflictLikeN ..).mp hclV₀ with ⟨_, hclN⟩
      rcases (conflictLikeN_iff ..).mp hclN with ⟨_, hreachV₀⟩
      rcases hreachV₀.mono_subspace (hU₂ := hU_star) hV₀le with ⟨_, _, hbotU⟩
      exact nomatch upReach_eq_of_fixpoint hbotU.toUPReach hfix_s
    have h1 := finrank_le_card_of_consistent ((consistent_sup_singleton_iff hU_star f).mpr hf1notU)
    rw [finrank_sup_singleton_eq_add_one hfnotU] at h1
    omega
  | succ m ih =>
    intro st U_star hU_star hV'le htrail hass hreach_s hfix_s hm
    rcases absorb_one_iteration learn hlearn htrail hass hV'le hreach_s hfix_s with
      ⟨o₁, hrun₁, ho₁⟩
    cases o₁ with
    | unsat nL nE nB =>
      refine ⟨.unsat nL nE nB, hrun₁, ?_⟩
      have hle : Fintype.card V ≤ (m + 1) * Fintype.card V :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      omega
    | sat _ => exact ho₁.elim
    | running st₁ =>
      rcases ho₁ with ⟨hsub₁, hnl₁, hcase⟩
      rcases hcase with ⟨habs₁, htr_or_sat⟩ | ⟨htr₁, U', hU', hV'le', hreach', hfix', hdim_inc⟩
      · refine ⟨.running st₁, hrun₁, hsub₁, habs₁, htr_or_sat, ?_⟩
        have hle : Fintype.card V ≤ (m + 1) * Fintype.card V :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        omega
      · by_cases habs₁ : IsAbsorbed st₁.clauses V' f
        · refine ⟨.running st₁, hrun₁, hsub₁, habs₁, Or.inl htr₁, ?_⟩
          have hle : Fintype.card V ≤ (m + 1) * Fintype.card V :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          omega
        · have hass₁ : IsAssertingLike st₁.clauses V₀ V' f := by
            rcases (isAssertingLike_iff ..).mp hass with ⟨hclV₀, hdecV₀, _⟩
            exact (isAssertingLike_iff ..).mpr ⟨hclV₀.mono_clauses hsub₁, hdecV₀, habs₁⟩
          rcases ih st₁ U' hU' hV'le' htr₁ hass₁ hreach' hfix' (by omega) with
            ⟨o₂, hrun₂, ho₂⟩
          refine ⟨o₂, hrun₁.trans hrun₂, ?_⟩
          cases o₂ with
          | unsat nL nE nB =>
            have : st₁.numLearned + m * Fintype.card V ≤
                st.numLearned + (m + 1) * Fintype.card V := by
              rw [Nat.add_mul, one_mul]; omega
            omega
          | running st₂ =>
            rcases ho₂ with ⟨hsub₂, habs₂, htr₂_or_sat, hnl₂⟩
            refine ⟨subset_trans hsub₁ hsub₂, habs₂, ?_, ?_⟩
            · rcases htr₂_or_sat with htr₂ | hsat₁
              · exact Or.inl htr₂
              · right
                rcases (XNF.satisfiable_iff _).mp hsat₁ with ⟨x, hx⟩
                exact (XNF.satisfiable_iff _).mpr ⟨x, (XNF.satisfies_iff x _).mpr
                  fun D hD ↦ (XNF.satisfies_iff x _).mp hx D (hsub₁ hD)⟩
            · rw [Nat.add_mul, one_mul]; omega
          | sat _ => exact ho₂

/-- Helper: a `SubspaceResProof` of `⊥` from `Δ` implies `¬ XNF.Satisfiable Δ`. -/
private theorem not_satisfiable_of_subspaceResProof_bot {Δ : XNF V} {M : ℕ}
    {ls : List (Submodule (ZMod 2) (AffineEq V))}
    (hpf : SubspaceResProof Δ M ls) (hbot : (⊥ : Submodule (ZMod 2) (AffineEq V)) ∈ ls) :
    ¬ XNF.Satisfiable Δ := by
  intro hsat
  rcases (XNF.satisfiable_iff Δ).mp hsat with ⟨x, hx⟩
  rcases hpf.toAddCoBProof with ⟨ls_c, hpf_c, hmap⟩
  rcases hmap ⊥ hbot with ⟨C, hCin, hClin⟩
  have hCx : C.eval x := AddCoBProof.sound hpf_c hx C hCin
  have hCbot : C.Equiv LinearClause.bot := by
    rw [LinearClause.equiv_iff_linneg_eq, LinearClause.bot_linneg]
    exact hClin
  exact LinearClause.bot_eval x (((LinearClause.equiv_iff ..).mp hCbot x).mp hCx)

/-- Given a `Res(⊕)` refutation
(`SubspaceResProof Δ M ls` with `⊥ ∈ ls`) using `M` additions, for *any* asserting clause learning
oracle `learn` there exists a `CDCL(⊕)` execution concluding unsatisfiability while learning at
most `2 * |V|² * M` clauses. -/
theorem thm_full_simulation
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V)
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {Δ : XNF V} {M : ℕ} {ls : List (Submodule (ZMod 2) (AffineEq V))}
    (hpf : SubspaceResProof Δ M ls) (hbot : (⊥ : Submodule (ZMod 2) (AffineEq V)) ∈ ls) :
    ∃ nL nE nB : ℕ,
      CDCLRun (OracleScheme learn) (.running (CDCLState.init Δ)) (.unsat nL nE nB) ∧
      nL ≤ 2 * (Fintype.card V) ^ 2 * M := by
  classical
  have hunsat : ¬ XNF.Satisfiable Δ := not_satisfiable_of_subspaceResProof_bot hpf hbot
  rcases hpf.exists_trace with ⟨ds, hds_len, htr⟩
  let unabsCount (Γ : XNF V) : ℕ :=
    (Finset.univ.filter fun i : Fin ds.length ↦ ¬ IsAbsorbed Γ (ds[i]).1 (ds[i]).2).card
  -- Helper: once `ConflictLike st.clauses ⊥` holds with `st.trail = []`, UP reaches `.unsat` with
  -- zero additional learned clauses.
  have hfinish : ∀ (st : CDCLState V), st.trail = [] → ConflictLike st.clauses ⊥ →
      ∃ nL nE nB : ℕ,
        CDCLRun (OracleScheme learn) (.running st) (.unsat nL nE nB) ∧
        nL = st.numLearned := by
    intro st htrail hcl_bot
    have hval0 : ValidTrail st.clauses st.trail := htrail ▸ .nil
    rcases cdcl_saturate_up (OracleScheme learn) hval0 with
      ⟨st', hrun', hcl', hnl', hval', hmax', _, _, _, hdone'⟩
    have hmax0 : maxLevel st'.trail = 0 := by
      rw [hmax', htrail, maxLevel_nil]
    rcases hdone' with ⟨R, hR, hbotR⟩ | hno'
    · let ct : ConflictTrail st'.clauses := ⟨st'.trail, hval', R, hR, hbotR⟩
      have hstep := CDCLStep.returnUnsat (scheme := OracleScheme learn) ct rfl hmax0
      exact ⟨st'.numLearned, st'.numEqProps, st'.numBotProps + 1,
        hrun'.trans (.single hstep), hnl'⟩
    · exfalso
      have hfix' : UPFixpoint st'.clauses
          (.consistent (trailTotalSubspace st'.trail) hval'.consistent) := by
        rw [upFixpoint_iff]
        intro s' hstep
        cases hstep with
        | bot hR hb => exact hno' _ hR ((unitPropagates_iff ..).mpr (Or.inl hb))
        | eq hR heq => exact hno' _ hR ((unitPropagates_iff ..).mpr (Or.inr ⟨_, heq⟩))
      have hcl'bot : ConflictLike st'.clauses ⊥ := hcl' ▸ hcl_bot
      rcases (conflictLike_iff_exists_conflictLikeN ..).mp hcl'bot with ⟨_, hclN⟩
      rcases (conflictLikeN_iff ..).mp hclN with ⟨_, hreach⟩
      rcases hreach.mono_subspace (hU₂ := hval'.consistent) bot_le with ⟨_, _, hbot_st'⟩
      exact nomatch upReach_eq_of_fixpoint hbot_st'.toUPReach hfix'
  -- Induct on upper bound `k` on `unabsCount st.clauses`.
  have hloop : ∀ (k : ℕ) (st : CDCLState V),
      Δ ⊆ st.clauses →
      st.trail = [] →
      unabsCount st.clauses ≤ k →
      ∃ nL nE nB : ℕ,
        CDCLRun (OracleScheme learn) (.running st) (.unsat nL nE nB) ∧
        nL ≤ st.numLearned + k * (Fintype.card V) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro st hsub htrail hcnt
      have hcl_bot : ConflictLike st.clauses ⊥ := by
        by_contra hno_up
        rcases prop_findassertlike_trace htr hsub hbot hno_up with ⟨V₀, p, _, hp_ds, hass⟩
        rcases List.mem_iff_getElem.mp hp_ds with ⟨idx, hidx, hpeq⟩
        have hmem : (⟨idx, hidx⟩ : Fin ds.length) ∈
            Finset.univ.filter (fun i : Fin ds.length ↦
              ¬ IsAbsorbed st.clauses (ds[i]).1 (ds[i]).2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, hpeq]
          exact ((isAssertingLike_iff ..).mp hass).2.2
        have hpos : 0 < unabsCount st.clauses := Finset.card_pos.mpr ⟨⟨idx, hidx⟩, hmem⟩
        omega
      rcases hfinish st htrail hcl_bot with ⟨nL, nE, nB, hrun, hnl⟩
      exact ⟨nL, nE, nB, hrun, by omega⟩
    | succ k ih =>
      intro st hsub htrail hcnt
      by_cases hcl_bot : ConflictLike st.clauses ⊥
      · rcases hfinish st htrail hcl_bot with ⟨nL, nE, nB, hrun, hnl⟩
        exact ⟨nL, nE, nB, hrun, by omega⟩
      · rcases prop_findassertlike_trace htr hsub hbot hcl_bot with ⟨V₀, p, _, hp_ds, hass⟩
        rcases prop_absorb learn hlearn htrail hass with ⟨o, hrun₁, ho₁⟩
        cases o with
        | unsat nL nE nB =>
          refine ⟨nL, nE, nB, hrun₁, ?_⟩
          have hle : (Fintype.card V) ^ 2 ≤ (k + 1) * (Fintype.card V) ^ 2 :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          omega
        | sat _ => exact ho₁.elim
        | running st₁ =>
          rcases ho₁ with ⟨hsub₁, habs₁, htr_or_sat, hnl₁⟩
          have htr₁ : st₁.trail = [] := by
            rcases htr_or_sat with h | hsat_st
            · exact h
            · exfalso
              apply hunsat
              rcases (XNF.satisfiable_iff _).mp hsat_st with ⟨x, hx⟩
              exact (XNF.satisfiable_iff _).mpr ⟨x, (XNF.satisfies_iff x _).mpr
                fun D hD ↦ (XNF.satisfies_iff x _).mp hx D (hsub hD)⟩
          -- `unabsCount st₁.clauses < unabsCount st.clauses` because `p ∈ ds` became absorbed.
          have hcnt_lt : unabsCount st₁.clauses < unabsCount st.clauses := by
            rcases List.mem_iff_getElem.mp hp_ds with ⟨idx, hidx, hpeq⟩
            let S₁ := Finset.univ.filter
              (fun i : Fin ds.length ↦ ¬ IsAbsorbed st.clauses (ds[i]).1 (ds[i]).2)
            let S₂ := Finset.univ.filter
              (fun i : Fin ds.length ↦ ¬ IsAbsorbed st₁.clauses (ds[i]).1 (ds[i]).2)
            have hSsub : S₂ ⊆ S₁ := by
              intro i hi
              simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact fun h ↦ hi (h.mono_clauses hsub₁)
            have hi_in : (⟨idx, hidx⟩ : Fin ds.length) ∈ S₁ := by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, hpeq]
              exact ((isAssertingLike_iff ..).mp hass).2.2
            have hi_not : (⟨idx, hidx⟩ : Fin ds.length) ∉ S₂ := by
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
                Fin.getElem_fin, hpeq]
              exact habs₁
            exact Finset.card_lt_card ⟨hSsub, fun h ↦ hi_not (h hi_in)⟩
          rcases ih st₁ (subset_trans hsub hsub₁) htr₁ (by omega) with ⟨nL, nE, nB, hrun₂, hnl₂⟩
          refine ⟨nL, nE, nB, hrun₁.trans hrun₂, ?_⟩
          rw [Nat.add_mul, one_mul]
          omega
  have hinit_cnt : unabsCount (CDCLState.init Δ).clauses ≤ 2 * M := by
    calc unabsCount (CDCLState.init Δ).clauses
        ≤ (Finset.univ : Finset (Fin ds.length)).card := Finset.card_filter_le _ _
      _ = ds.length := by simp
      _ = 2 * M := hds_len
  rcases hloop (2 * M) (CDCLState.init Δ) subset_rfl rfl hinit_cnt with ⟨nL, nE, nB, hrun, hnl⟩
  refine ⟨nL, nE, nB, hrun, ?_⟩
  simp only [CDCLState.init_numLearned, zero_add] at hnl
  calc nL ≤ 2 * M * (Fintype.card V) ^ 2 := hnl
    _ = 2 * (Fintype.card V) ^ 2 * M := by
        rw [Nat.mul_assoc, Nat.mul_comm M ((Fintype.card V) ^ 2), ← Nat.mul_assoc]

/-- **Polynomial simulation from an explicit `AddCoBProof`**: Given an `M`-addition
`AddCoBProof Δ M ls` deriving `LinearClause.bot`, for any asserting clause learning oracle `learn`,
`CDCL(⊕)` concludes unsatisfiability while learning at most `2 * |V|² * M` clauses. -/
theorem thm_full_simulation_addCoB
    (learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V)
    (hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec))
    {Δ : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (hpf : AddCoBProof Δ M ls) (hbot : LinearClause.bot ∈ ls) :
    ∃ nL nE nB : ℕ,
      CDCLRun (OracleScheme learn) (.running (CDCLState.init Δ)) (.unsat nL nE nB) ∧
      nL ≤ 2 * (Fintype.card V) ^ 2 * M := by
  rcases hpf.toSubspaceResProof with ⟨sls, hspf, hmap⟩
  have hbot' : (⊥ : Submodule (ZMod 2) (AffineEq V)) ∈ sls := by
    rw [← LinearClause.bot_linneg]
    exact hmap LinearClause.bot hbot
  exact thm_full_simulation learn hlearn hspf hbot'

/-- **Polynomial simulation for `AnyAssertingScheme`**: every `M`-addition `Res(⊕)` refutation
can be simulated by `CDCL(⊕)` under `AnyAssertingScheme` (or `AlgAssertScheme`) learning at most
`2 * |V|² * M` clauses. -/
theorem thm_full_simulation_anyAsserting
    {Δ : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (hpf : AddCoBProof Δ M ls) (hbot : LinearClause.bot ∈ ls) :
    ∃ nL nE nB : ℕ,
      CDCLRun (AnyAssertingScheme (V := V)) (.running (CDCLState.init Δ)) (.unsat nL nE nB) ∧
      nL ≤ 2 * (Fintype.card V) ^ 2 * M := by
  let _ := Classical.decEq V
  let learn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ'), 0 < maxLevel ct.trail → LinearClause V :=
    fun ct hdec ↦ algAssert ct hdec
  have hlearn : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail),
      IsAssertingClause ct (learn ct hdec) := fun ct hdec ↦ prop_assert_correct ct hdec
  rcases thm_full_simulation_addCoB learn hlearn hpf hbot with ⟨nL, nE, nB, hrun, hnl⟩
  exact ⟨nL, nE, nB, hrun.oracle_to_anyAsserting hlearn, hnl⟩

end CslibFrontier.Logics.Propositional.ResParity
