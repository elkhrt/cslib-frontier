module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.Trail

import Mathlib.Tactic.Abel

/-!
# Parity CDCL Clause Learning and Transition System

Backwards-sweep asserting clause learning for parity CDCL trails, correctness proof that the
procedure computes an asserting clause, the parity CDCL transition system with general learning
schemes, and soundness.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.algAssert`: backwards-sweep asserting clause
  learning procedure.
* `CslibFrontier.Logics.Propositional.ResParity.CDCLState`,
  `CslibFrontier.Logics.Propositional.ResParity.CDCLOutcome`,
  `CslibFrontier.Logics.Propositional.ResParity.LearningScheme`,
  `CslibFrontier.Logics.Propositional.ResParity.AnyAssertingScheme`,
  `CslibFrontier.Logics.Propositional.ResParity.AlgAssertScheme`,
  `CslibFrontier.Logics.Propositional.ResParity.RevertedAssertingScheme`,
  `CslibFrontier.Logics.Propositional.ResParity.CDCLStep`,
  `CslibFrontier.Logics.Propositional.ResParity.CDCLRun`

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.prop_assert_correct`: the backwards-sweep
  learning procedure produces an asserting clause.
* `CslibFrontier.Logics.Propositional.ResParity.cdcl_sound`,
  `CslibFrontier.Logics.Propositional.ResParity.cdcl_sound_unsat`,
  `CslibFrontier.Logics.Propositional.ResParity.cdcl_sound_sat`: soundness of parity CDCL.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

section BackwardsSweep

variable {V : Type*} [Fintype V]

/-! ### Backwards Affine Resolution & Asserting Clause Learning -/

/-- One backwards resolution step on trail `ct` at index `i` (where `ct.trail[i]` is a propagated
unit with reason `R_i` and `C` uses `f_i` w.r.t. `trailSubspace ct.trail i`): isolates `f_i` in
both `C` and `R_i` and applies addition, producing `C_new` with `neg(C_new) ≤ trailSubspace T i`,
preserving conflict-like status and deriving `C_new` by 1 addition (+ 2 changes of basis) from `C`
and `R_i`. -/
theorem trail_backwards_resolve_step {Δ : XNF V} (ct : ConflictTrail Δ) {i : ℕ}
    (hi : i < ct.trail.length) {R : LinearClause V} (hreason : (ct.trail[i]).reason = some R)
    {C : LinearClause V}
    (hCle : C.linneg ≤ trailSubspace ct.trail (i + 1))
    (hCnle : ¬ C.linneg ≤ trailSubspace ct.trail i) :
    ∃ (C_iso R_iso C_new : LinearClause V),
      ChangeOfBasisStep C C_iso ∧ ChangeOfBasisStep R R_iso ∧ AdditionStep C_iso R_iso C_new ∧
      C_new.linneg =
        (C.linneg ⊔ R.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓
          trailSubspace ct.trail i ∧
      C_new.linneg ≤ trailSubspace ct.trail i ∧
      SubspaceAddStep C.linneg R.linneg C_new.linneg := by
  let U := trailSubspace ct.trail i
  let fi := (ct.trail[i]).eq
  have hUcons : AffineEq.eqFalse ∉ U := by
    dsimp only [U]
    rw [← trailSubspace_take_eq]
    exact (ct.valid.take i).consistent
  have hspec := ct.valid.getElem_spec hi
  rw [hreason] at hspec
  have hRup : UnitPropEq U R fi := hspec.2
  have hCle' : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {fi} := by
    rwa [← trailSubspace_succ ct.trail hi]
  have hRle : R.linneg ≤ U ⊔ Submodule.span (ZMod 2) {fi + AffineEq.eqFalse} := hRup.le_sup
  have hRnle : ¬ R.linneg ≤ U := hRup.not_le
  obtain ⟨C', f, hCiso, _⟩ := exists_isolation hCle' hCnle
  obtain ⟨R', g, hRiso, _⟩ := exists_isolation hRle hRnle
  have haff := prop_aff_res hUcons hCle' hCnle hRle hRnle hCiso hRiso
  have hCiso' := (LinearClause.isolates_iff ..).mp hCiso
  have hRiso' := (LinearClause.isolates_iff ..).mp hRiso
  have hC_iso_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ f :: C'.eqs}) = C.linneg := by
    rw [hCiso'.1, LinearClause.linneg_eq_span C', ← Submodule.span_union, sup_comm]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨f, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
  have hR_iso_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ g :: R'.eqs}) = R.linneg := by
    rw [hRiso'.1, LinearClause.linneg_eq_span R', ← Submodule.span_union, sup_comm]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨g, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
  have hnew_span : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (f + g) :: (C'.eqs ++ R'.eqs)}) =
      C'.linneg ⊔ R'.linneg ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} := by
    rw [LinearClause.linneg_eq_span C', LinearClause.linneg_eq_span R',
      ← Submodule.span_union, ← Submodule.span_union]
    congr 1; ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.mem_append,
      Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | ha | ha, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | rfl)
      · exact ⟨a, Or.inr (Or.inl ha), rfl⟩
      · exact ⟨a, Or.inr (Or.inr ha), rfl⟩
      · exact ⟨f + g, Or.inl rfl, rfl⟩
  have hnew_le : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (f + g) :: (C'.eqs ++ R'.eqs)}) ≤ U := by
    rw [hnew_span, haff]
    exact inf_le_right
  let C_iso := LinearClause.ofList (f :: C'.eqs) (hC_iso_span ▸ C.linneg_consistent)
  let R_iso := LinearClause.ofList (g :: R'.eqs) (hR_iso_span ▸ R.linneg_consistent)
  let C_new := LinearClause.ofList ((f + g) :: (C'.eqs ++ R'.eqs)) (fun hb ↦ hUcons (hnew_le hb))
  refine ⟨C_iso, R_iso, C_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [changeOfBasisStep_iff, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
    exact hC_iso_span.symm
  · rw [changeOfBasisStep_iff, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
    exact hR_iso_span.symm
  · rw [additionStep_iff]
    exact ⟨f, g, C'.eqs, R'.eqs, by simp [C_iso], by simp [R_iso], by simp [C_new]⟩
  · rw [LinearClause.ofList_linneg, hnew_span, haff]
  · simpa only [C_new, LinearClause.ofList_linneg] using hnew_le
  · rw [subspaceAddStep_iff]
    refine ⟨C'.linneg, R'.linneg, f + AffineEq.eqFalse, g + AffineEq.eqFalse,
      hCiso'.1, hRiso'.1, ?_, C_new.linneg_consistent⟩
    have hfg : (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse =
        f + g + AffineEq.eqFalse := by
      calc (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse
          = f + g + (AffineEq.eqFalse + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
        _ = f + g + AffineEq.eqFalse := by simp
    rw [hfg, LinearClause.ofList_linneg, hnew_span]

/-- General backwards resolution sweep on a conflict trail from index `i` down to `stop`, assuming
every entry in `[stop, i)` is a propagated unit (not a decision), optionally stopping early when a
predicate `stopPred C` holds. Produces a clause `C_out` together with:
1. `C_out.linneg ≤ trailSubspace ct.trail stop` or `stopPred C_out`,
2. an `AddCoBProof` from `ct.tailReasonClauses stop` using `≤ i - stop` additions,
3. a `ConflictLikeN` witness w.r.t. `ct.tailReasonClauses stop` using `≤ i - stop` steps. -/
theorem trail_backwards_sweep {Δ : XNF V} (ct : ConflictTrail Δ) (stop : ℕ)
    (hprop_tail : ∀ j (hj : j < ct.trail.length), stop ≤ j → (ct.trail[j]).reason.isSome)
    (stopPred : LinearClause V → Prop) :
    ∀ (i : ℕ), i ≤ ct.trail.length → ∀ (C : LinearClause V),
      C.linneg ≤ trailSubspace ct.trail i →
      (∃ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
        AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ ∧ C ∈ ls₀) →
      ConflictLike (ct.tailReasonClauses stop) C.linneg →
      ∃ (C_out : LinearClause V) (k_add : ℕ) (ls : List (LinearClause V)),
        C_out ∈ ls ∧
        (stopPred C_out ∨ C_out.linneg ≤ trailSubspace ct.trail stop) ∧
        C_out.linneg ≤ trailSubspace ct.trail i ∧
        ConflictLike (ct.tailReasonClauses stop) C_out.linneg ∧
        ∀ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
          AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ → C ∈ ls₀ →
          ∃ (ls' : List (LinearClause V)),
            AddCoBProof (ct.tailReasonClauses stop) (M₀ + k_add) ls' ∧
            C_out ∈ ls' ∧ k_add ≤ i - stop := by
  classical
  intro i
  induction i with
  | zero =>
    intro _ C hCle hpf0 hcl
    refine ⟨C, 0, [C], List.mem_cons_self .., Or.inr (le_trans hCle (by simp)), hCle, hcl,
      fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
  | succ i ih =>
    intro hi C hCle hpf0 hcl
    by_cases hstop_pred : stopPred C
    · exact ⟨C, 0, [C], List.mem_cons_self .., Or.inl hstop_pred, hCle, hcl,
        fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
    · by_cases hle_stop : i + 1 ≤ stop
      · refine ⟨C, 0, [C], List.mem_cons_self ..,
          Or.inr (le_trans hCle (trailSubspace_mono ct.trail hle_stop)), hCle, hcl,
          fun M₀ ls₀ hpf hCmem ↦ ⟨ls₀, by simpa using hpf, hCmem, Nat.zero_le _⟩⟩
      · have hstop_le_i : stop ≤ i := by omega
        have hi_lt : i < ct.trail.length := by omega
        by_cases hC_in_i : C.linneg ≤ trailSubspace ct.trail i
        · rcases ih (le_of_lt hi_lt) C hC_in_i hpf0 hcl with
            ⟨C_out, k_add, ls, hmem, hterm, hle_i, hcl_out, hbuild⟩
          exact ⟨C_out, k_add, ls, hmem, hterm,
            le_trans hle_i (trailSubspace_mono ct.trail (Nat.le_succ i)), hcl_out,
            fun M₀ ls₀ hpf hCm ↦ by
              rcases hbuild M₀ ls₀ hpf hCm with ⟨ls', hpf', hCm', hk⟩
              exact ⟨ls', hpf', hCm', by omega⟩⟩
        · have hsome := hprop_tail i hi_lt hstop_le_i
          obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hsome
          have hRmem : R ∈ ct.tailReasonClauses stop := by
            rw [ConflictTrail.mem_tailReasonClauses_iff]
            right
            refine ⟨ct.trail[i], ?_, hR⟩
            rw [List.mem_iff_getElem]
            refine ⟨i - stop, by simp; omega, ?_⟩
            simp [Nat.add_sub_of_le hstop_le_i]
          obtain ⟨C_iso, R_iso, C_new, hCcb, hRcb, hadd, _, hnew_le, hsubadd⟩ :=
            trail_backwards_resolve_step ct hi_lt hR hCle hC_in_i
          have hcl_new : ConflictLike (ct.tailReasonClauses stop) C_new.linneg := by
            rcases (conflictLike_iff_exists_conflictLikeN _ _).mp hcl with ⟨k₀, hk₀⟩
            rcases (subspaceAddStep_iff ..).mp hsubadd with ⟨A, B, f, g, hV₁, hV₂, hW, hWcons⟩
            rcases conflictLikeN_of_subspaceAdd hk₀ hRmem hV₁ hV₂ hW hWcons with ⟨k', _, hk'⟩
            exact (conflictLike_iff_exists_conflictLikeN _ _).mpr ⟨k', hk'⟩
          have hpf_new : ∃ (M₁ : ℕ) (ls₁ : List (LinearClause V)),
              AddCoBProof (ct.tailReasonClauses stop) M₁ ls₁ ∧ C_new ∈ ls₁ := by
            rcases hpf0 with ⟨M₀, ls₀, hpf, hCm⟩
            have h1 := AddCoBProof.hyp hpf hRmem
            have h2 := AddCoBProof.cob h1 (List.mem_cons_of_mem _ hCm) hCcb
            have h3 := AddCoBProof.cob h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hRcb
            have h4 := AddCoBProof.add h3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              (List.mem_cons_self ..) hadd
            exact ⟨M₀ + 1, C_new :: R_iso :: C_iso :: R :: ls₀, h4, List.mem_cons_self ..⟩
          rcases ih (le_of_lt hi_lt) C_new hnew_le hpf_new hcl_new with
            ⟨C_out, k_add, ls, hmem, hterm, hle_i, hcl_out, hbuild⟩
          refine ⟨C_out, k_add + 1, ls, hmem, hterm,
            le_trans hle_i (trailSubspace_mono ct.trail (Nat.le_succ i)), hcl_out,
            fun M₀ ls₀ hpf hCm ↦ ?_⟩
          have h1 := AddCoBProof.hyp hpf hRmem
          have h2 := AddCoBProof.cob h1 (List.mem_cons_of_mem _ hCm) hCcb
          have h3 := AddCoBProof.cob h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hRcb
          have h4 := AddCoBProof.add h3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            (List.mem_cons_self ..) hadd
          rcases hbuild (M₀ + 1) (C_new :: R_iso :: C_iso :: R :: ls₀) h4
            (List.mem_cons_self ..) with ⟨ls', hpf', hCm', hk⟩
          have hadd_eq : M₀ + 1 + k_add = M₀ + (k_add + 1) := by omega
          exact ⟨ls', hadd_eq ▸ hpf', hCm', by omega⟩

/-- Concrete noncomputable choice of the
1-UIP–like asserting clause produced by running the backwards sweep on a conflict
trail `ct` containing at least one decision (`0 < maxLevel ct.trail`). -/
theorem prop_assert_correct_exists {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) :
    let d := maxLevel ct.trail - 1
    let stop := (levelPrefix ct.trail d).length + 1
    ∃ (C : LinearClause V) (k_add : ℕ) (ls : List (LinearClause V)),
      IsAssertingClause ct C ∧
      AddCoBProof (ct.tailReasonClauses stop) k_add ls ∧
      C ∈ ls ∧
      k_add ≤ ct.trail.length - stop ∧
      ConflictLike (ct.tailReasonClauses stop) C.linneg := by
  intro d stop
  have hmax : maxLevel ct.trail = d + 1 := by omega
  rcases last_decision_spec hmax with ⟨hk_lt, ⟨hk_lt', hk_none⟩, htail_some⟩
  have hprop_tail : ∀ j (hj : j < ct.trail.length), stop ≤ j → (ct.trail[j]).reason.isSome :=
    fun j hj hge ↦ htail_some j hj (by omega)
  have hbot_mem : ct.botReason ∈ ct.tailReasonClauses stop :=
    (ConflictTrail.mem_tailReasonClauses_iff ..).mpr (Or.inl rfl)
  have hbot_pf : ∃ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
      AddCoBProof (ct.tailReasonClauses stop) M₀ ls₀ ∧ ct.botReason ∈ ls₀ :=
    ⟨0, [ct.botReason], .hyp .nil hbot_mem, List.mem_cons_self ..⟩
  have hbot_cl : ConflictLike (ct.tailReasonClauses stop) ct.botReason.linneg :=
    (conflictLike_iff_exists_conflictLikeN _ _).mpr ⟨0, conflictLikeN_zero_of_mem hbot_mem⟩
  let stopPred : LinearClause V → Prop := fun C ↦ ∃ k < maxLevel ct.trail,
    UnitPropagates (levelSubspace ct.trail k) C
  rcases trail_backwards_sweep ct stop hprop_tail stopPred ct.trail.length le_rfl ct.botReason
      (trailTotalSubspace_eq ct.trail ▸ ct.bot_prop.le) hbot_pf hbot_cl with
    ⟨C_out, k_add, _, _, hterm, hle_total, hcl_tail, hbuild⟩
  rcases hbuild 0 [ct.botReason] (.hyp .nil hbot_mem) (List.mem_cons_self ..) with
    ⟨ls', hpf', hCm', hk_le⟩
  have hprop_d : ∃ k < maxLevel ct.trail, UnitPropagates (levelSubspace ct.trail k) C_out := by
    rcases hterm with hsp | hle_stop
    · exact hsp
    · refine ⟨d, by omega, ?_⟩
      let k := (levelPrefix ct.trail d).length
      have hsub_d : levelSubspace ct.trail d = trailSubspace ct.trail k := by
        rw [levelSubspace_eq, levelPrefix_eq_take, trailSubspace_take_eq]
      rw [hsub_d, unitPropagates_iff]
      by_cases hbot_d : C_out.linneg ≤ trailSubspace ct.trail k
      · exact Or.inl (UnitPropBot.of_le hbot_d)
      · right
        have hspec := ct.valid.getElem_spec hk_lt'
        rw [hk_none] at hspec
        refine ⟨(ct.trail[k]).eq + AffineEq.eqFalse, hbot_d, ?_, hspec.2, by simpa using hspec.1⟩
        have hsucc := trailSubspace_succ ct.trail hk_lt'
        have hle' : C_out.linneg ≤ trailSubspace ct.trail (k + 1) := hle_stop
        have heq_neg : (ct.trail[k]).eq + AffineEq.eqFalse + AffineEq.eqFalse = (ct.trail[k]).eq :=
          by simp
        rw [heq_neg, ← hsucc]
        exact hle'
  rcases hprop_d with ⟨k₀, hk₀_lt, hk₀_prop⟩
  rcases exists_isAssertingLevel_of_propagates ct hk₀_prop with ⟨k_ass, hk_le0, hk_ass⟩
  have hcl_all : ConflictLike ct.reasonClauses C_out.linneg :=
    hcl_tail.mono_clauses (ct.tailReasonClauses_subset stop)
  refine ⟨C_out, k_add, ls',
    (isAssertingClause_iff ..).mpr
      ⟨(isConflictClause_iff ..).mpr ⟨(trailTotalSubspace_eq ct.trail).symm ▸ hle_total, hcl_all⟩,
        k_ass, lt_of_le_of_lt hk_le0 hk₀_lt, hk_ass⟩,
    by simpa using hpf', hCm', hk_le, hcl_tail⟩

/-- Returns the asserting clause computed by
the 1-UIP–like backwards resolution loop on a conflict trail with at least one decision. -/
noncomputable def algAssert {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail) :
    LinearClause V :=
  (prop_assert_correct_exists ct hdec).choose

/-- `algAssert` computes an
asserting clause for `ct`. -/
theorem prop_assert_correct {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail) :
    IsAssertingClause ct (algAssert ct hdec) :=
  (prop_assert_correct_exists ct hdec).choose_spec.choose_spec.choose_spec.1

/-- Moreover, if the previous decision level is not conflict-like, then any asserting
clause propagates a genuine equation (not `1`) at its asserting level. -/
theorem asserting_propagates_eq_of_not_conflictLike {Δ : XNF V} (ct : ConflictTrail Δ)
    {C : LinearClause V} {k : ℕ} (hcc : IsConflictClause ct C)
    (hk_lt : k < maxLevel ct.trail) (hk_ass : IsAssertingLevel ct C k)
    (hprev : ¬ ConflictLike ct.reasonClauses (levelSubspace ct.trail (maxLevel ct.trail - 1))) :
    ∃ f, UnitPropEq (levelSubspace ct.trail k) C f := by
  rcases (unitPropagates_iff ..).mp ((isAssertingLevel_iff ..).mp hk_ass).1 with hbot | heq
  · exfalso
    apply hprev
    have hle : C.linneg ≤ levelSubspace ct.trail (maxLevel ct.trail - 1) :=
      le_trans hbot.le (levelSubspace_mono ct.trail (by omega))
    have hcons : AffineEq.eqFalse ∉ levelSubspace ct.trail (maxLevel ct.trail - 1) := by
      rw [levelSubspace_eq]
      exact (ct.valid.levelPrefix _).consistent
    exact ((isConflictClause_iff ..).mp hcc).2.mono_subspace hle hcons
  · exact heq

end BackwardsSweep

/-! ### `CDCL(⊕)` Transition System -/

/-- Runtime state of `CDCL(⊕)`. -/
structure CDCLState (V : Type*) [Fintype V] where
  /-- Current clause database (input clauses plus learned asserting clauses). -/
  clauses : XNF V
  /-- Current trail of decisions and unit propagations. -/
  trail : List (TrailEntry V)
  /-- Number of learned asserting clauses added so far. -/
  numLearned : ℕ
  /-- Number of equation unit propagations made so far. -/
  numEqProps : ℕ
  /-- Number of contradiction propagations made so far. -/
  numBotProps : ℕ

/-- Outcome / configuration of `CDCL(⊕)`. -/
inductive CDCLOutcome (V : Type*) [Fintype V]
  | running (st : CDCLState V)
  | unsat (numLearned numEqProps numBotProps : ℕ)
  | sat (x : V → ZMod 2)

/-- An asserting clause learning scheme specifies which asserting clauses may be learned on a
conflict trail with at least one decision. -/
abbrev LearningScheme (V : Type*) [Fintype V] : Type _ :=
  ∀ {Δ : XNF V} (ct : ConflictTrail Δ), 0 < maxLevel ct.trail → LinearClause V → Prop

variable {V : Type*} [Fintype V]

/-- The unconstrained scheme permitting *any* asserting clause. -/
def AnyAssertingScheme : LearningScheme V :=
  fun ct _ C ↦ IsAssertingClause ct C

/-- Characterization of `AnyAssertingScheme`. -/
theorem anyAssertingScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail)
    (C : LinearClause V) :
    AnyAssertingScheme ct hdec C ↔ IsAssertingClause ct C := Iff.rfl

/-- The 1-UIP–like learning scheme defined by `algAssert`. -/
def AlgAssertScheme : LearningScheme V :=
  fun ct hdec C ↦ C = algAssert ct hdec

/-- Characterization of `AlgAssertScheme`. -/
theorem algAssertScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ) (hdec : 0 < maxLevel ct.trail)
    (C : LinearClause V) :
    AlgAssertScheme ct hdec C ↔ C = algAssert ct hdec := Iff.rfl

/-- Any asserting clause learning scheme whose learned clause is derived using only reason clauses
from levels strictly above its asserting level (reverted levels), which includes `algAssert`. -/
def RevertedAssertingScheme : LearningScheme V :=
  fun ct _ C ↦
    IsAssertingClause ct C ∧
    ∃ (k : ℕ), IsAssertingLevel ct C k ∧ k < maxLevel ct.trail ∧
      let stop := (levelPrefix ct.trail k).length
      ∃ (M : ℕ) (ls : List (LinearClause V)),
        AddCoBProof (ct.tailReasonClauses stop) M ls ∧ C ∈ ls ∧
        M ≤ ((ct.trail.drop stop).filter (fun e ↦ e.reason.isSome)).length

/-- Characterization of `RevertedAssertingScheme`. -/
theorem revertedAssertingScheme_iff {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) (C : LinearClause V) :
    RevertedAssertingScheme ct hdec C ↔
      IsAssertingClause ct C ∧
      ∃ (k : ℕ), IsAssertingLevel ct C k ∧ k < maxLevel ct.trail ∧
        let stop := (levelPrefix ct.trail k).length
        ∃ (M : ℕ) (ls : List (LinearClause V)),
          AddCoBProof (ct.tailReasonClauses stop) M ls ∧ C ∈ ls ∧
          M ≤ ((ct.trail.drop stop).filter (fun e ↦ e.reason.isSome)).length := Iff.rfl

/-- `algAssertScheme` is a reverted-level asserting clause learning scheme. -/
theorem algAssertScheme_le_reverted {Δ : XNF V} (ct : ConflictTrail Δ)
    (hdec : 0 < maxLevel ct.trail) {C : LinearClause V} (h : AlgAssertScheme ct hdec C) :
    RevertedAssertingScheme ct hdec C := by
  subst h
  obtain ⟨hAss, hPf, hMem, hk_le, _⟩ :=
    (prop_assert_correct_exists ct hdec).choose_spec.choose_spec.choose_spec
  rcases ((isAssertingClause_iff ..).mp hAss).2 with ⟨k_ass, hk_lt, hk_ass⟩
  refine ⟨hAss, k_ass, hk_ass, hk_lt, ?_⟩
  let d := maxLevel ct.trail - 1
  let stop_last := (levelPrefix ct.trail d).length + 1
  let stop_ass := (levelPrefix ct.trail k_ass).length
  have hstop_le : stop_ass ≤ stop_last := by
    have h1 := levelPrefix_mono_length ct.trail (show k_ass ≤ d by omega)
    omega
  have hsub : ct.tailReasonClauses stop_last ⊆ ct.tailReasonClauses stop_ass := by
    intro D hD
    rw [ConflictTrail.mem_tailReasonClauses_iff] at hD ⊢
    rcases hD with rfl | ⟨e, he, hr⟩
    · exact Or.inl rfl
    · right
      refine ⟨e, ?_, hr⟩
      rw [List.mem_iff_getElem] at he ⊢
      rcases he with ⟨j, hj, rfl⟩
      refine ⟨(stop_last - stop_ass) + j, by simp at hj ⊢; omega, ?_⟩
      simp only [List.getElem_drop]
      congr 1; omega
  have hmax : maxLevel ct.trail = d + 1 := by omega
  rcases last_decision_spec hmax with ⟨_, _, htail_some⟩
  have hcount : ct.trail.length - stop_last ≤
      ((ct.trail.drop stop_ass).filter (fun e ↦ e.reason.isSome)).length := by
    have hdrop : ct.trail.drop stop_last =
        (ct.trail.drop stop_ass).drop (stop_last - stop_ass) := by
      rw [List.drop_drop, Nat.add_sub_of_le hstop_le]
    have hall_some : ∀ e ∈ ct.trail.drop stop_last, e.reason.isSome = true := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      exact htail_some (stop_last + j) (by simp at hj; omega) (by omega)
    have hfilt_last : ((ct.trail.drop stop_last).filter (fun e ↦ e.reason.isSome)).length =
        (ct.trail.drop stop_last).length := by
      rw [List.filter_eq_self.mpr hall_some]
    have hle_drop : ((ct.trail.drop stop_last).filter (fun e ↦ e.reason.isSome)).length ≤
        ((ct.trail.drop stop_ass).filter (fun e ↦ e.reason.isSome)).length := by
      rw [hdrop]
      exact List.Sublist.length_le ((List.drop_sublist _ _).filter _)
    simpa [hfilt_last] using hle_drop
  exact ⟨_, _, hPf.mono hsub, hMem, le_trans hk_le hcount⟩

/-- A single operational transition of `CDCL(⊕)`
parameterized by an asserting clause learning scheme `scheme`. -/
inductive CDCLStep (scheme : LearningScheme V) : CDCLOutcome V → CDCLOutcome V → Prop
  | propagate {st : CDCLState V} {R : LinearClause V} {f : AffineEq V}
      (hR : R ∈ st.clauses) (hup : UnitPropEq (trailTotalSubspace st.trail) R f) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨f, some R⟩]
          numLearned := st.numLearned
          numEqProps := st.numEqProps + 1
          numBotProps := st.numBotProps })
  | learnBackjump {st : CDCLState V} (ct : ConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hdec : 0 < maxLevel ct.trail)
      {C : LinearClause V} {k : ℕ}
      (hscheme : scheme ct hdec C) (hlevel : IsAssertingLevel ct C k)
      (hk_lt : k < maxLevel ct.trail) :
      CDCLStep scheme (.running st) (.running
        { clauses := insert C st.clauses
          trail := levelPrefix st.trail k
          numLearned := st.numLearned + 1
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps + 1 })
  | decide {st : CDCLState V} {f : AffineEq V}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length < Fintype.card V)
      (hf : f ∉ trailTotalSubspace st.trail)
      (hf1 : f + AffineEq.eqFalse ∉ trailTotalSubspace st.trail) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := st.trail ++ [⟨f, none⟩]
          numLearned := st.numLearned
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps })
  | restart {st : CDCLState V}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length < Fintype.card V) :
      CDCLStep scheme (.running st) (.running
        { clauses := st.clauses
          trail := []
          numLearned := st.numLearned
          numEqProps := st.numEqProps
          numBotProps := st.numBotProps })
  | returnUnsat {st : CDCLState V} (ct : ConflictTrail st.clauses)
      (htrail : ct.trail = st.trail) (hnodec : maxLevel ct.trail = 0) :
      CDCLStep scheme (.running st)
        (.unsat st.numLearned st.numEqProps (st.numBotProps + 1))
  | returnSat {st : CDCLState V} {x : V → ZMod 2}
      (hfix : ∀ R ∈ st.clauses, ¬ UnitPropagates (trailTotalSubspace st.trail) R)
      (hlen : st.trail.length = Fintype.card V)
      (hsol : ∀ g ∈ trailTotalSubspace st.trail, g.eval x) :
      CDCLStep scheme (.running st) (.sat x)

/-- Initial running state of `CDCL(⊕)` on input formula `Δ`. -/
@[expose] def CDCLState.init (Δ : XNF V) : CDCLState V where
  clauses := Δ
  trail := []
  numLearned := 0
  numEqProps := 0
  numBotProps := 0

/-- Initial clause database of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_clauses (Δ : XNF V) : (CDCLState.init Δ).clauses = Δ := rfl

/-- Initial trail of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_trail (Δ : XNF V) : (CDCLState.init Δ).trail = [] := rfl

/-- Initial learned-clause counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numLearned (Δ : XNF V) : (CDCLState.init Δ).numLearned = 0 := rfl

/-- Initial equation-propagation counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numEqProps (Δ : XNF V) : (CDCLState.init Δ).numEqProps = 0 := rfl

/-- Initial contradiction-propagation counter of `CDCLState.init Δ`. -/
@[simp] theorem CDCLState.init_numBotProps (Δ : XNF V) : (CDCLState.init Δ).numBotProps = 0 := rfl

/-- Multi-step execution of `CDCL(⊕)`. -/
@[expose] def CDCLRun (scheme : LearningScheme V) (o₁ o₂ : CDCLOutcome V) : Prop :=
  Relation.ReflTransGen (CDCLStep scheme) o₁ o₂

/-- Semantic invariant preserved throughout any `CDCL(⊕)` execution when `scheme` learns only
conflict clauses. -/
private def CDCLInv (Δ : XNF V) : CDCLOutcome V → Prop
  | .running st =>
    Δ ⊆ st.clauses ∧
    ValidTrail st.clauses st.trail ∧
    (∀ x, XNF.Satisfies x Δ → XNF.Satisfies x st.clauses)
  | .unsat _ _ _ => ¬ XNF.Satisfiable Δ
  | .sat x => XNF.Satisfies x Δ

/-- **Soundness of `CDCL(⊕)`**: Under any asserting clause learning scheme,
if `CDCL(⊕)` returns `"unsatisfiable"`, then `Δ` is unsatisfiable; if it returns `"satisfiable"`
with solution `x`, then `x` satisfies `Δ`. -/
theorem cdcl_sound {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {o : CDCLOutcome V}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) o) :
    match o with
    | .running _ => True
    | .unsat _ _ _ => ¬ XNF.Satisfiable Δ
    | .sat x => XNF.Satisfies x Δ := by
  have hinv : CDCLInv Δ o := by
    have hinit : CDCLInv Δ (.running (CDCLState.init Δ)) :=
      ⟨subset_rfl, .nil, fun _ h ↦ h⟩
    induction hrun with
    | refl => exact hinit
    | tail _ hstep ih =>
      cases hstep with
      | propagate hR hup =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .propagate hval hR hup, hsat⟩
      | @learnBackjump st ct htrail hdec C k hsch _ _ =>
        rcases ih with ⟨hsub, hval, hsat⟩
        have hcc : IsConflictClause ct C := hscheme ct hdec C hsch
        refine ⟨subset_trans hsub (Set.subset_insert _ _),
          (hval.levelPrefix k).mono_clauses (Set.subset_insert _ _), ?_⟩
        intro x hxΔ
        have hxst : XNF.Satisfies x st.clauses := hsat x hxΔ
        rw [XNF.satisfies_iff]
        intro D hD
        rcases Set.mem_insert_iff.mp hD with rfl | hD'
        · by_contra hnotD
          have hxlin : ∀ g ∈ D.linneg, g.eval x :=
            (LinearClause.not_eval_iff_forall_linneg x D).mp hnotD
          have hxR : XNF.Satisfies x ct.reasonClauses :=
            (XNF.satisfies_iff x _).mpr fun E hE ↦
              (XNF.satisfies_iff x _).mp hxst E (ct.reasonClauses_subset hE)
          exact ((isConflictClause_iff ..).mp hcc).2.sound hxR hxlin
        · exact (XNF.satisfies_iff x _).mp hxst D hD'
      | decide _ _ hf hf1 =>
        rcases ih with ⟨hsub, hval, hsat⟩
        exact ⟨hsub, .decision hval hf hf1, hsat⟩
      | restart _ _ =>
        rcases ih with ⟨hsub, _, hsat⟩
        exact ⟨hsub, .nil, hsat⟩
      | returnUnsat ct htrail hnodec =>
        rcases ih with ⟨_, _, hsat⟩
        dsimp only [CDCLInv]
        rw [XNF.satisfiable_iff]
        rintro ⟨x, hxΔ⟩
        have hxst := hsat x hxΔ
        have htr : ∀ g ∈ trailTotalSubspace ct.trail, g.eval x := by
          apply ct.valid.sound hxst
          intro e he hnone
          exfalso
          have hpos : 0 < maxLevel ct.trail := by
            have hmem : e ∈ ct.trail.filter (fun u ↦ u.reason.isNone) :=
              List.mem_filter.mpr ⟨he, by simp [hnone]⟩
            have hne : ct.trail.filter (fun u ↦ u.reason.isNone) ≠ [] :=
              List.ne_nil_of_mem hmem
            have hlt : 0 < (ct.trail.filter (fun u ↦ u.reason.isNone)).length :=
              List.length_pos_iff.mpr hne
            have hmax_eq : maxLevel ct.trail =
                (ct.trail.filter (fun u ↦ u.reason.isNone)).length := by
              clear hmem hne hlt
              induction ct.trail using List.reverseRecOn with
              | nil => simp
              | append_singleton T₀ a ihT =>
                rw [maxLevel_append_singleton, ihT, List.filter_append, List.length_append]
                by_cases ha : a.reason.isNone = true <;> simp [ha]
            omega
          omega
        exact (prop_semantic_bot ct.valid.consistent ct.botReason).mp ct.bot_prop x htr
          ((XNF.satisfies_iff x _).mp hxst ct.botReason ct.botReason_mem)
      | @returnSat st x hfix hlen hsol =>
        rcases ih with ⟨hsub, hval, _⟩
        dsimp only [CDCLInv]
        rw [XNF.satisfies_iff]
        intro C hC
        by_contra hnotC
        have hxlin := (LinearClause.not_eval_iff_forall_linneg x C).mp hnotC
        have hdim : Module.finrank (ZMod 2) (trailTotalSubspace st.trail) = Fintype.card V :=
          hval.finrank_eq_length.trans hlen
        have hle : C.linneg ≤ trailTotalSubspace st.trail := by
          intro g hg
          rcases mem_or_add_eqFalse_mem_of_finrank_eq_card hval.consistent hdim g with h | h
          · exact h
          · exfalso
            have hgx := hxlin g hg
            have hng := (AffineEq.eval_add_eqFalse x g).mp (hsol _ h)
            exact hng hgx
        exact hfix C (hsub hC) ((unitPropagates_iff ..).mpr (Or.inl (UnitPropBot.of_le hle)))
  cases o with
  | running _ => trivial
  | unsat _ _ _ => exact hinv
  | sat _ => exact hinv

/-- Soundness of returning `"unsatisfiable"` in `CDCL(⊕)`. -/
theorem cdcl_sound_unsat {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {nL nE nB : ℕ}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) (.unsat nL nE nB)) :
    ¬ XNF.Satisfiable Δ :=
  cdcl_sound hscheme hrun

/-- Soundness of returning `"satisfiable"` in `CDCL(⊕)`. -/
theorem cdcl_sound_sat {scheme : LearningScheme V}
    (hscheme : ∀ {Δ' : XNF V} (ct : ConflictTrail Δ') (hdec : 0 < maxLevel ct.trail)
      (C : LinearClause V), scheme ct hdec C → IsConflictClause ct C)
    {Δ : XNF V} {x : V → ZMod 2}
    (hrun : CDCLRun scheme (.running (CDCLState.init Δ)) (.sat x)) :
    XNF.Satisfies x Δ :=
  cdcl_sound hscheme hrun

end CslibFrontier.Logics.Propositional.ResParity
