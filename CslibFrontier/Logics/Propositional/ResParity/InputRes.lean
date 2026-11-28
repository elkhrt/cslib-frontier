module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.ClauseLearning

import Mathlib.Tactic.Abel

/-!
# Input Parity Resolution and Simulation of Parity CDCL

Input `Res(⊕)` derivations, equivalence between input `Res(⊕)` derivability of a linear clause and
its linear negation being conflict-like under unit propagation, and polynomial simulation of
parity CDCL executions by `Res(⊕)` proofs.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.InputResProof`: input parity resolution proofs.

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.thm_input_res_to_conflictLike`,
  `CslibFrontier.Logics.Propositional.ResParity.thm_conflictLike_to_input_res`: exact equivalence
  between input `Res(⊕)` proofs and conflict-like linear negation subspaces.
* `CslibFrontier.Logics.Propositional.ResParity.cor_cdcl_to_resParity_reverted`,
  `CslibFrontier.Logics.Propositional.ResParity.cor_cdcl_to_resParity_algAssert`,
  `CslibFrontier.Logics.Propositional.ResParity.cor_cdcl_to_resParity_any_asserting`: simulation of
  parity CDCL unsatisfiability runs by `Res(⊕)` refutations.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

variable {V : Type*} [Fintype V]

/-! ### Input `Res(⊕)` Proofs and Conflict-Like Equivalence -/

/-- An **input `Res(⊕)` proof** of a consistent subspace `W` from `Δ` of length `k`: a linear
chain of `k` subspace additions, each adding the linear negation of an input clause `C ∈ Δ`. -/
inductive InputResProof (Δ : XNF V) : ℕ → Submodule (ZMod 2) (AffineEq V) → Prop
  | base {C : LinearClause V} (hC : C ∈ Δ) : InputResProof Δ 0 C.linneg
  | step {k : ℕ} {Vprev W : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
      (hprev : InputResProof Δ k Vprev) (hC : C ∈ Δ)
      (hstep : SubspaceAddStep Vprev C.linneg W) :
      InputResProof Δ (k + 1) W

/-- Every input `Res(⊕)` proof of length `k` yields a `SubspaceResProof` with `k` additions. -/
theorem InputResProof.toSubspaceResProof {Δ : XNF V} {k : ℕ}
    {W : Submodule (ZMod 2) (AffineEq V)} (h : InputResProof Δ k W) :
    ∃ ls : List (Submodule (ZMod 2) (AffineEq V)), SubspaceResProof Δ k ls ∧ W ∈ ls := by
  induction h with
  | base hC =>
    exact ⟨[_], .hyp .nil hC, List.mem_cons_self ..⟩
  | step _ hC hstep ih =>
    rcases ih with ⟨ls, hpf, hmem⟩
    have h1 := SubspaceResProof.hyp hpf hC
    have h2 := SubspaceResProof.add h1 (List.mem_cons_of_mem _ hmem) (List.mem_cons_self ..) hstep
    exact ⟨_, h2, List.mem_cons_self ..⟩

/-- Monotonicity of `InputResProof` under enlarging `Δ`. -/
theorem InputResProof.mono {Δ₁ Δ₂ : XNF V} {k : ℕ} {W : Submodule (ZMod 2) (AffineEq V)}
    (h : InputResProof Δ₁ k W) (hsub : Δ₁ ⊆ Δ₂) : InputResProof Δ₂ k W := by
  induction h with
  | base hC => exact .base (hsub hC)
  | step _ hC hstep ih => exact .step ih (hsub hC) hstep

/-- **Input `Res(⊕)` implies conflict-like**: If a
consistent subspace `W` (in particular `C.linneg`) has a length-`k` input `Res(⊕)` proof from `Δ`,
then `W` is conflict-like with respect to `Δ` using at most `k` equation unit propagations. -/
theorem thm_input_res_to_conflictLike {Δ : XNF V} {k : ℕ} {W : Submodule (ZMod 2) (AffineEq V)}
    (h : InputResProof Δ k W) :
    ∃ m ≤ k, ConflictLikeN Δ m W := by
  induction h with
  | base hC =>
    exact ⟨0, le_rfl, conflictLikeN_zero_of_mem hC⟩
  | step _ hC hstep ih =>
    rcases ih with ⟨m, hm, hcl⟩
    rcases (subspaceAddStep_iff ..).mp hstep with ⟨A, B, f, g, hV₁, hV₂, hW, hWcons⟩
    rcases conflictLikeN_of_subspaceAdd hcl hC hV₁ hV₂ hW hWcons with ⟨m', hm', hcl'⟩
    exact ⟨m', by omega, hcl'⟩

/-- **Conflict-like implies input `Res(⊕)`**: If a
consistent subspace `U` (in particular `C.linneg`) is conflict-like with respect to `Δ` in `m`
equation unit propagations, then there is a non-tautological clause `C'` with `C'.linneg ≤ U` and
an input `Res(⊕)` proof of `C'.linneg` from `Δ` using `k ≤ m` additions. -/
theorem thm_conflictLike_to_input_res {Δ : XNF V} {m : ℕ}
    {U : Submodule (ZMod 2) (AffineEq V)} (h : ConflictLikeN Δ m U) :
    ∃ (C' : LinearClause V) (k : ℕ), C'.linneg ≤ U ∧ k ≤ m ∧ InputResProof Δ k C'.linneg := by
  rcases (conflictLikeN_iff ..).mp h with ⟨hU, hreach⟩
  clear h
  generalize hs₁ : UPState.consistent U hU = s₁ at hreach
  generalize hs₂ : (UPState.bot : UPState V) = s₂ at hreach
  induction hreach generalizing U hU with
  | refl => cases hs₁.trans hs₂.symm
  | botStep hC hbot =>
    cases hs₁
    exact ⟨_, 0, hbot.le, le_rfl, .base hC⟩
  | @eqStep k₀ U₀ hU₀ C f s_end hC hprop hrest ih =>
    cases hs₁
    subst hs₂
    rcases ih ((consistent_sup_singleton_iff hU₀ f).mpr hprop.add_eqFalse_notMem) rfl rfl with
      ⟨C', k, hC'le, hk, hpf⟩
    by_cases hleU : C'.linneg ≤ U₀
    · exact ⟨C', k, hleU, Nat.le_succ_of_le hk, hpf⟩
    · obtain ⟨D₁, e₁, hD₁iso, _⟩ := exists_isolation hC'le hleU
      obtain ⟨D₂, e₂, hD₂iso, _⟩ := exists_isolation hprop.le_sup hprop.not_le
      have haff := prop_aff_res hU₀ hC'le hleU hprop.le_sup hprop.not_le hD₁iso hD₂iso
      have hD₁iso' := (LinearClause.isolates_iff ..).mp hD₁iso
      have hD₂iso' := (LinearClause.isolates_iff ..).mp hD₂iso
      have hnew_span : Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (e₁ + e₂) :: (D₁.eqs ++ D₂.eqs)}) =
          D₁.linneg ⊔ D₂.linneg ⊔ Submodule.span (ZMod 2) {e₁ + e₂ + AffineEq.eqFalse} := by
        rw [LinearClause.linneg_eq_span D₁, LinearClause.linneg_eq_span D₂,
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
          · exact ⟨e₁ + e₂, Or.inl rfl, rfl⟩
      have hnew_le : Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (e₁ + e₂) :: (D₁.eqs ++ D₂.eqs)}) ≤ U₀ := by
        rw [hnew_span, haff]
        exact inf_le_right
      let C_new :=
        LinearClause.ofList ((e₁ + e₂) :: (D₁.eqs ++ D₂.eqs)) (fun hb ↦ hU₀ (hnew_le hb))
      have hC_new_le : C_new.linneg ≤ U₀ := by
        simpa only [C_new, LinearClause.ofList_linneg] using hnew_le
      have hsubadd : SubspaceAddStep C'.linneg C.linneg C_new.linneg := by
        rw [subspaceAddStep_iff]
        refine ⟨D₁.linneg, D₂.linneg, e₁ + AffineEq.eqFalse, e₂ + AffineEq.eqFalse,
          hD₁iso'.1, hD₂iso'.1, ?_, C_new.linneg_consistent⟩
        have hsum : (e₁ + AffineEq.eqFalse) + (e₂ + AffineEq.eqFalse) + AffineEq.eqFalse =
            e₁ + e₂ + AffineEq.eqFalse := by
          calc (e₁ + AffineEq.eqFalse) + (e₂ + AffineEq.eqFalse) + AffineEq.eqFalse
              = e₁ + e₂ + (AffineEq.eqFalse + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
            _ = e₁ + e₂ + AffineEq.eqFalse := by simp
        rw [hsum, LinearClause.ofList_linneg, hnew_span]
      exact ⟨C_new, k + 1, hC_new_le, Nat.add_le_add_right hk 1, .step hpf hC hsubadd⟩

/-- Any `UPReachEq` derivation from a consistent subspace has at most `|V|` equation steps. -/
theorem UPReachEq.steps_le_card {Δ : XNF V} {k : ℕ}
    {U : Submodule (ZMod 2) (AffineEq V)} {hU : AffineEq.eqFalse ∉ U} {s : UPState V}
    (h : UPReachEq Δ k (.consistent U hU) s) :
    k + Module.finrank (ZMod 2) U ≤ Fintype.card V := by
  generalize hs₁ : UPState.consistent U hU = s₁ at h
  induction h generalizing U hU with
  | refl =>
    subst hs₁
    simpa using finrank_le_card_of_consistent hU
  | botStep _ _ =>
    cases hs₁
    simpa using finrank_le_card_of_consistent hU
  | @eqStep k₀ U₀ hU₀ C f s_end hC hprop hrest ih =>
    cases hs₁
    have hih := ih (hU := (consistent_sup_singleton_iff hU₀ f).mpr hprop.add_eqFalse_notMem) rfl
    rw [finrank_sup_singleton_eq_add_one hprop.notMem] at hih
    omega

/-! ### Converting `CDCL(⊕)` Executions to `Res(⊕)` Proofs -/

/-- Splicing an `AddCoBProof` whose hypotheses come from `Δ ∪ ls₁` onto an existing
`AddCoBProof Δ M₁ ls₁` adds the addition counts. -/
private theorem addCoBProof_splice {Δ Δ' : XNF V} {M₁ M₂ : ℕ}
    {ls₁ ls₂ : List (LinearClause V)}
    (h₁ : AddCoBProof Δ M₁ ls₁) (h₂ : AddCoBProof Δ' M₂ ls₂)
    (hsub : ∀ C ∈ Δ', C ∈ Δ ∨ C ∈ ls₁) :
    AddCoBProof Δ (M₁ + M₂) (ls₂ ++ ls₁) := by
  induction h₂ with
  | nil => simpa using h₁
  | @hyp M' ls' C _ hC ih =>
    rcases hsub C hC with hΔ | hls₁
    · exact AddCoBProof.hyp ih hΔ
    · exact AddCoBProof.cob ih (List.mem_append_right _ hls₁)
        ((changeOfBasisStep_iff ..).mpr ((LinearClause.equiv_iff ..).mpr fun _ ↦ Iff.rfl))
  | @add M' ls' C₁ C₂ C _ h1 h2 hstep ih =>
    have hadd := AddCoBProof.add ih (List.mem_append_left _ h1) (List.mem_append_left _ h2) hstep
    simpa [Nat.add_assoc] using hadd
  | @cob M' ls' C D _ h1 hstep ih =>
    exact AddCoBProof.cob ih (List.mem_append_left _ h1) hstep

/-- Asserting level of a conflict clause is unique. -/
theorem isAssertingLevel_unique {Δ : XNF V} {ct : ConflictTrail Δ} {C : LinearClause V}
    {k₁ k₂ : ℕ} (h₁ : IsAssertingLevel ct C k₁) (h₂ : IsAssertingLevel ct C k₂) :
    k₁ = k₂ := by
  have h₁' := (isAssertingLevel_iff ..).mp h₁
  have h₂' := (isAssertingLevel_iff ..).mp h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂'.2 k₁ hlt h₁'.1
  · exact h₁'.2 k₂ hgt h₂'.1

/-- A trail with `maxLevel T = 0` consists exclusively of propagated entries. -/
private theorem all_isSome_of_maxLevel_zero {T : List (TrailEntry V)} (h : maxLevel T = 0) :
    ∀ j (hj : j < T.length), (T[j]).reason.isSome = true := by
  induction T using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton T₀ e ih =>
    rw [maxLevel_append_singleton] at h
    have hT0 : maxLevel T₀ = 0 := by omega
    have he_some : e.reason.isSome = true := by
      cases hr : e.reason with
      | none => simp [hr] at h
      | some _ => rfl
    intro j hj
    by_cases hj0 : j < T₀.length
    · rw [List.getElem_append_left hj0]
      exact ih hT0 j hj0
    · have hjeq : j = T₀.length := by simp at hj; omega
      subst hjeq
      simpa using he_some

/-- On a trail with `maxLevel T = 0`, `numPropagated T = T.length`. -/
private theorem numPropagated_eq_length_of_maxLevel_zero {T : List (TrailEntry V)}
    (h : maxLevel T = 0) : numPropagated T = T.length := by
  have hall : ∀ e ∈ T, e.reason.isSome = true := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    exact all_isSome_of_maxLevel_zero h j hj
  exact numPropagated_eq_length_of_forall_isSome hall

/-- Invariant for converting `CDCL(⊕)` under `RevertedAssertingScheme` to `Res(⊕)`. -/
private def RevertedSimInv (Δ : XNF V) : CDCLOutcome V → Prop
  | .running st =>
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧
      (∀ C ∈ st.clauses, C ∈ Δ ∨ C ∈ ls) ∧
      M + numPropagated st.trail ≤ st.numEqProps
  | .unsat _ nE _ =>
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧ LinearClause.bot ∈ ls ∧ M ≤ nE
  | .sat _ => True

/-- **Simulation of `CDCL(⊕)` by `Res(⊕)` for reverted-level asserting schemes**: any `CDCL(⊕)`
execution concluding unsatisfiability converts into a
`Res(⊕)` refutation using at most `nE` additions, where `nE` is the number of equation unit
propagations made during the run. -/
theorem cor_cdcl_to_resParity_reverted {Δ : XNF V} {nL nE nB : ℕ}
    (hrun : CDCLRun (RevertedAssertingScheme (V := V))
      (.running (CDCLState.init Δ)) (.unsat nL nE nB)) :
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧ LinearClause.bot ∈ ls ∧ M ≤ nE := by
  have hinv : ∀ o, CDCLRun (RevertedAssertingScheme (V := V)) (.running (CDCLState.init Δ)) o →
      RevertedSimInv Δ o := by
    intro o hr
    induction hr with
    | refl =>
      exact ⟨0, [], .nil, fun C hC ↦ Or.inl hC,
        by simp [CDCLState.init_numEqProps, CDCLState.init_trail, numPropagated_nil]⟩
    | tail _ hstep ih =>
      cases hstep with
      | @propagate st R f hR hup =>
        rcases ih with ⟨M, ls, hpf, hcl, hpot⟩
        refine ⟨M, ls, hpf, hcl, ?_⟩
        have hnp : numPropagated (st.trail ++ [⟨f, some R⟩]) = numPropagated st.trail + 1 := by
          simp [numPropagated_append_singleton]
        dsimp only
        omega
      | @learnBackjump st ct htrail hdec C k hsch hlevel hk_lt =>
        rcases ih with ⟨M, ls, hpf, hcl, hpot⟩
        rcases (revertedAssertingScheme_iff ..).mp hsch with
          ⟨_, k', hk'_ass, _, M_new, ls_new, hpf_new, hC_new, hM_new⟩
        have hkeq : k' = k := isAssertingLevel_unique hk'_ass hlevel
        subst hkeq
        have hsub : ∀ D ∈ ct.tailReasonClauses (levelPrefix ct.trail k').length,
            D ∈ Δ ∨ D ∈ ls := fun D hD ↦
          hcl D (ct.reasonClauses_subset (ct.tailReasonClauses_subset _ hD))
        have hspliced := addCoBProof_splice hpf hpf_new hsub
        refine ⟨M + M_new, ls_new ++ ls, hspliced, ?_, ?_⟩
        · intro D hD
          rcases Set.mem_insert_iff.mp hD with rfl | hD'
          · exact Or.inr (List.mem_append_left _ hC_new)
          · rcases hcl D hD' with hΔ | hls
            · exact Or.inl hΔ
            · exact Or.inr (List.mem_append_right _ hls)
        · have hsplit := numPropagated_levelPrefix_add_tail st.trail k'
          rw [htrail] at hM_new
          dsimp only
          omega
      | @decide st f _ _ _ _ =>
        rcases ih with ⟨M, ls, hpf, hcl, hpot⟩
        refine ⟨M, ls, hpf, hcl, ?_⟩
        have hnp : numPropagated (st.trail ++ [⟨f, none⟩]) = numPropagated st.trail := by
          simp [numPropagated_append_singleton]
        dsimp only
        omega
      | @restart st _ _ =>
        rcases ih with ⟨M, ls, hpf, hcl, hpot⟩
        refine ⟨M, ls, hpf, hcl, ?_⟩
        have hnp : numPropagated ([] : List (TrailEntry V)) = 0 := numPropagated_nil
        dsimp only
        omega
      | @returnUnsat st ct htrail hnodec =>
        rcases ih with ⟨M, ls, hpf, hcl, hpot⟩
        have hprop_all : ∀ j (hj : j < ct.trail.length), 0 ≤ j → (ct.trail[j]).reason.isSome :=
          fun j hj _ ↦ all_isSome_of_maxLevel_zero hnodec j hj
        have hbot_mem : ct.botReason ∈ ct.tailReasonClauses 0 :=
          (ConflictTrail.mem_tailReasonClauses_iff ..).mpr (Or.inl rfl)
        have hbot_pf : ∃ (M₀ : ℕ) (ls₀ : List (LinearClause V)),
            AddCoBProof (ct.tailReasonClauses 0) M₀ ls₀ ∧ ct.botReason ∈ ls₀ :=
          ⟨0, [ct.botReason], .hyp .nil hbot_mem, List.mem_cons_self ..⟩
        have hbot_cl : ConflictLike (ct.tailReasonClauses 0) ct.botReason.linneg :=
          (conflictLike_iff_exists_conflictLikeN _ _).mpr ⟨0, conflictLikeN_zero_of_mem hbot_mem⟩
        rcases trail_backwards_sweep ct 0 hprop_all (fun _ ↦ False) ct.trail.length le_rfl
            ct.botReason (trailTotalSubspace_eq ct.trail ▸ ct.bot_prop.le) hbot_pf hbot_cl with
          ⟨C_out, k_add, _, _, hterm, _, _, hbuild⟩
        rcases hbuild 0 [ct.botReason] (.hyp .nil hbot_mem) (List.mem_cons_self ..) with
          ⟨ls_sw, hpf_sw, hC_sw, hk_le⟩
        have hC_bot : C_out.Equiv LinearClause.bot := by
          rcases hterm with hfalse | hle0
          · exact hfalse.elim
          · rw [trailSubspace_zero] at hle0
            rw [LinearClause.equiv_iff_linneg_eq, LinearClause.bot_linneg]
            exact le_bot_iff.mp hle0
        have hpf_bot : AddCoBProof (ct.tailReasonClauses 0) k_add (LinearClause.bot :: ls_sw) := by
          have := AddCoBProof.cob hpf_sw hC_sw ((changeOfBasisStep_iff ..).mpr hC_bot)
          simpa using this
        have hsub : ∀ D ∈ ct.tailReasonClauses 0, D ∈ Δ ∨ D ∈ ls := fun D hD ↦
          hcl D (ct.reasonClauses_subset (ct.tailReasonClauses_subset 0 hD))
        have hspliced := addCoBProof_splice hpf hpf_bot hsub
        have hlen_eq : ct.trail.length = numPropagated st.trail := by
          rw [← htrail]
          exact (numPropagated_eq_length_of_maxLevel_zero hnodec).symm
        exact ⟨M + k_add, (LinearClause.bot :: ls_sw) ++ ls, hspliced,
          List.mem_append_left _ (List.mem_cons_self ..), by omega⟩
      | returnSat _ _ _ => trivial
  exact hinv _ hrun

/-- **Simulation of `CDCL(⊕)` by `Res(⊕)` for `AlgAssertScheme`**. -/
theorem cor_cdcl_to_resParity_algAssert {Δ : XNF V} {nL nE nB : ℕ}
    (hrun : CDCLRun (AlgAssertScheme (V := V))
      (.running (CDCLState.init Δ)) (.unsat nL nE nB)) :
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧ LinearClause.bot ∈ ls ∧ M ≤ nE := by
  have hrev : ∀ o, CDCLRun (AlgAssertScheme (V := V)) (.running (CDCLState.init Δ)) o →
      CDCLRun (RevertedAssertingScheme (V := V)) (.running (CDCLState.init Δ)) o := by
    intro o hr
    induction hr with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine .tail ih ?_
      cases hstep with
      | propagate hR hup => exact .propagate hR hup
      | learnBackjump ct htrail hdec hsch hlevel hk_lt =>
        exact .learnBackjump ct htrail hdec (algAssertScheme_le_reverted ct hdec hsch) hlevel hk_lt
      | decide hfix hlen hf hf1 => exact .decide hfix hlen hf hf1
      | restart hfix hlen => exact .restart hfix hlen
      | returnUnsat ct htrail hnodec => exact .returnUnsat ct htrail hnodec
      | returnSat hfix hlen hsol => exact .returnSat hfix hlen hsol
  exact cor_cdcl_to_resParity_reverted (hrev _ hrun)

/-- Strengthened invariant for converting `CDCL(⊕)` under an *arbitrary* asserting clause learning
scheme (`AnyAssertingScheme`) to `Res(⊕)`. -/
private def AnyAssertingSimInv (Δ : XNF V) : CDCLOutcome V → Prop
  | .running st =>
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧
      (∀ C ∈ st.clauses, ∃ C', C'.linneg ≤ C.linneg ∧ (C' ∈ Δ ∨ C' ∈ ls)) ∧
      M ≤ st.numLearned * Fintype.card V
  | .unsat nL _ _ =>
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧ LinearClause.bot ∈ ls ∧ M ≤ (nL + 1) * Fintype.card V
  | .sat _ => True

/-- Helper: a valid level-0 trail's total subspace is reachable by `UPReach` from `⊥`. -/
private theorem upReach_of_validTrail_level_zero {Δ : XNF V} {T : List (TrailEntry V)}
    (hval : ValidTrail Δ T) (hmax : maxLevel T = 0) :
    UPReach Δ (.consistent ⊥ (by simp)) (.consistent (trailTotalSubspace T) hval.consistent) := by
  induction hval with
  | nil =>
    have heq : (UPState.consistent (trailTotalSubspace ([] : List (TrailEntry V)))
        (ValidTrail.nil (Δ := Δ)).consistent) = UPState.consistent ⊥ (by simp) := by
      congr 1; exact trailTotalSubspace_nil
    rw [heq]
    exact UPReach.refl
  | @decision T₀ f _ _ _ _ =>
    rw [maxLevel_append_singleton] at hmax
    simp at hmax
  | @propagate T₀ f R hT hR hup ih =>
    rw [maxLevel_append_singleton] at hmax
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero] at hmax
    have hstep := UPStep.eq (hU := hT.consistent) hR hup
    have hst : (UPState.consistent (trailTotalSubspace T₀ ⊔ Submodule.span (ZMod 2) {f})
        ((consistent_sup_singleton_iff hT.consistent f).mpr hup.add_eqFalse_notMem)) =
        UPState.consistent (trailTotalSubspace (T₀ ++ [⟨f, some R⟩]))
          (ValidTrail.propagate hT hR hup).consistent := by
      congr 1; exact (trailTotalSubspace_append_singleton T₀ ⟨f, some R⟩).symm
    rw [hst] at hstep
    exact (ih hmax).trans hstep.toUPReach

/-- **Simulation of `CDCL(⊕)` by `Res(⊕)` for arbitrary asserting learning
schemes (`AnyAssertingScheme`)**: any `CDCL(⊕)` execution concluding unsatisfiability after
learning `nL` clauses converts into a `Res(⊕)` refutation using at most `(nL + 1) * |V|`
additions. -/
theorem cor_cdcl_to_resParity_any_asserting {Δ : XNF V} {nL nE nB : ℕ}
    (hrun : CDCLRun (AnyAssertingScheme (V := V))
      (.running (CDCLState.init Δ)) (.unsat nL nE nB)) :
    ∃ (M : ℕ) (ls : List (LinearClause V)),
      AddCoBProof Δ M ls ∧ LinearClause.bot ∈ ls ∧ M ≤ (nL + 1) * Fintype.card V := by
  have hinv : ∀ o, CDCLRun (AnyAssertingScheme (V := V)) (.running (CDCLState.init Δ)) o →
      AnyAssertingSimInv Δ o := by
    intro o hr
    induction hr with
    | refl =>
      exact ⟨0, [], .nil, fun C hC ↦ ⟨C, le_rfl, Or.inl hC⟩, by simp [CDCLState.init_numLearned]⟩
    | tail _ hstep ih =>
      cases hstep with
      | propagate _ _ => exact ih
      | decide _ _ _ _ => exact ih
      | restart _ _ => exact ih
      | returnSat _ _ _ => trivial
      | @learnBackjump st ct htrail hdec C k hsch _ _ =>
        rcases ih with ⟨M, ls, hpf, hstr, hM⟩
        have hcl : ConflictLike st.clauses C.linneg :=
          ((isConflictClause_iff ..).mp
            ((isAssertingClause_iff ..).mp ((anyAssertingScheme_iff ..).mp hsch)).1).2.mono_clauses
            ct.reasonClauses_subset
        rcases (conflictLike_iff_exists_conflictLikeN ..).mp hcl with ⟨m₀, hclN⟩
        rcases (conflictLikeN_iff ..).mp hclN with ⟨hU, hreach⟩
        let Δ' : XNF V := {D | D ∈ Δ ∨ D ∈ ls}
        have hstr' : ∀ D ∈ st.clauses, ∃ D' ∈ Δ', D'.linneg ≤ D.linneg := by
          intro D hD
          rcases hstr D hD with ⟨D', h1, h2⟩
          exact ⟨D', h2, h1⟩
        rcases hreach.mono_strengthen (Δ₂ := Δ') hstr' with ⟨m₁, _, hreach'⟩
        have hm₁_le : m₁ ≤ Fintype.card V := by
          have := hreach'.steps_le_card; omega
        rcases thm_conflictLike_to_input_res ((conflictLikeN_iff ..).mpr ⟨hU, hreach'⟩) with
          ⟨C', k_add, hC'le, hk_le, hinp⟩
        rcases hinp.toSubspaceResProof with ⟨sls, hspf, hC'in⟩
        rcases hspf.toAddCoBProof with ⟨ls_new, hpf_new, hmap⟩
        rcases hmap C'.linneg hC'in with ⟨C'', hC''in, hC''lin⟩
        have hsub : ∀ D ∈ Δ', D ∈ Δ ∨ D ∈ ls := fun _ hD ↦ hD
        have hspliced := addCoBProof_splice hpf hpf_new hsub
        refine ⟨M + k_add, ls_new ++ ls, hspliced, ?_, ?_⟩
        · intro D hD
          rcases Set.mem_insert_iff.mp hD with rfl | hD'
          · exact ⟨C'', hC''lin ▸ hC'le, Or.inr (List.mem_append_left _ hC''in)⟩
          · rcases hstr D hD' with ⟨D', hD'le, hD'm⟩
            rcases hD'm with hΔ | hls
            · exact ⟨D', hD'le, Or.inl hΔ⟩
            · exact ⟨D', hD'le, Or.inr (List.mem_append_right _ hls)⟩
        · dsimp only
          have : M + k_add ≤ st.numLearned * Fintype.card V + Fintype.card V := by omega
          simpa [Nat.add_mul] using this
      | @returnUnsat st ct htrail hnodec =>
        rcases ih with ⟨M, ls, hpf, hstr, hM⟩
        have hup0 := (upReach_of_validTrail_level_zero ct.valid hnodec).trans
          (UPStep.bot ct.botReason_mem ct.bot_prop).toUPReach
        rcases hup0.exists_upReachEq with ⟨m₀, hreach⟩
        let Δ' : XNF V := {D | D ∈ Δ ∨ D ∈ ls}
        have hstr' : ∀ D ∈ st.clauses, ∃ D' ∈ Δ', D'.linneg ≤ D.linneg := by
          intro D hD
          rcases hstr D hD with ⟨D', h1, h2⟩
          exact ⟨D', h2, h1⟩
        rcases hreach.mono_strengthen (Δ₂ := Δ') hstr' with ⟨m₁, _, hreach'⟩
        have hm₁_le : m₁ ≤ Fintype.card V := by
          have := hreach'.steps_le_card; omega
        rcases thm_conflictLike_to_input_res ((conflictLikeN_iff ..).mpr ⟨by simp, hreach'⟩) with
          ⟨C', k_add, hC'le, hk_le, hinp⟩
        rcases hinp.toSubspaceResProof with ⟨sls, hspf, hC'in⟩
        rcases hspf.toAddCoBProof with ⟨ls_new, hpf_new, hmap⟩
        rcases hmap C'.linneg hC'in with ⟨C'', hC''in, hC''lin⟩
        have hC''_bot : C''.Equiv LinearClause.bot := by
          rw [LinearClause.equiv_iff_linneg_eq, LinearClause.bot_linneg, hC''lin]
          exact le_bot_iff.mp hC'le
        have hpf_bot := AddCoBProof.cob hpf_new hC''in ((changeOfBasisStep_iff ..).mpr hC''_bot)
        have hsub : ∀ D ∈ Δ', D ∈ Δ ∨ D ∈ ls := fun _ hD ↦ hD
        have hspliced := addCoBProof_splice hpf hpf_bot hsub
        refine ⟨M + k_add, (LinearClause.bot :: ls_new) ++ ls, hspliced,
          List.mem_append_left _ (List.mem_cons_self ..), ?_⟩
        have : M + k_add ≤ st.numLearned * Fintype.card V + Fintype.card V := by omega
        simpa [Nat.add_mul] using this
  exact hinv _ hrun

end CslibFrontier.Logics.Propositional.ResParity
