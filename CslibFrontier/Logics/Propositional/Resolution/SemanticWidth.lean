module

public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Nat

/-!
# Arity-Bounded Semantic Derivations and Resolution Width

Defines arity-`c` semantic derivations and refutations of propositional CNFs, variable-dependence
sets (`DependsOnSet`), and semantic width (`semWidth`), and proves that any arity-`c` semantic
refutation of a CNF `F` of width at most `w` yields a propositional resolution refutation of `F` of
width at most `c * w` via the existential pebble game (`Cslib.Logic.PL.CNF.DuplicatorStrategy`).
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib.Logic.PL Finset

section SemanticWidth

variable {V : Type*}

/-- The set of Boolean assignments satisfying a clause `c`. -/
@[expose] def clauseModels (c : Clause V) : Set (V → Bool) :=
  {σ | c.eval σ = true}

/-- The family of model sets of all clauses in a CNF formula `F`. -/
@[expose] def cnfModels (F : CNF V) : Set (Set (V → Bool)) :=
  {S | ∃ c ∈ F, S = clauseModels c}

/-- A set of Boolean assignments `S` depends only on the variables in `U`: two assignments
agreeing on `U` agree on membership in `S`. -/
@[expose] def DependsOnSet (S : Set (V → Bool)) (U : Finset V) : Prop :=
  ∀ σ τ : V → Bool, (∀ v ∈ U, σ v = τ v) → (σ ∈ S ↔ τ ∈ S)

/-- `DependsOnSet` is monotone in the variable set `U`. -/
theorem DependsOnSet.mono {S : Set (V → Bool)} {U U' : Finset V}
    (h : DependsOnSet S U) (hUU' : U ⊆ U') : DependsOnSet S U' :=
  fun σ τ hστ => h σ τ fun v hv => hστ v (hUU' hv)

/-- The empty set depends on the empty set of variables. -/
theorem dependsOnSet_empty : DependsOnSet (∅ : Set (V → Bool)) ∅ :=
  fun _ _ _ => Iff.rfl

/-- `Set.univ` depends on the empty set of variables. -/
theorem dependsOnSet_univ : DependsOnSet (Set.univ : Set (V → Bool)) ∅ :=
  fun _ _ _ => Iff.rfl

/-- The intersection of two sets depending on `U₁` and `U₂` depends on `U₁ ∪ U₂`. -/
theorem DependsOnSet.inter [DecidableEq V] {S₁ S₂ : Set (V → Bool)} {U₁ U₂ : Finset V}
    (h₁ : DependsOnSet S₁ U₁) (h₂ : DependsOnSet S₂ U₂) :
    DependsOnSet (S₁ ∩ S₂) (U₁ ∪ U₂) := fun σ τ hστ =>
  and_congr (h₁ σ τ fun v hv => hστ v (mem_union_left _ hv))
    (h₂ σ τ fun v hv => hστ v (mem_union_right _ hv))

/-- The model set of a clause depends on the variables appearing in the clause. -/
theorem dependsOnSet_clauseModels [DecidableEq V] (c : Clause V) :
    DependsOnSet (clauseModels c) (c.toFinset.image Prod.fst) := by
  intro σ τ hστ
  simp only [clauseModels, Set.mem_ofPred_eq, Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l, hl, hval⟩
  · refine ⟨l, hl, ?_⟩
    rw [← hστ l.1 (mem_image_of_mem _ (List.mem_toFinset.2 hl)), hval]
  · refine ⟨l, hl, ?_⟩
    rw [hστ l.1 (mem_image_of_mem _ (List.mem_toFinset.2 hl)), hval]

/-- The **semantic width** of a set `S ⊆ (V → Bool)` is the minimum cardinality of a finite
variable set `U` on which `S` depends (or `0` if `S` depends on no finite set). -/
noncomputable def semWidth (S : Set (V → Bool)) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset V, #U = k ∧ DependsOnSet S U}

/-- If `S` depends on `U`, then `semWidth S ≤ #U`. -/
theorem semWidth_le_of_dependsOnSet {S : Set (V → Bool)} {U : Finset V}
    (h : DependsOnSet S U) : semWidth S ≤ #U :=
  Nat.sInf_le ⟨U, rfl, h⟩

/-- If `S` depends on some finite set of variables, then `S` depends on a set of cardinality
`semWidth S`. -/
theorem exists_dependsOnSet_card_eq_semWidth {S : Set (V → Bool)}
    (h : ∃ U : Finset V, DependsOnSet S U) :
    ∃ U : Finset V, #U = semWidth S ∧ DependsOnSet S U := by
  obtain ⟨U, hU⟩ := h
  have hne : ({k : ℕ | ∃ U : Finset V, #U = k ∧ DependsOnSet S U}).Nonempty :=
    ⟨#U, U, rfl, hU⟩
  exact Nat.sInf_mem hne

/-- If `S` depends on some finite set of size at most `w`, then `S` depends on some `U` with
`#U ≤ w`. -/
theorem exists_dependsOnSet_card_le {S : Set (V → Bool)} {w : ℕ}
    (hfin : ∃ U : Finset V, DependsOnSet S U) (hw : semWidth S ≤ w) :
    ∃ U : Finset V, #U ≤ w ∧ DependsOnSet S U := by
  obtain ⟨U, hcard, hU⟩ := exists_dependsOnSet_card_eq_semWidth hfin
  exact ⟨U, hcard ▸ hw, hU⟩

/-- `semWidth ∅ = 0`. -/
@[simp] theorem semWidth_empty : semWidth (∅ : Set (V → Bool)) = 0 :=
  Nat.eq_zero_of_le_zero (semWidth_le_of_dependsOnSet dependsOnSet_empty)

/-- `semWidth Set.univ = 0`. -/
@[simp] theorem semWidth_univ : semWidth (Set.univ : Set (V → Bool)) = 0 :=
  Nat.eq_zero_of_le_zero (semWidth_le_of_dependsOnSet dependsOnSet_univ)

/-- A non-tautologous clause `c` has `c.width ≤ #U` whenever `clauseModels c` depends on `U`. -/
theorem clause_width_le_of_dependsOnSet [DecidableEq V] {c : Clause V} {U : Finset V}
    (hU : DependsOnSet (clauseModels c) U) (hnontaut : clauseModels c ≠ Set.univ) :
    c.width ≤ #U := by
  classical
  have hex : ∃ σ₀ : V → Bool, c.eval σ₀ = false := by
    by_contra! hall
    apply hnontaut
    ext σ
    simp only [clauseModels, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Bool.eq_true_of_not_eq_false (hall σ)
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hfalse : ∀ l ∈ c, σ₀ l.1 ≠ l.2 := by
    intro l hl heq
    have htrue : c.eval σ₀ = true := (Clause.eval_eq_true_iff σ₀ c).2 ⟨l, hl, heq⟩
    rw [hσ₀] at htrue
    exact Bool.false_ne_true htrue
  have hmem : ∀ l ∈ c, l.1 ∈ U := by
    intro l hl
    by_contra hnot
    let τ := Function.update σ₀ l.1 l.2
    have hagree : ∀ v ∈ U, σ₀ v = τ v := fun v hv => by
      have hne : v ≠ l.1 := fun h => hnot (h ▸ hv)
      exact (Function.update_of_ne hne l.2 σ₀).symm
    have hτ : τ ∈ clauseModels c := by
      simp only [clauseModels, Set.mem_ofPred_eq, Clause.eval_eq_true_iff]
      exact ⟨l, hl, Function.update_self l.1 l.2 σ₀⟩
    have hσ₀' : σ₀ ∈ clauseModels c := (hU σ₀ τ hagree).2 hτ
    simp only [clauseModels, Set.mem_ofPred_eq] at hσ₀'
    rw [hσ₀] at hσ₀'
    exact Bool.false_ne_true hσ₀'
  refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => hmem l (List.mem_toFinset.1 hl)) ?_
  rintro ⟨v, b₁⟩ hl₁ ⟨_, b₂⟩ hl₂ (rfl : v = _)
  have h₁ := hfalse (v, b₁) (List.mem_toFinset.1 hl₁)
  have h₂ := hfalse (v, b₂) (List.mem_toFinset.1 hl₂)
  cases hσv : σ₀ v <;> cases b₁ <;> cases b₂ <;> simp_all

/-- For any non-tautologous clause `c`, `c.width = semWidth (clauseModels c)`. -/
theorem clause_width_eq_semWidth [DecidableEq V] {c : Clause V}
    (hnontaut : clauseModels c ≠ Set.univ) :
    c.width = semWidth (clauseModels c) := by
  apply le_antisymm
  · obtain ⟨U, hcard, hU⟩ :=
      exists_dependsOnSet_card_eq_semWidth ⟨_, dependsOnSet_clauseModels c⟩
    exact (clause_width_le_of_dependsOnSet hU hnontaut).trans_eq hcard
  · exact (semWidth_le_of_dependsOnSet (dependsOnSet_clauseModels c)).trans Finset.card_image_le

/-! ### Arity-`c` semantic derivations -/

/-- An **arity-`c` semantic derivation** from a family of initial sets `init`:
each line `T j` is either in `init` or contains the intersection of at most `c` earlier lines
(note that an empty premise list yields `Set.univ ⊆ T j`, i.e. `T j = Set.univ`). -/
@[expose] def IsAritySemanticDerivation {W : Type*} {s : ℕ} (c : ℕ) (init : Set (Set W))
    (T : Fin s → Set W) : Prop :=
  ∀ j : Fin s, T j ∈ init ∨
    ∃ P : Finset (Fin s), #P ≤ c ∧ (∀ i ∈ P, i < j) ∧ (⋂ i ∈ P, T i) ⊆ T j

/-- An **arity-`c` semantic refutation** from `init` is an arity-`c` semantic derivation containing
the empty set `∅`. -/
@[expose] def IsAritySemanticRefutation {W : Type*} {s : ℕ} (c : ℕ) (init : Set (Set W))
    (T : Fin s → Set W) : Prop :=
  IsAritySemanticDerivation c init T ∧ ∃ j : Fin s, T j = ∅

/-- Every binary semantic derivation (`Cslib.Logic.PL.IsSemanticDerivation`) is an arity-2
semantic derivation. -/
theorem isAritySemanticDerivation_of_isSemanticDerivation {W : Type*} {s : ℕ}
    {init : Set (Set W)} {T : Fin s → Set W} (h : IsSemanticDerivation init T) :
    IsAritySemanticDerivation 2 init T := by
  intro j
  rcases h j with hinit | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · exact Or.inl hinit
  · refine Or.inr ⟨∅, by simp, by simp, ?_⟩
    simp [huniv]
  · refine Or.inr ⟨{i₁, i₂}, Finset.card_le_two, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h₁
      · exact Finset.mem_singleton.1 hi ▸ h₂
    · intro w hw
      refine hsub ⟨?_, ?_⟩
      · exact Set.mem_iInter₂.1 hw i₁ (Finset.mem_insert_self _ _)
      · exact Set.mem_iInter₂.1 hw i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Every binary semantic refutation (`Cslib.Logic.PL.IsSemanticRefutation`) is an arity-2
semantic refutation. -/
theorem isAritySemanticRefutation_of_isSemanticRefutation {W : Type*} {s : ℕ}
    {init : Set (Set W)} {T : Fin s → Set W} (h : IsSemanticRefutation init T) :
    IsAritySemanticRefutation 2 init T :=
  ⟨isAritySemanticDerivation_of_isSemanticDerivation h.1, h.2⟩

/-- Soundness of arity-`c` semantic derivations: every point in all initial sets lies in every
line. -/
theorem IsAritySemanticDerivation.mem_of_forall_mem {W : Type*} {s c : ℕ}
    {init : Set (Set W)} {T : Fin s → Set W} (h : IsAritySemanticDerivation c init T)
    {w : W} (hw : ∀ S ∈ init, w ∈ S) (j : Fin s) : w ∈ T j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases h j with hinit | ⟨P, -, hlt, hsub⟩
    · exact hw _ hinit
    · exact hsub (Set.mem_iInter₂.2 fun i hi => ih i (hlt i hi))

/-- **Resolution width simulation of semantic refutations**: If `T` is an arity-`c` semantic
refutation of a CNF `F` in which every
line depends on at most `w` variables, then `F` has a resolution refutation of width at most
`c * w`. -/
theorem exists_resolution_refutation_of_semantic [DecidableEq V] {s c w : ℕ} {F : CNF V}
    {T : Fin s → Set (V → Bool)}
    (href : IsAritySemanticRefutation c (cnfModels F) T)
    (hwidth : ∀ j : Fin s, ∃ U : Finset V, #U ≤ w ∧ DependsOnSet (T j) U) :
    F.RefutableInWidth (c * w) := by
  classical
  let F' : CNF V := F.filter fun cl =>
    decide (cl.width ≤ w ∧ clauseModels cl ≠ Set.univ)
  have hsub : F' ⊆ F := fun cl hcl => (List.mem_filter.1 hcl).1
  suffices hF' : F'.RefutableInWidth (c * w) by
    obtain ⟨ls, hproof, hnil, hlw⟩ := hF'
    exact ⟨ls, hproof.mono hsub, hnil, hlw⟩
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · obtain ⟨j₀, hj₀⟩ := href.2
    have hmem : (∅ : Set (V → Bool)) ∈ cnfModels F := by
      rcases href.1 j₀ with hinit | ⟨P, hP, -, hinc⟩
      · exact hj₀ ▸ hinit
      · have hPe : P = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hP)
        subst hPe
        simp [hj₀] at hinc
    obtain ⟨cl, hclF, hclEq⟩ := hmem
    have hclNil : cl = [] := by
      by_contra hne
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cl hne
      let σ : V → Bool := fun v => if v = l.1 then l.2 else false
      have hsat : σ ∈ clauseModels cl := by
        simp only [clauseModels, Set.mem_ofPred_eq, Clause.eval_eq_true_iff]
        exact ⟨l, hl, by simp [σ]⟩
      rw [← hclEq] at hsat
      exact hsat
    subst hclNil
    have hmem' : ([] : Clause V) ∈ F' := List.mem_filter.2 ⟨hclF, by
      simp only [Clause.width_nil, Nat.zero_le, true_and, decide_eq_true_eq]
      intro h
      have : (fun _ : V => false) ∈ clauseModels ([] : Clause V) := h.symm ▸ Set.mem_univ _
      simp [clauseModels] at this⟩
    exact ⟨[[]], CNF.IsProof.nil.mem hmem', List.mem_cons_self, by simp⟩
  have hne_succ : ∀ cl ∈ F', cl.width ≠ c * w + 1 := by
    intro cl hcl
    have hle : cl.width ≤ w := (of_decide_eq_true (List.mem_filter.1 hcl).2).1
    have hwm : w ≤ c * w := Nat.le_mul_of_pos_left w hcpos
    omega
  by_contra hnotref
  let S : CNF.DuplicatorStrategy F' (c * w + 1) :=
    CNF.DuplicatorStrategy.ofNotRefutableInWidth hne_succ hnotref
  choose U hUcard hUdep using hwidth
  have hline : ∀ j : Fin s, ∀ σ d, S.Mem σ d → U j ⊆ d → σ ∈ T j := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro σ d hmem hUd
      rcases href.1 j with hinit | ⟨P, hPcard, hPlt, hPsub⟩
      · obtain ⟨cl, hclF, hclEq⟩ := hinit
        by_cases htaut : clauseModels cl = Set.univ
        · rw [hclEq, htaut]
          exact Set.mem_univ _
        · have hclw : cl.width ≤ w := by
            have hdep' : DependsOnSet (clauseModels cl) (U j) := hclEq ▸ hUdep j
            exact (clause_width_le_of_dependsOnSet hdep' htaut).trans (hUcard j)
          have hclF' : cl ∈ F' :=
            List.mem_filter.2 ⟨hclF, decide_eq_true ⟨hclw, htaut⟩⟩
          by_contra hnot
          rw [hclEq] at hnot
          have hfalse : cl.eval σ = false := Bool.eq_false_iff.2 hnot
          have hvarU : ∀ l ∈ cl, l.1 ∈ U j := by
            intro l hl
            by_contra hnotU
            let τ := Function.update σ l.1 l.2
            have hagree : ∀ v ∈ U j, σ v = τ v := fun v hv => by
              have hne : v ≠ l.1 := fun h => hnotU (h ▸ hv)
              exact (Function.update_of_ne hne l.2 σ).symm
            have hτ : τ ∈ clauseModels cl := by
              simp only [clauseModels, Set.mem_ofPred_eq, Clause.eval_eq_true_iff]
              exact ⟨l, hl, Function.update_self l.1 l.2 σ⟩
            have hσ : σ ∈ clauseModels cl := (hclEq ▸ hUdep j) σ τ hagree |>.2 hτ
            exact hnot hσ
          have hfals : CNF.Falsifies σ (U j) cl := by
            intro l hl
            refine ⟨hvarU l hl, ?_⟩
            intro heq
            have : cl.eval σ = true := (Clause.eval_eq_true_iff σ cl).2 ⟨l, hl, heq⟩
            rw [hfalse] at this
            exact Bool.false_ne_true this
          exact S.not_falsifies (S.restrict hmem hUd) cl hclF' hfals
      · let W : Finset V := P.biUnion U
        have hWcard : #W ≤ c * w := by
          calc #W ≤ ∑ i ∈ P, #(U i) := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ P, w := Finset.sum_le_sum fun i _ => hUcard i
            _ = #P * w := by simp
            _ ≤ c * w := Nat.mul_le_mul_right w hPcard
        let d₀ : Finset V := U j ∩ W
        have hd₀sub : d₀ ⊆ d := Finset.inter_subset_left.trans hUd
        have hd₀sdiff : #d₀ + #(W \ d₀) ≤ c * w + 1 := by
          have hcard : #(W \ d₀) + #d₀ = #W :=
            Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
          omega
        obtain ⟨τ, hτmem, hτag⟩ :=
          S.exists_extend_union (S.restrict hmem hd₀sub) (W \ d₀) hd₀sdiff
        have hunion : d₀ ∪ (W \ d₀) = W := Finset.union_sdiff_of_subset Finset.inter_subset_right
        rw [hunion] at hτmem
        let γ : V → Bool := fun v => if v ∈ W then τ v else σ v
        have hγP : γ ∈ ⋂ i ∈ P, T i := by
          refine Set.mem_iInter₂.2 fun i hi => ?_
          have hUiW : U i ⊆ W := Finset.subset_biUnion_of_mem U hi
          have hτi : τ ∈ T i := ih i (hPlt i hi) τ W hτmem hUiW
          exact (hUdep i τ γ fun v hv => by simp [γ, hUiW hv]).1 hτi
        have hγj : γ ∈ T j := hPsub hγP
        have hγσ : ∀ v ∈ U j, σ v = γ v := by
          intro v hv
          by_cases hvW : v ∈ W
          · simp only [γ, hvW, ↓reduceIte]
            exact (hτag v (Finset.mem_inter.2 ⟨hv, hvW⟩)).symm
          · simp [γ, hvW]
        exact (hUdep j σ γ hγσ).2 hγj
  obtain ⟨j₀, hj₀⟩ := href.2
  obtain ⟨σ, d, hσ⟩ := S.nonempty
  have hU0 : #(U j₀) ≤ c * w + 1 := by
    have := hUcard j₀
    have := Nat.le_mul_of_pos_left w hcpos
    omega
  obtain ⟨τ, hτmem, -⟩ :=
    S.exists_extend_union (S.restrict hσ (Finset.empty_subset d)) (U j₀) (by simpa using hU0)
  rw [Finset.empty_union] at hτmem
  exact absurd (hline j₀ τ (U j₀) hτmem (Finset.Subset.refl _)) (by simp [hj₀])

end SemanticWidth

end CslibFrontier.Logics.Propositional.Resolution
