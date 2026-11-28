module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.AffineEq

import Mathlib.Tactic.Abel

/-!
# Parity Resolution Proof Systems and Equivalences

Formalization of the parity resolution proof system `Res(⊕)` and three polynomially equivalent
presentations (both DAG and tree-like): Resolution + Weakening, Addition + Change-of-Basis, and
Affine Resolution, together with variable usage, isolation, and subspace-level addition proofs.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.LinearClause.Uses`,
  `CslibFrontier.Logics.Propositional.ResParity.LinearClause.Isolates`
* `CslibFrontier.Logics.Propositional.ResParity.ResolutionStep`,
  `CslibFrontier.Logics.Propositional.ResParity.WeakeningStep`,
  `CslibFrontier.Logics.Propositional.ResParity.AdditionStep`,
  `CslibFrontier.Logics.Propositional.ResParity.ChangeOfBasisStep`,
  `CslibFrontier.Logics.Propositional.ResParity.AffResStep`
* `CslibFrontier.Logics.Propositional.ResParity.ResWeakProof`,
  `CslibFrontier.Logics.Propositional.ResParity.AddCoBProof`,
  `CslibFrontier.Logics.Propositional.ResParity.AffResProof`,
  `CslibFrontier.Logics.Propositional.ResParity.SubspaceResProof` (and tree-like counterparts)

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.prop_aff_res`: derivation of affine resolution
  from isolation and addition.
* `CslibFrontier.Logics.Propositional.ResParity.thm_res_parity_addCoB_to_resWeak`,
  `CslibFrontier.Logics.Propositional.ResParity.thm_res_parity_resWeak_to_addCoB` (and tree-like
  versions): polynomial equivalence of Resolution + Weakening and Addition + Change-of-Basis.
* `CslibFrontier.Logics.Propositional.ResParity.resWeak_to_affRes`,
  `CslibFrontier.Logics.Propositional.ResParity.affRes_to_addCoB`: polynomial equivalence with
  Affine Resolution.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

variable {V : Type*} [Fintype V]

/-! ### Usage and Isolation -/

/-- A linear clause `C` *uses* `f` with respect to a subspace `U` if `neg(C) ≤ span(U, f)` or
`neg(C) ≤ span(U, f + 1)`, while `neg(C) ≰ U`. -/
def LinearClause.Uses (U : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V)
    (C : LinearClause V) : Prop :=
  (C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f} ∨
    C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse}) ∧
  ¬ C.linneg ≤ U

/-- Changing basis of `C` into `C' ∨ g` *isolates* the extra equation with respect to `U` when
`C ≡ C' ∨ g` (equivalently `neg(C) = span(neg(C'), g + 1)`) and `neg(C') ≤ U`. -/
def LinearClause.Isolates (U : Submodule (ZMod 2) (AffineEq V))
    (C C' : LinearClause V) (g : AffineEq V) : Prop :=
  C.linneg = C'.linneg ⊔ Submodule.span (ZMod 2) {g + AffineEq.eqFalse} ∧ C'.linneg ≤ U

/-- Characterization of `LinearClause.Isolates`. -/
theorem LinearClause.isolates_iff (U : Submodule (ZMod 2) (AffineEq V))
    (C C' : LinearClause V) (g : AffineEq V) :
    LinearClause.Isolates U C C' g ↔
      C.linneg = C'.linneg ⊔ Submodule.span (ZMod 2) {g + AffineEq.eqFalse} ∧ C'.linneg ≤ U :=
  Iff.rfl

/-- If `C.linneg ≤ U ⊔ span {f}` and `¬ C.linneg ≤ U`, then `f ∉ U`. -/
theorem notMem_of_linneg_le_sup_not_le {U : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    {C : LinearClause V} (hle : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f})
    (hnle : ¬ C.linneg ≤ U) : f ∉ U := by
  intro hfU
  apply hnle
  intro x hx
  rcases mem_sup_span_singleton_iff.mp (hle hx) with h | h
  · exact h
  · have := U.add_mem h hfU
    simpa using this

/-- Existence of isolation: if `C.linneg ≤ U ⊔ span {f}` and
`¬ C.linneg ≤ U`, then there exist `C'` and `g` isolating `f` in `C` with respect to `U`, with
`g + eqFalse = u + f` for some `u ∈ U`. -/
theorem exists_isolation {U : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    {C : LinearClause V} (hle : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f})
    (hnle : ¬ C.linneg ≤ U) :
    ∃ (C' : LinearClause V) (g : AffineEq V),
      C.Isolates U C' g ∧ ∃ u ∈ U, g + AffineEq.eqFalse = u + f := by
  have hex : ∃ a ∈ C.linneg, a ∉ U := by
    by_contra hall
    push Not at hall
    exact hnle hall
  obtain ⟨a, haC, haU⟩ := hex
  have haf : a + f ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hle haC) with h | h
    · exact (haU h).elim
    · exact h
  let W : Submodule (ZMod 2) (AffineEq V) := C.linneg ⊓ U
  have hWcons : AffineEq.eqFalse ∉ W := fun h ↦ C.linneg_consistent h.1
  let C' := LinearClause.ofSubspace W hWcons
  let g := a + AffineEq.eqFalse
  refine ⟨C', g, ⟨?_, ?_⟩, a + f, haf, ?_⟩
  · apply le_antisymm
    · intro x hxC
      rcases mem_sup_span_singleton_iff.mp (hle hxC) with hxU | hxfU
      · exact Submodule.mem_sup_left
          (by simp only [C', LinearClause.ofSubspace_linneg]; exact ⟨hxC, hxU⟩)
      · have hxaU : x + a ∈ U := by
          have hsum := U.add_mem hxfU haf
          have heq : (x + f) + (a + f) = x + a := by
            calc (x + f) + (a + f) = (x + a) + (f + f) := by abel
              _ = x + a := by simp
          rwa [heq] at hsum
        have hxaC : x + a ∈ C.linneg := C.linneg.add_mem hxC haC
        have hxaW : x + a ∈ C'.linneg := by
          simp only [C', LinearClause.ofSubspace_linneg]
          exact ⟨hxaC, hxaU⟩
        rw [mem_sup_span_singleton_iff]
        right
        simpa [g] using hxaW
    · apply sup_le
      · simp only [C', LinearClause.ofSubspace_linneg]
        exact inf_le_left
      · rw [Submodule.span_singleton_le_iff_mem]
        simpa [g] using haC
  · simp only [C', LinearClause.ofSubspace_linneg]
    exact inf_le_right
  · simp [g, add_assoc]

/-- Any isolation `C ≡ C' ∨ g` with `C.linneg ≤ U ⊔ span {f}` and `¬ C.linneg ≤ U` satisfies
`g + eqFalse = u + f` for some `u ∈ U`. -/
theorem isolation_decompose {U : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    {C C' : LinearClause V} {g : AffineEq V}
    (hle : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f}) (hnle : ¬ C.linneg ≤ U)
    (hiso : C.Isolates U C' g) :
    ∃ u ∈ U, g + AffineEq.eqFalse = u + f := by
  have hgC : g + AffineEq.eqFalse ∈ C.linneg := by
    rw [hiso.1]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hgU : g + AffineEq.eqFalse ∉ U := by
    intro hmem
    apply hnle
    rw [hiso.1]
    exact sup_le hiso.2 ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
  rcases mem_sup_span_singleton_iff.mp (hle hgC) with h | h
  · exact (hgU h).elim
  · exact ⟨g + AffineEq.eqFalse + f, h, by simp⟩

/-- Explicit equation-list isolation construction: given a clause `C`
using `f` on the positive side (`C.linneg ≤ U ⊔ span {f}`, `¬ C.linneg ≤ U`), isolating `f`
from the explicit equations `C.eqs` produces `C'` and `g` with `C.Isolates U C' g` directly. -/
theorem exists_explicit_isolation {U : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V}
    {C : LinearClause V} (hle : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f})
    (hnle : ¬ C.linneg ≤ U) :
    ∃ (C' : LinearClause V) (g : AffineEq V),
      g ∈ C.eqs ∧ C.Isolates U C' g ∧
      ∀ e ∈ C'.eqs, e ∈ C.eqs ∨ ∃ d ∈ C.eqs, e = d + g + AffineEq.eqFalse := by
  classical
  have hex : ∃ g ∈ C.eqs, g + AffineEq.eqFalse ∉ U := by
    by_contra hall
    push Not at hall
    exact hnle (LinearClause.linneg_le_iff.mpr hall)
  obtain ⟨g, hgC, hgU⟩ := hex
  have hgf : (g + AffineEq.eqFalse) + f ∈ U := by
    rcases mem_sup_span_singleton_iff.mp (hle (LinearClause.add_eqFalse_mem_linneg hgC)) with
      h | h
    · exact (hgU h).elim
    · exact h
  let eqs' : List (AffineEq V) :=
    C.eqs.map fun e ↦ if e + AffineEq.eqFalse ∈ U then e else e + g + AffineEq.eqFalse
  have hmem_le_C :
      Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ eqs'}) ≤ C.linneg := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only [eqs', Set.mem_ofPred_eq, List.mem_map] at he
    rcases he with ⟨d, hd, rfl⟩
    by_cases hdU : d + AffineEq.eqFalse ∈ U
    · simp only [hdU, ↓reduceIte]
      exact LinearClause.add_eqFalse_mem_linneg hd
    · simp only [hdU, ↓reduceIte]
      have h1 := LinearClause.add_eqFalse_mem_linneg hd
      have h2 := LinearClause.add_eqFalse_mem_linneg hgC
      have hsum : (d + g + AffineEq.eqFalse) + AffineEq.eqFalse =
          (d + AffineEq.eqFalse) + (g + AffineEq.eqFalse) := by
        calc (d + g + AffineEq.eqFalse) + AffineEq.eqFalse
            = d + g + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
          _ = (d + AffineEq.eqFalse) + (g + AffineEq.eqFalse) := by abel
      rw [hsum]
      exact C.linneg.add_mem h1 h2
  have hcons' : AffineEq.eqFalse ∉
      Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ eqs'}) :=
    fun h ↦ C.linneg_consistent (hmem_le_C h)
  let C' := LinearClause.ofList eqs' hcons'
  refine ⟨C', g, hgC, ⟨?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [LinearClause.linneg_le_iff]
      intro d hd
      by_cases hdU : d + AffineEq.eqFalse ∈ U
      · apply Submodule.mem_sup_left
        apply LinearClause.add_eqFalse_mem_linneg
        simp only [C', LinearClause.ofList_eqs, eqs', List.mem_map]
        exact ⟨d, hd, by simp [hdU]⟩
      · rw [mem_sup_span_singleton_iff]
        right
        have hmemC' : (d + g + AffineEq.eqFalse) ∈ C'.eqs := by
          simp only [C', LinearClause.ofList_eqs, eqs', List.mem_map]
          exact ⟨d, hd, by simp [hdU]⟩
        have hlin := LinearClause.add_eqFalse_mem_linneg hmemC'
        have heq : (d + AffineEq.eqFalse) + (g + AffineEq.eqFalse) =
            (d + g + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
        rwa [heq]
    · exact sup_le (by simpa only [C', LinearClause.ofList_linneg] using hmem_le_C)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearClause.add_eqFalse_mem_linneg hgC))
  · rw [LinearClause.linneg_le_iff]
    intro e he
    simp only [C', LinearClause.ofList_eqs, eqs', List.mem_map] at he
    rcases he with ⟨d, hd, rfl⟩
    by_cases hdU : d + AffineEq.eqFalse ∈ U
    · simp [hdU]
    · simp only [hdU, ↓reduceIte]
      have hdf : (d + AffineEq.eqFalse) + f ∈ U := by
        rcases mem_sup_span_singleton_iff.mp
          (hle (LinearClause.add_eqFalse_mem_linneg hd)) with h | h
        · exact (hdU h).elim
        · exact h
      have hsum := U.add_mem hdf hgf
      have heq : (d + AffineEq.eqFalse + f) + (g + AffineEq.eqFalse + f) =
          (d + g + AffineEq.eqFalse) + AffineEq.eqFalse := by
        calc (d + AffineEq.eqFalse + f) + (g + AffineEq.eqFalse + f)
            = d + g + (AffineEq.eqFalse + AffineEq.eqFalse) + (f + f) := by abel
          _ = d + g := by simp
          _ = (d + g + AffineEq.eqFalse) + AffineEq.eqFalse := by simp
      rwa [heq] at hsum
  · intro e he
    simp only [C', LinearClause.ofList_eqs, eqs', List.mem_map] at he
    rcases he with ⟨d, hd, rfl⟩
    by_cases hdU : d + AffineEq.eqFalse ∈ U
    · left; simpa [hdU] using hd
    · right; exact ⟨d, hd, by simp [hdU]⟩

/-! ### Inference Rules: Resolution/Weakening, Addition/Change-of-Basis, Affine Resolution -/

/-- The **resolution** inference rule of `Res(⊕)`: from `C₁ = R₁ ∨ f` and
`C₂ = R₂ ∨ (f + 1)`, deduce `C = R₁ ∨ R₂` (as a non-tautological clause). -/
def ResolutionStep (C₁ C₂ C : LinearClause V) : Prop :=
  ∃ (f : AffineEq V) (R₁ R₂ : List (AffineEq V)),
    C₁.eqs.Perm (f :: R₁) ∧ C₂.eqs.Perm ((f + AffineEq.eqFalse) :: R₂) ∧
    C.eqs.Perm (R₁ ++ R₂)

/-- The **weakening** inference rule of `Res(⊕)`: from `C`, deduce `D`
with `C ⇒ D` (equivalently `neg(C) ≤ neg(D)`). -/
def WeakeningStep (C D : LinearClause V) : Prop :=
  C.Entails D

/-- The **addition** inference rule: from `C₁ = R₁ ∨ f` and `C₂ = R₂ ∨ g`,
deduce `C = R₁ ∨ R₂ ∨ (f + g)` (as a non-tautological clause). -/
def AdditionStep (C₁ C₂ C : LinearClause V) : Prop :=
  ∃ (f g : AffineEq V) (R₁ R₂ : List (AffineEq V)),
    C₁.eqs.Perm (f :: R₁) ∧ C₂.eqs.Perm (g :: R₂) ∧
    C.eqs.Perm ((f + g) :: (R₁ ++ R₂))

/-- Characterization of `AdditionStep`. -/
theorem additionStep_iff (C₁ C₂ C : LinearClause V) :
    AdditionStep C₁ C₂ C ↔
      ∃ (f g : AffineEq V) (R₁ R₂ : List (AffineEq V)),
        C₁.eqs.Perm (f :: R₁) ∧ C₂.eqs.Perm (g :: R₂) ∧
        C.eqs.Perm ((f + g) :: (R₁ ++ R₂)) := Iff.rfl

/-- The **change-of-basis** inference rule: from `C`, deduce `D` with
`C ≡ D` (equivalently `neg(C) = neg(D)`). -/
def ChangeOfBasisStep (C D : LinearClause V) : Prop :=
  C.Equiv D

/-- Characterization of `ChangeOfBasisStep`. -/
theorem changeOfBasisStep_iff (C D : LinearClause V) :
    ChangeOfBasisStep C D ↔ C.Equiv D := Iff.rfl

/-- The **affine resolution** inference rule: applicable to
`C` and `D` when there exist a consistent subspace `U` and equation `f` such that `C` and `D` use
`f` on opposite sides, deriving any clause `E` with `neg(E) = span(neg(C), neg(D), 1) ∩ U`. -/
def AffResStep (C D E : LinearClause V) : Prop :=
  ∃ (U : Submodule (ZMod 2) (AffineEq V)) (f : AffineEq V),
    AffineEq.eqFalse ∉ U ∧
    ((C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f} ∧
      D.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse}) ∨
     (C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ∧
      D.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f})) ∧
    ¬ C.linneg ≤ U ∧ ¬ D.linneg ≤ U ∧
    E.linneg = (C.linneg ⊔ D.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓ U

/-- Soundness of resolution. -/
theorem ResolutionStep.sound {C₁ C₂ C : LinearClause V} (h : ResolutionStep C₁ C₂ C)
    {x : V → ZMod 2} (h₁ : C₁.eval x) (h₂ : C₂.eval x) : C.eval x := by
  rcases h with ⟨f, R₁, R₂, hp₁, hp₂, hp⟩
  rcases (LinearClause.eval_iff x C₁).mp h₁ with ⟨e₁, he₁, he₁x⟩
  rcases (LinearClause.eval_iff x C₂).mp h₂ with ⟨e₂, he₂, he₂x⟩
  rw [hp₁.mem_iff, List.mem_cons] at he₁
  rw [hp₂.mem_iff, List.mem_cons] at he₂
  rw [LinearClause.eval_iff]
  rcases he₁ with rfl | he₁R
  · rcases he₂ with rfl | he₂R
    · exact ((AffineEq.eval_add_eqFalse x e₁).mp he₂x he₁x).elim
    · exact ⟨e₂, hp.mem_iff.mpr (List.mem_append_right R₁ he₂R), he₂x⟩
  · exact ⟨e₁, hp.mem_iff.mpr (List.mem_append_left R₂ he₁R), he₁x⟩

/-- Soundness of addition. -/
theorem AdditionStep.sound {C₁ C₂ C : LinearClause V} (h : AdditionStep C₁ C₂ C)
    {x : V → ZMod 2} (h₁ : C₁.eval x) (h₂ : C₂.eval x) : C.eval x := by
  rcases h with ⟨f, g, R₁, R₂, hp₁, hp₂, hp⟩
  rcases (LinearClause.eval_iff x C₁).mp h₁ with ⟨e₁, he₁, he₁x⟩
  rcases (LinearClause.eval_iff x C₂).mp h₂ with ⟨e₂, he₂, he₂x⟩
  rw [hp₁.mem_iff, List.mem_cons] at he₁
  rw [hp₂.mem_iff, List.mem_cons] at he₂
  rw [LinearClause.eval_iff]
  rcases he₁ with rfl | he₁R
  · rcases he₂ with rfl | he₂R
    · exact ⟨e₁ + e₂, hp.mem_iff.mpr (List.mem_cons_self ..),
        AffineEq.eval_add_of_eval he₁x he₂x⟩
    · exact ⟨e₂, hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right R₁ he₂R)), he₂x⟩
  · exact ⟨e₁, hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left R₂ he₁R)), he₁x⟩

/-- The result of affine resolution may be
obtained by isolating `f` to get `C ≡ C' ∨ g` and `D ≡ D' ∨ h` with `neg(C'), neg(D') ≤ U`, and
taking `C' ∨ D' ∨ (g + h)`. That is,
`span(neg(C'), neg(D'), g + h + 1) = span(neg(C), neg(D), 1) ∩ U`. -/
theorem prop_aff_res {U : Submodule (ZMod 2) (AffineEq V)} (hU : AffineEq.eqFalse ∉ U)
    {f : AffineEq V} {C D C' D' : LinearClause V} {g h : AffineEq V}
    (hCle : C.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f}) (hCnle : ¬ C.linneg ≤ U)
    (hDle : D.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse}) (hDnle : ¬ D.linneg ≤ U)
    (hCiso : C.Isolates U C' g) (hDiso : D.Isolates U D' h) :
    C'.linneg ⊔ D'.linneg ⊔ Submodule.span (ZMod 2) {g + h + AffineEq.eqFalse} =
      (C.linneg ⊔ D.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓ U := by
  obtain ⟨u, huU, hgu⟩ := isolation_decompose hCle hCnle hCiso
  obtain ⟨v, hvU, hhv⟩ := isolation_decompose hDle hDnle hDiso
  have hfU : f ∉ U := notMem_of_linneg_le_sup_not_le hCle hCnle
  have hf1U : f + AffineEq.eqFalse ∉ U := notMem_of_linneg_le_sup_not_le hDle hDnle
  have hgh_eq_uv : g + h + AffineEq.eqFalse = u + v := by
    have h1 : (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) = u + v + AffineEq.eqFalse := by
      rw [hgu, hhv]
      calc (u + f) + (v + (f + AffineEq.eqFalse))
          = u + v + (f + (f + AffineEq.eqFalse)) := by abel
        _ = u + v + AffineEq.eqFalse := by rw [AffineEq.add_add_cancel_left]
    have h2 : g + h = (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) := by
      calc g + h = g + (AffineEq.eqFalse + AffineEq.eqFalse) + h := by simp
        _ = (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) := by abel
    calc g + h + AffineEq.eqFalse
        = (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) + AffineEq.eqFalse := by rw [h2]
      _ = u + v + AffineEq.eqFalse + AffineEq.eqFalse := by rw [h1]
      _ = u + v := by simp
  apply le_antisymm
  · refine sup_le (sup_le ?_ ?_) ?_
    · exact le_inf (le_trans (hCiso.1 ▸ le_sup_left) (le_trans le_sup_left le_sup_left)) hCiso.2
    · exact le_inf (le_trans (hDiso.1 ▸ le_sup_left) (le_trans le_sup_right le_sup_left)) hDiso.2
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨?_, ?_⟩
      · have hgC : g + AffineEq.eqFalse ∈ C.linneg := by
          rw [hCiso.1]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have hhD : h + AffineEq.eqFalse ∈ D.linneg := by
          rw [hDiso.1]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have h1 : g + AffineEq.eqFalse ∈
            C.linneg ⊔ D.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse} :=
          Submodule.mem_sup_left (Submodule.mem_sup_left hgC)
        have h2 : h + AffineEq.eqFalse ∈
            C.linneg ⊔ D.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse} :=
          Submodule.mem_sup_left (Submodule.mem_sup_right hhD)
        have h3 : AffineEq.eqFalse ∈
            C.linneg ⊔ D.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse} :=
          Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have heq : g + h + AffineEq.eqFalse =
            (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) + AffineEq.eqFalse := by
          calc g + h + AffineEq.eqFalse
              = g + (AffineEq.eqFalse + AffineEq.eqFalse) + h + AffineEq.eqFalse := by simp
            _ = (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
      · rw [hgh_eq_uv]
        exact U.add_mem huU hvU
  · intro x ⟨hxSpan, hxU⟩
    rw [hCiso.1, hDiso.1] at hxSpan
    rcases Submodule.mem_sup.mp hxSpan with ⟨xy, hxy, z, hz, rfl⟩
    rcases Submodule.mem_sup.mp hxy with ⟨xc, hxc, xd, hxd, rfl⟩
    rcases Submodule.mem_sup.mp hxc with ⟨c, hc, c', hc', rfl⟩
    rcases Submodule.mem_sup.mp hxd with ⟨d, hd, d', hd', rfl⟩
    rw [Submodule.mem_span_singleton] at hc' hd' hz
    rcases hc' with ⟨α, rfl⟩
    rcases hd' with ⟨β, rfl⟩
    rcases hz with ⟨γ, rfl⟩
    have hcU : c ∈ U := hCiso.2 hc
    have hdU : d ∈ U := hDiso.2 hd
    have hrem :
        α • (g + AffineEq.eqFalse) + β • (h + AffineEq.eqFalse) + γ • AffineEq.eqFalse ∈ U := by
      have h1 := U.add_mem hxU (U.add_mem hcU hdU)
      have heq : c + α • (g + AffineEq.eqFalse) + (d + β • (h + AffineEq.eqFalse)) +
          γ • AffineEq.eqFalse + (c + d) =
          α • (g + AffineEq.eqFalse) + β • (h + AffineEq.eqFalse) + γ • AffineEq.eqFalse := by
        calc c + α • (g + AffineEq.eqFalse) + (d + β • (h + AffineEq.eqFalse)) +
              γ • AffineEq.eqFalse + (c + d)
            = (c + c) + (d + d) + (α • (g + AffineEq.eqFalse) + β • (h + AffineEq.eqFalse) +
                γ • AffineEq.eqFalse) := by abel
          _ = α • (g + AffineEq.eqFalse) + β • (h + AffineEq.eqFalse) + γ • AffineEq.eqFalse := by
              simp
      rwa [heq] at h1
    rw [hgu, hhv] at hrem
    have huvU : α • u + β • v ∈ U := U.add_mem (U.smul_mem α huU) (U.smul_mem β hvU)
    have hlin : (α + β) • f + (β + γ) • AffineEq.eqFalse ∈ U := by
      have h1 := U.add_mem hrem huvU
      have heq : α • (u + f) + β • (v + (f + AffineEq.eqFalse)) + γ • AffineEq.eqFalse +
          (α • u + β • v) = (α + β) • f + (β + γ) • AffineEq.eqFalse := by
        rw [smul_add, smul_add, smul_add, add_smul, add_smul]
        calc α • u + α • f + (β • v + (β • f + β • AffineEq.eqFalse)) + γ • AffineEq.eqFalse +
              (α • u + β • v)
            = (α • u + α • u) + (β • v + β • v) +
              (α • f + β • f + (β • AffineEq.eqFalse + γ • AffineEq.eqFalse)) := by abel
          _ = α • f + β • f + (β • AffineEq.eqFalse + γ • AffineEq.eqFalse) := by simp
      rwa [heq] at h1
    have hαβγ : α = β ∧ β = γ := by
      rcases AffineEq.zmod2_eq_zero_or_one (α + β) with hab | hab <;>
        rcases AffineEq.zmod2_eq_zero_or_one (β + γ) with hbc | hbc
      · have h1 : α = β := by
          rcases AffineEq.zmod2_eq_zero_or_one α with rfl | rfl <;>
            rcases AffineEq.zmod2_eq_zero_or_one β with rfl | rfl <;> simp_all
        have h2 : β = γ := by
          rcases AffineEq.zmod2_eq_zero_or_one β with rfl | rfl <;>
            rcases AffineEq.zmod2_eq_zero_or_one γ with rfl | rfl <;> simp_all
        exact ⟨h1, h2⟩
      · simp only [hab, hbc, zero_smul, one_smul, zero_add] at hlin
        exact (hU hlin).elim
      · simp only [hab, hbc, zero_smul, one_smul, add_zero] at hlin
        exact (hfU hlin).elim
      · simp only [hab, hbc, one_smul] at hlin
        exact (hf1U hlin).elim
    rcases hαβγ with ⟨rfl, rfl⟩
    have htarget : c + α • (g + AffineEq.eqFalse) + (d + α • (h + AffineEq.eqFalse)) +
        α • AffineEq.eqFalse = c + d + α • (g + h + AffineEq.eqFalse) := by
      have hgh' : g + h + AffineEq.eqFalse =
          (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) + AffineEq.eqFalse := by
        calc g + h + AffineEq.eqFalse
            = g + (AffineEq.eqFalse + AffineEq.eqFalse) + h + AffineEq.eqFalse := by simp
          _ = (g + AffineEq.eqFalse) + (h + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
      conv_rhs => rw [hgh', smul_add, smul_add]
      abel
    rw [htarget]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hc hd)
      (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _)))

/-- Soundness of affine resolution. -/
theorem AffResStep.sound {C D E : LinearClause V} (h : AffResStep C D E)
    {x : V → ZMod 2} (hC : C.eval x) (hD : D.eval x) : E.eval x := by
  rcases h with ⟨U, f, hU, hside, hCnle, hDnle, hE⟩
  suffices hsub : ∀ {C₁ D₁ : LinearClause V} {f₁ : AffineEq V},
      C₁.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f₁} → ¬ C₁.linneg ≤ U →
      D₁.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f₁ + AffineEq.eqFalse} → ¬ D₁.linneg ≤ U →
      E.linneg = (C₁.linneg ⊔ D₁.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓ U →
      C₁.eval x → D₁.eval x → E.eval x by
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsub h1 hCnle h2 hDnle hE hC hD
    · exact hsub h2 hDnle h1 hCnle (by rw [hE, sup_comm D.linneg C.linneg]) hD hC
  intro C₁ D₁ f₁ h1 h1n h2 h2n hEeq hC₁ hD₁
  obtain ⟨C', g, hCiso, _⟩ := exists_isolation h1 h1n
  obtain ⟨D', h, hDiso, _⟩ := exists_isolation h2 h2n
  have hlin := prop_aff_res hU h1 h1n h2 h2n hCiso hDiso
  have hEeq' : E.linneg =
      C'.linneg ⊔ D'.linneg ⊔ Submodule.span (ZMod 2) {g + h + AffineEq.eqFalse} :=
    hEeq.trans hlin.symm
  by_contra hnotE
  have hxE := (LinearClause.not_eval_iff_forall_linneg x E).mp hnotE
  rw [hEeq'] at hxE
  have hxC' : ∀ e ∈ C'.linneg, e.eval x :=
    fun e he ↦ hxE e (Submodule.mem_sup_left (Submodule.mem_sup_left he))
  have hxD' : ∀ e ∈ D'.linneg, e.eval x :=
    fun e he ↦ hxE e (Submodule.mem_sup_left (Submodule.mem_sup_right he))
  have hxgh : (g + h + AffineEq.eqFalse).eval x :=
    hxE _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hgx : g.eval x := by
    by_contra hng
    have hnotC₁ : ¬ C₁.eval x := by
      rw [LinearClause.not_eval_iff_forall_linneg, hCiso.1]
      intro e he
      rcases mem_sup_span_singleton_iff.mp he with heC' | heg
      · exact hxC' e heC'
      · have h1 := hxC' _ heg
        have h2 := (AffineEq.eval_add_eqFalse x g).mpr hng
        simpa using AffineEq.eval_add_of_eval h1 h2
    exact hnotC₁ hC₁
  have hhx : h.eval x := by
    by_contra hnh
    have hnotD₁ : ¬ D₁.eval x := by
      rw [LinearClause.not_eval_iff_forall_linneg, hDiso.1]
      intro e he
      rcases mem_sup_span_singleton_iff.mp he with heD' | heh
      · exact hxD' e heD'
      · have h1 := hxD' _ heh
        have h2 := (AffineEq.eval_add_eqFalse x h).mpr hnh
        simpa using AffineEq.eval_add_of_eval h1 h2
    exact hnotD₁ hD₁
  exact (AffineEq.eval_add_eqFalse x (g + h)).mp hxgh (AffineEq.eval_add_of_eval hgx hhx)

/-! ### Proof Objects: DAG Proofs and Tree-Like Proofs -/

/-- A DAG (line) proof in standard `Res(⊕)` (resolution + weakening), stored in reverse order so
that the latest line is at the head of the list. -/
inductive ResWeakProof (Δ : XNF V) : List (LinearClause V) → Prop
  | nil : ResWeakProof Δ []
  | hyp {ls : List (LinearClause V)} {C : LinearClause V} :
      ResWeakProof Δ ls → C ∈ Δ → ResWeakProof Δ (C :: ls)
  | resolve {ls : List (LinearClause V)} {C₁ C₂ C : LinearClause V} :
      ResWeakProof Δ ls → C₁ ∈ ls → C₂ ∈ ls → ResolutionStep C₁ C₂ C →
      ResWeakProof Δ (C :: ls)
  | weaken {ls : List (LinearClause V)} {C D : LinearClause V} :
      ResWeakProof Δ ls → C ∈ ls → WeakeningStep C D → ResWeakProof Δ (D :: ls)

/-- A tree-like derivation in standard `Res(⊕)` (resolution + weakening). -/
inductive ResWeakTree (Δ : XNF V) : LinearClause V → Type _
  | hyp {C : LinearClause V} : C ∈ Δ → ResWeakTree Δ C
  | resolve {C₁ C₂ C : LinearClause V} :
      ResWeakTree Δ C₁ → ResWeakTree Δ C₂ → ResolutionStep C₁ C₂ C → ResWeakTree Δ C
  | weaken {C D : LinearClause V} :
      ResWeakTree Δ C → WeakeningStep C D → ResWeakTree Δ D

/-- Number of nodes (lines) in a tree-like `Res(⊕)` derivation. -/
def ResWeakTree.size {Δ : XNF V} : {C : LinearClause V} → ResWeakTree Δ C → ℕ
  | _, .hyp _ => 1
  | _, .resolve t₁ t₂ _ => t₁.size + t₂.size + 1
  | _, .weaken t _ => t.size + 1

/-- A DAG (line) proof in the addition + change-of-basis ruleset, tracking the exact number of
addition steps `M` in the derivation. -/
inductive AddCoBProof (Δ : XNF V) : ℕ → List (LinearClause V) → Prop
  | nil : AddCoBProof Δ 0 []
  | hyp {M : ℕ} {ls : List (LinearClause V)} {C : LinearClause V} :
      AddCoBProof Δ M ls → C ∈ Δ → AddCoBProof Δ M (C :: ls)
  | add {M : ℕ} {ls : List (LinearClause V)} {C₁ C₂ C : LinearClause V} :
      AddCoBProof Δ M ls → C₁ ∈ ls → C₂ ∈ ls → AdditionStep C₁ C₂ C →
      AddCoBProof Δ (M + 1) (C :: ls)
  | cob {M : ℕ} {ls : List (LinearClause V)} {C D : LinearClause V} :
      AddCoBProof Δ M ls → C ∈ ls → ChangeOfBasisStep C D →
      AddCoBProof Δ M (D :: ls)

/-- A tree-like derivation in the addition + change-of-basis ruleset. -/
inductive AddCoBTree (Δ : XNF V) : LinearClause V → Type _
  | hyp {C : LinearClause V} : C ∈ Δ → AddCoBTree Δ C
  | add {C₁ C₂ C : LinearClause V} :
      AddCoBTree Δ C₁ → AddCoBTree Δ C₂ → AdditionStep C₁ C₂ C → AddCoBTree Δ C
  | cob {C D : LinearClause V} :
      AddCoBTree Δ C → ChangeOfBasisStep C D → AddCoBTree Δ D

/-- Number of nodes in a tree-like addition + change-of-basis derivation. -/
def AddCoBTree.size {Δ : XNF V} : {C : LinearClause V} → AddCoBTree Δ C → ℕ
  | _, .hyp _ => 1
  | _, .add t₁ t₂ _ => t₁.size + t₂.size + 1
  | _, .cob t _ => t.size + 1

/-- A DAG (line) proof using only the affine resolution rule. -/
inductive AffResProof (Δ : XNF V) : List (LinearClause V) → Prop
  | nil : AffResProof Δ []
  | hyp {ls : List (LinearClause V)} {C : LinearClause V} :
      AffResProof Δ ls → C ∈ Δ → AffResProof Δ (C :: ls)
  | affRes {ls : List (LinearClause V)} {C D E : LinearClause V} :
      AffResProof Δ ls → C ∈ ls → D ∈ ls → AffResStep C D E →
      AffResProof Δ (E :: ls)

/-- A tree-like derivation using only the affine resolution rule. -/
inductive AffResTree (Δ : XNF V) : LinearClause V → Type _
  | hyp {C : LinearClause V} : C ∈ Δ → AffResTree Δ C
  | affRes {C D E : LinearClause V} :
      AffResTree Δ C → AffResTree Δ D → AffResStep C D E → AffResTree Δ E

/-- Number of nodes in a tree-like affine resolution derivation. -/
def AffResTree.size {Δ : XNF V} : {C : LinearClause V} → AffResTree Δ C → ℕ
  | _, .hyp _ => 1
  | _, .affRes t₁ t₂ _ => t₁.size + t₂.size + 1

/-- Soundness of `ResWeakProof`. -/
theorem ResWeakProof.sound {Δ : XNF V} {ls : List (LinearClause V)} (h : ResWeakProof Δ ls)
    {x : V → ZMod 2} (hx : XNF.Satisfies x Δ) : ∀ C ∈ ls, C.eval x := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | hyp _ hC ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact (XNF.satisfies_iff x Δ).mp hx D hC
    · exact ih D hD'
  | resolve _ h1 h2 hstep ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact hstep.sound (ih _ h1) (ih _ h2)
    · exact ih D hD'
  | weaken _ h1 hstep ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact (LinearClause.entails_iff _ _).mp hstep x (ih _ h1)
    · exact ih D hD'

/-- Soundness of `AddCoBProof`. -/
theorem AddCoBProof.sound {Δ : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (h : AddCoBProof Δ M ls) {x : V → ZMod 2} (hx : XNF.Satisfies x Δ) :
    ∀ C ∈ ls, C.eval x := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | hyp _ hC ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact (XNF.satisfies_iff x Δ).mp hx D hC
    · exact ih D hD'
  | add _ h1 h2 hstep ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact hstep.sound (ih _ h1) (ih _ h2)
    · exact ih D hD'
  | cob _ h1 hstep ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ((LinearClause.equiv_iff _ _).mp hstep x).mp (ih _ h1)
    · exact ih D hD'

/-- Soundness of `AffResProof`. -/
theorem AffResProof.sound {Δ : XNF V} {ls : List (LinearClause V)} (h : AffResProof Δ ls)
    {x : V → ZMod 2} (hx : XNF.Satisfies x Δ) : ∀ C ∈ ls, C.eval x := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | hyp _ hC ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact (XNF.satisfies_iff x Δ).mp hx D hC
    · exact ih D hD'
  | affRes _ h1 h2 hstep ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact hstep.sound (ih _ h1) (ih _ h2)
    · exact ih D hD'

/-- Monotonicity of `AddCoBProof` under adding clauses to `Δ`. -/
theorem AddCoBProof.mono {Δ Δ' : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (h : AddCoBProof Δ M ls) (hsub : Δ ⊆ Δ') : AddCoBProof Δ' M ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hC ih => exact .hyp ih (hsub hC)
  | add _ h1 h2 hstep ih => exact .add ih h1 h2 hstep
  | cob _ h1 hstep ih => exact .cob ih h1 hstep

/-- Concatenating two `AddCoBProof`s adds their addition counts. -/
theorem AddCoBProof.append {Δ : XNF V} {M₁ M₂ : ℕ} {ls₁ ls₂ : List (LinearClause V)}
    (h₁ : AddCoBProof Δ M₁ ls₁) (h₂ : AddCoBProof Δ M₂ ls₂) :
    AddCoBProof Δ (M₁ + M₂) (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | hyp _ hC ih => exact .hyp ih hC
  | add _ h1 h2 hstep ih =>
    have hstep' : AddCoBProof Δ ((_ + M₂) + 1) (_ :: (_ ++ ls₂)) :=
      .add ih (List.mem_append_left ls₂ h1) (List.mem_append_left ls₂ h2) hstep
    simpa [Nat.add_right_comm] using hstep'
  | cob _ h1 hstep ih => exact .cob ih (List.mem_append_left ls₂ h1) hstep

/-! ### Polynomial Equivalence of `Res(⊕)` Proof Systems -/

/-- Helper: simulating a single addition step by at most one weakening + one resolution step,
strictly using non-tautological clauses. -/
private theorem simulate_add_step_nonTaut {C₁ C₂ C : LinearClause V}
    (hstep : AdditionStep C₁ C₂ C) :
    WeakeningStep C₂ C ∨
      ∃ W : LinearClause V, WeakeningStep C₁ W ∧ ResolutionStep W C₂ C := by
  rcases hstep with ⟨f, g, R₁, R₂, hp₁, hp₂, hp⟩
  let S₁ : Submodule (ZMod 2) (AffineEq V) :=
    Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₁})
  let S₂ : Submodule (ZMod 2) (AffineEq V) :=
    Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₂})
  have hC₁lin : C₁.linneg = Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ⊔ S₁ :=
    LinearClause.linneg_of_perm_cons hp₁
  have hC₂lin : C₂.linneg = Submodule.span (ZMod 2) {g + AffineEq.eqFalse} ⊔ S₂ :=
    LinearClause.linneg_of_perm_cons hp₂
  have hClin : C.linneg = Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} ⊔ (S₁ ⊔ S₂) :=
    LinearClause.linneg_of_perm_cons_append hp
  by_cases hgS₁ : g + AffineEq.eqFalse ∈ S₁
  · left
    rw [WeakeningStep, LinearClause.entails_iff_linneg_le, hC₂lin, hClin]
    refine sup_le ?_ (le_trans le_sup_right le_sup_right)
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.mem_sup_left hgS₁)
  · right
    have hWcons : AffineEq.eqFalse ∉
        Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) ''
            {e | e ∈ (g + AffineEq.eqFalse) :: (f + g) :: R₁}) := by
      intro hbot
      have hspan : Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) ''
            {e | e ∈ (g + AffineEq.eqFalse) :: (f + g) :: R₁}) =
          Submodule.span (ZMod 2) {g} ⊔
            (Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} ⊔ S₁) := by
        simp only [S₁, ← Submodule.span_union]
        congr 1; ext e
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, rfl | rfl | ha, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
        · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
          · exact ⟨e + AffineEq.eqFalse, Or.inl rfl, by simp⟩
          · exact ⟨f + g, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨a, Or.inr (Or.inr ha), rfl⟩
      rw [hspan] at hbot
      rcases Submodule.mem_sup.mp hbot with ⟨zg, hzg, zrest, hzrest, heq⟩
      rw [Submodule.mem_span_singleton] at hzg
      rcases hzg with ⟨β, rfl⟩
      rcases Submodule.mem_sup.mp hzrest with ⟨zfg, hzfg, s₁, hs₁, rfl⟩
      rw [Submodule.mem_span_singleton] at hzfg
      rcases hzfg with ⟨α, rfl⟩
      rcases AffineEq.zmod2_eq_zero_or_one α with rfl | rfl <;>
        rcases AffineEq.zmod2_eq_zero_or_one β with rfl | rfl
      · simp only [zero_smul, zero_add] at heq
        exact C₁.linneg_consistent (hC₁lin ▸ Submodule.mem_sup_right (heq ▸ hs₁))
      · simp only [zero_smul, one_smul, zero_add] at heq
        have hgs₁ : g + AffineEq.eqFalse = s₁ := by
          have := congrArg (· + g) heq
          simpa [add_comm] using this.symm
        exact hgS₁ (hgs₁ ▸ hs₁)
      · simp only [zero_smul, one_smul, zero_add] at heq
        have hmemC : f + g + AffineEq.eqFalse + s₁ ∈ C.linneg := by
          rw [hClin]
          exact Submodule.add_mem_sup
            (Submodule.subset_span (Set.mem_singleton _)) (Submodule.mem_sup_left hs₁)
        exact C.linneg_consistent (heq ▸ hmemC)
      · simp only [one_smul] at heq
        have hfg_simp : g + (f + g + AffineEq.eqFalse + s₁) = (f + AffineEq.eqFalse) + s₁ := by
          calc g + (f + g + AffineEq.eqFalse + s₁)
              = (g + g) + (f + AffineEq.eqFalse) + s₁ := by abel
            _ = (f + AffineEq.eqFalse) + s₁ := by simp
        rw [hfg_simp] at heq
        have hmemC₁ : (f + AffineEq.eqFalse) + s₁ ∈ C₁.linneg := by
          rw [hC₁lin]
          exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _)) hs₁
        exact C₁.linneg_consistent (heq ▸ hmemC₁)
    let W := LinearClause.ofList ((g + AffineEq.eqFalse) :: (f + g) :: R₁) hWcons
    refine ⟨W, ?_, ?_⟩
    · rw [WeakeningStep, LinearClause.entails_iff]
      intro x hxC₁
      rcases (LinearClause.eval_iff x C₁).mp hxC₁ with ⟨e, he, hex⟩
      rw [hp₁.mem_iff, List.mem_cons] at he
      rw [LinearClause.eval_iff]
      simp only [W, LinearClause.ofList_eqs]
      rcases he with rfl | heR₁
      · by_cases hgx : g.eval x
        · exact ⟨e + g, List.mem_cons_of_mem _ (List.mem_cons_self ..),
            AffineEq.eval_add_of_eval hex hgx⟩
        · exact ⟨g + AffineEq.eqFalse, List.mem_cons_self ..,
            (AffineEq.eval_add_eqFalse x g).mpr hgx⟩
      · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ heR₁), hex⟩
    · refine ⟨g + AffineEq.eqFalse, (f + g) :: R₁, R₂,
        by simp only [W, LinearClause.ofList_eqs]; exact List.Perm.refl _, ?_, ?_⟩
      · simpa using hp₂
      · exact hp

/-- Any addition +
change-of-basis DAG proof of `C` from `Δ` translates into a resolution + weakening DAG proof of `C`
from `Δ` with at most twice as many lines. -/
theorem thm_res_parity_addCoB_to_resWeak {Δ : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (h : AddCoBProof Δ M ls) :
    ∃ ls', ResWeakProof Δ ls' ∧ ls'.length ≤ 2 * ls.length ∧ ∀ C ∈ ls, C ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, fun _ h ↦ h⟩
  | hyp _ hC ih =>
    rcases ih with ⟨ls', hpf, hlen, hsub⟩
    refine ⟨_ :: ls', .hyp hpf hC, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub D hD')
  | add _ h1 h2 hstep ih =>
    rcases ih with ⟨ls', hpf, hlen, hsub⟩
    rcases simulate_add_step_nonTaut hstep with hweak | ⟨W, hweak, hres⟩
    · refine ⟨_ :: ls', .weaken hpf (hsub _ h2) hweak, by simp; omega, fun D hD ↦ ?_⟩
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub D hD')
    · refine ⟨_ :: W :: ls',
        .resolve (.weaken hpf (hsub _ h1) hweak) (List.mem_cons_self ..)
          (List.mem_cons_of_mem _ (hsub _ h2)) hres,
        by simp; omega, fun D hD ↦ ?_⟩
      rcases List.mem_cons.mp hD with rfl | hD'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub D hD'))
  | cob _ h1 hstep ih =>
    rcases ih with ⟨ls', hpf, hlen, hsub⟩
    have hweak : WeakeningStep _ _ :=
      (LinearClause.entails_iff _ _).mpr fun x hx ↦ ((LinearClause.equiv_iff _ _).mp hstep x).mp hx
    refine ⟨_ :: ls', .weaken hpf (hsub _ h1) hweak, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub D hD')

/-- Tree-like addition +
change-of-basis derivations simulate into tree-like resolution + weakening derivations with at most
twice the size. -/
theorem thm_res_parity_addCoBTree_to_resWeakTree {Δ : XNF V} {C : LinearClause V}
    (t : AddCoBTree Δ C) :
    ∃ t' : ResWeakTree Δ C, t'.size ≤ 2 * t.size := by
  induction t with
  | hyp hC => exact ⟨.hyp hC, by simp [ResWeakTree.size, AddCoBTree.size]⟩
  | add _ _ hstep ih1 ih2 =>
    rcases ih1 with ⟨t1', hs1⟩
    rcases ih2 with ⟨t2', hs2⟩
    rcases simulate_add_step_nonTaut hstep with hweak | ⟨W, hweak, hres⟩
    · exact ⟨.weaken t2' hweak, by simp [ResWeakTree.size, AddCoBTree.size]; omega⟩
    · exact ⟨.resolve (.weaken t1' hweak) t2' hres,
        by simp [ResWeakTree.size, AddCoBTree.size]; omega⟩
  | cob _ hstep ih =>
    rcases ih with ⟨t', hs⟩
    have hweak : WeakeningStep _ _ :=
      (LinearClause.entails_iff _ _).mpr fun x hx ↦ ((LinearClause.equiv_iff _ _).mp hstep x).mp hx
    exact ⟨.weaken t' hweak, by simp [ResWeakTree.size, AddCoBTree.size]; omega⟩

/-- Helper: build `C_iso = ofList (g :: C'.eqs)` from an isolation `C.Isolates U C' g`. -/
private theorem exists_iso_clause {U : Submodule (ZMod 2) (AffineEq V)}
    {C C' : LinearClause V} {g : AffineEq V} (hiso : C.Isolates U C' g) :
    ∃ C_iso : LinearClause V, C_iso.eqs = g :: C'.eqs ∧ ChangeOfBasisStep C C_iso := by
  have hspan : Submodule.span (ZMod 2)
      ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ g :: C'.eqs}) = C.linneg := by
    rw [hiso.1, LinearClause.linneg_eq_span C', ← Submodule.span_union, sup_comm]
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
  let C_iso := LinearClause.ofList (g :: C'.eqs) (hspan ▸ C.linneg_consistent)
  refine ⟨C_iso, LinearClause.ofList_eqs _ _, ?_⟩
  rw [ChangeOfBasisStep, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
  exact hspan.symm

/-- Helper: single inductive conversion step from Resolution + Weakening to Addition + CoB. -/
private theorem convert_resolution_step {C₁ C₂ C_hat C D : LinearClause V}
    (hres : ResolutionStep C₁ C₂ C_hat)
    (hC : C.linneg ≤ C₁.linneg) (hD : D.linneg ≤ C₂.linneg) :
    C.linneg ≤ C_hat.linneg ∨ D.linneg ≤ C_hat.linneg ∨
      ∃ (C_iso D_iso E : LinearClause V),
        ChangeOfBasisStep C C_iso ∧ ChangeOfBasisStep D D_iso ∧
        AdditionStep C_iso D_iso E ∧ E.linneg ≤ C_hat.linneg ∧
        AffResStep C D E := by
  rcases hres with ⟨f, R₁, R₂, hp₁, hp₂, hp⟩
  have hS₁ : Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₁}) ≤
      C_hat.linneg := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    exact LinearClause.add_eqFalse_mem_linneg (hp.mem_iff.mpr (List.mem_append_left R₂ he))
  have hS₂ : Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₂}) ≤
      C_hat.linneg := by
    rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    exact LinearClause.add_eqFalse_mem_linneg (hp.mem_iff.mpr (List.mem_append_right R₁ he))
  have hC₁le : C₁.linneg ≤ C_hat.linneg ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} := by
    rw [LinearClause.linneg_le_iff]
    intro e he
    rw [hp₁.mem_iff, List.mem_cons] at he
    rcases he with rfl | heR₁
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (hS₁ (Submodule.subset_span ⟨e, heR₁, rfl⟩))
  have hC₂le : C₂.linneg ≤ C_hat.linneg ⊔ Submodule.span (ZMod 2) {f} := by
    rw [LinearClause.linneg_le_iff]
    intro e he
    rw [hp₂.mem_iff, List.mem_cons] at he
    rcases he with rfl | heR₂
    · have : f + AffineEq.eqFalse + AffineEq.eqFalse = f := by simp
      rw [this]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (hS₂ (Submodule.subset_span ⟨e, heR₂, rfl⟩))
  have hCle : C.linneg ≤ C_hat.linneg ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} :=
    le_trans hC hC₁le
  have hDle : D.linneg ≤ C_hat.linneg ⊔ Submodule.span (ZMod 2) {f} :=
    le_trans hD hC₂le
  by_cases hCU : C.linneg ≤ C_hat.linneg
  · exact Or.inl hCU
  · by_cases hDU : D.linneg ≤ C_hat.linneg
    · exact Or.inr (Or.inl hDU)
    · right; right
      obtain ⟨C', g, hCiso, _⟩ := exists_isolation hCle hCU
      obtain ⟨D', h, hDiso, _⟩ := exists_isolation hDle hDU
      have haff_eq :
          C'.linneg ⊔ D'.linneg ⊔ Submodule.span (ZMod 2) {g + h + AffineEq.eqFalse} =
          (D.linneg ⊔ C.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓ C_hat.linneg := by
        have h1 := prop_aff_res C_hat.linneg_consistent hDle hDU hCle hCU hDiso hCiso
        simpa [sup_comm, sup_left_comm, add_comm] using h1
      obtain ⟨C_iso, hC_eqs, hCcb⟩ := exists_iso_clause hCiso
      obtain ⟨D_iso, hD_eqs, hDcb⟩ := exists_iso_clause hDiso
      have hE_span : Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (g + h) :: (C'.eqs ++ D'.eqs)}) =
          C'.linneg ⊔ D'.linneg ⊔ Submodule.span (ZMod 2) {g + h + AffineEq.eqFalse} := by
        rw [LinearClause.linneg_eq_span C', LinearClause.linneg_eq_span D',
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
          · exact ⟨g + h, Or.inl rfl, rfl⟩
      have hE_le : Submodule.span (ZMod 2)
          ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (g + h) :: (C'.eqs ++ D'.eqs)}) ≤
          C_hat.linneg := by
        rw [hE_span, haff_eq]
        exact inf_le_right
      have hE_cons : AffineEq.eqFalse ∉
          Submodule.span (ZMod 2)
            ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (g + h) :: (C'.eqs ++ D'.eqs)}) :=
        fun hb ↦ C_hat.linneg_consistent (hE_le hb)
      let E := LinearClause.ofList ((g + h) :: (C'.eqs ++ D'.eqs)) hE_cons
      refine ⟨C_iso, D_iso, E, hCcb, hDcb, ?_, ?_, ?_⟩
      · exact ⟨g, h, C'.eqs, D'.eqs, hC_eqs ▸ List.Perm.refl _,
          hD_eqs ▸ List.Perm.refl _,
          by simp only [E, LinearClause.ofList_eqs]; exact List.Perm.refl _⟩
      · simpa only [E, LinearClause.ofList_linneg] using hE_le
      · refine ⟨C_hat.linneg, f, C_hat.linneg_consistent, Or.inr ⟨hCle, hDle⟩, hCU, hDU, ?_⟩
        rw [LinearClause.ofList_linneg, hE_span, haff_eq, sup_comm D.linneg C.linneg]

/-- Any resolution +
weakening DAG proof of `ls` from `Δ` translates line-by-line into an addition + change-of-basis
DAG proof whose lines strengthen every line of `ls`, with at most `3 * ls.length` lines and at most
`ls.length` additions. -/
theorem thm_res_parity_resWeak_to_addCoB_strong {Δ : XNF V} {ls : List (LinearClause V)}
    (h : ResWeakProof Δ ls) :
    ∃ (M : ℕ) (ls' : List (LinearClause V)),
      AddCoBProof Δ M ls' ∧ M ≤ ls.length ∧ ls'.length ≤ 3 * ls.length ∧
      ∀ C_hat ∈ ls, ∃ C ∈ ls', C.linneg ≤ C_hat.linneg := by
  induction h with
  | nil => exact ⟨0, [], .nil, by simp, by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | hyp _ hC ih =>
    rcases ih with ⟨M, ls', hpf, hM, hlen, hmap⟩
    refine ⟨M, _ :: ls', .hyp hpf hC, by simp; omega, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ⟨D, List.mem_cons_self .., le_rfl⟩
    · rcases hmap D hD' with ⟨C', hC'mem, hle⟩
      exact ⟨C', List.mem_cons_of_mem _ hC'mem, hle⟩
  | weaken _ h1 hstep ih =>
    rcases ih with ⟨M, ls', hpf, hM, hlen, hmap⟩
    rcases hmap _ h1 with ⟨C', hC'mem, hle⟩
    have hweak_le : _ ≤ _ := (LinearClause.entails_iff_linneg_le _ _).mp hstep
    refine ⟨M, ls', hpf, by simp; omega, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ⟨C', hC'mem, le_trans hle hweak_le⟩
    · exact hmap D hD'
  | resolve _ h1 h2 hstep ih =>
    rcases ih with ⟨M, ls', hpf, hM, hlen, hmap⟩
    rcases hmap _ h1 with ⟨C, hCmem, hCle⟩
    rcases hmap _ h2 with ⟨D, hDmem, hDle⟩
    rcases convert_resolution_step hstep hCle hDle with
      hCU | hDU | ⟨C_iso, D_iso, E, hCcb, hDcb, hadd, hEle, _⟩
    · refine ⟨M, ls', hpf, by simp; omega, by simp; omega, fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨C, hCmem, hCU⟩
      · exact hmap X hX'
    · refine ⟨M, ls', hpf, by simp; omega, by simp; omega, fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨D, hDmem, hDU⟩
      · exact hmap X hX'
    · have hpf1 : AddCoBProof Δ M (C_iso :: ls') := .cob hpf hCmem hCcb
      have hpf2 : AddCoBProof Δ M (D_iso :: C_iso :: ls') :=
        .cob hpf1 (List.mem_cons_of_mem _ hDmem) hDcb
      have hpf3 : AddCoBProof Δ (M + 1) (E :: D_iso :: C_iso :: ls') :=
        .add hpf2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) hadd
      refine ⟨M + 1, E :: D_iso :: C_iso :: ls', hpf3, by simp; omega, by simp; omega,
        fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨E, List.mem_cons_self .., hEle⟩
      · rcases hmap X hX' with ⟨Y, hYmem, hYle⟩
        exact ⟨Y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hYmem)),
          hYle⟩

/-- Any
resolution + weakening refutation of `Δ` translates into an addition + change-of-basis refutation
of `Δ` of size at most `3 * ls.length + 1` (using at most `ls.length` additions). -/
theorem thm_res_parity_resWeak_to_addCoB {Δ : XNF V} {ls : List (LinearClause V)}
    (h : ResWeakProof Δ ls) (hbot : LinearClause.bot ∈ ls) :
    ∃ (M : ℕ) (ls' : List (LinearClause V)),
      AddCoBProof Δ M ls' ∧ M ≤ ls.length ∧ ls'.length ≤ 3 * ls.length + 1 ∧
      LinearClause.bot ∈ ls' := by
  rcases thm_res_parity_resWeak_to_addCoB_strong h with ⟨M, ls', hpf, hM, hlen, hmap⟩
  rcases hmap LinearClause.bot hbot with ⟨C, hCmem, hCle⟩
  have hCbot : ChangeOfBasisStep C LinearClause.bot := by
    rw [ChangeOfBasisStep, LinearClause.equiv_bot_iff]
    exact le_bot_iff.mp (LinearClause.bot_linneg (V := V) ▸ hCle)
  exact ⟨M, LinearClause.bot :: ls', .cob hpf hCmem hCbot, hM, by simp; omega,
    List.mem_cons_self ..⟩

/-- Tree-like resolution
+ weakening derivations simulate into tree-like addition + change-of-basis derivations of size at
most `3 * t.size` deriving a strengthening. -/
theorem thm_res_parity_resWeakTree_to_addCoBTree_strong {Δ : XNF V} {C_hat : LinearClause V}
    (t : ResWeakTree Δ C_hat) :
    ∃ (C : LinearClause V) (t' : AddCoBTree Δ C),
      C.linneg ≤ C_hat.linneg ∧ t'.size ≤ 3 * t.size := by
  induction t with
  | hyp hC => exact ⟨_, .hyp hC, le_rfl, by simp [AddCoBTree.size, ResWeakTree.size]⟩
  | weaken _ hstep ih =>
    rcases ih with ⟨C, t', hle, hsize⟩
    exact ⟨C, t', le_trans hle ((LinearClause.entails_iff_linneg_le _ _).mp hstep),
      by simp [ResWeakTree.size]; omega⟩
  | resolve _ _ hstep ih1 ih2 =>
    rcases ih1 with ⟨C, t1', hCle, hs1⟩
    rcases ih2 with ⟨D, t2', hDle, hs2⟩
    rcases convert_resolution_step hstep hCle hDle with
      hCU | hDU | ⟨C_iso, D_iso, E, hCcb, hDcb, hadd, hEle, _⟩
    · exact ⟨C, t1', hCU, by simp [ResWeakTree.size]; omega⟩
    · exact ⟨D, t2', hDU, by simp [ResWeakTree.size]; omega⟩
    · exact ⟨E, .add (.cob t1' hCcb) (.cob t2' hDcb) hadd, hEle,
        by simp [AddCoBTree.size, ResWeakTree.size]; omega⟩

/-- **Polynomial equivalence of Resolution + Weakening and Addition + Change-of-Basis**. -/
theorem thm_res_parity_resWeakTree_to_addCoBTree {Δ : XNF V}
    (t : ResWeakTree Δ LinearClause.bot) :
    ∃ t' : AddCoBTree Δ LinearClause.bot, t'.size ≤ 3 * t.size + 1 := by
  rcases thm_res_parity_resWeakTree_to_addCoBTree_strong t with ⟨C, t', hCle, hsize⟩
  have hCbot : ChangeOfBasisStep C LinearClause.bot := by
    rw [ChangeOfBasisStep, LinearClause.equiv_bot_iff]
    exact le_bot_iff.mp (LinearClause.bot_linneg (V := V) ▸ hCle)
  exact ⟨.cob t' hCbot, by simp [AddCoBTree.size]; omega⟩

/-! ### Equivalence: Equivalence of Affine Resolution Alone to `Res(⊕)` -/

/-- Direction 1 of Equivalence: any `Res(⊕)` (resolution + weakening) proof
translates into an affine-resolution-only proof strengthening every line, of at most the same
length. -/
theorem resWeak_to_affRes {Δ : XNF V} {ls : List (LinearClause V)}
    (h : ResWeakProof Δ ls) :
    ∃ ls', AffResProof Δ ls' ∧ ls'.length ≤ ls.length ∧
      ∀ C_hat ∈ ls, ∃ C ∈ ls', C.linneg ≤ C_hat.linneg := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | hyp _ hC ih =>
    rcases ih with ⟨ls', hpf, hlen, hmap⟩
    refine ⟨_ :: ls', .hyp hpf hC, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ⟨D, List.mem_cons_self .., le_rfl⟩
    · rcases hmap D hD' with ⟨C', hC'm, hle⟩
      exact ⟨C', List.mem_cons_of_mem _ hC'm, hle⟩
  | weaken _ h1 hstep ih =>
    rcases ih with ⟨ls', hpf, hlen, hmap⟩
    rcases hmap _ h1 with ⟨C', hC'm, hle⟩
    refine ⟨ls', hpf, by simp; omega, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact ⟨C', hC'm, le_trans hle ((LinearClause.entails_iff_linneg_le _ _).mp hstep)⟩
    · exact hmap D hD'
  | resolve _ h1 h2 hstep ih =>
    rcases ih with ⟨ls', hpf, hlen, hmap⟩
    rcases hmap _ h1 with ⟨C, hCm, hCle⟩
    rcases hmap _ h2 with ⟨D, hDm, hDle⟩
    rcases convert_resolution_step hstep hCle hDle with
      hCU | hDU | ⟨_, _, E, _, _, _, hEle, haff⟩
    · refine ⟨ls', hpf, by simp; omega, fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨C, hCm, hCU⟩
      · exact hmap X hX'
    · refine ⟨ls', hpf, by simp; omega, fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨D, hDm, hDU⟩
      · exact hmap X hX'
    · refine ⟨E :: ls', .affRes hpf hCm hDm haff, by simp; omega, fun X hX ↦ ?_⟩
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨E, List.mem_cons_self .., hEle⟩
      · rcases hmap X hX' with ⟨Y, hYm, hYle⟩
        exact ⟨Y, List.mem_cons_of_mem _ hYm, hYle⟩

/-- Direction 2 of Equivalence: any affine-resolution proof translates into an
addition + change-of-basis proof with at most `4 * ls.length` lines (and at most `ls.length`
additions). -/
theorem affRes_to_addCoB {Δ : XNF V} {ls : List (LinearClause V)}
    (h : AffResProof Δ ls) :
    ∃ (M : ℕ) (ls' : List (LinearClause V)),
      AddCoBProof Δ M ls' ∧ M ≤ ls.length ∧ ls'.length ≤ 4 * ls.length ∧
      ∀ C ∈ ls, C ∈ ls' := by
  induction h with
  | nil => exact ⟨0, [], .nil, by simp, by simp, fun _ h ↦ h⟩
  | hyp _ hC ih =>
    rcases ih with ⟨M, ls', hpf, hM, hlen, hsub⟩
    refine ⟨M, _ :: ls', .hyp hpf hC, by simp; omega, by simp; omega, fun X hX ↦ ?_⟩
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub X hX')
  | affRes _ h1 h2 hstep ih =>
    rcases ih with ⟨M, ls', hpf, hM, hlen, hsub⟩
    have hsim : ∀ {C D E : LinearClause V}, AffResStep C D E →
        ∃ (C_iso D_iso E_add : LinearClause V),
          ChangeOfBasisStep C C_iso ∧ ChangeOfBasisStep D D_iso ∧
          AdditionStep C_iso D_iso E_add ∧ ChangeOfBasisStep E_add E := by
      intro C D E hst
      rcases hst with ⟨U, f, hU, hside, hCnle, hDnle, hE⟩
      have hcore : ∀ {C₁ D₁ : LinearClause V} {f₁ : AffineEq V},
          C₁.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f₁} → ¬ C₁.linneg ≤ U →
          D₁.linneg ≤ U ⊔ Submodule.span (ZMod 2) {f₁ + AffineEq.eqFalse} → ¬ D₁.linneg ≤ U →
          E.linneg = (C₁.linneg ⊔ D₁.linneg ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse}) ⊓ U →
          ∃ (C_iso D_iso E_add : LinearClause V),
            ChangeOfBasisStep C₁ C_iso ∧ ChangeOfBasisStep D₁ D_iso ∧
            AdditionStep C_iso D_iso E_add ∧ ChangeOfBasisStep E_add E := by
        intro C₁ D₁ f₁ h1' h1n h2' h2n hE'
        obtain ⟨C', g, hCiso, _⟩ := exists_isolation h1' h1n
        obtain ⟨D', h, hDiso, _⟩ := exists_isolation h2' h2n
        have hlin := prop_aff_res hU h1' h1n h2' h2n hCiso hDiso
        obtain ⟨C_iso, hC_eqs, hCcb⟩ := exists_iso_clause hCiso
        obtain ⟨D_iso, hD_eqs, hDcb⟩ := exists_iso_clause hDiso
        have hE_span : Submodule.span (ZMod 2)
            ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (g + h) :: (C'.eqs ++ D'.eqs)}) =
            E.linneg := by
          rw [hE', ← hlin, LinearClause.linneg_eq_span C', LinearClause.linneg_eq_span D',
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
            · exact ⟨g + h, Or.inl rfl, rfl⟩
        let E_add := LinearClause.ofList ((g + h) :: (C'.eqs ++ D'.eqs))
          (hE_span ▸ E.linneg_consistent)
        refine ⟨C_iso, D_iso, E_add, hCcb, hDcb,
          ⟨g, h, C'.eqs, D'.eqs, hC_eqs ▸ List.Perm.refl _, hD_eqs ▸ List.Perm.refl _,
            by simp only [E_add, LinearClause.ofList_eqs]; exact List.Perm.refl _⟩, ?_⟩
        rw [ChangeOfBasisStep, LinearClause.equiv_iff_linneg_eq, LinearClause.ofList_linneg]
        exact hE_span
      rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact hcore hc hCnle hd hDnle hE
      · obtain ⟨D_iso, C_iso, E_add, hDcb, hCcb, hadd, hEcb⟩ :=
          hcore hd hDnle hc hCnle (by rw [hE, sup_comm D.linneg C.linneg])
        rcases hadd with ⟨f', g', R₁, R₂, hp₁, hp₂, hp⟩
        refine ⟨C_iso, D_iso, E_add, hCcb, hDcb,
          ⟨g', f', R₂, R₁, hp₂, hp₁, ?_⟩, hEcb⟩
        rw [add_comm]
        exact hp.trans (List.Perm.cons _ List.perm_append_comm)
    obtain ⟨C_iso, D_iso, E_add, hCcb, hDcb, hadd, hEcb⟩ := hsim hstep
    have h1' := AddCoBProof.cob hpf (hsub _ h1) hCcb
    have h2' := AddCoBProof.cob h1' (List.mem_cons_of_mem _ (hsub _ h2)) hDcb
    have h3' := AddCoBProof.add h2' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) hadd
    have h4' := AddCoBProof.cob h3' (List.mem_cons_self ..) hEcb
    refine ⟨M + 1, _ :: E_add :: D_iso :: C_iso :: ls', h4', by simp; omega, by simp; omega,
      fun X hX ↦ ?_⟩
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (hsub X hX'))))

/-! ### Subspace Formulation of `Res(⊕)` -/

/-- A single addition step on consistent subspaces: from `V₁ = span(A, f)` and
`V₂ = span(B, g)`, deduce `W = span(A, B, f + g + 1)` (consistent). -/
def SubspaceAddStep (V₁ V₂ W : Submodule (ZMod 2) (AffineEq V)) : Prop :=
  ∃ (A B : Submodule (ZMod 2) (AffineEq V)) (f g : AffineEq V),
    V₁ = A ⊔ Submodule.span (ZMod 2) {f} ∧
    V₂ = B ⊔ Submodule.span (ZMod 2) {g} ∧
    W = A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} ∧
    AffineEq.eqFalse ∉ W

omit [Fintype V] in
/-- Characterization of `SubspaceAddStep`. -/
theorem subspaceAddStep_iff (V₁ V₂ W : Submodule (ZMod 2) (AffineEq V)) :
    SubspaceAddStep V₁ V₂ W ↔
      ∃ (A B : Submodule (ZMod 2) (AffineEq V)) (f g : AffineEq V),
        V₁ = A ⊔ Submodule.span (ZMod 2) {f} ∧
        V₂ = B ⊔ Submodule.span (ZMod 2) {g} ∧
        W = A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} ∧
        AffineEq.eqFalse ∉ W := Iff.rfl

/-- A DAG proof in the subspace formulation of `Res(⊕)`, where lines are
consistent subspaces, starting from `{neg(C) | C ∈ Δ}`, and tracking the exact number of additions
`M`. -/
inductive SubspaceResProof (Δ : XNF V) : ℕ → List (Submodule (ZMod 2) (AffineEq V)) → Prop
  | nil : SubspaceResProof Δ 0 []
  | hyp {M : ℕ} {ls : List (Submodule (ZMod 2) (AffineEq V))} {C : LinearClause V} :
      SubspaceResProof Δ M ls → C ∈ Δ → SubspaceResProof Δ M (C.linneg :: ls)
  | add {M : ℕ} {ls : List (Submodule (ZMod 2) (AffineEq V))}
      {V₁ V₂ W : Submodule (ZMod 2) (AffineEq V)} :
      SubspaceResProof Δ M ls → V₁ ∈ ls → V₂ ∈ ls → SubspaceAddStep V₁ V₂ W →
      SubspaceResProof Δ (M + 1) (W :: ls)

/-- Every line of a `SubspaceResProof` is consistent. -/
theorem SubspaceResProof.consistent {Δ : XNF V} {M : ℕ}
    {ls : List (Submodule (ZMod 2) (AffineEq V))} (h : SubspaceResProof Δ M ls) :
    ∀ W ∈ ls, AffineEq.eqFalse ∉ W := by
  induction h with
  | nil => intro _ hmem; cases hmem
  | hyp _ _ ih =>
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hW'
    · exact LinearClause.linneg_consistent _
    · exact ih W hW'
  | add _ _ _ hstep ih =>
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hW'
    · rcases hstep with ⟨_, _, _, _, _, _, _, hcons⟩
      exact hcons
    · exact ih W hW'

/-- Every `AddCoBProof` with `M` additions projects to a `SubspaceResProof` with `M` additions. -/
theorem AddCoBProof.toSubspaceResProof {Δ : XNF V} {M : ℕ} {ls : List (LinearClause V)}
    (h : AddCoBProof Δ M ls) :
    ∃ ls', SubspaceResProof Δ M ls' ∧ ∀ C ∈ ls, C.linneg ∈ ls' := by
  induction h with
  | nil => exact ⟨[], .nil, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | hyp _ hC ih =>
    rcases ih with ⟨ls', hpf, hmap⟩
    refine ⟨_ :: ls', .hyp hpf hC, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hmap D hD')
  | cob _ h1 hstep ih =>
    rcases ih with ⟨ls', hpf, hmap⟩
    have heq : _ = _ := (LinearClause.equiv_iff_linneg_eq _ _).mp hstep
    refine ⟨ls', hpf, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · rw [← heq]; exact hmap _ h1
    · exact hmap D hD'
  | @add M' ls' C₁ C₂ C _ h1 h2 hstep ih =>
    rcases ih with ⟨ls', hpf, hmap⟩
    rcases hstep with ⟨f, g, R₁, R₂, hp₁, hp₂, hp⟩
    let A : Submodule (ZMod 2) (AffineEq V) :=
      Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₁})
    let B : Submodule (ZMod 2) (AffineEq V) :=
      Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₂})
    have hstep_sub : SubspaceAddStep C₁.linneg C₂.linneg C.linneg := by
      refine ⟨A, B, f + AffineEq.eqFalse, g + AffineEq.eqFalse, ?_, ?_, ?_,
        C.linneg_consistent⟩
      · rw [LinearClause.linneg_of_perm_cons hp₁, sup_comm]
      · rw [LinearClause.linneg_of_perm_cons hp₂, sup_comm]
      · have hfg : (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse =
            f + g + AffineEq.eqFalse := by
          calc (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse
              = f + g + (AffineEq.eqFalse + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
            _ = f + g + AffineEq.eqFalse := by simp
        rw [hfg, LinearClause.linneg_of_perm_cons_append hp, sup_comm]
    refine ⟨_ :: ls', .add hpf (hmap _ h1) (hmap _ h2) hstep_sub, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hmap D hD')

/-- Every `SubspaceResProof` with `M` additions lifts to an `AddCoBProof` with the exact same
number `M` of additions. -/
theorem SubspaceResProof.toAddCoBProof {Δ : XNF V} {M : ℕ}
    {ls : List (Submodule (ZMod 2) (AffineEq V))} (h : SubspaceResProof Δ M ls) :
    ∃ ls', AddCoBProof Δ M ls' ∧ ∀ W ∈ ls, ∃ C ∈ ls', C.linneg = W := by
  induction h with
  | nil => exact ⟨[], .nil, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | hyp _ hC ih =>
    rcases ih with ⟨ls', hpf, hmap⟩
    refine ⟨_ :: ls', .hyp hpf hC, fun W hW ↦ ?_⟩
    rcases List.mem_cons.mp hW with rfl | hW'
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · rcases hmap W hW' with ⟨D, hDm, hDlin⟩
      exact ⟨D, List.mem_cons_of_mem _ hDm, hDlin⟩
  | add _ h1 h2 hstep ih =>
    rcases ih with ⟨ls', hpf, hmap⟩
    rcases hmap _ h1 with ⟨C₁, hC₁m, hC₁lin⟩
    rcases hmap _ h2 with ⟨C₂, hC₂m, hC₂lin⟩
    rcases hstep with ⟨A, B, f, g, hV₁, hV₂, hW, hWcons⟩
    have hAcons : AffineEq.eqFalse ∉ A := by
      intro hbot
      have : AffineEq.eqFalse ∈ C₁.linneg := by
        rw [hC₁lin, hV₁]; exact Submodule.mem_sup_left hbot
      exact C₁.linneg_consistent this
    have hBcons : AffineEq.eqFalse ∉ B := by
      intro hbot
      have : AffineEq.eqFalse ∈ C₂.linneg := by
        rw [hC₂lin, hV₂]; exact Submodule.mem_sup_left hbot
      exact C₂.linneg_consistent this
    let CA := LinearClause.ofSubspace A hAcons
    let CB := LinearClause.ofSubspace B hBcons
    let f' := f + AffineEq.eqFalse
    let g' := g + AffineEq.eqFalse
    have hC₁iso : C₁.Isolates A CA f' :=
      ⟨by rw [hC₁lin, hV₁, LinearClause.ofSubspace_linneg]; simp [f'],
        by rw [LinearClause.ofSubspace_linneg]⟩
    have hC₂iso : C₂.Isolates B CB g' :=
      ⟨by rw [hC₂lin, hV₂, LinearClause.ofSubspace_linneg]; simp [g'],
        by rw [LinearClause.ofSubspace_linneg]⟩
    obtain ⟨C₁', hC₁'_eqs, hC₁cb⟩ := exists_iso_clause hC₁iso
    obtain ⟨C₂', hC₂'_eqs, hC₂cb⟩ := exists_iso_clause hC₂iso
    have hE_span : Submodule.span (ZMod 2)
        ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ (f' + g') :: (CA.eqs ++ CB.eqs)}) =
        A ⊔ B ⊔ Submodule.span (ZMod 2) {f + g + AffineEq.eqFalse} := by
      have hfg' : f' + g' + AffineEq.eqFalse = f + g + AffineEq.eqFalse := by
        simp only [f', g']
        calc (f + AffineEq.eqFalse) + (g + AffineEq.eqFalse) + AffineEq.eqFalse
            = f + g + (AffineEq.eqFalse + AffineEq.eqFalse) + AffineEq.eqFalse := by abel
          _ = f + g + AffineEq.eqFalse := by simp
      rw [← LinearClause.ofSubspace_linneg A hAcons, ← LinearClause.ofSubspace_linneg B hBcons,
        ← hfg', LinearClause.linneg_eq_span CA, LinearClause.linneg_eq_span CB,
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
        · exact ⟨f' + g', Or.inl rfl, rfl⟩
    let E := LinearClause.ofList ((f' + g') :: (CA.eqs ++ CB.eqs)) (hE_span ▸ hW ▸ hWcons)
    have hpf1 : AddCoBProof Δ _ (C₁' :: ls') := .cob hpf hC₁m hC₁cb
    have hpf2 : AddCoBProof Δ _ (C₂' :: C₁' :: ls') :=
      .cob hpf1 (List.mem_cons_of_mem _ hC₂m) hC₂cb
    have hpf3 : AddCoBProof Δ (_ + 1) (E :: C₂' :: C₁' :: ls') :=
      .add hpf2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
        ⟨f', g', CA.eqs, CB.eqs, hC₁'_eqs ▸ List.Perm.refl _, hC₂'_eqs ▸ List.Perm.refl _,
          by simp only [E, LinearClause.ofList_eqs]; exact List.Perm.refl _⟩
    refine ⟨E :: C₂' :: C₁' :: ls', hpf3, fun W' hW' ↦ ?_⟩
    rcases List.mem_cons.mp hW' with rfl | hW''
    · exact ⟨E, List.mem_cons_self ..,
        (LinearClause.ofList_linneg _ _).trans (hE_span.trans hW.symm)⟩
    · rcases hmap W' hW'' with ⟨D, hDm, hDlin⟩
      exact ⟨D, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hDm)),
        hDlin⟩

end CslibFrontier.Logics.Propositional.ResParity
