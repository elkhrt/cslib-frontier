module

public import CslibFrontier.Logics.Propositional.ProofComplexity.Resolution
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Propositional Proof Systems with Clause Redundancy Rules

Formalization of propositional clause-redundancy criteria and proof systems: Blocked Clauses
(`BC`, `BC⁻`), Resolution Asymmetric Tautologies (`RAT`, `RAT⁻`), Set-Blocked Clauses (`SBC`,
`SBC⁻`), Extended Resolution (`ER`), and Generalized Extended Resolution (`GER`, `GER⁻`).

## Main definitions

* `extTriple`, `IsExtSeq`, `extFormula`, `IsExtension`, `IsERProof`, `sizeER`: extended
  resolution.
* `IsBCFor`, `IsBC`, `IsRATFor`, `IsRAT`, `IsSBCFor`, `IsSBC`: blocked, resolution asymmetric
  tautology, and set-blocked clause redundancy criteria.
* `IsBCProof`, `IsRATProof`, `IsSBCProof`, `IsBCMinusProof`, `IsRATMinusProof`,
  `IsSBCMinusProof`: clause-addition refutation systems with and without new variables.
* `IsBlockedExt`, `IsGERProof`, `IsGERMinusProof`, `sizeGER`, `sizeGERMinus`: generalized
  extended resolution.

## Main results

* `isBC_preserves_sat`, `isRAT_preserves_sat`, `isSBC_preserves_sat`, `isBlockedExt_preserves_sat`:
  satisfiability preservation and soundness for `BC`, `RAT`, `SBC`, `ER`, and `GER`.
* `isBCFor_iff_sat_proj`, `sat_proj_of_isSBCFor`: projection characterizations of blocked and
  set-blocked clauses.
* `sbcMinus_reorder`: reordering `SBC⁻` proofs so all set-blocked clause additions precede
  resolution and weakening steps without increasing proof size.
-/

public section

namespace CslibFrontier.Logics.Propositional.ProofComplexity

open CslibFrontier.Logics.Propositional.ClauseSet

open Cslib.Logic.PL

variable {V : Type*}

/-! ### –11 & Redundancy criteria -/

/-- `C` is a blocked clause (BC) for literal `p` with respect to `Γ`. -/
@[expose] def IsBCFor [DecidableEq V] (Γ : ClauseSet V) (p : Literal V)
    (C : Finset (Literal V)) : Prop :=
  IsClause C ∧ p ∈ C ∧ ∀ D ∈ Γ, p.negate ∈ D →
    IsTautological (C.erase p ∪ D.erase p.negate)

/-- `C` is a blocked clause (BC) with respect to `Γ`. -/
@[expose] def IsBC [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ p, IsBCFor Γ p C

/-- `C` is a resolution asymmetric tautology (RAT) for `p` with respect to `Γ`. -/
@[expose] def IsRATFor [DecidableEq V] (Γ : ClauseSet V) (p : Literal V)
    (C : Finset (Literal V)) : Prop :=
  IsClause C ∧ p ∈ C ∧ ∀ D ∈ Γ, p.negate ∈ D →
    UnitPropDerives Γ (C.erase p ∪ D.erase p.negate)

/-- `C` is a RAT with respect to `Γ`. -/
@[expose] def IsRAT [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ p, IsRATFor Γ p C

/-- `C` is a set-blocked clause (SBC) for nonempty `L ⊆ C` with respect to `Γ`. -/
@[expose] def IsSBCFor [DecidableEq V] (Γ : ClauseSet V) (L C : Finset (Literal V)) : Prop :=
  IsClause C ∧ L.Nonempty ∧ L ⊆ C ∧ ∀ D ∈ Γ,
    ¬ Disjoint D (negateLitSet L) → Disjoint D L →
    IsTautological ((C \ L) ∪ (D \ negateLitSet L))

/-- `C` is an SBC with respect to `Γ`. -/
@[expose] def IsSBC [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ L, IsSBCFor Γ L C

theorem isBCFor_anti_mono [DecidableEq V] {Γ₁ Γ₂ : ClauseSet V} (h : Γ₁ ⊆ Γ₂)
    {p : Literal V} {C : Finset (Literal V)} (hbc : IsBCFor Γ₂ p C) :
    IsBCFor Γ₁ p C :=
  ⟨hbc.1, hbc.2.1, fun D hD hp => hbc.2.2 D (h hD) hp⟩

theorem isBC_anti_mono [DecidableEq V] {Γ₁ Γ₂ : ClauseSet V} (h : Γ₁ ⊆ Γ₂)
    {C : Finset (Literal V)} (hbc : IsBC Γ₂ C) : IsBC Γ₁ C := by
  rcases hbc with ⟨p, hp⟩
  exact ⟨p, isBCFor_anti_mono h hp⟩

theorem isSBCFor_anti_mono [DecidableEq V] {Γ₁ Γ₂ : ClauseSet V} (h : Γ₁ ⊆ Γ₂)
    {L C : Finset (Literal V)} (hsbc : IsSBCFor Γ₂ L C) :
    IsSBCFor Γ₁ L C :=
  ⟨hsbc.1, hsbc.2.1, hsbc.2.2.1, fun D hD h1 h2 => hsbc.2.2.2 D (h hD) h1 h2⟩

theorem isSBC_anti_mono [DecidableEq V] {Γ₁ Γ₂ : ClauseSet V} (h : Γ₁ ⊆ Γ₂)
    {C : Finset (Literal V)} (hsbc : IsSBC Γ₂ C) : IsSBC Γ₁ C := by
  rcases hsbc with ⟨L, hL⟩
  exact ⟨L, isSBCFor_anti_mono h hL⟩

theorem isBCFor_imp_isRATFor [DecidableEq V] {Γ : ClauseSet V} {p : Literal V}
    {C : Finset (Literal V)} (h : IsBCFor Γ p C) : IsRATFor Γ p C :=
  ⟨h.1, h.2.1, fun D hD hp => unitPropDerives_of_isTautological Γ (h.2.2 D hD hp)⟩

theorem isBCFor_imp_isSBCFor [DecidableEq V] {Γ : ClauseSet V} {p : Literal V}
    {C : Finset (Literal V)} (h : IsBCFor Γ p C) : IsSBCFor Γ {p} C := by
  refine ⟨h.1, Finset.singleton_nonempty p, Finset.singleton_subset_iff.2 h.2.1, ?_⟩
  intro D hD hnd _
  have hneg : negateLitSet ({p} : Finset (Literal V)) = {p.negate} := negateLitSet_singleton p
  rw [hneg] at hnd ⊢
  have hpD : p.negate ∈ D := by
    by_contra hn
    exact hnd (Finset.disjoint_singleton_right.2 hn)
  simpa [Finset.sdiff_singleton_eq_erase] using h.2.2 D hD hpD

/-- Soundness of RAT addition: adding a RAT clause preserves satisfiability. -/
theorem isRAT_preserves_sat [DecidableEq V] {Γ : ClauseSet V} {C : Finset (Literal V)}
    (hΓ : IsFormula Γ) (hrat : IsRAT Γ C) (hsat : Satisfiable Γ) :
    Satisfiable (insert C Γ) := by
  rcases hsat with ⟨σ, hσ⟩
  by_cases hC : ∃ l ∈ C, σ l.1 = l.2
  · refine ⟨σ, fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hC
    · exact hσ D hD
  · rcases hrat with ⟨⟨v, b⟩, hCc, hpC, hrat⟩
    let σ' : V → Bool := fun u => if u = v then b else σ u
    refine ⟨σ', fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact ⟨(v, b), hpC, by simp [σ']⟩
    · by_cases hnp : (v, !b) ∈ D
      · have hup := hrat D hD hnp
        have hunsat := unitPropDerives_unsat hup
        by_contra hD'
        apply hunsat
        refine ⟨σ, fun E hE => ?_⟩
        rcases Finset.mem_union.1 hE with hEΓ | hEimg
        · exact hσ E hEΓ
        · rcases Finset.mem_image.1 hEimg with ⟨l, hl, rfl⟩
          refine ⟨l.negate, Finset.mem_singleton_self _, ?_⟩
          rcases Finset.mem_union.1 hl with hlC | hlD
          · have hlCm : l ∈ C := (Finset.mem_erase.1 hlC).2
            have hnf : σ l.1 ≠ l.2 := fun heq => hC ⟨l, hlCm, heq⟩
            rcases l with ⟨u, c⟩
            cases c <;> simp [Std.Sat.Literal.negate] at hnf ⊢ <;> simpa using hnf
          · have hlDm : l ∈ D := (Finset.mem_erase.1 hlD).2
            have hne : l ≠ (v, !b) := (Finset.mem_erase.1 hlD).1
            have huv : l.1 ≠ v := by
              intro h1
              rcases l with ⟨u, c⟩
              simp only at h1
              subst h1
              have hc : c = b := by
                cases c <;> cases b <;> simp_all
              subst hc
              exact hΓ D hD ⟨(u, c), hlDm, hnp⟩
            have hnf : σ l.1 ≠ l.2 := by
              intro heq
              exact hD' ⟨l, hlDm, by simp [σ', huv, heq]⟩
            rcases l with ⟨u, c⟩
            cases c <;> simp [Std.Sat.Literal.negate] at hnf ⊢ <;> simpa using hnf
      · rcases hσ D hD with ⟨l, hlD, hlv⟩
        by_cases huv : l.1 = v
        · rcases l with ⟨u, c⟩
          simp only at huv
          subst huv
          have hc : c = b := by
            cases c <;> cases b <;> simp_all
          subst hc
          exact ⟨(u, c), hlD, by simp [σ']⟩
        · exact ⟨l, hlD, by simp [σ', huv, hlv]⟩

/-- Soundness of SBC addition: adding an SBC clause preserves satisfiability. -/
theorem isSBC_preserves_sat [DecidableEq V] {Γ : ClauseSet V} {C : Finset (Literal V)}
    (hΓ : IsFormula Γ) (hsbc : IsSBC Γ C) (hsat : Satisfiable Γ) :
    Satisfiable (insert C Γ) := by
  rcases hsat with ⟨σ, hσ⟩
  by_cases hC : ∃ l ∈ C, σ l.1 = l.2
  · refine ⟨σ, fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hC
    · exact hσ D hD
  · rcases hsbc with ⟨L, hCc, hLne, hLC, hsbc⟩
    have hLc : IsClause L := isClause_subset hCc hLC
    let σ' : V → Bool := (PartialAssign.ofLitSet L).extend σ
    refine ⟨σ', fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · obtain ⟨p, hp⟩ := hLne
      exact PartialAssign.satClause_extend
        ⟨p, hLC hp, (PartialAssign.satLit_ofLitSet hLc).2 hp⟩
    · by_cases hDL : ¬ Disjoint D L
      · rw [Finset.not_disjoint_iff] at hDL
        rcases hDL with ⟨p, hpD, hpL⟩
        exact PartialAssign.satClause_extend
          ⟨p, hpD, (PartialAssign.satLit_ofLitSet hLc).2 hpL⟩
      · push Not at hDL
        by_cases hDnL : Disjoint D (negateLitSet L)
        · rcases hσ D hD with ⟨l, hlD, hlv⟩
          have hlnotL : l ∉ L := Finset.disjoint_left.1 hDL hlD
          have hlnotnL : l ∉ negateLitSet L := Finset.disjoint_left.1 hDnL hlD
          have hnone : PartialAssign.ofLitSet L l.1 = none := by
            rcases l with ⟨v, b⟩
            rw [PartialAssign.ofLitSet_apply]
            have h1 : (v, true) ∉ L := by
              cases b
              · intro h
                exact hlnotnL (mem_negateLitSet.2 (by simpa [Std.Sat.Literal.negate] using h))
              · exact hlnotL
            have h2 : (v, false) ∉ L := by
              cases b
              · exact hlnotL
              · intro h
                exact hlnotnL (mem_negateLitSet.2 (by simpa [Std.Sat.Literal.negate] using h))
            simp [h1, h2]
          exact ⟨l, hlD, by simp [σ', PartialAssign.extend_apply, hnone, hlv]⟩
        · have htaut := hsbc D hD hDnL hDL
          have hCL : IsClause (C \ L) := isClause_subset hCc Finset.sdiff_subset
          have hDn : IsClause (D \ negateLitSet L) :=
            isClause_subset (hΓ D hD) Finset.sdiff_subset
          rcases (isTautological_union_of_isClause hCL hDn).1 htaut with ⟨q, hqCL, hnqD⟩
          rw [Finset.mem_sdiff] at hqCL hnqD
          have hqnotL : q.negate ∉ L := fun h => hCc ⟨q, hqCL.1, hLC h⟩
          have hqnotnL : q.negate ∉ negateLitSet L := hnqD.2
          have hnone : PartialAssign.ofLitSet L q.negate.1 = none := by
            rcases q with ⟨v, b⟩
            simp only [Std.Sat.Literal.negate] at hqnotL hqnotnL ⊢
            rw [PartialAssign.ofLitSet_apply]
            have h1 : (v, true) ∉ L := by
              cases b
              · exact hqnotL
              · exact fun h =>
                  hqnotnL (mem_negateLitSet.2 (by simpa [Std.Sat.Literal.negate] using h))
            have h2 : (v, false) ∉ L := by
              cases b
              · exact fun h =>
                  hqnotnL (mem_negateLitSet.2 (by simpa [Std.Sat.Literal.negate] using h))
              · exact hqnotL
            simp [h1, h2]
          have hσq : σ q.1 ≠ q.2 := fun heq => hC ⟨q, hqCL.1, heq⟩
          refine ⟨q.negate, hnqD.1, ?_⟩
          simp only [σ', PartialAssign.extend_apply, hnone, Option.getD_none]
          rcases q with ⟨v, b⟩
          cases b <;> simp [Std.Sat.Literal.negate] at hσq ⊢ <;> simpa using hσq

theorem isBC_preserves_sat [DecidableEq V] {Γ : ClauseSet V} {C : Finset (Literal V)}
    (hΓ : IsFormula Γ) (hbc : IsBC Γ C) (hsat : Satisfiable Γ) :
    Satisfiable (insert C Γ) := by
  rcases hbc with ⟨p, hp⟩
  exact isSBC_preserves_sat hΓ ⟨{p}, isBCFor_imp_isSBCFor hp⟩ hsat

/-- A clause `C = p ∨̇ C'` is a blocked clause for `p` with respect to `Γ`
if and only if the assignment `C̄'` satisfies `proj_{p̄}(Γ)`. -/
theorem isBCFor_iff_sat_proj [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {p : Literal V} {C : Finset (Literal V)} (hC : IsClause C) (hp : p ∈ C) :
    IsBCFor Γ p C ↔
      (PartialAssign.ofLitSet (negateLitSet (C.erase p))).satFormula (proj p.negate Γ) := by
  have hC' : IsClause (C.erase p) := isClause_subset hC (Finset.erase_subset p C)
  have hnegC' : IsClause (negateLitSet (C.erase p)) := isClause_negateLitSet hC'
  constructor
  · intro hbc D' hD'
    rcases mem_proj.1 hD' with ⟨D, hD, hnpD, rfl⟩
    have htaut := hbc.2.2 D hD hnpD
    have hD'c : IsClause (D.erase p.negate) :=
      isClause_subset (hΓ D hD) (Finset.erase_subset _ _)
    rcases (isTautological_union_of_isClause hC' hD'c).1 htaut with ⟨l, hlC', hnlD'⟩
    exact (PartialAssign.satClause_ofLitSet hnegC').2
      ⟨l.negate, hnlD', mem_negateLitSet.2 (by simpa using hlC')⟩
  · intro hsat
    refine ⟨hC, hp, fun D hD hnpD => ?_⟩
    have hD' : D.erase p.negate ∈ proj p.negate Γ := mem_proj.2 ⟨D, hD, hnpD, rfl⟩
    rcases (PartialAssign.satClause_ofLitSet hnegC').1 (hsat _ hD') with ⟨l, hlD', hlnC'⟩
    rw [mem_negateLitSet] at hlnC'
    have hD'c : IsClause (D.erase p.negate) :=
      isClause_subset (hΓ D hD) (Finset.erase_subset _ _)
    exact (isTautological_union_of_isClause hC' hD'c).2
      ⟨l.negate, hlnC', by simpa using hlD'⟩

/-- If `C = L ∨̇ C'` is an SBC for `L` with respect to `Γ`, then for every `p ∈ L`,
the assignment `L ∪ C̄'` satisfies `proj_{p̄}(Γ)`. -/
theorem sat_proj_of_isSBCFor [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {L C : Finset (Literal V)} (hsbc : IsSBCFor Γ L C) {p : Literal V} (hp : p ∈ L) :
    (PartialAssign.ofLitSet (L ∪ negateLitSet (C \ L))).satFormula (proj p.negate Γ) := by
  have hC : IsClause C := hsbc.1
  have hLC : L ⊆ C := hsbc.2.2.1
  have hCL : IsClause (C \ L) := isClause_subset hC Finset.sdiff_subset
  have hLunion : IsClause (L ∪ negateLitSet (C \ L)) := by
    intro htaut
    rcases (isTautological_union_of_isClause (isClause_subset hC hLC)
      (isClause_negateLitSet hCL)).1 htaut with ⟨q, hqL, hnq⟩
    rw [mem_negateLitSet, negate_negate, Finset.mem_sdiff] at hnq
    exact hnq.2 hqL
  intro D' hD'
  rcases mem_proj.1 hD' with ⟨D, hD, hnpD, rfl⟩
  have hDnL : ¬ Disjoint D (negateLitSet L) := by
    rw [Finset.not_disjoint_iff]
    exact ⟨p.negate, hnpD, mem_negateLitSet.2 (by simpa using hp)⟩
  by_cases hDL : Disjoint D L
  · have htaut := hsbc.2.2.2 D hD hDnL hDL
    have hD'c : IsClause (D \ negateLitSet L) :=
      isClause_subset (hΓ D hD) Finset.sdiff_subset
    rcases (isTautological_union_of_isClause hCL hD'c).1 htaut with ⟨q, hqCL, hnqD⟩
    rw [Finset.mem_sdiff] at hnqD
    have hne : q.negate ≠ p.negate := fun heq =>
      hnqD.2 (heq ▸ mem_negateLitSet.2 (by simpa using hp))
    refine (PartialAssign.satClause_ofLitSet hLunion).2 ⟨q.negate, Finset.mem_erase.2
      ⟨hne, hnqD.1⟩, Finset.mem_union_right L (mem_negateLitSet.2 (by simpa using hqCL))⟩
  · rw [Finset.not_disjoint_iff] at hDL
    rcases hDL with ⟨q, hqD, hqL⟩
    have hne : q ≠ p.negate := fun heq => hC ⟨p, hLC hp, hLC (heq ▸ hqL)⟩
    refine (PartialAssign.satClause_ofLitSet hLunion).2
      ⟨q, Finset.mem_erase.2 ⟨hne, hqD⟩, Finset.mem_union_left _ hqL⟩

/-- Corollary of if `proj_{p̄}(Γ)` is unsatisfiable, no SBC for `L` contains `p`. -/
theorem not_mem_of_unsat_proj_of_isSBCFor [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {L C : Finset (Literal V)} (hsbc : IsSBCFor Γ L C) {p : Literal V}
    (hunsat : ¬ Satisfiable (proj p.negate Γ)) : p ∉ L := by
  intro hp
  exact hunsat (satisfiable_of_satFormula (sat_proj_of_isSBCFor hΓ hsbc hp))

/-! ### Extended Resolution (ER) -/

/-- A single extension clause set `{x̄ ∨ p, x̄ ∨ q, x ∨ p̄ ∨ q̄}`. -/
@[expose] def extTriple [DecidableEq V] (x : V) (p q : Literal V) : ClauseSet V :=
  {{(x, false), p}, {(x, false), q}, {(x, true), p.negate, q.negate}}

/-- Validity of a sequence of extension steps `(xᵢ, pᵢ, qᵢ)` for `Γ`. -/
@[expose] def IsExtSeq [DecidableEq V] (Γ : ClauseSet V) :
    List (V × Literal V × Literal V) → Prop
  | [] => True
  | (x, p, q) :: rest =>
    x ∉ formulaVars Γ ∧ x ≠ p.1 ∧ x ≠ q.1 ∧ p ≠ q.negate ∧
    IsExtSeq (Γ ∪ extTriple x p q) rest

/-- Formula union of all extension clauses in `steps`. -/
@[expose] def extFormula [DecidableEq V] : List (V × Literal V × Literal V) → ClauseSet V
  | [] => ∅
  | (x, p, q) :: rest => extTriple x p q ∪ extFormula rest

/-- List of extension variables introduced in `steps`. -/
@[expose] def extVars (steps : List (V × Literal V × Literal V)) : List V :=
  steps.map Prod.fst

/-- `Λ` is an extension for `Γ`. -/
@[expose] def IsExtension [DecidableEq V] (Γ Λ : ClauseSet V) : Prop :=
  ∃ steps, IsExtSeq Γ steps ∧ Λ = extFormula steps

/-- An extended resolution proof of `Γ` is `(Λ, Π)` of size `|Λ| + |Π|`. -/
@[expose] def IsERProof [DecidableEq V] (Γ Λ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsExtension Γ Λ ∧ IsResProof (Γ ∪ Λ) added

/-- Size of an ER proof `(Λ, Π)`: `|Λ| + |Π|`. -/
@[expose] def erProofSize (Λ : ClauseSet V) (added : List (Finset (Literal V))) : ℕ :=
  Λ.card + proofSize added

/-- Minimum ER proof size `size_ER(Γ)` in `ℕ∞`. -/
@[expose] noncomputable def sizeER [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ Λ added, IsERProof Γ Λ added ∧ n = (erProofSize Λ added : ℕ∞) }

private theorem isClause_triple [DecidableEq V] {a b c : Literal V}
    (hab : a ≠ b.negate) (hac : a ≠ c.negate) (hbc : b ≠ c.negate) :
    IsClause ({a, b, c} : Finset (Literal V)) := by
  rintro ⟨⟨v, d⟩, hl, hnl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
  have hneq : ∀ x : Literal V, x.negate ≠ x := fun ⟨_, e⟩ => by
    cases e <;> simp [Std.Sat.Literal.negate]
  have hsym : ∀ {x y : Literal V}, x ≠ y.negate → y.negate ≠ x := fun h hy => h hy.symm
  have hflip : ∀ {x y : Literal V}, x ≠ y.negate → x.negate ≠ y := fun h hy =>
    h (congrArg Std.Sat.Literal.negate hy ▸ by simp)
  rcases hl with rfl | rfl | rfl <;> rcases hnl with h | h | h
  · exact hneq _ h
  · exact hflip hab h
  · exact hflip hac h
  · exact hsym hab h
  · exact hneq _ h
  · exact hflip hbc h
  · exact hsym hac h
  · exact hsym hbc h
  · exact hneq _ h

theorem isFormula_extTriple [DecidableEq V] {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q.negate) :
    IsFormula (extTriple x p q) := by
  have h1 : ∀ (b : Bool) (y : Literal V), x ≠ y.1 → (x, b) ≠ y.negate := fun _ _ hne h =>
    hne (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
  have hself : ∀ l : Literal V, l ≠ l.negate := fun ⟨_, b⟩ => by
    cases b <;> simp [Std.Sat.Literal.negate]
  intro C hC
  simp only [extTriple, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl
  · exact isClause_subset (isClause_triple (h1 false p hxp) (h1 false p hxp) (hself p)) (by simp)
  · exact isClause_subset (isClause_triple (h1 false q hxq) (h1 false q hxq) (hself q)) (by simp)
  · exact isClause_triple (h1 true p.negate (by simpa [Std.Sat.Literal.negate] using hxp))
      (h1 true q.negate (by simpa [Std.Sat.Literal.negate] using hxq)) (fun h => hpq (by
        have h' := congrArg Std.Sat.Literal.negate h; simpa using h'))

theorem isFormula_extFormula [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsExtSeq Γ steps) :
    IsFormula (extFormula steps) := by
  induction steps generalizing Γ with
  | nil => intro C hC; exact absurd hC (Finset.notMem_empty C)
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h with ⟨_, hxp, hxq, hpq, hrest⟩
    intro C hC
    rcases Finset.mem_union.1 hC with h1 | h2
    · exact isFormula_extTriple hxp hxq hpq C h1
    · exact ih hrest C h2

theorem extTriple_preserves_sat [DecidableEq V] {Γ : ClauseSet V} {x : V} {p q : Literal V}
    (hx : x ∉ formulaVars Γ) (hxp : x ≠ p.1) (hxq : x ≠ q.1)
    (hsat : Satisfiable Γ) : Satisfiable (Γ ∪ extTriple x p q) := by
  rcases hsat with ⟨σ, hσ⟩
  let b : Bool := (σ p.1 == p.2) && (σ q.1 == q.2)
  let σ' : V → Bool := fun v => if v = x then b else σ v
  refine ⟨σ', fun C hC => ?_⟩
  rcases Finset.mem_union.1 hC with hCΓ | hCE
  · rcases hσ C hCΓ with ⟨l, hl, hlv⟩
    have hne : l.1 ≠ x := fun h => hx (mem_formulaVars.2 ⟨C, hCΓ, l.2, h ▸ hl⟩)
    exact ⟨l, hl, by simp [σ', hne, hlv]⟩
  · simp only [extTriple, Finset.mem_insert, Finset.mem_singleton] at hCE
    rcases hCE with rfl | rfl | rfl
    · cases hb : b
      · exact ⟨(x, false), Finset.mem_insert_self _ _, by simp [σ', hb]⟩
      · have hp : σ p.1 = p.2 := by
          simp only [b, Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          by simp [σ', hxp.symm, hp]⟩
    · cases hb : b
      · exact ⟨(x, false), Finset.mem_insert_self _ _, by simp [σ', hb]⟩
      · have hq : σ q.1 = q.2 := by
          simp only [b, Bool.and_eq_true, beq_iff_eq] at hb; exact hb.2
        exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          by simp [σ', hxq.symm, hq]⟩
    · cases hb : b
      · simp only [b, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hb
        rcases hb with hp | hq
        · refine ⟨p.negate, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
          rcases p with ⟨v, c⟩
          simp only [Std.Sat.Literal.negate, σ', hxp.symm, ↓reduceIte]
          cases c <;> simp_all
        · refine ⟨q.negate, Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
          rcases q with ⟨v, c⟩
          simp only [Std.Sat.Literal.negate, σ', hxq.symm, ↓reduceIte]
          cases c <;> simp_all
      · exact ⟨(x, true), Finset.mem_insert_self _ _, by simp [σ', hb]⟩

theorem isExtSeq_preserves_sat [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsExtSeq Γ steps)
    (hsat : Satisfiable Γ) : Satisfiable (Γ ∪ extFormula steps) := by
  induction steps generalizing Γ with
  | nil => simpa [extFormula] using hsat
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h with ⟨hx, hxp, hxq, _, hrest⟩
    have h1 := extTriple_preserves_sat hx hxp hxq hsat
    have h2 := ih hrest h1
    simpa [extFormula, Finset.union_assoc] using h2

theorem isERProof_unsat [DecidableEq V] {Γ Λ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsERProof Γ Λ added) : ¬ Satisfiable Γ := by
  rcases hp with ⟨⟨steps, hseq, rfl⟩, hres⟩
  intro hsat
  exact isResProof_unsat hres (isExtSeq_preserves_sat hseq hsat)

theorem sizeER_le_of_proof [DecidableEq V] {Γ Λ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsERProof Γ Λ added) :
    sizeER Γ ≤ (erProofSize Λ added : ℕ∞) :=
  sInf_le ⟨Λ, added, hp, rfl⟩

theorem sizeER_le_sizeRes [DecidableEq V] (Γ : ClauseSet V) : sizeER Γ ≤ sizeRes Γ := by
  apply le_minProofSize_of_forall
  intro added hp
  have her : IsERProof Γ ∅ added := ⟨⟨[], trivial, rfl⟩, by simpa using hp⟩
  simpa [erProofSize] using sizeER_le_of_proof her

theorem sizeER_eq_top_of_sat [DecidableEq V] {Γ : ClauseSet V} (h : Satisfiable Γ) :
    sizeER Γ = ⊤ := by
  apply le_antisymm le_top
  refine le_sInf ?_
  rintro n ⟨Λ, added, hp, rfl⟩
  exact absurd h (isERProof_unsat hp)

theorem isExtSeq_vars_nodup [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsExtSeq Γ steps) :
    (extVars steps).Nodup ∧ ∀ x ∈ extVars steps, x ∉ formulaVars Γ := by
  induction steps generalizing Γ with
  | nil => simp [extVars]
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    rcases h with ⟨hx, _, _, _, hrest⟩
    obtain ⟨hnodup, hnotmem⟩ := ih hrest
    have hx_in : x ∈ formulaVars (Γ ∪ extTriple x p q) :=
      mem_formulaVars.2 ⟨{(x, false), p},
        Finset.mem_union_right _ (Finset.mem_insert_self _ _), false,
        Finset.mem_insert_self _ _⟩
    refine ⟨List.nodup_cons.2 ⟨fun hxrest => hnotmem x hxrest hx_in, hnodup⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact fun hyΓ => hnotmem y hy (formulaVars_mono Finset.subset_union_left hyΓ)

theorem mem_formulaVars_extTriple [DecidableEq V] {x : V} {p q : Literal V} {v : V} :
    v ∈ formulaVars (extTriple x p q) ↔ v = x ∨ v = p.1 ∨ v = q.1 := by
  simp only [extTriple, mem_formulaVars, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨C, rfl | rfl | rfl, b, hb⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · left; exact congrArg Prod.fst h
      · right; left; exact congrArg Prod.fst h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · left; exact congrArg Prod.fst h
      · right; right; exact congrArg Prod.fst h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h
      · left; exact congrArg Prod.fst h
      · right; left
        have := congrArg Prod.fst h
        simpa [Std.Sat.Literal.negate] using this
      · right; right
        have := congrArg Prod.fst h
        simpa [Std.Sat.Literal.negate] using this
  · rintro (rfl | rfl | rfl)
    · exact ⟨{(v, false), p}, Or.inl rfl, false, Finset.mem_insert_self _ _⟩
    · exact ⟨{(x, false), p}, Or.inl rfl, p.2,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨{(x, false), q}, Or.inr (Or.inl rfl), q.2,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

theorem card_extFormula_le [DecidableEq V] (steps : List (V × Literal V × Literal V)) :
    (extFormula steps).card ≤ 3 * steps.length := by
  induction steps with
  | nil => simp [extFormula]
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    simp only [extFormula, List.length_cons]
    have h1 : (extTriple x p q).card ≤ 3 := by
      unfold extTriple
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (Finset.card_union_le _ _).trans (by omega)

theorem extTriple_card_eq [DecidableEq V] {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) :
    (extTriple x p q).card = if p = q then 2 else 3 := by
  have h13 : ({(x, false), p} : Finset (Literal V)) ≠ {(x, true), p.negate, q.negate} := by
    intro h
    have hmem : (x, false) ∈ ({(x, true), p.negate, q.negate} : Finset (Literal V)) :=
      h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · simp at h1
    · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2)
    · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h3)
  have h23 : ({(x, false), q} : Finset (Literal V)) ≠ {(x, true), p.negate, q.negate} := by
    intro h
    have hmem : (x, false) ∈ ({(x, true), p.negate, q.negate} : Finset (Literal V)) :=
      h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · simp at h1
    · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2)
    · exact hxq (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h3)
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, extTriple, Finset.insert_idem]
    rw [Finset.card_insert_of_notMem (by simpa using h13), Finset.card_singleton]
  · have h12 : ({(x, false), p} : Finset (Literal V)) ≠ {(x, false), q} := by
      intro h
      have hmem : p ∈ ({(x, false), q} : Finset (Literal V)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hpx | hpq'
      · exact hxp (congrArg Prod.fst hpx).symm
      · exact hpq hpq'
    simp only [hpq, ↓reduceIte, extTriple]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simpa using h23), Finset.card_singleton]

theorem extSeq_disjoint_head_tail [DecidableEq V] {Γ : ClauseSet V} {x : V} {p q : Literal V}
    {rest : List (V × Literal V × Literal V)} (h : IsExtSeq Γ ((x, p, q) :: rest)) :
    Disjoint (extTriple x p q) (extFormula rest) := by
  rcases h with ⟨_, _, _, _, hrest⟩
  have hmem_var : ∀ C ∈ extFormula rest, ∃ y ∈ extVars rest, y ∈ litSetVars C := by
    clear hrest
    induction rest with
    | nil => intro C hC; exact absurd hC (Finset.notMem_empty C)
    | cons s r ih =>
      rcases s with ⟨y, a, b⟩
      intro C hC
      rcases Finset.mem_union.1 hC with h1 | h2
      · refine ⟨y, List.mem_cons_self, ?_⟩
        simp only [extTriple, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        · exact mem_litSetVars.2 ⟨false, Finset.mem_insert_self _ _⟩
        · exact mem_litSetVars.2 ⟨false, Finset.mem_insert_self _ _⟩
        · exact mem_litSetVars.2 ⟨true, Finset.mem_insert_self _ _⟩
      · rcases ih C h2 with ⟨z, hz, hzc⟩
        exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
  have hnotmem := (isExtSeq_vars_nodup hrest).2
  rw [Finset.disjoint_left]
  intro C hC1 hC2
  rcases hmem_var C hC2 with ⟨y, hy, hyC⟩
  exact hnotmem y hy (formulaVars_mono Finset.subset_union_right
    (Finset.mem_biUnion.2 ⟨C, hC1, hyC⟩))

theorem length_extSeq_le_card [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (h : IsExtSeq Γ steps) :
    steps.length ≤ (extFormula steps).card := by
  induction steps generalizing Γ with
  | nil => simp [extFormula]
  | cons s rest ih =>
    rcases s with ⟨x, p, q⟩
    have hdisj := extSeq_disjoint_head_tail h
    rcases h with ⟨_, hxp, hxq, _, hrest⟩
    simp only [extFormula, List.length_cons]
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 : 1 ≤ (extTriple x p q).card := by
      rw [extTriple_card_eq hxp hxq]; split_ifs <;> omega
    have h2 := ih hrest
    omega

/-! ### –14 & BC, RAT, SBC, GER and `-` variants -/

/-- Single BC proof step. -/
@[expose] def IsBCStep [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Γ C ∨ IsBC Γ C

/-- Single RAT proof step. -/
@[expose] def IsRATStep [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Γ C ∨ IsRAT Γ C

/-- Single SBC proof step. -/
@[expose] def IsSBCStep [DecidableEq V] (Γ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  IsResStep Γ C ∨ IsSBC Γ C

/-- A BC refutation of `Γ`. -/
abbrev IsBCProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof IsBCStep Γ added

/-- A RAT refutation of `Γ`. -/
abbrev IsRATProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof IsRATStep Γ added

/-- An SBC refutation of `Γ`. -/
abbrev IsSBCProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof IsSBCStep Γ added

/-- A `BC⁻` refutation of `Γ` without new variables. -/
abbrev IsBCMinusProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof (NoNewVars Γ IsBCStep) Γ added

/-- A `RAT⁻` refutation of `Γ` without new variables. -/
abbrev IsRATMinusProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof (NoNewVars Γ IsRATStep) Γ added

/-- An `SBC⁻` refutation of `Γ` without new variables. -/
abbrev IsSBCMinusProof [DecidableEq V] (Γ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsClauseProof (NoNewVars Γ IsSBCStep) Γ added

/-- Minimum `BC` proof size of `Γ`. -/
noncomputable def sizeBC [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize IsBCStep Γ

/-- Minimum `RAT` proof size of `Γ`. -/
noncomputable def sizeRAT [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize IsRATStep Γ

/-- Minimum `SBC` proof size of `Γ`. -/
noncomputable def sizeSBC [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize IsSBCStep Γ

/-- Minimum `BC⁻` proof size of `Γ`. -/
noncomputable def sizeBCMinus [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize (NoNewVars Γ IsBCStep) Γ

/-- Minimum `RAT⁻` proof size of `Γ`. -/
@[expose] noncomputable def sizeRATMinus [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize (NoNewVars Γ IsRATStep) Γ

/-- Minimum `SBC⁻` proof size of `Γ`. -/
@[expose] noncomputable def sizeSBCMinus [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  minProofSize (NoNewVars Γ IsSBCStep) Γ

/-- `Λ` is a blocked extension for `Γ`. -/
@[expose] def IsBlockedExt [DecidableEq V] (Γ Λ : ClauseSet V) : Prop :=
  ∃ Γ' ⊆ Γ, ∃ order : List (Finset (Literal V)),
    order.toFinset = Λ ∪ (Γ \ Γ') ∧
    ∀ i (hi : i < order.length),
      IsBC (addClauses Γ' (order.take i)) (order[i]'hi)

/-- A generalized extended resolution (GER) proof `(Λ, Π)`. -/
@[expose] def IsGERProof [DecidableEq V] (Γ Λ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsBlockedExt Γ Λ ∧ IsResProof (Γ ∪ Λ) added

/-- GER proof without new variables (`GER⁻`). -/
@[expose] def IsGERMinusProof [DecidableEq V] (Γ Λ : ClauseSet V)
    (added : List (Finset (Literal V))) : Prop :=
  IsBlockedExt Γ Λ ∧ formulaVars Λ ⊆ formulaVars Γ ∧
  IsClauseProof (NoNewVars Γ IsResStep) (Γ ∪ Λ) added

/-- Minimum `GER` proof size of `Γ`. -/
@[expose] noncomputable def sizeGER [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ Λ added, IsGERProof Γ Λ added ∧ n = (erProofSize Λ added : ℕ∞) }

/-- Minimum `GER⁻` proof size of `Γ`. -/
@[expose] noncomputable def sizeGERMinus [DecidableEq V] (Γ : ClauseSet V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ Λ added, IsGERMinusProof Γ Λ added ∧ n = (erProofSize Λ added : ℕ∞) }

theorem isClauseProof_noNewVars_isFormula [DecidableEq V] {Γ : ClauseSet V}
    {Step : ClauseSet V → Finset (Literal V) → Prop} (hΓ : IsFormula Γ)
    (hstep : ∀ Φ C, Step Φ C → IsClause C)
    {added : List (Finset (Literal V))} (hp : IsClauseProof (NoNewVars Γ Step) Γ added) :
    IsFormula (addClauses Γ added) := by
  suffices h : ∀ (ad : List (Finset (Literal V))) (Δ : ClauseSet V), IsFormula Δ →
      IsClauseProof (NoNewVars Γ Step) Δ ad → IsFormula (addClauses Δ ad) from
    h added Γ hΓ hp
  intro ad
  induction ad with
  | nil => intro Δ hΔ _; exact hΔ
  | cons C rest ih =>
    intro Δ hΔ hpf
    have hC : IsClause C := hstep Δ C hpf.1.1
    have hΔ' : IsFormula (insert C Δ) := fun D hD =>
      (Finset.mem_insert.1 hD).elim (fun h => h ▸ hC) (hΔ D)
    exact ih (insert C Δ) hΔ' hpf.2

theorem isRATProof_unsat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsRATProof Γ added) : ¬ Satisfiable Γ := by
  intro hsat
  induction added generalizing Γ with
  | nil => exact not_satisfiable_of_empty_mem hp hsat
  | cons C rest ih =>
    have hC : IsClause C := by
      rcases hp.1 with (hr | hw) | hrat
      · exact hr.1
      · exact hw.1
      · rcases hrat with ⟨p, hCc, _⟩; exact hCc
    have hΓ' : IsFormula (insert C Γ) := fun D hD =>
      (Finset.mem_insert.1 hD).elim (fun h => h ▸ hC) (hΓ D)
    have hsat' : Satisfiable (insert C Γ) := by
      rcases hp.1 with hres | hrat
      · rcases hsat with ⟨σ, hσ⟩
        refine ⟨σ, fun D hD => ?_⟩
        rcases Finset.mem_insert.1 hD with rfl | hD
        · exact isResStep_sound hres hσ
        · exact hσ D hD
      · exact isRAT_preserves_sat hΓ hrat hsat
    exact ih hΓ' hp.2 hsat'

theorem isSBCProof_unsat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsSBCProof Γ added) : ¬ Satisfiable Γ := by
  intro hsat
  induction added generalizing Γ with
  | nil => exact not_satisfiable_of_empty_mem hp hsat
  | cons C rest ih =>
    have hC : IsClause C := by
      rcases hp.1 with (hr | hw) | hsbc
      · exact hr.1
      · exact hw.1
      · rcases hsbc with ⟨L, hCc, _⟩; exact hCc
    have hΓ' : IsFormula (insert C Γ) := fun D hD =>
      (Finset.mem_insert.1 hD).elim (fun h => h ▸ hC) (hΓ D)
    have hsat' : Satisfiable (insert C Γ) := by
      rcases hp.1 with hres | hsbc
      · rcases hsat with ⟨σ, hσ⟩
        refine ⟨σ, fun D hD => ?_⟩
        rcases Finset.mem_insert.1 hD with rfl | hD
        · exact isResStep_sound hres hσ
        · exact hσ D hD
      · exact isSBC_preserves_sat hΓ hsbc hsat
    exact ih hΓ' hp.2 hsat'

theorem isSBCMinusProof_unsat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsSBCMinusProof Γ added) : ¬ Satisfiable Γ :=
  isSBCProof_unsat hΓ (isClauseProof_mono_step (fun _ _ h => h.1) hp)

theorem isRATMinusProof_unsat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsRATMinusProof Γ added) : ¬ Satisfiable Γ :=
  isRATProof_unsat hΓ (isClauseProof_mono_step (fun _ _ h => h.1) hp)

theorem isBlockedExt_preserves_sat [DecidableEq V] {Γ Λ : ClauseSet V}
    (hΓ : IsFormula Γ) (hbe : IsBlockedExt Γ Λ) (hsat : Satisfiable Γ) :
    Satisfiable (Γ ∪ Λ) := by
  rcases hbe with ⟨Γ', hΓ'Γ, order, horder, hsteps⟩
  have hsat' : Satisfiable Γ' := satisfiable_mono hΓ'Γ hsat
  have hΓ'f : IsFormula Γ' := fun C hC => hΓ C (hΓ'Γ hC)
  suffices h : ∀ (k : ℕ) (hk : k ≤ order.length),
      IsFormula (addClauses Γ' (order.take k)) ∧ Satisfiable (addClauses Γ' (order.take k)) by
    have hall := h order.length le_rfl
    rw [List.take_length, addClauses_eq_union, horder] at hall
    refine satisfiable_mono ?_ hall.2
    intro C hC
    rcases Finset.mem_union.1 hC with hCΓ | hCΛ
    · by_cases hC' : C ∈ Γ'
      · exact Finset.mem_union_left _ hC'
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hCΓ, hC'⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hCΛ)
  intro k
  induction k with
  | zero =>
    intro _
    simpa [addClauses_nil] using ⟨hΓ'f, hsat'⟩
  | succ j ih =>
    intro hj
    obtain ⟨hf, hs⟩ := ih (Nat.le_of_succ_le hj)
    have hbc := hsteps j hj
    have hC : IsClause (order[j]'hj) := by rcases hbc with ⟨p, hp⟩; exact hp.1
    rw [List.take_succ_eq_append_getElem hj]
    have hadd : addClauses Γ' (order.take j ++ [order[j]'hj]) =
        insert (order[j]'hj) (addClauses Γ' (order.take j)) := by
      rw [addClauses_append_eq, addClauses_cons, addClauses_nil]
    rw [hadd]
    refine ⟨fun D hD => (Finset.mem_insert.1 hD).elim (fun e => e ▸ hC) (hf D),
      isBC_preserves_sat hf hbc hs⟩

theorem isGERProof_unsat [DecidableEq V] {Γ Λ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsGERProof Γ Λ added) : ¬ Satisfiable Γ := by
  intro hsat
  exact isResProof_unsat hp.2 (isBlockedExt_preserves_sat hΓ hp.1 hsat)

theorem isGERMinusProof_unsat [DecidableEq V] {Γ Λ : ClauseSet V} (hΓ : IsFormula Γ)
    {added : List (Finset (Literal V))} (hp : IsGERMinusProof Γ Λ added) : ¬ Satisfiable Γ :=
  isGERProof_unsat hΓ ⟨hp.1, isClauseProof_mono_step (fun _ _ h => h.1) hp.2.2⟩

theorem sizeRATMinus_le_of_proof [DecidableEq V] {Γ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsRATMinusProof Γ added) :
    sizeRATMinus Γ ≤ (proofSize added : ℕ∞) :=
  minProofSize_le_of_proof hp

theorem sizeSBCMinus_le_of_proof [DecidableEq V] {Γ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsSBCMinusProof Γ added) :
    sizeSBCMinus Γ ≤ (proofSize added : ℕ∞) :=
  minProofSize_le_of_proof hp

theorem sizeGERMinus_le_of_proof [DecidableEq V] {Γ Λ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsGERMinusProof Γ Λ added) :
    sizeGERMinus Γ ≤ (erProofSize Λ added : ℕ∞) :=
  sInf_le ⟨Λ, added, hp, rfl⟩

theorem sizeRATMinus_eq_top_of_sat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hsat : Satisfiable Γ) : sizeRATMinus Γ = ⊤ :=
  minProofSize_eq_top_of_no_proof fun _ hp => isRATMinusProof_unsat hΓ hp hsat

theorem sizeSBCMinus_eq_top_of_sat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hsat : Satisfiable Γ) : sizeSBCMinus Γ = ⊤ :=
  minProofSize_eq_top_of_no_proof fun _ hp => isSBCMinusProof_unsat hΓ hp hsat

theorem sizeGERMinus_eq_top_of_sat [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hsat : Satisfiable Γ) : sizeGERMinus Γ = ⊤ := by
  apply le_antisymm le_top
  refine le_sInf ?_
  rintro n ⟨Λ, added, hp, rfl⟩
  exact absurd hsat (isGERMinusProof_unsat hΓ hp)

/-- An explicit sequence of SBC additions from `Γ` without new variables. -/
@[expose] def IsSBCSeq [DecidableEq V] (Γ : ClauseSet V) :
    List (Finset (Literal V)) → Prop
  | [] => True
  | C :: rest => IsSBC Γ C ∧ litSetVars C ⊆ formulaVars Γ ∧ IsSBCSeq (insert C Γ) rest

theorem isSBCSeq_isClauseProof_prefix [DecidableEq V] {Γ Φ₀ : ClauseSet V}
    {sbcAdded : List (Finset (Literal V))} (hvars : formulaVars Γ ⊆ formulaVars Φ₀)
    (hsbc : IsSBCSeq Γ sbcAdded)
    (i : ℕ) (hi : i < sbcAdded.length) :
    NoNewVars Φ₀ IsSBCStep (addClauses Γ (sbcAdded.take i)) (sbcAdded[i]'hi) := by
  induction sbcAdded generalizing Γ i with
  | nil => simp at hi
  | cons C rest ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, addClauses_nil, List.getElem_cons_zero]
      exact ⟨Or.inr hsbc.1, hsbc.2.1.trans hvars⟩
    | succ j =>
      simp only [List.take_succ_cons, addClauses_cons, List.getElem_cons_succ]
      have hj : j < rest.length := by simpa using hi
      have hvars' : formulaVars (insert C Γ) ⊆ formulaVars Φ₀ := by
        rw [formulaVars_insert]
        exact Finset.union_subset (hsbc.2.1.trans hvars) hvars
      exact ih hvars' hsbc.2.2 j hj

/-- Without loss of generality, all SBC additions in an `SBC⁻` proof are performed
before any resolution or weakening steps (without increasing the total proof size). -/
theorem sbcMinus_reorder [DecidableEq V] {Γ : ClauseSet V}
    {added : List (Finset (Literal V))} (hp : IsSBCMinusProof Γ added) :
    ∃ (sbcSeq resSeq : List (Finset (Literal V))),
      IsSBCSeq Γ sbcSeq ∧
      IsResProof (Γ ∪ sbcSeq.toFinset) resSeq ∧
      sbcSeq.length + resSeq.length ≤ added.length ∧
      (∀ C ∈ resSeq, litSetVars C ⊆ formulaVars Γ) := by
  have hgen : ∀ (Δ : ClauseSet V) (ad : List (Finset (Literal V))),
      formulaVars Δ = formulaVars Γ →
      IsClauseProof (NoNewVars Γ IsSBCStep) Δ ad →
      ∃ (sbcSeq resSeq : List (Finset (Literal V))),
        IsSBCSeq Δ sbcSeq ∧
        IsResProof (Δ ∪ sbcSeq.toFinset) resSeq ∧
        sbcSeq.length + resSeq.length ≤ ad.length ∧
        (∀ C ∈ resSeq, litSetVars C ⊆ formulaVars Γ) := by
    intro Δ ad
    induction ad generalizing Δ with
    | nil =>
      intro _ h
      refine ⟨[], [], trivial, Finset.mem_union_left _ h, le_rfl, fun _ hc => by simp at hc⟩
    | cons C rest ih =>
      intro hvars h
      have hvars' : formulaVars (insert C Δ) = formulaVars Γ := by
        rw [formulaVars_insert, hvars]
        exact Finset.union_eq_right.2 h.1.2
      obtain ⟨sbcSeq, resSeq, hsbc, hres, hlen, hresvars⟩ := ih (insert C Δ) hvars' h.2
      rcases h.1.1 with hresC | hsbcC
      · have hsbc_Δ : ∀ (S : List (Finset (Literal V))) (Φ₀ Φ₁ : ClauseSet V),
            Φ₀ ⊆ Φ₁ → formulaVars Φ₁ ⊆ formulaVars Φ₀ →
            IsSBCSeq Φ₁ S → IsSBCSeq Φ₀ S := by
          clear hvars h hvars' hsbc hres hlen hresvars ih
          intro S
          induction S with
          | nil => intro _ _ _ _ _; trivial
          | cons D r ihr =>
            intro Φ₀ Φ₁ hsub hfvs hS
            have hD0 : litSetVars D ⊆ formulaVars Φ₀ := hS.2.1.trans hfvs
            have hfvs' : formulaVars (insert D Φ₁) ⊆ formulaVars (insert D Φ₀) := by
              rw [formulaVars_insert, formulaVars_insert]
              exact Finset.union_subset Finset.subset_union_left
                (hfvs.trans Finset.subset_union_right)
            exact ⟨isSBC_anti_mono hsub hS.1, hD0,
              ihr (insert D Φ₀) (insert D Φ₁) (Finset.insert_subset_insert D hsub) hfvs' hS.2.2⟩
        have hsbc' := hsbc_Δ sbcSeq Δ (insert C Δ) (Finset.subset_insert C Δ)
          (by rw [hvars, hvars']) hsbc
        have hresC' : IsResStep (Δ ∪ sbcSeq.toFinset) C :=
          isResStep_mono Finset.subset_union_left hresC
        have heq : insert C Δ ∪ sbcSeq.toFinset = insert C (Δ ∪ sbcSeq.toFinset) := by
          ext D; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [heq] at hres
        refine ⟨sbcSeq, C :: resSeq, hsbc', ⟨hresC', hres⟩, by simp; omega, ?_⟩
        intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact h.1.2
        · exact hresvars D hD
      · have hsbc' : IsSBCSeq Δ (C :: sbcSeq) := ⟨hsbcC, hvars.symm ▸ h.1.2, hsbc⟩
        have heq : insert C Δ ∪ sbcSeq.toFinset = Δ ∪ (C :: sbcSeq).toFinset := by
          ext D; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
        rw [heq] at hres
        exact ⟨C :: sbcSeq, resSeq, hsbc', hres, by simp; omega, hresvars⟩
  exact hgen Γ added rfl hp

/-- Reassemble an `sbcSeq` and a `resSeq` (reordered with SBC steps first) into a valid `SBC⁻`
proof. -/
theorem sbcMinus_of_sbcSeq_resProof [DecidableEq V] {Γ : ClauseSet V}
    {sbcSeq resSeq : List (Finset (Literal V))}
    (hsbc : IsSBCSeq Γ sbcSeq) (hres : IsResProof (Γ ∪ sbcSeq.toFinset) resSeq)
    (hresvars : ∀ C ∈ resSeq, litSetVars C ⊆ formulaVars Γ) :
    IsSBCMinusProof Γ (sbcSeq ++ resSeq) := by
  refine isClauseProof_append (isSBCSeq_isClauseProof_prefix Finset.Subset.rfl hsbc) ?_
  rw [addClauses_eq_union]
  suffices h : ∀ (Φ : ClauseSet V) (rs : List (Finset (Literal V))),
      (∀ C ∈ rs, litSetVars C ⊆ formulaVars Γ) → IsResProof Φ rs →
      IsClauseProof (NoNewVars Γ IsSBCStep) Φ rs from
    h (Γ ∪ sbcSeq.toFinset) resSeq hresvars hres
  intro Φ rs
  induction rs generalizing Φ with
  | nil => intro _ hr; exact hr
  | cons C rest ih =>
    intro hvs hr
    exact ⟨⟨Or.inl hr.1, hvs C List.mem_cons_self⟩,
      ih (insert C Φ) (fun D hD => hvs D (List.mem_cons_of_mem C hD)) hr.2⟩

theorem extFormula_nil [DecidableEq V] :
    extFormula ([] : List (V × Literal V × Literal V)) = ∅ := rfl

theorem extFormula_cons [DecidableEq V] (x : V) (p q : Literal V)
    (rest : List (V × Literal V × Literal V)) :
    extFormula ((x, p, q) :: rest) = extTriple x p q ∪ extFormula rest := rfl

theorem mem_extTriple [DecidableEq V] {x : V} {p q : Literal V} {C : Finset (Literal V)} :
    C ∈ extTriple x p q ↔
      C = {(x, false), p} ∨ C = {(x, false), q} ∨ C = {(x, true), p.negate, q.negate} := by
  simp [extTriple]

theorem extVars_nil : extVars ([] : List (V × Literal V × Literal V)) = [] := rfl

theorem extVars_cons (s : V × Literal V × Literal V) (rest : List (V × Literal V × Literal V)) :
    extVars (s :: rest) = s.1 :: extVars rest := rfl

theorem extVars_append (a b : List (V × Literal V × Literal V)) :
    extVars (a ++ b) = extVars a ++ extVars b := List.map_append

theorem length_extVars (steps : List (V × Literal V × Literal V)) :
    (extVars steps).length = steps.length := List.length_map _

theorem erProofSize_eq (Λ : ClauseSet V) (added : List (Finset (Literal V))) :
    erProofSize Λ added = Λ.card + proofSize added := rfl

theorem isExtSeq_nil [DecidableEq V] (Γ : ClauseSet V) : IsExtSeq Γ [] := trivial

theorem isSBCSeq_nil [DecidableEq V] (Γ : ClauseSet V) : IsSBCSeq Γ [] := trivial

theorem isSBCSeq_cons_iff [DecidableEq V] {Γ : ClauseSet V} {C : Finset (Literal V)}
    {rest : List (Finset (Literal V))} :
    IsSBCSeq Γ (C :: rest) ↔
      IsSBC Γ C ∧ litSetVars C ⊆ formulaVars Γ ∧ IsSBCSeq (insert C Γ) rest := Iff.rfl

end CslibFrontier.Logics.Propositional.ProofComplexity
end
