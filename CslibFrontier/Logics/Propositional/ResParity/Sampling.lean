module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.AffineEq
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random Affine-Subspace Sampling Bound for Linear Clauses

Counting and probability lower bound showing that if a consistent subspace `U` of affine equations
over `ZMod 2` does not satisfy a linear clause `C` and admits two equations `g, h` in `C` whose
sum lies outside `U`, then at least `3/4` of all affine equations `f ∉ U` (with `f + 1 ∉ U`) yield
an extension `U ⊔ span {f}` that does not falsify `C`, and hence satisfies `C` with probability at
least `3/4` when sampling uniformly over non-redundant equations.

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.prop_sample`: integer cardinality form
  `3 * |bad| ≤ |good|`.
* `CslibFrontier.Logics.Propositional.ResParity.prop_sample_rat`: rational probability form
  `3/4 ≤ |good| / (|good| + |bad|)`.
* `CslibFrontier.Logics.Propositional.ResParity.prop_sample_of_not_satisfied`: semantic
  non-satisfaction wrapper.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

section Sampling

variable {V : Type*} [Fintype V]

/-- A linear clause `C` is not satisfied by a subspace `U` (there exists an assignment satisfying
`U` that falsifies `C`) iff `1 ∉ U ⊔ neg(C)`. -/
theorem not_satisfied_by_iff (U : Submodule (ZMod 2) (AffineEq V)) (C : LinearClause V) :
    (∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ ¬ C.eval x) ↔
      AffineEq.eqFalse ∉ U ⊔ C.linneg := by
  constructor
  · rintro ⟨x, hxU, hxC⟩ hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, c, hc, hsum⟩
    have hfalse : AffineEq.eqFalse.eval x := by
      rw [← hsum]
      exact AffineEq.eval_add_of_eval (hxU u hu)
        ((LinearClause.not_eval_iff_forall_linneg x C).mp hxC c hc)
    exact AffineEq.not_eval_eqFalse x hfalse
  · intro hnot
    have hnot_ent : ¬ ∀ x : V → ZMod 2,
        (∀ g ∈ U ⊔ C.linneg, g.eval x) → AffineEq.eqFalse.eval x := by
      rw [entails_iff_mem_of_consistent hnot]
      exact hnot
    push Not at hnot_ent
    rcases hnot_ent with ⟨x, hx, _⟩
    refine ⟨x, fun u hu ↦ hx u (Submodule.mem_sup_left hu), ?_⟩
    rw [LinearClause.not_eval_iff_forall_linneg]
    exact fun c hc ↦ hx c (Submodule.mem_sup_right hc)

/-- Let `U` be a subspace
of units and `C` a clause not satisfied by `U` (`1 ∉ U ⊔ neg(C)`) having watched equations
`g, h ∈ neg(C)` with `g, h, g + h ∉ U`. Then at least `3/4` of the elements `f ∈ neg(C)` satisfy
both `f ∉ U` and `f + 1 ∉ U`. -/
theorem prop_sample {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : AffineEq.eqFalse ∉ U ⊔ C.linneg)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    3 * Fintype.card C.linneg ≤
      4 * Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} := by
  classical
  have hno_add_one : ∀ f : C.linneg, f.1 + AffineEq.eqFalse ∉ U := by
    intro f hf1U
    have hmem : AffineEq.eqFalse ∈ U ⊔ C.linneg := by
      have h1 := Submodule.mem_sup_left (T := C.linneg) hf1U
      have h2 := Submodule.mem_sup_right (S := U) f.2
      have hsum := (U ⊔ C.linneg).add_mem h1 h2
      have heq : f.1 + AffineEq.eqFalse + f.1 = AffineEq.eqFalse := by
        rw [add_comm f.1 AffineEq.eqFalse, add_assoc, AffineEq.add_self, add_zero]
      exact heq ▸ hsum
    exact hnot_sat hmem
  let Sbad := {f : C.linneg // f.1 ∈ U}
  let Sgood := {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}
  -- Inject `Fin 3 × Sbad` into `Sgood` via the three cosets `+ g`, `+ h`, `+ (g + h)`.
  let shift : Fin 3 → AffineEq V
    | ⟨0, _⟩ => g
    | ⟨1, _⟩ => h
    | ⟨2, _⟩ => g + h
  have hshift_mem : ∀ i : Fin 3, shift i ∈ C.linneg := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · exact hg
    · exact hh
    · exact C.linneg.add_mem hg hh
    · omega
  have hshift_notU : ∀ i : Fin 3, shift i ∉ U := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · exact hgU
    · exact hhU
    · exact hghU
    · omega
  have hshift_diff : ∀ i j : Fin 3, i ≠ j → shift i + shift j ∉ U := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
      have : i ≠ j := fun h ↦ hne (Fin.ext h)
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hghU
    · simpa [shift, AffineEq.add_add_cancel_left] using hhU
    · simpa [shift, add_comm] using hghU
    · simpa [shift, add_comm g h, AffineEq.add_add_cancel_left] using hgU
    · simpa [shift, add_comm (g + h) g, AffineEq.add_add_cancel_left] using hhU
    · simpa [shift, add_comm g h, add_comm (h + g) h, AffineEq.add_add_cancel_left] using hgU
  let ψ : Fin 3 × Sbad → Sgood := fun ⟨i, k⟩ ↦
    ⟨⟨k.1.1 + shift i, C.linneg.add_mem k.1.2 (hshift_mem i)⟩,
      ⟨fun hm ↦ hshift_notU i (by
        have hsum := U.add_mem k.2 hm
        rwa [AffineEq.add_add_cancel_left] at hsum),
       hno_add_one ⟨k.1.1 + shift i, C.linneg.add_mem k.1.2 (hshift_mem i)⟩⟩⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hval : k₁.1.1 + shift i₁ = k₂.1.1 + shift i₂ :=
      congrArg (fun z : Sgood ↦ z.1.1) heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hdiff : shift i₁ + shift i₂ ∈ U := by
        have hsum : shift i₁ + shift i₂ = k₁.1.1 + k₂.1.1 := by
          have h1 := congrArg (fun z ↦ k₁.1.1 + z + shift i₂) hval
          rw [AffineEq.add_add_cancel_left] at h1
          have h2 : k₁.1.1 + (k₂.1.1 + shift i₂) + shift i₂ = k₁.1.1 + k₂.1.1 := by
            rw [add_assoc, add_assoc, AffineEq.add_self, add_zero]
          rw [h2] at h1
          exact h1
        rw [hsum]
        exact U.add_mem k₁.2 k₂.2
      exact hshift_diff i₁ i₂ hne hdiff
    subst hi
    have hk : k₁.1.1 = k₂.1.1 := add_right_cancel hval
    exact Prod.ext rfl (Subtype.ext (Subtype.ext hk))
  have h3bad : 3 * Fintype.card Sbad ≤ Fintype.card Sgood := by
    have hle := Fintype.card_le_of_injective ψ hψ_inj
    simpa [Fintype.card_prod, Fintype.card_fin] using hle
  -- Partition `C.linneg` into `Sbad` and `Sgood`.
  have hpart : Fintype.card Sbad + Fintype.card Sgood = Fintype.card C.linneg := by
    let e : Sbad ⊕ Sgood ≃ C.linneg :=
      { toFun := Sum.elim (fun x ↦ x.1) (fun x ↦ x.1)
        invFun := fun f ↦
          if hf : f.1 ∈ U then Sum.inl ⟨f, hf⟩
          else Sum.inr ⟨f, ⟨hf, hno_add_one f⟩⟩
        left_inv := by
          rintro (⟨f, hf⟩ | ⟨f, hf, _⟩)
          · simp [hf]
          · simp [hf]
        right_inv := by
          intro f
          by_cases hf : f.1 ∈ U <;> simp [hf] }
    simpa [Fintype.card_sum] using Fintype.card_congr e
  have hcard_eq : Fintype.card Sgood =
      Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- For a uniformly random equation `f ∈ neg(C)`, the probability that `f ∉ U` and `f + 1 ∉ U` is
at least `3 / 4`. -/
theorem prop_sample_rat {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : AffineEq.eqFalse ∉ U ⊔ C.linneg)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    (3 : ℚ) / 4 ≤
      (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) /
        (Fintype.card C.linneg : ℚ) := by
  have hpos : 0 < Fintype.card C.linneg := Fintype.card_pos_iff.mpr ⟨⟨0, C.linneg.zero_mem⟩⟩
  have hnat := prop_sample hnot_sat hg hh hgU hhU hghU
  have hq : (3 : ℚ) * (Fintype.card C.linneg : ℚ) ≤
      4 * (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) := by
    exact_mod_cast hnat
  have hpos_q : (0 : ℚ) < (Fintype.card C.linneg : ℚ) := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hpos_q]
  linarith

/-- Directly takes an assignment satisfying `U` and falsifying `C`. -/
theorem prop_sample_of_not_satisfied {U : Submodule (ZMod 2) (AffineEq V)} {C : LinearClause V}
    (hnot_sat : ∃ x : V → ZMod 2, (∀ u ∈ U, u.eval x) ∧ ¬ C.eval x)
    {g h : AffineEq V} (hg : g ∈ C.linneg) (hh : h ∈ C.linneg)
    (hgU : g ∉ U) (hhU : h ∉ U) (hghU : g + h ∉ U)
    [Fintype C.linneg] [Fintype {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U}] :
    (3 : ℚ) / 4 ≤
      (Fintype.card {f : C.linneg // f.1 ∉ U ∧ f.1 + AffineEq.eqFalse ∉ U} : ℚ) /
        (Fintype.card C.linneg : ℚ) :=
  prop_sample_rat ((not_satisfied_by_iff U C).mp hnot_sat) hg hh hgU hhU hghU

end Sampling

end CslibFrontier.Logics.Propositional.ResParity
